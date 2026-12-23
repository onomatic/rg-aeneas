#!/usr/bin/env python3
"""Quick and dirty: translate the functions of a crate from Charon's LLBC (JSON) into Lean
functions `ℕ → Mem → Result Mem` over `RGAeneas.Heap.Mem`, the number the depth of the
function's frame.
A call passes its arguments in locals 1, 2, … of the frame below, and takes the result from its
local 0. Not a sound semantics of Rust: a model, to be
checked against binaries by refinement. Unsupported constructs raise.

With `--aeneas Out.lean Lean.Module`, Aeneas's output for the same crate: a function Aeneas
translated (its body not `sorry`, and using no function the output declares as an `axiom`) is
also lifted to memory, its translation run on the cells its
references point to (`<f>_lift`), and a function it did not translate, split at its calls, gets a
mixed specification (`<f>_spec`): its own code between calls, Aeneas's for the calls it can.

With `--stmt`, a finer translation (`StmtEmitter`): each function as a program with one step for
each statement that reads or writes memory or may panic, its locals Lean variables, its loops
Lean's `repeat` and its branches `if`; slices as a first cell and a length; with `--aeneas`,
Aeneas's translations as contracts on the cells passed to them (`RGAeneasHeap/Stmt.lean`).

Usage: llbc2lean.py crate.llbc lean.namespace [--stmt] [--aeneas Out.lean Lean.Module] > Out.lean
"""
import json
import re
import sys
import textwrap

# Known library functions, by their path, and the `Val` operation implementing each.
KNOWN = {
    ('core', 'ptr', 'const_ptr', 'add'): 'Val.ptrAdd',
    ('core', 'ptr', 'mut_ptr', 'add'): 'Val.ptrAdd',
    ('core', 'num', 'wrapping_add'): 'Val.u32WrappingAdd',
}


class Unsupported(Exception):
    pass


TYPE_KEYS = {'Ref', 'Scalar', 'Adt', 'RawPtr', 'Literal', 'Never', 'TypeVar', 'Array', 'Slice',
             'FnPtr', 'DynTrait', 'TraitType'}


def load(path):
    doc = json.load(open(path))
    table, types = {}, {}

    # Hash-consed nodes: `{"Value": [id, x]}` defines `id`, `{"Deduplicated": id}` refers to it,
    # each kind of node with its own ids. Constants (under `Const`, `Constant`) and types are
    # needed.
    def collect(x, under_const=False):
        if isinstance(x, dict):
            v = x.get('Value')
            if len(x) == 1 and isinstance(v, list) and len(v) == 2 and isinstance(v[0], int):
                if under_const:
                    table[v[0]] = v[1]
                elif isinstance(v[1], dict) and len(v[1]) == 1 and next(iter(v[1])) in TYPE_KEYS:
                    types[v[0]] = v[1]
            for k, y in x.items():
                collect(y, k in ('Const', 'Constant'))
        elif isinstance(x, list):
            for y in x:
                collect(y)

    collect(doc)
    return doc['translated'], table, types


def aeneas_translated(path):
    """The functions Aeneas's output defines with a body other than `sorry`, by name, leaving out
    those whose definitions use, directly or not, a function the output declares as an `axiom`
    (a library function given no definition)."""
    text = open(path).read()
    ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
    bodies = {}
    for m in re.finditer(r'^def (\S+)(.*?)(?=^(?:def |/--|end |@\[))', text, re.M | re.S):
        if not re.search(r':=\s*(do\s*)?sorry\s*$', m.group(2)):
            bodies[m.group(1)] = m.group(2)
    bad = set(re.findall(r'^axiom (\S+)', text, re.M))
    changed = True
    while changed:
        changed = False
        for name, body in bodies.items():
            if name not in bad and any(re.search(rf'(?<![\w.]){re.escape(b)}(?![\w.])', body)
                                       for b in bad):
                bad.add(name)
                changed = True
    return {f'{ns}.{name}' for name in bodies if name not in bad}


def resolve(x, table):
    while True:
        if isinstance(x, dict) and len(x) == 1:
            v = x.get('Value')
            if isinstance(v, list) and len(v) == 2 and isinstance(v[0], int):
                x = v[1]
                continue
            if 'Deduplicated' in x:
                x = table[x['Deduplicated']]
                continue
        return x


def doc(text):
    """A docstring, wrapped at 100 columns."""
    return textwrap.fill(f'/-- {text} -/', width=100, break_long_words=False,
                         break_on_hyphens=False) + '\n'


def sig(head, ty):
    """A definition's first line, its type on the next if it is too long."""
    line = f'{head} : {ty} := do'
    return line if len(line) <= 100 else f'{head} :\n    {ty} := do'


def path_of(name):
    return tuple(e['Ident'][0] for e in name if 'Ident' in e)


class Emitter:
    def __init__(self, crate, table, types, aeneas=None):
        self.crate = crate
        self.table = table
        self.types = types
        self.aeneas = aeneas or set()  # names Aeneas translated
        self.funs = {f['def_id']: f for f in crate['fun_decls'] if f}
        self.defs = []  # emitted definitions, loops before their users
        self.n = 0  # fresh names
        self.ret = 'ok m'  # what `return` translates to

    def R(self, x):
        return resolve(x, self.table)

    def T(self, x):
        return resolve(x, self.types)

    def param(self, ty):
        """How Aeneas passes a parameter: `mut` (`&mut u32`: in, and back out), `val` (`u32`,
        `&u32`: in)."""
        ty = self.T(ty)
        if 'Ref' in ty:
            _, inner, kind = ty['Ref']
            if self.T(inner) == {'Scalar': {'Integer': {'Unsigned': 'U32'}}}:
                return 'mut' if kind == 'Mut' else 'val'
        if ty == {'Scalar': {'Integer': {'Unsigned': 'U32'}}}:
            return 'val'
        raise Unsupported(f'parameter {json.dumps(ty)[:120]}')

    def lift(self, f):
        """Aeneas's translation of `f` run on memory: its references' cells read, its results
        written back."""
        path = path_of(f['item_meta']['name'])
        name = '.'.join(path)
        if name not in self.aeneas:
            return
        sig = f['signature']
        out = self.T(sig['output'])
        if not (out.get('Adt', {}).get('builtin') == 'Tuple'
                and not out['Adt']['generics']['types']):
            raise Unsupported(f'result of {name}')
        kinds = [self.param(t) for t in sig['inputs']]
        pats, lines, xs = [], [], []
        for i, k in enumerate(kinds):
            if k == 'mut':
                pats.append(f'Val.ptr p{i}')
                lines += [f'let v{i} ← m.read p{i}', f'let x{i} ← Val.toU32 v{i}']
            else:
                pats.append(f'Val.u32 x{i}')
            xs.append(f'x{i}')
        muts = [i for i, k in enumerate(kinds) if k == 'mut']
        lines.append(f'let r ← {name} {" ".join(xs)}')
        for j, i in enumerate(muts):
            proj = 'r' if len(muts) == 1 else 'r' + '.2' * j + ('.1' if j < len(muts) - 1 else '')
            lines.append(f'let m ← m.write p{i} (Val.u32 {proj})')
        lines.append('ok (Val.unit, m)')
        self.defs.append(
            doc(f'`{"::".join(path)}`: Aeneas\'s translation, run on the cells its references '
                'point to.')
            + f'def {path[-1]}_lift (args : List Val) (m : Mem) : Result (Val × Mem) :=\n'
            f'  match args with\n  | [{", ".join(pats)}] => do\n'
            + '\n'.join('    ' + l for l in lines) + '\n  | _ => fail .undef\n')

    def fresh(self):
        self.n += 1
        return f'x{self.n}'

    # Each of these returns the bindings it needs (`let x ← …`) and a term.

    def addr(self, place):
        k = self.R(place)['kind']
        if 'Local' in k:
            return [], f"(loc {k['Local']} fr)"
        if 'Projection' in k:
            inner, proj = k['Projection']
            if proj == 'Deref':
                pre, a = self.addr(inner)
                v, p = self.fresh(), self.fresh()
                return pre + [f'let {v} ← m.read {a}', f'let {p} ← Val.toPtr {v}'], p
        raise Unsupported(f'place {json.dumps(k)[:120]}')

    def const(self, c):
        c = self.R(c)
        kind = self.R(c[0]) if isinstance(c, list) else c
        if 'Integer' in kind:
            sign, (ty, n) = next(iter(kind['Integer'].items()))
            if sign == 'Unsigned' and ty == 'U32':
                return f"(Val.u32 {n}#u32)"
            if sign == 'Unsigned' and ty == 'Usize':
                return f"(Val.usize {n}#usize)"
        if 'Bool' in kind:
            return f"(Val.bool {'true' if kind['Bool'] else 'false'})"
        raise Unsupported(f'constant {json.dumps(kind)[:120]}')

    def operand(self, op):
        op = self.R(op)
        if 'Copy' in op or 'Move' in op:
            pre, a = self.addr(op.get('Copy') or op.get('Move'))
            v = self.fresh()
            return pre + [f'let {v} ← m.read {a}'], v
        if 'Const' in op:
            return [], self.const(op['Const'])
        raise Unsupported(f'operand {json.dumps(op)[:120]}')

    def apply(self, fn, ops):
        pre, args = [], []
        for o in ops:
            p, a = self.operand(o)
            pre += p
            args.append(a)
        v = self.fresh()
        return pre + [f'let {v} ← {fn} {" ".join(args)}'], v

    def rvalue(self, rv):
        rv = self.R(rv)
        if 'Use' in rv:
            return self.operand(rv['Use'][0])
        if 'BinaryOp' in rv:
            op, a, b = rv['BinaryOp']
            fn = {'Lt': 'Val.lt'}.get(op) if isinstance(op, str) else None
            if isinstance(op, dict) and op.get('Add') == 'Panic':
                fn = 'Val.addPanic'
            if isinstance(op, dict) and op.get('Sub') == 'Panic':
                fn = 'Val.subPanic'
            if fn:
                return self.apply(fn, [a, b])
            raise Unsupported(f'binary op {json.dumps(op)}')
        if 'RawPtr' in rv or 'Ref' in rv:
            # `&raw mut place`, `&mut place`: the place's address.
            pre, a = self.addr((rv.get('RawPtr') or rv.get('Ref'))['place'])
            return pre, f'(Val.ptr {a})'
        if 'Aggregate' in rv:
            kind, ops = rv['Aggregate']
            if not ops:
                return [], 'Val.unit'
        raise Unsupported(f'rvalue {json.dumps(rv)[:120]}')

    def write(self, place, pre_v):
        pre, v = pre_v
        pa, a = self.addr(place)
        return pre + pa + [f'let m ← m.write {a} {v}']

    def crate_callee(self, st):
        """The crate function a statement calls, if it is such a call."""
        k = st['kind']
        if not isinstance(k, dict) or 'Call' not in k:
            return None
        fid = k['Call']['call']['func']['Regular']['kind']['Fun']
        path = path_of(self.funs[fid]['item_meta']['name'])
        if path[0] == self.crate['crate_name'] and self.funs[fid].get('body'):
            return path[-1]
        return None

    def call(self, c):
        fid = c['func']['Regular']['kind']['Fun']
        path = path_of(self.funs[fid]['item_meta']['name'])
        fn = next((v for k, v in KNOWN.items()
                   if path[:len(k) - 1] == k[:-1] and path[-1] == k[-1]), None)
        if fn is not None:
            return self.write(c['dest'], self.apply(fn, c['args']))
        if path[0] != self.crate['crate_name'] or not self.funs[fid].get('body'):
            raise Unsupported(f'call to {"::".join(path)}')
        # A function of the crate: arguments into the frame below, the result out of its local 0.
        out = []
        for i, o in enumerate(c['args'], 1):
            pre, v = self.operand(o)
            out += pre + [f'let m := m.live (loc {i} (fr + 1))',
                          f'let m ← m.write (loc {i} (fr + 1)) {v}']
        r = self.fresh()
        out += [f'let m ← {path[-1]} (fr + 1) m', f'let {r} ← m.read (loc 0 (fr + 1))',
                'let m := m.dead (loc 0 (fr + 1))']
        return out + self.write(c['dest'], ([], r))

    def block(self, stmts, cont, ind, fname, loops):
        """The statements as lines of a `do` block, then `cont` if they fall through."""
        out = []
        pad = ' ' * ind
        for i, st in enumerate(stmts):
            k = st['kind']
            if k == 'Return':
                out.append(pad + self.ret)
                return out
            key = next(iter(k))
            v = k[key]
            if key == 'StorageLive':
                out.append(pad + f'let m := m.live (loc {v} fr)')
            elif key == 'StorageDead':
                out.append(pad + f'let m := m.dead (loc {v} fr)')
            elif key == 'Assign':
                out += [pad + l for l in self.write(v[0], self.rvalue(v[1]))]
            elif key == 'Call':
                out += [pad + l for l in self.call(v['call'])]
            elif key == 'Borrowck':
                pass
            elif key == 'Loop':
                lname = f'{fname}_loop{len(loops)}'
                loops.append(lname)
                body = self.block(v['statements'], f'{lname} fr m', 2, lname, loops)
                self.defs.append(
                    doc(f'A loop of `{fname}`.')
                    + sig(f'def {lname} (fr : ℕ) (m : Mem)', 'Result Mem') + '\n'
                    + '\n'.join(body) + '\npartial_fixpoint\n')
                out.append(pad + f'let m ← {lname} fr m')
            elif key == 'Break':
                out.append(pad + 'ok m')
                return out
            elif key == 'Continue':
                out.append(pad + f'{fname} fr m')
                return out
            elif key == 'Switch':
                data = v['data']
                rest = stmts[i + 1:]
                scrut = data['scrutinee']
                pre, sv = self.operand(scrut['Value'] if 'Value' in scrut else scrut)
                b = self.fresh()
                out += [pad + l for l in pre + [f'let {b} ← Val.toBool {sv}']]
                out.append(pad + f'match {b} with')
                for val, b in data['branches']:
                    c = self.R(val)
                    kind = self.R(c[0]) if isinstance(c, list) else c
                    lit = 'true' if kind['Bool'] else 'false'
                    out.append(pad + f'| {lit} => do')
                    out += self.block(v['branches'][b]['statements'] + rest, cont, ind + 4,
                                      fname, loops)
                out.append(pad + '| _ => do')
                out += self.block(v['branches'][data['fallback']]['statements'] + rest, cont,
                                  ind + 4, fname, loops)
                return out
            else:
                raise Unsupported(f'statement {key}')
        out += [pad + c for c in ([cont] if isinstance(cont, str) else cont)]
        return out

    def function(self, f):
        path = path_of(f['item_meta']['name'])
        fname = path[-1]
        body = f['body']['Structured']['body']['statements']
        lines = self.block(body, 'ok m', 2, fname, [])
        self.defs.append(
            doc(f'`{"::".join(path)}`, translated from Charon\'s LLBC.')
            + sig(f'def {fname} (fr : ℕ) (m : Mem)', 'Result Mem') + '\n' + '\n'.join(lines) + '\n')


    def split(self, f):
        """The function with each call at the top of its body a step of its own: its code
        between calls as functions on its frame, passed as a value from one to the next, and a
        program running them and the calls in turn."""
        path = path_of(f['item_meta']['name'])
        fname = path[-1]
        body = f['body']['Structured']['body']['statements']
        cuts = [i for i, st in enumerate(body) if self.crate_callee(st)]
        if not cuts:
            return
        self.ret = 'ok (m.frame fr, m.clear fr)'
        starts = [0] + [i + 1 for i in cuts]
        ends = cuts + [len(body)]
        prog = []
        for j, (a, b) in enumerate(zip(starts, ends)):
            seg = f'{fname}_seg{j}'
            lines = ['  let m := m.restore fr s']
            if j > 0:
                lines += ['  ' + l for l in self.write(body[a - 1]['kind']['Call']['call']['dest'],
                                                       ([], 'r'))]
            if b < len(body):
                args = []
                cont = []
                for o in body[b]['kind']['Call']['call']['args']:
                    pre, v = self.operand(o)
                    cont += pre
                    args.append(v)
                cont.append(f'ok ((m.frame fr, [{", ".join(args)}]), m.clear fr)')
                ty = 'Result ((Frame × List Val) × Mem)'
            else:
                cont = ['ok (m.frame fr, m.clear fr)']
                ty = 'Result (Frame × Mem)'
            lines += self.block(body[a:b], cont, 2, seg, [])
            params = '(fr : ℕ) (s : Frame)' + (' (r : Val)' if j > 0 else '')
            self.defs.append(
                doc(f'`{"::".join(path)}`, from its {"start" if j == 0 else f"call {j}"} to '
                    f'{"its call " + str(j + 1) if b < len(body) else "its end"}.')
                + sig(f'def {seg} {params} (m : Mem)', ty) + '\n' + '\n'.join(lines) + '\n')
            args = 's' if j == 0 else 'x.1 r'
            if b < len(body):
                prog += [f'  let x ← ofRust ({seg} fr {args})',
                         f'  let r ← ofRust (callFn {self.crate_callee(body[b])} (fr + 1) x.2)']
            else:
                prog.append(f'  ofRust ({seg} fr {args})')
        self.ret = 'ok m'
        self.defs.append(
            doc(f'`{"::".join(path)}` as a program: its code between calls as steps, each call '
                'a step of its own.')
            + sig(f'noncomputable def {fname}_prog (fr : ℕ) (s : Frame)',
                  'RGAlgebra.Comp (K Mem) Frame')
            + '\n'
            + '\n'.join(prog) + '\n')
        if '.'.join(path) in self.aeneas:
            return
        spec = []
        for l in prog:
            m = re.match(r'(  let r ← ofRust \(callFn )(\S+) \(fr \+ 1\) x\.2\)$', l)
            if m and f'{self.crate["crate_name"]}.{m.group(2)}' in self.aeneas:
                l = f'  let r ← ofRust ({m.group(2)}_lift x.2)'
            spec.append(l)
        self.defs.append(
            doc(f'The mixed specification of `{"::".join(path)}`: its own code between calls, '
                'Aeneas\'s translation for the calls it translated.')
            + sig(f'noncomputable def {fname}_spec (fr : ℕ) (s : Frame)',
                  'RGAlgebra.Comp (K Mem) Frame')
            + '\n'
            + '\n'.join(spec) + '\n')


U32_TY = {'Scalar': {'Integer': {'Unsigned': 'U32'}}}

# `--stmt`: library functions, by their path, as a term (`pure`) or a step (`step`), from their
# arguments and the type of their result.
LIBRARY = {
    ('core', 'slice', 'len'): ('pure', '{0}.len'),
    ('core', 'slice', 'as_mut_ptr'): ('pure', '{0}.ptr'),
    ('core', 'slice', 'as_ptr'): ('pure', '{0}.ptr'),
    ('core', 'slice', 'raw', 'from_raw_parts_mut'): ('pure', 'Sl.mk {0} {1}'),
    ('core', 'slice', 'raw', 'from_raw_parts'): ('pure', 'Sl.mk {0} {1}'),
    ('core', 'ptr', 'mut_ptr', 'add'): ('pure', 'Ptr.add {0} {1}'),
    ('core', 'ptr', 'const_ptr', 'add'): ('pure', 'Ptr.add {0} {1}'),
    # `SliceIndex::index(i, s)`: the index first.
    ('core', 'slice', 'index', 'index'): ('step', 'check (Sl.index {1} {0})'),
    ('core', 'slice', 'index', 'index_mut'): ('step', 'check (Sl.index {1} {0})'),
    ('core', 'num', 'wrapping_add'): ('pure', 'core.num.{ty}.wrapping_add {0} {1}'),
}


class StmtEmitter(Emitter):
    """`--stmt`: each function as a program with one step for each statement that reads or
    writes memory or may panic. Locals are Lean variables, typed: only memory through pointers
    is shared; a local assigned in a loop and before it is a `let mut`. Loops are `repeat`, with
    `break` and `continue`; a branch takes the statements after it. A local whose address is
    taken is not supported, nor a loop left from an inner one."""

    def __init__(self, crate, table, types, aeneas=None):
        super().__init__(crate, table, types, aeneas)
        self.locals = {}  # the current function's local types, by index

    def lean_type(self, ty):
        ty = self.T(ty)
        if 'Scalar' in ty:
            sc = ty['Scalar']
            if sc == 'Bool':
                return 'Bool'
            if isinstance(sc, dict) and sc.get('Integer', {}).get('Unsigned') in ('U32', 'Usize'):
                return sc['Integer']['Unsigned']
        if 'Ref' in ty or 'RawPtr' in ty:
            inner = self.T((ty.get('Ref') or ty.get('RawPtr'))[1 if 'Ref' in ty else 0])
            if inner == U32_TY:
                return 'Ptr'
            if 'Slice' in inner and self.T(inner['Slice'][0]) == U32_TY:
                return 'Sl'
        if ty.get('Adt', {}).get('builtin') == 'Tuple':
            ts = [self.lean_type(t) for t in ty['Adt']['generics']['types']]
            return '(' + ' × '.join(ts) + ')' if ts else 'Unit'
        raise Unsupported(f'type {json.dumps(ty)[:120]}')

    def place(self, place):
        """A place: `('local', k)`, `('deref', k)`, the cell local `k` points to, or
        `('field', k, i)`, field `i` of the tuple in local `k`."""
        k = self.R(place)['kind']
        if 'Local' in k:
            return 'local', k['Local']
        if 'Projection' in k:
            inner, proj = k['Projection']
            ik = self.R(inner)['kind']
            if 'Local' in ik and proj == 'Deref':
                return 'deref', ik['Local']
            if 'Local' in ik and isinstance(proj, dict) and 'Field' in proj:
                return 'field', ik['Local'], proj['Field'][1]
        raise Unsupported(f'place {json.dumps(k)[:120]}')

    def term(self, op):
        """An operand that does not touch memory, as a term."""
        op = self.R(op)
        if 'Copy' in op or 'Move' in op:
            pl = self.place(op.get('Copy') or op.get('Move'))
            if pl[0] == 'local':
                return f'l{pl[1]}'
            if pl[0] == 'field':
                n = self.locals[pl[1]].count(' × ') + 1
                i = pl[2]
                return f'l{pl[1]}' + '.2' * i + ('.1' if i < n - 1 else '')
            raise Unsupported('a read of memory inside an expression')
        if 'Const' in op:
            c = self.R(op['Const'])
            kind = self.R(c[0]) if isinstance(c, list) else c
            if 'Integer' in kind:
                sign, (ty, n) = next(iter(kind['Integer'].items()))
                if sign == 'Unsigned' and ty in ('U32', 'Usize'):
                    return f'{n}#{ty.lower()}'
            if 'Bool' in kind:
                return 'true' if kind['Bool'] else 'false'
        raise Unsupported(f'operand {json.dumps(op)[:120]}')

    def rhs(self, rv):
        """An rvalue: `('pure', term)`, or `('step', f)` for `exec f`."""
        rv = self.R(rv)
        if 'Use' in rv:
            op = self.R(rv['Use'][0])
            if 'Copy' in op or 'Move' in op:
                pl = self.place(op.get('Copy') or op.get('Move'))
                if pl[0] == 'deref':
                    return 'step', f'load32 l{pl[1]}'
            return 'pure', self.term(op)
        if 'BinaryOp' in rv:
            op, a, b = rv['BinaryOp']
            x, y = self.term(a), self.term(b)
            if isinstance(op, dict) and next(iter(op.values())) == 'Panic':
                sym = {'Add': '+', 'Sub': '-', 'Mul': '*', 'Div': '/'}.get(next(iter(op)))
                if sym:
                    return 'step', f'check ({x} {sym} {y})'
            cmps = {'Lt': '<', 'Le': '≤', 'Gt': '>', 'Ge': '≥'}
            cmp = cmps.get(op) if isinstance(op, str) else None
            if cmp:
                return 'pure', f'decide ({x}.val {cmp} {y}.val)'
            if op in ('Eq', 'Ne'):
                return 'pure', f'decide ({x} {"=" if op == "Eq" else "≠"} {y})'
            raise Unsupported(f'binary op {json.dumps(op)}')
        if 'RawPtr' in rv or 'Ref' in rv:
            pl = self.place((rv.get('RawPtr') or rv.get('Ref'))['place'])
            if pl[0] == 'deref':
                return 'pure', f'l{pl[1]}'
            raise Unsupported('the address of a local')
        if 'Aggregate' in rv:
            kind, ops = rv['Aggregate']
            if not ops:
                return 'pure', '()'
            if kind.get('Adt', [{}])[0].get('builtin') == 'Tuple':
                return 'pure', '(' + ', '.join(self.term(o) for o in ops) + ')'
        raise Unsupported(f'rvalue {json.dumps(rv)[:120]}')

    def crate_fun(self, c):
        """The function of the crate a call calls, or `None` for a library function."""
        fid = c['func']['Regular']['kind']['Fun']
        f = self.funs[fid]
        path = path_of(f['item_meta']['name'])
        if path[0] == self.crate['crate_name'] and isinstance(f.get('body'), dict):
            return f, path
        return None

    def library(self, c):
        """A call of a library function: `(how, term)` as for `rhs`."""
        path = path_of(self.funs[c['func']['Regular']['kind']['Fun']]['item_meta']['name'])
        if path not in LIBRARY:
            raise Unsupported(f'call to {"::".join(path)}')
        how, t = LIBRARY[path]
        dest = self.place(c['dest'])
        ty = self.locals[dest[1]] if dest[0] == 'local' else ''
        return how, t.format(*[self.term(o) for o in c['args']], ty=ty)

    def mutated(self, body):
        """The locals assigned inside a loop and also before it: Lean's `let mut`."""
        paths = {}

        def walk(stmts, path):
            for st in stmts:
                k = st['kind']
                if not isinstance(k, dict):
                    continue
                key, v = next(iter(k.items()))
                dest = (v[0] if key == 'Assign' else v['call']['dest'] if key == 'Call'
                        else None)
                if dest is not None and 'Local' in self.R(dest)['kind']:
                    paths.setdefault(self.R(dest)['kind']['Local'], []).append(path)
                if key == 'Loop':
                    walk(v['statements'], path + (st['id'],))
                if key == 'Switch':
                    for b in v['branches']:
                        walk(b['statements'], path)
        walk(body, ())
        return {k for k, ps in paths.items()
                if any(len(p) < len(q) and q[:len(p)] == p for p in ps for q in ps)}

    def assign(self, d, how, t, declared):
        """`l{d}` given a term (`pure`), the result of a step (`step`), or of a call
        (`bind`)."""
        rhs = {'pure': f':= {t}', 'step': f'← exec ({t})', 'bind': f'← {t}'}[how]
        if d in self.mut and d in declared:
            return f'l{d} {rhs}'
        declared.add(d)
        return f'{"let mut" if d in self.mut else "let"} l{d} {rhs}'

    def block(self, stmts, spec, ind, declared, in_loop):
        """The statements as lines of a `do` block; a branch takes the statements after it."""
        out = []
        pad = ' ' * ind
        for i, st in enumerate(stmts):
            k = st['kind']
            if k == 'Return':
                out.append(pad + ('return l0' if in_loop else 'pure l0'))
                return out
            key = next(iter(k))
            v = k[key]
            if key in ('StorageLive', 'StorageDead', 'Borrowck'):
                continue
            if key == 'Assign':
                pl = self.place(v[0])
                how, t = self.rhs(v[1])
                if pl[0] == 'local':
                    out.append(pad + self.assign(pl[1], how, t, declared))
                elif pl[0] == 'deref':
                    if how == 'step':
                        out.append(pad + f'let x ← exec ({t})')
                        t = 'x'
                    out.append(pad + f'exec (store32 l{pl[1]} {t})')
                else:
                    raise Unsupported('an assignment to a field')
            elif key == 'Assert':
                a = v['assert']
                out.append(pad + f'exec (check (assertB {self.term(a["cond"])} '
                           f'{"true" if a["expected"] else "false"}))')
            elif key == 'Call':
                c = v['call']
                pl = self.place(c['dest'])
                if pl[0] != 'local':
                    raise Unsupported('a call into memory')
                cf = self.crate_fun(c)
                if cf is None:
                    out.append(pad + self.assign(pl[1], *self.library(c), declared))
                    continue
                f, path = cf
                args = [self.term(o) for o in c['args']]
                if spec and '.'.join(path) in self.aeneas:
                    tys = [self.lean_type(t) for t in f['signature']['inputs']]
                    ptrs = [a for a, t in zip(args, tys) if t == 'Ptr']
                    cells = ([f'[{", ".join(ptrs)}]'] if ptrs else []) + [
                        f'{a}.cells' for a, t in zip(args, tys) if t == 'Sl']
                    own = f'({" ++ ".join(cells)})' if len(cells) > 1 else cells[0]
                    call = f'owning {own} ({path[-1]}_lift {" ".join(args)})'
                else:
                    call = f'{path[-1]}_prog {" ".join(args)}'
                out.append(pad + self.assign(pl[1], 'bind', call, declared))
            elif key == 'Loop':
                out.append(pad + 'repeat')
                out += self.block(v['statements'], spec, ind + 2, set(declared), True)
            elif key in ('Break', 'Continue'):
                if v != 0:
                    raise Unsupported(f'{key} out of an outer loop')
                out.append(pad + key.lower())
                return out
            elif key == 'Switch':
                data = v['data']
                scrut = data['scrutinee']
                c = self.term(scrut['Value'] if 'Value' in scrut else scrut)
                if len(data['branches']) != 1:
                    raise Unsupported('a switch other than an `if`')
                val, b = data['branches'][0]
                lit = self.R(val)
                lit = self.R(lit[0]) if isinstance(lit, list) else lit
                if 'Bool' not in lit:
                    raise Unsupported('a switch on other than a boolean')
                rest = stmts[i + 1:]
                hit = v['branches'][b]['statements'] + rest
                miss = v['branches'][data['fallback']]['statements'] + rest
                yes, no = (hit, miss) if lit['Bool'] else (miss, hit)
                out.append(pad + f'if {c} then')
                out += self.block(yes, spec, ind + 2, set(declared), in_loop)
                out.append(pad + 'else')
                out += self.block(no, spec, ind + 2, set(declared), in_loop)
                return out
            else:
                raise Unsupported(f'statement {key}')
        return out

    def calls_translated(self, f):
        body = f['body']['Structured']['body']['statements']
        for st in body:
            k = st['kind']
            if isinstance(k, dict) and 'Call' in k:
                cf = self.crate_fun(k['Call']['call'])
                if cf and '.'.join(cf[1]) in self.aeneas:
                    return True
        return False

    def function(self, f):
        path = path_of(f['item_meta']['name'])
        fname = path[-1]
        locs = f['body']['Structured']['locals']
        self.locals = {l['index']: self.lean_type(l['ty']) for l in locs['locals']}
        params = ' '.join(f'(l{i} : {self.locals[i]})' for i in range(1, locs['arg_count'] + 1))
        ret = self.locals[0]
        body = f['body']['Structured']['body']['statements']
        self.mut = self.mutated(body)
        for spec in (False, True):
            if spec and ('.'.join(path) in self.aeneas or not self.calls_translated(f)):
                continue
            params_mut = [i for i in range(1, locs['arg_count'] + 1) if i in self.mut]
            lines = [f'  let mut l{i} := l{i}' for i in params_mut]
            lines += self.block(body, spec, 2, set(params_mut), False)
            name = f'{fname}_spec' if spec else f'{fname}_prog'
            text = (f'The mixed specification of `{"::".join(path)}`: its own statements, and '
                    'for each call of a function Aeneas translated, Aeneas\'s translation, run '
                    'on the cells passed to it, owning them.' if spec else
                    f'`{"::".join(path)}`, one step for each statement of Charon\'s LLBC that '
                    'reads or writes memory or may panic.')
            self.defs.append(doc(text) + sig(f'noncomputable def {name} {params}',
                                             f'RGAlgebra.Comp C {ret}') + '\n'
                             + '\n'.join(lines) + '\n')

    def lift(self, f):
        """Aeneas's translation of `f` run on the cells its references point to."""
        path = path_of(f['item_meta']['name'])
        name = '.'.join(path)
        if name not in self.aeneas:
            return
        sig_ = f['signature']
        if self.lean_type(sig_['output']) != 'Unit':
            raise Unsupported(f'result of {name}')
        if [self.lean_type(t) for t in sig_['inputs']] == ['Sl']:
            if self.T(sig_['inputs'][0])['Ref'][2] != 'Mut':
                raise Unsupported(f'parameter of {name}')
            self.defs.insert(0,
                doc(f'`{"::".join(path)}`: Aeneas\'s translation, run on the cells of the slice '
                    'it is given.')
                + f'noncomputable def {path[-1]}_lift (p0 : Sl) : Mem → Result (Unit × Mem) :=\n'
                + f'  liftSl {name} p0\n')
            return
        kinds = [self.param(t) for t in sig_['inputs']]
        lines, xs, ps = [], [], []
        for i, k in enumerate(kinds):
            if k == 'mut':
                ps.append(f'(p{i} : Ptr)')
                lines.append(f'let (x{i}, m) ← load32 p{i} m')
            else:
                ps.append(f'(x{i} : U32)')
            xs.append(f'x{i}')
        muts = [i for i, k in enumerate(kinds) if k == 'mut']
        lines.append(f'let r ← {name} {" ".join(xs)}')
        for j, i in enumerate(muts):
            proj = 'r' if len(muts) == 1 else 'r' + '.2' * j + ('.1' if j < len(muts) - 1 else '')
            last = j == len(muts) - 1
            lines.append(f'store32 p{i} {proj} m' if last else
                         f'let ((), m) ← store32 p{i} {proj} m')
        self.defs.insert(0,
            doc(f'`{"::".join(path)}`: Aeneas\'s translation, run on the cells its references '
                'point to.')
            + f'def {path[-1]}_lift {" ".join(ps)} (m : Mem) : Result (Unit × Mem) := do\n'
            + '\n'.join('  ' + l for l in lines) + '\n')


def stmt_main(argv):
    crate, table, types = load(argv[1])
    module = argv[2]
    name = crate['crate_name']
    aeneas, aeneas_module = None, None
    if '--aeneas' in argv:
        i = argv.index('--aeneas')
        aeneas, aeneas_module = aeneas_translated(argv[i + 1]), argv[i + 2]
    em = StmtEmitter(crate, table, types, aeneas)
    funs = [f for f in crate['fun_decls'] if f and path_of(f['item_meta']['name'])[0] == name
            and isinstance(f.get('body'), dict)]
    for f in funs:
        em.function(f)
    for f in reversed(funs):
        em.lift(f)
    print(f'-- THIS FILE WAS GENERATED BY llbc2lean.py --stmt FROM {argv[1].split("/")[-1]}')
    print('import RGAeneasHeap.Stmt' + (f'\nimport {aeneas_module}' if aeneas_module else '')
          + '\n')
    print('open Aeneas Aeneas.Std Result RGAeneas RGAeneas.Heap\n')
    print('set_option linter.unusedVariables false\n')
    print(f'namespace {module}\n')
    print('variable {C : Type} [RGAlgebra.RelyGuaranteeAlgebra C] [RGAlgebra.Tests C (Set Mem)]\n'
          '  [RGAlgebra.SyncSteps C Mem]\n')
    print('\n'.join(em.defs))
    print(f'end {module}')


def main():
    if '--stmt' in sys.argv:
        return stmt_main([a for a in sys.argv if a != '--stmt'])
    crate, table, types = load(sys.argv[1])
    module = sys.argv[2]
    name = crate['crate_name']
    aeneas, aeneas_module = None, None
    if '--aeneas' in sys.argv:
        i = sys.argv.index('--aeneas')
        aeneas, aeneas_module = aeneas_translated(sys.argv[i + 1]), sys.argv[i + 2]
    em = Emitter(crate, table, types, aeneas)
    for f in crate['fun_decls']:
        if f and path_of(f['item_meta']['name'])[0] == name and f.get('body'):
            em.function(f)
    split = [f for f in crate['fun_decls']
             if f and path_of(f['item_meta']['name'])[0] == name and f.get('body')]
    atomic = len(em.defs)
    for f in split:
        em.lift(f)
    for f in split:
        em.split(f)
    print(f'-- THIS FILE WAS GENERATED BY llbc2lean.py FROM {sys.argv[1].split("/")[-1]}')
    print('import RGAeneasHeap.Mem\nimport RGAeneas.Step'
          + (f'\nimport {aeneas_module}' if aeneas_module else '') + '\n')
    print('open Aeneas Aeneas.Std Result RGAeneas RGAeneas.Heap\n')
    print(f'namespace {module}\n')
    print('\n'.join(em.defs[:atomic]))
    if len(em.defs) > atomic:
        print('/-! ### Aeneas\'s translations on memory, and programs split at calls -/\n')
        print('variable {K : Type → Type} [∀ σ, RGAlgebra.RelyGuaranteeAlgebra (K σ)]\n'
              '  [∀ σ, RGAlgebra.Tests (K σ) (Set σ)] [∀ σ, RGAlgebra.SyncSteps (K σ) σ]\n')
        print('\n'.join(em.defs[atomic:]))
    print(f'end {module}')


if __name__ == '__main__':
    main()
