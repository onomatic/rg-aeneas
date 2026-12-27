import RGAeneasTest.Spike.Low
import RGAeneasTest.Spike.Mir

/-!
# Spike: lowering MIR to the neutral level

MIR is lowered to the neutral level's graphs (`lower`), where it meets what the backends lift to,
as C and the binary meet in seL4's GraphLang. Local `i` lives in variables `2i` and `2i+1` (two
for the pair a checked addition returns); a statement is one node, block `b`'s `j`-th at address
`Nat.pair b j`; `assert` is a branch to a call of the panic, `return` a step to `ret`.

**One theorem for every body** (`run_sim`): where the body is well formed, its lowering does what
it does, on memory as the bytes say (`absMem`), panics and undefined behaviour included. So the gap
between MIR's typed cells and the bytes is crossed once, here, and not for each function. Its one
assumption is that the cells' bytes lie apart (`Apart`).

Well formed is a check, evaluated for each body (`checkBody`): locals have types (`Ty`: `u32`,
`bool`, pointers to `u32` cells, and the pair a checked addition returns), every statement and
terminator is typed, and every local read has been written, per a certificate of the locals
written on entry to each block. So in a well-formed body the only undefined behaviour is in
memory: a cell not live, where the neutral level's bytes are not mapped.
-/

open Aeneas Aeneas.Std Result RGAeneas.Heap

namespace RGAeneasTest.Spike.Lower

open Mir (MVal Place Operand Rvalue Stmt Term Block Body MState)

/-! ### Types, and the check -/

/-- A local's type. -/
inductive Ty where
  | unit
  | bool
  | u32
  /-- A pointer to a `u32` cell. -/
  | ptr
  /-- What a checked addition of `u32`s returns. -/
  | u32bool
deriving DecidableEq

/-- The variables of local `i`. -/
def v0 (i : ℕ) : ℕ := 2 * i
def v1 (i : ℕ) : ℕ := 2 * i + 1

/-- A place's type, for a place read without memory: a local that is not a pair, written; or a
field of one that is. -/
def placeTy (Γ : ℕ → Ty) (D : List ℕ) : Place → Option Ty
  | .loc i => if i ∈ D ∧ Γ i ≠ .u32bool then some (Γ i) else none
  | .field i k =>
    if i ∈ D ∧ Γ i = .u32bool then (if k = 0 then some .u32 else if k = 1 then some .bool else none)
    else none
  | .deref _ => none

/-- An operand's type, for an operand read without memory. -/
def pureTy (Γ : ℕ → Ty) (D : List ℕ) : Operand → Option Ty
  | .copy p => placeTy Γ D p
  | .move p => placeTy Γ D p
  | .constU32 _ => some .u32
  | .constUnit => some .unit

/-- The local an operand reads the cell of, if it does. -/
def derefOf : Operand → Option ℕ
  | .copy (.deref i) => some i
  | .move (.deref i) => some i
  | .copy (.loc _) | .copy (.field _ _) | .move (.loc _) | .move (.field _ _) | .constU32 _
  | .constUnit => none

/-- A statement's check, from the locals written before it to those written after it. -/
def checkStmt (Γ : ℕ → Ty) (D : List ℕ) : Stmt → Option (List ℕ)
  | .storageLive _ => some D
  | .storageDead i => some (D.filter (· ≠ i))
  | .assign (.loc d) (.use o) => match derefOf o with
    | some i => if i ∈ D ∧ Γ i = .ptr ∧ Γ d = .u32 then some (d :: D) else none
    | none => if pureTy Γ D o = some (Γ d) then some (d :: D) else none
  | .assign (.loc d) (.checkedAdd a b) =>
    if pureTy Γ D a = some .u32 ∧ pureTy Γ D b = some .u32 ∧ Γ d = .u32bool then some (d :: D)
    else none
  | .assign (.deref i) (.use o) =>
    if i ∈ D ∧ Γ i = .ptr ∧ pureTy Γ D o = some .u32 then some D else none
  | .assign (.deref _) (.checkedAdd _ _) => none
  | .assign (.field _ _) _ => none

/-- A block's statements' check. -/
def checkStmts (Γ : ℕ → Ty) : List ℕ → List Stmt → Option (List ℕ)
  | D, [] => some D
  | D, st :: sts => match checkStmt Γ D st with
    | some D' => checkStmts Γ D' sts
    | none => none

/-- The symbol that panics with a kind, if one does. -/
def panicSym : Error → Option String
  | .integerOverflow => some "core::panicking::panic_const::panic_const_add_overflow"
  | _ => none

theorem panicOf_panicSym {e : Error} {sym : String} (h : panicSym e = some sym) :
    Low.panicOf sym = some e := by
  cases e <;> simp only [panicSym, reduceCtorEq] at h
  obtain rfl := Option.some.inj h
  rfl

/-- A terminator's check, with the locals written on entry to each block. -/
def checkTerm (Γ : ℕ → Ty) (D : List ℕ) (Dentry : ℕ → List ℕ) : Term → Bool
  | .ret => true
  | .assertFalse o e t =>
    decide (pureTy Γ D o = some .bool) && (Dentry t).all (fun x => decide (x ∈ D)) &&
      (panicSym e).isSome

/-- **A body's check**: each block's statements and terminator, from the locals written on entry
to it. -/
def checkBody (Γ : ℕ → Ty) (Dentry : ℕ → List ℕ) (B : Body) : Bool :=
  (List.range B.length).all fun b => match B[b]? with
    | some blk => match checkStmts Γ (Dentry b) blk.stmts with
      | some D => checkTerm Γ D Dentry blk.term
      | none => false
    | none => false

theorem checkBody_spec {Γ : ℕ → Ty} {Dentry : ℕ → List ℕ} {B : Body}
    (h : checkBody Γ Dentry B = true) {b : ℕ} {blk : Block} (hb : B[b]? = some blk) :
    ∃ D, checkStmts Γ (Dentry b) blk.stmts = some D ∧ checkTerm Γ D Dentry blk.term = true := by
  have hlt : b < B.length := (List.getElem?_eq_some_iff.mp hb).1
  have := List.all_eq_true.mp h b (List.mem_range.mpr hlt)
  simp only [hb] at this
  split at this
  · exact ⟨_, ‹_›, this⟩
  · cases this

/-! ### The lowering -/

/-- A place's expression, for a place read without memory. -/
def placeExpr : Place → Low.Expr
  | .loc i => .var (v0 i)
  | .field i k => .var (2 * i + k)
  | .deref _ => .const 0

/-- An operand's expression, for an operand read without memory. -/
def opExpr : Operand → Low.Expr
  | .copy p => placeExpr p
  | .move p => placeExpr p
  | .constU32 n => .const (n.bv.setWidth 64)
  | .constUnit => .const 0

/-- A statement's node, continuing to `t`. -/
def lowerStmt (st : Stmt) (t : Low.Target) : Low.Node :=
  match st with
  | .assign (.loc d) (.use o) => match derefOf o with
    | some i => .load32 (v0 d) (.var (v0 i)) t
    | none => .basic [(v0 d, opExpr o)] t
  | .assign (.loc d) (.checkedAdd a b) =>
    .basic [(v0 d, .add32 (opExpr a) (opExpr b)), (v1 d, .carry32 (opExpr a) (opExpr b))] t
  | .assign (.deref i) (.use o) => .store32 (.var (v0 i)) (opExpr o) t
  | .assign (.deref _) (.checkedAdd _ _) | .assign (.field _ _) _ | .storageLive _
  | .storageDead _ => .basic [] t

/-- Block `b`'s `j`-th node: its statements, then its terminator, then for an `assert` the call
of the panic. -/
def lowerBlock (b : ℕ) (blk : Block) (j : ℕ) : Option Low.Node :=
  if h : j < blk.stmts.length then some (lowerStmt blk.stmts[j] (.node (Nat.pair b (j + 1))))
  else if j = blk.stmts.length then
    match blk.term with
    | .ret => some (.basic [] .ret)
    | .assertFalse o _ t =>
      some (.cond (opExpr o) (.node (Nat.pair b (j + 1))) (.node (Nat.pair t 0)))
  else if j = blk.stmts.length + 1 then
    match blk.term with
    | .ret => none
    | .assertFalse _ e _ => some (.call ((panicSym e).getD "") [] [] .err)
  else none

/-- **A body, lowered**, with its parameters' locals. -/
def lower (B : Body) (params : List ℕ) : Low.Fn where
  params := params.map v0
  rets := []
  entry := Nat.pair 0 0
  nodes n := match B[n.unpair.1]? with
    | some blk => lowerBlock n.unpair.1 blk n.unpair.2
    | none => none

theorem lowerStmt_ne_call (st : Stmt) (t : Low.Target) :
    ∀ g a r t', lowerStmt st t ≠ .call g a r t' := by
  intro g a r t' h
  unfold lowerStmt at h
  split at h <;> (try split at h) <;> cases h

/-! ### What the bytes say, and the invariant -/

/-- What the bytes say the cells hold: each cell of `S`, at its address, the `u32` its four bytes
encode, if they are mapped. -/
def absMem (S : Finset Ptr) (addr : Ptr → Low.Addr) (m : Low.PMem) : Mem := fun q =>
  if q ∈ S then (Low.read32 m (addr q)).map fun v => .u32 ⟨v⟩ else none

variable {S : Finset Ptr} {addr : Ptr → Low.Addr} {Γ : ℕ → Ty}

theorem absMem_of_mem (hp : p ∈ S) (m : Low.PMem) :
    absMem S addr m p = (Low.read32 m (addr p)).map fun v => .u32 ⟨v⟩ := by
  simp [absMem, hp]

/-- Writing a cell's bytes writes the cell, the cells' bytes lying apart. -/
theorem absMem_write (hS : ∀ p ∈ S, ∀ q ∈ S, q ≠ p → Low.Apart (addr p) (addr q))
    {m m' : Low.PMem} {p : Ptr} (hp : p ∈ S) {v : BitVec 32}
    (hw : Low.write32 m (addr p) v = some m') :
    absMem S addr m' = Function.update (absMem S addr m) p (some (.u32 ⟨v⟩)) := by
  funext q
  by_cases hq : q = p
  · subst hq
    simp [absMem, hp, Low.read32_write32_same hw]
  · rw [Function.update_of_ne hq]
    by_cases hqS : q ∈ S
    · simp [absMem, hqS, Low.read32_write32_apart (hS p hp q hqS hq) hw]
    · simp [absMem, hqS]

variable (S addr) in
/-- A value of a type that is not a pair, and its variable. -/
def EncV : Ty → MVal → Low.Word → Prop
  | .unit, w, _ => w = .val .unit
  | .bool, w, x => ∃ b : Bool, w = .val (.bool b) ∧ x = if b then 1 else 0
  | .u32, w, x => ∃ v : U32, w = .val (.u32 v) ∧ x = v.bv.setWidth 64
  | .ptr, w, x => ∃ p ∈ S, w = .val (.ptr p) ∧ x = addr p
  | .u32bool, _, _ => False

variable (S addr) in
/-- A local's value, of its type, and its variables. -/
def Enc (τ : Ty) (w : Option MVal) (x y : Low.Word) : Prop :=
  if τ = .u32bool then
    ∃ (a : U32) (b : Bool), w = some (.pair (.val (.u32 a)) (.val (.bool b))) ∧
      x = a.bv.setWidth 64 ∧ y = if b then 1 else 0
  else ∃ w', w = some w' ∧ EncV S addr τ w' x

theorem enc_of_ne {τ : Ty} (hne : τ ≠ .u32bool) {w : Option MVal} {x y : Low.Word} :
    Enc S addr τ w x y ↔ ∃ w', w = some w' ∧ EncV S addr τ w' x := by
  simp [Enc, hne]

theorem enc_pair {w : Option MVal} {x y : Low.Word} :
    Enc S addr .u32bool w x y ↔ ∃ (a : U32) (b : Bool),
      w = some (.pair (.val (.u32 a)) (.val (.bool b))) ∧ x = a.bv.setWidth 64 ∧
        y = if b then 1 else 0 := by
  simp [Enc]

variable (S addr Γ) in
/-- **The invariant**: memory is what the bytes say, and each local written holds a value of its
type, in its variables. -/
def Inv (D : List ℕ) (σ : Low.State) (t : MState) : Prop :=
  t.mem = absMem S addr σ.mem ∧
    ∀ i ∈ D, Enc S addr (Γ i) (t.locals i) (σ.vars (v0 i)) (σ.vars (v1 i))

theorem Inv.mono {D D₂ : List ℕ} {σ : Low.State} {t : MState} (hI : Inv S addr Γ D σ t)
    (h : ∀ x ∈ D₂, x ∈ D) : Inv S addr Γ D₂ σ t :=
  ⟨hI.1, fun i hi => hI.2 i (h i hi)⟩

/-- Writing a local, and its variables. -/
theorem Inv.set {D : List ℕ} {σ : Low.State} {t : MState} (hI : Inv S addr Γ D σ t) {d : ℕ}
    {w : MVal} {x y : Low.Word} (he : Enc S addr (Γ d) (some w) x y) :
    Inv S addr Γ (d :: D)
      { σ with vars := Function.update (Function.update σ.vars (v1 d) y) (v0 d) x }
      { t with locals := Function.update t.locals d (some w) } := by
  refine ⟨hI.1, fun i hi => ?_⟩
  by_cases hid : i = d
  · subst hid
    simpa [v0, v1] using he
  · have hi' : i ∈ D := by simpa [hid] using hi
    have h0 : v0 i ≠ v0 d := by simp only [v0]; omega
    have h1 : v1 i ≠ v0 d := by simp only [v0, v1]; omega
    have h2 : v0 i ≠ v1 d := by simp only [v0, v1]; omega
    have h3 : v1 i ≠ v1 d := by simp only [v1]; omega
    simpa [Function.update_of_ne hid, Function.update_of_ne h0, Function.update_of_ne h1,
      Function.update_of_ne h2, Function.update_of_ne h3] using hI.2 i hi'

/-- Writing a local that is not a pair, and its variable. -/
theorem Inv.set1 {D : List ℕ} {σ : Low.State} {t : MState} (hI : Inv S addr Γ D σ t) {d : ℕ}
    {w : MVal} {x : Low.Word} (hne : Γ d ≠ .u32bool) (he : EncV S addr (Γ d) w x) :
    Inv S addr Γ (d :: D) { σ with vars := Function.update σ.vars (v0 d) x }
      { t with locals := Function.update t.locals d (some w) } := by
  have := hI.set (d := d) (w := w) (x := x) (y := σ.vars (v1 d))
    ((enc_of_ne hne).mpr ⟨w, rfl, he⟩)
  rwa [Function.update_eq_self] at this

/-! ### One statement -/

/-- **A pure operand**: the MIR reads a value of its type, which its expression encodes. -/
theorem operand_pure {D : List ℕ} {σ : Low.State} {t : MState} (hI : Inv S addr Γ D σ t)
    {o : Operand} {τ : Ty} (h : pureTy Γ D o = some τ) :
    ∃ w, Mir.operand t o = ok w ∧ EncV S addr τ w ((opExpr o).eval σ.vars) := by
  have place : ∀ p, placeTy Γ D p = some τ →
      ∃ w, Mir.read t p = ok w ∧ EncV S addr τ w ((placeExpr p).eval σ.vars) := by
    intro p hp
    cases p with
    | loc i =>
      simp only [placeTy] at hp
      split_ifs at hp with hc
      obtain rfl := Option.some.inj hp
      obtain ⟨w', hw', hv⟩ := (enc_of_ne hc.2).mp (hI.2 i hc.1)
      exact ⟨w', by simp [Mir.read, hw'], by simpa [placeExpr, Low.Expr.eval] using hv⟩
    | field i k =>
      simp only [placeTy] at hp
      by_cases hc : i ∈ D ∧ Γ i = .u32bool
      · simp only [hc.1, hc.2, and_self, ↓reduceIte] at hp
        have he := hI.2 i hc.1
        rw [hc.2, enc_pair] at he
        obtain ⟨a, b, hw, hx, hy⟩ := he
        rcases k with _ | _ | k
        · simp only [↓reduceIte, Option.some.injEq] at hp
          subst hp
          exact ⟨_, by simp [Mir.read, hw], a, rfl,
            by simpa [placeExpr, Low.Expr.eval, v0] using hx⟩
        · simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at hp
          subst hp
          exact ⟨_, by simp [Mir.read, hw], b, rfl,
            by simpa [placeExpr, Low.Expr.eval, v1] using hy⟩
        · simp at hp
      · simp [hc] at hp
    | deref i => simp [placeTy] at hp
  cases o with
  | copy p => exact place p h
  | move p => exact place p h
  | constU32 n =>
    simp only [pureTy, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, n, rfl, rfl⟩
  | constUnit =>
    simp only [pureTy, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, rfl⟩

theorem operand_of_derefOf {o : Operand} {i : ℕ} (h : derefOf o = some i) (t : MState) :
    Mir.operand t o = Mir.read t (.deref i) := by
  cases o with
  | copy p =>
    cases p <;> simp only [derefOf, reduceCtorEq, Option.some.injEq] at h
    subst h
    rfl
  | move p =>
    cases p <;> simp only [derefOf, reduceCtorEq, Option.some.injEq] at h
    subst h
    rfl
  | constU32 _ => simp [derefOf] at h
  | constUnit => simp [derefOf] at h

/-- How a neutral node and a MIR step correspond: both succeed, to states related by `I`, the node
continuing to `nx`; or both are undefined. -/
def StepRel (I : Low.State → MState → Prop) (nx : Low.Target)
    (rl : Result (Low.Target × Low.State)) (rm : Result MState) : Prop :=
  (∃ σ' t', rl = ok (nx, σ') ∧ rm = ok t' ∧ I σ' t') ∨ (rl = fail .undef ∧ rm = fail .undef)

/-- A local holding a pointer: to a cell of `S`, in its variable. -/
theorem ptr_of_inv {D : List ℕ} {σ : Low.State} {t : MState} (hI : Inv S addr Γ D σ t) {i : ℕ}
    (hi : i ∈ D) (hpi : Γ i = .ptr) :
    ∃ p ∈ S, t.locals i = some (.val (.ptr p)) ∧ σ.vars (v0 i) = addr p := by
  obtain ⟨w', hw', hv⟩ := (enc_of_ne (by simp [hpi])).mp (hI.2 i hi)
  rw [hpi] at hv
  obtain ⟨p, hp, rfl, hx⟩ := hv
  exact ⟨p, hp, hw', hx⟩

/-- **One statement**, well typed: its node does what it does. -/
theorem stmt_sim (hS : ∀ p ∈ S, ∀ q ∈ S, q ≠ p → Low.Apart (addr p) (addr q)) {D D' : List ℕ}
    {σ : Low.State} {t : MState} (hI : Inv S addr Γ D σ t) {st : Stmt}
    (h : checkStmt Γ D st = some D') (nx : Low.Target) :
    StepRel (Inv S addr Γ D') nx (Low.step (lowerStmt st nx) σ) (Mir.stmt t st) := by
  cases st with
  | storageLive i =>
    simp only [checkStmt, Option.some.injEq] at h
    subst h
    exact Or.inl ⟨_, t, rfl, rfl, hI⟩
  | storageDead i =>
    simp only [checkStmt, Option.some.injEq] at h
    subst h
    refine Or.inl ⟨_, _, rfl, rfl, hI.1, fun j hj => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hj
    simpa [Low.setVars, Function.update_of_ne hj.2] using hI.2 j hj.1
  | assign p r =>
    cases p with
    | loc d =>
      cases r with
      | use o =>
        cases ho : derefOf o with
        | some i =>
          simp only [checkStmt, ho] at h
          split_ifs at h with hc
          obtain rfl := Option.some.inj h
          obtain ⟨hi, hpi, hd⟩ := hc
          obtain ⟨p, hp, hl, hv⟩ := ptr_of_inv hI hi hpi
          have hm : t.mem p = (Low.read32 σ.mem (addr p)).map fun v => .u32 ⟨v⟩ := by
            rw [hI.1, absMem_of_mem hp]
          cases hr : Low.read32 σ.mem (addr p) with
          | none =>
            right
            constructor
            · simp [lowerStmt, ho, Low.step, Low.Expr.eval, hv, hr]
            · simp [Mir.stmt, Mir.rvalue, operand_of_derefOf ho, Mir.read, hl, hm, hr]
          | some v =>
            left
            refine ⟨{ σ with vars := Function.update σ.vars (v0 d) (v.setWidth 64) },
              { t with locals := Function.update t.locals d (some (.val (.u32 ⟨v⟩))) },
              by simp [lowerStmt, ho, Low.step, Low.Expr.eval, hv, hr],
              by simp [Mir.stmt, Mir.rvalue, operand_of_derefOf ho, Mir.read, Mir.write, hl, hm,
                hr],
              hI.set1 (by simp [hd]) (by rw [hd]; exact ⟨⟨v⟩, rfl, rfl⟩)⟩
        | none =>
          simp only [checkStmt, ho] at h
          split_ifs at h with hc
          obtain rfl := Option.some.inj h
          obtain ⟨w, hw, he⟩ := operand_pure hI hc
          have hne : Γ d ≠ .u32bool := by
            intro e
            rw [e] at he
            exact he
          refine Or.inl ⟨{ σ with vars := Function.update σ.vars (v0 d) ((opExpr o).eval σ.vars) },
            { t with locals := Function.update t.locals d (some w) },
            by simp [lowerStmt, ho, Low.step, Low.setVars],
            by simp [Mir.stmt, Mir.rvalue, hw, Mir.write], hI.set1 hne he⟩
      | checkedAdd a b =>
        simp only [checkStmt] at h
        split_ifs at h with hc
        obtain rfl := Option.some.inj h
        obtain ⟨ha, hb, hd⟩ := hc
        obtain ⟨wa, hwa, va, rfl, hxa⟩ := operand_pure hI ha
        obtain ⟨wb, hwb, vb, rfl, hxb⟩ := operand_pure hI hb
        let x := (Low.Expr.add32 (opExpr a) (opExpr b)).eval σ.vars
        let y := (Low.Expr.carry32 (opExpr a) (opExpr b)).eval σ.vars
        let w : MVal := .pair (.val (.u32 ⟨va.bv + vb.bv⟩))
          (.val (.bool (decide (2 ^ 32 ≤ va.val + vb.val))))
        let vs := Function.update (Function.update σ.vars (v1 d) y) (v0 d) x
        refine Or.inl ⟨{ σ with vars := vs },
          { t with locals := Function.update t.locals d (some w) },
          by simp [lowerStmt, Low.step, Low.setVars]; rfl,
          by simp [Mir.stmt, Mir.rvalue, hwa, hwb, Mir.checkedAdd, Mir.write]; rfl,
          hI.set (by
            rw [hd, enc_pair]
            refine ⟨⟨va.bv + vb.bv⟩, _, rfl, ?_, ?_⟩
            · simp [x, Low.Expr.eval, hxa, hxb]
            · simp [y, Low.Expr.eval, hxa, hxb])⟩
    | deref i =>
      cases r with
      | use o =>
        simp only [checkStmt] at h
        split_ifs at h with hc
        obtain rfl := Option.some.inj h
        obtain ⟨hi, hpi, ho⟩ := hc
        obtain ⟨p, hp, hl, hv⟩ := ptr_of_inv hI hi hpi
        obtain ⟨w, hw, v, rfl, hx⟩ := operand_pure hI ho
        have hm : t.mem p = (Low.read32 σ.mem (addr p)).map fun v => .u32 ⟨v⟩ := by
          rw [hI.1, absMem_of_mem hp]
        cases hr : Low.read32 σ.mem (addr p) with
        | none =>
          right
          constructor
          · simp [lowerStmt, Low.step, Low.Expr.eval, hv, Low.write32, hr]
          · simp [Mir.stmt, Mir.rvalue, hw, Mir.write, hl, hm, hr]
        | some u =>
          obtain ⟨m', hm'⟩ : ∃ m', Low.write32 σ.mem (addr p) v.bv = some m' :=
            ⟨_, by rw [Low.write32, hr]⟩
          left
          refine ⟨{ σ with mem := m' }, { t with mem := Function.update t.mem p (some (.u32 v)) },
            by simp [lowerStmt, Low.step, Low.Expr.eval, hv, hx, hm'],
            by simp [Mir.stmt, Mir.rvalue, hw, Mir.write, hl, hm, hr], ?_, hI.2⟩
          rw [absMem_write hS hp hm', ← hI.1]
      | checkedAdd _ _ => simp [checkStmt] at h
    | field _ _ => simp [checkStmt] at h

/-! ### Blocks, and runs -/

/-- A node that is not a call steps, then runs on. -/
theorem run_node {P : Low.Prog} {f : Low.Fn} {i n : ℕ} {s : Low.State} {nd : Low.Node}
    (h : f.nodes i = some nd) (hnc : ∀ g a r t, nd ≠ .call g a r t) :
    Low.run P (n + 1) f (.node i) s =
      (do let r ← Low.step nd s; Low.run P n f r.1 r.2) := by
  cases nd with
  | call g a r t => exact absurd rfl (hnc g a r t)
  | _ => simp [Low.run, h]

/-- **A block's statements**, well typed: their nodes do what they do. -/
theorem stmts_sim (hS : ∀ p ∈ S, ∀ q ∈ S, q ≠ p → Low.Apart (addr p) (addr q)) {P : Low.Prog}
    {f : Low.Fn} {b : ℕ} :
    ∀ (sts : List Stmt) (j : ℕ) (D D' : List ℕ) (σ : Low.State) (t : MState) (n : ℕ),
    checkStmts Γ D sts = some D' → Inv S addr Γ D σ t →
    (∀ k (hk : k < sts.length), f.nodes (Nat.pair b (j + k)) =
      some (lowerStmt sts[k] (.node (Nat.pair b (j + k + 1))))) →
    (∃ σ' t', Mir.stmts t sts = ok t' ∧ Inv S addr Γ D' σ' t' ∧
      Low.run P (n + sts.length) f (.node (Nat.pair b j)) σ =
        Low.run P n f (.node (Nat.pair b (j + sts.length))) σ') ∨
    (Mir.stmts t sts = fail .undef ∧
      Low.run P (n + sts.length) f (.node (Nat.pair b j)) σ = fail .undef)
  | [], j, D, D', σ, t, n, h, hI, _ => by
    simp only [checkStmts, Option.some.injEq] at h
    subst h
    exact Or.inl ⟨σ, t, rfl, hI, by simp⟩
  | st :: sts, j, D, D', σ, t, n, h, hI, hn => by
    simp only [checkStmts] at h
    cases h1 : checkStmt Γ D st with
    | none => simp [h1] at h
    | some D₁ =>
      rw [h1] at h
      have hnode := hn 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hnode
      have hrun : Low.run P (n + (st :: sts).length) f (.node (Nat.pair b j)) σ =
          (do let r ← Low.step (lowerStmt st (.node (Nat.pair b (j + 1)))) σ
              Low.run P (n + sts.length) f r.1 r.2) := by
        rw [List.length_cons, show n + (sts.length + 1) = (n + sts.length) + 1 by omega]
        exact run_node hnode (lowerStmt_ne_call _ _)
      rcases stmt_sim hS hI h1 (.node (Nat.pair b (j + 1))) with
        ⟨σ₁, t₁, hl, hm, hI₁⟩ | ⟨hl, hm⟩
      · have hn' : ∀ k (hk : k < sts.length), f.nodes (Nat.pair b (j + 1 + k)) =
            some (lowerStmt sts[k] (.node (Nat.pair b (j + 1 + k + 1)))) := by
          intro k hk
          have := hn (k + 1) (by simp; omega)
          rw [show j + (k + 1) = j + 1 + k by omega] at this
          simpa using this
        rcases stmts_sim hS sts (j + 1) D₁ D' σ₁ t₁ n h hI₁ hn' with
          ⟨σ', t', hm', hI', hr'⟩ | ⟨hm', hr'⟩
        · refine Or.inl ⟨σ', t', by simp [Mir.stmts, hm, hm'], hI', ?_⟩
          rw [hrun, hl, bind_ok, hr', List.length_cons, show j + 1 + sts.length =
            j + (sts.length + 1) by omega]
        · refine Or.inr ⟨by simp [Mir.stmts, hm, hm'], ?_⟩
          rw [hrun, hl, bind_ok, hr']
      · refine Or.inr ⟨by simp [Mir.stmts, hm], ?_⟩
        rw [hrun, hl]
        simp

/-- **A well-formed body, lowered, does what it does**, from block `b` with its entry locals
written: the same outcome, memory as the bytes say, for MIR that ends within `nb` blocks and the
lowering given `nb` times the most nodes of a block. -/
theorem run_sim (hS : ∀ p ∈ S, ∀ q ∈ S, q ≠ p → Low.Apart (addr p) (addr q)) {B : Body}
    {Dentry : ℕ → List ℕ} (hB : checkBody Γ Dentry B = true) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ blk ∈ B, blk.stmts.length + 2 ≤ K) (ps : List ℕ) :
    ∀ (nb b : ℕ) (σ : Low.State) (t : MState) (N : ℕ), Inv S addr Γ (Dentry b) σ t →
    Mir.run B nb b t ≠ div → nb * K ≤ N →
    (do let σ' ← Low.run (fun _ => none) N (lower B ps) (.node (Nat.pair b 0)) σ
        ok (absMem S addr σ'.mem)) =
      (do let t' ← Mir.run B nb b t; ok t'.mem)
  | 0, b, σ, t, N, _, hd, _ => absurd (by simp [Mir.run]) hd
  | nb + 1, b, σ, t, N, hI, hd, hN => by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by
      have : 1 * K ≤ (nb + 1) * K := Nat.mul_le_mul_right K (by omega)
      omega⟩
    cases hblk : B[b]? with
    | none => simp [Low.run, lower, hblk, Mir.run]
    | some blk =>
      obtain ⟨D, hD, hT⟩ := checkBody_spec hB hblk
      have hKb := hK blk (List.mem_of_getElem? hblk)
      have hn : ∀ k (hk : k < blk.stmts.length), (lower B ps).nodes (Nat.pair b (0 + k)) =
          some (lowerStmt blk.stmts[k] (.node (Nat.pair b (0 + k + 1)))) := by
        intro k hk
        simp [lower, hblk, lowerBlock, hk]
      have hNK : nb * K + K ≤ N' + 1 := by rw [Nat.succ_mul] at hN; exact hN
      obtain ⟨n, hn'⟩ : ∃ n, N' + 1 = n + blk.stmts.length := ⟨N' + 1 - blk.stmts.length, by
        omega⟩
      rw [hn']
      rcases stmts_sim hS (P := fun _ => none) blk.stmts 0 (Dentry b) D σ t n hD hI hn with
        ⟨σ₁, t₁, hm, hI₁, hr⟩ | ⟨hm, hr⟩
      · rw [hr]
        obtain ⟨n₁, rfl⟩ : ∃ n₁, n = n₁ + 1 := ⟨n - 1, by omega⟩
        have hnodeT : (lower B ps).nodes (Nat.pair b (0 + blk.stmts.length)) =
            lowerBlock b blk blk.stmts.length := by
          simp [lower, hblk]
        cases hterm : blk.term with
        | ret =>
          have hnode : (lower B ps).nodes (Nat.pair b (0 + blk.stmts.length)) =
              some (.basic [] .ret) := by
            rw [hnodeT]
            simp [lowerBlock, hterm]
          rw [run_node hnode (by intro _ _ _ _ h; cases h)]
          simp [Mir.run, hblk, hm, hterm, Low.step, Low.run, Low.setVars, hI₁.1]
        | assertFalse o e tb =>
          rw [hterm] at hT
          simp only [checkTerm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hT
          obtain ⟨⟨ho, hsub⟩, hsym⟩ := hT
          obtain ⟨sym, hsym⟩ := Option.isSome_iff_exists.mp hsym
          obtain ⟨w, hw, bb, rfl, hx⟩ := operand_pure hI₁ ho
          have hnode : (lower B ps).nodes (Nat.pair b (0 + blk.stmts.length)) =
              some (.cond (opExpr o) (.node (Nat.pair b (blk.stmts.length + 1)))
                (.node (Nat.pair tb 0))) := by
            rw [hnodeT]
            simp [lowerBlock, hterm]
          rw [run_node hnode (by intro _ _ _ _ h; cases h)]
          have hmir : Mir.run B (nb + 1) b t = match bb with
              | false => Mir.run B nb tb t₁
              | true => fail e := by
            cases bb <;> simp [Mir.run, hblk, hm, hterm, hw]
          rw [hmir]
          cases bb with
          | true =>
            obtain ⟨n₂, rfl⟩ : ∃ n₂, n₁ = n₂ + 1 := ⟨n₁ - 1, by omega⟩
            have hcall : (lower B ps).nodes (Nat.pair b (blk.stmts.length + 1)) =
                some (.call sym [] [] .err) := by
              simp [lower, hblk, lowerBlock, hterm, hsym]
            simp [Low.step, hx, Low.run, hcall, panicOf_panicSym hsym]
          | false =>
            have hd' : Mir.run B nb tb t₁ ≠ div := by rwa [hmir] at hd
            simp only [Low.step, hx, ne_eq, bind_ok]
            exact run_sim hS hB hK1 hK ps nb tb σ₁ t₁ n₁ (hI₁.mono hsub) hd' (by omega)
      · rw [hr]
        simp [Mir.run, hblk, hm]

end RGAeneasTest.Spike.Lower
