import RGAeneasTest.Spike.Lower
import RGAeneasTest.Heap.Safe1

/-!
# Spike: `safe1::incr`, from the neutral level to Aeneas

`incr(x: &mut u32) { *x = *x + 1 }`, built by `rustc 1.92.0 -C opt-level=2 -C overflow-checks=on`
(overflow checks on, as in the MIR Charon reads). Its builds for x86-64 and for wasm32 lift to the
same graph of the neutral level (`incrLow`), in `Spike/IncrX86.lean` and `Spike/IncrWasm.lean`;
this file takes it the rest of the way, once for both:

* the neutral level (`incrLow`): load the cell; if it holds all ones, call the panic; otherwise
  store one more and return;
* MIR (`incrBody`), from `charon --print-original-ullbc`, lowered to the neutral level
  (`incrLowered`):
  ```
  bb0: storage_live(_2); _2 = copy (*x); _3 = copy _2 checked.+ const 1u32;
       assert(move _3.1 == false) (overflow) -> bb2 (unwind: bb1)
  bb1 (cleanup): unwind_continue
  bb2: (*x) = move _3.0; storage_dead(_2); _0 = const (); return
  ```
* the heap model, translated from Charon's LLBC (`Safe1.callIncr`), and Aeneas's translation
  (`Safe1.incrA`), already related (`Safe1.incr_refines`).

The binary's side and the MIR's meet at the neutral level: `incrLow` and `incrLowered` are two
graphs of one language, and agree (`callLow_eq_lowered`). From there the lowering's theorem
(`Lower.run_sim`), proved once for every well-formed body, takes the neutral level to MIR, on
memory as the bytes say. Each link is a coupled refinement of one atomic step, and they chain
(`low_chain`). A link whose coupling is a function of the concrete state, under which the two steps
commute, is `coupledRef_of_proj`: the neutral level against MIR is one, as is each backend against
the neutral level.
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Presheaf RGAeneas RGAeneas.Heap
open RGAeneasTest.Heap.Safe1 (callIncr callIncr_ok callIncr_fail incrA IncrCpl)
open RGAeneasTest.Spike.Lower (absMem)

namespace RGAeneasTest.Spike.Incr

/-! ### The levels -/

/-- The panic of an overflowing addition. -/
def addOverflow : String := "core::panicking::panic_const::panic_const_add_overflow"

open Low in
/-- The program both builds lift to, at the neutral level: the address of `x` in variable 0. -/
def incrLow : Low.Fn where
  params := [0]
  rets := []
  entry := 0
  nodes := nodesOf
    [.load32 1 (.var 0) (.node 1),
     .cond (.eq32 (.var 1) (.const 0xffffffff#64)) (.node 2) (.node 3),
     .call addOverflow [] [] .err,
     .basic [(1, .add32 (.var 1) (.const 1#64))] (.node 4),
     .store32 (.var 0) (.var 1) .ret]

/-- A call of `incrLow` on the address `a`. -/
def callLow (a : Low.Addr) (m : Low.PMem) : Result (Unit × Low.PMem) := do
  let s ← Low.run (fun _ => none) 8 incrLow (.node 0) ⟨Low.setVars (fun _ => 0) [(0, a)], m⟩
  ok ((), s.mem)

open Mir in
/-- The MIR body: `x` is local 1. -/
def incrBody : Body :=
  [⟨[.storageLive 2, .assign (.loc 2) (.use (.copy (.deref 1))),
      .assign (.loc 3) (.checkedAdd (.copy (.loc 2)) (.constU32 1#u32))],
     .assertFalse (.move (.field 3 1)) .integerOverflow 2⟩,
   ⟨[], .ret⟩,
   ⟨[.assign (.deref 1) (.use (.move (.field 3 0))), .storageDead 2,
      .assign (.loc 0) (.use .constUnit)], .ret⟩]

/-- A call of the MIR on the cell `p`: in local 1. -/
def callMir (p : Ptr) (m : Mem) : Result (Unit × Mem) := do
  let s ← Mir.run incrBody 4 0 ⟨m, fun i => if i = 1 then some (.val (.ptr p)) else none⟩
  ok ((), s.mem)

/-- A call of the heap model, its frame cleared after: the MIR keeps its locals apart. -/
def callHeap (p : Ptr) (m : Mem) : Result (Unit × Mem) := do
  let r ← callIncr p m
  ok ((), r.2.clear 0)

/-! ### MIR against the heap model: the same function on memory without the frame -/

/-- Aeneas's checked addition of `u32`s: the sum where it fits, overflow otherwise. -/
theorem u32_add_cases (a b : U32) :
    (a.val + b.val < 2 ^ 32 ∧ a + b = ok ⟨a.bv + b.bv⟩) ∨
      (2 ^ 32 ≤ a.val + b.val ∧ a + b = fail .integerOverflow) := by
  have : a + b = UScalar.add a b := rfl
  rw [this]
  simp only [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
  by_cases h : a.val + b.val < 2 ^ 32
  · left
    refine ⟨h, ?_⟩
    simp only [UScalar.check_bounds, UScalarTy.U32_numBits_eq, decide_eq_true h, _root_.dite_true]
    simp only [ofOption, UScalar.ofNatCore]
    congr 2
    apply BitVec.eq_of_toNat_eq
    have ha : a.val = a.bv.toNat := rfl
    have hb : b.val = b.bv.toNat := rfl
    rw [BitVec.toNat_add]
    change a.val + b.val = _
    rw [← ha, ← hb, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt h]
  · right
    refine ⟨by omega, ?_⟩
    simp only [UScalar.check_bounds, UScalarTy.U32_numBits_eq, decide_eq_true_eq, h,
      _root_.dite_false]
    rfl

/-- **The MIR and the heap model agree**, on memory without the frame: the same call. -/
theorem callMir_eq_callHeap {p : Ptr} (hp : p.IsCell) {m : Mem} (hm : ∀ k, m (loc k) = none) :
    callMir p m = callHeap p m := by
  have hp0 : ∀ k, p ≠ loc k := fun k => hp k 0
  have hp0' : ∀ k, loc k ≠ p := fun k => (hp k 0).symm
  cases hc : m p with
  | none =>
    simp [callMir, callHeap, callIncr, Mir.run, incrBody, Mir.stmts, Mir.stmt, Mir.rvalue,
      Mir.operand, Mir.read, Mir.write, safe1.heap.incr, Mem.read, Mem.write, Mem.live, Mem.dead,
      Val.toPtr, Function.update_apply, hc, hp0]
  | some v =>
    cases v with
    | u32 v =>
      rcases u32_add_cases v 1#u32 with ⟨hlt, hr⟩ | ⟨hge, hr⟩
      · have hd : decide (4294967295 ≤ v.val) = false := by
          simp only [UScalar.ofNatCore_val_eq] at hlt
          simp only [decide_eq_false_iff_not, not_le]
          omega
        simp [callMir, callHeap, callIncr, Mir.run, incrBody, Mir.stmts, Mir.stmt, Mir.rvalue,
          Mir.operand, Mir.read, Mir.write, Mir.checkedAdd, safe1.heap.incr, Mem.read, Mem.write,
          Mem.live, Mem.dead, Val.toPtr, Val.addPanic, Function.update_apply, hc, hp0, hp0', hr, hd,
          clear_update_cell hp, clear_of_free hm]
      · have hd : decide (4294967295 ≤ v.val) = true := by
          simp only [UScalar.ofNatCore_val_eq] at hge
          simp only [decide_eq_true_eq]
          omega
        simp [callMir, callHeap, callIncr, Mir.run, incrBody, Mir.stmts, Mir.stmt, Mir.rvalue,
          Mir.operand, Mir.read, Mir.write, Mir.checkedAdd, safe1.heap.incr, Mem.read, Mem.write,
          Mem.live, Mem.dead, Val.toPtr, Val.addPanic, Function.update_apply, hc, hp0, hr, hd]
    | _ =>
      simp [callMir, callHeap, callIncr, Mir.run, incrBody, Mir.stmts, Mir.stmt, Mir.rvalue,
        Mir.operand, Mir.read, Mir.write, Mir.checkedAdd, safe1.heap.incr, Mem.read, Mem.write,
        Mem.live, Mem.dead, Val.toPtr, Val.addPanic, Function.update_apply, hc, hp0]

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- Two steps equal on a set of states refine each other there. -/
theorem coupledRef_of_eqOn {α : Type} {S : Set α} {g f : α → Result (Unit × α)}
    (h : ∀ x ∈ S, g x = f x) :
    CoupledRef {y : α × α | y.1 = y.2 ∧ y.1 ∈ S} ((ofRust g : Comp (K α) Unit).run : K α)
      ((ofRust f : Comp (K α) Unit).run) := by
  refine ofRust_coupledRef ?_ ?_ ?_ ?_
  · rintro c a a' ⟨h₁, -⟩ ⟨h₂, -⟩
    exact h₁.symm.trans h₂
  · rintro ⟨c, a⟩ ⟨e, hc⟩ hf
    simp only at e hc ⊢
    subst e
    simpa [okSet, divSet, h c hc] using hf
  · rintro ⟨c, a⟩ ⟨e, hc⟩ hg
    simp only at e hc ⊢
    subst e
    simpa [divSet, h c hc] using hg
  · rintro c c' a a' hg ⟨e, hc⟩ ⟨e', -⟩
    simp only at e e' hc
    subst e e'
    rw [← h c hc, hg]

/-- **The MIR refines the heap model**, on memory without the frame. -/
theorem mir_refines (p : Ptr) (hp : p.IsCell) :
    CoupledRef {y : Mem × Mem | y.1 = y.2 ∧ y.1 ∈ {m | ∀ k, m (loc k) = none}}
      ((ofRust (callMir p) : Comp (K Mem) Unit).run : K Mem)
      ((ofRust (callHeap p) : Comp (K Mem) Unit).run) :=
  coupledRef_of_eqOn fun _ hm => callMir_eq_callHeap hp hm

/-! ### The heap model against Aeneas, its frame cleared: as `Safe1.incr_refines` -/

theorem callHeap_ok {p : Ptr} (hp : p.IsCell) {m : Mem} {a y : U32}
    (hm : m p = some (.u32 a)) (hr : a + 1#u32 = ok y) :
    ∃ m', callHeap p m = ok ((), m') ∧ m' p = some (.u32 y) ∧ m' (loc 1) = none := by
  obtain ⟨m', h1, h2, -⟩ := callIncr_ok (fun k => hp k 0) hm hr
  refine ⟨m'.clear 0, by simp [callHeap, h1], ?_, by simp [Mem.clear]⟩
  rw [Mem.clear, Mem.restore_cell hp, h2]

theorem callHeap_fail {p : Ptr} (hp : p.IsCell) {m : Mem} {a : U32} {e : Error}
    (hm : m p = some (.u32 a)) (hr : a + 1#u32 = fail e) : callHeap p m = fail e := by
  simp [callHeap, callIncr_fail (fun k => hp k 0) hm hr]

/-- **The heap model refines Aeneas's `incr`**, its frame cleared after the call. -/
theorem heap_refines (p : Ptr) (hp : p.IsCell) :
    CoupledRef (IncrCpl p) ((ofRust (callHeap p) : Comp (K Mem) Unit).run : K Mem)
      ((ofRust incrA : Comp (K U32) Unit).run) := by
  refine ofRust_coupledRef ?_ ?_ ?_ ?_
  · rintro c a a' ⟨ha, -⟩ ⟨ha', -⟩
    rw [ha] at ha'
    exact Val.u32.inj (Option.some.inj ha')
  · rintro ⟨c, a⟩ ⟨hc, -⟩ hA
    rcases u32_add_cases a 1#u32 with ⟨-, hr⟩ | ⟨-, hr⟩
    · obtain ⟨m', hm', -⟩ := callHeap_ok hp hc hr
      exact Or.inl ⟨_, hm'⟩
    · exfalso
      rcases hA with ⟨y, hy⟩ | hy <;> simp [divSet, incrA, safe1.incr, hr] at hy
  · rintro ⟨c, a⟩ ⟨hc, -⟩ (hd : callHeap p c = Result.div)
    exfalso
    rcases u32_add_cases a 1#u32 with ⟨-, hr⟩ | ⟨-, hr⟩
    · obtain ⟨m', hm', -⟩ := callHeap_ok hp hc hr
      rw [hm'] at hd
      simp at hd
    · rw [callHeap_fail hp hc hr] at hd
      simp at hd
  · rintro c c' a a' h ⟨hc, -⟩ ⟨hc', -⟩
    rcases u32_add_cases a 1#u32 with ⟨-, hr⟩ | ⟨-, hr⟩
    · obtain ⟨m', hm', hp', -⟩ := callHeap_ok hp hc hr
      rw [hm'] at h
      obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
      simp only at hc'
      rw [hp'] at hc'
      obtain rfl := Val.u32.inj (Option.some.inj hc')
      simp [incrA, safe1.incr, hr]
    · rw [callHeap_fail hp hc hr] at h
      simp at h

/-! ### The neutral level against the MIR -/

/-- The MIR on a cell holding `v`: overflow, or the cell one more. -/
theorem callMir_u32 {p : Ptr} {m : Mem} {v : U32} (hm : m p = some (.u32 v)) :
    callMir p m = if v.bv = 0xffffffff#32 then fail .integerOverflow
      else ok ((), Function.update m p (some (.u32 ⟨(v.bv + 1 : BitVec 32)⟩))) := by
  have hv : v.val = v.bv.toNat := rfl
  by_cases h : v.bv = 0xffffffff#32
  · have hd : decide (4294967295 ≤ v.val) = true := by
      rw [hv, h]
      rfl
    simp [callMir, Mir.run, incrBody, Mir.stmts, Mir.stmt, Mir.rvalue, Mir.operand, Mir.read,
      Mir.write, Mir.checkedAdd, Function.update_apply, hm, hd, h]
  · have hd : decide (4294967295 ≤ v.val) = false := by
      rw [hv, decide_eq_false_iff_not, not_le]
      have := v.bv.isLt
      have : v.bv.toNat ≠ 4294967295 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
      omega
    simp [callMir, Mir.run, incrBody, Mir.stmts, Mir.stmt, Mir.rvalue, Mir.operand, Mir.read,
      Mir.write, Mir.checkedAdd, Function.update_apply, hm, hd, h]

/-- The MIR on a cell that is not live: undefined. -/
theorem callMir_none {p : Ptr} {m : Mem} (hm : m p = none) : callMir p m = fail .undef := by
  simp [callMir, Mir.run, incrBody, Mir.stmts, Mir.stmt, Mir.rvalue, Mir.operand, Mir.read, hm]

/-- **The neutral level's program, run**: where the four bytes at `a` are not all mapped, it is
undefined; where they are all ones, it panics on overflow; otherwise it ends with them one more. -/
theorem callLow_cases (a : Low.Addr) (m : Low.PMem) :
    (Low.read32 m a = none ∧ callLow a m = fail .undef) ∨
      (Low.read32 m a = some 0xffffffff#32 ∧ callLow a m = fail .integerOverflow) ∨
      ∃ v, Low.read32 m a = some v ∧ v ≠ 0xffffffff#32 ∧
        ∃ m', Low.write32 m a (v + 1) = some m' ∧ callLow a m = ok ((), m') := by
  cases h : Low.read32 m a with
  | none =>
    left
    simp [callLow, Low.run, incrLow, Low.nodesOf, Low.step, Low.setVars, Low.Expr.eval, h]
  | some v =>
    by_cases hv : v = 0xffffffff#32
    · subst hv
      right; left
      simp [callLow, Low.run, incrLow, Low.nodesOf, Low.step, Low.setVars, Low.Expr.eval,
        addOverflow, Low.panicOf, h]
    · right; right
      refine ⟨v, rfl, hv, ?_⟩
      simp [callLow, Low.run, incrLow, Low.nodesOf, Low.step, Low.setVars, Low.Expr.eval,
        Low.write32, h, hv]

/-! ### The MIR lowered, and the two meeting -/

/-- The MIR's locals' types: `x` a pointer, `_2` a `u32`, `_3` the checked sum. -/
def incrTy : ℕ → Lower.Ty
  | 1 => .ptr
  | 2 => .u32
  | 3 => .u32bool
  | _ => .unit

/-- The locals written on entry to each block. -/
def incrInit : ℕ → List ℕ
  | 0 => [1]
  | 2 => [1, 3]
  | _ => []

/-- **The MIR is well formed.** -/
theorem incr_wf : Lower.checkBody incrTy incrInit incrBody = true := by decide

/-- The MIR, lowered. -/
def incrLowered : Low.Fn := Lower.lower incrBody [1]

/-- A call of `incrLowered` on the address `a`: in local 1's variable. -/
def callLowered (a : Low.Addr) (m : Low.PMem) : Result (Unit × Low.PMem) := do
  let s ← Low.run (fun _ => none) 20 incrLowered (.node (Nat.pair 0 0))
    ⟨Low.setVars (fun _ => 0) [(Lower.v0 1, a)], m⟩
  ok ((), s.mem)

theorem carry_one (v : BitVec 32) : 4294967296 ≤ v.toNat + 1 ↔ v = 0xffffffff#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  · rintro rfl
    decide

/-- **What the binaries lift to and the MIR lowered agree**, two graphs of the neutral level. -/
theorem callLow_eq_lowered (a : Low.Addr) (m : Low.PMem) : callLow a m = callLowered a m := by
  rcases callLow_cases a m with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨v, h, hv, m', hw, h'⟩ <;> rw [h']
  · simp [callLowered, incrLowered, Lower.lower, Lower.lowerBlock, Lower.lowerStmt, incrBody,
      Lower.derefOf, Lower.v0, Low.run, Low.step, Low.setVars, Low.Expr.eval, h]
  · simp [callLowered, incrLowered, Lower.lower, Lower.lowerBlock, Lower.lowerStmt, incrBody,
      Lower.derefOf, Lower.opExpr, Lower.placeExpr, Lower.v0, Lower.v1, Lower.panicSym, Low.run,
      Low.step, Low.setVars, Low.Expr.eval, Low.panicOf, h]
  · have hw' : Low.write32 m a (v + 1#32) = some m' := hw
    simp [callLowered, incrLowered, Lower.lower, Lower.lowerBlock, Lower.lowerStmt, incrBody,
      Lower.derefOf, Lower.opExpr, Lower.placeExpr, Lower.v0, Lower.v1, Low.run, Low.step,
      Low.setVars, Low.Expr.eval, carry_one, h, hv, hw']

/-- **The MIR lowered and the MIR agree**, through what the bytes say, the cells' bytes lying
apart: `Lower.run_sim` for this body. -/
theorem callLowered_absMem {S : Finset Ptr} {addr : Ptr → Low.Addr} {p : Ptr} (hpS : p ∈ S)
    (hS : ∀ q ∈ S, ∀ r ∈ S, r ≠ q → Low.Apart (addr q) (addr r)) (m : Low.PMem) :
    (do let r ← callLowered (addr p) m; ok ((), absMem S addr r.2)) =
      callMir p (absMem S addr m) := by
  have hI : Lower.Inv S addr incrTy (incrInit 0)
      ⟨Low.setVars (fun _ => 0) [(Lower.v0 1, addr p)], m⟩
      ⟨absMem S addr m, fun i => if i = 1 then some (.val (.ptr p)) else none⟩ := by
    refine ⟨rfl, fun i hi => ?_⟩
    simp only [incrInit, List.mem_singleton] at hi
    subst hi
    exact (Lower.enc_of_ne (by decide)).mpr ⟨_, rfl, p, hpS, rfl, by simp [Low.setVars]⟩
  have hd : Mir.run incrBody 4 0
      ⟨absMem S addr m, fun i => if i = 1 then some (.val (.ptr p)) else none⟩ ≠ div := by
    intro h
    have hc : callMir p (absMem S addr m) = div := by
      simp only [callMir, h, bind_div]
    cases hr : Low.read32 m (addr p) with
    | none =>
      rw [callMir_none (by simp [absMem, hpS, hr])] at hc
      simp at hc
    | some v =>
      rw [callMir_u32 (v := ⟨v⟩) (by simp [absMem, hpS, hr])] at hc
      split_ifs at hc <;> simp at hc
  have h := Lower.run_sim hS incr_wf (K := 5) (by decide) (by decide) [1] 4 0 _ _ 20 hI hd
    (by decide)
  have h' := congrArg (fun r => Aeneas.Std.bind r fun x => ok ((), x)) h
  simpa [callLowered, callMir, incrLowered, Aeneas.Std.bind_assoc, Aeneas.Std.bind_tc_eq] using h'

/-- **The neutral level and the MIR agree**, through what the bytes say, the cells' bytes lying
apart: the same outcome, panics and undefined behaviour included. -/
theorem callLow_absMem {S : Finset Ptr} {addr : Ptr → Low.Addr} {p : Ptr} (hpS : p ∈ S)
    (hS : ∀ q ∈ S, ∀ r ∈ S, r ≠ q → Low.Apart (addr q) (addr r)) (m : Low.PMem) :
    (do let r ← callLow (addr p) m; ok ((), absMem S addr r.2)) =
      callMir p (absMem S addr m) := by
  rw [callLow_eq_lowered]
  exact callLowered_absMem hpS hS m

/-- Two steps commuting with a function of the concrete state refine each other, coupled by
it. -/
theorem coupledRef_of_proj {γ α : Type} {prj : γ → α} {g : γ → Result (Unit × γ)}
    {f : α → Result (Unit × α)} (h : ∀ c, (do let r ← g c; ok ((), prj r.2)) = f (prj c)) :
    CoupledRef {y : γ × α | y.2 = prj y.1} ((ofRust g : Comp (K γ) Unit).run : K γ)
      ((ofRust f : Comp (K α) Unit).run) := by
  refine ofRust_coupledRef ?_ ?_ ?_ ?_
  · rintro c a a' (rfl : a = prj c) (rfl : a' = prj c)
    rfl
  · rintro ⟨c, a⟩ (rfl : a = prj c) hf
    have hc := h c
    cases hg : g c with
    | ret r => exact Or.inl ⟨r, hg⟩
    | vis i k =>
      exfalso
      rw [hg, bind_vis] at hc
      rcases hf with ⟨y, hy⟩ | hy
      · change f (prj c) = ok y at hy
        rw [← hc] at hy
        simp at hy
      · change f (prj c) = Result.div at hy
        rw [← hc] at hy
        simp at hy
    | div => exact Or.inr hg
  · rintro ⟨c, a⟩ (rfl : a = prj c) (hd : g c = Result.div)
    change f (prj c) = Result.div
    rw [← h c, hd]
    simp
  · rintro c c' a a' hg (rfl : a = prj c) (rfl : a' = prj c')
    rw [← h c, hg]
    simp

/-- **The neutral level refines the MIR**, coupled by what the bytes say. -/
theorem low_refines {S : Finset Ptr} {addr : Ptr → Low.Addr} {p : Ptr} (hpS : p ∈ S)
    (hS : ∀ q ∈ S, ∀ r ∈ S, r ≠ q → Low.Apart (addr q) (addr r)) :
    CoupledRef {y : Low.PMem × Mem | y.2 = absMem S addr y.1}
      ((ofRust (callLow (addr p)) : Comp (K Low.PMem) Unit).run : K Low.PMem)
      ((ofRust (callMir p)) : Comp (K Mem) Unit).run :=
  coupledRef_of_proj (callLow_absMem hpS hS)

/-! ### The chain from the neutral level -/

/-- The coupling of the neutral level to Aeneas's value: through the MIR and the heap model. -/
def LowCpl (S : Finset Ptr) (addr : Ptr → Low.Addr) (p : Ptr) : Set (Low.PMem × U32) :=
  SetRel.comp (SetRel.comp {y : Low.PMem × Mem | y.2 = absMem S addr y.1}
    {y : Mem × Mem | y.1 = y.2 ∧ y.1 ∈ {m | ∀ k, m (loc k) = none}}) (IncrCpl p)

/-- **The neutral level refines Aeneas's `incr`**: three links chained, for every backend. -/
theorem low_chain {S : Finset Ptr} {addr : Ptr → Low.Addr} {p : Ptr} (hp : p.IsCell)
    (hpS : p ∈ S) (hS : ∀ q ∈ S, ∀ r ∈ S, r ≠ q → Low.Apart (addr q) (addr r)) :
    CoupledRef (LowCpl S addr p)
      ((ofRust (callLow (addr p)) : Comp (K Low.PMem) Unit).run : K Low.PMem)
      ((ofRust incrA : Comp (K U32) Unit).run) :=
  ((low_refines hpS hS).trans (mir_refines p hp)).trans (heap_refines p hp)

/-- The coupling is the expected one: memory is coupled to Aeneas's value `v` where the four
bytes at `p`'s address hold it, the cells of `S` not being locals. -/
theorem mem_lowCpl {S : Finset Ptr} {addr : Ptr → Low.Addr} {p : Ptr} (hpS : p ∈ S)
    (hS : ∀ q ∈ S, q.IsCell) {m : Low.PMem} {v : U32} (hv : Low.read32 m (addr p) = some v.bv) :
    (m, v) ∈ LowCpl S addr p := by
  have hfree : ∀ k, absMem S addr m (loc k) = none := fun k => by
    simp only [absMem]
    split_ifs with h
    · exact absurd rfl (hS _ h k 0)
    · rfl
  refine SetRel.prodMk_mem_comp (b := absMem S addr m)
    (SetRel.prodMk_mem_comp (b := absMem S addr m) rfl ⟨rfl, hfree⟩) ⟨?_, hfree 1⟩
  simp only [absMem, hpS, ↓reduceIte, hv, Option.map_some]

end RGAeneasTest.Spike.Incr
