import RGAeneasTest.Spike.X86
import RGAeneasTest.Spike.Mir
import RGAeneasTest.Heap.Safe1

/-!
# Spike: `safe1::incr`, from the binary to Aeneas

`incr(x: &mut u32) { *x = *x + 1 }`, built by `rustc 1.92.0 -C opt-level=2 -C overflow-checks=on`
(overflow checks on, as in the MIR Charon reads), at each level:

* the binary (`incrCode`), from `objdump -dr -M intel`:
  ```
  0:  mov eax, dword ptr [rdi]
  2:  cmp eax, 0xffffffff
  5:  je  c
  7:  inc eax
  9:  mov dword ptr [rdi], eax
  b:  ret
  c:  push rax
  d:  lea rdi, [rip + .Lanon…]            ; the panic's location
  14: call qword ptr [rip + panic_const_add_overflow@GOTPCREL]
  ```
* MIR (`incrBody`), from `charon --print-original-ullbc`:
  ```
  bb0: storage_live(_2); _2 = copy (*x); _3 = copy _2 checked.+ const 1u32;
       assert(move _3.1 == false) (overflow) -> bb2 (unwind: bb1)
  bb1 (cleanup): unwind_continue
  bb2: (*x) = move _3.0; storage_dead(_2); _0 = const (); return
  ```
* the heap model, translated from Charon's LLBC (`Safe1.callIncr`), and Aeneas's translation
  (`Safe1.incrA`), already related (`Safe1.incr_refines`).

Each link is a coupled refinement of one atomic step, and they chain (`incr_chain`).
-/

open Aeneas Aeneas.Std Result
open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Presheaf RGAeneas RGAeneas.Heap
open RGAeneasTest.Heap.Safe1 (callIncr callIncr_ok callIncr_fail incrA IncrCpl)

namespace RGAeneasTest.Spike.Incr

/-! ### The levels -/

section Levels

open X86

/-- The binary's code. -/
def incrCode : Code :=
  [(0x0, 2, .load32 .rax .rdi),
   (0x2, 3, .cmpImm32 .rax 0xffffffff#32),
   (0x5, 2, .je 0xc),
   (0x7, 2, .inc32 .rax),
   (0x9, 2, .store32 .rdi .rax),
   (0xb, 1, .ret),
   (0xc, 1, .push .rax),
   (0xd, 7, .leaSym .rdi ".data.rel.ro..Lanon.249c29ba9567fa201376343a6c916bb4.1"),
   (0x14, 6, .callSym
      "_ZN4core9panicking11panic_const24panic_const_add_overflow17h64bf461031f028e0E")]

/-- A call of the binary on the address `a`: in `rdi`, from the entry. -/
def callBin (a : Addr) (s : X86.MState) : Result (Unit × X86.MState) := do
  let s' ← run incrCode 16 { s.set .rdi a with rip := 0 }
  ok ((), s')

end Levels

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

/-! ### The binary against the MIR -/

section Binary

open X86

/-- **The binary, run**: where the four bytes at `a` are all ones, it panics on overflow;
otherwise it ends with them one more. -/
theorem callBin_cases (a : Addr) (s : X86.MState) :
    (read32 s.mem a = 0xffffffff#32 ∧ callBin a s = fail .integerOverflow) ∨
      (read32 s.mem a ≠ 0xffffffff#32 ∧ ∃ s', callBin a s = ok ((), s') ∧
        s'.mem = write32 s.mem a (read32 s.mem a + 1)) := by
  by_cases h : read32 s.mem a = 0xffffffff#32
  · left
    refine ⟨h, ?_⟩
    simp [callBin, run, fetch, incrCode, exec, MState.set, MState.r32, panicOf, h]
  · right
    refine ⟨h, ?_⟩
    simp [callBin, run, fetch, incrCode, exec, MState.set, MState.r32, panicOf, h]

/-- What the bytes say the cells hold: each cell of `S` a `u32`, at its address. -/
def absMem (S : Finset Ptr) (addr : Ptr → Addr) (b : Bytes) : Mem := fun q =>
  if q ∈ S then some (.u32 ⟨read32 b (addr q)⟩) else none

/-- The coupling: memory is what the bytes say. -/
def BinCpl (S : Finset Ptr) (addr : Ptr → Addr) : Set (X86.MState × Mem) :=
  {x | x.2 = absMem S addr x.1.mem}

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

/-- **The binary refines the MIR**, under the coupling that memory is what the bytes say: for a
cell `p` of `S` at `addr p`, its bytes apart from every other cell's. -/
theorem bin_refines {S : Finset Ptr} {addr : Ptr → Addr} {p : Ptr} (hpS : p ∈ S)
    (hapart : ∀ q ∈ S, q ≠ p → Apart (addr p) (addr q)) :
    CoupledRef (BinCpl S addr)
      ((ofRust (callBin (addr p)) : Comp (K X86.MState) Unit).run : K X86.MState)
      ((ofRust (callMir p) : Comp (K Mem) Unit).run) := by
  have hmp : ∀ b, absMem S addr b p = some (.u32 ⟨read32 b (addr p)⟩) := fun b => by
    simp [absMem, hpS]
  refine ofRust_coupledRef ?_ ?_ ?_ ?_
  · rintro c a a' h h'
    exact h.trans h'.symm
  · rintro ⟨c, m⟩ hc hM
    simp only [BinCpl, Set.mem_ofPred_eq] at hc hM ⊢
    subst hc
    rcases callBin_cases (addr p) c with ⟨h, -⟩ | ⟨-, s', hs', -⟩
    · exfalso
      rcases hM with ⟨y, hy⟩ | hy <;>
        simp only [divSet, Set.mem_ofPred_eq, callMir_u32 (hmp _)] at hy <;> simp [h] at hy
    · exact Or.inl ⟨_, hs'⟩
  · rintro ⟨c, m⟩ - (hd : callBin _ c = Result.div)
    exfalso
    rcases callBin_cases (addr p) c with ⟨-, h⟩ | ⟨-, s', h, -⟩ <;> rw [h] at hd <;> simp at hd
  · rintro c c' m m' h hc hc'
    simp only [BinCpl, Set.mem_ofPred_eq] at hc hc'
    subst hc hc'
    rcases callBin_cases (addr p) c with ⟨-, h'⟩ | ⟨hne, s', h', hmem⟩
    · rw [h'] at h
      simp at h
    rw [h'] at h
    obtain rfl := (Prod.mk.inj (Result.ok_injective h)).2
    rw [callMir_u32 (hmp _), hmem]
    simp only [hne, ↓reduceIte]
    congr 2
    funext q
    by_cases hq : q = p
    · subst hq
      simp [absMem, hpS, read32_write32_same]
    · rw [Function.update_of_ne hq]
      by_cases hqS : q ∈ S
      · simp [absMem, hqS, read32_write32_apart (hapart q hqS hq)]
      · simp [absMem, hqS]

/-- **The panics agree**: the binary panics on overflow exactly where the MIR does. -/
theorem callBin_fail_iff {S : Finset Ptr} {addr : Ptr → Addr} {p : Ptr} (hpS : p ∈ S)
    (c : X86.MState) :
    callBin (addr p) c = fail .integerOverflow ↔
      callMir p (absMem S addr c.mem) = fail .integerOverflow := by
  have hmp : absMem S addr c.mem p = some (.u32 ⟨read32 c.mem (addr p)⟩) := by
    simp [absMem, hpS]
  rw [callMir_u32 hmp]
  rcases callBin_cases (addr p) c with ⟨h, h'⟩ | ⟨h, s', h', -⟩ <;> simp [h, h']

/-! ### The chain -/

/-- **The binary refines Aeneas's `incr`**: the three links chained, their couplings
composed. -/
theorem incr_chain {S : Finset Ptr} {addr : Ptr → Addr} {p : Ptr} (hp : p.IsCell) (hpS : p ∈ S)
    (hapart : ∀ q ∈ S, q ≠ p → Apart (addr p) (addr q)) :
    CoupledRef (SetRel.comp (SetRel.comp (BinCpl S addr)
        {y : Mem × Mem | y.1 = y.2 ∧ y.1 ∈ {m | ∀ k, m (loc k) = none}}) (IncrCpl p))
      ((ofRust (callBin (addr p)) : Comp (K X86.MState) Unit).run : K X86.MState)
      ((ofRust incrA : Comp (K U32) Unit).run) :=
  ((bin_refines hpS hapart).trans (mir_refines p hp)).trans (heap_refines p hp)

/-- The composite coupling is the expected one: a machine state is coupled to Aeneas's value
`v` where the four bytes at `p`'s address hold it, the cells of `S` not being locals. -/
theorem mem_incr_coupling {S : Finset Ptr} {addr : Ptr → Addr} {p : Ptr} (hpS : p ∈ S)
    (hS : ∀ q ∈ S, q.IsCell) {c : X86.MState} {v : U32} (hv : read32 c.mem (addr p) = v.bv) :
    (c, v) ∈ SetRel.comp (SetRel.comp (BinCpl S addr)
        {y : Mem × Mem | y.1 = y.2 ∧ y.1 ∈ {m | ∀ k, m (loc k) = none}}) (IncrCpl p) := by
  have hfree : ∀ k, absMem S addr c.mem (loc k) = none := fun k => by
    simp only [absMem]
    split_ifs with h
    · exact absurd rfl (hS _ h k 0)
    · rfl
  refine SetRel.prodMk_mem_comp (b := absMem S addr c.mem)
    (SetRel.prodMk_mem_comp (b := absMem S addr c.mem) rfl ⟨rfl, hfree⟩) ⟨?_, hfree 1⟩
  simp only [absMem, hpS, ↓reduceIte, hv]

end Binary

end RGAeneasTest.Spike.Incr
