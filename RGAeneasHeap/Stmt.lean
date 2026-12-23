import RGAeneasHeap.Mem
import RGAeneasHeap.Refine
import RGAlgebra.RGVCGen

/-!
# One step per statement

A finer translation of Charon's LLBC (`tools/llbc2lean.py --stmt`): a function is a program with
one atomic step for each statement that reads or writes memory or may panic (`exec`), its locals
Lean variables. So no choice of where steps begin is made by the translator, beyond leaving out
statements on locals alone, which no other thread can see.

A call of a function Aeneas translated is then many steps, and Aeneas's translation one. It stands
in the mixed specification not as a step but as a contract (`owning`): from where Aeneas's code
returns, under others leaving the cells passed to it alone, it changes only those cells, ending as
Aeneas's code leaves them. Those steps may refine it, and `rg_vcgen` proves that they do: ownership
of the cells, as rely and guarantee, does the work a claim of atomicity did.

The lemmas here turn the conditions `rg_vcgen` leaves into facts about the cells: what each
statement does (`load32_ok`, `store32_ok`, `check_ok`), that it keeps to the guarantee (closed by
`rg_side`), and what Aeneas's code on two cells does (`lift2_ok`).
-/

open Aeneas Aeneas.Std Result
open RGAlgebra

namespace RGAeneas.Heap

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set Mem)] [SyncSteps C Mem] {β : Type}

/-- **A statement, as one atomic step**: where `f` fails, abort. -/
noncomputable def exec (f : Mem → Result (β × Mem)) : Comp C β :=
  Comp.atomicRelAssert {m | ∃ y, f m = ok y} fun b => {x | f x.1 = ok (b, x.2)}

/-- `*p`, a `u32`. -/
def load32 (p : Ptr) (m : Mem) : Result (U32 × Mem) := do
  let v ← m.read p
  let x ← Val.toU32 v
  ok (x, m)

/-- `*p = x`, a `u32`. -/
def store32 (p : Ptr) (x : U32) (m : Mem) : Result (Unit × Mem) := do
  let m ← m.write p (.u32 x)
  ok ((), m)

/-- Arithmetic that may panic, on locals: memory unchanged. -/
def check (r : Result β) (m : Mem) : Result (β × Mem) := do
  let b ← r
  ok (b, m)

/-- Others leave the cells `ps` alone. -/
def keeps (ps : List Ptr) : Set (Mem × Mem) := {x | ∀ p ∈ ps, x.2 p = x.1 p}

/-- Only the cells `ps` change. -/
def changesOnly (ps : List Ptr) : Set (Mem × Mem) := {x | ∀ p, p ∉ ps → x.2 p = x.1 p}

instance (ps : List Ptr) : SetRel.IsRefl (keeps ps) := ⟨fun _ _ _ => rfl⟩

instance (ps : List Ptr) : SetRel.IsTrans (keeps ps) :=
  ⟨fun _ _ _ h₁ h₂ p hp => (h₂ p hp).trans (h₁ p hp)⟩

/-- **Code owning the cells `ps`, as a contract**: from where `f` returns, under others leaving
`ps` alone, it changes only `ps`, ending with them as `f` leaves them. -/
noncomputable def owning (ps : List Ptr) (f : Mem → Result (β × Mem)) : Comp C β :=
  Comp.contract (keeps ps) (changesOnly ps) {m | ∃ y, f m = ok y}
    fun b => {x | ∃ m, f x.1 = ok (b, m) ∧ ∀ p ∈ ps, x.2 p = m p}

/-! ### What the statements do -/

theorem bind_eq_ok_iff {α : Type} {x : Result α} {f : α → Result β} {y : β} :
    Std.bind x f = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := by
  rcases result_cases x with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl <;> simp

@[simp] theorem uncurry_mk {α γ : Type} (f : α → β → γ) (a : α) (b : β) :
    uncurry f (a, b) = f a b := rfl

@[simp] theorem mem_keeps_pair {a b : Ptr} {x : Mem × Mem} :
    x ∈ keeps [a, b] ↔ x.2 a = x.1 a ∧ x.2 b = x.1 b := by
  simp [keeps]

theorem load32_ok {p : Ptr} {m m' : Mem} {x : U32} :
    load32 p m = ok (x, m') ↔ m' = m ∧ m p = some (.u32 x) := by
  unfold load32 Mem.read
  rcases h : m p with _ | v
  · simp
  · cases v <;> simp [Val.toU32, eq_comm, and_comm]

theorem load32_ok' {p : Ptr} {m : Mem} :
    (∃ y, load32 p m = ok y) ↔ ∃ x, m p = some (.u32 x) := by
  simp only [Prod.exists, load32_ok]
  aesop

theorem store32_ok {p : Ptr} {m m' : Mem} {x : U32} {u : Unit} :
    store32 p x m = ok (u, m') ↔ m' = Function.update m p (some (.u32 x)) ∧ ∃ v, m p = some v := by
  unfold store32 Mem.write
  rcases m p with _ | v <;> simp [eq_comm]

theorem store32_ok' {p : Ptr} {m : Mem} {x : U32} :
    (∃ y, store32 p x m = ok y) ↔ ∃ v, m p = some v := by
  simp only [Prod.exists]
  constructor
  · rintro ⟨u, m', h⟩
    exact (store32_ok.mp h).2
  · intro h
    exact ⟨(), _, store32_ok.mpr ⟨rfl, h⟩⟩

theorem check_ok {r : Result β} {m m' : Mem} {b : β} :
    check r m = ok (b, m') ↔ m' = m ∧ r = ok b := by
  rcases result_cases r with ⟨c, rfl⟩ | ⟨e, rfl⟩ | rfl <;> simp [check, eq_comm, and_comm]

theorem check_ok' {r : Result β} {m : Mem} : (∃ y, check r m = ok y) ↔ ∃ b, r = ok b := by
  rcases result_cases r with ⟨c, rfl⟩ | ⟨e, rfl⟩ | rfl <;> simp [check]

/-! ### Keeping to the guarantee -/

theorem load32_guar (p : Ptr) (ps : List Ptr) (b : U32) :
    Set.diagonal Mem ∪ {x | load32 p x.1 = ok (b, x.2)} ⊆ changesOnly ps := by
  rintro ⟨m, m'⟩ (h | h)
  · cases h
    exact fun _ _ => rfl
  · obtain ⟨rfl, -⟩ := load32_ok.mp (show load32 p m = ok (b, m') from h)
    exact fun _ _ => rfl

theorem check_guar (r : Result β) (ps : List Ptr) (b : β) :
    Set.diagonal Mem ∪ {x | check r x.1 = ok (b, x.2)} ⊆ changesOnly ps := by
  rintro ⟨m, m'⟩ (h | h)
  · cases h
    exact fun _ _ => rfl
  · obtain ⟨rfl, -⟩ := check_ok.mp (show check r m = ok (b, m') from h)
    exact fun _ _ => rfl

theorem store32_guar {p : Ptr} {ps : List Ptr} (hp : p ∈ ps) (x : U32) (u : Unit) :
    Set.diagonal Mem ∪ {x' | store32 p x x'.1 = ok (u, x'.2)} ⊆ changesOnly ps := by
  rintro ⟨m, m'⟩ (h | h)
  · cases h
    exact fun _ _ => rfl
  · obtain ⟨rfl, -⟩ := store32_ok.mp (show store32 p x m = ok (u, m') from h)
    intro q hq
    exact Function.update_of_ne (by rintro rfl; exact hq hp) _ _

/-- Reading memory keeps to any guarantee of owned cells. -/
macro_rules
  | `(tactic| rg_side) => `(tactic| exact fun _ => RGAeneas.Heap.load32_guar _ _ _)

/-- So does arithmetic on locals. -/
macro_rules
  | `(tactic| rg_side) => `(tactic| exact fun _ => RGAeneas.Heap.check_guar _ _ _)

/-- Writing a cell keeps to a guarantee that it may change. -/
macro_rules
  | `(tactic| rg_side) => `(tactic| exact fun _ => RGAeneas.Heap.store32_guar (by simp) _ _)

/-! ### Aeneas's code on two cells -/

/-- Code on two `u32` cells, Aeneas's translation `f` of it run on their values. -/
def lift2 (f : U32 → U32 → Result (U32 × U32)) (p0 p1 : Ptr) (m : Mem) : Result (Unit × Mem) := do
  let (x0, m) ← load32 p0 m
  let (x1, m) ← load32 p1 m
  let r ← f x0 x1
  let ((), m) ← store32 p0 r.1 m
  store32 p1 r.2 m

variable {f : U32 → U32 → Result (U32 × U32)} {a b : Ptr} {s : Mem} {u : Unit}

/-- Where `lift2 f` returns: both cells hold `u32`s, on which `f` returns, written back. -/
theorem lift2_ok {m : Mem} :
    lift2 f a b s = ok (u, m) ↔ ∃ x z r, s a = some (.u32 x) ∧ s b = some (.u32 z) ∧
      f x z = ok r ∧
      m = Function.update (Function.update s a (some (.u32 r.1))) b (some (.u32 r.2)) := by
  simp only [lift2, bind_eq_ok_iff, uncurry_mk, Prod.exists, load32_ok, store32_ok, and_assoc,
    exists_eq_left, exists_and_left]
  constructor
  · rintro ⟨x, hx, z, hz, r1, r2, hr, -, rfl, -⟩
    exact ⟨x, hx, z, hz, r1, r2, hr, rfl⟩
  · rintro ⟨x, hx, z, hz, r1, r2, hr, rfl⟩
    refine ⟨x, hx, z, hz, r1, r2, hr, ⟨_, hx⟩, rfl, (), ?_⟩
    by_cases h : b = a
    · subst h
      exact ⟨_, Function.update_self ..⟩
    · exact ⟨_, (Function.update_of_ne h _ _).trans hz⟩

theorem lift2_ok' : (∃ y, lift2 f a b s = ok y) ↔
    ∃ x z r, s a = some (.u32 x) ∧ s b = some (.u32 z) ∧ f x z = ok r := by
  constructor
  · rintro ⟨⟨⟨⟩, m⟩, h⟩
    obtain ⟨x, z, r, hx, hz, hr, -⟩ := lift2_ok.mp h
    exact ⟨x, z, r, hx, hz, hr⟩
  · rintro ⟨x, z, r, hx, hz, hr⟩
    exact ⟨((), _), lift2_ok.mpr ⟨x, z, r, hx, hz, hr, rfl⟩⟩

theorem exists_lift2_ok {P : Mem → Prop} :
    (∃ m, lift2 f a b s = ok (u, m) ∧ P m) ↔ ∃ x z r, s a = some (.u32 x) ∧
      s b = some (.u32 z) ∧ f x z = ok r ∧
      P (Function.update (Function.update s a (some (.u32 r.1))) b (some (.u32 r.2))) := by
  constructor
  · rintro ⟨m, h, hP⟩
    obtain ⟨x, z, r, hx, hz, hr, rfl⟩ := lift2_ok.mp h
    exact ⟨x, z, r, hx, hz, hr, hP⟩
  · rintro ⟨x, z, r, hx, hz, hr, hP⟩
    exact ⟨_, lift2_ok.mpr ⟨x, z, r, hx, hz, hr, rfl⟩, hP⟩

end RGAeneas.Heap
