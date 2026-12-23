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

/-- `assert!(b == expected)`: panic where it fails. -/
def assertB (b expected : Bool) : Result Unit :=
  if b = expected then ok () else fail .panic

instance : Inhabited Ptr := ⟨⟨.blk 0, 0⟩⟩

/-- The cell `i` elements on from `p`. -/
def Ptr.at (p : Ptr) (i : ℕ) : Ptr := { p with off := p.off + i }

/-- `<*mut T>::add`: an offset in elements. Reducibly `Ptr.at`, so that separation logic matches
cells reached either way. -/
abbrev Ptr.add (p : Ptr) (i : Usize) : Ptr := p.at i.val

/-- A slice reference, `&[u32]` or `&mut [u32]`: its first cell and its length. -/
structure Sl where
  ptr : Ptr
  len : Usize

instance : Inhabited Sl := ⟨⟨default, 0#usize⟩⟩

/-- `&s[i]`: the cell of element `i`, panicking out of bounds. -/
def Sl.index (s : Sl) (i : Usize) : Result Ptr :=
  if i.val < s.len.val then ok (s.ptr.add i) else fail .panic

/-- Others leave the cells `ps` alone. -/
def keeps (ps : List Ptr) : Set (Mem × Mem) := {x | ∀ p ∈ ps, x.2 p = x.1 p}

/-- Only the cells `ps` change. -/
def changesOnly (ps : List Ptr) : Set (Mem × Mem) := {x | ∀ p, p ∉ ps → x.2 p = x.1 p}

instance (ps : List Ptr) : SetRel.IsRefl (keeps ps) := ⟨fun _ _ _ => rfl⟩

instance (ps : List Ptr) : SetRel.IsTrans (keeps ps) :=
  ⟨fun _ _ _ h₁ h₂ p hp => (h₂ p hp).trans (h₁ p hp)⟩

instance (ps : List Ptr) : SetRel.IsRefl (changesOnly ps) := ⟨fun _ _ _ => rfl⟩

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

/-- Writing a cell keeps to a guarantee that it may change, where that is shown by `simp`;
otherwise `rg_vcgen` asks it only from where the write is made. -/
macro_rules
  | `(tactic| rg_side) =>
    `(tactic| (refine fun _ => RGAeneas.Heap.store32_guar ?_ _ _; simp; done))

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

/-! ### Slices of cells -/


@[simp] theorem Ptr.add_eq_at (p : Ptr) (i : Usize) : p.add i = p.at i.val := rfl

@[simp] theorem Ptr.at_zero (p : Ptr) : p.at 0 = p := rfl

theorem Ptr.at_inj {p : Ptr} {i j : ℕ} : p.at i = p.at j ↔ i = j := by
  simp [Ptr.at, Ptr.mk.injEq]

theorem Ptr.at_at (p : Ptr) (i j : ℕ) : (p.at i).at j = p.at (i + j) := by
  simp [Ptr.at, Nat.add_assoc]

theorem Sl.index_ok {s : Sl} {i : Usize} {p : Ptr} :
    s.index i = ok p ↔ i.val < s.len.val ∧ p = s.ptr.at i.val := by
  unfold Sl.index
  split_ifs with h <;> simp [h, eq_comm]

theorem Sl.index_ok' {s : Sl} {i : Usize} : (∃ p, s.index i = ok p) ↔ i.val < s.len.val := by
  unfold Sl.index
  split_ifs with h <;> simp [h]

/-- The cells of a slice. -/
def Sl.cells (s : Sl) : List Ptr := (List.range s.len.val).map s.ptr.at

@[simp] theorem Sl.mem_cells {s : Sl} {q : Ptr} :
    q ∈ s.cells ↔ ∃ i < s.len.val, s.ptr.at i = q := by
  simp [Sl.cells]

/-- The `u32`s in the `n` cells from `p`. -/
def loadN (p : Ptr) : ℕ → Mem → Result (List U32)
  | 0, _ => ok []
  | n + 1, m => do
    let (x, _) ← load32 p m
    let xs ← loadN (p.at 1) n m
    ok (x :: xs)

/-- Memory with `ys` written into the cells from `p`. -/
def Mem.writeN (m : Mem) (p : Ptr) (ys : List U32) : Mem := fun q =>
  if h : q.base = p.base ∧ p.off ≤ q.off ∧ q.off - p.off < ys.length then
    some (.u32 ys[q.off - p.off]) else m q

open Classical in
/-- `ys` written into the cells from `p`, each live. -/
noncomputable def storeN (p : Ptr) (ys : List U32) (m : Mem) : Result Mem :=
  if ∀ i < ys.length, ∃ v, m (p.at i) = some v then ok (m.writeN p ys) else fail .undef

/-- **Code on a slice of `u32`s, Aeneas's translation `f` of it run on their values**, written
back; a slice keeps its length. -/
noncomputable def liftSl (f : Slice U32 → Result (Slice U32)) (s : Sl) (m : Mem) :
    Result (Unit × Mem) := do
  let xs ← loadN s.ptr s.len.val m
  if h : xs.length ≤ Usize.max then
    let ys ← f (Slice.from xs h)
    if ys.val.length = xs.length then
      let m ← storeN s.ptr ys.val m
      ok ((), m)
    else fail .undef
  else fail .undef

/-- The cells from `p` hold `xs`. -/
def Mem.HoldsN (m : Mem) (p : Ptr) (xs : List U32) : Prop :=
  ∀ i (h : i < xs.length), m (p.at i) = some (.u32 xs[i])

theorem loadN_ok {p : Ptr} {n : ℕ} {m : Mem} {xs : List U32} :
    loadN p n m = ok xs ↔ xs.length = n ∧ m.HoldsN p xs := by
  induction n generalizing p xs with
  | zero =>
    cases xs <;> simp [loadN, Mem.HoldsN]
  | succ n ih =>
    simp only [loadN, bind_eq_ok_iff, Prod.exists, load32_ok, uncurry_mk]
    constructor
    · rintro ⟨x, _, ⟨rfl, hx⟩, ys, hys, h⟩
      obtain ⟨hl, hh⟩ := ih.mp hys
      simp only [ok.injEq] at h
      subst h
      refine ⟨by simp [hl], ?_⟩
      rintro (_ | i) hi
      · simpa using hx
      · simpa [Ptr.at_at, Nat.add_comm] using hh i (by simpa using hi)
    · rintro ⟨hl, hh⟩
      cases xs with
      | nil => simp at hl
      | cons x ys =>
        have h0 := hh 0 (by simp)
        rw [List.getElem_cons_zero] at h0
        refine ⟨x, m, ⟨rfl, by simpa using h0⟩, ys,
          ih.mpr ⟨by simpa using hl, fun i hi => ?_⟩, rfl⟩
        have := hh (i + 1) (by simpa using hi)
        rw [List.getElem_cons_succ] at this
        simpa [Ptr.at_at, Nat.add_comm] using this

theorem storeN_ok {p : Ptr} {ys : List U32} {m m' : Mem} :
    storeN p ys m = ok m' ↔
      (∀ i < ys.length, ∃ v, m (p.at i) = some v) ∧ m' = m.writeN p ys := by
  unfold storeN
  split_ifs with h
  · exact ⟨fun e => ⟨h, (Result.ok_injective e).symm⟩, fun ⟨_, e⟩ => e ▸ rfl⟩
  · exact ⟨fun e => by simp at e, fun ⟨h', _⟩ => absurd h' h⟩

theorem writeN_at (m : Mem) (p : Ptr) (ys : List U32) (i : ℕ) :
    m.writeN p ys (p.at i) = if h : i < ys.length then some (.u32 ys[i]) else m (p.at i) := by
  simp [Mem.writeN, Ptr.at]

theorem writeN_of_ne {m : Mem} {p q : Ptr} {ys : List U32} (h : ∀ i < ys.length, p.at i ≠ q) :
    m.writeN p ys q = m q := by
  unfold Mem.writeN
  split_ifs with hc
  · obtain ⟨hb, hle, hlt⟩ := hc
    exact absurd (by cases p; cases q; simp_all [Ptr.at]) (h _ hlt)
  · rfl

/-- Where `liftSl f` returns: the slice's cells hold `u32`s, on which `f` returns a slice of the
same length, written back. -/
theorem liftSl_ok {f : Slice U32 → Result (Slice U32)} {s : Sl} {m m' : Mem} {u : Unit} :
    liftSl f s m = ok (u, m') ↔ ∃ a b : Slice U32, a.val.length = s.len.val ∧
      m.HoldsN s.ptr a.val ∧ f a = ok b ∧ b.val.length = a.val.length ∧
      m' = m.writeN s.ptr b.val := by
  unfold liftSl
  simp only [bind_eq_ok_iff, loadN_ok]
  constructor
  · rintro ⟨xs, ⟨hl, hh⟩, h⟩
    split_ifs at h with h₁
    · obtain ⟨b, hb, h⟩ := bind_eq_ok_iff.mp h
      split_ifs at h with h₂
      · obtain ⟨m'', hs, h⟩ := bind_eq_ok_iff.mp h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨Slice.from xs h₁, b, by simpa using hl, by simpa using hh, hb,
          by simpa using h₂, (storeN_ok.mp hs).2⟩
      · simp at h
    · simp at h
  · rintro ⟨a, b, hl, hh, hb, hbl, rfl⟩
    refine ⟨a.val, ⟨hl, hh⟩, ?_⟩
    simp only [a.property, ↓reduceDIte, Slice.val_from, hb, bind_ok, hbl, ↓reduceIte]
    have : storeN s.ptr b.val m = ok (m.writeN s.ptr b.val) :=
      storeN_ok.mpr ⟨fun i hi => ⟨_, hh i (hbl ▸ hi)⟩, rfl⟩
    rw [this, bind_ok]

theorem liftSl_ok' {f : Slice U32 → Result (Slice U32)} {s : Sl} {m : Mem} :
    (∃ y, liftSl f s m = ok y) ↔ ∃ a b : Slice U32, a.val.length = s.len.val ∧
      m.HoldsN s.ptr a.val ∧ f a = ok b ∧ b.val.length = a.val.length := by
  constructor
  · rintro ⟨⟨⟨⟩, m'⟩, h⟩
    obtain ⟨a, b, h₁, h₂, h₃, h₄, -⟩ := liftSl_ok.mp h
    exact ⟨a, b, h₁, h₂, h₃, h₄⟩
  · rintro ⟨a, b, h₁, h₂, h₃, h₄⟩
    exact ⟨((), _), liftSl_ok.mpr ⟨a, b, h₁, h₂, h₃, h₄, rfl⟩⟩

theorem exists_liftSl_ok {f : Slice U32 → Result (Slice U32)} {s : Sl} {m : Mem} {u : Unit}
    {P : Mem → Prop} :
    (∃ m', liftSl f s m = ok (u, m') ∧ P m') ↔ ∃ a b : Slice U32, a.val.length = s.len.val ∧
      m.HoldsN s.ptr a.val ∧ f a = ok b ∧ b.val.length = a.val.length ∧
      P (m.writeN s.ptr b.val) := by
  constructor
  · rintro ⟨m', h, hP⟩
    obtain ⟨a, b, h₁, h₂, h₃, h₄, rfl⟩ := liftSl_ok.mp h
    exact ⟨a, b, h₁, h₂, h₃, h₄, hP⟩
  · rintro ⟨a, b, h₁, h₂, h₃, h₄, hP⟩
    exact ⟨_, liftSl_ok.mpr ⟨a, b, h₁, h₂, h₃, h₄, rfl⟩, hP⟩

/-- Others leave a slice's cells alone. -/
theorem mem_keeps_cells {s : Sl} {x : Mem × Mem} :
    x ∈ keeps s.cells ↔ ∀ i < s.len.val, x.2 (s.ptr.at i) = x.1 (s.ptr.at i) := by
  simp only [keeps, Sl.mem_cells]
  constructor
  · exact fun h i hi => h _ ⟨i, hi, rfl⟩
  · rintro h _ ⟨i, hi, rfl⟩
    exact h i hi

/-- Others leaving more cells alone leave these alone. -/
theorem keeps_anti {ps qs : List Ptr} (h : ∀ p ∈ ps, p ∈ qs) : keeps qs ⊆ keeps ps :=
  fun _ hx p hp => hx p (h p hp)

/-- Changing only these cells changes only more. -/
theorem changesOnly_mono {ps qs : List Ptr} (h : ∀ p ∈ ps, p ∈ qs) :
    changesOnly ps ⊆ changesOnly qs :=
  fun _ hx p hp => hx p fun h' => hp (h p h')

/-- **What others leave alone and a callee does not touch is kept**: through steps of others
keeping `qs` and of a callee changing only `ps`, a cell of `qs` outside `ps` is kept. -/
theorem relRTC_keeps_changesOnly {ps qs : List Ptr} {a b : Mem}
    (hx : (a, b) ∈ relRTC (keeps qs ∪ changesOnly ps)) {p : Ptr} (hq : p ∈ qs) (hp : p ∉ ps) :
    b p = a p := by
  change Relation.ReflTransGen _ a b at hx
  induction hx with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with h | h
    · exact (h p hq).trans ih
    · exact (h p hp).trans ih

end RGAeneas.Heap
