import Aeneas

/-!
# A quick memory model for translated unsafe Rust

Not a sound semantics of Rust: a model to translate unsafe code into, whose soundness is to be
checked against binaries by refinement. Memory is a map from pointers to typed cells; a pointer is
an allocation and an offset in elements. Locals are cells too: `loc k fr` is local `k` of the frame
at depth `fr`, a call running in the frame below its caller's. Reading or writing a cell that is
not live, or a value of the wrong kind, fails.
-/

namespace RGAeneas.Heap

open Aeneas Aeneas.Std Result

/-- An allocation: a local of a frame, or a block. -/
inductive Base where
  | loc (fr k : ℕ)
  | blk (a : ℕ)
deriving DecidableEq

/-- A pointer: an allocation and an offset in elements. -/
structure Ptr where
  base : Base
  off : ℕ
deriving DecidableEq

/-- A value in a cell. -/
inductive Val where
  | unit
  | bool (b : Bool)
  | u32 (v : U32)
  | usize (v : Usize)
  | ptr (p : Ptr)

instance : Inhabited Val := ⟨.unit⟩

/-- Memory: the live cells and what they hold. -/
abbrev Mem := Ptr → Option Val

/-- The cell of local `k` of frame `fr`, by default the outermost. -/
def loc (k : ℕ) (fr : ℕ := 0) : Ptr := ⟨.loc fr k, 0⟩

@[simp] theorem loc_inj {a b f g : ℕ} : loc a f = loc b g ↔ a = b ∧ f = g := by
  simp [loc, and_comm]

@[simp] theorem blk_ne_loc {a j k f : ℕ} : (⟨.blk a, j⟩ : Ptr) ≠ loc k f := by simp [loc]

@[simp] theorem loc_ne_blk {a j k f : ℕ} : loc k f ≠ (⟨.blk a, j⟩ : Ptr) := by simp [loc]

/-- A cell outside every frame. -/
def Ptr.IsCell (p : Ptr) : Prop := ∀ k f, p ≠ loc k f

/-- Which local of frame `fr` a pointer is, if any. -/
def Ptr.localOf (p : Ptr) (fr : ℕ) : Option ℕ :=
  match p with
  | ⟨.loc f k, 0⟩ => if f = fr then some k else none
  | _ => none

@[simp] theorem localOf_loc {k f fr : ℕ} : (loc k f).localOf fr = if f = fr then some k else none :=
  rfl

theorem localOf_eq_none {p : Ptr} {fr : ℕ} (h : ∀ k, p ≠ loc k fr) : p.localOf fr = none := by
  rcases p with ⟨⟨f, k⟩ | a, _ | o⟩ <;> simp only [Ptr.localOf]
  split_ifs with hf
  · subst hf
    exact absurd rfl (h k)
  · rfl

/-- The locals of a frame, as a value: what a function keeps between its steps. -/
abbrev Frame := ℕ → Option Val

namespace Mem

/-- Memory with the frame `fr` holding `s`. -/
def restore (m : Mem) (fr : ℕ) (s : Frame) : Mem := fun p =>
  match p.localOf fr with
  | some k => s k
  | none => m p

/-- The locals of frame `fr`. -/
def frame (m : Mem) (fr : ℕ) : Frame := fun k => m (loc k fr)

/-- Memory without the frame `fr`. -/
def clear (m : Mem) (fr : ℕ) : Mem := m.restore fr fun _ => none

@[simp] theorem restore_loc {m : Mem} {fr k f : ℕ} {s : Frame} :
    m.restore fr s (loc k f) = if f = fr then s k else m (loc k f) := by
  simp only [restore, localOf_loc]
  split_ifs <;> rfl

theorem restore_cell {m : Mem} {fr : ℕ} {s : Frame} {p : Ptr} (h : p.IsCell) :
    m.restore fr s p = m p := by
  simp only [restore, localOf_eq_none fun k => h k fr]

@[simp] theorem frame_apply {m : Mem} {fr k : ℕ} : m.frame fr k = m (loc k fr) := rfl

def read (m : Mem) (p : Ptr) : Result Val :=
  match m p with
  | some v => ok v
  | none => fail .undef

def write (m : Mem) (p : Ptr) (v : Val) : Result Mem :=
  match m p with
  | some _ => ok (Function.update m p (some v))
  | none => fail .undef

/-- `StorageLive`: the cell exists, holding nothing yet. -/
def live (m : Mem) (p : Ptr) : Mem := Function.update m p (some .unit)

/-- `StorageDead`: the cell is gone. -/
def dead (m : Mem) (p : Ptr) : Mem := Function.update m p none

end Mem

/-- Arguments into locals `i`, `i + 1`, … of frame `fr`. -/
def passArgs (fr : ℕ) : ℕ → List Val → Mem → Result Mem
  | _, [], m => ok m
  | i, v :: vs, m => do
    let m := m.live (loc i fr)
    let m ← m.write (loc i fr) v
    passArgs fr (i + 1) vs m

/-- A call of `f` in frame `fr`: the arguments in its locals 1, 2, …, the result taken from its
local 0. -/
def callFn (f : ℕ → Mem → Result Mem) (fr : ℕ) (args : List Val) (m : Mem) :
    Result (Val × Mem) := do
  let m ← passArgs fr 1 args m
  let m ← f fr m
  let r ← m.read (loc 0 fr)
  ok (r, m.dead (loc 0 fr))

namespace Val

def toBool : Val → Result Bool
  | .bool b => ok b
  | _ => fail .undef

def toU32 : Val → Result U32
  | .u32 v => ok v
  | _ => fail .undef

def toPtr : Val → Result Ptr
  | .ptr p => ok p
  | _ => fail .undef

/-- `<`, on integers of the same kind. -/
def lt : Val → Val → Result Val
  | .u32 a, .u32 b => ok (.bool (decide (a.val < b.val)))
  | .usize a, .usize b => ok (.bool (decide (a.val < b.val)))
  | _, _ => fail .undef

/-- `+`, panicking on overflow. -/
def addPanic : Val → Val → Result Val
  | .u32 a, .u32 b => do let c ← a + b; ok (.u32 c)
  | .usize a, .usize b => do let c ← a + b; ok (.usize c)
  | _, _ => fail .undef

/-- `-`, panicking on underflow. -/
def subPanic : Val → Val → Result Val
  | .u32 a, .u32 b => do let c ← a - b; ok (.u32 c)
  | .usize a, .usize b => do let c ← a - b; ok (.usize c)
  | _, _ => fail .undef

/-- `u32::wrapping_add`. -/
def u32WrappingAdd : Val → Val → Result Val
  | .u32 a, .u32 b => ok (.u32 (core.num.U32.wrapping_add a b))
  | _, _ => fail .undef

/-- `<*const T>::add`: an offset in elements. -/
def ptrAdd : Val → Val → Result Val
  | .ptr p, .usize i => ok (.ptr { p with off := p.off + i.val })
  | _, _ => fail .undef

end Val

/-! ### Frames out of memory -/

theorem eq_loc_of_localOf {p : Ptr} {fr k : ℕ} (h : p.localOf fr = some k) : p = loc k fr := by
  rcases p with ⟨⟨f, j⟩ | a, _ | o⟩ <;> simp only [Ptr.localOf] at h
  · split_ifs at h with hf
    · cases h
      subst hf
      rfl
  all_goals cases h

/-- Clearing a frame that is not there leaves memory alone. -/
theorem clear_of_free {m : Mem} {fr : ℕ} (h : ∀ k, m (loc k fr) = none) : m.clear fr = m := by
  funext p
  simp only [Mem.clear, Mem.restore]
  cases hp : p.localOf fr with
  | none => rfl
  | some k => rw [eq_loc_of_localOf hp, h]

@[simp] theorem clear_update_loc {m : Mem} {fr k : ℕ} {v : Option Val} :
    Mem.clear (Function.update m (loc k fr) v) fr = m.clear fr := by
  funext p
  simp only [Mem.clear, Mem.restore]
  cases hp : p.localOf fr with
  | none =>
    rw [Function.update_of_ne]
    rintro rfl
    simp at hp
  | some j => rfl

@[simp] theorem clear_restore {m : Mem} {fr : ℕ} {s : Frame} :
    Mem.clear (m.restore fr s) fr = m.clear fr := by
  funext p
  simp only [Mem.clear, Mem.restore]
  cases p.localOf fr <;> rfl

theorem clear_update_cell {m : Mem} {fr : ℕ} {p : Ptr} (hp : p.IsCell) {v : Option Val} :
    Mem.clear (Function.update m p v) fr = Function.update (m.clear fr) p v := by
  funext q
  simp only [Mem.clear, Mem.restore]
  cases hq : q.localOf fr with
  | none => by_cases h : q = p <;> simp [h, Mem.restore, hq]
  | some k =>
    rw [eq_loc_of_localOf hq]
    simp [Ne.symm (hp k fr)]

end RGAeneas.Heap
