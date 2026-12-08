module

public import Kraken.Layout

@[expose] public section

namespace Kraken

variable {Instr Const : Type}

/-- Program-independent placement data (the pre-dependent `Kraken.Layout Instr Const`). -/
structure LayoutSpec (Instr Const : Type) where
  start : Int64
  instrSize : Nat → Nat
  instrSize_pos : ∀ i, 0 < instrSize i

namespace LayoutSpec

/-- Directive-indexed size (the old `Kraken.Layout.size`). -/
def size (L : LayoutSpec Instr Const) : Directive Instr Const → Nat → Nat
  | .instr _, i => L.instrSize i
  | .label _, _ => 0
  | .byteArray arr, _ => arr.size
  | .word bytes _, _ => bytes

@[reducible] def toLayout (L : LayoutSpec Instr Const) (p : Program Instr Const) : Layout p :=
  ⟨L.start, L.instrSize, L.instrSize_pos⟩

/-- Definitionally `Layout.apply p (L.toLayout p)`, so `Host.exe = L.apply prog := rfl` survives.
Keep non-reducible so `simp [apply_eq]` matches it. -/
def apply (L : LayoutSpec Instr Const) (p : Program Instr Const) : Executable Instr Const :=
  Layout.apply p (L.toLayout p)

theorem toLayout_size (L : LayoutSpec Instr Const) {p : Program Instr Const} {i : Nat}
    {d : Directive Instr Const} (h : p[i]? = some d) : (L.toLayout p).size i = L.size d i := by
  unfold Layout.size; rw [h]; cases d <;> rfl

/-- Restores the old `unfold Kraken.Layout.apply` normal form. -/
theorem apply_eq (L : LayoutSpec Instr Const) (p : Program Instr Const) :
    L.apply p = { startAddr := L.start,
                  program := p.mapIdx fun i d => { directive := d, size := L.size d i } } := by
  simp only [apply, Layout.apply, Executable.mk.injEq]
  refine ⟨rfl, List.ext_getElem? fun i => ?_⟩
  simp only [List.getElem?_mapIdx]
  cases h : p[i]? with
  | none => simp
  | some d =>
    simp only [Option.map_some, Option.some.injEq, Sized.mk.injEq, true_and]
    rw [toLayout_size L h]

theorem apply_getElem? (L : LayoutSpec Instr Const) (p : Program Instr Const) (i : Nat) :
    (L.apply p).program[i]? = p[i]?.map fun d => { directive := d, size := L.size d i } := by
  rw [apply_eq]; simp [List.getElem?_mapIdx]

end LayoutSpec

@[reducible] def Layout.toSpec {p : Program Instr Const} (l : Layout p) : LayoutSpec Instr Const :=
  ⟨l.start, l.instrSize, l.instrSize_pos⟩

@[simp] theorem LayoutSpec.toLayout_toSpec (L : LayoutSpec Instr Const) (p : Program Instr Const) :
    (L.toLayout p).toSpec = L := rfl

@[simp] theorem Layout.toLayout_toSpec {p : Program Instr Const} (l : Layout p) :
    l.toSpec.toLayout p = l := rfl

end Kraken
