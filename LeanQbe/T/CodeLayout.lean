module

public import Kraken.Layout

/-!
# Program-Independent `LayoutSpec` and `Executable.sizeBefore` Lemmas

Relocated out of `Kraken/LayoutSpec.lean` and `Kraken/Layout.lean` so `Kraken/Layout.lean`
stays verbatim upstream. Named `CodeLayout` (not `*Spec`) so executable-root firewall
checks `[L4]`/`[M1]` do not classify this pure layout adapter as a verification spec module.
-/

set_option autoImplicit false

@[expose] public section

namespace Kraken

variable {Instr Const : Type}

/-- Program-independent placement data (the pre-dependent `Kraken.Layout Instr Const`). -/
structure LayoutSpec (Instr Const : Type) where
  start : Int64
  instrSize : Nat → Nat
  instrSize_pos : ∀ i, 0 < instrSize i
  alignSize : Nat → Nat := fun _ => 0

namespace LayoutSpec

/-- Directive-indexed size (the old `Kraken.Layout.size`). -/
def size (L : LayoutSpec Instr Const) : Directive Instr Const → Nat → Nat
  | .instr _, i => L.instrSize i
  | .label _, _ => 0
  | .byteArray arr, _ => arr.size
  | .word bytes _, _ => bytes
  | .align _ _, i => L.alignSize i
  | .nop _, i => L.instrSize i
  | .nops bytes, _ => bytes

@[reducible] def toLayout (L : LayoutSpec Instr Const) (p : Program Instr Const) : Layout p :=
  ⟨L.start, L.instrSize, L.instrSize_pos, L.alignSize⟩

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
  ⟨l.start, l.instrSize, l.instrSize_pos, l.alignSize⟩

@[simp] theorem LayoutSpec.toLayout_toSpec (L : LayoutSpec Instr Const) (p : Program Instr Const) :
    (L.toLayout p).toSpec = L := rfl

@[simp] theorem Layout.toLayout_toSpec {p : Program Instr Const} (l : Layout p) :
    l.toSpec.toLayout p = l := rfl

theorem Executable.sizeBefore_le_total (e : Executable Instr Const) (j : Nat) :
    e.sizeBefore j ≤ e.sizeBefore e.program.length := by
  rcases Nat.le_total j e.program.length with h | h
  · exact e.sizeBefore_mono h
  · simp [sizeBefore, List.take_of_length_le h]

/--
If the whole executable is smaller than `2 ^ 64` bytes, then directives at the same address have the
same offset. This discharges `Host.addr_determines_offset` for concrete executables.
-/
theorem Executable.sizeBefore_eq_of_addrOf_eq (e : Executable Instr Const)
    (hsmall : e.sizeBefore e.program.length < 2 ^ 64) {j k : Nat}
    (h : e.addrOf j = e.addrOf k) : e.sizeBefore j = e.sizeBefore k := by
  have hj := e.sizeBefore_le_total j
  have hk := e.sizeBefore_le_total k
  have h' := congrArg (fun x => x.toBitVec.toNat) ((Int64.add_right_inj _).mp h)
  simp only [Int64.toBitVec_ofNat', BitVec.toNat_ofNat] at h'
  omega

end Kraken
