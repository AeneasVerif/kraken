module

public import LeanQbe.T.Logic.FrameCalc.Std.Bytes

/-!
# `framecalc` standard module: `Region`

`region a n` has arbitrary contents: the `→` rule opens its existential on the root (rule 2 of
§3.3) without refolding on repack; `region_of_bytes` folds back on demand (`←`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FC

open Std Std.ExtHashMap LeanQbe.T

/-- A zero-length region target is satisfied by `emp`. -/
@[framecalc ←]
theorem region_zero_of_emp (a : BitVec 64) (n : Nat) (h : n = 0) (m : Mem 64) (hm : emp m) :
    region a n m := by
  subst h
  exact ⟨[], rfl, (bytes_nil_imp a m hm).symm⟩

/-- A `region` target from a buffer of the right length (backward; `bs` becomes an unknown, its
length an obligation coupled to the target). -/
@[framecalc ←]
theorem region_of_bytes (a : BitVec 64) (n : Nat) (bs : List UInt8) (hl : Later (bs.length = n))
    (m : Mem 64) (h : bytes a bs m) : region a n m :=
  ⟨bs, hl, h.symm⟩

/-- A zero-length region is `emp` (drops empty leftover source regions). -/
@[framecalc →]
theorem region_len0 (a : BitVec 64) (n : Nat) (h : n = 0) (m : Mem 64) (hm : region a n m) :
    emp m := by
  obtain ⟨bs, hl, hm⟩ := hm
  rw [h] at hl
  exact bytes_len0 a bs hl m hm.symm

@[framecalc →]
theorem region_open (a : BitVec 64) (n : Nat) (m : Mem 64) (h : region a n m) :
    ∃ bs : List UInt8, bs.length = n ∧ bytes a bs m := by
  obtain ⟨bs, hl, hm⟩ := h
  exact ⟨bs, hl, hm.symm⟩

end LeanQbe.T.FC
