/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Tier0
public import LeanQbe.T.Examples.BRep.Spec.Tier0
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — Core Pure-GPR Tier 0 Kernels (`BRep/Proofs/Tier0BaseWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`, `fperm`, `set_option framecalc.check true`,
`set_option framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs for:
* `brep_f64_bits_to_key_wp`
* `brep_key_to_f64_bits_wp`
* `brep_fb64_set_indet_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.Tier0
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Monotonic IEEE-754 Order-Key Bijection (`brep_f64_bits_to_key`, `brep_key_to_f64_bits`) -/

public theorem brep_f64_bits_to_key_wp (Γ : Env) :
    ∀ xs m Q X, brepF64BitsToKeySpec xs m Q X → Func.wp Γ brep_f64_bits_to_key.body xs m Q X := by
  dsimp [brep_f64_bits_to_key]
  rintro ⟨u, ⟨⟩⟩ m Q X hQ
  dsimp only [brepF64BitsToKeySpec] at hQ
  unfold Func.wp brep_f64_bits_to_key_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : (u &&& 0x7FFFFFFFFFFFFFFF#64 == 0#64) = true := beq_iff_eq.mpr hc
        simpa [f64BitsToKey, h0] using hQ
    · ftactic =>
        have h0 : (u &&& 0x7FFFFFFFFFFFFFFF#64 == 0#64) = false :=
          beq_eq_false_iff_ne.mpr (by assumption)
        have h1 : ((u &&& 0x8000000000000000#64) != 0#64) = true := bne_iff_ne.mpr hc
        have hnot : u ^^^ 0xFFFFFFFFFFFFFFFF#64 = ~~~u := by
          change u ^^^ BitVec.allOnes 64 = ~~~u; exact BitVec.xor_allOnes
        simpa [f64BitsToKey, h0, h1, hnot] using hQ
    · ftactic =>
        have h0 : (u &&& 0x7FFFFFFFFFFFFFFF#64 == 0#64) = false :=
          beq_eq_false_iff_ne.mpr (by assumption)
        have h1 : ((u &&& 0x8000000000000000#64) != 0#64) = false := by
          change ((u &&& 0x8000000000000000#64) != 0#64) = false
          rw [bne_eq_false_iff_eq]; exact hc
        simpa [f64BitsToKey, h0, h1] using hQ

public theorem brep_key_to_f64_bits_wp (Γ : Env) :
    ∀ xs m Q X, brepKeyToF64BitsSpec xs m Q X → Func.wp Γ brep_key_to_f64_bits.body xs m Q X := by
  dsimp [brep_key_to_f64_bits]
  rintro ⟨k, ⟨⟩⟩ m Q X hQ
  dsimp only [brepKeyToF64BitsSpec] at hQ
  unfold Func.wp brep_key_to_f64_bits_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : (k == 0x8000000000000000#64) = true := beq_iff_eq.mpr hc
        simpa [keyToF64Bits, h0] using hQ
    · ftactic =>
        have h0 : (k == 0x8000000000000000#64) = false :=
          beq_eq_false_iff_ne.mpr (by assumption)
        have h1 : ((k &&& 0x8000000000000000#64) != 0#64) = true := bne_iff_ne.mpr hc
        simpa [keyToF64Bits, h0, h1] using hQ
    · ftactic =>
        have h0 : (k == 0x8000000000000000#64) = false :=
          beq_eq_false_iff_ne.mpr (by assumption)
        have h1 : ((k &&& 0x8000000000000000#64) != 0#64) = false := by
          rw [bne_eq_false_iff_eq]; exact hc
        have hnot : k ^^^ 0xFFFFFFFFFFFFFFFF#64 = ~~~k := by
          change k ^^^ BitVec.allOnes 64 = ~~~k; exact BitVec.xor_allOnes
        simpa [keyToF64Bits, h0, h1, hnot] using hQ

/-! ## 2. `brep_fb64_set_indet` -/

private theorem fb64Slot_store {p : BitVec 64} (w : Fb64Word) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p w.mid_m) i32 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m) i32 (p + 12#64) ∧
    (Fb64WordAt p w ⋆ R)
      (storeMem (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m)
        i32 (p + 12#64) w.exp) := by
  obtain ⟨m1, m2, hu, hd, ⟨m0, r0, e0, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p m0 ⋆ cell (t := i32) (p + 8#64) r0 ⋆
      cell (t := i32) (p + 12#64) e0) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hf0 : (cell64 p m0 ⋆ (cell (t := i32) (p + 8#64) r0 ⋆
      cell (t := i32) (p + 12#64) e0 ⋆ R)) m := by
    fperm h0
  obtain ⟨hok0, hm1'⟩ := store_cell64 w.mid_m hf0
  have hf1 : (cell (t := i32) (p + 8#64) r0 ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 12#64) e0 ⋆ R))
      (storeMem m i64 p w.mid_m) := by fperm hm1'
  obtain ⟨hok1, hm2'⟩ := store_cell (t := i32) w.rad_m (by decide) hf1
  have hf2 : (cell (t := i32) (p + 12#64) e0 ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 8#64) w.rad_m ⋆ R))
      (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m) := by fperm hm2'
  obtain ⟨hok2, hm3'⟩ := store_cell (t := i32) w.exp (by decide) hf2
  refine ⟨hok0, hok1, hok2, ?_⟩
  unfold Fb64WordAt
  fperm hm3'

public theorem brep_fb64_set_indet_wp (Γ : Env) :
    ∀ xs m Q X, brepFb64SetIndetSpec xs m Q X → Func.wp Γ brep_fb64_set_indet.body xs m Q X := by
  dsimp [brep_fb64_set_indet]
  rintro ⟨resPtr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  unfold Func.wp brep_fb64_set_indet_body
  let w : Fb64Word := ⟨0#64, fb64IndetRad, 0#32⟩
  obtain ⟨hok0, hok1, hok2, hm'⟩ := fb64Slot_store w hm
  sym =>
    fsteps
    tactic =>
      exact ⟨hok0, hok1, hok2, hQ w _ (Or.inl rfl) (fun _ => Or.inl rfl) hm'⟩

#assert_std3 brep_f64_bits_to_key_wp
#assert_std3 brep_key_to_f64_bits_wp
#assert_std3 brep_fb64_set_indet_wp

end LeanQbe.T.Examples.BRep.Proofs
