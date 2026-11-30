module

import LeanQbe.T.Native.Spec
meta import LeanQbe.T.Native.Spec

/-!
# Pure Unit Tests & Non-Vacuity Witnesses for `LeanQbe.T.Native.Spec` (`NativeSpecTest`)

Arch-free, pure Lean (`<= std3`, `0` `@[extern]`, `0` custom axioms) verification of the
WP-gated observation axiom foundation:
1. Computable `#guard` checks on `CodeBlob` / `CodeImage` / `entry?` / `hasValidEntry` /
   `NativeAbi.wellFormed`.
2. Concrete operational semantics (`toyX64Sem` via `NativeSem.ofExec`) instantiating
   `CodeImage.Spec`, `CodeImage.Returns`, `CodeImage.post_of_returns`, and `VerifiedProc`.
3. End-to-end non-vacuity witness: proves `sumProc.NonVacuous`, rules out vacuous
   `Spec ... (fun _ _ => False)`, and exercises `Spec.mono`, `Spec.mono_sem`,
   `Returns.mono_sem`, and `VerifiedProc.weaken`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativeSpecTest

open LeanQbe.T.Native

/-! ## 1. Pure Computable Checks -/

private def sampleBlob : CodeBlob :=
  { arch := .x86_64, text := ByteArray.mk #[0x48, 0x8d, 0x47, 0x01, 0xc3] }

private def sampleImg : CodeImage :=
  { arch := .x86_64
    text := ByteArray.mk #[0x48, 0x8d, 0x47, 0x01, 0xc3, 0x31, 0xc0, 0xc3]
    entries := [("sum_bytes", 0), ("zero", 5)] }

private def sumAbi : NativeAbi := #[.ptr 0, .len 0]
private def overAbi : NativeAbi :=
  #[.imm 0, .imm 1, .imm 2, .imm 3, .imm 4, .imm 5, .imm 6]

#guard (CodeImage.ofBlob sampleBlob "inc").toBlob == sampleBlob
#guard (CodeImage.ofBlob sampleBlob "inc").entry? "inc" == some 0
#guard (CodeImage.ofBlob sampleBlob "inc").hasValidEntry "inc" == true
#guard sampleImg.entry? "sum_bytes" == some 0
#guard sampleImg.entry? "zero" == some 5
#guard sampleImg.entry? "missing" == none
#guard sampleImg.hasValidEntry "sum_bytes" == true
#guard sampleImg.hasValidEntry "zero" == true
#guard sampleImg.hasValidEntry "missing" == false
#guard ({ arch := .x86_64, text := ByteArray.empty, entries := [("bad", 0)] : CodeImage }
  ).hasValidEntry "bad" == false
#guard NativeAbi.wellFormed sumAbi 1 == true
#guard NativeAbi.wellFormed sumAbi 0 == false
#guard NativeAbi.wellFormed overAbi 10 == false

/-! ## 2. Concrete Operational Model & `VerifiedProc` Instantiation -/

/-- Pure reference byte sum modulo `2^64`. -/
private def sumBytes64 (bs : List UInt8) : BitVec 64 :=
  bs.foldl (fun acc b => acc + BitVec.ofNat 64 b.toNat) 0#64

/-- Toy safety predicate matching `sampleImg` on `"sum_bytes"` / `"zero"`. -/
private def toySafe (img : CodeImage) (entry : String) (abi : NativeAbi) : Prop :=
  img = sampleImg ∧
    ((entry = "sum_bytes" ∧ abi = sumAbi) ∨ (entry = "zero" ∧ abi = #[]))

/-- Toy conforming operational execution relation for `sampleImg`. -/
private def toyExec (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (rc : BitVec 64) : Prop :=
  img = sampleImg ∧
    ((entry = "sum_bytes" ∧ abi = sumAbi ∧
      ∃ bs, ins = #[bs] ∧ rc = sumBytes64 bs) ∨
     (entry = "zero" ∧ abi = #[] ∧ ins = #[] ∧ rc = 0#64))

private def toyX64Sem : NativeSem :=
  NativeSem.ofExec .x86_64 toySafe toyExec

private def sumPost : NativePost :=
  fun ins rc => ∃ bs, ins = #[bs] ∧ rc = sumBytes64 bs

private theorem sampleImg_wellFormed_sum :
    sampleImg.WellFormed toyX64Sem "sum_bytes" sumAbi := by
  refine ⟨rfl, ⟨0, rfl, ?_⟩, ?_⟩ <;> decide

private theorem sampleImg_spec_sum :
    sampleImg.Spec toyX64Sem "sum_bytes" sumAbi sumPost := by
  refine ⟨sampleImg_wellFormed_sum, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  intro ins rc hex
  rcases hex with ⟨_, hsum | hzero⟩
  · exact hsum.2.2
  · exact absurd hzero.1 (by decide)

/-- Concrete `VerifiedProc` descriptor for `sampleImg` / `"sum_bytes"`. -/
private def sumProc : VerifiedProc where
  sem := toyX64Sem
  image := sampleImg
  entry := "sum_bytes"
  abi := sumAbi
  post := sumPost
  sound := sampleImg_spec_sum

/-! ## 3. End-to-End `post_of_returns`, Non-Vacuity, & Refinement Witnesses (`<= std3`) -/

/-- Witnessed operational run on `[10, 20, 12]` produces `rc = 42#64` and validates `Returns`. -/
theorem sumProc_returns_42 :
    sampleImg.Returns toyX64Sem "sum_bytes" sumAbi #[[10, 20, 12]] 42#64 := by
  apply NativeSem.returns_of_ofExec
  refine ⟨rfl, Or.inl ⟨rfl, rfl, [10, 20, 12], rfl, ?_⟩⟩
  decide

/-- Applying `CodeImage.post_of_returns` / `VerifiedProc.post_of_returns` recovers the
postcondition `sumPost` in the kernel from the observation `sumProc_returns_42`. -/
theorem sumProc_post_42 : sumPost #[[10, 20, 12]] 42#64 :=
  sumProc.post_of_returns sumProc_returns_42

/-- Non-vacuity of `sumProc`: there exists a conforming observation, ruling out `Spec ... False`. -/
theorem sumProc_nonVacuous : sumProc.NonVacuous :=
  ⟨#[[10, 20, 12]], 42#64, sumProc_returns_42⟩

theorem sumProc_not_vacuous :
    ¬ sumProc.image.Spec sumProc.sem sumProc.entry sumProc.abi (fun _ _ => False) :=
  VerifiedProc.not_vacuous_of_nonVacuous sumProc_nonVacuous

theorem sumProc_post_witness : ∃ ins rc, sumProc.post ins rc :=
  VerifiedProc.post_witness_of_nonVacuous sumProc_nonVacuous

/-- Postcondition weakening via `VerifiedProc.weaken` preserves `post_of_returns`. -/
theorem sumProc_weakened_nonempty :
    (sumProc.weaken (Q := fun ins _ => ins.size = 1) (by
      intro ins _ ⟨bs, hins, _⟩
      simp [hins])).post #[[10, 20, 12]] 42#64 :=
  (sumProc.weaken (Q := fun ins _ => ins.size = 1) (by
    intro ins _ ⟨bs, hins, _⟩
    simp [hins])).post_of_returns sumProc_returns_42

/-- Semantics refinement test: narrowing `toyExec` to a subset `narrowExec` lifts `Spec`
covariantly (`Spec.mono_sem`) and transports `Returns` contravariantly (`Returns.mono_sem`). -/
private def narrowExec (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (rc : BitVec 64) : Prop :=
  toyExec img entry abi ins rc ∧ ins = #[[10, 20, 12]]

private def narrowX64Sem : NativeSem :=
  NativeSem.ofExec .x86_64 toySafe narrowExec

private theorem toy_to_narrow_wp (P : NativePost)
    (h : toyX64Sem.wp sampleImg "sum_bytes" sumAbi P) :
    narrowX64Sem.wp sampleImg "sum_bytes" sumAbi P :=
  ⟨h.1, fun ins rc hx => h.2 ins rc hx.1⟩

theorem narrow_spec_of_mono_sem :
    sampleImg.Spec narrowX64Sem "sum_bytes" sumAbi sumPost :=
  CodeImage.Spec.mono_sem (sem₁ := toyX64Sem) (sem₂ := narrowX64Sem)
    rfl toy_to_narrow_wp sampleImg_spec_sum

theorem wide_returns_of_narrow_mono_sem :
    sampleImg.Returns toyX64Sem "sum_bytes" sumAbi #[[10, 20, 12]] 42#64 := by
  have hnarrow : sampleImg.Returns narrowX64Sem "sum_bytes" sumAbi #[[10, 20, 12]] 42#64 := by
    apply NativeSem.returns_of_ofExec
    refine ⟨⟨rfl, Or.inl ⟨rfl, rfl, [10, 20, 12], rfl, ?_⟩⟩, rfl⟩
    decide
  exact CodeImage.Returns.mono_sem (sem₁ := toyX64Sem) (sem₂ := narrowX64Sem)
    rfl toy_to_narrow_wp hnarrow

#print axioms LeanQbe.T.Native.CodeImage.post_of_returns
#print axioms LeanQbe.T.Native.VerifiedProc.post_of_returns
#print axioms LeanQbeTest.T.NativeSpecTest.sumProc_post_42
#print axioms LeanQbeTest.T.NativeSpecTest.sumProc_not_vacuous
#print axioms LeanQbeTest.T.NativeSpecTest.wide_returns_of_narrow_mono_sem

end LeanQbeTest.T.NativeSpecTest
