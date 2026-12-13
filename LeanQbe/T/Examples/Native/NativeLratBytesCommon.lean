/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Examples.Native.NativeRealizationCommon
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free `LratBytes` Realization & Concrete `Returns` Witnesses (`NativeLratBytesCommon`)

Zero-ISA (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.{X64,AArch64}` imports, `<= std3`) shared
`Realization` soundness, consistency, and exact concrete `Returns` witness theorems for
`{Amd64,Arm64}/Examples/NativeLratBytes`. Lifts `lratCheckBytes_exact` directly through
`QbeCallSpec` and `returns_of_exact_callSpec` without per-arch `ConformingCall` scaffolding.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.NativeLratBytesCommon

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.Native.NativeRealizationCommon

/-- Exact arch-free `QbeCallSpec` for `lrat_check_bytes` characterizing the concrete return code
`if b then 1#64 else 0#64` whenever `runLratCheckBytes cnfBytes prfBytes workLen = b`. -/
public theorem lrat_exact_callSpec (cnfBytes prfBytes : List UInt8) (workLen : Nat)
    (b : Bool) (hrun : runLratCheckBytes cnfBytes prfBytes workLen = b) :
    QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi workLen) (lratDom workLen)
      (fun ins obs => ins = #[cnfBytes, prfBytes] →
        obs = { rc := if b then 1#64 else 0#64 }) := by
  refine ⟨lratCheckBytes, ?_, rfl, fun _ h => h, ?_⟩
  · simp [lratBytesModule, lratBytesFns, lratUnit, nativeSig, lratAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hwfAbi : (lratAbi workLen).wellFormed ins.size = true :=
    (lrat_callSpec workLen).abi_wellFormed_of_dom hdom
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, lratAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [lratAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  · rcases scrBufs with _ | ⟨⟨p2, b2⟩, scrRest⟩
    · simp at hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
        have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
        have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnws (p2, b2) (by simp)
        have hm' : ((Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ region p2 b2.length) ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
          have hreg : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
              region p2 b2.length) m := sep_mono_r (fun _ hf => ⟨b2, rfl, hf.symm⟩) hm
          have hassoc : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
              region p2 b2.length) =
              ((Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ region p2 b2.length) ⋆ arenaMem inRest) := by
            rw [sep_assoc (Eq (b0.At p0)), sep_assoc (Eq (b1.At p1)),
                sep_comm (arenaMem inRest) (region p2 b2.length)]
            simp only [sep_assoc]
          exact sep_cast hreg hassoc
        exact lratCheckBytes_exact lratBytesEnv
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (nativeArgs ((p0, b0) :: (p1, b1) :: inRest) [(p2, b2)] (lratAbi workLen).args.toList)
          m (fun rets m' => ∃ outs : NativeOutputs,
            ArenaReadsOuts m' [(p2, b2)] (lratAbi workLen).outs outs ∧
            (ins = #[cnfBytes, prfBytes] →
              ⟨rets.1, outs⟩ = ({ rc := if b then 1#64 else 0#64 } : NativeObs)))
          (fun _ _ _ _ => False)
          ⟨p0, p1, p2, b0, b1, b2.length, arenaMem inRest, rfl, hnw0, hnw1, hnw2, hm',
            fun r _ hr _ => ⟨#[], ArenaReadsOuts.empty, fun hins => by
              have hb0 : b0 = cnfBytes := by
                have h0 := hinEq 0 (by omega); subst hins; exact h0
              have hb1 : b1 = prfBytes := by
                have h1 := hinEq 1 (by omega); subst hins; exact h1
              have hb2 : b2.length = workLen := by
                have hs0 : ((p2, b2) : BitVec 64 × List UInt8).2 = List.replicate workLen 0 :=
                  hscrEq 0 (by simp [lratAbi, NativeAbi.ofArgs])
                dsimp only at hs0; rw [hs0, List.length_replicate]
              rw [hb0, hb1, hb2, hrun] at hr
              cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hr ⊢ <;>
                subst hr <;> rfl⟩⟩
      · simp at hscrLen1

public theorem lrat_real_spec {sem : NativeSem} {img : CodeImage}
    (R : Realization sem lratUnit) (himg : R.image = img) (hfn : "lrat_check_bytes" ∈ R.exports)
    (workLen : Nat := 512) :
    img.Spec sem (lratDom workLen) "lrat_check_bytes" (lratAbi workLen) lratPost := by
  rw [← himg]
  exact R.lift hfn (lrat_callSpec workLen)

public theorem lrat_real_returns_accept {sem : NativeSem} {img : CodeImage}
    (R : Realization sem lratUnit) (himg : R.image = img) (hfn : "lrat_check_bytes" ∈ R.exports) :
    img.Returns sem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
  returns_of_exact_callSpec R himg hfn lratDom_nvAccept
    (lrat_exact_callSpec _ _ 512 true nvAccept_run)

public theorem lrat_real_returns_rat_accept {sem : NativeSem} {img : CodeImage}
    (R : Realization sem lratUnit) (himg : R.image = img) (hfn : "lrat_check_bytes" ∈ R.exports) :
    img.Returns sem "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  returns_of_exact_callSpec R himg hfn lratDom_nvRatAccept
    (lrat_exact_callSpec _ _ 1024 true nvRatAccept_run)

public theorem lrat_real_returns_reject {sem : NativeSem} {img : CodeImage}
    (R : Realization sem lratUnit) (himg : R.image = img) (hfn : "lrat_check_bytes" ∈ R.exports) :
    img.Returns sem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  returns_of_exact_callSpec R himg hfn lratDom_nvReject
    (lrat_exact_callSpec _ _ 512 false nvReject_run)

public theorem lrat_real_consistent {sem : NativeSem}
    (R : Realization sem lratUnit) (hfn : "lrat_check_bytes" ∈ R.exports) :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) :=
  fun h => CodeImage.domOk_not_spec_false lratDom_nvAccept (R.lift hfn h)

public theorem lratProc_real_returns_rat_accept {sem : NativeSem} {img : CodeImage}
    (R : Realization sem lratUnit) (himg : R.image = img) (hfn : "lrat_check_bytes" ∈ R.exports)
    (hret : img.Returns sem "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 }) :
    (lratProc 1024).Returns #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } := by
  rw [← himg] at hret
  exact ⟨lratDom_nvRatAccept, fun _ h =>
    CodeImage.post_of_returns (R.lift hfn h) lratDom_nvRatAccept hret⟩

end LeanQbe.T.Examples.Native.NativeLratBytesCommon
