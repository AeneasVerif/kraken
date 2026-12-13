/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.Cec.MulCutNative.Proofs
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cec.NativeWpProofKit

public section

/-!
# Arch-Free Verified AIG Cut/Substitution `NativeProc` (`LeanQbe.T.Examples.Cec.MulCutNative.Cert`)

Portable, ISA-free (`0` x86-64 / AArch64 imports, `<= std3`, `0` `sorry`, `0` warnings) QBE-IR
AIG sub-circuit cut/substitution checker packaged as a `QbeUnit`, `InterpRealization`, and
`NativeProc` (`aigCutSubstCheckProc` and `mulCutLinkCheckProc`), backed by `Cec.NativeWpProofKit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.NativeWpProofKit

/-- Verified `40`-function QBE unit for `mul_cut_check` and `mul_cut_link_check`. -/
@[expose] def mulCutUnit : QbeUnit :=
  ⟨mulCutMod, mulCutEnv, mulCutMod_ok⟩

/-- Certified interpreter realization of `mulCutUnit` (`0` externs, `<= std3`). -/
@[expose, interp_realization] def mulCutInterpReal : InterpRealization mulCutUnit :=
  InterpRealization.ofUnit mulCutUnit rfl

/-- Read-only single-buffer C ABI for `mul_cut_check(buf_ptr, buf_len)` (`0` scratch buffers). -/
@[expose] def mulCutAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0]

/-- Default length-only arena domain for `mulCutAbi` (`≤ 2^40` bytes). -/
@[expose] def mulCutDom : NativeDom :=
  nativeArenaDom mulCutAbi maxNativeArenaBytes

/-- Soundness postcondition: `obs.rc = 1#64` certifies that `ins[0]!` parses to a `MulCutProblem`
`p` satisfying `checkAigCutSubst p = true`. -/
@[expose] def mulCutPost : NativePost := fun ins obs =>
  obs.rc = 1#64 → ∃ p : MulCutProblem,
    parseMulCutProblem ins[0]! = some p ∧ checkAigCutSubst p = true

private theorem mulCutCheckFn_mem :
    (⟨"mul_cut_check", [i64, i64], [i64], mulCutCheckFn.body⟩ : Fn) ∈ mulCutUnit.mod.fns := by
  simp [mulCutUnit, mulCutMod, mulCutCheckFn]

/-- Arch-free `QbeCallSpec` proof for `mul_cut_check` (`<= std3`). -/
theorem mulCut_callSpec :
    QbeCallSpec mulCutUnit "mul_cut_check" mulCutAbi mulCutDom mulCutPost :=
  qbeCallSpec_ro1 mulCutCheckFn_mem
    fun ins p0 b0 inRest m Q hins hb0 _ _ hLen0 hm hpost => by
      have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
      exact mulCutEnv_check
        ⟨b0, arenaMem inRest, hLen0, by omega, hm, fun rc hrc =>
          hpost rc m fun h1 => hi0 ▸ hrc h1⟩

/-- Arch-free verified `NativeProc` for AIG sub-circuit cut/substitution checking. -/
@[expose] def aigCutSubstCheckProc : NativeProc where
  unit := mulCutUnit
  fn   := "mul_cut_check"
  abi  := mulCutAbi
  dom  := mulCutDom
  post := mulCutPost
  spec := mulCut_callSpec

/-- Composable bridge lifting `mulCutPost` (`obs.rc = 1#64`) directly to AIG evaluation agreement
on every output (`<= std3`). -/
theorem evalLit_eq_of_mulCutPost {ins : NativeInputs} {obs : NativeObs}
    (hPost : mulCutPost ins obs) (hRc : obs.rc = 1#64) :
    ∃ p : MulCutProblem,
      parseMulCutProblem ins[0]! = some p ∧
      p.tgt.Wf ∧ p.lanes.Wf ∧ p.shell.Wf ∧
      ∀ (ρ : Nat → Bool) (o : Nat), o < p.nOut →
        p.shell.evalLit (substEnv p.nPi p.lanes p.laneOuts ρ) (p.shellOuts.getD o 0) =
          p.tgt.evalLit ρ (p.tgtOuts.getD o 0) := by
  obtain ⟨p, hParse, hChk⟩ := hPost hRc
  exact ⟨p, hParse, checkAigCutSubst_sound p hChk⟩

/-! ## Companion Entry Point: `mul_cut_link_check` (`mulCutLinkCheckProc`) -/

/-- Read-only 3-buffer C ABI for
`mul_cut_link_check(cutsAndSubPtr, cutsAndSubLen, bvpLanesPtr, bvpLanesLen, linkWitPtr, linkWitLen)`
(`0` scratch buffers, `0` outputs). -/
@[expose] def mulCutLinkAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]

/-- Default length-only arena domain for `mulCutLinkAbi` (`≤ 2^40` bytes). -/
@[expose] def mulCutLinkDom : NativeDom :=
  nativeArenaDom mulCutLinkAbi maxNativeArenaBytes

/-- Soundness postcondition: `obs.rc = 1#64` certifies `MulCutLinkOk ins[0]! ins[1]! ins[2]!`. -/
@[expose] def mulCutLinkPost : NativePost := fun ins obs =>
  obs.rc = 1#64 → MulCutLinkOk ins[0]! ins[1]! ins[2]!

private theorem mulCutLinkCheckFn_mem :
    (⟨"mul_cut_link_check", [i64, i64, i64, i64, i64, i64], [i64],
      mulCutLinkCheckFn.body⟩ : Fn) ∈ mulCutUnit.mod.fns := by
  simp [mulCutUnit, mulCutMod, mulCutLinkFns, mulCutLinkCheckFn]

/-- Arch-free `QbeCallSpec` proof for `mul_cut_link_check` (`<= std3`). -/
theorem mulCutLink_callSpec :
    QbeCallSpec mulCutUnit "mul_cut_link_check" mulCutLinkAbi mulCutLinkDom mulCutLinkPost :=
  qbeCallSpec_ro3_allLe mulCutLinkCheckFn_mem
    fun ins p0 p1 p2 b0 b1 b2 inRest m Q hins hb0 hb1 hb2
        hb0Le hb1Le hb2Le _ _ _ hL0 hL1 hL2 hm hpost => by
      have hMax : maxNativeArenaBytes = 2 ^ 40 := rfl
      have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
      have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
      have hi2 : ins[2]! = b2 := by rw [hb2, getElem!_pos ins 2 (by omega)]
      exact mulCutEnv_linkCheck hL0 (by omega) hL1 (by omega) hL2 (by omega)
        (sep_rot3_1 hm) (sep_rot3_2 hm) (sep_rot3_3 hm)
        fun rc hrc => hpost rc m fun h1 => by rw [hi0, hi1, hi2]; exact hrc h1

/-- Arch-free verified `NativeProc` discharging all `4` `MulStage1` linkage obligations
(`hMulDims`, `hMul1Link`, `hMul1Shell`, `hMul1Lanes`). -/
@[expose] def mulCutLinkCheckProc : NativeProc where
  unit := mulCutUnit
  fn   := "mul_cut_link_check"
  abi  := mulCutLinkAbi
  dom  := mulCutLinkDom
  post := mulCutLinkPost
  spec := mulCutLink_callSpec

/-- Extract `MulCutLinkOk` directly from `mulCutLinkPost` (`obs.rc = 1#64`). -/
theorem mulCutLinkOk_of_post {ins : NativeInputs} {obs : NativeObs}
    (hPost : mulCutLinkPost ins obs) (hRc : obs.rc = 1#64) :
    MulCutLinkOk ins[0]! ins[1]! ins[2]! :=
  hPost hRc

/-- **Top-Level Zero-TCB `MulStage1` Composition Theorem (`<= std3`):**
Composes native `aigCutSubstCheckProc` (`Gold` + `Impl`), native `mulCutLinkCheckProc`, the
CEC-attested `mul1ShellBs` equivalence, and the ARiSCA-attested `BVP1` lane UNSAT proofs into
`MiterEquiv mul1Prob.toMiter` with **zero** unproved linkage hypotheses. -/
theorem miterEquiv_mul1Sub_of_mulCutLinkPosts
    {mul1SubBs mul1ShellBs goldCutBs implCutBs linkWitBs : List UInt8}
    {bvpLanes : List (List UInt8)}
    {obsG obsI obsL : NativeObs}
    (hBufLens : mul1SubBs.length < 2 ^ 32 ∧ mul1ShellBs.length < 2 ^ 32 ∧
      goldCutBs.length < 2 ^ 32 ∧ implCutBs.length < 2 ^ 32 ∧
      ∀ b ∈ bvpLanes, b.length < 2 ^ 32)
    (hGoldPost : mulCutPost #[goldCutBs] obsG) (hGoldRc : obsG.rc = 1#64)
    (hImplPost : mulCutPost #[implCutBs] obsI) (hImplRc : obsI.rc = 1#64)
    (hLinkPost : mulCutLinkPost
      #[packFramedBytes [mul1SubBs, mul1ShellBs, goldCutBs, implCutBs],
        packFramedBytes bvpLanes, linkWitBs] obsL)
    (hLinkRc : obsL.rc = 1#64)
    (hShellEquiv : ∀ pShell : Cec.Ref.CecProb,
      Cec.Ref.parseCecProb mul1ShellBs = some pShell → Cec.Ref.MiterEquiv pShell.toMiter)
    (hBvpUnsat : ∀ b ∈ bvpLanes, ∀ prog : BVProgInit.BVLogicalExpr,
      BVProgInit.parse b = some prog → prog.Unsat) :
    ∀ mul1Prob : Cec.Ref.CecProb,
      Cec.Ref.parseCecProb mul1SubBs = some mul1Prob → Cec.Ref.MiterEquiv mul1Prob.toMiter :=
  miterEquiv_mul1Sub_of_mulCutLinkOk hBufLens
    (hGoldPost hGoldRc) (hImplPost hImplRc) (hLinkPost hLinkRc) hShellEquiv hBvpUnsat

#assert_std3 checkAigCutSubst_sound
#assert_std3 miterEquiv_of_cutSubst_lanes_shell
#assert_std3 mulCutMod_ok
#assert_std3 mulCutUnit
#assert_std3 mulCut_callSpec
#assert_std3 aigCutSubstCheckProc
#assert_std3 evalLit_eq_of_mulCutPost
#assert_std3 mulCutLinkPost
#assert_std3 mulCutLink_callSpec
#assert_std3 mulCutLinkCheckProc
#assert_std3 miterEquiv_mul1Sub_of_mulCutLinkOk
#assert_std3 miterEquiv_mul1Sub_of_mulCutLinkPosts

end LeanQbe.T.Examples.Cec.MulCutNative

end
