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
import LeanQbe.T.Logic.MemLemmas

public section

/-!
# Arch-Free Verified AIG Cut/Substitution `NativeProc` (`LeanQbe.T.Examples.Cec.MulCutNative.Cert`)

Portable, ISA-free (`0` x86-64 / AArch64 imports, `<= std3`, `0` `sorry`, `0` warnings) QBE-IR
AIG sub-circuit cut/substitution checker packaged as a `QbeUnit`, `InterpRealization`, and
`NativeProc` (`aigCutSubstCheckProc`):

- `mulCutUnit`: verified `10`-function `QbeUnit` (`mulCutMod`, `mulCutEnv`, `mulCutMod_ok`).
- `mulCutInterpReal`: `@[interp_realization]` certified interpreter realization (`0` externs).
- `mulCutAbi`, `mulCutDom`, `mulCutPost`, `mulCut_callSpec`, **`aigCutSubstCheckProc`**: single
  read-only byte-buffer ABI (`#[.ptr 0, .len 0]`, `0` scratch buffers), proved once for all
  architectures.
- `evalLit_eq_of_mulCutPost`: composes `mulCutPost` (`obs.rc = 1#64`) with
  `checkAigCutSubst_sound` to derive `shell.evalLit (substEnv ...) = tgt.evalLit` directly.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref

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
    (⟨"mul_cut_check", nativeSig mulCutAbi.args.toList, [i64], mulCutCheckFn.body⟩ : Fn) ∈
      mulCutUnit.mod.fns := by
  simp [mulCutUnit, mulCutMod, mulCutCheckFn, nativeSig, mulCutAbi, NativeAbi.ofArgs]

/-- Arch-free `QbeCallSpec` proof for `mul_cut_check` (`<= std3`). -/
theorem mulCut_callSpec :
    QbeCallSpec mulCutUnit "mul_cut_check" mulCutAbi mulCutDom mulCutPost := by
  refine ⟨mulCutCheckFn.body, mulCutCheckFn_mem, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi _ m hm
  have hdom' : mulCutAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + mulCutAbi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hins1 : 1 ≤ ins.size := by
    cases h0 : ins.size with
    | zero => rw [h0] at hwfAbi; exact absurd hwfAbi (by decide)
    | succ _ => omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hscr0 : scrBufs.length = 0 := by simpa [mulCutAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨_, _⟩
    · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
      have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
      have hLenBv : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hLen64 : b0.length ≤ 2 ^ 64 := by omega
      have hm' : (bytes p0 b0 ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm
        rw [sep_emp] at hm
        simpa [bytes] using hm
      refine mulCutCheck_wp_env _ m _ _ ?_
      dsimp only [mulCutAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
        List.getElem?_cons_zero, Option.getD_some, mulCutCheckSpec]
      refine ⟨b0, arenaMem inRest, hLenBv, hLen64, hm', fun rc hrc => ?_⟩
      exact ⟨#[], ArenaReadsOuts.empty, fun h1 => by rw [hi0]; exact hrc h1⟩
    · simp at hscr0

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
    (⟨"mul_cut_link_check", nativeSig mulCutLinkAbi.args.toList, [i64],
      mulCutLinkCheckFn.body⟩ : Fn) ∈ mulCutUnit.mod.fns := by
  simp [mulCutUnit, mulCutMod, mulCutLinkFns, mulCutLinkCheckFn, nativeSig,
    mulCutLinkAbi, NativeAbi.ofArgs]

/-- Arch-free `QbeCallSpec` proof for `mul_cut_link_check` (`<= std3`). -/
theorem mulCutLink_callSpec :
    QbeCallSpec mulCutUnit "mul_cut_link_check" mulCutLinkAbi mulCutLinkDom mulCutLinkPost := by
  refine ⟨mulCutLinkCheckFn.body, mulCutLinkCheckFn_mem, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi _ m hm
  have hdom' : mulCutLinkAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + mulCutLinkAbi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hins3 : 3 ≤ ins.size := by
    cases h0 : ins.size with
    | zero => rw [h0] at hwfAbi; exact absurd hwfAbi (by decide)
    | succ n1 =>
      cases n1 with
      | zero => rw [h0] at hwfAbi; exact absurd hwfAbi (by decide)
      | succ n2 =>
        cases n2 with
        | zero => rw [h0] at hwfAbi; exact absurd hwfAbi (by decide)
        | succ _ => omega
  have hSumLe : (ins.toList.map List.length).sum ≤ maxNativeArenaBytes := by
    unfold NativeAbi.guardDom at hdom'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom'
    have hS0 : mulCutLinkAbi.scratch.toList.sum = 0 := by
      simp [mulCutLinkAbi, NativeAbi.ofArgs]
    omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hscr0 : scrBufs.length = 0 := by
    simpa [mulCutLinkAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨_, _⟩
    · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
      have hb2 : b2 = ins[2]'(by omega) := hinEq 2 (by omega)
      have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
      have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
      have hi2 : ins[2]! = b2 := by rw [hb2, getElem!_pos ins 2 (by omega)]
      have hMaxA : maxNativeArenaBytes = 2 ^ 40 := rfl
      have hMemLeSum : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum := by
        intro l; induction l with
        | nil => intro x hx; cases hx
        | cons a t ih =>
          intro x hx
          simp only [List.mem_cons, List.sum_cons] at hx ⊢
          rcases hx with rfl | ht
          · omega
          · have := ih x ht; omega
      have hListLen : ∀ (k : Nat) (hk : k < ins.size),
          ins[k].length ≤ (ins.toList.map List.length).sum := by
        intro k hk
        exact hMemLeSum _ _ (List.mem_map.mpr ⟨ins[k], by simp, rfl⟩)
      have hLen0Lt : b0.length < 2 ^ 48 := by
        have := hListLen 0 (by omega); rw [hb0]; omega
      have hLen1Lt : b1.length < 2 ^ 48 := by
        have := hListLen 1 (by omega); rw [hb1]; omega
      have hLen2Lt : b2.length < 2 ^ 48 := by
        have := hListLen 2 (by omega); rw [hb2]; omega
      have hL0Bv : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hL1Bv : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hL2Bv : (BitVec.ofNat 64 b2.length).toNat = b2.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hm0 : (bytes p0 b0 ⋆ (bytes p1 b1 ⋆ (bytes p2 b2 ⋆ arenaMem inRest))) m := by
        dsimp only [arenaMem] at hm
        rw [sep_emp] at hm
        simpa [bytes] using hm
      have hm1 : (bytes p1 b1 ⋆ (bytes p0 b0 ⋆ (bytes p2 b2 ⋆ arenaMem inRest))) m := by
        have hA : ((bytes p0 b0 ⋆ bytes p1 b1) ⋆ (bytes p2 b2 ⋆ arenaMem inRest)) m := by
          rwa [sep_assoc]
        rw [sep_comm (bytes p0 b0) (bytes p1 b1), sep_assoc] at hA
        exact hA
      have hm2 : (bytes p2 b2 ⋆ (bytes p0 b0 ⋆ (bytes p1 b1 ⋆ arenaMem inRest))) m := by
        have hA : ((bytes p0 b0 ⋆ bytes p1 b1) ⋆ (bytes p2 b2 ⋆ arenaMem inRest)) m := by
          rwa [sep_assoc]
        rw [sep_comm (bytes p0 b0 ⋆ bytes p1 b1), sep_assoc, sep_comm (arenaMem inRest),
            ← sep_assoc] at hA
        simpa [sep_assoc] using hA
      refine mulCutLinkCheck_wp_env _ m _ _ ?_
      dsimp only [mulCutLinkAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, mulCutLinkCheckSpec]
      refine ⟨b0, b1, b2, _, _, _, hL0Bv, hLen0Lt, hL1Bv, hLen1Lt, hL2Bv, hLen2Lt,
        hm0, hm1, hm2, fun rc hrc => ?_⟩
      exact ⟨#[], ArenaReadsOuts.empty, fun h1 => by rw [hi0, hi1, hi2]; exact hrc h1⟩
    · simp at hscr0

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
