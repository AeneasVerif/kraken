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

@[expose] public section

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

/-- Verified `10`-function QBE unit for `mul_cut_check`. -/
def mulCutUnit : QbeUnit :=
  ⟨mulCutMod, mulCutEnv, mulCutMod_ok⟩

/-- Certified interpreter realization of `mulCutUnit` (`0` externs, `<= std3`). -/
@[interp_realization] def mulCutInterpReal : InterpRealization mulCutUnit :=
  InterpRealization.ofUnit mulCutUnit rfl

/-- Read-only single-buffer C ABI for `mul_cut_check(buf_ptr, buf_len)` (`0` scratch buffers). -/
def mulCutAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0]

/-- Default length-only arena domain for `mulCutAbi` (`≤ 2^40` bytes). -/
def mulCutDom : NativeDom :=
  nativeArenaDom mulCutAbi maxNativeArenaBytes

/-- Soundness postcondition: `obs.rc = 1#64` certifies that `ins[0]!` parses to a `MulCutProblem`
`p` satisfying `checkAigCutSubst p = true`. -/
def mulCutPost : NativePost := fun ins obs =>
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
    simp [NativeAbi.wellFormed, mulCutAbi, NativeAbi.ofArgs] at hwfAbi; omega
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
      refine mulCutCheck_wp mulCutUnit.env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) _ m _ _ ?_
      dsimp only [mulCutAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
        List.getElem?_cons_zero, Option.getD_some, mulCutCheckSpec]
      refine ⟨b0, arenaMem inRest, hLenBv, hLen64, hm', fun rc hrc => ?_⟩
      exact ⟨#[], ArenaReadsOuts.empty, fun h1 => by rw [hi0]; exact hrc h1⟩
    · simp at hscr0

/-- Arch-free verified `NativeProc` for AIG sub-circuit cut/substitution checking. -/
def aigCutSubstCheckProc : NativeProc where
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

#assert_std3 checkAigCutSubst_sound
#assert_std3 miterEquiv_of_cutSubst_lanes_shell
#assert_std3 mulCutMod_ok
#assert_std3 mulCutUnit
#assert_std3 mulCut_callSpec
#assert_std3 aigCutSubstCheckProc
#assert_std3 evalLit_eq_of_mulCutPost

end LeanQbe.T.Examples.Cec.MulCutNative

end
