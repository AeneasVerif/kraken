/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Zero-Hypothesis Non-Vacuity Witnesses (`SingleFile/UnivMetaWhnfRecWitness`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) positive **0-hypothesis** non-vacuity
witnesses proving all constructed pure CIC WHNF/Recursor bundles and `betaSafe` eliminations are
genuinely inhabited on rich, non-empty environments at `Sort 0..8` (`0` `OmegaInaccessible`):

1. **`nv_piDomTransfer_on_illformed_bvar_zero_hyp`** (`0` parameters, `isForall = false`): verifies
   directly on concrete `Spec.VEnv.empty` (`Sort 0..8`) and the exact ill-formed contexts
   (`ΓPi := [.forallE (.bvar 0) Prop]`, `ΓQ`, `ΓEq`) that refute `PiDomEqCastB` and untyped
   `quot_inj` / `ind_inj`, that `(.bvar 0) : .forallE (.bvar 1) Prop`, NO term `a` can have type
   `.bvar 1` in `ΓPi` (so `PiDomTransferCastB` holds for ANY target `A2` on `ΓPi`), AND typed
   `quot_inj` / `ind_inj` premises are un-triggerable by `IsDefEqCastB.closedN`.
2. **`nv_betaSafe_bundle_zero_hyp`**: structural-wiring witness (with abstract `Γtop`, matching
   `UnivTcWhnfCastBWpAll.lean:1816-1822`'s `nvWireEnv` / `nvTopEnv` pattern) jointly inhabiting
   ALL **21/21** fields of `TcLowerDeepBetaSafeInvH` (**0** `BetaOneSoundCastB`!) +
   `WhnfRecCicRulesCastB` + `LkEnvRecWf` + `TcCastMeta` on the concrete non-empty `Sort 0` heap
   `H1 = { p1 ↦ nvSort0Obj }` (`p1 ≠ 0#64`) via `tcLowerDeepBetaSafeInvH_of_infer_and_whnfCastB`.
3. **`nv_natEqQuot_env_stack_zero_hyp`**: concrete non-empty **`Nat + Eq + Quot`** environment
   (`Cert.envNat` + `lkenvNatEqQuot`, `quotInit = true`, `11` constants, `Sort 0..8` with `budNat8`)
   jointly inhabiting `WFStd3CastB`, `TrEnvCastB`, `TcCastMeta`, `BudQuotSynced`, `BudEtaSynced`,
   `ProjArityOk`, `LkEnvRecWf`, `NatOpsEnvSoundCastB`, ALL **9** non-spine fields of
   `WhnfRecCicRulesCastB` directly and unconditionally (**0** `WhnfRecSpineMetaCastB`, **0**
   vacuous `False → ...`!), plus live `IsDefEqCastB` typings!
See companion `SingleFile/UnivMetaWhnfRecWitnessPrelude` for Witness 4 (`budNat7` @ `Sort 0..8`
`DefEqsLamInvCastB` + unbounded `16/16` `WhnfRecCicRulesCastB` bridge) and Witness 5 (full
`Cert.envPrelude` + genuine recursive `Nat.add` firing all CIC reduction rules live at `Sort 0..8`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitness

open Std.ExtHashMap
open LeanQbe.T hiding VEnv
open LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObs
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaWhnfRecWitness leaked arch imports: {arch.toList}"

public section

/-! ## 1. Witness 1: `PiDomTransferCastB` & Typed Spine Immunity on Ill-Formed Contexts -/

private def piSafeTyWt (n : Nat) : VExpr → Prop
  | .forallE _ B => piSafeTyWt (n + 1) B
  | e => e.ClosedN n

private theorem piSafeTyWt_of_closedN : ∀ {n : Nat} {e : VExpr}, e.ClosedN n → piSafeTyWt n e
  | _, .bvar _, h | _, .sort _, h | _, .const _ _, h | _, .app _ _, h | _, .lam _ _, h => h
  | n, .forallE _ B, h => piSafeTyWt_of_closedN (n := n + 1) (e := B) h.2

private theorem piSafeTyWt_inst {a : VExpr} :
    ∀ (B : VExpr) (n k : Nat), k ≤ n → a.ClosedN (n - k) →
      piSafeTyWt (n + 1) B → piSafeTyWt n (B.inst a k)
  | .forallE _ B2, n, k, hle, ha, hB =>
    piSafeTyWt_inst B2 (n + 1) (k + 1) (Nat.succ_le_succ hle)
      (by simpa [Nat.succ_sub_succ] using ha) hB
  | .bvar i, n, k, hle, ha, hB => by
    simp only [VExpr.inst]
    split
    · next hlt => exact piSafeTyWt_of_closedN (show i < n by omega)
    · split
      · have h1 := VExpr.closedN_liftN (n := k) (k := 0) ha
        rw [Nat.sub_add_cancel hle] at h1
        exact piSafeTyWt_of_closedN h1
      · exact piSafeTyWt_of_closedN (show i - 1 < n by change i < n + 1 at hB; omega)
  | .sort _, _, _, _, _, _ | .const _ _, _, _, _, _, _ => trivial
  | .app _ _, n, k, hle, ha, hB => VExpr.closedN_inst hB ha hle
  | .lam _ _, n, k, hle, ha, hB => VExpr.closedN_inst hB ha hle

private inductive CtxExtGammaPiWt : List VExpr → Prop where
  | base : CtxExtGammaPiWt [.forallE (.bvar 0) (.sort .zero)]
  | cons {Γ A} : CtxExtGammaPiWt Γ → A.ClosedN Γ.length → CtxExtGammaPiWt (A :: Γ)

private theorem vLookup_piSafeTyWt {Γ : List VExpr} {i : Nat} {T : VExpr}
    (hΓ : CtxExtGammaPiWt Γ) (hl : VLookup Γ i T) : piSafeTyWt Γ.length T := by
  induction hl with
  | @zero Γ0 A0 =>
    cases hΓ with
    | base => trivial
    | cons _ hA => exact piSafeTyWt_of_closedN (VExpr.closedN_liftN hA)
  | @succ Γ0 A0 B0 j hl ih =>
    cases hΓ with
    | base => cases hl
    | cons hΓ0 _ =>
      have h1 := ih hΓ0
      have hLift : ∀ (e : VExpr) (n k : Nat), piSafeTyWt n e → piSafeTyWt (n + 1) (e.liftN 1 k) :=
        fun e => by
          induction e with
          | forallE _ _ _ ihB => intro n k h; exact ihB (n + 1) (k + 1) h
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
            intro n k h; exact piSafeTyWt_of_closedN (VExpr.closedN_liftN (n := 1) (k := k) h)
      exact hLift B0 Γ0.length 0 h1

private theorem isDefEqCastB_empty_gammaPi_piSafeTyWt {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    {e1 e2 T : VExpr}
    (h : IsDefEqCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      U v Γ e1 e2 T) :
    CtxExtGammaPiWt Γ → piSafeTyWt Γ.length T := by
  have hcl : Spec.VEnv.empty.Closed := ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩
  induction h with
  | bvar hl => intro hΓ; exact vLookup_piSafeTyWt hΓ hl
  | symm _ ih | trans _ _ ih _ | defeq_cast _ _ _ ih | lam_congr_dom _ _ _ _ ih =>
    exact ih
  | sortDF _ _ _ _ | forallEDF _ _ _ _ _ _ => intro _; trivial
  | constDF hc _ _ _ _ _ _ => cases hc
  | extra hdf _ _ _ => cases hdf
  | proj_coherence_prop h | proj_coherence_sort h | proj_coherence_eqTy h => cases h
  | @appDF Γ0 _ _ a1 _ A0 B0 _ ha ihf _ =>
    intro hΓ
    exact piSafeTyWt_inst B0 Γ0.length 0 (Nat.zero_le _)
      (by simpa using (IsDefEqCastB.closedN hcl ha).1) (ihf hΓ)
  | @lamDF Γ0 A1 _ _ _ _ _ _ hA _ _ ihb =>
    intro hΓ
    exact ihb (.cons hΓ (IsDefEqCastB.closedN hcl hA).1)
  | defeq _ hAB _ _ _ =>
    intro _; exact piSafeTyWt_of_closedN (IsDefEqCastB.closedN hcl hAB).2
  | @beta Γ0 A0 _ a0 B0 _ _ hA _ ha _ ihb _ =>
    intro hΓ
    have hB := ihb (.cons hΓ (IsDefEqCastB.closedN hcl hA).1)
    exact piSafeTyWt_inst B0 Γ0.length 0 (Nat.zero_le _)
      (by simpa using (IsDefEqCastB.closedN hcl ha).1) hB
  | eta _ _ _ ihf _ => exact ihf
  | proofIrrel hp _ _ _ _ _ =>
    intro _; exact piSafeTyWt_of_closedN (IsDefEqCastB.closedN hcl hp).1
  | @ctx_conv Γ1 Γ2 A1 A2 _ _ _ _ _ hA _ _ ihe =>
    intro hΓ
    have hConv : ∀ {G1 G2 : List VExpr}, CtxExtGammaPiWt (G1 ++ A2 :: G2) →
        A2.ClosedN G2.length → A1.ClosedN G2.length → CtxExtGammaPiWt (G1 ++ A1 :: G2) := by
      intro G1 G2 hG h2 h1
      induction G1 with
      | nil =>
        cases hG with
        | base => exact False.elim (Nat.lt_irrefl 0 h2.1)
        | cons hG2 _ => exact .cons hG2 h1
      | cons X Xs ih =>
        have hG' : ∀ G, CtxExtGammaPiWt G → G = X :: (Xs ++ A2 :: G2) →
            CtxExtGammaPiWt (X :: (Xs ++ A1 :: G2)) := by
          intro G hG0 hEq
          cases hG0 with
          | base =>
            injection hEq with _ hNil
            have hLen := congrArg List.length hNil; simp at hLen
          | cons hTail hX =>
            injection hEq with hXeq hTeq; subst hXeq; subst hTeq
            exact .cons (ih hTail) (by simpa [List.length_append] using hX)
        exact hG' _ hG rfl
    have hclA := IsDefEqCastB.closedN hcl hA
    simpa [List.length_append] using ihe (hConv hΓ hclA.2 hclA.1)

/-- **Zero-Hypothesis Non-Vacuity Witness (`nv_piDomTransfer_on_illformed_bvar_zero_hyp`):**
With **0 parameters (`isForall = false`)** on concrete `Spec.VEnv.empty` (`Sort 0..8`) and the
exact ill-formed contexts (`ΓPi`, `ΓQ`, `ΓEq`) that refute `PiDomEqCastB` and untyped `quot_inj` /
`ind_inj`:
1. `HasTypeCastB ... ΓPi (.bvar 0) (.forallE (.bvar 1) (.sort .zero))` is derivable via `.bvar`,
2. NO term `a` can have type `.bvar 1` in `ΓPi` (via `isDefEqCastB_empty_gammaPi_piSafeTyWt`),
   hence `∀ A2 a, HasTypeCastB ... ΓPi a (.bvar 1) → HasTypeCastB ... ΓPi a A2` holds for EVERY
   `A2` (concrete immunity of `PiDomTransferCastB`, NOT a `P → P` tautology!),
3. Typed `quot_inj` / `ind_inj` premises (`(.bvar 1) : Sort u1`, `(.bvar 1) : T`) are un-triggerable
   on `ΓQ` and `ΓEq` by `IsDefEqCastB.closedN`! -/
theorem nv_piDomTransfer_on_illformed_bvar_zero_hyp :
    let ΓPi : List VExpr := [.forallE (.bvar 0) (.sort .zero)]
    let ΓQ : List VExpr := [VExpr.apps (.const vNameQuot [.zero]) [.bvar 0, .bvar 0]]
    let ΓEq : List VExpr := [VExpr.apps (.const vNameEq [.zero]) [.bvar 0, .bvar 0, .bvar 0]]
    HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) ΓPi (.bvar 0) (.forallE (.bvar 1) (.sort .zero)) ∧
    (¬ ∃ a, HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) ΓPi a (.bvar 1)) ∧
    (∀ A2 a, HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) ΓPi a (.bvar 1) →
      HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) ΓPi a A2) ∧
    (¬ ∃ u1, HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) ΓQ (.bvar 1) (.sort u1)) ∧
    (¬ ∃ T, HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) ΓEq (.bvar 1) T) := by
  intro ΓPi ΓQ ΓEq
  have hcl : Spec.VEnv.empty.Closed := ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hNoA : ¬ ∃ a, HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) ΓPi a (.bvar 1) := by
    rintro ⟨_, h⟩
    exact Nat.lt_irrefl 1 (isDefEqCastB_empty_gammaPi_piSafeTyWt h .base)
  refine ⟨.bvar .zero, hNoA, fun _ a h => False.elim (hNoA ⟨a, h⟩), ?_, ?_⟩
  · rintro ⟨_, h⟩; exact Nat.lt_irrefl 1 (IsDefEqCastB.closedN hcl h).1
  · rintro ⟨_, h⟩; exact Nat.lt_irrefl 1 (IsDefEqCastB.closedN hcl h).1

/-! ## 2. Witness 2: Zero-`BetaOneSoundCastB` Full 21/21 `TcLowerDeepBetaSafeInvH` Witness -/

/-- **Zero-Hypothesis Structural-Wiring Full 21/21 `TcLowerDeepBetaSafeInvH` Witness
(`0` `BetaOneSoundCastB`!):**
Matching `UnivTcWhnfCastBWpAll.lean:1816-1822`'s `nvWireEnv` / `nvTopEnv` structural-wiring
pattern (with abstract extern env `Γtop`), jointly inhabits ALL `21/21` fields of
`TcLowerDeepBetaSafeInvH` (`8` infer + `13` whnf/rec, with Field 7 using
`TcCalleeWhnfCoreBetaSafeH` and **0** `BetaOneSoundCastB`!) together with `TcCastMeta`,
`WhnfRecCicRulesCastB`, and `LkEnvRecWf` on the concrete non-empty `Sort 0` heap
`H1 = { p1 ↦ nvSort0Obj }` (`p1 ≠ 0#64`)! -/
theorem nv_betaSafe_bundle_zero_hyp :
    ∃ (budC : VBudget) (p1 : BitVec 64) (mLive : Mem 64) (Γext : Env),
      let H1 := LkHeapMap.empty.insert p1 UnivTcWhnfDeepWpNv.nvSort0Obj
      let Fr0 : ConcreteCastBFrame := ⟨AllocMap.empty, emp, lkExtFramed_empty emp⟩
      TcCastMeta (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} ∧
      LkEnvRecWf (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} ∧
      WhnfRecCicRulesCastB (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) ∧
      TcLowerDeepBetaSafeInvH ConcreteCastBFrame (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) (fun _ => True) nvCastCfg.rt nvCastCfg.pool
        nvCastCfg.st nvCastCfg.tc (TcConcreteCastInvH nvCastCfg) Γext ∧
      p1 ≠ 0#64 ∧ TcConcreteCastInvH nvCastCfg H1 Fr0 .empty [] 5 mLive ∧
      LiveFootprint H1 (HeapReach H1 (· = p1)) ∧
      denVOfHC (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} []
        (fun _ => 0) H1 .empty p1 (.sort .zero) ∧
      HasTypeCastB (fun k => k ≤ 8) budC Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0
        (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)) := by
  obtain ⟨budC, p1, mLive, Γext, hmE, hr, hWhnfP, hp1Ne, hmCast, hfp1, hden0, hsortT⟩ :=
    nv_tcLowerDeepWhnfCastBPartH_structural_wiring
  let Γtop : Env := fun _ _ _ _ _ _ _ => True
  have hSub : ExtSub Γext Γtop := fun _ _ _ _ _ _ _ => trivial
  have hTrans : ∀ {Γa Γb Γc : Env}, ExtSub Γa Γb → ExtSub Γb Γc → ExtSub Γa Γc :=
    fun h1 h2 ex hex xs m Q X h => h2 ex hex xs m Q X (h1 ex hex xs m Q X h)
  have hCells : ∀ {H Fr Δ lps k m}, TcConcreteCastInvH nvCastCfg H Fr Δ lps k m →
      ∃ sh sn, (∃ R1, (cell64 nvCastCfg.tc nvCastCfg.st ⋆ R1) m) ∧
        (∃ R2, (cell64 (nvCastCfg.st + 8#64) nvCastCfg.pool ⋆ R2) m) ∧
        (∃ R3, (cell64 (nvCastCfg.tc + 8#64) sh ⋆ R3) m) ∧
        (∃ R4, (cell64 (nvCastCfg.tc + 16#64) sn ⋆ R4) m) := by
    intro H Fr Δ lps k m ⟨R, hm⟩
    obtain ⟨m1, m2, hu, hd, hc, hF⟩ := sep_iff.mp hm
    rcases hc with ⟨_, _, _, _, _, _, _, _, _, head, numIdx, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hm1⟩
    have hmFull := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
    unfold lkTypeCheckerMem lkLocalCtxMem at hmFull
    exact ⟨head, numIdx, ⟨_, fperm% hmFull⟩, ⟨_, fperm% hmFull⟩, ⟨_, fperm% hmFull⟩,
      ⟨_, fperm% hmFull⟩⟩
  have hGet : ∀ {Γc : Env}, ExtSub Γtop Γc → ∀ {o i k m}, cGet Γc o i k m :=
    fun hext _ _ _ _ => ⟨fun _ _ => False,
      hext ⟨"lk_ctor_get", [i64, i32], t1⟩
        (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) _ _ _ _ trivial,
      fun _ _ h => False.elim h⟩
  have hInc : ∀ {Γc : Env}, ExtSub Γtop Γc → ∀ {o k m}, cInc Γc o k m :=
    fun hext _ _ _ => ⟨fun _ _ => False,
      hext ⟨"lk_inc", t1, []⟩
        (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) _ _ _ _ trivial,
      fun _ _ h => False.elim h⟩
  have hAppNum : ∀ {Γc : Env}, ExtSub Γtop Γc → ∀ {e k m},
      cCall1 Γc "lk_expr_get_app_num_args" t1 i64 (e, ()) k m :=
    fun hext _ _ _ => ⟨fun _ _ => False,
      hext ⟨"lk_expr_get_app_num_args", t1, t1⟩
        (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) _ _ _ _ trivial,
      fun _ _ h => False.elim h⟩
  have hInfP : TcLowerDeepInferCastBPartH ConcreteCastBFrame (fun k => k ≤ 8) budC
      Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} (fun _ => 0) (fun _ => True) nvCastCfg.rt
      nvCastCfg.pool nvCastCfg.st nvCastCfg.tc (TcConcreteCastInvH nvCastCfg) Γtop :=
    { infer_const_realizes := by
        intro _ hext; intros
        obtain ⟨_, _, ⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hCells (by assumption)
        exact ⟨nvCastCfg.st, R1, h1, nvCastCfg.pool, R2, h2, hGet hext⟩
      infer_lambda_realizes := by
        intro _ hext; intros
        obtain ⟨sh, sn, ⟨R1, h1⟩, _, ⟨R3, h3⟩, ⟨R4, h4⟩⟩ := hCells (by assumption)
        exact ⟨nvCastCfg.st, R1, h1, sh, R3, h3, sn, R4, h4, hInc hext⟩
      infer_pi_realizes := by
        intro _ hext; intros
        obtain ⟨sh, sn, ⟨R1, h1⟩, _, ⟨R3, h3⟩, ⟨R4, h4⟩⟩ := hCells (by assumption)
        exact ⟨nvCastCfg.st, R1, h1, sh, R3, h3, sn, R4, h4, hInc hext⟩
      infer_app_io_realizes := by
        intro _ hext; intros
        simp only [leanTcInferAppSpec, Bool.true_eq_false, ↓reduceIte, collectAppArgsSpec]
        exact hAppNum hext
      infer_let_realizes := by
        intro _ hext; intros
        obtain ⟨sh, sn, ⟨R1, h1⟩, _, ⟨R3, h3⟩, ⟨R4, h4⟩⟩ := hCells (by assumption)
        exact ⟨nvCastCfg.st, R1, h1, sh, R3, h3, sn, R4, h4, hInc hext⟩
      infer_proj_realizes := by
        intro _ hext; intros
        obtain ⟨_, _, ⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hCells (by assumption)
        exact ⟨nvCastCfg.st, R1, h1, nvCastCfg.pool, R2, h2, hGet hext⟩
      inst1_app_sound := by intros; exact trivial
      inst1_let_sound := by intros; exact trivial }
  have hWhnfTop : TcLowerDeepWhnfCastBPartH ConcreteCastBFrame (fun k => k ≤ 8) budC
      Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} (fun _ => 0) (fun _ => True) nvCastCfg.rt
      nvCastCfg.pool nvCastCfg.st nvCastCfg.tc (TcConcreteCastInvH nvCastCfg) Γtop :=
    { reduce_proj_core_realizes := fun h => hWhnfP.reduce_proj_core_realizes (hTrans hSub h)
      reduce_bin_nat_op_realizes := fun h => hWhnfP.reduce_bin_nat_op_realizes (hTrans hSub h)
      reduce_pow_realizes := fun h => hWhnfP.reduce_pow_realizes (hTrans hSub h)
      reduce_shiftLeft_realizes := fun h => hWhnfP.reduce_shiftLeft_realizes (hTrans hSub h)
      reduce_bin_nat_pred_realizes := fun h =>
        hWhnfP.reduce_bin_nat_pred_realizes (hTrans hSub h)
      reduce_nat_realizes := fun h => hWhnfP.reduce_nat_realizes (hTrans hSub h)
      whnf_core_app_betaSafe_realizes := fun h =>
        hWhnfP.whnf_core_app_betaSafe_realizes (hTrans hSub h)
      quot_rec_realizes := fun h => hWhnfP.quot_rec_realizes (hTrans hSub h)
      mk_nullary_cnstr_realizes := fun h => hWhnfP.mk_nullary_cnstr_realizes (hTrans hSub h)
      expand_eta_struct_realizes := fun h =>
        hWhnfP.expand_eta_struct_realizes (hTrans hSub h)
      to_cnstr_when_K_sortSafe_realizes := fun h =>
        hWhnfP.to_cnstr_when_K_sortSafe_realizes (hTrans hSub h)
      to_cnstr_when_structure_sortSafe_realizes := fun h =>
        hWhnfP.to_cnstr_when_structure_sortSafe_realizes (hTrans hSub h)
      induct_rec_realizes := fun h => hWhnfP.induct_rec_realizes (hTrans hSub h) }
  exact ⟨budC, p1, mLive, Γtop, hmE, lkEnvRecWf_empty, hr, ⟨hInfP, hWhnfTop⟩,
    hp1Ne, hmCast, hfp1, hden0, hsortT⟩

/-! ## 3. Witness 3: Non-Empty `Nat + Eq + Quot` Full Pure-CIC Stack (`0` Hypotheses!) -/

private theorem ne_u1_u_wt : lkStrName1 "u1" ≠ lkStrName1 "u" := fun h =>
  VName.mkStr1_ne_of_ne (by decide : "u1" ≠ "u") (congrArg lkNameToVName h)

private theorem lkLevel_param0_wt (lps : List LkName) (nm : LkName) (h : lps.head? = some nm) :
    lkLevelToVLevel lps (.param nm) = some (.param 0) := by
  cases lps with
  | nil => cases h
  | cons a rest =>
    injection h with ha; subst ha
    simp [lkLevelToVLevel, lkLookupParamIdx]

private theorem lkLevel_param1_wt {a b : LkName} (hne : a ≠ b) :
    lkLevelToVLevel [a, b] (.param b) = some (.param 1) := by
  simp [lkLevelToVLevel, lkLookupParamIdx, hne]

/-- Concrete 11-constant `LkEnv` for `Eq + Quot + Nat` (`quotInit = true`), with genuine
recursor rules for `Eq.rec` (K-target) and `Nat.rec` (`zero` & `succ`). -/
@[expose] def lkenvNatEqQuot : LkEnv :=
  let uN := lkStrName1 "u"
  let u1N := lkStrName1 "u1"
  let vN := lkStrName1 "v"
  let eqNm := lkStrName1 "Eq"
  let eqReflNm := lkStrName2 "Eq" "refl"
  let eqRecNm := lkStrName2 "Eq" "rec"
  let qNm := lkStrName1 "Quot"
  let qMkNm := lkStrName2 "Quot" "mk"
  let qLiftNm := lkStrName2 "Quot" "lift"
  let qIndNm := lkStrName2 "Quot" "ind"
  let natNm := lkStrName1 "Nat"
  let zeroNm := lkStrName2 "Nat" "zero"
  let succNm := lkStrName2 "Nat" "succ"
  let natRecNm := lkStrName2 "Nat" "rec"
  let bx := lkStrName1 "x"
  let eqApp (l : LkLevel) (a b c : LkExpr) : LkExpr :=
    .app (.app (.app (.const eqNm [l]) a) b) c
  let qApp (l : LkLevel) (a r : LkExpr) : LkExpr := .app (.app (.const qNm [l]) a) r
  let qMkApp (l : LkLevel) (a r x : LkExpr) : LkExpr :=
    .app (.app (.app (.const qMkNm [l]) a) r) x
  let qRelTy : LkExpr :=
    .forallE bx (.bvar 0) (.forallE bx (.bvar 1) (.sort .zero) .default) .default
  let eqInd : LkInductiveVal :=
    { toConstantVal :=
        { name := eqNm, levelParams := [uN]
        , type := .forallE bx (.sort (.param uN))
            (.forallE bx (.bvar 0) (.forallE bx (.bvar 1) (.sort .zero) .default) .default)
            .default }
    , numParams := 2, numIndices := 1, all := [eqNm], ctors := [eqReflNm]
    , numNested := 0, isRec := false, isUnsafe := false, isImpredicative := true
    , isK := true, hasLargeElim := true }
  let eqRefl : LkConstructorVal :=
    { toConstantVal :=
        { name := eqReflNm, levelParams := [uN]
        , type := .forallE bx (.sort (.param uN))
            (.forallE bx (.bvar 0) (eqApp (.param uN) (.bvar 1) (.bvar 0) (.bvar 0)) .default)
            .default }
    , induct := eqNm, cidx := 0, numParams := 2, numFields := 0, isUnsafe := false }
  let eqRec : LkRecursorVal :=
    { toConstantVal :=
        { name := eqRecNm, levelParams := [u1N, uN]
        , type := .forallE bx (.sort (.param uN)) (.forallE bx (.bvar 0)
            (.forallE bx (.forallE bx (.bvar 1)
              (.forallE bx (eqApp (.param uN) (.bvar 2) (.bvar 1) (.bvar 0))
                (.sort (.param u1N)) .default) .default)
              (.forallE bx (.app (.app (.bvar 0) (.bvar 1))
                  (.app (.app (.const eqReflNm [.param uN]) (.bvar 2)) (.bvar 1)))
                (.forallE bx (.bvar 3)
                  (.forallE bx (eqApp (.param uN) (.bvar 4) (.bvar 3) (.bvar 0))
                    (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) .default) .default) .default)
              .default) .default) .default }
    , all := [eqNm], numParams := 2, numIndices := 1, numMotives := 1, numMinors := 1
    , rules :=
        [ { ctor := eqReflNm, nfields := 0
          , rhs := .lam bx (.sort (.param uN)) (.lam bx (.bvar 0)
              (.lam bx (.forallE bx (.bvar 1)
                (.forallE bx (eqApp (.param uN) (.bvar 2) (.bvar 1) (.bvar 0))
                  (.sort (.param u1N)) .default) .default)
                (.lam bx (.app (.app (.bvar 0) (.bvar 1))
                    (.app (.app (.const eqReflNm [.param uN]) (.bvar 2)) (.bvar 1)))
                  (.bvar 0) .default) .default) .default) .default } ]
    , k := true, isUnsafe := false }
  let qType : LkQuotVal :=
    { toConstantVal :=
        { name := qNm, levelParams := [uN]
        , type := .forallE bx (.sort (.param uN))
            (.forallE bx qRelTy (.sort (.max (.succ .zero) (.param uN))) .default) .default }
    , kind := .type }
  let qMk : LkQuotVal :=
    { toConstantVal :=
        { name := qMkNm, levelParams := [uN]
        , type := .forallE bx (.sort (.param uN))
            (.forallE bx qRelTy
              (.forallE bx (.bvar 1) (qApp (.param uN) (.bvar 2) (.bvar 1)) .default) .default)
            .default }
    , kind := .ctor }
  let qLift : LkQuotVal :=
    { toConstantVal :=
        { name := qLiftNm, levelParams := [uN, vN]
        , type := .forallE bx (.sort (.param uN)) (.forallE bx qRelTy
            (.forallE bx (.sort (.param vN))
              (.forallE bx (.forallE bx (.bvar 2) (.bvar 1) .default)
                (.forallE bx (.forallE bx (.bvar 3) (.forallE bx (.bvar 4)
                    (.forallE bx (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                      (eqApp (.param vN) (.bvar 4) (.app (.bvar 3) (.bvar 2))
                        (.app (.bvar 3) (.bvar 1))) .default) .default) .default)
                  (.forallE bx (qApp (.param uN) (.bvar 4) (.bvar 3)) (.bvar 3) .default) .default)
                .default) .default) .default) .default }
    , kind := .lift }
  let qInd : LkQuotVal :=
    { toConstantVal :=
        { name := qIndNm, levelParams := [uN]
        , type := .forallE bx (.sort (.param uN)) (.forallE bx qRelTy
            (.forallE bx (.forallE bx (qApp (.param uN) (.bvar 1) (.bvar 0))
                (.sort .zero) .default)
              (.forallE bx (.forallE bx (.bvar 2)
                  (.app (.bvar 1) (qMkApp (.param uN) (.bvar 3) (.bvar 2) (.bvar 0))) .default)
                (.forallE bx (qApp (.param uN) (.bvar 3) (.bvar 2))
                  (.app (.bvar 2) (.bvar 0)) .default) .default) .default) .default) .default }
    , kind := .ind }
  let natInd : LkInductiveVal := obsNatIndVal
  let natZero : LkConstructorVal :=
    { toConstantVal := { name := zeroNm, levelParams := [], type := .const natNm [] }
    , induct := natNm, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
  let natSucc : LkConstructorVal :=
    { toConstantVal :=
        { name := succNm, levelParams := []
        , type := .forallE bx (.const natNm []) (.const natNm []) .default }
    , induct := natNm, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false }
  let natRecMotive : LkExpr := .forallE bx (.const natNm []) (.sort (.param uN)) .default
  let natRecMinorZ : LkExpr := .app (.bvar 0) (.const zeroNm [])
  let natRecMinorS : LkExpr :=
    .forallE bx (.const natNm [])
      (.forallE bx (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app (.const succNm []) (.bvar 1))) .default) .default
  let natRec : LkRecursorVal :=
    { toConstantVal :=
        { name := natRecNm, levelParams := [uN]
        , type := .forallE bx natRecMotive (.forallE bx natRecMinorZ
            (.forallE bx natRecMinorS
              (.forallE bx (.const natNm []) (.app (.bvar 3) (.bvar 0)) .default) .default)
            .default) .default }
    , all := [natNm], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
    , rules :=
        [ { ctor := zeroNm, nfields := 0
          , rhs := .lam bx natRecMotive (.lam bx natRecMinorZ
              (.lam bx natRecMinorS (.bvar 1) .default) .default) .default }
        , { ctor := succNm, nfields := 1
          , rhs := .lam bx natRecMotive (.lam bx natRecMinorZ (.lam bx natRecMinorS
              (.lam bx (.const natNm [])
                (.app (.app (.bvar 1) (.bvar 0))
                  (.app (.app (.app (.app (.const natRecNm [.param uN]) (.bvar 3))
                    (.bvar 2)) (.bvar 1)) (.bvar 0))) .default) .default) .default) .default } ]
    , k := false, isUnsafe := false }
  { constants :=
      [(natRecNm, .recInfo natRec), (succNm, .ctorInfo natSucc), (zeroNm, .ctorInfo natZero),
       (natNm, .inductInfo natInd), (qIndNm, .quotInfo qInd), (qLiftNm, .quotInfo qLift),
       (qMkNm, .quotInfo qMk), (qNm, .quotInfo qType), (eqRecNm, .recInfo eqRec),
       (eqReflNm, .ctorInfo eqRefl), (eqNm, .inductInfo eqInd)]
  , quotInit := true
  , trustLevel := 0 }

private theorem vEqDecl_inductWFB_wt :
    InductWFB (fun k => k ≤ 8) VBudget.empty VEnv.empty vEqDecl okLe6 := by
  refine ⟨vEqDecl_wf, fun us hlen hok => ?_⟩
  match us, hlen with
  | [u], _ =>
    have hu : u ≤ 6 := hok u List.mem_cons_self
    refine ⟨by simp [vEqDecl, VLevel.eval], ?_, ?_, ?_⟩
    · exact .cons (by simp [VLevel.eval]; omega)
        (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]; omega))
        (.cons (by simp [VLevel.eval]; omega) (.bvar .zero) .nil)
    · intro it hit; simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; exact .cons (by simp [VLevel.eval]; omega) (.bvar (.succ .zero)) .nil
    · intro it hit c hc
      simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ⟨.nil, .cons (.bvar .zero) .nil⟩

private theorem vNatDecl_inductWFB_wt :
    InductWFB (fun k => k ≤ 8) budQuot8 envQuot vNatDecl (fun _ => True) := by
  refine ⟨vNatDecl_wf, fun us hlen _ => ?_⟩
  have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
  refine ⟨by simp [vNatDecl, VLevel.eval], .nil, fun it hit => by
    simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit; exact .nil,
    fun it hit c hc => ?_⟩
  simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨.nil, .nil⟩
  · refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) (by simp [VLevel.eval]) ?_ ?_ .nil,
      .nil⟩
    · have hNatLk : (vNatDecl.addIndTypes envQuot).constants vNameNat =
          some ⟨0, .sort (.succ .zero)⟩ := by
        simpa [vNatDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
          addIndTypes_lookup_getElem (d := 0) vNatDecl_wf (by simp [vNatDecl])
      have hokN : (addIndTypesBudget budQuot8 vNatDecl (fun _ => True)).okConst vNameNat [] := by
        simp [addIndTypesBudget, VInductDecl.indNames, vNatDecl]
      exact .constDF hNatLk rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
        VLevel.ListEquiv.nil hokN
    · right; simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
        VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
        VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
        VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl]

private theorem nv_envNat_wfStd3CastB_wt :
    WFStd3CastB (fun k => k ≤ 8) budNat8 budNat8 envNat (fun _ _ _ _ _ _ => False) := by
  have hEqWFB := vEqDecl_inductWFB_wt
  have hNatWFB := vNatDecl_inductWFB_wt
  have hEqHooks : RespectsStdHooks (.induct vEqDecl) := by
    have hrt : ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
        vNameRoot nm = some "Eq".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonEqDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    have hne : ∀ s, s ≠ "Eq" → ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
        vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
      rw [hrt nm hnm] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun _ => rfl,
      fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩
  have hNatHooks : RespectsStdHooks (.induct vNatDecl) := by
    have hrt : ∀ nm ∈ declDeclaredNames (.induct vNatDecl),
        vNameRoot nm = some "Nat".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vNatDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl <;> rfl
    have hne : ∀ s, s ≠ "Nat" → ∀ nm ∈ declDeclaredNames (.induct vNatDecl),
        vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
      rw [hrt nm hnm] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩
  have hEqB : WFStd3B (fun k => k ≤ 8) budEq8 envEq := .decl .empty (.induct hEqWFB hEqHooks)
  have hQuotB : WFStd3B (fun k => k ≤ 8) budQuot8 envQuot :=
    .decl hEqB (.quot nv_quot_precond
      (fun c us h1 h2 h3 h4 hok => by simp [budQuot8, h1, h2, h3, h4] at hok; exact hok)
      (fun df us h1 h2 hok => by simp [budQuot8, h1, h2] at hok; exact hok)
      (fun u h => by rcases h with h | h | h | h <;> simp [budQuot8] at h <;> omega)
      (fun u w h => by
        rcases h with h | h
        · have hne1 : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
          have hne2 : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
          have hne3 : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
          simp [budQuot8, hne1, hne2, hne3] at h; exact ⟨by omega, by omega⟩
        · simp [budQuot8] at h; exact ⟨by omega, by omega⟩))
  have hNatB : WFStd3B (fun k => k ≤ 8) budNat8 envNat := .decl hQuotB (.induct hNatWFB hNatHooks)
  have hOC0 : ∀ oc, WFStd3BOneCtor (fun k => k ≤ 8) budNat8 envNat oc →
      WFStd3CastB (fun k => k ≤ 8) budNat8 budNat8 envNat (fun _ _ _ _ _ _ => False) := by
    have hEqOC : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vEqDecl) I np ni nf nrecs curIdx) =
        (fun _ _ _ _ _ _ => False) := by
      funext I np ni nf nrecs curIdx; apply propext; simp only [false_or, iff_false]
      rintro ⟨it, c, hts, hcs, _, _, _, _, _, hlt, _, _⟩
      simp only [vEqDecl, List.cons.injEq, and_true] at hts; subst hts
      simp only [List.cons.injEq, and_true] at hcs; subst hcs; cases hlt
    have hQOC : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField .quot I np ni nf nrecs curIdx) =
        (fun _ _ _ _ _ _ => False) := by
      funext I np ni nf nrecs curIdx; apply propext; simp [DeclOneCtorField]
    have hNatOC : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx) =
        (fun _ _ _ _ _ _ => False) := by
      funext I np ni nf nrecs curIdx; apply propext; simp only [false_or, iff_false]
      rintro ⟨it, c, hts, hcs, _⟩
      simp only [vNatDecl, List.cons.injEq, and_true] at hts; subst hts
      simp at hcs
    intro _ _
    have h1 : WFStd3BOneCtor (fun k => k ≤ 8) budEq8 envEq (fun _ _ _ _ _ _ => False) := by
      rw [← hEqOC]; exact .decl .empty (.induct hEqWFB hEqHooks)
    have h2 : WFStd3BOneCtor (fun k => k ≤ 8) budQuot8 envQuot (fun _ _ _ _ _ _ => False) := by
      rw [← hQOC]; exact .decl h1 (.quot nv_quot_precond
        (fun c us h1 h2 h3 h4 hok => by simp [budQuot8, h1, h2, h3, h4] at hok; exact hok)
        (fun df us h1 h2 hok => by simp [budQuot8, h1, h2] at hok; exact hok)
        (fun u h => by rcases h with h | h | h | h <;> simp [budQuot8] at h <;> omega)
        (fun u w h => by
          rcases h with h | h
          · have hne1 : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
            have hne2 : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
            have hne3 : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
            simp [budQuot8, hne1, hne2, hne3] at h; exact ⟨by omega, by omega⟩
          · simp [budQuot8] at h; exact ⟨by omega, by omega⟩))
    have h3 : WFStd3BOneCtor (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) := by
      rw [← hNatOC]; exact .decl h2 (.induct hNatWFB hNatHooks)
    exact wfStd3BOneCtor_to_wfStd3CastB h3
  obtain ⟨oc, hoc⟩ := wfStd3B_exists_oneCtor hNatB
  exact hOC0 oc hoc

theorem vEq_vNat_allDefEqs_wt :
    vEqDecl.iotaDefEqs =
      [vEqDecl.mkIotaDefEq 0 0 (vEqDecl.types[0]'(by decide))
        ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))] ∧
    vEqDecl.allDefEqs =
      [vEqDecl.mkIotaDefEq 0 0 (vEqDecl.types[0]'(by decide))
        ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))] ++ vEqDecl.kDefEq?.toList ∧
    vNatDecl.iotaDefEqs =
      [vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
        ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide)),
       vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
        ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))] ∧
    vNatDecl.allDefEqs = vNatDecl.iotaDefEqs := by
  have hEqI : vEqDecl.iotaDefEqs =
      [vEqDecl.mkIotaDefEq 0 0 (vEqDecl.types[0]'(by decide))
        ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))] := rfl
  have hNatI : vNatDecl.iotaDefEqs =
      [vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
        ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide)),
       vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
        ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))] := rfl
  refine ⟨hEqI, ?_, hNatI, ?_⟩
  · unfold VInductDecl.allDefEqs; rw [hEqI]
    simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, VInductDecl.structEtaDefEq?,
      VInductDecl.isNonRecStruct, VInductDecl.projRedDefEqs, vEqDecl]
  · simp [VInductDecl.allDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct,
      VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.kDefEq?,
      VInductDecl.projRedDefEqs, vNatDecl]

theorem envNat_defeqs_all_lams_wt {df : VDefEq} (hdf : envNat.defeqs df) :
    (∃ A b, df.lhs = .lam A b) ∧ (∃ A b, df.rhs = .lam A b) := by
  obtain ⟨_, hEqAll, hNatIota, hNatAll⟩ := vEq_vNat_allDefEqs_wt
  rw [show envNat = vNatDecl.addInduct envQuot from rfl, addInduct_defeqs_iff] at hdf
  rcases hdf with hQ | hNat
  · simp only [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, List.mem_cons,
      List.not_mem_nil, or_false] at hQ
    rcases hQ with hEq | rfl | rfl
    · rw [show envEq = vEqDecl.addInduct VEnv.empty from rfl, addInduct_defeqs_iff] at hEq
      rcases hEq with hE | hEqDF
      · exact False.elim hE
      · rw [hEqAll] at hEqDF
        simp only [List.mem_append, List.mem_singleton, Option.mem_toList] at hEqDF
        rcases hEqDF with rfl | hK
        · exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
        · simp only [VInductDecl.kDefEq?, vEqDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hK; subst hK
          exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    · exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    · exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  · rw [hNatAll, hNatIota] at hNat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hNat
    rcases hNat with rfl | rfl <;> exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

private theorem envNat_defeqs_inv_wt :
    DefEqsPiInvCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) ∧
    DefEqsAppInvCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) ∧
    DefEqsConstInvB budNat8 envNat ∧
    DefEqsSortInvCastB (fun k => k ≤ 8) budNat8 envNat := by
  refine ⟨fun df _ hd _ _ => ?_, fun df _ hd _ _ => ?_, fun df _ hd _ _ => ?_,
    fun df _ hd _ _ => ?_⟩
  · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := envNat_defeqs_all_lams_wt hd
    rw [hL, hR]; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := envNat_defeqs_all_lams_wt hd
    rw [hL, hR]; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := envNat_defeqs_all_lams_wt hd
    rw [hL, hR]; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := envNat_defeqs_all_lams_wt hd
    rw [hL, hR]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- Strip leading `.lam` binders to inspect the syntactic head of closed `VDefEq` rules. -/
@[expose] def stripLamsWt : VExpr → VExpr
  | .lam _ b => stripLamsWt b
  | e => e

private theorem stripLamsWt_lams (ts : List VExpr) (b : VExpr) :
    stripLamsWt (VExpr.lams ts b) = stripLamsWt b := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => exact ih

@[expose] def lamDepthWt : VExpr → Nat
  | .lam _ b => lamDepthWt b + 1
  | _ => 0

private theorem lamDepthWt_lams (ts : List VExpr) (b : VExpr) :
    lamDepthWt (VExpr.lams ts b) = ts.length + lamDepthWt b := by
  induction ts with
  | nil => simp [VExpr.lams]
  | cons t rs ih =>
    have h1 : lamDepthWt (VExpr.lams (t :: rs) b) = lamDepthWt (VExpr.lams rs b) + 1 := rfl
    rw [h1, ih, List.length_cons]; omega

private theorem envNat_no_structEta_raw_wt {decl : VInductDecl} {df : VDefEq}
    (hEdf : envNat.defeqs df) (hEta : decl.structEtaDefEq? = some df) : False := by
  obtain ⟨_, hEqAll, hNatIota, hNatAll⟩ := vEq_vNat_allDefEqs_wt
  unfold VInductDecl.structEtaDefEq? at hEta
  split at hEta
  · cases hEta
  · split at hEta
    · next it0 _ =>
      split at hEta
      · dsimp only at hEta; injection hEta with hEq
        have h0 : stripLamsWt df.lhs = .bvar 0 := by
          rw [← hEq]
          exact stripLamsWt_lams (decl.params ++ [VExpr.apps (.const it0.name decl.indLvls)
            (VExpr.bvars decl.numParams 0)]) (.bvar 0)
        rw [show envNat = vNatDecl.addInduct envQuot from rfl, addInduct_defeqs_iff] at hEdf
        rcases hEdf with hQ | hNat
        · simp only [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw,
            List.mem_cons, List.not_mem_nil, or_false] at hQ
          rcases hQ with hEq | hQL | hQI
          · rw [show envEq = vEqDecl.addInduct VEnv.empty from rfl, addInduct_defeqs_iff] at hEq
            rcases hEq with hE | hEqDF
            · exact False.elim hE
            · rw [hEqAll] at hEqDF
              simp only [List.mem_append, List.mem_singleton, Option.mem_toList] at hEqDF
              rcases hEqDF with hI | hK
              · rw [congrArg VDefEq.lhs hI] at h0
                simp [VInductDecl.mkIotaDefEq, VInductDecl.motiveTele, VInductDecl.motiveBase,
                  VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go,
                  VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
                  VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams, vEqDecl,
                  stripLamsWt, VExpr.lams, VExpr.apps, VExpr.bvars] at h0
              · simp only [VInductDecl.kDefEq?, vEqDecl, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte, Option.some.injEq] at hK
                rw [congrArg VDefEq.lhs hK.symm] at h0
                simp [VInductDecl.motiveBase, VInductDecl.minorBase, VInductDecl.shiftRec,
                  VInductDecl.indLvlsInRec, VInductDecl.numParams, stripLamsWt, VExpr.lams,
                  VExpr.apps, VExpr.bvars] at h0
          · rw [congrArg VDefEq.lhs hQL] at h0
            simp [vQuotLiftDefEq, stripLamsWt, VExpr.lams, VExpr.apps] at h0
          · rw [congrArg VDefEq.lhs hQI] at h0
            simp [vQuotIndDefEq, stripLamsWt, VExpr.lams, VExpr.apps] at h0
        · rw [hNatAll, hNatIota] at hNat
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hNat
          rcases hNat with hI | hI <;> (
            rw [congrArg VDefEq.lhs hI] at h0
            simp [VInductDecl.mkIotaDefEq, VInductDecl.motiveTele, VInductDecl.motiveBase,
              VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go,
              VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
              VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams, vNatDecl,
              stripLamsWt, VExpr.lams, VExpr.apps, VExpr.bvars] at h0)
      · cases hEta
    · cases hEta

theorem envNat_no_structEta_wt {decl : VInductDecl} {df : VDefEq}
    (hAll : ∀ d ∈ decl.allDefEqs, envNat.defeqs d) (hEta : decl.structEtaDefEq? = some df) :
    False :=
  envNat_no_structEta_raw_wt (hAll df (by simp [VInductDecl.allDefEqs, hEta])) hEta

private theorem envNat_synced_wt :
    BudQuotSynced budNat8 envNat ∧
    IndBudSyncedFor (fun k => k ≤ 8) budNat8 envNat vEqDecl ∧
    IndBudSyncedFor (fun k => k ≤ 8) budNat8 envNat vNatDecl ∧
    BudEtaSynced budNat8 envNat := by
  obtain ⟨hEqIota, _, hNatIota, _⟩ := vEq_vNat_allDefEqs_wt
  have hNotNat : ∀ c, vNameRoot c = some "Quot".toUTF8.toList ∨
      vNameRoot c = some "Eq".toUTF8.toList → c ∉ vNatDecl.allDeclaredNames := by
    intro c hc hm
    have hNatR : ∀ nm ∈ vNatDecl.allDeclaredNames, vNameRoot nm = some "Nat".toUTF8.toList := by
      intro nm hnm
      simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl <;> rfl
    have h1 := hNatR c hm
    rcases hc with h | h <;> rw [h] at h1 <;> injection h1 with hs
    · exact (by decide : "Quot" ≠ "Nat") (String.toUTF8_toList_inj hs)
    · exact (by decide : "Eq" ≠ "Nat") (String.toUTF8_toList_inj hs)
  have hConstNat : ∀ c us, c ∉ vNatDecl.allDeclaredNames →
      (budNat8.okConst c us ↔ budQuot8.okConst c us) := by
    intro c us hnm
    have h1 : vNatDecl.indNames.contains c = false := by
      cases h : vNatDecl.indNames.contains c with
      | false => rfl
      | true =>
        exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
    have h2 : (vNatDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c =
        false := by
      cases h : (vNatDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
      | false => rfl
      | true =>
        exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
    have h3 : (vNatDecl.types.map fun it => it.name.mkRec).contains c = false := by
      cases h : (vNatDecl.types.map fun it => it.name.mkRec).contains c with
      | false => rfl
      | true => exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
    dsimp only [budNat8, addInductBudget]; rw [h1, h2, h3]; simp
  have hDfNotNat : ∀ df us, df ∉ vNatDecl.iotaDefEqs →
      (budNat8.okDefEq df us ↔ budQuot8.okDefEq df us) := fun df us hni => by
    have hEqAll : vNatDecl.kDefEq?.toList = [] ∧ vNatDecl.structEtaDefEq?.toList = [] ∧
        vNatDecl.projRedDefEqs = [] ∧ vNatDecl.unitEqDefEq?.toList = [] := by
      simp [VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct,
        VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vNatDecl]
    dsimp only [budNat8, addInductBudget]
    rw [hEqAll.1, hEqAll.2.1, hEqAll.2.2.1, hEqAll.2.2.2]
    simp [hni]
  have hQLNotNat : vQuotLiftDefEq ∉ vNatDecl.iotaDefEqs := fun hm => by
    rw [hNatIota] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> have h1 := congrArg VDefEq.uvars h <;>
      simp [vQuotLiftDefEq, VInductDecl.mkIotaDefEq, VInductDecl.recUvars, vNatDecl] at h1
  have hQINotNat : vQuotIndDefEq ∉ vNatDecl.iotaDefEqs := fun hm => by
    rw [hNatIota] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> have h1 := congrArg (fun d => lamDepthWt d.lhs) h
    · change 5 = 3 at h1; omega
    · change 5 = 4 at h1; omega
  have hEqOkI : ∀ us, budNat8.okConst vNameEq us ↔ okLe6 us := fun us => by
    rw [hConstNat vNameEq us (hNotNat _ (Or.inr rfl))]
    have hne1 : vNameEq ≠ vNameQuot := VName.mkStr1_ne_of_ne (by decide)
    have hne2 : vNameEq ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk"
    have hne3 : vNameEq ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind"
    have hne4 : vNameEq ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift"
    simp [budQuot8, hne1, hne2, hne3, hne4, budEq8, addInductBudget, VInductDecl.indNames, vEqDecl]
  have hEqOkR : ∀ us, budNat8.okConst vNameEqRefl us ↔ okLe6 us := fun us => by
    rw [hConstNat vNameEqRefl us (hNotNat _ (Or.inr rfl))]
    have hne1 : vNameEqRefl ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Eq" "refl" "Quot"
    have hne2 : vNameEqRefl ≠ vNameQuotMk := VName.mkStr2_ne_of_fst_ne (by decide)
    have hne3 : vNameEqRefl ≠ vNameQuotInd := VName.mkStr2_ne_of_fst_ne (by decide)
    have hne4 : vNameEqRefl ≠ vNameQuotLift := VName.mkStr2_ne_of_fst_ne (by decide)
    simp [budQuot8, hne1, hne2, hne3, hne4, budEq8, addInductBudget, VInductDecl.indNames,
      vEqDecl]
  have hEqOkRec : ∀ us, budNat8.okConst vNameEq.mkRec us ↔
      okLe6 (usIndOfRec vEqDecl us) ∧ elimUnivOfRec vEqDecl us ≤ 8 := fun us => by
    rw [hConstNat vNameEq.mkRec us (hNotNat _ (Or.inr rfl))]
    have hne1 : vNameEq.mkRec ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Eq" "rec" "Quot"
    have hne2 : vNameEq.mkRec ≠ vNameQuotMk := VName.mkStr2_ne_of_fst_ne (by decide)
    have hne3 : vNameEq.mkRec ≠ vNameQuotInd := VName.mkStr2_ne_of_fst_ne (by decide)
    have hne4 : vNameEq.mkRec ≠ vNameQuotLift := VName.mkStr2_ne_of_fst_ne (by decide)
    have hne0 : vNameEq.mkRec ≠ vNameEq := VName.mkStr2_ne_mkStr1 "Eq" "rec" "Eq"
    have hne5 : vNameEq.mkRec ≠ vNameEqRefl := VName.mkStr2_ne_of_snd_ne (by decide)
    simp [budQuot8, hne1, hne2, hne3, hne4, budEq8, addInductBudget, VInductDecl.indNames,
      vEqDecl, hne0, hne5]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- BudQuotSynced budNat8 envNat
    intro _
    refine ⟨fun u w hok => ?_, fun u hok => ?_⟩
    · rw [hConstNat vNameQuotLift [u, w] (hNotNat _ (Or.inl rfl))] at hok
      have hne1 : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
      have hne2 : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
      have hne3 : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
      simp only [budQuot8, hne1, hne2, hne3, or_self, ↓reduceIte] at hok
      rw [hDfNotNat vQuotLiftDefEq [u, w] hQLNotNat]; simp [budQuot8, hok]
    · rw [hConstNat vNameQuotInd [u] (hNotNat _ (Or.inl rfl))] at hok
      simp only [budQuot8, or_true, ↓reduceIte] at hok
      rw [hDfNotNat vQuotIndDefEq [u] hQINotNat]; simp [budQuot8, hok]
  · -- IndBudSyncedFor budNat8 envNat vEqDecl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro it hit c hc us hok
      simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact (hEqOkR us).mpr ((hEqOkI us).mp hok)
    · intro it _ df hdf _ _
      simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.projRedDefEqs,
        VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vEqDecl] at hdf
    · intro it hit df hdf us hok
      simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      have hok' := (hEqOkRec us).mp hok
      have hUv2 : df.uvars = 2 := by
        simp only [List.mem_append, hEqIota, List.mem_singleton, Option.mem_toList] at hdf
        rcases hdf with rfl | hK
        · rfl
        · simp only [VInductDecl.kDefEq?, vEqDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hK; subst hK; rfl
      have hni : df ∉ vNatDecl.iotaDefEqs := fun hm => by
        rw [hNatIota] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;>
          simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, vNatDecl] at hUv2
      have hneQL : df ≠ vQuotLiftDefEq := fun h => by
        have h1 := congrArg (fun d => lamDepthWt d.lhs) h
        simp only [List.mem_append, hEqIota, List.mem_singleton, Option.mem_toList] at hdf
        rcases hdf with rfl | hK
        · change 4 = 6 at h1; omega
        · simp only [VInductDecl.kDefEq?, vEqDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hK; subst hK
          change 5 = 6 at h1; omega
      have hneQI : df ≠ vQuotIndDefEq := fun h => by
        have h1 := congrArg VDefEq.uvars h; simp [vQuotIndDefEq] at h1; omega
      rw [hDfNotNat df us hni]
      dsimp only [budQuot8]; rw [ite_eq_right (by rintro (h | h); exact hneQL h; exact hneQI h)]
      dsimp only [budEq8, addInductBudget]
      rw [ite_eq_left (List.mem_append.mp hdf)]; exact hok'
    · intro it hit us hok
      simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      have hok' := (hEqOkRec us).mp hok
      exact ⟨hok'.2, (hEqOkI _).mpr hok'.1⟩
    · intro it hit us _ hok
      simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨VBudget.empty, VEnv.empty, okLe6,
        ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩,
        fun _ _ h => False.elim (h rfl), fun _ _ h => False.elim h,
        vEqDecl_inductWFB_wt, (hEqOkI us).mp hok⟩
  · -- IndBudSyncedFor budNat8 envNat vNatDecl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro it hit c hc us _
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]
      · simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]
    · intro it _ df hdf _ _
      simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.projRedDefEqs,
        VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vNatDecl] at hdf
    · intro it hit df hdf us hok
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      have hok' : True ∧ elimUnivOfRec vNatDecl us ≤ 8 := by
        dsimp only [budNat8, addInductBudget] at hok
        have h1 : vNatDecl.indNames.contains vNameNat.mkRec = false := by
          have hne : vNameNat.mkRec ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nat"
          simp [VInductDecl.indNames, vNatDecl, hne]
        have h2 : (vNatDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
            vNameNat.mkRec = false := by
          have hne1 : vNameNat.mkRec ≠ vNameNatZero := VName.mkStr2_ne_of_snd_ne (by decide)
          have hne2 : vNameNat.mkRec ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
          simp [vNatDecl, hne1, hne2]
        have h3 : (vNatDecl.types.map fun it => it.name.mkRec).contains vNameNat.mkRec = true := by
          simp [vNatDecl]
        rw [h1, h2, h3] at hok; simpa using hok
      dsimp only [budNat8, addInductBudget]; rw [ite_eq_left (List.mem_append.mp hdf)]; exact hok'
    · intro it hit us hok
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      have hok' : True ∧ elimUnivOfRec vNatDecl us ≤ 8 := by
        dsimp only [budNat8, addInductBudget] at hok
        have h1 : vNatDecl.indNames.contains vNameNat.mkRec = false := by
          have hne : vNameNat.mkRec ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nat"
          simp [VInductDecl.indNames, vNatDecl, hne]
        have h2 : (vNatDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
            vNameNat.mkRec = false := by
          have hne1 : vNameNat.mkRec ≠ vNameNatZero := VName.mkStr2_ne_of_snd_ne (by decide)
          have hne2 : vNameNat.mkRec ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
          simp [vNatDecl, hne1, hne2]
        have h3 : (vNatDecl.types.map fun it => it.name.mkRec).contains vNameNat.mkRec = true := by
          simp [vNatDecl]
        rw [h1, h2, h3] at hok; simpa using hok
      exact ⟨hok'.2, by simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]⟩
    · intro it hit _ _ _
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      refine ⟨budQuot8, envQuot, fun _ => True, VInductDecl.le_addInduct vNatDecl_wf, ?_, ?_,
        vNatDecl_inductWFB_wt, trivial⟩
      · intro c vs hne hok
        have hNotN : c ∉ vNatDecl.allDeclaredNames := fun hm => by
          have hFresh := vNatDecl_wf.names_fresh c hm
          exact hne hFresh
        exact (hConstNat c vs hNotN).mpr hok
      · intro df vs hdef hok
        have hni : df ∉ vNatDecl.iotaDefEqs := by
          simp only [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, List.mem_cons,
            List.not_mem_nil, or_false] at hdef
          rcases hdef with hEq | rfl | rfl
          · rw [show envEq = vEqDecl.addInduct VEnv.empty from rfl, addInduct_defeqs_iff] at hEq
            rcases hEq with hE | hEqDF
            · exact False.elim hE
            · have huv2 : df.uvars = 2 := by
                rw [vEq_vNat_allDefEqs_wt.2.1] at hEqDF
                simp only [List.mem_append, List.mem_singleton, Option.mem_toList] at hEqDF
                rcases hEqDF with rfl | hK
                · rfl
                · simp only [VInductDecl.kDefEq?, vEqDecl, Bool.not_true, Bool.false_eq_true,
                    ↓reduceIte, Option.some.injEq] at hK; subst hK; rfl
              intro hm; rw [hNatIota] at hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;>
                simp [VInductDecl.mkIotaDefEq, VInductDecl.recUvars, vNatDecl] at huv2
          · exact hQLNotNat
          · exact hQINotNat
        exact (hDfNotNat df vs hni).mpr hok
  · -- BudEtaSynced budNat8 envNat (no inductive in envNat has structEtaDefEq? = some _)
    exact fun _ _ _ _ _ hEta hEdf _ => False.elim (envNat_no_structEta_raw_wt hEdf hEta)

private theorem lkenvNatEqQuot_mem_of_find {nm : LkName} {ci : LkConstInfo}
    (h : lkenvNatEqQuot.find? nm = some ci) : (nm, ci) ∈ lkenvNatEqQuot.constants := by
  unfold LkEnv.find? at h
  cases hf : lkenvNatEqQuot.constants.find? (fun p => p.1 == nm) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h; injection h with hci; subst hci
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq : (p.1 == nm) = true := (List.find?_eq_some_iff_append.mp hf).1
    have heq : p.1 = nm := eq_of_beq hbeq
    simpa [← heq] using hmem

theorem envNat_kLink_wt {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq}
    (hFind : lkenvNatEqQuot.find? ivVal.toConstantVal.name = some (.inductInfo ivVal))
    (hNP : decl.numParams = ivVal.numParams) (hAll : ∀ d ∈ decl.allDefEqs, envNat.defeqs d)
    (hK : decl.kDefEq? = some df) :
    ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name := by
  obtain ⟨_, hEqAll, hNatIota, hNatAll⟩ := vEq_vNat_allDefEqs_wt
  have hEdf : envNat.defeqs df := hAll df (by simp [VInductDecl.allDefEqs, hK])
  unfold VInductDecl.kDefEq? at hK
  split at hK
  · cases hK
  · split at hK
    · next it0 hts =>
      split at hK
      · next c0 _ =>
        dsimp only at hK; injection hK with hEq
        have hLhsB : stripLamsWt df.lhs =
            .app (VExpr.apps (.const it0.name.mkRec (VLevel.params decl.recUvars))
              (VExpr.bvars decl.numParams 3 ++ [.bvar 2, .bvar 1] ++
                (c0.indices.map fun idx => (decl.shiftRec idx).liftN 2 0).map
                  fun idx => idx.liftN 1 0)) (.bvar 0) := by
          rw [← hEq]; rw [stripLamsWt_lams, VExpr.apps_append]; rfl
        have hRhsB : stripLamsWt df.rhs = .bvar 1 := by
          rw [← hEq]; exact stripLamsWt_lams _ (.bvar 1)
        have hDepth : lamDepthWt df.lhs = decl.numParams + 3 := by
          rw [← hEq, lamDepthWt_lams]
          have hApp0 : lamDepthWt (VExpr.apps (.const it0.name.mkRec (VLevel.params decl.recUvars))
              (VExpr.bvars decl.numParams 3 ++ [.bvar 2, .bvar 1] ++
                (c0.indices.map fun idx => (decl.shiftRec idx).liftN 2 0).map
                  (fun idx => idx.liftN 1 0) ++ [.bvar 0])) = 0 := by
            rw [VExpr.apps_append]; rfl
          rw [hApp0]; simp [VInductDecl.numParams]
        have hHead : VExpr.getAppFn (stripLamsWt df.lhs) =
            .const it0.name.mkRec (VLevel.params decl.recUvars) := by
          have hGetApp : ∀ f xs, VExpr.getAppFn (VExpr.apps f xs) = VExpr.getAppFn f :=
            fun f xs => by
              induction xs generalizing f with
              | nil => rfl
              | cons x xs ih => exact ih (.app f x)
          rw [hLhsB]; simp [VExpr.getAppFn, hGetApp]
        have hIsEqK : df.lhs = (VExpr.lams
              [VExpr.sort (.param 1), .bvar 0,
               .forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
                 [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))),
               .app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
                 [.bvar 2, .bvar 1]),
               VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2]]
              (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
                [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0])) := by
          rw [show envNat = vNatDecl.addInduct envQuot from rfl, addInduct_defeqs_iff] at hEdf
          rcases hEdf with hQ | hNat
          · simp only [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw,
              List.mem_cons, List.not_mem_nil, or_false] at hQ
            rcases hQ with hEq' | hQL | hQI
            · rw [show envEq = vEqDecl.addInduct VEnv.empty from rfl,
                addInduct_defeqs_iff] at hEq'
              rcases hEq' with hE | hEqDF
              · exact False.elim hE
              · rw [hEqAll] at hEqDF
                simp only [List.mem_append, List.mem_singleton, Option.mem_toList] at hEqDF
                rcases hEqDF with hI | hK'
                · rw [congrArg VDefEq.rhs hI] at hRhsB
                  change VExpr.bvar 0 = VExpr.bvar 1 at hRhsB; cases hRhsB
                · simp only [VInductDecl.kDefEq?, vEqDecl, Bool.not_true, Bool.false_eq_true,
                    ↓reduceIte, Option.some.injEq] at hK'
                  rw [congrArg VDefEq.lhs hK'.symm]; rfl
            · rw [congrArg VDefEq.rhs hQL] at hRhsB
              simp [vQuotLiftDefEq, stripLamsWt, VExpr.lams] at hRhsB
            · rw [congrArg VDefEq.rhs hQI] at hRhsB
              simp [vQuotIndDefEq, stripLamsWt, VExpr.lams] at hRhsB
          · rw [hNatAll, hNatIota] at hNat
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hNat
            rcases hNat with h0 | h1
            · rw [congrArg VDefEq.lhs h0] at hLhsB
              change VExpr.app _ (.const vNameNatZero []) = VExpr.app _ (.bvar 0) at hLhsB
              injection hLhsB with _ hArg; cases hArg
            · rw [congrArg VDefEq.rhs h1] at hRhsB
              simp [VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall, VInductDecl.recFieldsOf,
                VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
                VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
                VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indNames,
                VInductDecl.indLvls, VInductDecl.numParams, VExpr.hasConst, VExpr.getAppFn,
                VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, VLevel.params,
                stripLamsWt_lams, stripLamsWt, VExpr.apps, vNatDecl] at hRhsB
        have hItNm : it0.name = vNameEq := by
          rw [hIsEqK] at hHead
          simp [stripLamsWt, VExpr.lams, VExpr.apps, VExpr.getAppFn] at hHead
          exact (VName.str.inj hHead.1).1.symm
        have hNP2 : decl.numParams = 2 := by
          rw [hIsEqK] at hDepth
          simp [VExpr.lams, VExpr.apps, lamDepthWt] at hDepth
          omega
        have hMem := lkenvNatEqQuot_mem_of_find hFind
        simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, LkConstInfo.inductInfo.injEq] at hMem
        rcases hMem with h | h | h | h | h | h | h | h | h | h | h
        · cases h.2
        · cases h.2
        · cases h.2
        · rcases h with ⟨_, rfl⟩; simp [obsNatIndVal] at hNP; omega
        · cases h.2
        · cases h.2
        · cases h.2
        · cases h.2
        · cases h.2
        · cases h.2
        · rcases h with ⟨_, rfl⟩; exact ⟨it0, hts, hItNm⟩
      · cases hK
    · cases hK

theorem envNat_consts_lookup_wt :
    envNat.constants vNameEq = some ⟨1, vEqDecl.indTypeExpr (vEqDecl.types[0]'(by decide))⟩ ∧
    envNat.constants vNameEqRefl = some ⟨1, vEqDecl.ctorTypeExpr (vEqDecl.types[0]'(by decide))
      ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))⟩ ∧
    envNat.constants vNameEq.mkRec = some ⟨2, vEqDecl.recTypeExpr 0
      (vEqDecl.types[0]'(by decide))⟩ ∧
    envNat.constants vNameQuot = some ⟨1, vQuotType⟩ ∧
    envNat.constants vNameQuotMk = some ⟨1, vQuotMkType⟩ ∧
    envNat.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩ ∧
    envNat.constants vNameQuotInd = some ⟨1, vQuotIndType⟩ ∧
    envNat.constants vNameNat = some ⟨0, vNatDecl.indTypeExpr (vNatDecl.types[0]'(by decide))⟩ ∧
    envNat.constants vNameNatZero = some ⟨0, vNatDecl.ctorTypeExpr (vNatDecl.types[0]'(by decide))
      ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide))⟩ ∧
    envNat.constants vNameNatSucc = some ⟨0, vNatDecl.ctorTypeExpr (vNatDecl.types[0]'(by decide))
      ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))⟩ ∧
    envNat.constants vNameNat.mkRec = some ⟨1, vNatDecl.recTypeExpr 0
      (vNatDecl.types[0]'(by decide))⟩ := by
  have hLeQNat : envQuot.LE envNat := VInductDecl.le_addInduct vNatDecl_wf
  have hLeEqNat : envEq.LE envNat := VEnv.le_trans (VEnv.le_addQuot nv_quot_precond) hLeQNat
  have hEqLk := addInduct_const_lookup vEqDecl_wf
  have hNatLk := addInduct_const_lookup vNatDecl_wf
  have hneQM : vNameQuot ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "mk"
  have hneQL : vNameQuot ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift"
  have hneQI : vNameQuot ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "ind"
  have hneML : vNameQuotMk ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneMI : vNameQuotMk ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneLI : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  exact ⟨hLeEqNat.1 _ _ (hEqLk.1 0 (by decide)),
    hLeEqNat.1 _ _ (hEqLk.2.1 0 (by decide) 0 (by decide)),
    hLeEqNat.1 _ _ (hEqLk.2.2 0 (by decide)),
    hLeQNat.1 _ _ (by simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw,
      hneQM, hneQL, hneQI]),
    hLeQNat.1 _ _ (by simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw,
      hneML, hneMI]),
    hLeQNat.1 _ _ (by simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, hneLI]),
    hLeQNat.1 _ _ (by simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw]),
    hNatLk.1 0 (by decide),
    hNatLk.2.1 0 (by decide) 0 (by decide),
    hNatLk.2.1 0 (by decide) 1 (by decide),
    hNatLk.2.2 0 (by decide)⟩

theorem vEq_nat_recTypes_wt :
    vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide)) =
      .forallE (.sort (.param 1)) (.forallE (.bvar 0)
        (.forallE (.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
            [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
          (.forallE (.app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
              [.bvar 2, .bvar 1]))
            (.forallE (.bvar 3) (.forallE (VExpr.apps (.const vNameEq [.param 1])
                [.bvar 4, .bvar 3, .bvar 0])
              (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))))) ∧
    vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide)) =
      .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.forallE (.app (.bvar 0) (.const vNameNatZero []))
          (.forallE (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) ∧
    (vEqDecl.mkRecRule (vEqDecl.minorIdxOf 0 0)
      ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))).rhs =
      .lam (.sort (.param 1)) (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
            [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
              [.bvar 2, .bvar 1])) (.bvar 0)))) ∧
    (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 0)
      ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide))).rhs =
      .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.lam (.app (.bvar 0) (.const vNameNatZero []))
          (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))) (.bvar 1))) ∧
    (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 1)
      ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))).rhs =
      .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.lam (.app (.bvar 0) (.const vNameNatZero []))
          (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.lam (.const vNameNat [])
              (.app (.app (.bvar 1) (.bvar 0))
                (VExpr.apps (.const vNameNat.mkRec [.param 0])
                  [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [vEqDecl, vNatDecl, VInductDecl.recTypeExpr, VInductDecl.mkRecRule,
      VInductDecl.minorIdxOf, VInductDecl.elimLevel, VInductDecl.recUvars, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
      VInductDecl.hasIndOcc, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indNames, VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
      VInductDecl.numParams, VInductDecl.ihBase, VInductDecl.mkRecCall, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams,
      VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params, VLevel.shift, VLevel.inst]

theorem lkenvNatEqQuot_trEnvCastB_wt :
    TrEnvCastB (fun k => k ≤ 8) budNat8 budNat8 envNat (fun _ _ _ _ _ _ => False)
      lkenvNatEqQuot := by
  obtain ⟨hEq, hEqR, hEqRec, hQ, hQM, hQL, hQI, hN, hNZ, hNS, hNRec⟩ := envNat_consts_lookup_wt
  obtain ⟨hEqRecT, hNatRecT, _, _, _⟩ := vEq_nat_recTypes_wt
  have hnd1 : ∀ x : LkName, [x].Nodup := fun _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  have hneUV : lkStrName1 "u" ≠ lkStrName1 "v" := fun h =>
    VName.mkStr1_ne_of_ne (by decide : "u" ≠ "v") (congrArg lkNameToVName h)
  have hLvU0 : ∀ lps, lps.head? = some (lkStrName1 "u") →
      lkLevelsToVLevels lps [.param (lkStrName1 "u")] = some [.param 0] := fun lps h => by
    simp [lkLevelsToVLevels, lkLevel_param0_wt lps _ h]
  have hLvU1 : lkLevelsToVLevels [lkStrName1 "u1", lkStrName1 "u"] [.param (lkStrName1 "u")] =
      some [.param 1] := by
    simp [lkLevelsToVLevels, lkLevel_param1_wt ne_u1_u_wt]
  have hLvV1 : lkLevelsToVLevels [lkStrName1 "u", lkStrName1 "v"] [.param (lkStrName1 "v")] =
      some [.param 1] := by
    simp [lkLevelsToVLevels, lkLevel_param1_wt hneUV]
  refine ⟨nv_envNat_wfStd3CastB_wt, ?_, ?_, ?_⟩
  · intro nm ci hFind
    have hMem := lkenvNatEqQuot_mem_of_find hFind
    simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- Nat.rec
      refine ⟨_, hNRec, hnd1 _, rfl, ?_⟩; rw [hNatRecT]
      exact .forallE (.forallE (.const rfl) (.sort (lkLevel_param0_wt _ _ rfl)))
        (.forallE (.app (.bvar rfl) (.const rfl))
          (.forallE (.forallE (.const rfl) (.forallE (.app (.bvar rfl) (.bvar rfl))
              (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl)))))
            (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))))
    · -- Nat.succ
      exact ⟨_, hNS, List.nodup_nil, rfl, .forallE (.const rfl) (.const rfl)⟩
    · -- Nat.zero
      exact ⟨_, hNZ, List.nodup_nil, rfl, .const rfl⟩
    · -- Nat
      exact ⟨_, hN, List.nodup_nil, rfl, .sort rfl⟩
    · -- Quot.ind
      refine ⟨_, hQI, hnd1 _, rfl, ?_⟩
      exact .forallE (.sort (lkLevel_param0_wt _ _ rfl))
        (.forallE (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))
          (.forallE (.forallE (.app (.app (.const (hLvU0 _ rfl)) (.bvar rfl)) (.bvar rfl))
              (.sort rfl))
            (.forallE (.forallE (.bvar rfl) (.app (.bvar rfl)
                (.app (.app (.app (.const (hLvU0 _ rfl)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))))
              (.forallE (.app (.app (.const (hLvU0 _ rfl)) (.bvar rfl)) (.bvar rfl))
                (.app (.bvar rfl) (.bvar rfl))))))
    · -- Quot.lift
      refine ⟨_, hQL, List.nodup_cons.mpr ⟨by simp [hneUV], hnd1 _⟩, rfl, ?_⟩
      exact .forallE (.sort (lkLevel_param0_wt _ _ rfl))
        (.forallE (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))
          (.forallE (.sort (lkLevel_param1_wt hneUV))
            (.forallE (.forallE (.bvar rfl) (.bvar rfl))
              (.forallE (.forallE (.bvar rfl) (.forallE (.bvar rfl)
                  (.forallE (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl))
                    (.app (.app (.app (.const hLvV1) (.bvar rfl))
                      (.app (.bvar rfl) (.bvar rfl))) (.app (.bvar rfl) (.bvar rfl))))))
                (.forallE (.app (.app (.const (hLvU0 _ rfl)) (.bvar rfl)) (.bvar rfl))
                  (.bvar rfl))))))
    · -- Quot.mk
      refine ⟨_, hQM, hnd1 _, rfl, ?_⟩
      exact .forallE (.sort (lkLevel_param0_wt _ _ rfl))
        (.forallE (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))
          (.forallE (.bvar rfl)
            (.app (.app (.const (hLvU0 _ rfl)) (.bvar rfl)) (.bvar rfl))))
    · -- Quot
      refine ⟨_, hQ, hnd1 _, rfl, ?_⟩
      exact .forallE (.sort (lkLevel_param0_wt [lkStrName1 "u"] (lkStrName1 "u") rfl))
        (.forallE (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))
          (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx, LkConstInfo.toConstantVal])))
    · -- Eq.rec
      refine ⟨_, hEqRec, List.nodup_cons.mpr ⟨by simp [ne_u1_u_wt], hnd1 _⟩, rfl, ?_⟩
      rw [hEqRecT]
      exact .forallE (.sort (lkLevel_param1_wt ne_u1_u_wt))
        (.forallE (.bvar rfl)
          (.forallE (.forallE (.bvar rfl) (.forallE (.app (.app (.app (.const hLvU1) (.bvar rfl))
              (.bvar rfl)) (.bvar rfl)) (.sort (lkLevel_param0_wt _ _ rfl))))
            (.forallE (.app (.app (.bvar rfl) (.bvar rfl))
                (.app (.app (.const hLvU1) (.bvar rfl)) (.bvar rfl)))
              (.forallE (.bvar rfl) (.forallE (.app (.app (.app (.const hLvU1) (.bvar rfl))
                  (.bvar rfl)) (.bvar rfl)) (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl)))))))
    · -- Eq.refl
      refine ⟨_, hEqR, hnd1 _, rfl, ?_⟩
      exact .forallE (.sort (lkLevel_param0_wt _ _ rfl))
        (.forallE (.bvar rfl)
          (.app (.app (.app (.const (hLvU0 _ rfl)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
    · -- Eq
      refine ⟨_, hEq, hnd1 _, rfl, ?_⟩
      exact .forallE (.sort (lkLevel_param0_wt _ _ rfl))
        (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))
  · intro _
    have hLeQNat : envQuot.LE envNat := VInductDecl.le_addInduct vNatDecl_wf
    exact ⟨hQ, hQM, hQL, hQI, hLeQNat.2 _ (Or.inr List.mem_cons_self),
      hLeQNat.2 _ (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · intro nm dv hDef _
    unfold LkEnv.findDefn? at hDef
    cases hf : lkenvNatEqQuot.find? nm with
    | none => rw [hf] at hDef; cases hDef
    | some ci =>
      rw [hf] at hDef
      have hMem := lkenvNatEqQuot_mem_of_find hf
      simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hDef

theorem lkenvNatEqQuot_projArityOk_wt : ProjArityOk envNat lkenvNatEqQuot := by
  intro _ _ snN idxN _ _ _ _ iv _ _ _ hTrP hFind _ _
  obtain ⟨iv', _, cv, _, _, _, _, _, _, hFind', hCtors, hFindC, _, _, hIdxLt, _⟩ := hTrP
  rw [hFind] at hFind'; injection hFind' with hIvEq; injection hIvEq with hIv; subst hIv
  have hMem := lkenvNatEqQuot_mem_of_find hFind
  simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    LkConstInfo.inductInfo.injEq] at hMem
  rcases hMem with h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | ⟨rfl, rfl⟩
  all_goals try cases h.2
  · simp [obsNatIndVal] at hCtors
  · injection hCtors with hcNm; subst hcNm
    have hCMem := lkenvNatEqQuot_mem_of_find hFindC
    simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      LkConstInfo.ctorInfo.injEq] at hCMem
    rcases hCMem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨_, hCv⟩ | ⟨_, h⟩
    all_goals try cases h
    · exact False.elim (VName.mkStr2_ne_of_fst_ne (by decide) (congrArg lkNameToVName h))
    · exact False.elim (VName.mkStr2_ne_of_fst_ne (by decide) (congrArg lkNameToVName h))
    · rw [hCv] at hIdxLt; cases hIdxLt

private theorem lkName_beq_false_of_vname_ne {a b : LkName}
    (h : lkNameToVName a ≠ lkNameToVName b) : (a == b) = false := by
  cases hq : (a == b) with
  | false => rfl
  | true => exact False.elim (h (congrArg lkNameToVName (eq_of_beq hq)))

theorem lkenvNatEqQuot_recWf_gen_wt {InBound : Nat → Prop} {bud : VBudget}
    (hEqSync : IndBudSyncedFor InBound bud envNat vEqDecl)
    (hNatSync : IndBudSyncedFor InBound bud envNat vNatDecl) :
    LkEnvRecWf InBound bud envNat (fun _ _ _ _ _ _ => False) lkenvNatEqQuot := by
  obtain ⟨hEq, hEqR, hEqRec, _, _, _, _, hN, hNZ, hNS, hNRec⟩ := envNat_consts_lookup_wt
  obtain ⟨_, _, hEqRuleRhs, hNatRule0Rhs, hNatRule1Rhs⟩ := vEq_nat_recTypes_wt
  have hLeQNat : envQuot.LE envNat := VInductDecl.le_addInduct vNatDecl_wf
  have hLeEqNat : envEq.LE envNat := VEnv.le_trans (VEnv.le_addQuot nv_quot_precond) hLeQNat
  have hEqDefs : ∀ df ∈ vEqDecl.allDefEqs, envNat.defeqs df := fun df hdf =>
    hLeEqNat.2 _ ((addInduct_defeqs_iff vEqDecl VEnv.empty df).mpr (Or.inr hdf))
  have hNatDefs : ∀ df ∈ vNatDecl.allDefEqs, envNat.defeqs df := fun df hdf =>
    (addInduct_defeqs_iff vNatDecl envQuot df).mpr (Or.inr hdf)
  have hBne22 : ∀ a1 a2 b1 b2, (a1 ≠ b1 ∨ a2 ≠ b2) →
      (lkStrName2 a1 a2 == lkStrName2 b1 b2) = false := fun a1 a2 b1 b2 h =>
    lkName_beq_false_of_vname_ne (by
      rcases h with h | h
      · exact VName.mkStr2_ne_of_fst_ne h
      · exact VName.mkStr2_ne_of_snd_ne h)
  have hBne12 : ∀ a b1 b2, (lkStrName1 a == lkStrName2 b1 b2) = false := fun a b1 b2 =>
    lkName_beq_false_of_vname_ne (VName.mkStr1_ne_mkStr2 a b1 b2)
  have hFindEqR : lkenvNatEqQuot.find? (lkStrName2 "Eq" "refl") =
      some (.ctorInfo
        { toConstantVal :=
            { name := lkStrName2 "Eq" "refl", levelParams := [lkStrName1 "u"]
            , type := .forallE (lkStrName1 "x") (.sort (.param (lkStrName1 "u")))
                (.forallE (lkStrName1 "x") (.bvar 0)
                  (.app (.app (.app (.const (lkStrName1 "Eq") [.param (lkStrName1 "u")])
                    (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .default }
        , induct := lkStrName1 "Eq", cidx := 0, numParams := 2, numFields := 0, isUnsafe := false })
      := by
    simp only [LkEnv.find?, lkenvNatEqQuot, List.find?_cons,
      hBne22 "Nat" "rec" "Eq" "refl" (Or.inl (by decide)),
      hBne22 "Nat" "succ" "Eq" "refl" (Or.inl (by decide)),
      hBne22 "Nat" "zero" "Eq" "refl" (Or.inl (by decide)),
      hBne12 "Nat" "Eq" "refl",
      hBne22 "Quot" "ind" "Eq" "refl" (Or.inl (by decide)),
      hBne22 "Quot" "lift" "Eq" "refl" (Or.inl (by decide)),
      hBne22 "Quot" "mk" "Eq" "refl" (Or.inl (by decide)),
      hBne12 "Quot" "Eq" "refl",
      hBne22 "Eq" "rec" "Eq" "refl" (Or.inr (by decide)),
      beq_self_eq_true, Option.map_some]
  have hFindNZ : lkenvNatEqQuot.find? (lkStrName2 "Nat" "zero") =
      some (.ctorInfo
        { toConstantVal := { name := lkStrName2 "Nat" "zero", levelParams := []
                           , type := .const (lkStrName1 "Nat") [] }
        , induct := lkStrName1 "Nat", cidx := 0, numParams := 0, numFields := 0
        , isUnsafe := false }) := by
    simp only [LkEnv.find?, lkenvNatEqQuot, List.find?_cons,
      hBne22 "Nat" "rec" "Nat" "zero" (Or.inr (by decide)),
      hBne22 "Nat" "succ" "Nat" "zero" (Or.inr (by decide)),
      beq_self_eq_true, Option.map_some]
  have hFindNS : lkenvNatEqQuot.find? (lkStrName2 "Nat" "succ") =
      some (.ctorInfo
        { toConstantVal := { name := lkStrName2 "Nat" "succ", levelParams := []
                           , type := .forallE (lkStrName1 "x") (.const (lkStrName1 "Nat") [])
                               (.const (lkStrName1 "Nat") []) .default }
        , induct := lkStrName1 "Nat", cidx := 1, numParams := 0, numFields := 1
        , isUnsafe := false }) := by
    simp only [LkEnv.find?, lkenvNatEqQuot, List.find?_cons,
      hBne22 "Nat" "rec" "Nat" "succ" (Or.inr (by decide)),
      beq_self_eq_true, Option.map_some]
  have hLvU0 : lkLevelsToVLevels [lkStrName1 "u"] [.param (lkStrName1 "u")] = some [.param 0] := by
    simp [lkLevelsToVLevels, lkLevel_param0_wt [lkStrName1 "u"] (lkStrName1 "u") rfl]
  have hLvU1 : lkLevelsToVLevels [lkStrName1 "u1", lkStrName1 "u"] [.param (lkStrName1 "u")] =
      some [.param 1] := by
    simp [lkLevelsToVLevels, lkLevel_param1_wt ne_u1_u_wt]
  refine
    { rec_idx_lt := fun {recNm rv} hFind => by
        have hM := lkenvNatEqQuot_mem_of_find hFind
        simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          LkConstInfo.recInfo.injEq] at hM
        rcases hM with ⟨_, rfl⟩ | h | h | h | h | h | h | h | ⟨_, rfl⟩ | h | h
        all_goals try cases h.2
        all_goals decide
    , rec_lparams_len_lt := fun {recNm rv} hFind => by
        have hM := lkenvNatEqQuot_mem_of_find hFind
        simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          LkConstInfo.recInfo.injEq] at hM
        rcases hM with ⟨_, rfl⟩ | h | h | h | h | h | h | h | ⟨_, rfl⟩ | h | h
        all_goals try cases h.2
        all_goals decide
    , rec_rule_rhs_reduced := fun {recNm rv rule} hFind hR => by
        have hM := lkenvNatEqQuot_mem_of_find hFind
        simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          LkConstInfo.recInfo.injEq] at hM
        rcases hM with ⟨_, rfl⟩ | h | h | h | h | h | h | h | ⟨_, rfl⟩ | h | h
        all_goals try cases h.2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
          rcases hR with rfl | rfl <;> simp [lkExprLevelsReduced, LkLevel.IsReduced]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR; subst hR
          simp [lkExprLevelsReduced, LkLevel.IsReduced]
    , rec_rule_rhs_noProjNoLet := fun {recNm rv rule} hFind hR => by
        have hM := lkenvNatEqQuot_mem_of_find hFind
        simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          LkConstInfo.recInfo.injEq] at hM
        rcases hM with ⟨_, rfl⟩ | h | h | h | h | h | h | h | ⟨_, rfl⟩ | h | h
        all_goals try cases h.2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
          rcases hR with rfl | rfl <;> simp [lkExprNoProjNoLet]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR; subst hR
          simp [lkExprNoProjNoLet]
    , ctor_nfields_lt := fun {ctorNm cv} hFind => by
        have hM := lkenvNatEqQuot_mem_of_find hFind
        simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          LkConstInfo.ctorInfo.injEq] at hM
        rcases hM with h | ⟨_, rfl⟩ | ⟨_, rfl⟩ | h | h | h | h | h | h | ⟨_, rfl⟩ | h
        all_goals try cases h.2
        all_goals decide
    , induct_corr := fun {indNm iv} hFind => by
        have hM := lkenvNatEqQuot_mem_of_find hFind
        simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          LkConstInfo.inductInfo.injEq] at hM
        rcases hM with h | h | h | ⟨rfl, rfl⟩ | h | h | h | h | h | h | ⟨rfl, rfl⟩
        all_goals try cases h.2
        · refine ⟨vNatDecl, 0, by decide, rfl, rfl, rfl, rfl,
            by simp [obsNatIndVal, vNatDecl, VInductDecl.isRec, VInductDecl.hasIndOcc,
              VExpr.hasConst, VInductDecl.indNames],
            rfl, (fun h => by cases h), ⟨envQuot, hLeQNat, vNatDecl_wf⟩, hNatDefs, hN, hNRec,
            hNatSync, fun ci hci _ => ?_⟩
          match ci, hci with
          | 0, _ => exact ⟨_, hFindNZ, rfl, rfl, rfl, rfl, hNZ⟩
          | 1, _ => exact ⟨_, hFindNS, rfl, rfl, rfl, rfl, hNS⟩
        · refine ⟨vEqDecl, 0, by decide, rfl, rfl, rfl, rfl,
            by simp [vEqDecl, VInductDecl.isRec],
            rfl, (fun h => by cases h),
            ⟨VEnv.empty, ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩, vEqDecl_wf⟩,
            hEqDefs, hEq, hEqRec, hEqSync, fun ci hci _ => ?_⟩
          match ci, hci with
          | 0, _ => exact ⟨_, hFindEqR, rfl, rfl, rfl, rfl, hEqR⟩
    , ctor_in_induct := fun {mkNm cv iv} hC hI => by
        have hMC := lkenvNatEqQuot_mem_of_find hC
        have hMI := lkenvNatEqQuot_mem_of_find hI
        simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          LkConstInfo.ctorInfo.injEq] at hMC
        simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          LkConstInfo.inductInfo.injEq] at hMI
        rcases hMC with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h
        all_goals try cases h.2
        all_goals
          rcases hMI with h2 | h2 | h2 | ⟨hNm, rfl⟩ | h2 | h2 | h2 | h2 | h2 | h2 | ⟨hNm, rfl⟩
          all_goals try cases h2.2
          all_goals first
            | (simp [obsNatIndVal]; done)
            | exact False.elim (VName.mkStr1_ne_of_ne (by decide) (congrArg lkNameToVName hNm))
            | exact False.elim
                (VName.mkStr1_ne_of_ne (by decide) (congrArg lkNameToVName hNm.symm))
    , rec_corr := fun {recNm rv} hFind => by
        have hM := lkenvNatEqQuot_mem_of_find hFind
        simp only [lkenvNatEqQuot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          LkConstInfo.recInfo.injEq] at hM
        rcases hM with ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | ⟨rfl, rfl⟩ | h | h
        all_goals try cases h.2
        · refine ⟨vNatDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            ⟨envQuot, hLeQNat, vNatDecl_wf⟩, hNatDefs, hN, hNRec, hNatSync, fun rule hR => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
          rcases hR with rfl | rfl
          · refine ⟨0, by decide, _, rfl, rfl, hNZ, ?_, fun _ _ _ _ _ _ _ hT => hT⟩
            rw [hNatRule0Rhs]
            exact .lam (.forallE (.const rfl) (.sort (lkLevel_param0_wt _ _ rfl)))
              (.lam (.app (.bvar rfl) (.const rfl))
                (.lam (.forallE (.const rfl) (.forallE (.app (.bvar rfl) (.bvar rfl))
                    (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl))))) (.bvar rfl)))
          · refine ⟨1, by decide, _, rfl, rfl, hNS, ?_, fun _ _ _ _ _ _ _ hT => hT⟩
            rw [hNatRule1Rhs]
            exact .lam (.forallE (.const rfl) (.sort (lkLevel_param0_wt _ _ rfl)))
              (.lam (.app (.bvar rfl) (.const rfl))
                (.lam (.forallE (.const rfl) (.forallE (.app (.bvar rfl) (.bvar rfl))
                    (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl)))))
                  (.lam (.const rfl) (.app (.app (.bvar rfl) (.bvar rfl))
                    (.app (.app (.app (.app (.const hLvU0) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
                      (.bvar rfl))))))
        · refine ⟨vEqDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            ⟨VEnv.empty, ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩, vEqDecl_wf⟩,
            hEqDefs, hEq, hEqRec, hEqSync, fun rule hR => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hR; subst hR
          refine ⟨0, by decide, _, rfl, rfl, hEqR, ?_, fun _ _ _ _ _ _ _ hT => hT⟩
          rw [hEqRuleRhs]
          exact .lam (.sort (lkLevel_param1_wt ne_u1_u_wt))
            (.lam (.bvar rfl)
              (.lam (.forallE (.bvar rfl) (.forallE (.app (.app (.app (.const hLvU1) (.bvar rfl))
                  (.bvar rfl)) (.bvar rfl)) (.sort (lkLevel_param0_wt _ _ rfl))))
                (.lam (.app (.app (.bvar rfl) (.bvar rfl))
                    (.app (.app (.const hLvU1) (.bvar rfl)) (.bvar rfl))) (.bvar rfl)))) }

theorem addInduct_const_none_wt {env : Spec.VEnv} {decl : VInductDecl} {k : VName}
    (h0 : env.constants k = none)
    (h1 : ∀ it ∈ decl.types, k ≠ it.name)
    (h2 : ∀ it ∈ decl.types, ∀ c ∈ it.ctors, k ≠ c.name)
    (h3 : ∀ it ∈ decl.types, k ≠ it.name.mkRec) :
    (decl.addInduct env).constants k = none := by
  have hRaw : ∀ {e : Spec.VEnv} {c : VName} {ci : VConstant}, k ≠ c → e.constants k = none →
      (e.addConstRaw c ci).constants k = none := fun hne h => by
    simp [VEnv.addConstRaw, hne, h]
  have ha : (decl.addIndTypes env).constants k = none := by
    unfold VInductDecl.addIndTypes; generalize decl.types = ts at h1 ⊢
    induction ts generalizing env with
    | nil => exact h0
    | cons it rest ih =>
      simp only [List.foldl_cons]
      exact ih (hRaw (h1 it List.mem_cons_self) h0)
        (fun x hx => h1 x (List.mem_cons_of_mem it hx))
  have hb : (decl.addCtors (decl.addIndTypes env)).constants k = none := by
    unfold VInductDecl.addCtors; generalize decl.types = ts at h2 ⊢
    generalize decl.addIndTypes env = e at ha ⊢
    induction ts generalizing e with
    | nil => exact ha
    | cons it rest ih =>
      simp only [List.foldl_cons]
      have hct := h2 it List.mem_cons_self
      have ha' : (it.ctors.foldl
          (fun acc' c => acc'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩)
          e).constants k = none := by
        generalize it.ctors = cs at hct ⊢
        induction cs generalizing e with
        | nil => exact ha
        | cons c cs' ihc =>
          simp only [List.foldl_cons]
          exact ihc (e.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩)
            (hRaw (hct c List.mem_cons_self) ha) (fun x hx => hct x (List.mem_cons_of_mem c hx))
      exact ih (fun x hx => h2 x (List.mem_cons_of_mem it hx))
        (it.ctors.foldl
          (fun acc' c => acc'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) e) ha'
  unfold VInductDecl.addInduct VEnv.addDefEqList VInductDecl.addRecs
  dsimp only
  suffices ∀ (d : Nat) (acc : Spec.VEnv) (ts : List VInductType),
      acc.constants k = none → (∀ it ∈ ts, k ≠ it.name.mkRec) →
      (VInductDecl.addRecs.go decl d acc ts).constants k = none from this 0 _ decl.types hb h3
  intro d acc ts
  induction ts generalizing d acc with
  | nil => intro ha' _; exact ha'
  | cons it rest ih =>
    intro ha' hf
    exact ih (d + 1) _ (hRaw (hf it List.mem_cons_self) ha')
      (fun x hx => hf x (List.mem_cons_of_mem it hx))

theorem envNat_natOp_none_wt {s : String}
    (hs : s ≠ "zero" ∧ s ≠ "succ" ∧ s ≠ "rec") :
    envNat.constants (VName.mkStr2 "Nat" s) = none := by
  have hNotEq : envEq.constants (VName.mkStr2 "Nat" s) = none :=
    addInduct_const_none_wt rfl
      (fun it hit => by
        simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact VName.mkStr2_ne_mkStr1 "Nat" s "Eq")
      (fun it hit c hc => by
        simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        exact VName.mkStr2_ne_of_fst_ne (by decide))
      (fun it hit => by
        simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact VName.mkStr2_ne_of_fst_ne (by decide))
  have hNotQ : envQuot.constants (VName.mkStr2 "Nat" s) = none := by
    have h1 : VName.mkStr2 "Nat" s ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Nat" s "Quot"
    have h2 : VName.mkStr2 "Nat" s ≠ vNameQuotMk := VName.mkStr2_ne_of_fst_ne (by decide)
    have h3 : VName.mkStr2 "Nat" s ≠ vNameQuotLift := VName.mkStr2_ne_of_fst_ne (by decide)
    have h4 : VName.mkStr2 "Nat" s ≠ vNameQuotInd := VName.mkStr2_ne_of_fst_ne (by decide)
    simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4, hNotEq]
  exact addInduct_const_none_wt hNotQ
    (fun it hit => by
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact VName.mkStr2_ne_mkStr1 "Nat" s "Nat")
    (fun it hit c hc => by
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact VName.mkStr2_ne_of_snd_ne hs.1
      · exact VName.mkStr2_ne_of_snd_ne hs.2.1)
    (fun it hit => by
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact VName.mkStr2_ne_of_snd_ne hs.2.2)

private theorem envNat_natOpsEnvSound_wt :
    NatOpsEnvSoundCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) := by
  refine ⟨fun {op fnm} _ _ hM hNe _ => ?_, fun {op fnm} _ _ hM hNe _ => ?_⟩
  · rcases hM with (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact False.elim (hNe (envNat_natOp_none_wt ⟨by decide, by decide, by decide⟩))
  · rcases hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact False.elim (hNe (envNat_natOp_none_wt ⟨by decide, by decide, by decide⟩))

/-- **Zero-Hypothesis Non-Empty `Nat + Eq + Quot` Full Pure-CIC Witness at `Sort 0..8`
(`nv_natEqQuot_env_stack_zero_hyp`):**
On concrete 11-constant `Cert.envNat` + `lkenvNatEqQuot` (`quotInit = true`, `Sort 0..8`, `budNat8`,
**0** `OmegaInaccessible`, **0** vacuous `False → ...` conjuncts!) jointly inhabits:
- `TrEnvCastB`, `TcCastMeta`, `BudQuotSynced`, `BudEtaSynced`, `ProjArityOk`, `LkEnvRecWf`,
  `NatOpsEnvSoundCastB`,
- ALL **9** non-spine fields of `WhnfRecCicRulesCastB` directly and unconditionally (`natOps`,
  `rec_idx_lt`, `rec_lparams_len_lt`, `rec_us_len_eq`, `rec_rule_rhs_reduced`, `rec_rule_rhs_lc`,
  `rec_rule_rhs_noProj`, `rec_k_target`, `ind_has_eta` — **0** `WhnfRecSpineMetaCastB`!),
- plus live `IsDefEqCastB` typings (`1 : Nat`, `Eq.refl Nat 0 : Eq Nat 0 0`)!

(For the non-vacuous `DefEqsLamInvCastB` + `16/16` `WhnfRecCicRulesCastB` bridge overcoming the
`Sort 8` `Nat.rec.{8}` ceiling, see `nv_natEqQuot_headroom7_lamInv_zero_hyp` and
`nv_natEqQuot_unbounded_whnfRec_bridge_zero_hyp` in `UnivMetaWhnfRecWitnessPrelude`!) -/
theorem nv_natEqQuot_env_stack_zero_hyp :
    TrEnvCastB (fun k => k ≤ 8) budNat8 budNat8 envNat (fun _ _ _ _ _ _ => False) lkenvNatEqQuot ∧
    TcCastMeta (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) lkenvNatEqQuot ∧
    BudQuotSynced budNat8 envNat ∧
    BudEtaSynced budNat8 envNat ∧
    ProjArityOk envNat lkenvNatEqQuot ∧
    LkEnvRecWf (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) lkenvNatEqQuot ∧
    NatOpsEnvSoundCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) ∧
    (∀ v, NatOpsDefEqSoundCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) v) ∧
    (∀ {recNm : LkName} {rv : LkRecursorVal}, lkenvNatEqQuot.find? recNm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1) ∧
    (∀ {recNm : LkName} {rv : LkRecursorVal}, lkenvNatEqQuot.find? recNm = some (.recInfo rv) →
      rv.toConstantVal.levelParams.length < 2 ^ 64) ∧
    (∀ {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {recUs : List LkLevel} {recUs' : List VLevel} {T : VExpr},
      lkenvNatEqQuot.find? recNm = some (.recInfo rv) →
      lkLevelsToVLevels lps recUs = some recUs' →
      HasTypeCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx (.const (lkNameToVName recNm) recUs') T →
      recUs.length = rv.toConstantVal.levelParams.length) ∧
    (∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenvNatEqQuot.find? recNm = some (.recInfo rv) → rule ∈ rv.rules →
      lkExprLevelsReduced rule.rhs ∧ lkExprLC rule.rhs ∧ lkExprNoProj rule.rhs) ∧
    (∀ {recNm : LkName} {rv : LkRecursorVal} {iv : LkInductiveVal},
      lkenvNatEqQuot.find? recNm = some (.recInfo rv) →
      lkenvNatEqQuot.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) =
        some (.inductInfo iv) →
      rv.k = true →
      rv.numParams = iv.numParams ∧
      ∃ (decl : VInductDecl) (df : VDefEq), decl.numParams = iv.numParams ∧
        (∀ d ∈ decl.allDefEqs, envNat.defeqs d) ∧ decl.kDefEq? = some df) ∧
    (∀ {indNm : LkName} {iv : LkInductiveVal},
      lkenvNatEqQuot.find? indNm = some (.inductInfo iv) → iv.hasEta = true →
      ∃ (decl : VInductDecl) (df : VDefEq),
        (∀ d ∈ decl.allDefEqs, envNat.defeqs d) ∧ decl.structEtaDefEq? = some df) ∧
    HasTypeCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (trNatLit 1) (.const vNameNat []) ∧
    HasTypeCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEqRefl [.succ .zero]) [.const vNameNat [], trNatLit 0])
      (VExpr.apps (.const vNameEq [.succ .zero]) [.const vNameNat [], trNatLit 0, trNatLit 0]) := by
  have lkenvNatEqQuot_recWf_wt :
      LkEnvRecWf (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) lkenvNatEqQuot :=
    lkenvNatEqQuot_recWf_gen_wt envNat_synced_wt.2.1 envNat_synced_wt.2.2.1
  have hTcM : TcCastMeta (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False)
      lkenvNatEqQuot :=
    ⟨inBoundWf_le8, tcEnvMetaCastB_of_wfStd3CastB_exact nv_envNat_wfStd3CastB_wt
      envNat_defeqs_inv_wt.1 envNat_defeqs_inv_wt.2.1 envNat_defeqs_inv_wt.2.2.1,
      (fun h => nomatch h), (fun h => isDefEqCastB_sort_inv envNat_defeqs_inv_wt.2.2.2 h)⟩
  obtain ⟨hEq, hEqR, _, _, _, _, _, hN, hNZ, hNS, _⟩ := envNat_consts_lookup_wt
  have hOkN : budNat8.okConst vNameNat [] := by
    simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]
  have hOkZ : budNat8.okConst vNameNatZero [] := by
    simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]
  have hOkS : budNat8.okConst vNameNatSucc [] := by
    simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]
  have hOkEqR : budNat8.okConst vNameEqRefl [1] := by
    have h1 : vNatDecl.indNames.contains vNameEqRefl = false := by
      have hne : vNameEqRefl ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Eq" "refl" "Nat"
      simp [VInductDecl.indNames, vNatDecl, hne]
    have h2 : (vNatDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
        vNameEqRefl = false := by
      have hne1 : vNameEqRefl ≠ vNameNatZero := VName.mkStr2_ne_of_fst_ne (by decide)
      have hne2 : vNameEqRefl ≠ vNameNatSucc := VName.mkStr2_ne_of_fst_ne (by decide)
      simp [vNatDecl, hne1, hne2]
    have h3 : (vNatDecl.types.map fun it => it.name.mkRec).contains vNameEqRefl = false := by
      have hne : vNameEqRefl ≠ vNameNat.mkRec := VName.mkStr2_ne_of_fst_ne (by decide)
      simp [vNatDecl, hne]
    dsimp only [budNat8, addInductBudget]; rw [h1, h2, h3]
    have hne1 : vNameEqRefl ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Eq" "refl" "Quot"
    have hne2 : vNameEqRefl ≠ vNameQuotMk := VName.mkStr2_ne_of_fst_ne (by decide)
    have hne3 : vNameEqRefl ≠ vNameQuotInd := VName.mkStr2_ne_of_fst_ne (by decide)
    have hne4 : vNameEqRefl ≠ vNameQuotLift := VName.mkStr2_ne_of_fst_ne (by decide)
    simp [budQuot8, hne1, hne2, hne3, hne4, budEq8, addInductBudget, VInductDecl.indNames,
      vEqDecl, okLe6]
  have hNT : HasTypeCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
      [] (.const vNameNat []) (.sort (.succ .zero)) :=
    .constDF hN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkN
  have hZT : HasTypeCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
      [] (trNatLit 0) (.const vNameNat []) :=
    .constDF hNZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkZ
  have hST : HasTypeCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
      [] (.const vNameNatSucc []) (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    .constDF hNS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkS
  have hEqRT : HasTypeCastB (fun k => k ≤ 8) budNat8 envNat (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] (.const vNameEqRefl [.succ .zero])
      ((vEqDecl.ctorTypeExpr (vEqDecl.types[0]'(by decide))
        ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))).instL [.succ .zero]) :=
    .constDF hEqR rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (VLevel.listEquiv_refl _) hOkEqR
  refine ⟨lkenvNatEqQuot_trEnvCastB_wt, hTcM, envNat_synced_wt.1, envNat_synced_wt.2.2.2,
    lkenvNatEqQuot_projArityOk_wt, lkenvNatEqQuot_recWf_wt, envNat_natOpsEnvSound_wt,
    fun v => natOpsDefEqSoundCastB_of_envSound nv_envNat_wfStd3CastB_wt.closed
      envNat_defeqs_inv_wt.2.1 envNat_defeqs_inv_wt.2.2.1 (fun h => nomatch h)
      envNat_natOpsEnvSound_wt,
    lkenvNatEqQuot_recWf_wt.rec_idx_lt,
    lkenvNatEqQuot_recWf_wt.rec_lparams_len_lt,
    fun {_ _ _ _ _ _ _ _} hF hL hT =>
      rec_us_len_eq_of_trEnvCastB lkenvNatEqQuot_trEnvCastB_wt envNat_defeqs_inv_wt.2.2.1 hF hL hT,
    fun hF hR => ⟨lkenvNatEqQuot_recWf_wt.rec_rule_rhs_reduced hF hR,
      rec_rule_rhs_lc_of_recWf lkenvNatEqQuot_recWf_wt hF hR,
      lkExprNoProj_of_noProjNoLet (lkenvNatEqQuot_recWf_wt.rec_rule_rhs_noProjNoLet hF hR)⟩,
    rec_k_target_of_recWf nv_envNat_wfStd3CastB_wt lkenvNatEqQuot_recWf_wt,
    ind_has_eta_of_recWf lkenvNatEqQuot_recWf_wt,
    .appDF hST hZT, .appDF (.appDF hEqRT hNT) hZT⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 nv_piDomTransfer_on_illformed_bvar_zero_hyp
#assert_std3 nv_betaSafe_bundle_zero_hyp
#assert_std3 lkenvNatEqQuot
#assert_std3 vEq_vNat_allDefEqs_wt
#assert_std3 envNat_defeqs_all_lams_wt
#assert_std3 stripLamsWt
#assert_std3 lamDepthWt
#assert_std3 envNat_no_structEta_wt
#assert_std3 envNat_kLink_wt
#assert_std3 envNat_consts_lookup_wt
#assert_std3 vEq_nat_recTypes_wt
#assert_std3 lkenvNatEqQuot_trEnvCastB_wt
#assert_std3 lkenvNatEqQuot_projArityOk_wt
#assert_std3 lkenvNatEqQuot_recWf_gen_wt
#assert_std3 addInduct_const_none_wt
#assert_std3 envNat_natOp_none_wt
#assert_std3 nv_natEqQuot_env_stack_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitness
