/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynKissat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinFullLink
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
public import LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Live Kissat HIT → CIC Bridge (`SingleFile/UnivV2LiveKissatToCicBase`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Constructively discharges MR 215's `hToCic` bridge (`V2KissatLiveNb5Hit → V2MvKissatCicHitB8`)
with **ZERO semantic hit-bridge hypotheses**:

1. **`v2KissatLitNbCodec`**: concrete `NativeBinSyntaxCodec` whose `lkV2Nb5TriggerExpr` matches
   `V2KissatLiveNb5Hit`'s recognized 5-arg `LkExpr` trigger definitionally!
2. **`trEnvCastB_kwPinSpecs_env_facts`**: derives the `11` required pinned `env.constants` types
   (`Nat`..`evalNativeBinRc`) AND the `2` required pinned `env.defeqs` (`vUInt64DfW`,
   `vEvalBinDf stubRet`) from the 12-pin `kwPinSpecs workCap stubRet` unconditionally via
   `TrEnvCastB` + `lkSfEnvPassesPins lkenv (kwPinSpecs workCap stubRet)`.
3. **`V2KissatPinnedEnvRecsOk`** & **`v2KissatPinnedEnvRecsOk_of_trEnvCastB_recs`**: pure `def`
   bundling the exact structural non-semantic env invariants needed on top of `TrEnvCastB` +
   12-pin match (`StdStringPreludeOk` + `VEnvHasNatRec1` + `VEnvHasByteArrayRec1` +
   `VEnvHasNativeBinWpRec0` + `bud.okDefEq (vEvalBinDf 20) []`).
4. **Unconditional `V2KissatLiveNb5Hit → V2MvKissatCicHitB8` Dischargers:**
   - **`v2KissatToCic_of_trEnvCastB_pins`** (arbitrary `(lps, v, Δ)` + proof-term typing),
   - **`v2KissatToCic_of_trEnvCastB_pins_constFastpath`** (**ZERO** proof-term typing hyp for
     ANY constant proof accepted by `lk_env_const_proof_fastpath`!),
   - **`v2KissatToCic_of_trEnvCastB_pins_ctorProof`** (**ZERO** proof-term typing hyp and **ZERO**
     `b0`/`b1`/`workCap`/`rc` assumptions! Derives `b0 = kissatUnsatBA ∧ b1 = kissatFuelBA ∧
     workCap = 8192` + `HasTypeCastB` purely from `HasTypeCastB ... e' Aty` via
     `semHasType_apps_peel_foralls` + `nativeBinWp_indices_unique_of_envModel` +
     `IsDefEqCastB.constDF`!).
5. **Candid Obstruction Certificate (`obstruct_liveNb5Hit_untyped_not_mvKissatCic`):**
   proves that on an unconstrained untyped `eE` (`b0 := satBA`, `proofExpr := .lit (.natVal 0)`),
   `V2KissatLiveNb5Hit` can hold while `V2MvKissatCicHitB8` is provably `False` — mathematically
   justifying why `eE` must be the well-typed input expression from `denVOfHC` + `HasTypeCastB`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicBase

open LeanQbe.T hiding VEnv
open LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Core.ProofsTwoZone Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv
open Accel.Qbe3WpKernelSound Accel.Qbe3WpKernelWitness
open KissatWitness NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp
open UnivKissat10ModeVStepsAccel
open UnivModeVTotalSafeGates (lkDataIsGround_lit lkDataIsGround_app)
open UnivModeVRootedCbSafeKissat (bvSolve_universal_qbe3WpSingleton)
open UnivNativeBinSlabIndepBitblast (bvSolve_universal_alignedSlabIndep)
open UnivTcFullCicBase (WFStd3CastB trExprCohSub_of_noProj wfStd3CastB_model_exists_cast)
open UnivTcFullCicCastEnv (TrEnvCastB wfStd3CastB_to_cum)
open UnivTcCicEnvWpBase (trExprS_of_eqv)
open UnivMetaIndPreserveWitness (vNameUInt64W vUInt64DfW)
open UnivMetaCicCore (StdStringPreludeOk str_lit_ty_of_stdString)
open UnivKissatGEnvEnv
open UnivKissatGEnvTrEnv (wpIndTyK)
open UnivV2AccelSoundBase
open UnivV2PinRoDecode (LkEnvPinsMatch)
open UnivV2PinDynSem
open UnivV2PinDynKissat
open UnivV2KissatSoundCb (V2KissatLiveNb5Hit)

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatToCicBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: `encodeBytesU8`, `HasTypeCastB` Weakening, & `TrExprS` Inversions -/

private theorem ktc_encodeBytesU8_eq (bs : List UInt8) :
    encodeBytesU8 bs = encodeBytes bs := by
  simp only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native]

private theorem ktc_trExprS_const0_inv {env : Spec.VEnv} {lkenv : LkEnv}
    {nm : LkName} {e' : VExpr}
    (h : TrExprS env lkenv [] .empty (.const nm []) e') :
    e' = .const (lkNameToVName nm) [] := by
  cases h with | const hus => cases hus; rfl

private theorem ktc_trExprS_sort1_inv {env : Spec.VEnv} {lkenv : LkEnv} {e' : VExpr}
    (h : TrExprS env lkenv [] .empty (.sort (.succ .zero)) e') :
    e' = .sort (.succ .zero) := by
  cases h with | sort hu => cases hu; rfl

private theorem ktc_trExprS_arr_const_inv {env : Spec.VEnv} {lkenv : LkEnv}
    {nm aNm bNm : LkName} {bi : LkBinderInfo} {e' : VExpr}
    (h : TrExprS env lkenv [] .empty (.forallE nm (.const aNm []) (.const bNm []) bi) e') :
    e' = .forallE (.const (lkNameToVName aNm) []) (.const (lkNameToVName bNm) []) := by
  rcases h with _ | _ | _ | _ | _ | _ | ⟨ha, hb⟩ | _ | _ | _ | _
  rcases ha with _ | _ | _ | ⟨hua⟩ | _ | _ | _ | _ | _ | _ | _
  cases hua
  rcases hb with _ | _ | _ | ⟨hub⟩ | _ | _ | _ | _ | _ | _ | _
  cases hub
  rfl

private theorem ktc_trExprS_wpIndTy_inv {env : Spec.VEnv} {lkenv : LkEnv} {e' : VExpr}
    (h : TrExprS env lkenv [] .empty
      (.forallE (lkStrName1 "sym") (.const (lkStrName1 "String") [])
        (.forallE (lkStrName1 "b0") (.const (lkStrName1 "ByteArray") [])
          (.forallE (lkStrName1 "b1") (.const (lkStrName1 "ByteArray") [])
            (.forallE (lkStrName1 "w") (.const (lkStrName1 "UInt64") []) (.sort .zero)
              .default) .default) .default) .default) e') :
    e' = wpIndTyK := by
  cases h with
  | forallE hS h1 =>
    cases hS with | const hu0 =>
      cases hu0
      cases h1 with | forallE hB0 h2 =>
        cases hB0 with | const hu1 =>
          cases hu1
          cases h2 with | forallE hB1 h3 =>
            cases hB1 with | const hu2 =>
              cases hu2
              cases h3 with | forallE hU h4 =>
                cases hU with | const hu3 =>
                  cases hu3
                  cases h4 with | sort hu4 => cases hu4; rfl

private theorem ktc_trExprS_wpCtorTy_inv {env : Spec.VEnv} {lkenv : LkEnv}
    {workCap : Nat} {e' : VExpr}
    (h : TrExprS env lkenv [] .empty (kwPinWpCtorType workCap) e') :
    e' = VExpr.apps (.const vNameNativeBinWp [])
      [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
       vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit workCap] := by
  unfold kwPinWpCtorType at h
  cases h with | app h3 hW =>
    cases hW with | lit =>
      cases h3 with | app h2 hB1 =>
        cases hB1 with | app hB1c hB1n =>
          cases hB1c with | const hu1 =>
            cases hu1
            cases hB1n with | lit =>
              cases h2 with | app h1 hB0 =>
                cases hB0 with | app hB0c hB0n =>
                  cases hB0c with | const hu0 =>
                    cases hu0
                    cases hB0n with | lit =>
                      cases h1 with | app h0 hSym =>
                        cases h0 with | const huW =>
                          cases huW
                          cases hSym with | lit => rfl

private theorem ktc_trExprS_evalBinTy_inv {env : Spec.VEnv} {lkenv : LkEnv} {e' : VExpr}
    (h : TrExprS env lkenv [] .empty kwPinEvalNbType e') :
    e' = vEvalBinTy := by
  unfold kwPinEvalNbType at h
  cases h with | forallE hS h1 =>
    cases hS with | const hu0 =>
      cases hu0
      cases h1 with | forallE hB0 h2 =>
        cases hB0 with | const hu1 =>
          cases hu1
          cases h2 with | forallE hB1 h3 =>
            cases hB1 with | const hu2 =>
              cases hu2
              cases h3 with | forallE hU h4 =>
                cases hU with | const hu3 =>
                  cases hu3
                  cases h4 with | forallE hW hR =>
                    cases hR with | const huR =>
                      cases huR
                      cases hW with | app hW1 hW0 =>
                        cases hW0 with | bvar hb0 =>
                          simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb0
                          subst hb0
                          cases hW1 with | app hW2 hWb1 =>
                            cases hWb1 with | bvar hb1 =>
                              simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb1
                              subst hb1
                              cases hW2 with | app hW3 hWb2 =>
                                cases hWb2 with | bvar hb2 =>
                                  simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb2
                                  subst hb2
                                  cases hW3 with | app hWh hWb3 =>
                                    cases hWb3 with | bvar hb3 =>
                                      simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb3
                                      subst hb3
                                      cases hWh with | const hu4 => cases hu4; rfl

private theorem ktc_trExprS_evalBinVal_inv {env : Spec.VEnv} {lkenv : LkEnv}
    {stubRet : Nat} {e' : VExpr}
    (h : TrExprS env lkenv [] .empty (kwPinEvalNbVal stubRet) e') :
    e' = vEvalBinVal stubRet := by
  unfold kwPinEvalNbVal at h
  cases h with | lam hS h1 =>
    cases hS with | const hu0 =>
      cases hu0
      cases h1 with | lam hB0 h2 =>
        cases hB0 with | const hu1 =>
          cases hu1
          cases h2 with | lam hB1 h3 =>
            cases hB1 with | const hu2 =>
              cases hu2
              cases h3 with | lam hU h4 =>
                cases hU with | const hu3 =>
                  cases hu3
                  cases h4 with | lam hW hR =>
                    cases hR with | lit =>
                      cases hW with | app hW1 hW0 =>
                        cases hW0 with | bvar hb0 =>
                          simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb0
                          subst hb0
                          cases hW1 with | app hW2 hWb1 =>
                            cases hWb1 with | bvar hb1 =>
                              simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb1
                              subst hb1
                              cases hW2 with | app hW3 hWb2 =>
                                cases hWb2 with | bvar hb2 =>
                                  simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb2
                                  subst hb2
                                  cases hW3 with | app hWh hWb3 =>
                                    cases hWb3 with | bvar hb3 =>
                                      simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb3
                                      subst hb3
                                      cases hWh with | const hu4 => cases hu4; rfl

private theorem ktc_wfStd3CastB_curIdx_lt {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf := by
  induction hwf with
  | empty _ _ => intro _ _ _ _ _ _ h; exact False.elim h
  | @decl _ _ _ _ _ _ d _ _ _ ih =>
    intro I np ni nf nrecs curIdx h
    rcases h with h1 | h2
    · exact ih h1
    · cases d with
      | induct decl =>
        rcases h2 with ⟨_, _, _, _, _, _, _, rfl, _, hlt, _, _⟩
        exact hlt
      | _ => exact False.elim h2

private theorem ktc_level_inst_nil : ∀ l : VLevel, l.WF 0 → l.inst [] = l
  | .zero, _ => rfl
  | .succ l, h => by simp [VLevel.inst, ktc_level_inst_nil l h]
  | .max a b, ⟨ha, hb⟩ => by simp [VLevel.inst, ktc_level_inst_nil a ha, ktc_level_inst_nil b hb]
  | .imax a b, ⟨ha, hb⟩ => by simp [VLevel.inst, ktc_level_inst_nil a ha, ktc_level_inst_nil b hb]
  | .param _, h => absurd h (Nat.not_lt_zero _)

private theorem ktc_expr_instL_nil : ∀ e : VExpr, e.LevelWF 0 → e.instL [] = e
  | .bvar _, _ => rfl
  | .sort l, h => by simp [VExpr.instL, ktc_level_inst_nil l h]
  | .const c ls, h => by
    simp only [VExpr.instL]
    congr 1
    induction ls with
    | nil => rfl
    | cons l rest ih =>
      simp only [List.map_cons]
      exact congr (congrArg List.cons (ktc_level_inst_nil l (h l List.mem_cons_self)))
        (ih fun l' hl' => h l' (List.mem_cons_of_mem l hl'))
  | .app f a, ⟨hf, ha⟩ => by simp [VExpr.instL, ktc_expr_instL_nil f hf, ktc_expr_instL_nil a ha]
  | .lam A b, ⟨hA, hb⟩ => by simp [VExpr.instL, ktc_expr_instL_nil A hA, ktc_expr_instL_nil b hb]
  | .forallE A B, ⟨hA, hB⟩ => by
      simp [VExpr.instL, ktc_expr_instL_nil A hA, ktc_expr_instL_nil B hB]

private theorem ktc_levelWF_liftN {U : Nat} :
    ∀ {e : VExpr} {n c : Nat}, e.LevelWF U → (e.liftN n c).LevelWF U
  | .bvar _, _, _, _ => by simp [VExpr.liftN]; split <;> trivial
  | .sort _, _, _, h => h
  | .const _ _, _, _, h => h
  | .app _ _, _, _, ⟨hf, ha⟩ => ⟨ktc_levelWF_liftN hf, ktc_levelWF_liftN ha⟩
  | .lam _ _, _, _, ⟨hA, hb⟩ => ⟨ktc_levelWF_liftN hA, ktc_levelWF_liftN hb⟩
  | .forallE _ _, _, _, ⟨hA, hB⟩ => ⟨ktc_levelWF_liftN hA, ktc_levelWF_liftN hB⟩

private theorem ktc_levelWF_inst {U : Nat} :
    ∀ {e a : VExpr} {k : Nat}, e.LevelWF U → a.LevelWF U → (e.inst a k).LevelWF U
  | .bvar i, a, k, _, ha => by
    simp only [VExpr.inst]
    split
    · trivial
    · split
      · exact ktc_levelWF_liftN ha
      · trivial
  | .sort _, _, _, h, _ => h
  | .const _ _, _, _, h, _ => h
  | .app _ _, _, _, ⟨hf, ha0⟩, ha => ⟨ktc_levelWF_inst hf ha, ktc_levelWF_inst ha0 ha⟩
  | .lam _ _, _, _, ⟨hA, hb⟩, ha => ⟨ktc_levelWF_inst hA ha, ktc_levelWF_inst hb ha⟩
  | .forallE _ _, _, _, ⟨hA, hB⟩, ha => ⟨ktc_levelWF_inst hA ha, ktc_levelWF_inst hB ha⟩

private theorem ktc_levelWF_instL {U U' : Nat} {ls : List VLevel}
    (hwfL : ∀ l ∈ ls, l.WF U') :
    ∀ {e : VExpr}, e.LevelWF U → (e.instL ls).LevelWF U'
  | .bvar _, _ => trivial
  | .sort l, _ => VLevel.inst_wf l hwfL
  | .const _ ls0, _ => by
    intro l hl
    obtain ⟨l0, _, rfl⟩ := List.mem_map.mp hl
    exact VLevel.inst_wf l0 hwfL
  | .app _ _, ⟨hf, ha⟩ => ⟨ktc_levelWF_instL hwfL hf, ktc_levelWF_instL hwfL ha⟩
  | .lam _ _, ⟨hA, hb⟩ => ⟨ktc_levelWF_instL hwfL hA, ktc_levelWF_instL hwfL hb⟩
  | .forallE _ _, ⟨hA, hB⟩ => ⟨ktc_levelWF_instL hwfL hA, ktc_levelWF_instL hwfL hB⟩

private theorem ktc_isDefEqCastB_levelWF0 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hcl : env.Closed)
    (h : IsDefEqCastB InBound bud env oc 0 v Γ e1 e2 A) :
    e1.LevelWF 0 ∧ e2.LevelWF 0 := by
  induction h with
  | bvar _ => exact ⟨trivial, trivial⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF h1 h2 _ _ => exact ⟨h1, h2⟩
  | constDF _ _ _ hw1 hw2 _ _ => exact ⟨hw1, hw2⟩
  | appDF _ _ ihf iha => exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
  | lamDF _ _ _ ihA ihb => exact ⟨⟨ihA.1, ihb.1⟩, ⟨ihA.2, ihb.2⟩⟩
  | forallEDF _ _ _ _ ihA ihB => exact ⟨⟨ihA.1, ihB.1⟩, ⟨ihA.2, ihB.2⟩⟩
  | defeq _ _ _ _ ihe => exact ihe
  | beta _ _ _ _ ihA ihb iha =>
    exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩, ktc_levelWF_inst ihb.1 iha.1⟩
  | eta _ _ _ ihf ihA => exact ⟨⟨ihA.1, ⟨ktc_levelWF_liftN ihf.1, trivial⟩⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra hdf _ hwfL _ =>
    have hD := hcl.2 _ hdf
    exact ⟨ktc_levelWF_instL hwfL hD.1.1, ktc_levelWF_instL hwfL hD.2.1.1⟩
  | defeq_cast _ _ ih1 _ => exact ih1
  | ctx_conv _ _ _ _ ihe => exact ihe
  | lam_congr_dom _ _ _ ihA ihL => exact ⟨ihL.1, ⟨ihA.2, ihL.1.2⟩⟩
  | proj_coherence_prop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | proj_coherence_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ ihp1 ihp2 => exact ⟨ihp1.1, ihp2.1⟩
  | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ ihp1 ihp2 => exact ⟨ihp1.1, ihp2.1⟩

/-- Lift ANY closed `HasTypeCastB ... 0 (fun _ => 0) [] e T` (with `T.WF 0 0`) to arbitrary
`(U, v, Γ)` using `isDefEqCastB_instL` + `IsDefEqCastB.liftN`! -/
private theorem ktc_hasTypeCastB_closed_lift {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {e T : VExpr} (hTwf : T.WF 0 0)
    (h : HasTypeCastB InBound bud env oc 0 (fun _ => 0) [] e T)
    (U : Nat) (v : Nat → Nat) (Γ : List VExpr) :
    HasTypeCastB InBound bud env oc U v Γ e T := by
  have heCl : e.ClosedN 0 := (IsDefEqCastB.closedN hcl h).1
  have heLv : e.LevelWF 0 := (ktc_isDefEqCastB_levelWF0 hcl h).1
  have hU : HasTypeCastB InBound bud env oc U v [] e T := by
    have h0 := isDefEqCastB_instL (U' := U) (v := v) (ls := []) (fun _ hm => nomatch hm) h
    simpa [HasTypeCastB, List.map_nil, ktc_expr_instL_nil e heLv, ktc_expr_instL_nil T hTwf.1]
      using h0
  have hG := IsDefEqCastB.liftN hcl hcur (CtxLift.zero (Δ := Γ) (Γ := []) rfl) hU
  simpa [HasTypeCastB, List.append_nil, VExpr.liftN_closed heCl, VExpr.liftN_closed hTwf.2] using hG

private theorem ktc_vBAExpr_wf (n : Nat) : (vBAExpr n).WF 0 0 :=
  ⟨⟨(fun _ hm => nomatch hm), (trNatLit_wf 0 0 n).1⟩, ⟨trivial, (trNatLit_wf 0 0 n).2⟩⟩

private theorem ktc_wpApp_wf (symBs : List UInt8) (n0 n1 workCap : Nat) :
    (VExpr.apps (.const vNameNativeBinWp [])
      [trStrLit symBs, vBAExpr n0, vBAExpr n1, trNatLit workCap]).WF 0 0 := by
  have hW : (VExpr.const vNameNativeBinWp []).WF 0 0 := ⟨(fun _ hm => nomatch hm), trivial⟩
  have hS := trStrLit_wf 0 0 symBs
  have h0 := ktc_vBAExpr_wf n0
  have h1 := ktc_vBAExpr_wf n1
  have hN := trNatLit_wf 0 0 workCap
  exact ⟨⟨⟨⟨⟨hW.1, hS.1⟩, h0.1⟩, h1.1⟩, hN.1⟩, ⟨⟨⟨⟨hW.2, hS.2⟩, h0.2⟩, h1.2⟩, hN.2⟩⟩

private theorem ktc_natS_ne_propTrue {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    (hM : EnvModel H bud env M) (hNat : VEnvHasNatRec1 bud env) :
    M.val vNameNat [] ≠ H.propTrue := by
  intro heq
  have h0 : H.mem (evalExpr H M (fun _ => 0) [] (trNatLit 0)) (H.car (M.val vNameNat [])) :=
    evalExpr_trNatLit_mem_natRec1 hM hNat (fun _ => 0) [] 0
  have h1 : H.mem (evalExpr H M (fun _ => 0) [] (trNatLit 1)) (H.car (M.val vNameNat [])) :=
    evalExpr_trNatLit_mem_natRec1 hM hNat (fun _ => 0) [] 1
  rw [heq] at h0 h1
  have h0e : evalExpr H M (fun _ => 0) [] (trNatLit 0) = H.empty := by
    simpa [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] using h0
  have h1e : evalExpr H M (fun _ => 0) [] (trNatLit 1) = H.empty := by
    simpa [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] using h1
  have hSEq : H.sEq (M.val vNameNat []) (evalExpr H M (fun _ => 0) [] (trNatLit 0))
      (evalExpr H M (fun _ => 0) [] (trNatLit 1)) := by
    rw [heq, h0e, h1e]
    exact H.isSetoid_propTrue.sEq_refl (by
      rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
  have h01 : (0 : Nat) = 1 := trNatLit_inj_of_envModel hM hNat hSEq
  cases h01

private theorem ktc_trExprS_nb5Trigger_inv {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {Δ : VLCtx} {symBs : List UInt8} {n0 n1 workCap : Nat}
    {proofExpr : LkExpr} {e' : VExpr}
    (h : TrExprS env lkenv lps Δ
      (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
        [.lit (.strVal symBs), lkV2BaMkApp (.lit (.natVal n0)),
         lkV2BaMkApp (.lit (.natVal n1)), .lit (.natVal workCap), proofExpr]) e') :
    ∃ h', TrExprS env lkenv lps Δ proofExpr h' ∧
      e' = VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit symBs, vBAExpr n0, vBAExpr n1, trNatLit workCap, h'] := by
  dsimp only [lkMkAppSpine, List.foldl] at h
  cases h with | app h4 hPrf =>
    cases h4 with | app h3 hW =>
      cases hW with | lit =>
        cases h3 with | app h2 hB1 =>
          cases hB1 with | app hB1c hB1n =>
            cases hB1c with | const hu1 =>
              cases hu1
              cases hB1n with | lit =>
                cases h2 with | app h1 hB0 =>
                  cases hB0 with | app hB0c hB0n =>
                    cases hB0c with | const hu0 =>
                      cases hu0
                      cases hB0n with | lit =>
                        cases h1 with | app h0 hSym =>
                          cases h0 with | const huEv =>
                            cases huEv
                            cases hSym with | lit =>
                              exact ⟨_, hPrf, rfl⟩

private theorem ktc_trExprS_nb5Trigger_build {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {Δ : VLCtx} {symBs : List UInt8} {n0 n1 workCap : Nat}
    {proofExpr : LkExpr} {h' : VExpr}
    (hPrf : TrExprS env lkenv lps Δ proofExpr h') :
    TrExprS env lkenv lps Δ
      (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
        [.lit (.strVal symBs), lkV2BaMkApp (.lit (.natVal n0)),
         lkV2BaMkApp (.lit (.natVal n1)), .lit (.natVal workCap), proofExpr])
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit symBs, vBAExpr n0, vBAExpr n1, trNatLit workCap, h']) := by
  dsimp only [lkMkAppSpine, List.foldl, VExpr.apps, lkV2BaMkApp, lkV2BaMkConst, vBAExpr]
  exact .app (.app (.app (.app (.app (.const rfl) .lit) (.app (.const rfl) .lit))
    (.app (.const rfl) .lit)) .lit) hPrf

private theorem ktc_trExprS_nb5ExpTy_inv {env : Spec.VEnv} {lkenv : LkEnv}
    {symBs : List UInt8} {n0 n1 workCap : Nat} {ty' : VExpr}
    (h : TrExprS env lkenv [] .empty
      (lkMkAppSpine (.const (lkStrName1 "NativeBinWp") [])
        [.lit (.strVal symBs), lkV2BaMkApp (.lit (.natVal n0)),
         lkV2BaMkApp (.lit (.natVal n1)), .lit (.natVal workCap)]) ty') :
    ty' = VExpr.apps (.const vNameNativeBinWp [])
      [trStrLit symBs, vBAExpr n0, vBAExpr n1, trNatLit workCap] := by
  dsimp only [lkMkAppSpine, List.foldl] at h
  cases h with | app h3 hW =>
    cases hW with | lit =>
      cases h3 with | app h2 hB1 =>
        cases hB1 with | app hB1c hB1n =>
          cases hB1c with | const hu1 =>
            cases hu1
            cases hB1n with | lit =>
              cases h2 with | app h1 hB0 =>
                cases hB0 with | app hB0c hB0n =>
                  cases hB0c with | const hu0 =>
                    cases hu0
                    cases hB0n with | lit =>
                      cases h1 with | app h0 hSym =>
                        cases h0 with | const huW =>
                          cases huW
                          cases hSym with | lit => rfl

/-! ## 1. Exact Literal Codec, 12-Pin `TrEnvCastB` Extraction, & `V2KissatPinnedEnvRecsOk` -/

public section

/-- **Exact Live-Kissat Literal `NativeBinSyntaxCodec` (`v2KissatLitNbCodec`):**
uses compact `.lit (.natVal (encodeBytesU8 b.data.toList))` and `.lit (.natVal n)` so that
`lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec symBs b0 b1 workCap h`
is **definitionally equal** to the 5-arg `LkExpr` trigger recognized by `V2KissatLiveNb5Hit`! -/
@[expose] def v2KissatLitNbCodec : NativeBinSyntaxCodec where
  base := qbe3ConcreteSyntaxCodec
  lkSizedBytesNat b := .lit (.natVal (encodeBytesU8 b.data.toList))
  vSizedBytesNat b := trNatLit (encodeBytesU8 b.data.toList)
  lkSizedToBaHead := lkV2BaMkConst
  vSizedToBaHead := vV2BaMkConst
  lkZeroBaHead := .const (lkStrName2 "Bool" "false") []
  vZeroBaHead := .const vNameBoolFalse []
  lkNat n := .lit (.natVal n)
  vNat n := trNatLit n
  lkUInt64 rc := .lit (.natVal rc.toNat)
  vUInt64 rc := trNatLit rc.toNat
  vUInt64Type := .const vNameNat []
  lkSizedBytesNat_ground _ := rfl
  lkSizedBytesNat_inj := fun {a b} h => by
    injection h with hl; injection hl with hn
    rw [ktc_encodeBytesU8_eq, ktc_encodeBytesU8_eq] at hn
    have hd := congrArg decodeBytes hn
    rw [decodeBytes_encodeBytes, decodeBytes_encodeBytes] at hd
    cases a with | mk arr1 => cases b with | mk arr2 =>
      congr 1; exact Array.ext' (by simpa using hd)
  vSizedBytesNat_wf b := trNatLit_wf 0 0 (encodeBytesU8 b.data.toList)
  lkSizedToBaHead_ground := rfl
  vSizedToBaHead_wf := ⟨(fun _ hm => nomatch hm), trivial⟩
  lkZeroBaHead_ground := rfl
  vZeroBaHead_wf := ⟨(fun _ hm => nomatch hm), trivial⟩
  lkNat_ground _ := rfl
  vNat_wf n := trNatLit_wf 0 0 n
  lkUInt64_ground _ := rfl
  lkUInt64_inj := fun {a b} h => by
    injection h with hl; injection hl with hn
    exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  vUInt64_wf rc := trNatLit_wf 0 0 rc.toNat
  vUInt64Type_wf := ⟨(fun _ hm => nomatch hm), trivial⟩
  tr_sizedBytesNat := fun _ _ _ _ h => by cases h; rfl
  tr_sizedToBaHead := fun _ _ _ h => by cases h with | const hus => cases hus; rfl
  tr_zeroBaHead := fun _ _ _ h => by cases h with | const hus => cases hus; rfl
  tr_nat := fun _ _ _ _ h => by cases h; rfl
  tr_uint64 := fun _ _ _ _ h => by cases h; rfl

/-- **Unconditional 12-Pin `TrEnvCastB` Constant & `VDefEq` Extraction
(`trEnvCastB_kwPinSpecs_env_facts`):**
derives the `11` required pinned `env.constants` types (`Nat`..`evalNativeBinRc`: `Nat`,
`Nat.zero`, `Nat.succ`, `String`, `String.mk`, `UInt64`, `ByteArray`, `ByteArray.mk`,
`NativeBinWp`, `NativeBinWp.mk_bv_unsat`, `evalNativeBinRc`) AND the `2` required pinned
`env.defeqs` (`vUInt64DfW`, `vEvalBinDf stubRet`) from the 12-pin `kwPinSpecs workCap stubRet`
directly via `TrEnvCastB` + `lkSfEnvPassesPins lkenv (kwPinSpecs workCap stubRet)`! -/
theorem trEnvCastB_kwPinSpecs_env_facts {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {workCap stubRet : Nat}
    (hTr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs workCap stubRet)) :
    env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
    env.constants vNameNatSucc = some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
    env.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ ∧
    env.constants vNameStringMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ ∧
    env.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ ∧
    env.defeqs vUInt64DfW ∧
    env.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ ∧
    env.constants vNameByteArrayMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ ∧
    env.constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩ ∧
    env.constants vNameNativeBinWpCtor =
      some ⟨0, VExpr.apps (.const vNameNativeBinWp [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit workCap]⟩ ∧
    env.constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩ ∧
    env.defeqs (vEvalBinDf stubRet) := by
  have hall := hPins.2
  have hPinAt : ∀ (i : Nat) (hi : i < (kwPinSpecs workCap stubRet).length),
      ∃ got, lkenv.find? ((kwPinSpecs workCap stubRet)[i]'hi).name = some got ∧
        lkSfPinMatchesInfo got ((kwPinSpecs workCap stubRet)[i]'hi).expected
          ((kwPinSpecs workCap stubRet)[i]'hi).pinKind :=
    fun i hi => hall _ (List.getElem_mem hi)
  have hNatC : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    obtain ⟨got, hf, hm⟩ := hPinAt 0 (by simp [kwPinSpecs])
    dsimp only [kwPinSpecs, List.getElem_cons_zero, lkSfPinMatchesInfo] at hf hm
    cases got with
    | inductInfo gv =>
      obtain ⟨vc, hvc, _, huv, htr⟩ := hTr.consts_tr _ _ hf
      have hcv := hm.2.2.1; simp only [LkConstInfo.toConstantVal, hcv] at huv htr
      cases vc; simp only at huv; subst huv
      have hty := ktc_trExprS_sort1_inv htr; subst hty; exact hvc
    | _ => exact False.elim hm
  have hZeroC : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    obtain ⟨got, hf, hm⟩ := hPinAt 1 (by simp [kwPinSpecs])
    dsimp only [kwPinSpecs, List.getElem_cons_succ, List.getElem_cons_zero,
      lkSfPinMatchesInfo] at hf hm
    cases got with
    | ctorInfo gv =>
      rw [hm.2.2] at hf
      obtain ⟨vc, hvc, _, huv, htr⟩ := hTr.consts_tr _ _ hf
      cases vc; simp only at huv; subst huv
      have hty := ktc_trExprS_const0_inv htr; subst hty; exact hvc
    | _ => exact False.elim hm
  have hSuccC : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    obtain ⟨got, hf, hm⟩ := hPinAt 2 (by simp [kwPinSpecs])
    dsimp only [kwPinSpecs, List.getElem_cons_succ, List.getElem_cons_zero,
      lkSfPinMatchesInfo] at hf hm
    cases got with
    | ctorInfo gv =>
      rw [hm.2.2] at hf
      obtain ⟨vc, hvc, _, huv, htr⟩ := hTr.consts_tr _ _ hf
      cases vc; simp only at huv; subst huv
      have hty := ktc_trExprS_arr_const_inv htr; subst hty; exact hvc
    | _ => exact False.elim hm
  have hStrC : env.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ := by
    obtain ⟨got, hf, hm⟩ := hPinAt 3 (by simp [kwPinSpecs])
    dsimp only [kwPinSpecs, List.getElem_cons_succ, List.getElem_cons_zero,
      lkSfPinMatchesInfo] at hf hm
    cases got with
    | inductInfo gv =>
      obtain ⟨vc, hvc, _, huv, htr⟩ := hTr.consts_tr _ _ hf
      have hcv := hm.2.2.1; simp only [LkConstInfo.toConstantVal, hcv] at huv htr
      cases vc; simp only at huv; subst huv
      have hty := ktc_trExprS_sort1_inv htr; subst hty; exact hvc
    | _ => exact False.elim hm
  have hStrMkC : env.constants vNameStringMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ := by
    obtain ⟨got, hf, hm⟩ := hPinAt 4 (by simp [kwPinSpecs])
    dsimp only [kwPinSpecs, List.getElem_cons_succ, List.getElem_cons_zero,
      lkSfPinMatchesInfo] at hf hm
    cases got with
    | ctorInfo gv =>
      rw [hm.2.2] at hf
      obtain ⟨vc, hvc, _, huv, htr⟩ := hTr.consts_tr _ _ hf
      cases vc; simp only at huv; subst huv
      have hty := ktc_trExprS_arr_const_inv htr; subst hty; exact hvc
    | _ => exact False.elim hm
  have hExt := lkSfEnvPassesPins_kwPinSpecs_extract hPins
  have hU64 : env.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ ∧
      env.defeqs vUInt64DfW := by
    have hU64Df : lkenv.findDefn? (lkStrName1 "UInt64") = some
        { toConstantVal :=
            { name := lkStrName1 "UInt64", levelParams := [], type := .sort (.succ .zero) }
        , value := .const (lkStrName1 "Nat") [], hints := .regularHint 1#32
        , safety := .safeDef, all := [] } := by
      simp [LkEnv.findDefn?, hExt.1]
    obtain ⟨vc, hvc, _, huv, htr⟩ := hTr.consts_tr _ _ hExt.1
    obtain ⟨vc2, val', hvc2, htrV, hdf⟩ := hTr.defns_tr _ _ hU64Df rfl
    rw [hvc] at hvc2; cases hvc2
    cases vc; simp only at huv; subst huv
    have hT := ktc_trExprS_sort1_inv htr; subst hT
    have hV := ktc_trExprS_const0_inv htrV; subst hV
    exact ⟨hvc, hdf⟩
  have hBaC : env.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ := by
    obtain ⟨got, hf, hm⟩ := hPinAt 6 (by simp [kwPinSpecs])
    dsimp only [kwPinSpecs, List.getElem_cons_succ, List.getElem_cons_zero,
      lkSfPinMatchesInfo] at hf hm
    cases got with
    | inductInfo gv =>
      obtain ⟨vc, hvc, _, huv, htr⟩ := hTr.consts_tr _ _ hf
      have hcv := hm.2.2.1; simp only [LkConstInfo.toConstantVal, hcv] at huv htr
      cases vc; simp only at huv; subst huv
      have hty := ktc_trExprS_sort1_inv htr; subst hty; exact hvc
    | _ => exact False.elim hm
  have hBaMkC : env.constants vNameByteArrayMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ := by
    obtain ⟨got, hf, hm⟩ := hPinAt 7 (by simp [kwPinSpecs])
    dsimp only [kwPinSpecs, List.getElem_cons_succ, List.getElem_cons_zero,
      lkSfPinMatchesInfo] at hf hm
    cases got with
    | ctorInfo gv =>
      rw [hm.2.2] at hf
      obtain ⟨vc, hvc, _, huv, htr⟩ := hTr.consts_tr _ _ hf
      cases vc; simp only at huv; subst huv
      have hty := ktc_trExprS_arr_const_inv htr; subst hty; exact hvc
    | _ => exact False.elim hm
  have hWpC : env.constants vNameNativeBinWp = some ⟨0, wpIndTyK⟩ := by
    obtain ⟨got, hf, hm⟩ := hPinAt 8 (by simp [kwPinSpecs])
    dsimp only [kwPinSpecs, List.getElem_cons_succ, List.getElem_cons_zero,
      lkSfPinMatchesInfo] at hf hm
    cases got with
    | inductInfo gv =>
      obtain ⟨vc, hvc, _, huv, htr⟩ := hTr.consts_tr _ _ hf
      have hcv := hm.2.2.1; simp only [LkConstInfo.toConstantVal, hcv] at huv htr
      cases vc; simp only at huv; subst huv
      have hty := ktc_trExprS_wpIndTy_inv htr; subst hty; exact hvc
    | _ => exact False.elim hm
  have hWpCtorC : env.constants vNameNativeBinWpCtor =
      some ⟨0, VExpr.apps (.const vNameNativeBinWp [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit workCap]⟩ := by
    obtain ⟨vc, hvc, _, huv, htr⟩ := hTr.consts_tr _ _ hExt.2.2.1
    cases vc; simp only at huv; subst huv
    have hty := ktc_trExprS_wpCtorTy_inv htr; subst hty; exact hvc
  have hEv : env.constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩ ∧
      env.defeqs (vEvalBinDf stubRet) := by
    have hEvDf : lkenv.findDefn? (lkStrName1 "evalNativeBinRc") = some
        { toConstantVal :=
            { name := lkStrName1 "evalNativeBinRc", levelParams := [], type := kwPinEvalNbType }
        , value := kwPinEvalNbVal stubRet, hints := .regularHint 2#32
        , safety := .safeDef, all := [] } := by
      simp [LkEnv.findDefn?, hExt.2.2.2]
    obtain ⟨vc, hvc, _, huv, htr⟩ := hTr.consts_tr _ _ hExt.2.2.2
    obtain ⟨vc2, val', hvc2, htrV, hdf⟩ := hTr.defns_tr _ _ hEvDf rfl
    rw [hvc] at hvc2; cases hvc2
    cases vc; simp only at huv; subst huv
    have hT := ktc_trExprS_evalBinTy_inv htr; subst hT
    have hV := ktc_trExprS_evalBinVal_inv htrV; subst hV
    exact ⟨hvc, hdf⟩
  exact ⟨hNatC, hZeroC, hSuccC, hStrC, hStrMkC, hU64.1, hU64.2, hBaC, hBaMkC, hWpC, hWpCtorC,
    hEv.1, hEv.2⟩

/-- **Structural Pinned-Environment Recursor & Prelude Predicate (`V2KissatPinnedEnvRecsOk`,
pure `def`, `0` new structures!):**
captures the exact non-semantic structural facts on `(bud, env)` required beyond raw `TrEnvCastB`
+ `lkSfEnvPassesPins` (standard `String` literal prelude + the 3 inductive recursors/iota rules +
budget availability for `vEvalBinDf 20`). Dynamically gated behind `lkSfEnvPassesPins` so it
imposes **ZERO** assumptions on non-Kissat files! -/
@[expose] def V2KissatPinnedEnvRecsOk (bud : VBudget) (env : Spec.VEnv) : Prop :=
  StdStringPreludeOk bud env ∧
  VEnvHasNatRec1 bud env ∧
  VEnvHasByteArrayRec1 bud env ∧
  VEnvHasNativeBinWpRec0 bud env
    (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList)
    kissatUnsatProgNat kissatFuelNat kissatWorkCap8K ∧
  bud.okDefEq (vEvalBinDf 20) []

/-- Constructs `V2KissatPinnedEnvRecsOk bud env` directly from `TrEnvCastB` +
`lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)` + `StdStringPreludeOk` + ONLY the 3
recursor/iota/budget facts not already entailed by `TrEnvCastB.consts_tr`/`defns_tr`. -/
theorem v2KissatPinnedEnvRecsOk_of_trEnvCastB_recs {InBound : Nat → Prop}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hTr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hStr : StdStringPreludeOk bud env)
    (hNatRec : env.constants vNameNat.mkRec = some ⟨1, UnivKissatGEnvTrEnv.natRecTyK⟩ ∧
      env.defeqs UnivKissatGEnvTrEnv.natIotaZeroDfK ∧
      env.defeqs UnivKissatGEnvTrEnv.natIotaSuccDfK ∧
      bud.okConst vNameNat.mkRec [1] ∧
      bud.okDefEq UnivKissatGEnvTrEnv.natIotaZeroDfK [1] ∧
      bud.okDefEq UnivKissatGEnvTrEnv.natIotaSuccDfK [1])
    (hBaRec : env.constants vNameByteArray.mkRec =
      some ⟨1, UnivKissatGEnvTrEnv.struct1RecTyK vNameByteArray vNameByteArrayMk⟩ ∧
      env.defeqs (UnivKissatGEnvTrEnv.struct1IotaDfK vNameByteArray vNameByteArrayMk) ∧
      bud.okConst vNameByteArray [] ∧ bud.okConst vNameByteArrayMk [] ∧
      bud.okConst vNameByteArray.mkRec [1] ∧
      bud.okDefEq (UnivKissatGEnvTrEnv.struct1IotaDfK vNameByteArray vNameByteArrayMk) [1])
    (hWpRec : bud.okConst vNameUInt64W [] ∧ bud.okDefEq vUInt64DfW [] ∧
      bud.okConst vNameNativeBinWp [] ∧ bud.okConst vNameNativeBinWpCtor [] ∧
      (∃ (recU : Nat) (recTy : VExpr) (recLs : List Nat),
        recLs.length = recU ∧
        env.constants vNameNativeBinWp.mkRec = some ⟨recU, recTy⟩ ∧
        recTy.instL (recLs.map fun _ => .zero) =
          vWpRecPropTy (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList)
            kissatUnsatProgNat kissatFuelNat kissatWorkCap8K ∧
        (∀ l ∈ recLs, l = 0) ∧
        bud.okConst vNameNativeBinWp.mkRec recLs))
    (hOkDf20 : bud.okDefEq (vEvalBinDf 20) []) :
    V2KissatPinnedEnvRecsOk bud env := by
  have hF := trEnvCastB_kwPinSpecs_env_facts hTr hPins
  have hStrNe : env.constants vNameString ≠ none := by simp [hF.2.2.2.1]
  have hSP := hStr hStrNe
  have hNP := hSP.1 (Or.inl hSP.2.1)
  refine ⟨hStr,
    ⟨hF.1, hF.2.1, hF.2.2.1, hNatRec.1, hNatRec.2.1, hNatRec.2.2.1,
     hNP.2.1, hNP.2.2.2.1, hNP.2.2.2.2.2, hNatRec.2.2.2.1, hNatRec.2.2.2.2.1,
     hNatRec.2.2.2.2.2⟩,
    ⟨hF.1, hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1, hBaRec.1, hBaRec.2.1,
     hNP.2.1, hBaRec.2.2.1, hBaRec.2.2.2.1, hBaRec.2.2.2.2.1, hBaRec.2.2.2.2.2⟩,
    ⟨hF.2.2.2.1, hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
     hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.1,
     hSP.2.2.2.1, hBaRec.2.2.1, hWpRec.1, hWpRec.2.1, hWpRec.2.2.1, hWpRec.2.2.2.1,
     hWpRec.2.2.2.2⟩,
    hOkDf20⟩

/-! ## 2. Discharging `hToCic` (`V2KissatLiveNb5Hit → V2MvKissatCicHitB8`) -/

/-- **General `hToCic` Bridge (`v2KissatToCic_of_trEnvCastB_pins`):**
discharges ALL `18` conjuncts of `V2MvKissatCicHitB8` (and hence `V2DynHitSoundB8 ∧ LkDefEqRel`)
from `TrEnvCastB` + `lkSfEnvPassesPins` + `V2KissatPinnedEnvRecsOk` + `V2KissatLiveNb5Hit` +
proof-term typing `hPrfTy` (for arbitrary `(lps, v, Δ)`)! -/
theorem v2KissatToCic_of_trEnvCastB_pins
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx}
    {mvM : UnivModeVBlob} {H' : LkHeapMap} {eE : LkExpr} {res : BitVec 64}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env)
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hLiveHit : V2KissatLiveNb5Hit lkenv mvM H' eE res)
    (hPrfTy : ∀ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (proofExpr : LkExpr),
      eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr →
      ∃ h', TrExprS env lkenv [] .empty proofExpr h' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] h'
          (VExpr.apps (.const vNameNativeBinWp [])
            [trStrLit symBs, vBAExpr (encodeBytes b0.data.toList),
             vBAExpr (encodeBytes b1.data.toList), trNatLit workCap]) ∧
        (∀ h1, TrExprS env lkenv [] .empty proofExpr h1 → TrExprS env lkenv lps Δ proofExpr h1)) :
    V2MvKissatCicHitB8 v2KissatLitNbCodec bud env oc lkenv v lps Δ
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' eE res := by
  obtain ⟨hStr, hNat, hBa, hWp, hOkDf20⟩ := hRecs
  obtain ⟨_, evNm, symBs, b0, b1, workCap, proofExpr, hwp, hEvM, hSymMatch, heEq, _, _, _,
    hrLive, hlcR, _, _, hrcUniq, _, _⟩ := hLiveHit
  have hEvNmEq : evNm = lkStrName1 "evalNativeBinRc" := Option.some.inj (hEvM.symm.trans hEvEq)
  subst hEvNmEq
  have hStrNe : env.constants vNameString ≠ none := by simp [hWp.1]
  have hcl := hTr.wf_cast.closed
  have hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
    ktc_wfStd3CastB_curIdx_lt hTr.wf_cast
  have hSymIdxTy0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) (.const vNameString []) :=
    str_lit_ty_of_stdString hStr hStrNe _ (fun _ => 0)
  have hSymArg0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trStrLit symBs) (.const vNameString []) :=
    str_lit_ty_of_stdString hStr hStrNe symBs (fun _ => 0)
  have hStrTyWf : (VExpr.const vNameString []).WF 0 0 := ⟨(fun _ hm => nomatch hm), trivial⟩
  have hSymArgΔ : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx
      (trStrLit symBs) (.const vNameString []) :=
    ktc_hasTypeCastB_closed_lift hcl hcur hStrTyWf hSymArg0 lps.length v Δ.toVCtx
  have heEqC : eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
      symBs b0 b1 workCap proofExpr := heEq
  obtain ⟨h', htrH, hPrf0, hPrfLift⟩ := hPrfTy symBs b0 b1 workCap proofExpr heEqC
  have hPrfΔ : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx h'
      (VExpr.apps (.const vNameNativeBinWp [])
        [trStrLit symBs, vBAExpr (encodeBytes b0.data.toList),
         vBAExpr (encodeBytes b1.data.toList), trNatLit workCap]) :=
    ktc_hasTypeCastB_closed_lift hcl hcur
      (ktc_wpApp_wf symBs (encodeBytes b0.data.toList) (encodeBytes b1.data.toList) workCap)
      hPrf0 lps.length v Δ.toVCtx
  refine ⟨hPass, hNat, hBa, hWp, (trStrLit_wf 0 0 _).2, hSymIdxTy0, hOkDf20,
    symBs, b0, b1, workCap, proofExpr,
    evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp,
    hSymMatch, heEqC, hSymArg0, hSymArgΔ, ⟨h', htrH, hPrf0, hPrfΔ⟩, hrcUniq,
    hrLive, hlcR, trExprCohSub_of_noProj trivial, .lit, fun h1 htr1 => ?_⟩
  have htr1Δ := hPrfLift h1 htr1
  simpa only [lkV2Nb5TriggerExpr, v2KissatLitNbCodec, ktc_encodeBytesU8_eq] using
    ktc_trExprS_nb5Trigger_build (symBs := symBs) (n0 := encodeBytes b0.data.toList)
      (n1 := encodeBytes b1.data.toList) (workCap := workCap) htr1Δ

/-- **ZERO-Proof-Typing-Hyp `hToCic` Bridge for Constant Fastpath Proofs
(`v2KissatToCic_of_trEnvCastB_pins_constFastpath`):**
whenever `proofExpr = .const prfNm []` matches the `lk_env_const_proof_fastpath` contract
(`lkenv.find? prfNm = some ci`, `ci.levelParams = []`, `ci.type.eqv expTy = true`, and
`bud.okConst (lkNameToVName prfNm) []`), derives `HasTypeCastB ... (.const prfNm []) expTy'`
via `hTr.consts_tr` + `IsDefEqCastB.constDF` and discharges FULL `V2MvKissatCicHitB8` with
**ZERO** proof-term typing hypothesis! -/
theorem v2KissatToCic_of_trEnvCastB_pins_constFastpath
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx}
    {mvM : UnivModeVBlob} {H' : LkHeapMap} {eE : LkExpr} {res : BitVec 64}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env)
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hLiveHit : V2KissatLiveNb5Hit lkenv mvM H' eE res)
    (hFast : ∀ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (proofExpr : LkExpr),
      eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr →
      ∃ (prfNm : LkName) (ci : LkConstInfo),
        proofExpr = .const prfNm [] ∧
        lkenv.find? prfNm = some ci ∧
        ci.toConstantVal.levelParams = [] ∧
        ci.toConstantVal.type.eqv
          (lkMkAppSpine (.const (lkStrName1 "NativeBinWp") [])
            [.lit (.strVal symBs),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b0.data.toList))),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b1.data.toList))),
             .lit (.natVal workCap)]) = true ∧
        bud.okConst (lkNameToVName prfNm) []) :
    V2MvKissatCicHitB8 v2KissatLitNbCodec bud env oc lkenv v lps Δ
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' eE res := by
  refine v2KissatToCic_of_trEnvCastB_pins hTr hPass hRecs hEvEq hLiveHit
    fun symBs b0 b1 workCap proofExpr heEq => ?_
  obtain ⟨prfNm, ci, rfl, hFind, hLps0, hEqv, hOkC⟩ := hFast symBs b0 b1 workCap proofExpr heEq
  obtain ⟨vc, hvc, _, huv, htrTy⟩ := hTr.consts_tr prfNm ci hFind
  rw [hLps0] at huv htrTy
  have htrExp : TrExprS env lkenv [] .empty
      (lkMkAppSpine (.const (lkStrName1 "NativeBinWp") [])
        [.lit (.strVal symBs),
         lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b0.data.toList))),
         lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b1.data.toList))),
         .lit (.natVal workCap)]) vc.type :=
    trExprS_of_eqv hEqv htrTy
  have hTyEq : vc.type = VExpr.apps (.const vNameNativeBinWp [])
      [trStrLit symBs, vBAExpr (encodeBytes b0.data.toList),
       vBAExpr (encodeBytes b1.data.toList), trNatLit workCap] := by
    simpa only [ktc_encodeBytesU8_eq] using ktc_trExprS_nb5ExpTy_inv htrExp
  have hConstTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const (lkNameToVName prfNm) [])
      (VExpr.apps (.const vNameNativeBinWp [])
        [trStrLit symBs, vBAExpr (encodeBytes b0.data.toList),
         vBAExpr (encodeBytes b1.data.toList), trNatLit workCap]) := by
    have hc := IsDefEqCastB.constDF (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
      (oneCtor := oc) (U := 0) (v := fun _ => 0) (Γ := []) (ls1 := []) (ls2 := [])
      hvc huv.symm huv.symm (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkC
    simpa [HasTypeCastB, hTyEq, ktc_expr_instL_nil _ (ktc_wpApp_wf symBs
      (encodeBytes b0.data.toList) (encodeBytes b1.data.toList) workCap).1] using hc
  refine ⟨.const (lkNameToVName prfNm) [], .const rfl, hConstTy, fun h1 htr1 => ?_⟩
  cases htr1 with | const hus => cases hus; exact .const rfl

/-- **ZERO-Proof-Typing-Hyp `hToCic` Bridge from Well-Typed `e'` with `NativeBinWp.mk_bv_unsat`
(`v2KissatToCic_of_trEnvCastB_pins_ctorProof`):**
given ONLY `TrExprS env lkenv [] .empty eE e'` + `HasTypeCastB (fun k => k ≤ 8) bud env oc 0
(fun _ => 0) [] e' Aty` (`Aty = UInt64 ∨ Aty = Nat`) on a `NativeBinWp.mk_bv_unsat` trigger
(with **ARBITRARY UNCONSTRAINED `b0`, `b1`, `workCap`, `rc`!**):
1. Uses `wfStd3CastB_to_cum` + `wfStd3CastB_model_exists_cast boundedHierarchy8` +
   `semHasType_apps_peel_foralls` + `M.val vNameNat [] ≠ H.propTrue` to extract semantic
   `NativeBinWp` membership,
2. Forces **`b0 = kissatUnsatBA ∧ b1 = kissatFuelBA ∧ workCap = kissatWorkCap8K`** via
   `nativeBinWp_indices_unique_of_envModel`,
3. Discharges `HasTypeCastB ... (.const vNameNativeBinWpCtor []) (NativeBinWp ...)` via
   `IsDefEqCastB.constDF`,
4. Outputs FULL **`V2MvKissatCicHitB8`** (and hence `V2DynHitSoundB8 ∧ LkDefEqRel ... 20`)! -/
theorem v2KissatToCic_of_trEnvCastB_pins_ctorProof
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {mvM : UnivModeVBlob} {H' : LkHeapMap} {eE : LkExpr} {e' Aty : VExpr} {res : BitVec 64}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env)
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hLiveHit : V2KissatLiveNb5Hit lkenv mvM H' eE res)
    (htrE : TrExprS env lkenv [] .empty eE e')
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' Aty)
    (hAty : Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat [])
    (hCtor : ∀ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (proofExpr : LkExpr),
      eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr →
      symBs = "bv_solve_bytes_buf".toUTF8.data.toList ∧
      proofExpr = .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []) :
    V2MvKissatCicHitB8 v2KissatLitNbCodec bud env oc lkenv (fun _ => 0) [] .empty
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' eE res := by
  have hNat := hRecs.2.1
  have hBa := hRecs.2.2.1
  have hWp := hRecs.2.2.2.1
  have hF := trEnvCastB_kwPinSpecs_env_facts hTr hPass
  obtain ⟨budSubC, budC, hBC, hBD, _, hwfC, husesC, _, hAppC, hConstC, _⟩ :=
    wfStd3CastB_to_cum hTr.wf_cast
  have heTC : HasTypeCastB (fun k => k ≤ 8) budC env oc 0 (fun _ => 0) [] e' Aty :=
    isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c us _ h => hBC c us h)
      (fun df us _ h => hBD df us h) id heT
  obtain ⟨hclC, _, _, M, hMC, _, _, hsemDFC, h1cC⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hwfC
  have hNatC : VEnvHasNatRec1 budC env :=
    ⟨hNat.1, hNat.2.1, hNat.2.2.1, hNat.2.2.2.1, hNat.2.2.2.2.1, hNat.2.2.2.2.2.1,
     hBC _ _ hNat.2.2.2.2.2.2.1, hBC _ _ hNat.2.2.2.2.2.2.2.1, hBC _ _ hNat.2.2.2.2.2.2.2.2.1,
     hBC _ _ hNat.2.2.2.2.2.2.2.2.2.1, hBD _ _ hNat.2.2.2.2.2.2.2.2.2.2.1,
     hBD _ _ hNat.2.2.2.2.2.2.2.2.2.2.2⟩
  have hBaC : VEnvHasByteArrayRec1 budC env :=
    ⟨hBa.1, hBa.2.1, hBa.2.2.1, hBa.2.2.2.1, hBa.2.2.2.2.1,
     hBC _ _ hBa.2.2.2.2.2.1, hBC _ _ hBa.2.2.2.2.2.2.1, hBC _ _ hBa.2.2.2.2.2.2.2.1,
     hBC _ _ hBa.2.2.2.2.2.2.2.2.1, hBD _ _ hBa.2.2.2.2.2.2.2.2.2⟩
  have hWpC : VEnvHasNativeBinWpRec0 budC env
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList)
      kissatUnsatProgNat kissatFuelNat kissatWorkCap8K := by
    obtain ⟨recU, recTy, recLs, hrl, hrc, hri, hrz, hro⟩ := hWp.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨hWp.1, hWp.2.1, hWp.2.2.1, hWp.2.2.2.1, hWp.2.2.2.2.1, hWp.2.2.2.2.2.1,
      hBC _ _ hWp.2.2.2.2.2.2.1, hBC _ _ hWp.2.2.2.2.2.2.2.1, hBC _ _ hWp.2.2.2.2.2.2.2.2.1,
      hBD _ _ hWp.2.2.2.2.2.2.2.2.2.1, hBC _ _ hWp.2.2.2.2.2.2.2.2.2.2.1,
      hBC _ _ hWp.2.2.2.2.2.2.2.2.2.2.2.1, ⟨recU, recTy, recLs, hrl, hrc, hri, hrz, hBC _ _ hro⟩⟩
  refine v2KissatToCic_of_trEnvCastB_pins hTr hPass hRecs hEvEq hLiveHit
    fun symBs b0 b1 workCap proofExpr heEq => ?_
  obtain ⟨rfl, rfl⟩ := hCtor symBs b0 b1 workCap proofExpr heEq
  rw [heEq] at htrE
  obtain ⟨h', htrH, he'Eq⟩ := ktc_trExprS_nb5Trigger_inv htrE
  have hh'Eq : h' = .const vNameNativeBinWpCtor [] := ktc_trExprS_const0_inv htrH
  subst hh'Eq
  rw [he'Eq] at heTC
  have hcurC : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
    ktc_wfStd3CastB_curIdx_lt hwfC
  obtain ⟨_, hEvHeadT⟩ := isDefEqCastB_apps_head_inv hclC hAppC hcurC heTC
  obtain ⟨ciEv, hciEv, _, hOkEvC⟩ := isDefEqCastB_const_inv hConstC hEvHeadT
  rw [hF.2.2.2.2.2.2.2.2.2.2.2.1] at hciEv
  injection hciEv with hciEvEq; subst hciEvEq
  have hSound := heTC.sound hclC husesC hMC hsemDFC h1cC
    (fun _ hm => (List.not_mem_nil hm).elim) Model.CtxRel.nil
  have hSemE := hSound.2.2.2.1
  let tele5 : List VExpr :=
    [ .const vNameString []
    , .const vNameByteArray []
    , .const vNameByteArray []
    , .const vNameUInt64W []
    , VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0] ]
  have hForallsEq : VExpr.foralls tele5 (.const vNameUInt64W []) = vEvalBinTy := rfl
  have hEvOk := hMC.consts_ok vNameEvalNativeBinRc ⟨0, vEvalBinTy⟩ []
    hF.2.2.2.2.2.2.2.2.2.2.2.1 rfl hOkEvC
  have hPeel := semHasType_apps_peel_foralls
    (args := [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
      vBAExpr (encodeBytesU8 b0.data.toList), vBAExpr (encodeBytesU8 b1.data.toList),
      trNatLit workCap, .const vNameNativeBinWpCtor []])
    (tele := tele5) (head := .const vNameEvalNativeBinRc []) (ret := .const vNameUInt64W [])
    rfl (hForallsEq.symm ▸ hEvOk.1) (hForallsEq.symm ▸ hEvOk.2)
    (fun T_h hsh => by
      simp only [SemHasType, hF.2.2.2.2.2.2.2.2.2.2.2.1] at hsh
      simpa [hForallsEq, VExpr.instL, vEvalBinTy, VExpr.apps] using hsh)
    hSemE
  have hU64EqNat : M.val vNameUInt64W [] = M.val vNameNat [] := by
    have hD := (hMC.defeqs_ok vUInt64DfW [] hWpC.2.2.2.1 rfl hWpC.2.2.2.2.2.2.2.2.2.1).2
    simp only [vUInt64DfW, evalExpr, VLevel.eval,
      evalSort_inBound boundedHierarchy8 boundedHierarchy8.inBound_one, List.map_nil] at hD
    exact (boundedHierarchy8.sEq_USetoid.mp hD).2
  have hAtyNePT : evalExpr boundedHierarchy8 M (fun _ => 0) [] Aty ≠
      boundedHierarchy8.propTrue := by
    rcases hAty with rfl | rfl
    · simp only [evalExpr, List.map_nil, hU64EqNat]; exact ktc_natS_ne_propTrue hMC hNatC
    · simp only [evalExpr, List.map_nil]; exact ktc_natS_ne_propTrue hMC hNatC
  obtain ⟨htm, _⟩ := hPeel.resolve_right hAtyNePT
  dsimp only [tele5] at htm
  cases htm with | cons hMemSym htm =>
    cases htm with | cons _ htm =>
      cases htm with | cons _ htm =>
        cases htm with | cons _ htm =>
          cases htm with | cons hMemPrf _ =>
            have hInh : ∃ prf, boundedHierarchy8.mem prf (boundedHierarchy8.car
                (boundedHierarchy8.rawApp (boundedHierarchy8.rawApp (boundedHierarchy8.rawApp
                  (boundedHierarchy8.rawApp (M.val vNameNativeBinWp [])
                    (evalExpr boundedHierarchy8 M (fun _ => 0) []
                      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList)))
                  (boundedHierarchy8.rawApp (M.val vNameByteArrayMk [])
                    (evalExpr boundedHierarchy8 M (fun _ => 0) []
                      (trNatLit (encodeBytesU8 b0.data.toList)))))
                  (boundedHierarchy8.rawApp (M.val vNameByteArrayMk [])
                    (evalExpr boundedHierarchy8 M (fun _ => 0) []
                      (trNatLit (encodeBytesU8 b1.data.toList)))))
                  (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit workCap)))) := by
              refine ⟨evalExpr boundedHierarchy8 M (fun _ => 0) []
                (.const vNameNativeBinWpCtor []), ?_⟩
              simpa [VExpr.apps, vBAExpr, evalExpr, List.map_nil, List.getD_cons_zero,
                List.getD_cons_succ] using hMemPrf
            obtain ⟨hn0, hn1, hw⟩ := nativeBinWp_indices_unique_of_envModel hMC hNatC hBaC hWpC
              (trStrLit_wf 0 0 _).2 (by simpa [evalExpr] using hMemSym)
              (by simpa [evalExpr] using hMemSym) hInh
            rw [ktc_encodeBytesU8_eq] at hn0 hn1
            have hConstTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
                (.const vNameNativeBinWpCtor [])
                (VExpr.apps (.const vNameNativeBinWp [])
                  [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
                   vBAExpr (encodeBytes b0.data.toList),
                   vBAExpr (encodeBytes b1.data.toList), trNatLit workCap]) := by
              rw [hn0, hn1, hw]
              have hc := IsDefEqCastB.constDF (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
                (oneCtor := oc) (U := 0) (v := fun _ => 0) (Γ := []) (ls1 := []) (ls2 := [])
                hWp.2.2.2.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
                hWp.2.2.2.2.2.2.2.2.2.2.2.1
              simpa [HasTypeCastB, ktc_expr_instL_nil _ (ktc_wpApp_wf _ _ _ _).1] using hc
            exact ⟨.const vNameNativeBinWpCtor [], .const rfl, hConstTy, fun _ htr1 => htr1⟩

/-! ## 3. Candid Mathematical Obstruction for Unconstrained Untyped `eE` -/

/-- **Candid Obstruction Certificate (`obstruct_liveNb5Hit_untyped_not_mvKissatCic`):**
proves that `∀ eE H' res, V2KissatLiveNb5Hit lkenv mvM H' eE res → V2MvKissatCicHitB8 ... H' eE res`
is **FALSE** for an unconstrained untyped `eE` (`b0 := satBA`, `proofExpr := .lit (.natVal 0)`):
`V2KissatLiveNb5Hit` holds on a concrete `mv_kissat_cic` blob with `rc ≠ 20`, while
`V2MvKissatCicHitB8` is **refuted** on ANY `TrEnvCastB` environment!
This proves rigorously why MR 218 evaluates `hToCic` on the **exact well-typed `eE`** passed to
`lk_tc_whnf` / `lk_tc_is_def_eq` (via `v2KissatHit_tryReduceAccelGated_live_sound`) rather than
universally quantifying over arbitrary untyped `eE`! -/
theorem obstruct_liveNb5Hit_untyped_not_mvKissatCic
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx} {symIdx : VExpr}
    {H' : LkHeapMap} {res : BitVec 64}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv) :
    let satBA : ByteArray := ByteArray.mk kissatSatProgBytes.toArray
    let eSatUntyped : LkExpr := lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
      [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
       lkV2BaMkApp (.lit (.natVal (encodeBytesU8 satBA.data.toList))),
       lkV2BaMkApp (.lit (.natVal (encodeBytesU8 kissatFuelBA.data.toList))),
       .lit (.natVal kissatWorkCap8K), .lit (.natVal 0)]
    let mvM : UnivModeVBlob :=
      { rslWpName := none, evalWpName := some (lkStrName1 "evalNativeBinRc")
      , resOkHead := none, prodMkHead := none, csWithinHead := none
      , csHead := some (.const (lkStrName1 "NativeBinWp") [])
      , pins := (kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
    (∃ (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" satBA kissatFuelBA
        (zeroByteArray kissatWorkCap8K)),
      let rc := evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" satBA kissatFuelBA
        kissatWorkCap8K hwp
      rc ≠ (20 : UInt64) ∧
      (LiveExprIn H' res (lkV2Nb5OutExpr rc) →
        LkEnvPinsMatch lkenv mvM.pins →
        V2KissatLiveNb5Hit lkenv mvM H' eSatUntyped res)) ∧
    (¬ V2MvKissatCicHitB8 v2KissatLitNbCodec bud env oc lkenv v lps Δ symIdx H'
        eSatUntyped res) := by
  dsimp only
  let satBA : ByteArray := ByteArray.mk kissatSatProgBytes.toArray
  have hSatFit : satBA.size + kissatFuelBA.size + kissatWorkCap8K ≤ qbe3MaxBytes := by
    have h1 : satBA.size = 104 := by
      change kissatSatProgBytes.toArray.size = 104
      rw [List.size_toArray, kissatSatProgBytes_length]
    rw [h1, kissatFuelBA_size]; decide
  have hwpS := bvSolve_universal_qbe3WpSingleton satBA kissatFuelBA kissatWorkCap8K hSatFit
  obtain ⟨rcS, hSiS⟩ := bvSolve_universal_alignedSlabIndep satBA kissatFuelBA kissatWorkCap8K hwpS
  have hRcEq : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" satBA kissatFuelBA
      kissatWorkCap8K hwpS = rcS :=
    evalNativeBinRc_eq_of_alignedSlabIndep hSiS hwpS
  have hNe20 : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" satBA kissatFuelBA
      kissatWorkCap8K hwpS ≠ (20 : UInt64) := fun h20 =>
    kissatSatExpr_not_unsat
      (LeanQbe.T.Examples.Native.BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_parse
        satBA kissatFuelBA kissatWorkCap8K kissatSatExpr hwpS h20 kissatSatProgBytes_parse)
  have hSymMatch : V2SymMatchesBin "bv_solve_bytes_buf".toUTF8.data.toList bvSolveVerifiedBin := by
    unfold V2SymMatchesBin; left
    have hnm : bvSolveVerifiedBin.triggerName =
        "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf" := rfl
    rw [hnm]; decide
  have hGrE : lkDataIsGround
      (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
        [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
         lkV2BaMkApp (.lit (.natVal (encodeBytesU8 satBA.data.toList))),
         lkV2BaMkApp (.lit (.natVal (encodeBytesU8 kissatFuelBA.data.toList))),
         .lit (.natVal kissatWorkCap8K), .lit (.natVal 0)]).data = true := by
    dsimp only [lkMkAppSpine, List.foldl, lkV2BaMkApp, lkV2BaMkConst]
    have hConstG : ∀ nm : LkName, lkDataIsGround (LkExpr.const nm []).data = true := fun nm => by
      simp only [LkExpr.data, lkDataIsGround, lkExprMkData, lkExprMkDataFlags, lkExprFlagsWord,
        lkNonGroundMask, List.any_nil, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      generalize BitVec.setWidth 32 (lkMixHash (5#64) (lkMixHash nm.hash (lkListLevelHash []))) = w
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, Bool.or_false]
      by_cases hi : i < 32
      · have h0 : ∀ j : Fin 32, (0xFFFFFF0000000000#64 : BitVec 64).getLsbD j.val = false := by
          decide
        rw [h0 ⟨i, hi⟩]; simp
      · have hwf : w.getLsbD i = false := BitVec.getLsbD_of_ge w i (Nat.le_of_not_lt hi)
        simp [hwf]
    exact lkDataIsGround_app
      (lkDataIsGround_app
        (lkDataIsGround_app
          (lkDataIsGround_app
            (lkDataIsGround_app (hConstG _) (lkDataIsGround_lit _))
            (lkDataIsGround_app (hConstG _) (lkDataIsGround_lit _)))
          (lkDataIsGround_app (hConstG _) (lkDataIsGround_lit _)))
        (lkDataIsGround_lit _))
      (lkDataIsGround_lit _)
  refine ⟨⟨hwpS, hNe20, fun hLive hPins => ?_⟩, fun hCic => ?_⟩
  · refine ⟨hPins, lkStrName1 "evalNativeBinRc", "bv_solve_bytes_buf".toUTF8.data.toList,
      satBA, kissatFuelBA, kissatWorkCap8K, .lit (.natVal 0), hwpS, rfl, hSymMatch, rfl, hSatFit,
      hGrE, lkDataIsGround_lit _, hLive, rfl, lkDataIsGround_lit _, hRcEq ▸ hSiS,
      fun rc' hsi' => (evalNativeBinRc_eq_of_alignedSlabIndep hsi' hwpS),
      fun h20 => False.elim (hNe20 h20),
      fun _ _ _ => hNe20⟩
  · obtain ⟨_, hNat, hBa, hWp, hSymCl, hSymTy, _, symBs, b0, b1, workCap, h, _, _, heEq,
      hSymArg0, _, ⟨h', _, hPrf0, _⟩, _, _, _, _, _, _⟩ := hCic
    dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
      lkV2BaMkApp] at heEq
    injection heEq with h1 _
    injection h1 with h2 _
    injection h2 with h3 _
    injection h3 with _ h4
    injection h4 with _ h5
    injection h5 with hl
    injection hl with hn0
    rw [ktc_encodeBytesU8_eq, ktc_encodeBytesU8_eq] at hn0
    have hListEq : satBA.data.toList = b0.data.toList := by
      have hd := congrArg decodeBytes hn0
      rwa [decodeBytes_encodeBytes, decodeBytes_encodeBytes] at hd
    obtain ⟨hb0U, _, _⟩ := nativeBinWp_bytes_unique_of_wfStd3CastB hTr.wf_cast hNat hBa hWp
      hSymCl hSymTy hSymArg0 hPrf0
    have hSz1 : satBA.size = b0.size := by
      change satBA.data.size = b0.data.size
      rw [← Array.length_toList, ← Array.length_toList]
      exact congrArg List.length hListEq
    have hSz2 : b0.size = (ByteArray.mk kissatUnsatProgBytes.toArray).size :=
      congrArg ByteArray.size hb0U
    have h104 : satBA.size = 104 := by
      change kissatSatProgBytes.toArray.size = 104
      rw [List.size_toArray, kissatSatProgBytes_length]
    have h168 : (ByteArray.mk kissatUnsatProgBytes.toArray).size = 168 := by
      change kissatUnsatProgBytes.toArray.size = 168
      rw [List.size_toArray, kissatUnsatProgBytes_length]
    omega

end

#assert_std3 v2KissatLitNbCodec
#assert_std3 trEnvCastB_kwPinSpecs_env_facts
#assert_std3 V2KissatPinnedEnvRecsOk
#assert_std3 v2KissatPinnedEnvRecsOk_of_trEnvCastB_recs
#assert_std3 v2KissatToCic_of_trEnvCastB_pins
#assert_std3 v2KissatToCic_of_trEnvCastB_pins_constFastpath
#assert_std3 v2KissatToCic_of_trEnvCastB_pins_ctorProof
#assert_std3 obstruct_liveNb5Hit_untyped_not_mvKissatCic

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicBase
