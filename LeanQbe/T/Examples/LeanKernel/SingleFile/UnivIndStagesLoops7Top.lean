/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Early
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Late
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inductive Loop Stages Top: 8-Stage Assembly, `bs_kissat` 6-Shapes, & Entry7 Bridge
(`SingleFile/UnivIndStagesLoops7Top`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
top-level assembly shard for the compiled C0 mutating loop stages (`2`, `3`, `7`–`12`):

1. **Unified 8-Stage Loop Bundle (`LkIndLoopOkSpec`, `SfIndLoopOkObligs8`,
   `sfIndLoopStages8_compiled`)**:
   - Discharges `SfIndLoopStages8` (all 8 stages `2`, `3`, `7`, `8`, `9`, `10`, `11`, `12` over
     `lkIndPreK 28/35/32/30/33/36/38/39`) from pure `ok = true` invariant obligations, with
     100% of error-code non-zero checks (`ok = false → err ≠ 0#32`) discharged unconditionally
     from the real compiled C0 loops (`Early` + `Late`).
2. **Direct Composition into `SfIndCoreStagesInner7`, `EntryFaithful`, & `lk_env_add_inductive`**:
   - `lkIndStateNewSpec_mono`, `SfIndNonLoopStages6`: clean interface for Stage 0, Stage 1,
     Stages 4–6, Stage 13, and `LkIndPhase1RunFacts InBound7` + `SfIndStateOwned` finalization
     (zero overlap with sibling `IndStagesInner7_2`!).
   - `sfIndCoreStagesInner7_of_loops8`: assembles `SfIndCoreStagesInner7` directly from
     `SfIndNonLoopStages6` + `SfIndLoopOkObligs8`.
   - `sfIndCoreEntryFaithful_of_loops8`: builds `SfIndCoreEntryFaithful InBound7`.
   - `lk_env_add_inductive_core_phase1_sound_castB7_of_loops8`: connects straight into
     `Func.wpRoInd ... lk_env_add_inductive.body` (`WFStd3CastB7`, `AddDeclCastB7`,
     `DeclAddOutcomeCastB`, `InductWFB InBound7`, `RespectsStdHooks`).
3. **`bs_kissat` 6-Shape Inductive Catalog (`BsKissatIndShape`)**:
   - Explicit metadata & compiled-stage verification theorems for all 6 `bs_kissat` inductive
     shapes (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`):
     - `BsKissatIndShape`, `bsKissatIndShape_all`, `BsKissatIndMeta`, `bsKissatIndMeta`,
     - `bsKissatIndShape_baseFlags`, `bsKissatIndShape_indValFlags`,
     - `bsKissatIndShape_projsEta_ok`, `bsKissatIndShape_flags_exact`,
       `bsKissatIndShape_canon_agree`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7RecRules
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Early
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Late
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesLoops7Top leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty5" => ([i64, i64, i64, i64, i64] : List Ty)
local notation "ty6" => ([i64, i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)

public section

/-! ## 1. Unified 8-Stage Loop Bundle (`SfIndLoopOkObligs8` & `sfIndLoopStages8_compiled`) -/

/-- Pure `ok = true` invariant-transition predicate for a `Spec ty2 tyExpV` loop stage:
callers do NOT need to prove `ok = false → err ≠ 0#32`, because `Early` & `Late` discharge it
unconditionally from the real compiled C0 loop WPs! -/
@[expose] def LkIndLoopOkSpec (S : Spec ty2 tyExpV) (rt self : BitVec 64)
    (InvPre InvPost : Mem 64 → Prop) : Prop :=
  ∀ {m Q}, InvPre m →
    S (rt, self, ()) m Q (fun _ _ _ _ => False) →
    S (rt, self, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
      (fun _ _ _ _ => False)

/-- Pure `ok = true` invariant bundle for all 8 compiled loop stages (`2`, `3`, `7`–`12`). -/
structure SfIndLoopOkObligs8 (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (rt self : BitVec 64) (StInv : Fin 14 → Mem 64 → Prop) : Prop where
  ok2_checkTypes :
    LkIndLoopOkSpec (lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro))
      rt self (StInv 1) (StInv 2)
  ok3_initProjsEta :
    LkIndLoopOkSpec
      (lkAddIndInitProjsEtaSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
          ty2 tyExpB))
      rt self (StInv 2) (StInv 3)
  ok7_chkCtors :
    LkIndLoopOkSpec (lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro))
      rt self (StInv 6) (StInv 7)
  ok8_declareTypes :
    LkIndLoopOkSpec (lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro))
      rt self (StInv 7) (StInv 8)
  ok9_declareCtors :
    LkIndLoopOkSpec (lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro))
      rt self (StInv 8) (StInv 9)
  ok10_mkRecInfos :
    LkIndLoopOkSpec (lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro))
      rt self (StInv 9) (StInv 10)
  ok11_declareRecs :
    LkIndLoopOkSpec (lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro))
      rt self (StInv 10) (StInv 11)
  ok12_checkRecs :
    LkIndLoopOkSpec (lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro))
      rt self (StInv 11) (StInv 12)

/-- **Unified 8-Stage Compiled Loop Discharger (`sfIndLoopStages8_compiled`)**:
upgrades `SfIndLoopOkObligs8` into full `SfIndLoopStages8` across all 8 compiled C0 mutating loop
stages (`2`, `3`, `7`, `8`, `9`, `10`, `11`, `12`) over `lkIndPreK 28/35/32/30/33/36/38/39`! -/
theorem sfIndLoopStages8_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {StInv : Fin 14 → Mem 64 → Prop}
    (hOk : SfIndLoopOkObligs8 Γext Ψ ro rt self StInv) :
    SfIndLoopStages8 Γext Ψ ro rt self StInv := by
  rcases hOk with ⟨h2, h3, h7, h8, h9, h10, h11, h12⟩
  exact
    { stage2_checkTypes := sfIndStage2_checkTypes_compiled hΨm h2
    , stage3_initProjsEta := sfIndStage3_initProjsEta_compiled h3
    , stage7_chkCtors := sfIndStage7_chkCtors_compiled hΨm h7
    , stage8_declareTypes := sfIndStage8_declareTypes_compiled h8
    , stage9_declareCtors := sfIndStage9_declareCtors_compiled h9
    , stage10_mkRecInfos := sfIndStage10_mkRecInfos_compiled hΨm h10
    , stage11_declareRecs := sfIndStage11_declareRecs_compiled hΨm h11
    , stage12_checkRecs := sfIndStage12_checkRecs_compiled h12 }

/-! ## 2. Direct Composition into `SfIndCoreStagesInner7`, `EntryFaithful`, & `add_inductive` -/

/-- Exact postcondition monotonicity for `lkIndStateNewSpec Γc`. -/
theorem lkIndStateNewSpec_mono {Γc : Env} {xs : Tup Val ty6} {m : Mem 64} {Q1 Q2 : Post ty1}
    (h : lkIndStateNewSpec Γc xs m Q1 (fun _ _ _ _ => False))
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkIndStateNewSpec Γc xs m Q2 (fun _ _ _ _ => False) := by
  rcases xs with ⟨rt, pool, env, decl, nnested, ops, ⟨⟩⟩
  have hZero : ∀ {st : BitVec 64} {K1 K2 : Mem 64 → Prop} {n : Nat} {i : BitVec 64} {m0 : Mem 64},
      (∀ m', K1 m' → K2 m') → lkIndStateNewZeroLoop st K1 n i m0 →
      lkIndStateNewZeroLoop st K2 n i m0 := by
    intro st K1 K2 n; induction n with
    | zero => intro _ _ hK h0; exact wp5_mGuard64_lift h0 fun _ hk => hK _ hk
    | succ _ ih =>
      intro _ _ hK h0
      exact wp5_mGuard64_lift h0 fun _ h1 => wp5_mRd_lift h1 fun _ _ h2 =>
        wp5_mWr_lift h2 fun _ h3 => wp5_mRd_lift h3 fun _ _ h4 => wp5_mWr_lift h4 fun _ h5 =>
        wp5_mRd_lift h5 fun _ _ h6 => wp5_mWr_lift h6 fun _ h7 => ih hK h7
  have hTail : ∀ {st : BitVec 64} {m0 : Mem 64},
      lkIndStateNewTail Γc rt st Q1 m0 → lkIndStateNewTail Γc rt st Q2 m0 := by
    intro st m0 h0; dsimp only [lkIndStateNewTail] at h0 ⊢
    refine wp5_mRd_lift h0 fun sz _ h1 => ?_
    by_cases hsz : sz = 0#64
    · rw [ite_eq_left hsz] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hsz] at h1 ⊢
      refine wp5_mRd_lift h1 fun _ _ h2 => wp5_cCall1_mono (b := i64) h2 fun nraw _ h3 =>
        wp5_mRd_lift h3 fun _ _ h4 => wp5_cCall1_mono (b := i64) h4 fun praw _ h5 =>
        wp5_mRd_lift h5 fun _ _ h6 => wp5_cCall1_mono (b := i64) h6 fun eraw _ h7 =>
        wp5_mWr_lift h7 fun _ h8 => wp5_mWr_lift h8 fun _ h9 => wp5_mWr_lift h9 fun _ h10 => ?_
      by_cases ho : nraw = 0#64 ∨ praw = 0#64 ∨ eraw = 0#64
      · rw [ite_eq_left ho] at h10 ⊢; exact wp5_cCall0_mono h10 fun _ hq => himp _ _ hq
      · rw [ite_eq_right ho] at h10 ⊢
        rcases h10 with ⟨f, hf⟩; exact ⟨f, hZero (fun _ hq => himp _ _ hq) hf⟩
  have hTypes : ∀ {st : BitVec 64} {K1 K2 : Mem 64 → Prop} {n : Nat} {ts : BitVec 64} {m0 : Mem 64},
      (∀ m', K1 m' → K2 m') → lkIndStateNewTypesLoop Γc rt st Q1 K1 n ts m0 →
      lkIndStateNewTypesLoop Γc rt st Q2 K2 n ts m0 := by
    intro st K1 K2 n; induction n with
    | zero => intro _ _ hK ⟨hn, hk⟩; exact ⟨hn, hK _ hk⟩
    | succ _ ih =>
      intro _ _ hK ⟨h1, h2, h3⟩
      refine ⟨h1, h2, wp5_cCall1_mono (b := i64) h3 fun _ _ h4 =>
        wp5_cCall1_mono (b := i32) h4 fun ok _ h5 => ?_⟩
      by_cases hok : ok = 0#32
      · rw [ite_eq_left hok] at h5 ⊢; exact wp5_cCall0_mono h5 fun _ hq => himp _ _ hq
      · rw [ite_eq_right hok] at h5 ⊢; exact wp5_cCall1_mono (b := i64) h5 fun _ _ h6 => ih hK h6
  dsimp only [lkIndStateNewSpec] at h ⊢
  refine wp5_cCall1_mono (b := i64) h fun st _ h0 => ?_
  by_cases hst : st = 0#64
  · rw [ite_eq_left hst] at h0 ⊢; exact himp _ _ h0
  · rw [ite_eq_right hst] at h0 ⊢
    refine wp5_mWr_lift h0 fun _ h1 => wp5_mWr_lift h1 fun _ h2 => wp5_mWr_lift h2 fun _ h3 =>
      wp5_mWr_lift h3 fun _ h4 => wp5_mWr_lift h4 fun _ h5 => wp5_mWr_lift h5 fun _ h6 =>
      wp5_cCall0_mono h6 fun _ h7 => wp5_cCall1_mono (b := i64) h7 fun _ _ h8 =>
      wp5_mWr_lift h8 fun _ h9 => wp5_cCall1_mono (b := i64) h9 fun _ _ h10 =>
      wp5_cCall1_mono (b := i64) h10 fun _ _ h11 => wp5_mWr_lift h11 fun _ h12 =>
      wp5_cCall1_mono (b := i32) h12 fun _ _ h13 => ?_
    dsimp only [lkIndStateNewAfterIsU, lkIndStateNewAfterSaf] at h13 ⊢
    refine wp5_mWr_lift h13 fun _ h14 => wp5_mRd32_lift h14 fun _ _ h15 =>
      wp5_mWr_lift h15 fun _ h16 => wp5_mWr_lift h16 fun _ h17 => wp5_mWr_lift h17 fun _ h18 =>
      wp5_mWr_lift h18 fun _ h19 => wp5_mWr_lift h19 fun _ h20 => wp5_mWr_lift h20 fun _ h21 =>
      wp5_mWr_lift h21 fun _ h22 => wp5_mWr_lift h22 fun _ h23 => wp5_mWr_lift h23 fun _ h24 =>
      wp5_mWr_lift h24 fun _ h25 => wp5_mWr_lift h25 fun _ h26 => wp5_mWr_lift h26 fun _ h27 =>
      wp5_mWr_lift h27 fun _ h28 => wp5_mWr_lift h28 fun _ h29 => wp5_mWr_lift h29 fun _ h30 =>
      wp5_cCall0_mono h30 fun _ h31 => wp5_cCall0_mono h31 fun _ h32 =>
      wp5_cCall0_mono h32 fun _ h33 => wp5_cCall0_mono h33 fun _ h34 =>
      wp5_cCall1_mono (b := i64) h34 fun pfx _ h35 => ?_
    by_cases hpfx : pfx = 0#64
    · rw [ite_eq_left hpfx] at h35 ⊢; exact wp5_cCall0_mono h35 fun _ hq => himp _ _ hq
    · rw [ite_eq_right hpfx] at h35 ⊢
      exact wp5_cCall0_mono h35 fun _ h36 => wp5_cDec_mono h36 fun _ h37 =>
        wp5_cCall1_mono (b := i64) h37 fun _ _ ⟨fT, hT⟩ => ⟨fT, hTypes (fun _ => hTail) hT⟩

/-- Non-loop stage interface (Stage 0 `state_new`, Stage 1 `dupLParams`, Stages 4–6
`init_k_target`/`check_large_elim`/`init_elim_level`, Stage 13 `clean_commit`, and final
`LkIndPhase1RunFacts InBound7` + `SfIndStateOwned`) parameterized by `StInv`, cleanly orthogonal to
our 8 compiled loop stages (`SfIndLoopStages8`)! -/
structure SfIndNonLoopStages6 (budSub : VBudget)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType)
    (stWrap decl' self : BitVec 64) (StInv : Fin 14 → Mem 64 → Prop) : Prop where
  st0_pin : ∀ {m0}, StInv 0 m0 →
    (∀ p R, (cell64 (self + 8#64) p ⋆ R) m0 → p = pool) ∧
    (∀ e R, (cell64 (self + 16#64) e ⋆ R) m0 → e = envPtr)
  stage1_upgrade : ∀ {m0 lpsP}, StInv 0 m0 → (∃ R, (cell64 (self + 72#64) lpsP ⋆ R) m0) →
    (∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
      LkNatPairCompat NatAt m0 ∧ LkNameMemDet NatAt m0 ∧
      lkNameListMemAt NatAt m0 nms lpsP ∧ nms.Nodup) →
    StInv 1 m0
  stage4_kTarget : ∀ {m3 Q3}, StInv 3 m3 →
    lkIndInitKTargetSpec (self, ()) m3 Q3 (fun _ _ _ _ => False) →
    lkIndInitKTargetSpec (self, ()) m3
      (fun (rc, ()) m4 => Q3 (rc, ()) m4 ∧ (rc = 0#32 → StInv 4 m4)) (fun _ _ _ _ => False)
  stage5_largeElim : ∀ {m4 Q4}, StInv 4 m4 →
    lkIndCheckLargeElimSpec (self, ()) m4 Q4 (fun _ _ _ _ => False) →
    lkIndCheckLargeElimSpec (self, ()) m4
      (fun (rc, ()) m5 => Q4 (rc, ()) m5 ∧ (rc = 0#32 → StInv 5 m5)) (fun _ _ _ _ => False)
  stage6_elimLevel : ∀ {m5 Q5}, StInv 5 m5 →
    lkIndInitElimLevelSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after" ty3 ty1)
      (self, ()) m5 Q5 (fun _ _ _ _ => False) →
    lkIndInitElimLevelSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
      (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after" ty3 ty1)
      (self, ()) m5
      (fun (rc, ()) m6 => Q5 (rc, ()) m6 ∧ (rc = 0#32 → StInv 6 m6)) (fun _ _ _ _ => False)
  stage13_cleanCommit : ∀ {m12 pool2 env2 addD addSz Q12}, StInv 12 m12 →
    (∃ R, (cell64 (self + 8#64) pool2 ⋆ R) m12) →
    (∃ R, (cell64 (self + 16#64) env2 ⋆ R) m12) →
    (∃ R, (cell64 (self + 240#64) addD ⋆ R) m12) →
    (∃ R, (cell64 (self + 248#64) addSz ⋆ R) m12) →
    Γext "lk_env_update_clean_induct_block" ty5 [i32]
      (rt, pool2, env2, addD, addSz, ()) m12 Q12 (fun _ _ _ _ => False) →
    Γext "lk_env_update_clean_induct_block" ty5 [i32]
      (rt, pool2, env2, addD, addSz, ()) m12
      (fun r m13 => Q12 r m13 ∧ StInv 13 m13) (fun _ _ _ _ => False)
  st13_facts : ∀ {m13}, StInv 13 m13 →
    SfIndStateOwned den CorePres rt envPtr self m13 ∧
    ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
      den.denEnv m13 envPtr lkenv' ∧ CorePres stWrap decl' m13 ∧
      LkIndPhase1RunFacts InBound7 budSub lkenv lkenv' env lps np tys vd okInd ∧
      (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
        vdC.allDeclaredNames = vd.allDeclaredNames → vd = vdC)

/-- **Direct `SfIndCoreStagesInner7` Assembly (`sfIndCoreStagesInner7_of_loops8`)**:
combines `lk_ind_state_new` initialization, `SfIndNonLoopStages6`, and our compiled 8-stage bundle
`SfIndLoopOkObligs8` (upgraded via `sfIndLoopStages8_compiled`) into `SfIndCoreStagesInner7`! -/
theorem sfIndCoreStagesInner7_of_loops8 {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hStateNew : ∀ {stWrap decl' : BitVec 64} {m : Mem 64} {Q : Post ty1},
      den.denEnv m envPtr lkenv → DenIndDecl m decl' → CorePres stWrap decl' m →
      lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m
        (fun (self, ()) m' => Q (self, ()) m' ∧
          (self ≠ 0#64 →
            ∃ StInv : Fin 14 → Mem 64 → Prop,
              StInv 0 m' ∧
              SfIndNonLoopStages6 budSub Γext Ψ ro den DenIndDecl CorePres env lkenv
                rt pool envPtr opsPtr lps np tys stWrap decl' self StInv ∧
              SfIndLoopOkObligs8 Γext Ψ ro rt self StInv))
        (fun _ _ _ _ => False)) :
    SfIndCoreStagesInner7 budSub Γext Ψ ro den DenIndDecl CorePres env lkenv
      rt pool envPtr opsPtr lps np tys where
  state_new_body := by
    intro stWrap decl' m Q hDen hDecl hCp hSn
    refine lkIndStateNewSpec_mono (hStateNew hDen hDecl hCp hSn) fun ⟨self, ⟨⟩⟩ m' ⟨hq, hnn⟩ =>
      ⟨hq, fun hself => ?_⟩
    obtain ⟨StInv, hSt0, hNL, hOk8⟩ := hnn hself
    rcases hNL with ⟨hPin, hS1, hS4, hS5, hS6, hS13, hFacts⟩
    rcases sfIndLoopStages8_compiled hΨm hOk8 with ⟨hS2, hS3, hS7, hS8, hS9, hS10, hS11, hS12⟩
    exact ⟨StInv, hSt0, hPin, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12,
      hS13, hFacts⟩

/-- **Direct `SfIndCoreEntryFaithful` Assembly (`sfIndCoreEntryFaithful_of_loops8`)**:
composes `sfIndCoreStagesInner7_of_loops8` (from `SfIndNonLoopStages6` + `SfIndLoopOkObligs8`) with
`sfIndCoreEntryFaithful_compiled`! -/
theorem sfIndCoreEntryFaithful_of_loops8 {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} (hΨm : CodeSpecMono (Ψ ro))
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hStateNew : ∀ {stWrap decl' : BitVec 64} {m : Mem 64} {Q : Post ty1},
      den.denEnv m envPtr lkenv → DenIndDecl m decl' → CorePres stWrap decl' m →
      lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m
        (fun (self, ()) m' => Q (self, ()) m' ∧
          (self ≠ 0#64 →
            ∃ StInv : Fin 14 → Mem 64 → Prop,
              StInv 0 m' ∧
              SfIndNonLoopStages6 budSub Γext Ψ ro den DenIndDecl CorePres env lkenv
                rt pool envPtr opsPtr lps np tys stWrap decl' self StInv ∧
              SfIndLoopOkObligs8 Γext Ψ ro rt self StInv))
        (fun _ _ _ _ => False)) :
    SfIndCoreEntryFaithful InBound7 budSub Γext Ψ ro den DenIndDecl CorePres
      (SfIndStateOwned den CorePres rt envPtr) env lkenv rt pool envPtr opsPtr lps np tys :=
  sfIndCoreEntryFaithful_compiled (sfIndCoreStagesInner7_of_loops8 hΨm hStateNew)

/-- **End-to-End `lk_env_add_inductive.body` Soundness via `SfIndLoopStages8`**:
connects `SfNestedInner7` + `SfIndNonLoopStages6` + our 8 compiled loop stages
(`SfIndLoopOkObligs8`, assembled via `sfIndCoreStagesInner7_of_loops8`) directly into
`Func.wpRoInd ... lk_env_add_inductive.body` (`WFStd3CastB7`, `AddDeclCastB7`,
`DeclAddOutcomeCastB`, `InductWFB InBound7`, `RespectsStdHooks`)! -/
theorem lk_env_add_inductive_core_phase1_sound_castB7_of_loops8
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hwf7 : WFStd3CastB7 budSub bud env oc)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hNested : SfNestedInner7 Γext Ψ ro den DenIndDecl rt pool envPtr declPtr opsPtr lkenv tys)
    (hStateNew : ∀ {stWrap decl' : BitVec 64} {m : Mem 64} {Q : Post ty1},
      den.denEnv m envPtr lkenv → DenIndDecl m decl' →
      SfOwnedIndDecl den rt envPtr stWrap decl' m →
      lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m
        (fun (self, ()) m' => Q (self, ()) m' ∧
          (self ≠ 0#64 →
            ∃ StInv : Fin 14 → Mem 64 → Prop,
              StInv 0 m' ∧
              SfIndNonLoopStages6 budSub Γext Ψ ro den DenIndDecl (SfOwnedIndDecl den rt envPtr)
                env lkenv rt pool envPtr opsPtr lps np tys stWrap decl' self StInv ∧
              SfIndLoopOkObligs8 Γext Ψ ro rt self StInv))
        (fun _ _ _ _ => False))
    {m : Mem 64} {Q : Post [i32]}
    (hDen : den.denEnv m envPtr lkenv) (hDecl : DenIndDecl m declPtr)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      ty5 [i32] (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_inductive.body
      (rt, pool, envPtr, declPtr, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            let budSub7' := addInductBudget (InBound := InBound7) budSub vd okInd
            let bud7' := addInductBudget (InBound := InBound7) bud vd okInd
            let budSub8' := addInductBudget (InBound := fun k => k ≤ 8) budSub vd okInd
            let bud8' := addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd
            let oc' := fun I np0 ni nf nrecs curIdx =>
              oc I np0 ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
            den.denEnv m' envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB InBound7 budSub env vd okInd ∧
            RespectsStdHooks (.induct vd) ∧
            AddDeclCastB7 budSub bud env oc (.induct vd) budSub7' bud7' (vd.addInduct env) ∧
            WFStd3CastB7 budSub7' bud7' (vd.addInduct env) oc' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys false)
              budSub8' bud8' lkenv' (vd.addInduct env) oc'))
      (fun _ _ _ _ => False) :=
  lk_env_add_inductive_core_phase1_sound_castB7_entry7 hΨm hcs hwf7 htr hal hNonNest hHook
    ⟨hNested, sfIndCoreStagesInner7_of_loops8 (hΨm ro) hStateNew⟩ hDen hDecl hPre

/-! ## 3. `bs_kissat` 6-Shape Catalog (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`) -/

/-- The 6 priority `bs_kissat` Phase-1 inductive shapes. -/
inductive BsKissatIndShape where
  | indFalse
  | indNat
  | indString
  | indUInt64
  | indByteArray
  | indEq
  deriving DecidableEq, Repr

/-- Complete list of all 6 `bs_kissat` inductive shapes. -/
@[expose] def bsKissatIndShape_all : List BsKissatIndShape :=
  [.indFalse, .indNat, .indString, .indUInt64, .indByteArray, .indEq]

/-- Exact C0 `LkIndState` flag & shape metadata for each of the 6 `bs_kissat` inductive shapes. -/
structure BsKissatIndMeta where
  name : String
  numParams : BitVec 64
  numIndices : BitVec 64
  numCtors : BitVec 64
  isRec : Bool
  isUnsafe : BitVec 32
  isImpred : BitVec 32
  isKTarget : BitVec 32
  hasLargeElim : BitVec 32
  hasProj : BitVec 8
  hasEta : BitVec 8

/-- Exact `BsKissatIndMeta` table for all 6 `bs_kissat` inductive shapes (`False`, `Nat`, `String`,
`UInt64`, `ByteArray`, `Eq`). -/
@[expose] def bsKissatIndMeta : BsKissatIndShape → BsKissatIndMeta
  | .indFalse =>
    { name := "False", numParams := 0#64, numIndices := 0#64, numCtors := 0#64
    , isRec := false, isUnsafe := 0#32, isImpred := 1#32, isKTarget := 0#32
    , hasLargeElim := 1#32, hasProj := 0#8, hasEta := 0#8 }
  | .indNat =>
    { name := "Nat", numParams := 0#64, numIndices := 0#64, numCtors := 2#64
    , isRec := true, isUnsafe := 0#32, isImpred := 0#32, isKTarget := 0#32
    , hasLargeElim := 1#32, hasProj := 0#8, hasEta := 0#8 }
  | .indString =>
    { name := "String", numParams := 0#64, numIndices := 0#64, numCtors := 1#64
    , isRec := false, isUnsafe := 0#32, isImpred := 0#32, isKTarget := 0#32
    , hasLargeElim := 1#32, hasProj := 1#8, hasEta := 1#8 }
  | .indUInt64 =>
    { name := "UInt64", numParams := 0#64, numIndices := 0#64, numCtors := 1#64
    , isRec := false, isUnsafe := 0#32, isImpred := 0#32, isKTarget := 0#32
    , hasLargeElim := 1#32, hasProj := 1#8, hasEta := 1#8 }
  | .indByteArray =>
    { name := "ByteArray", numParams := 0#64, numIndices := 0#64, numCtors := 1#64
    , isRec := false, isUnsafe := 0#32, isImpred := 0#32, isKTarget := 0#32
    , hasLargeElim := 1#32, hasProj := 1#8, hasEta := 1#8 }
  | .indEq =>
    { name := "Eq", numParams := 2#64, numIndices := 1#64, numCtors := 1#64
    , isRec := false, isUnsafe := 0#32, isImpred := 1#32, isKTarget := 1#32
    , hasLargeElim := 1#32, hasProj := 0#8, hasEta := 0#8 }

/-- Exact Stage-8 `baseFlags` bit-packing matching `lkDeclIndTypesAfterFlags`. -/
@[expose] def bsKissatIndShape_baseFlags (s : BsKissatIndShape) : BitVec 32 :=
  let m := bsKissatIndMeta s
  let recBit : BitVec 32 := if m.isRec then 1#32 else 0#32
  recBit ||| ((m.isUnsafe &&& 1#32) <<< (1 : Nat)) ||| ((m.isImpred &&& 1#32) <<< (2 : Nat)) |||
    ((m.isKTarget &&& 1#32) <<< (3 : Nat)) ||| ((m.hasLargeElim &&& 1#32) <<< (6 : Nat))

/-- Exact Stage-8 per-type `InductiveVal` `flags` bit-packing matching `lkDeclIndAfterCtors`. -/
@[expose] def bsKissatIndShape_indValFlags (s : BsKissatIndShape) : BitVec 32 :=
  let m := bsKissatIndMeta s
  bsKissatIndShape_baseFlags s |||
    ((m.hasProj.setWidth 32 &&& 1#32) <<< (4 : Nat)) |||
    ((m.hasEta.setWidth 32 &&& 1#32) <<< (5 : Nat))

/-- **All 6 `bs_kissat` Inductive Shapes Pass Stage-3 `lkProjsEtaStepOk` Unconditionally**:
covers both `hp = 0, he = 0` (`False`, `Nat`, `Eq`) and single-ctor non-recursive structures
`hp = 1, he = 1` (`String`, `UInt64`, `ByteArray`)! -/
theorem bsKissatIndShape_projsEta_ok (s : BsKissatIndShape) :
    let m := bsKissatIndMeta s
    lkProjsEtaStepOk m.hasProj m.hasEta m.numCtors m.numIndices m.isImpred m.isRec = true := by
  cases s <;> decide

/-- Exact Stage-8 `baseFlags` and full `InductiveVal` `flags` bit-values across all 6 `bs_kissat`
inductive shapes! -/
theorem bsKissatIndShape_flags_exact :
    (bsKissatIndShape_baseFlags .indFalse = 68#32 ∧
      bsKissatIndShape_indValFlags .indFalse = 68#32) ∧
    (bsKissatIndShape_baseFlags .indNat = 65#32 ∧ bsKissatIndShape_indValFlags .indNat = 65#32) ∧
    (bsKissatIndShape_baseFlags .indString = 64#32 ∧
      bsKissatIndShape_indValFlags .indString = 112#32) ∧
    (bsKissatIndShape_baseFlags .indUInt64 = 64#32 ∧
      bsKissatIndShape_indValFlags .indUInt64 = 112#32) ∧
    (bsKissatIndShape_baseFlags .indByteArray = 64#32 ∧
      bsKissatIndShape_indValFlags .indByteArray = 112#32) ∧
    (bsKissatIndShape_baseFlags .indEq = 76#32 ∧ bsKissatIndShape_indValFlags .indEq = 76#32) := by
  decide

/-- Canonical hook agreement for `False` (`canonFalseDecl`) and `Eq` (`canonEqDecl`) matching the
`bsKissatIndMeta` counts (`numParams`, `numIndices`, `numCtors`, `isK`, `largeElim`)! -/
theorem bsKissatIndShape_canon_agree :
    (canonFalseDecl.numParams = (bsKissatIndMeta .indFalse).numParams.toNat ∧
      canonFalseDecl.types.length = 1 ∧
      canonFalseDecl.types.map (fun it => it.indices.length) =
        [(bsKissatIndMeta .indFalse).numIndices.toNat] ∧
      canonFalseDecl.types.map (fun it => it.ctors.length) =
        [(bsKissatIndMeta .indFalse).numCtors.toNat] ∧
      canonFalseDecl.largeElim = true ∧
      canonFalseDecl.isK = false) ∧
    (canonEqDecl.numParams = (bsKissatIndMeta .indEq).numParams.toNat ∧
      canonEqDecl.types.length = 1 ∧
      canonEqDecl.types.map (fun it => it.indices.length) =
        [(bsKissatIndMeta .indEq).numIndices.toNat] ∧
      canonEqDecl.types.map (fun it => it.ctors.length) =
        [(bsKissatIndMeta .indEq).numCtors.toNat] ∧
      canonEqDecl.largeElim = true ∧
      canonEqDecl.isK = true) := by
  decide

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 LkIndLoopOkSpec
#assert_std3 SfIndLoopOkObligs8
#assert_std3 sfIndLoopStages8_compiled
#assert_std3 lkIndStateNewSpec_mono
#assert_std3 SfIndNonLoopStages6
#assert_std3 sfIndCoreStagesInner7_of_loops8
#assert_std3 sfIndCoreEntryFaithful_of_loops8
#assert_std3 lk_env_add_inductive_core_phase1_sound_castB7_of_loops8
#assert_std3 BsKissatIndShape
#assert_std3 bsKissatIndShape_all
#assert_std3 BsKissatIndMeta
#assert_std3 bsKissatIndMeta
#assert_std3 bsKissatIndShape_baseFlags
#assert_std3 bsKissatIndShape_indValFlags
#assert_std3 bsKissatIndShape_projsEta_ok
#assert_std3 bsKissatIndShape_flags_exact
#assert_std3 bsKissatIndShape_canon_agree
