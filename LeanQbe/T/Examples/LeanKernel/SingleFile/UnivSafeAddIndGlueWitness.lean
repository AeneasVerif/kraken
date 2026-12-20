/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueProofGate
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitnessBase
import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-! # Concrete Finite-`Mem 64` Non-Vacuity Witness (`SingleFile/UnivSafeAddIndGlueWitness`)
Zero-hypothesis (`isForall = false`), 100% arch-free (`0` ISA imports), `<= std3` witness firing
Bridge 1 (`sfTcCoreTotalSafe_of_tc4_and_addInd`) & Bridge 2 (`lk_sf_mode_v_check_proof`,
`lk_sf_nb_check_proof`, `werr0 := 0#32`) on `c0MultiHeapMod` (`wit_base_9reg_heap`, `0` mocks). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap Runtime.LeanObj
open Runtime.Spec Runtime.ProofsLeanObj Core.Spec Core.Expr Core.ProofsTwoZone Env.Decl Env.Spec
open Env.ProofsEnv Env.Std3CleanCacheWp Env.Inductive Env.InductiveWp4 Env.InductiveNested
open Env.InductiveNestedWp Env.InductiveNestedWp2 Env.InductiveNestedWp4 TypeChecker.State
open TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.EngineProofs TypeChecker.EngineWpState
open Kernel Wp Wp2 NativeBinCb NativeBinWpCore FullWpCanon FullWpL1Env FullWpL2Plain FullWpL3Plain
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv UnivDeclStepTotalSafeTcBase
open UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeWitnessBase UnivAddIndTotalSafeBase
open UnivAddIndTotalSafeCore UnivAddIndTotalSafeWrap UnivSafeAddIndGlueBase
open UnivSafeAddIndGlueBaseWp UnivSafeAddIndGlueBuilders UnivSafeAddIndGlueInd
open UnivSafeAddIndGlueProofGate
open UnivHeapDen hiding LkHeapDen
open scoped LeanQbe.T.FC

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString; s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then throwError "SingleFile.UnivSafeAddIndGlueWitness leaked arch: {arch.toList}"
attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

/-! ## 1. `envCons` Combinator, Concrete Modules & Environments -/
private def envCons (nm : Sym) {as0 bs0 : List Ty} (S : Spec as0 bs0) (rest : Env) : Env :=
  fun f as bs xs m Q X =>
    if h : f = nm ∧ as = as0 ∧ bs = bs0 then S (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
    else rest f as bs xs m Q X
private theorem envCons_has_self {nm : Sym} {as0 bs0 : List Ty} {S : Spec as0 bs0} {rest : Env} :
    (envCons nm S rest).Has nm S := fun _ _ _ _ h => by
  dsimp only [envCons]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h
private theorem envCons_has_tail {nm g : Sym} {as0 bs0 as1 bs1 : List Ty}
    {S0 : Spec as0 bs0} {S1 : Spec as1 bs1} {rest : Env} (hne : g ≠ nm) (h : rest.Has g S1) :
    (envCons nm S0 rest).Has g S1 := fun xs m Q X hs => by
  dsimp only [envCons]; rw [dite_eq_right (fun h1 => hne h1.1)]; exact h xs m Q X hs
private theorem envCons_sub {nm : Sym} {as0 bs0 : List Ty} {S : Spec as0 bs0} {rest Γ : Env}
    (hH : Γ.Has nm S) (hT : EnvSub rest Γ) : EnvSub (envCons nm S rest) Γ :=
  fun f as bs xs m Q X h => by
    dsimp only [envCons] at h; by_cases hc : f = nm ∧ as = as0 ∧ bs = bs0
    · rw [dite_eq_left hc] at h; rcases hc with ⟨rfl, rfl, rfl⟩; exact hH xs m Q X h
    · rw [dite_eq_right hc] at h; exact hT f as bs xs m Q X h
private theorem envCons_xFree {nm : Sym} {as0 bs0 : List Ty} {S : Spec as0 bs0} {rest : Env}
    (hS : S.XFree) (hR : EnvXFree rest) : EnvXFree (envCons nm S rest) :=
  fun f as bs xs m Q X1 X2 h => by
    dsimp only [envCons] at h ⊢; by_cases hc : f = nm ∧ as = as0 ∧ bs = bs0
    · rw [dite_eq_left hc] at h ⊢; exact hS _ m _ X1 X2 h
    · rw [dite_eq_right hc] at h ⊢; exact hR f as bs xs m Q X1 X2 h
private theorem envCons_mem {nm : Sym} {as0 bs0 : List Ty} {S : Spec as0 bs0} {rest : Env}
    {L : List Sym} (hm : nm ∈ L) (hR : ∀ f as bs xs m Q X, rest f as bs xs m Q X → f ∈ L) :
    ∀ f as bs xs m Q X, envCons nm S rest f as bs xs m Q X → f ∈ L :=
  fun f as bs xs m Q X h => by
    dsimp only [envCons] at h; by_cases hc : f = nm ∧ as = as0 ∧ bs = bs0
    · rw [hc.1]; exact hm
    · rw [dite_eq_right hc] at h; exact hR f as bs xs m Q X h
local macro "envCons_has" : tactic =>
  `(tactic| (repeat' first | exact envCons_has_self | apply envCons_has_tail (by decide)))
private def witTcCheckSpec : Spec [i64, i64, i64] [i64] := fun _ m Q _ => Q (0#64, ()) m
private def witTcIsPropSpec : Spec [i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
private def witTcIsDefEqSpec : Spec [i64, i64, i64] [i32] := fun _ m Q _ => Q (1#32, ()) m
private def witExprEqSpec : Spec [i64, i64, i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
private def witOomStructSpec : Spec [i64, i64] [i32] := fun _ m Q _ => Q (15#32, ()) m
private def witNoNestSpec : Spec [i64, i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
private def witOomLvlsSpec : Spec [i64, i64] [i64] := fun _ m Q _ => Q (0#64, ()) m
private def witOomMallocSpec : Spec [i64, i64] [i64] := fun _ m Q _ => Q (0#64, ()) m
private def witOomIndNewSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun _ m Q _ => Q (0#64, ()) m
private def witOomUnifSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (_, _, decl, ()) m Q _ =>
    lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m0 =>
      if k ≠ 6#32 then Q (false, 2#32, ()) m0
      else lkCps (lkFieldGetSpec 1) (decl, ()) (fun (np, ()) =>
        lkCps lkIsScalarSpec (np, ()) (fun (sc, ()) m1 =>
          if sc = 0#32 then Q (false, 2#32, ()) m1
          else lkCps (lkFieldGetSpec 0) (decl, ()) (fun _ m2 => Q (false, 1#32, ()) m2) m1)) m0) m
private def witOomNestedNewSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (_, _, _, decl, _, ()) m Q _ =>
    lkCps (lkFieldGetSpec 1) (decl, ()) (fun (np, ()) =>
      lkCps lkIsScalarSpec (np, ()) (fun _ m1 => Q (0#64, ()) m1)) m
private abbrev witMvExpSpec := lkSfMkExpectedCsTypeSpec
  (lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec lkCpp0MkNatLitExprReachSpec
    lkNatFromU64ReachSpec lkExprMkAppReachSpec)
  lkDecReachSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec
private abbrev witNbExpSpec := lkSfNbMkExpectedTypeSpec
  (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
  (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
    lkExprMkAppReachSpec) lkIncSpec lkDecReachSpec lkExprMkAppReachSpec
private abbrev witFpSpec := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec
  (lkCinfoCValFieldSpec 1) (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec witExprEqSpec
private def witGlueL2Names : List Sym :=
  [ "lk_tc_check", "lk_tc_ensure_sort", "lk_tc_is_prop", "lk_tc_is_def_eq", "lk_is_scalar"
  , "lk_decl_kind", "lk_decl_induct_nparams", "lk_decl_induct_types", "lk_decl_induct_lparams"
  , "lk_list_head", "lk_indtype_type", "lk_expr_check_structural", "lk_unbox"
  , "lk_level_lparams_to_levels", "lk_dec", "c0_mheap_malloc" ]

public section
def witGlueL1Mod : Module := { fns := [] }
def witGlueL2PlainMod : Module := { fns := [] }
def witGlueL2Mod : Module :=
  { fns := witGlueL2Names.map fun nm =>
      { name := nm, as := [], rs := [], body := fun _ _ _ => .ret () } }
def witGlueSemL2 (_Γprev : Env) : Env :=
  envCons "lk_tc_check" witTcCheckSpec <| envCons "lk_tc_ensure_sort" witTcCheckSpec <|
  envCons "lk_tc_is_prop" witTcIsPropSpec <| envCons "lk_tc_is_def_eq" witTcIsDefEqSpec <|
  envCons "lk_is_scalar" lkIsScalarSpec <| envCons "lk_decl_kind" lkObjTagSpec <|
  envCons "lk_decl_induct_nparams" (lkFieldGetSpec 1) <|
  envCons "lk_decl_induct_types" (lkFieldGetSpec 2) <|
  envCons "lk_decl_induct_lparams" (lkFieldGetSpec 0) <|
  envCons "lk_list_head" lkListHeadSpec <| envCons "lk_indtype_type" (lkFieldGetSpec 1) <|
  envCons "lk_expr_check_structural" witOomStructSpec <| envCons "lk_unbox" lkUnboxSpec <|
  envCons "lk_level_lparams_to_levels" witOomLvlsSpec <| envCons "lk_dec" lkDecReachSpec <|
  envCons "c0_mheap_malloc" witOomMallocSpec (fun _ _ _ _ _ _ _ => False)
def witProofGateEnv : Env :=
  envCons "lk_sf_mk_expected_cs_type" witMvExpSpec <|
  envCons "lk_sf_nb_mk_expected_type" witNbExpSpec <|
  envCons "lk_env_const_proof_fastpath" witFpSpec <|
  envCons "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) <|
  envCons "c0_mheap_malloc" c0MheapMallocSpec <| envCons "c0_mheap_free" c0MheapFreeSpec <|
  envCons "lk_tc_init" lkTcInitSpec <| envCons "lk_tc_destroy" lkTcDestroyExtSpec <|
  envCons "lk_list_nil" lkSfListNilSpec <| envCons "lk_tc_check" witTcCheckSpec <|
  envCons "lk_tc_is_def_eq" witTcIsDefEqSpec <|
  envCons "lk_dec" lkDecReachSpec (fun _ _ _ _ _ _ _ => False)
end

/-! ## 2. Bridge 1: Concrete `SfTcCoreTotalSafe` via `sfTcCoreTotalSafe_of_tc4_and_addInd` -/
private def witGlueΓcBase : Env := witGlueSemL2 (fun _ _ _ _ _ _ _ => False)
private def witGlueAddCoreAnySpec : Spec [i64, i64, i64, i64, i64, i64] [.bool, i32] :=
  fun xs m Q X => ∃ S_run, lkAddInductiveCoreSpec witOomIndNewSpec S_run xs m Q X
private def witGlueΓc : Env :=
  envCons "lean__check_uniform_ind_occs" witOomUnifSpec <|
  envCons "lean__precheck_decl"
    (lkPrecheckDeclSpec witOomStructSpec witNoNestSpec witOomUnifSpec) <|
  envCons "lk_ind_state_new" witOomIndNewSpec <|
  envCons "lean__add_inductive_core" witGlueAddCoreAnySpec <|
  envCons "lk_nested_state_new" witOomNestedNewSpec witGlueΓcBase
private def witGlueΓ0 : Env :=
  sfCanonΓ3aPre witGlueL1Mod witGlueL2PlainMod witGlueL2Mod id witGlueSemL2 false witStepSafeRo
private def witGlueΨ : CodeSpecEnv :=
  sfIndCodeSpec (sfCanonΓ3aPre witGlueL1Mod witGlueL2PlainMod witGlueL2Mod id witGlueSemL2 false)
    witStepSafeRo
private theorem witGlueΓcBase_xFree : EnvXFree witGlueΓcBase := by
  unfold witGlueΓcBase witGlueSemL2
  repeat' apply envCons_xFree (fun _ _ _ _ _ h => h)
  exact fun _ _ _ _ _ _ _ _ h => h
private theorem witGlueΓcBase_mem :
    ∀ f as bs xs m Q X, witGlueΓcBase f as bs xs m Q X → f ∈ witGlueL2Names := by
  unfold witGlueΓcBase witGlueSemL2
  repeat' apply envCons_mem (by decide)
  exact fun _ _ _ _ _ _ _ h => False.elim h
private theorem witGlueΓ2_eq_base {f : Sym} (hmem : f ∈ witGlueL2Names) :
    ∀ as bs xs m Q X, witGlueΓcBase f as bs xs m Q X →
      sfCanonΓ2 witGlueL1Mod witGlueL2PlainMod witGlueL2Mod id witGlueSemL2 false witStepSafeRo
        f as bs xs m Q X := fun as bs xs m Q X h => by
  unfold sfCanonΓ2 extendSemEnv
  rw [show witGlueL2Mod.fns.map Fn.name = witGlueL2Names from rfl, ite_eq_left hmem]
  exact witGlueΓcBase_xFree f as bs xs m Q X _ h
private theorem witGlue_fold_of_base {fs : List Fn}
    (hniFs : ∀ s ∈ witGlueL2Names, s ∉ fs.map Fn.name) :
    EnvSub witGlueΓcBase (foldFnEnv witStepSafeRo witGlueΨ witGlueΓ0 fs) := by
  intro f _ _ _ _ _ _ h
  have hmem := witGlueΓcBase_mem _ _ _ _ _ _ _ h
  rw [foldFnEnv_eq_of_not_mem (hniFs f hmem)]; unfold witGlueΓ0 sfCanonΓ3aPre
  rw [foldFnEnv_eq_of_not_mem
    ((by decide : ∀ s ∈ witGlueL2Names, s ∉ lkSfIndHelperSrc_fns.map Fn.name) f hmem)]
  exact witGlueΓ2_eq_base hmem _ _ _ _ _ _ (witGlueΓcBase_xFree _ _ _ _ _ _ _ _ h)
private theorem witGlue_fold_of_base_take (k : Nat) :
    EnvSub witGlueΓcBase (foldFnEnv witStepSafeRo witGlueΨ witGlueΓ0 (sfIndPreAddIndFns.take k)) :=
  witGlue_fold_of_base fun _ hs hmem => by
    obtain ⟨_, hfn, rfl⟩ := List.mem_map.mp hmem
    exact (by decide : ∀ u ∈ witGlueL2Names, u ∉ sfIndPreAddIndFns.map Fn.name) _ hs
      (List.mem_map_of_mem (List.mem_of_mem_take hfn))
private theorem witBase_has_all :
    (witGlueΓcBase.Has "lk_tc_check" witTcCheckSpec ∧
      witGlueΓcBase.Has "lk_tc_ensure_sort" witTcCheckSpec ∧
      witGlueΓcBase.Has "lk_tc_is_prop" witTcIsPropSpec ∧
      witGlueΓcBase.Has "lk_tc_is_def_eq" witTcIsDefEqSpec) ∧
    (witGlueΓcBase.Has "lk_is_scalar" lkIsScalarSpec ∧
      witGlueΓcBase.Has "lk_decl_kind" lkObjTagSpec ∧
      witGlueΓcBase.Has "lk_decl_induct_nparams" (lkFieldGetSpec 1) ∧
      witGlueΓcBase.Has "lk_decl_induct_types" (lkFieldGetSpec 2) ∧
      witGlueΓcBase.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0) ∧
      witGlueΓcBase.Has "lk_list_head" lkListHeadSpec ∧
      witGlueΓcBase.Has "lk_indtype_type" (lkFieldGetSpec 1) ∧
      witGlueΓcBase.Has "lk_expr_check_structural" witOomStructSpec ∧
      witGlueΓcBase.Has "lk_unbox" lkUnboxSpec ∧
      witGlueΓcBase.Has "lk_level_lparams_to_levels" witOomLvlsSpec ∧
      witGlueΓcBase.Has "lk_dec" lkDecReachSpec ∧
      witGlueΓcBase.Has "c0_mheap_malloc" witOomMallocSpec) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (unfold witGlueΓcBase witGlueSemL2; envCons_has)
private theorem lkIsScalarSpec_mono_w : SpecMono lkIsScalarSpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ h hi => hi _ _ h
private theorem witOomUnifSpec_mono : SpecMono witOomUnifSpec := by
  rintro ⟨_, _, decl, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono lkObjTagSpec_mono h fun ⟨k, ⟨⟩⟩ m0 h0 => ?_; dsimp only at h0 ⊢
  by_cases hk : k ≠ 6#32
  · rw [ite_eq_left hk] at h0 ⊢; exact hi _ _ h0
  rw [ite_eq_right hk] at h0 ⊢
  refine lkCps_mono (lkFieldGetSpec_mono 1) h0 fun ⟨np, ⟨⟩⟩ _ h0' =>
    lkCps_mono lkIsScalarSpec_mono_w h0' fun ⟨sc, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hsc : sc = 0#32
  · rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hsc] at h1 ⊢; exact lkCps_mono (lkFieldGetSpec_mono 0) h1 fun _ _ h2 => hi _ _ h2
private theorem witOomUnifSpec_to_checkUnif {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost} (h : witOomUnifSpec xs m Q X) :
    Env.InductiveWp7.lkCheckUniformIndOccsSpec witGlueΓcBase xs m Q X := by
  rcases xs with ⟨_, _, decl, ⟨⟩⟩; dsimp only [witOomUnifSpec, lkCps] at h
  obtain ⟨_, hSc, hKd, hNp, _, hLp, _, _, _, hUb, hLv, _, _⟩ := witBase_has_all
  refine ⟨_, hKd _ _ _ _ h, fun ⟨k, ⟨⟩⟩ m0 h0 => ?_⟩; dsimp only at h0 ⊢
  by_cases hk : k ≠ 6#32
  · rw [ite_eq_left hk] at h0 ⊢; exact h0
  rw [ite_eq_right hk] at h0 ⊢
  refine ⟨_, hNp _ _ _ _ h0, fun ⟨np, ⟨⟩⟩ _ h0' => ⟨_, hSc _ _ _ _ h0', fun ⟨sc, ⟨⟩⟩ m1 h1 => ?_⟩⟩
  dsimp only at h1 ⊢
  by_cases hsc : sc = 0#32
  · rw [ite_eq_left hsc] at h1 ⊢; exact h1
  rw [ite_eq_right hsc] at h1 ⊢
  exact ⟨fun r m' => r = (lkUnbox np, ()) ∧ m' = m1, hUb _ _ _ _ ⟨rfl, rfl⟩,
    fun ⟨_, ⟨⟩⟩ _ ⟨_, hme⟩ => by
      subst hme; exact ⟨_, hLp _ _ _ _ h1, fun ⟨_, ⟨⟩⟩ m2 h2 =>
        ⟨fun r m' => r = (0#64, ()) ∧ m' = m2, hLv _ _ _ _ ⟨rfl, rfl⟩,
          fun ⟨r, ⟨⟩⟩ m3 ⟨hr, hm3⟩ => by cases hr; subst hm3; rw [ite_eq_left rfl]; exact h2⟩⟩⟩
private theorem witOomNestedNewSpec_to_stateNew {xs : Tup Val [i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : witOomNestedNewSpec xs m Q X) :
    lkNestedStateNewSpec witGlueΓcBase xs m Q X := by
  rcases xs with ⟨_, _, _, _, _, ⟨⟩⟩; dsimp only [witOomNestedNewSpec, lkCps] at h
  obtain ⟨_, hSc, _, hNp, _, _, _, _, _, _, _, _, hMal⟩ := witBase_has_all
  refine ⟨_, hNp _ _ _ _ h, fun ⟨_, ⟨⟩⟩ _ h0 => ⟨_, hSc _ _ _ _ h0, fun ⟨sc, ⟨⟩⟩ m1 h1 => ?_⟩⟩
  dsimp only at h1 ⊢
  by_cases hsc : sc = 0#32
  · rw [ite_eq_left hsc]; exact h1
  rw [ite_eq_right hsc]
  exact ⟨fun r m' => r = (0#64, ()) ∧ m' = m1, hMal _ _ _ _ ⟨rfl, rfl⟩,
    fun ⟨r, ⟨⟩⟩ m2 ⟨hr, hm2⟩ => by cases hr; subst hm2; rw [ite_eq_left rfl]; exact h1⟩
private theorem wp_call_direct {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {f : Sym}
    {as bs : List Ty} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Post rs}
    {m : Mem 64} {P : Post bs} (hcall : Γ f as bs (vals args) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') : wp Γ Q X (.call f args k) m :=
  ⟨P, fun _ _ _ _ => False, hcall, hk, fun _ _ _ _ hf => False.elim hf⟩
private theorem lean__precheck_decl_oom_wp (Γ : Env)
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hTypes : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec)
    (hItTy : Γ.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hStruct : Γ.Has "lk_expr_check_structural" witOomStructSpec)
    (hUnif : Γ.Has "lean__check_uniform_ind_occs" witOomUnifSpec) :
    ∀ xs m Q X, lkPrecheckDeclSpec witOomStructSpec witNoNestSpec witOomUnifSpec xs m Q X →
      Func.wp Γ lean__precheck_decl.body xs m Q X := by
  dsimp [lean__precheck_decl]; rintro ⟨rt, pool, decl, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lean__precheck_decl_body; dsimp only [lkPrecheckDeclSpec] at hspec
  refine wp_call_m hKind lkObjTagSpec_mono hspec ?_; rintro ⟨k, ⟨⟩⟩ m1 h1; dsimp only at h1
  by_cases hk : k ≠ 6#32
  · rw [ite_eq_left hk] at h1; sym => fsteps
  rw [ite_eq_right hk] at h1; have hk6 : k = 6#32 := Decidable.of_not_not hk; subst hk6
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hTypes (lkFieldGetSpec_mono 2) h1 ?_; rintro ⟨ts0, ⟨⟩⟩ m2 ⟨nt0, hLoop0⟩
    refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
      (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
      (fun s m3 => lkPrecheckTypesLoop witOomStructSpec witNoNestSpec rt pool s.1 s.2 m3 Q fun m4 =>
        Env.QuotProofs.lkCps witOomUnifSpec (rt, pool, decl, ()) Q m4)
      emp (fun _ hLT => hLT (nt0, ts0) m2 trivial (by simpa [sep_emp] using hLoop0))
      fun _ ⟨nt, ts⟩ m3 _ hInvT _ => ?_
    rw [sep_emp] at hInvT; dsimp only [Blocks.get] at hInvT ⊢
    cases nt with
    | zero =>
      rcases hInvT with ⟨rfl | hsc, hUnifS⟩
      · sym => fsteps; ftactic => exact wp_call_m hUnif witOomUnifSpec_mono hUnifS fun _ _ hq => hq
      · have hand : (ts &&& 1#64) ≠ 0#64 := by unfold isTaggedScalar at hsc; simpa using hsc
        sym => fsteps; ftactic => exact wp_call_m hUnif witOomUnifSpec_mono hUnifS fun _ _ hq => hq
    | succ _ =>
      rcases hInvT with ⟨htsNe, htsNs, hHdS⟩
      have hand0 : (ts &&& 1#64) = 0#64 := by unfold isTaggedScalar at htsNs; simpa using htsNs
      sym => fsteps; ftactic =>
        refine wp_call_m hHead (fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩)
          hHdS ?_; rintro ⟨_, ⟨⟩⟩ _ hTyS; dsimp only at hTyS
        refine wp_call_m hItTy (lkFieldGetSpec_mono 1) hTyS ?_; rintro ⟨_, ⟨⟩⟩ m3b hStS
        dsimp only at hStS; sym => fsteps; ftactic =>
          refine wp_call_direct (P := fun r m' => r = (15#32, ()) ∧ m' = m3b)
            (hStruct _ _ _ _ ⟨rfl, rfl⟩) fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => ?_
          cases hr; subst hm'; dsimp only [Env.QuotProofs.lkCps, witOomStructSpec] at hStS
          rw [ite_eq_left (by decide : (15#32 : BitVec 32) ≠ 0#32)] at hStS
          dsimp only [lkIndMapStructRc] at hStS; sym => fsteps
private theorem lean__add_inductive_core_oom_wp (Γ : Env)
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hNparams : Γ.Has "lk_decl_induct_nparams" (lkFieldGetSpec 1))
    (hNew : Γ.Has "lk_ind_state_new" witOomIndNewSpec) :
    ∀ xs m Q X, witGlueAddCoreAnySpec xs m Q X →
      Func.wp Γ lean__add_inductive_core.body xs m Q X := by
  dsimp [lean__add_inductive_core]; rintro ⟨_, _, env, decl, _, ops, ⟨⟩⟩ m Q X ⟨_, hs⟩
  unfold Func.wp lean__add_inductive_core_body; dsimp only [lkAddInductiveCoreSpec] at hs
  by_cases hb : env = 0#64 ∨ ops = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hb] at hs; rcases hb with rfl | rfl | rfl
    · sym => fsteps
    · by_cases he : env = 0#64; · subst he; sym => fsteps
      sym => fsteps
    · by_cases he : env = 0#64; · subst he; sym => fsteps
      by_cases ho : ops = 0#64; · subst ho; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at hs
  have henv : env ≠ 0#64 := fun h => hb (Or.inl h)
  have hops : ops ≠ 0#64 := fun h => hb (Or.inr (Or.inl h))
  have hdecl : decl ≠ 0#64 := fun h => hb (Or.inr (Or.inr h))
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hIsSc lkIsScalarSpec_mono_w hs ?_; rintro ⟨dsc, ⟨⟩⟩ m0 h0; dsimp only at h0
    by_cases hdsc : dsc ≠ 0#32; · rw [ite_eq_left hdsc] at h0; sym => fsteps
    rw [ite_eq_right hdsc] at h0; have hdsc0 : dsc = 0#32 := Decidable.of_not_not hdsc; subst hdsc0
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hKind lkObjTagSpec_mono h0 ?_; rintro ⟨k, ⟨⟩⟩ m1 h1; dsimp only at h1
      by_cases hk : k ≠ 6#32; · rw [ite_eq_left hk] at h1; sym => fsteps
      rw [ite_eq_right hk] at h1; have hk6 : k = 6#32 := Decidable.of_not_not hk; subst hk6
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hNparams (lkFieldGetSpec_mono 1) h1 ?_; rintro ⟨_, ⟨⟩⟩ _ hScS
        dsimp only at hScS
        refine wp_call_m hIsSc lkIsScalarSpec_mono_w hScS ?_; rintro ⟨sc, ⟨⟩⟩ m2 h2
        dsimp only at h2
        by_cases hsc0 : sc = 0#32; · rw [ite_eq_left hsc0] at h2; subst hsc0; sym => fsteps
        rw [ite_eq_right hsc0] at h2; sym => fsteps_nogrp; ftactic =>
          refine wp_call_direct (P := fun r m' => r = (0#64, ()) ∧ m' = m2)
            (hNew _ _ _ _ ⟨rfl, rfl⟩) fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => ?_
          cases hr; subst hm'; dsimp only [Env.QuotProofs.lkCps, witOomIndNewSpec] at h2
          rw [ite_eq_left rfl] at h2; sym => fsteps
private theorem lift_indPre_at (L : List Fn) (k : Nat) (hk : k < L.length) (f : Fn)
    {S : Spec f.as f.rs} (hfn : L[k]'hk = f) (hnp : f.name ∉ (L.drop (k + 1)).map Fn.name)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv witStepSafeRo witGlueΨ witGlueΓ0 (L.take k)) f.body xs m Q
        (fun _ _ _ _ => False)) (hxf : S.XFree) :
    (foldFnEnv witStepSafeRo witGlueΨ witGlueΓ0 L).Has f.name S := by
  have hsp : L = L.take k ++ f :: L.drop (k + 1) := by
    have h1 := List.take_append_drop k L
    rw [List.drop_eq_getElem_cons hk, hfn] at h1; exact h1.symm
  rw [hsp]
  exact foldFnEnv_has_of_funcWp_split
    (by unfold witGlueΓ0 sfCanonΓ3aPre; exact foldFnEnv_xFree _ _ _ _) hnp hwp hxf
private theorem witGlueΓc_sub :
    EnvSub witGlueΓc (foldFnEnv witStepSafeRo witGlueΨ witGlueΓ0 sfIndPreAddIndFns) := by
  obtain ⟨_, hSc, hKd, hNp, hTy, _, hHd, hIt, hSt, _, _, _, hMal⟩ := witBase_has_all
  have hHasTake : ∀ (k : Nat) {f as bs} {S : Spec as bs}, witGlueΓcBase.Has f S →
      (foldFnEnv witStepSafeRo witGlueΨ witGlueΓ0 (sfIndPreAddIndFns.take k)).Has f S :=
    fun k _ _ _ _ hb xs m Q X h => witGlue_fold_of_base_take k _ _ _ xs m Q X (hb xs m Q X h)
  have hUnifWp : ∀ xs m Q, witOomUnifSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv witStepSafeRo witGlueΨ witGlueΓ0 (sfIndPreAddIndFns.take 23))
        lean__check_uniform_ind_occs.body xs m Q (fun _ _ _ _ => False) := fun xs m Q hs =>
    Env.InductiveWp7.lean__check_uniform_ind_occs_wp _ witGlueΓcBase (witGlue_fold_of_base_take 23)
      xs m Q _ (witOomUnifSpec_to_checkUnif hs)
  have hUnif24 := lift_indPre_at (sfIndPreAddIndFns.take 24) 23 (by decide)
    lean__check_uniform_ind_occs (by t_kernel_rfl) (by decide)
    (by rw [List.take_take]; exact hUnifWp) (fun _ _ _ _ _ h => h)
  have hNewWp : ∀ xs m Q, witOomIndNewSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv witStepSafeRo witGlueΨ witGlueΓ0 (sfIndPreAddIndFns.take 30))
        lk_ind_state_new.body xs m Q (fun _ _ _ _ => False) := fun ⟨_, _, _, _, _, _, ⟨⟩⟩ m Q hs =>
    Env.InductiveWp5.lk_ind_state_new_wp _ witGlueΓcBase (witGlue_fold_of_base_take 30) _ m Q _
      ⟨fun r m' => r = (0#64, ()) ∧ m' = m, hMal _ _ _ _ ⟨rfl, rfl⟩,
        fun ⟨r, ⟨⟩⟩ m0 ⟨hr, hm0⟩ => by cases hr; subst hm0; rw [ite_eq_left rfl]; exact hs⟩
  have hIndNew67 := lift_indPre_at (sfIndPreAddIndFns.take 67) 30 (by decide) lk_ind_state_new
    (by t_kernel_rfl) (by decide) (by rw [List.take_take]; exact hNewWp) (fun _ _ _ _ _ h => h)
  exact envCons_sub (lift_indPre_at sfIndPreAddIndFns 23 (by decide) lean__check_uniform_ind_occs
      (by t_kernel_rfl) (by decide) hUnifWp (fun _ _ _ _ _ h => h)) <|
    envCons_sub (lift_indPre_at sfIndPreAddIndFns 24 (by decide) lean__precheck_decl
      (by t_kernel_rfl) (by decide) (fun xs m Q hs => lean__precheck_decl_oom_wp _
        (hHasTake 24 hKd) (hHasTake 24 hTy) (hHasTake 24 hHd) (hHasTake 24 hIt) (hHasTake 24 hSt)
        hUnif24 xs m Q _ hs) (fun _ _ _ _ _ h => h)) <|
    envCons_sub (lift_indPre_at sfIndPreAddIndFns 30 (by decide) lk_ind_state_new (by t_kernel_rfl)
      (by decide) hNewWp (fun _ _ _ _ _ h => h)) <|
    envCons_sub (lift_indPre_at sfIndPreAddIndFns 67 (by decide) lean__add_inductive_core
      (by t_kernel_rfl) (by decide) (fun xs m Q hs => lean__add_inductive_core_oom_wp _
        (hHasTake 67 hSc) (hHasTake 67 hKd) (hHasTake 67 hNp) hIndNew67 xs m Q _ hs)
      (fun _ _ _ _ _ h => h)) <|
    envCons_sub (lift_indPre_at sfIndPreAddIndFns 70 (by decide) lk_nested_state_new
      (by t_kernel_rfl) (by decide) (fun xs m Q hs => lk_nested_state_new_wp _ witGlueΓcBase
        (witGlue_fold_of_base_take 70) xs m Q _ (witOomNestedNewSpec_to_stateNew hs))
      (fun _ _ _ _ _ h => h)) <|
    witGlue_fold_of_base (by decide)
private theorem false_of_sep_false {A B C D F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ (fun _ => False) ⋆ F) m) : False := by
  obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp (by fperm h : ((fun _ => False) ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ F)) m)
  exact hf
private theorem liveIndDecl_cells {rt declPtr : BitVec 64} {st : DecodeSt} {roots : Bag}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hDecl : LiveDeclIn st.1 declPtr (.inductDecl lps np tys isU))
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) :
    ∃ (hdr : LeanObjHdr) (pLps pNp pTys : BitVec 64) (R : Mem 64 → Prop),
      isTaggedScalar declPtr = false ∧ BitVec.setWidth 32 hdr.tag = 6#32 ∧
      (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ cell64 (declPtr + 8#64) pLps ⋆
       cell64 (declPtr + 16#64) pNp ⋆ cell64 (declPtr + 24#64) pTys ⋆ R) m := by
  obtain ⟨pLps, pNp, pTys, ⟨_, hns, hObj⟩, _, _, _⟩ := hDecl
  obtain ⟨o, hHo, hTag, _, hPay⟩ : ∃ o, st.1 declPtr = some o ∧ o.hdr.tag.toNat = 6 ∧
      o.hdr.other.toNat = 3 ∧ o.pay = .ctor [pLps, pNp, pTys] [if isU then 1 else 0] := by
    rcases hObj with h1 | ⟨_, h2, _⟩; · exact h1
    · cases h2
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hF⟩ := sep_iff.mp hm
  have hSep : ∀ {addrs : List (BitVec 64)} {G : Mem 64 → Prop},
      declPtr ∈ addrs → (lkHeapObjsMem st.1 addrs ⋆ G) m → ∃ Fobj, (o.atPtr declPtr ⋆ Fobj) m := by
    intro addrs; induction addrs with
    | nil => intro _ hm; cases hm
    | cons _ _ ih =>
      intro _ hm h; dsimp only [lkHeapObjsMem] at h
      rcases List.mem_cons.mp hm with rfl | htl
      · rw [hHo] at h; exact ⟨_, by fperm h⟩
      · exact ih htl (by fperm h)
  have hW : (lkHeapObjsMem st.1 w.addrs ⋆ (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    have t : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hF⟩
    dsimp only [LkDecodeZoneData.mem] at t; fperm t
  obtain ⟨_, hObjM⟩ := hSep ((w.domH declPtr).mp ⟨o, hHo⟩) hW
  dsimp only [LkHeapObj.atPtr, LkObjPayload.atPtr] at hObjM
  rw [hPay] at hObjM; simp only [array64_cons, array64_nil, sep_emp] at hObjM
  have hTagEq : BitVec.setWidth 32 o.hdr.tag = 6#32 := by
    rw [show o.hdr.tag = 6#8 from BitVec.eq_of_toNat_eq (by simpa using hTag)]; decide
  rw [show declPtr + 8#64 + 8 + 8 = declPtr + 24#64 by bv_omega,
    show declPtr + 8#64 + 8 = declPtr + 16#64 by bv_omega] at hObjM
  exact ⟨o.hdr, pLps, pNp, pTys, _, hns, hTagEq, by fperm hObjM⟩
private theorem witGlueAddIndReach (envRaw indSt indCtx pM pF : BitVec 64)
    (_he : envRaw ≠ 0#64) (_hs : indSt ≠ 0#64) (_hc : indCtx ≠ 0#64) :
    SfAddIndReachMemSafe witGlueΓc false (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      witRt envRaw indSt indCtx pM pF witOomStructSpec witNoNestSpec witOomUnifSpec
      witOomIndNewSpec where
  has_is_scalar := by unfold witGlueΓc witGlueΓcBase witGlueSemL2; envCons_has
  has_decl_kind := by unfold witGlueΓc witGlueΓcBase witGlueSemL2; envCons_has
  has_decl_nparams := by unfold witGlueΓc witGlueΓcBase witGlueSemL2; envCons_has
  has_precheck := by unfold witGlueΓc; envCons_has
  has_add_core := fun xs m Q X h =>
    (by unfold witGlueΓc; envCons_has : witGlueΓc.Has "lean__add_inductive_core"
      witGlueAddCoreAnySpec) xs m Q X ⟨Env.InductiveWp6.lkAddIndRunSpec witGlueΓc, h⟩
  has_dec := by unfold witGlueΓc witGlueΓcBase witGlueSemL2; envCons_has
  st_safe := fun _ hm hQ => hQ 15#32 _ bagEmpty _ (LkDecodePreservesReach.refl _ _ _)
    (by rw [bagAdd_empty_left]; exact hm)
  noNest_safe := fun _ hm hQ => hQ 0#32 _ bagEmpty _ (LkDecodePreservesReach.refl _ _ _)
    (by rw [bagAdd_empty_left]; exact hm)
  unif_reach_safe := fun hDecl _ hm hQ => by
    obtain ⟨hdr, pLps, pNp, _, _, hns, hTag, hCells⟩ := liveIndDecl_cells hDecl hm
    dsimp only [witOomUnifSpec, lkCps, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _, by fperm hCells, ?_⟩
    rw [hTag, ite_eq_right (by decide : ¬ (6#32 : BitVec 32) ≠ 6#32)]
    dsimp only [lkCps, lkFieldGetSpec, lkIsScalarSpec]
    refine ⟨pNp, _, by fperm hCells, ?_⟩
    by_cases hsc : isTaggedScalar pNp = true
    · rw [ite_eq_left hsc, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      exact ⟨pLps, _, by fperm hCells, hQ false 1#32 _ bagEmpty _ (fun _ => by decide)
        (LkDecodePreservesReach.refl _ _ _) (by rw [bagAdd_empty_left]; exact hm)⟩
    · rw [ite_eq_right hsc, ite_eq_left rfl]
      exact hQ false 2#32 _ bagEmpty _ (fun _ => by decide)
        (LkDecodePreservesReach.refl _ _ _) (by rw [bagAdd_empty_left]; exact hm)
  core_safe :=
    { indSt_fields := False.elim
      state_new_safe := fun hEnv hTc _ _ _ _ hm hQ =>
        hQ 0#64 _ bagEmpty bagEmpty _ (LkDecodePreservesOn.refl _ _ _) hEnv hTc
          (by rw [ite_eq_left rfl, bagAdd_empty_left, bagAdd_empty_left]; fperm hm)
      state_destroy_safe := fun _ _ _ hm _ => False.elim (false_of_sep_false hm)
      rollback_safe := fun _ _ hm _ => False.elim (false_of_sep_false hm)
      check_dup_lparams_safe := fun _ _ _ hm _ => False.elim (false_of_sep_false hm)
      rc_state_phase_safe := fun _ _ _ hm _ => False.elim (false_of_sep_false hm)
      v_phase_safe := fun _ _ _ hm _ => False.elim (false_of_sep_false hm)
      clean_block_safe := fun _ _ _ hm _ => False.elim (false_of_sep_false hm) }
  nested_nnested_cell := False.elim; nestedSt_pres := fun h _ _ _ => False.elim h
  nested_state_new_reach_safe := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ m _ hEnv hTc hDecl _ _ _ hm hK
    obtain ⟨_, _, pNp, _, _, _, _, hCells⟩ := liveIndDecl_cells hDecl
      (by fperm hm : (lkDecodeModel.inv witRt _ _ ⋆ _) m)
    have hN : witGlueΓc.Has "lk_nested_state_new" witOomNestedNewSpec := by
      unfold witGlueΓc; envCons_has
    exact ⟨fun r m' => r = (0#64, ()) ∧ m' = m, hN _ _ _ _ ⟨pNp, _, by fperm hCells, ⟨rfl, rfl⟩⟩,
      fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by
        cases hr; subst hm'
        exact hK 0#64 _ bagEmpty bagEmpty _ (LkDecodePreservesReach.refl _ _ _) hEnv hTc
          (by rw [ite_eq_left rfl, bagAdd_empty_left, bagAdd_empty_left]; fperm hm)⟩
  elim_run_reach_safe := fun _ _ _ hm _ => False.elim (false_of_sep_false hm)
  nested_state_destroy_safe := fun _ _ _ hm _ => False.elim (false_of_sep_false hm)
  nested_branch_reach_safe := fun _ _ _ _ _ _ _ _ _ hm _ => False.elim (false_of_sep_false hm)
private theorem witTcAdd1 {rt : BitVec 64} {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) :
    (lkDecodeModel.inv rt st (bagAdd bagEmpty (bagAdd (bagOfTcTmp 1#64 0#64 0#64 0#64) roots)) ⋆
      F) m := by
  have h1 : bagOfTcTmp 1#64 0#64 0#64 0#64 = bagSingle 1#64 := by
    funext q; simp only [bagOfTcTmp, bagOfOptPtr, bagAdd, bagSingle, bagEmpty,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]; omega
  rw [h1, bagAdd_empty_left]; exact lkDecodeInv_add_scalar1 hm
private theorem g2Has {f : Sym} {as bs : List Ty} {S : Spec as bs} (hm : f ∈ witGlueL2Names)
    (hb : witGlueΓcBase.Has f S) :
    (sfCanonΓ2 witGlueL1Mod witGlueL2PlainMod witGlueL2Mod id witGlueSemL2 false witStepSafeRo).Has
      f S := fun _ _ _ _ h => witGlueΓ2_eq_base hm _ _ _ _ _ _ (hb _ _ _ _ h)
private def witGlueCore :
    SfTcCoreTotalSafe witGlueL1Mod witGlueL2PlainMod witGlueL2Mod id witGlueSemL2 false
      witStepSafeRo witRt where
  S_tcCheck := witTcCheckSpec; S_tcEnsureSort := witTcCheckSpec
  S_tcIsProp := witTcIsPropSpec; S_tcIsDefEq := witTcIsDefEqSpec
  S_envAddInd := lkEnvAddInductiveMonoSpec witGlueΓc
  hChkM := fun _ _ _ _ _ _ h hi => hi _ _ h; hEsM := fun _ _ _ _ _ _ h hi => hi _ _ h
  hIpM := fun _ _ _ _ _ _ h hi => hi _ _ h; hDeqM := fun _ _ _ _ _ _ h hi => hi _ _ h
  hAddIndM := lkEnvAddInductiveMonoSpec_mono witGlueΓc
  hChkHas := g2Has (by decide) witBase_has_all.1.1
  hEsHas := g2Has (by decide) witBase_has_all.1.2.1
  hIpHas := g2Has (by decide) witBase_has_all.1.2.2.1
  hDeqHas := g2Has (by decide) witBase_has_all.1.2.2.2
  hAddIndHas := sfCanonΓ3aIndPre_has_env_add_inductive_glue false witStepSafeRo witGlueΓc_sub
  hChkSafe := fun _ _ hE hT _ _ _ _ _ hm hQ =>
    hQ 0#64 1#64 0#64 0#64 _ 0#32 0#64 0#64 _ _ 0#32 0#32 0#64 0#64 0#64 0#64
      (128#64 * 1024#64 * 1024#64) _ bagEmpty _ _ (LkDecodePreservesReach.refl _ _ _) hE hT
      (fun h => absurd rfl h.2) (by
        have h1 := witTcAdd1 (by fperm hm : (lkDecodeModel.inv witRt _ _ ⋆ _) _)
        rw [bagOfOptPtr, ite_eq_left rfl, bagAdd_empty_left]; fperm h1)
  hEsSafe := fun _ _ hE hT _ _ _ _ _ hm hQ =>
    hQ 0#64 1#64 0#64 0#64 _ 0#32 0#64 0#64 _ _ 0#32 0#32 0#64 0#64 0#64 0#64
      (128#64 * 1024#64 * 1024#64) _ bagEmpty _ _ (LkDecodePreservesReach.refl _ _ _) hE hT
      (fun h => absurd rfl h.2) (by
        have h1 := witTcAdd1 (by fperm hm : (lkDecodeModel.inv witRt _ _ ⋆ _) _)
        rw [bagOfOptPtr, ite_eq_left rfl, bagAdd_empty_left]; fperm h1)
  hIpSafe := fun _ _ hE hT _ _ _ hm hQ =>
    hQ 0#32 1#64 0#64 0#64 _ 0#32 0#64 0#64 _ _ 0#32 0#32 0#64 0#64 0#64 0#64
      (128#64 * 1024#64 * 1024#64) _ bagEmpty _ _ (LkDecodePreservesReach.refl _ _ _) hE hT
      (by fperm (witTcAdd1 (by fperm hm : (lkDecodeModel.inv witRt _ _ ⋆ _) _)))
  hDeqSafe := fun _ _ hE hT _ _ _ _ _ hm hQ =>
    hQ 1#32 1#64 0#64 0#64 _ 0#32 0#64 0#64 _ _ 0#32 0#32 0#64 0#64 0#64 0#64
      (128#64 * 1024#64 * 1024#64) _ bagEmpty _ _ (LkDecodePreservesReach.refl _ _ _) hE hT
      (by fperm (witTcAdd1 (by fperm hm : (lkDecodeModel.inv witRt _ _ ⋆ _) _)))
  hAddIndSafe := fun hrtNe hctxNe hopsNe hEnv hTd hDecl hReach hm hQ =>
    lkEnvAddInductiveSpec_total_safe_reach (witGlueAddIndReach _ _ _ _ _ hEnv.1 hTd.1 hctxNe)
      hrtNe hctxNe hopsNe hEnv hTd hDecl hReach hm hQ
private def witGlueCoreSnap :
    SfTcCoreTotalSafe witGlueL1Mod witGlueL2PlainMod witGlueL2Mod id witGlueSemL2 false
      witStepSafeRo witRt :=
  sfTcCoreTotalSafe_of_tc4_and_addInd witGlueCore.hChkM witGlueCore.hEsM witGlueCore.hIpM
    witGlueCore.hDeqM witGlueCore.hChkHas witGlueCore.hEsHas witGlueCore.hIpHas witGlueCore.hDeqHas
    witGlueCore.hChkSafe witGlueCore.hEsSafe witGlueCore.hIpSafe witGlueCore.hDeqSafe
    witGlueΓc_sub witGlueAddIndReach
private theorem witDeqAfterChkSafe : SfDeqAfterChkSafe witGlueCore.S_tcIsDefEq witRt :=
  fun _ _ hEnv hTc _ _ _ _ hm hQ =>
    hQ 1#32 _ _ _ _ _ _ _ _ _ 0#32 _ _ _ _ _ _ _ bagEmpty _ _
      (LkDecodePreservesReach.refl _ _ _) hEnv hTc (by rw [bagAdd_empty_left]; exact hm)

/-! ## 3. Concrete Real-Mapped `Mem 64` Runtime (via `wit_base_9reg_heap`, `0` Mocks) -/
private def witEmptyIndObj128 : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 33#16, other := 3#8, tag := 6#8 }
    pay := .ctor [1#64, 1#64, 1#64] [0], cap := 128 }
private def witSort0Obj : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 24#16, other := 1#8, tag := 3#8 }
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data), cap := 32 }
private def witStructs512Mem (b pSort pMut : BitVec 64) : Mem 64 → Prop :=
  lkSfCtxMem b witStRaw 0#64 100#64 100#64 0#32 0#32 ⋆
  lkSfIndTcOpsMem (b + 40#64) witStepSafeIndAddrs.pWhnf witStepSafeIndAddrs.pInf
    witStepSafeIndAddrs.pChk witStepSafeIndAddrs.pEs witStepSafeIndAddrs.pEt
    witStepSafeIndAddrs.pDeq b ⋆
  TypeChecker.LiveAccelWp.lkWhnfCtxMem (b + 96#64) witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    0#32 0#32 0#32 0#32 0#64 0#64 ⋆
  lkSfWpTriggerMem (b + 192#64) 0#32 0#32 1#64 1#64 0#64 0#64 pSort ⋆
  lkSfModeVCtxMem (b + 240#64) witStRaw 0#64 (b + 192#64) 0#64 0#64 pSort pSort 0#64 0#64 0#64
    100#64 100#64 0#64 ⋆
  lkSfNativeBinCtxMem (b + 344#64) witStRaw 0#64 0#64 0#64 0#64 (b + 448#64) pMut
    pSort pSort 0#64 100#64 100#64 0#64 ⋆
  array64 (b + 448#64) [0#64, 1#64, 1#64, 0#64, 0#64, 0#64, pSort, 0#64]
private theorem cell64_zero_to_i32_pair {p : BitVec 64} {m : Mem 64} (h : cell64 p 0#64 m) :
    (cell (t := i32) p 0#32 ⋆ cell (t := i32) (p + 4#64) 0#32) m := by
  have hsp := Mem.At_append_sep (scalarToBytes i32 0#32) (scalarToBytes i32 0#32) p (by decide)
  have heq : scalarToBytes i64 0#64 = scalarToBytes i32 0#32 ++ scalarToBytes i32 0#32 := by decide
  have h1 : bytes p (scalarToBytes i64 0#64) m := h
  rw [heq] at h1; unfold bytes at h1; rw [hsp] at h1; exact h1
private theorem array64_split_w {p : BitVec 64} {xs ys : List (BitVec 64)} {m : Mem 64}
    (h : array64 p (xs ++ ys) m) :
    (array64 p xs ⋆ array64 (p + BitVec.ofNat 64 (xs.length * 8)) ys) m := by
  induction xs generalizing p m with
  | nil => simp only [List.length_nil, Nat.zero_mul, BitVec.add_zero, array64_nil, emp_sep]; exact h
  | cons _ xs ih =>
    simp only [List.cons_append, array64_cons] at h ⊢
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
    have h2' := ih h2
    rw [show p + 8 + BitVec.ofNat 64 (xs.length * 8) =
        p + BitVec.ofNat 64 ((xs.length + 1) * 8) by bv_omega] at h2'
    have hc := sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2'⟩; simp only [List.length_cons]; fperm hc
private theorem sep_mono_6 {A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ R) m) (f0 : ∀ m, A0 m → B0 m) (f1 : ∀ m, A1 m → B1 m)
    (f2 : ∀ m, A2 m → B2 m) (f3 : ∀ m, A3 m → B3 m) (f4 : ∀ m, A4 m → B4 m)
    (f5 : ∀ m, A5 m → B5 m) : (B0 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ R) m := by
  have h0 := sep_mono f0 (by fperm h); have h1 := sep_mono f1 (by fperm h0)
  have h2 := sep_mono f2 (by fperm h1); have h3 := sep_mono f3 (by fperm h2)
  have h4 := sep_mono f4 (by fperm h3); have h5 := sep_mono f5 (by fperm h4); fperm h5
private theorem wit_structs_512_w (b pSort pMut : BitVec 64) :
    ∃ mS : Mem 64, witStructs512Mem b pSort pMut mS ∧ region b 512 mS := by
  let w0 := [witStRaw, 0#64, 100#64, 100#64, 0#64]
  let w1 := [witStepSafeIndAddrs.pWhnf, witStepSafeIndAddrs.pInf, witStepSafeIndAddrs.pChk,
    witStepSafeIndAddrs.pEs, witStepSafeIndAddrs.pEt, witStepSafeIndAddrs.pDeq, b]
  let w2 := [witEnvRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
  let w3 := [0#64, 1#64, 1#64, 0#64, 0#64, pSort]
  let w4 :=
    [witStRaw, 0#64, b + 192#64, 0#64, 0#64, pSort, pSort, 0#64, 0#64, 0#64, 100#64, 100#64, 0#64]
  let w5 :=
    [witStRaw, 0#64, 0#64, 0#64, 0#64, b + 448#64, pMut, pSort, pSort, 0#64, 100#64, 100#64, 0#64]
  let w6 := [0#64, 1#64, 1#64, 0#64, 0#64, 0#64, pSort, 0#64]
  let ws := w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6
  have hlen : ws.length = 64 := by simp [ws, w0, w1, w2, w3, w4, w5, w6]
  have hStep : ∀ {p : BitVec 64} {xs ys : List (BitVec 64)} {n : Nat} {R : Mem 64 → Prop}
      {m : Mem 64}, xs.length * 8 = n → (array64 p (xs ++ ys) ⋆ R) m →
      (array64 p xs ⋆ (array64 (p + BitVec.ofNat 64 n) ys ⋆ R)) m := fun {p xs ys _ _ _} hn h => by
    subst hn; fperm (sep_mono (P := array64 p (xs ++ ys))
      (P' := array64 p xs ⋆ array64 (p + BitVec.ofNat 64 (xs.length * 8)) ys)
      (fun _ => array64_split_w) h)
  have h1 := hStep (xs := w0) (ys := w1) (n := 40) (by simp [w0]) <|
    hStep (xs := w0 ++ w1) (ys := w2) (n := 96) (by simp [w0, w1]) <|
    hStep (xs := w0 ++ w1 ++ w2) (ys := w3) (n := 192) (by simp [w0, w1, w2]) <|
    hStep (xs := w0 ++ w1 ++ w2 ++ w3) (ys := w4) (n := 240) (by simp [w0, w1, w2, w3]) <|
    hStep (xs := w0 ++ w1 ++ w2 ++ w3 ++ w4) (ys := w5) (n := 344) (by simp [w0, w1, w2, w3, w4]) <|
    by
      have h6 := array64_split_w (xs := w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5) (ys := w6)
        (array64_bytes b ws (by rw [hlen]; decide))
      rwa [show (w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5).length * 8 = 448 by
        simp [w0, w1, w2, w3, w4, w5]] at h6
  have ha := BitVec.add_assoc (n := 64)
  have hZp : ∀ {q : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}, (cell64 q 0#64 ⋆ R) m →
      (cell (t := i32) q 0#32 ⋆ cell (t := i32) (q + 4#64) 0#32 ⋆ R) m := fun {q _ _} h => by
    fperm (sep_mono (P := cell64 q 0#64)
      (P' := cell (t := i32) q 0#32 ⋆ cell (t := i32) (q + 4#64) 0#32)
      (fun _ => cell64_zero_to_i32_pair) h)
  refine ⟨(bytes64 ws).At b, ?_, ⟨bytes64 ws, by rw [bytes64_length, hlen], rfl⟩⟩
  unfold witStructs512Mem
  exact sep_mono_6 (by fperm h1 : (array64 b w0 ⋆ array64 (b + 40#64) w1 ⋆ array64 (b + 96#64) w2 ⋆
      array64 (b + 192#64) w3 ⋆ array64 (b + 240#64) w4 ⋆ array64 (b + 344#64) w5 ⋆
      array64 (b + 448#64) w6) _)
    (fun _ h => by
      dsimp only [w0] at h; simp only [array64_cons, array64_nil, sep_emp, ha] at h
      have h' := hZp (q := b + 32#64) (by fperm h)
      rw [show b + 32#64 + 4#64 = b + 36#64 by bv_omega] at h'; unfold lkSfCtxMem; fperm h')
    (fun _ h => by dsimp only [w1] at h; simp only [array64_cons, array64_nil, sep_emp, ha] at h
                   unfold lkSfIndTcOpsMem; simp only [ha]; fperm h)
    (fun _ h => by
      dsimp only [w2] at h; simp only [array64_cons, array64_nil, sep_emp, ha] at h
      have hB := hZp (q := b + 168#64) (by fperm (hZp (q := b + 160#64) (by fperm h)))
      rw [show b + 160#64 + 4#64 = b + 164#64 by bv_omega,
        show b + 168#64 + 4#64 = b + 172#64 by bv_omega] at hB
      unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; simp only [ha]; fperm hB)
    (fun _ h => by
      dsimp only [w3] at h; simp only [array64_cons, array64_nil, sep_emp, ha] at h
      have h' := hZp (q := b + 192#64) (by fperm h)
      unfold lkSfWpTriggerMem; simp only [ha] at h' ⊢; fperm h')
    (fun _ h => by dsimp only [w4] at h; simp only [array64_cons, array64_nil, sep_emp, ha] at h
                   unfold lkSfModeVCtxMem; simp only [ha]; fperm h)
    (fun _ h => by dsimp only [w5] at h; simp only [array64_cons, array64_nil, sep_emp, ha] at h
                   unfold lkSfNativeBinCtxMem; simp only [ha]; fperm h)
private theorem wit_glue_mem_exists :
    ∃ (pDecl pSort pSlots pMut : BitVec 64) (st : DecodeSt) (m : Mem 64) (Rsl : Mem 64 → Prop),
      let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      let roots := bagAdd (bagSingle pDecl) (bagSingle pSort)
      pSlots ≠ 0#64 ∧ pSlots + 40#64 ≠ 0#64 ∧
      sfSafeEnvInv st witEnvRaw LkDecodeEnvData.empty ∧ sfSafeTcInv st witStRaw witEnvRaw td0 ∧
      sfSafeMvTcInv st witStRaw witEnvRaw td0 ∧ LiveDeclIn st.1 pDecl (.inductDecl [] 0 [] false) ∧
      LiveExprIn st.1 pSort (.sort .zero) ∧ LiveNatIn st.1 1#64 0 ∧
      HeapReach st.1 (fun q => 0 < roots q) pDecl ∧ HeapReach st.1 (fun q => 0 < roots q) 1#64 ∧
      (lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td0.bag roots)) ⋆
       LkDecodeEnvData.empty.mem st witEnvRaw ⋆ td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆
       witStructs512Mem pSlots pSort pMut ⋆ array64 pMut [pSort] ⋆ Rsl) m := by
  obtain ⟨pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots, regs, m0,
    hDs0, hDsAl, _, _, _, _, _, _, hS0, hSAl, hSns, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hSl0, _, _, hSlLt, hNd7, _, _, hm0⟩ := wit_base_9reg_heap
  have hDsNs : isTaggedScalar pDs = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change pDs.toNat % 2 = 0; omega
  have hSl40 : pSlots + 40#64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hNd7
  rcases hNd7 with ⟨⟨hDM, hDS, hDC, hDA, hDX, hDL⟩, ⟨hMS, hMC, hMA, hMX, hML⟩,
    ⟨hSC, hSA, hSX, hSL⟩, ⟨hCA, hCX, hCL⟩, ⟨hAX, hAL⟩, hXL⟩
  let H : LkHeapMap := (LkHeapMap.empty.insert pDs witEmptyIndObj128).insert pSort witSort0Obj
  let raw5 : AllocMap := ((((AllocMap.empty.insert pMut 16).insert pCval 32).insert
    pAxVal 32).insert pAxDecl 16).insert pSlots 512
  let st : DecodeSt := (H, raw5)
  let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
  let rm2 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 2, liveMpzLimbs := 0, oomDrops := 0 }
  obtain ⟨_, hDeclM, hDeclR⟩ := ctorObj_mem_bytes_w (p := pDs) (hdr := witEmptyIndObj128.hdr)
    (cap := 128) (objs := [1#64, 1#64, 1#64]) (sc := [0]) (by decide) (by decide)
  obtain ⟨_, hSortM, hSortR⟩ := ctorObj_mem_bytes_w (p := pSort) (hdr := witSort0Obj.hdr)
    (cap := 32) (objs := [1#64]) (sc := scalarToBytes i64 (LkExpr.sort .zero).data) (by decide)
    (by decide)
  obtain ⟨_, hRmM, hRmR⟩ := rtMeta_mem_bytes_w witRt rm2
  obtain ⟨_, hEnvM, hEnvR⟩ :=
    envStruct_mem_bytes_w witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64
  obtain ⟨_, hTdM, hTdR⟩ :=
    tcInit_mem_bytes_w st witStRaw witRt witEnvRaw 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
  obtain ⟨_, hStrM, hStrR⟩ := wit_structs_512_w pSlots pSort pMut
  have hShM : (array64 pMut [pSort] ⋆ region (pMut + 8#64) 8)
      ((bytes64 [pSort, 0#64]).At pMut) := by
    have hA := array64_bytes pMut [pSort, 0#64] (by simp)
    rw [array64_cons, array64_cons, array64_nil, sep_emp] at hA
    fperm (sep_mono (P := cell64 (pMut + 8#64) 0#64) (P' := region (pMut + 8#64) 8)
      (fun _ hc => ⟨scalarToBytes i64 0#64, scalarToBytes_length i64 _, hc.symm⟩)
      (by rw [array64_cons, array64_nil, sep_emp]; fperm hA :
        (cell64 (pMut + 8#64) 0#64 ⋆ array64 pMut [pSort]) ((bytes64 [pSort, 0#64]).At pMut)))
  obtain ⟨_, hm1⟩ := region_replace_w (by fperm hm0) _ hDeclM hDeclR
  obtain ⟨_, hm2⟩ := region_replace_w (by fperm hm1) _ hSortM hSortR
  obtain ⟨_, hm3⟩ := region_replace_w (by fperm hm2) _ hRmM hRmR
  obtain ⟨_, hm4⟩ := region_replace_w (by fperm hm3) _ (LkDecodeEnvData.empty_mem st hEnvM) hEnvR
  obtain ⟨_, hm5⟩ := region_replace_w (by fperm hm4) _ hTdM hTdR
  obtain ⟨_, hm6⟩ := region_replace_w (by fperm hm5) _ hStrM hStrR
  obtain ⟨m7, hm7⟩ := region_replace_w (by fperm hm6) ((bytes64 [pSort, 0#64]).At pMut) hShM
    ⟨bytes64 [pSort, 0#64], by simp [bytes64_length], rfl⟩
  have hHs : H pSort = some witSort0Obj := by simp [H, LkHeapMap.insert]
  have hHd : H pDs = some witEmptyIndObj128 := by simp [H, LkHeapMap.insert, hDS]
  let live7 : AllocMap := (((((AllocMap.empty.insert pDs 128).insert pMut 16).insert
    pSort 32).insert pCval 32).insert pAxVal 32).insert pAxDecl 16 |>.insert pSlots 512
  have hDomH : ∀ q, (∃ o, H q = some o) ↔ q ∈ [pSort, pDs] := fun q => by
    dsimp only [H, LkHeapMap.insert]; by_cases h1 : q = pSort; · subst h1; simp
    by_cases h2 : q = pDs; · subst h2; simp [h1]
    simp [h1, h2, LkHeapMap.empty]
  have hRawIn : ∀ p cap, raw5 p = some cap → live7 p = some cap := fun p cap h => by
    dsimp only [raw5, live7, AllocMap.insert] at h ⊢
    by_cases h1 : p = pSlots; · subst h1; simpa using h
    by_cases h2 : p = pAxDecl; · subst h2; simpa [h1] using h
    by_cases h3 : p = pAxVal; · subst h3; simpa [h1, h2] using h
    by_cases h4 : p = pCval; · subst h4; simpa [h1, h2, h3] using h
    by_cases h5 : p = pMut; · subst h5; simpa [h1, h2, h3, h4, hMS] using h
    simp [h1, h2, h3, h4, h5, AllocMap.empty] at h
  have hObjWf : ∀ q o, (H q = some o ∨ LkHeapMap.empty q = some o) →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
      live7 q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
      (∀ lp lc, o.pay.mpzBuf? = some (lp, lc) → False) := fun q o hqo => by
    rcases hqo with hq | hq
    · have hm := (hDomH q).mp ⟨o, hq⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [hHs] at hq; cases hq
        have hsc : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
          scalarToBytes_length i64 _
        exact ⟨hS0, hSns, hSAl, by decide,
          by simp [live7, AllocMap.insert, witSort0Obj, hSL, hSX, hSA, hSC],
          ⟨by decide, by decide, by decide, by simp [witSort0Obj, hsc], by decide⟩,
          by simp [LkObjCsSzWf, witSort0Obj, hsc], fun _ _ h => by cases h⟩
      · rw [hHd] at hq; cases hq
        exact ⟨hDs0, hDsNs, hDsAl, by decide,
          by simp [live7, AllocMap.insert, witEmptyIndObj128, hDL, hDX, hDA, hDC, hDS, hDM],
          ⟨by decide, by decide, by simp [lkMaxCtorNumObjs], by decide, by decide⟩,
          by simp [LkObjCsSzWf, witEmptyIndObj128], fun _ _ h => by cases h⟩
    · cases hq
  let w : LkDecodeZoneData witRt H LkHeapMap.empty [] raw5 0 AllocMap.empty :=
    { regs := regs, live := live7, rm := rm2, addrs := [pSort, pDs], dsRest := [], dsCapBytes := 0
    , nd := by simp [Ne.symm hDS], qnd := List.nodup_nil, disjHQ := fun _ => Or.inr rfl
    , domH := hDomH, domQ := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
    , delLen := rfl, delLe := Nat.le_refl 0, liveObjs := rfl
    , cap0 := fun _ => ⟨rfl, rfl, rfl⟩, capPos := fun h => absurd h (Nat.lt_irrefl 0)
    , rawInLive := hRawIn, popInLive := fun _ _ h => (by cases h), rawDisjPop := fun _ _ _ => rfl
    , rawDisj := (fun p _ h => ⟨by
        have hpS : p ≠ pSort := fun heq => by
          subst heq
          simp [raw5, AllocMap.insert, AllocMap.empty, hSL, hSX, hSA, hSC, Ne.symm hMS] at h
        have hpD : p ≠ pDs := fun heq => by
          subst heq; simp [raw5, AllocMap.insert, AllocMap.empty, hDL, hDX, hDA, hDC, hDM] at h
        simp [H, LkHeapMap.insert, LkHeapMap.empty, hpS, hpD],
        rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0),
        fun q o lc hqo hmpz => (hObjWf q o hqo).2.2.2.2.2.2.2 p lc hmpz⟩)
    , objWf := fun q o hqo => let ⟨a, b, c, d, e, f, g, h⟩ := hObjWf q o hqo
        ⟨a, b, c, d, e, f, g, fun lp lc hm => False.elim (h lp lc hm)⟩
    , mpzWf := (fun q o _ _ _ _ _ hqo hmpz => by
        rcases hqo with hq | hq
        · have hm := (hDomH q).mp ⟨o, hq⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> (try rw [hHs] at hq) <;> (try rw [hHd] at hq) <;>
            cases hq <;> cases hmpz
        · cases hq)
    , liveDom := (fun q => ⟨(fun hlv => by
        dsimp only [live7, AllocMap.insert] at hlv
        by_cases h1 : q = pSlots
        · subst h1; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨512, by simp [raw5]⟩)))
        by_cases h2 : q = pAxDecl
        · subst h2
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨16, by simp [raw5, AllocMap.insert, hXL]⟩)))
        by_cases h3 : q = pAxVal
        · subst h3
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨32, by simp [raw5, AllocMap.insert, hAL, hAX]⟩)))
        by_cases h4 : q = pCval
        · subst h4; exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨32, by simp [raw5, AllocMap.insert, hCL, hCX, hCA]⟩)))
        by_cases h5 : q = pSort; · exact Or.inl (by simp [h5])
        by_cases h6 : q = pMut
        · subst h6; exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨16, by simp [raw5, AllocMap.insert, hML, hMX, hMA, hMC]⟩)))
        by_cases h7 : q = pDs; · exact Or.inl (by simp [h7])
        simp [h1, h2, h3, h4, h5, h6, h7, AllocMap.empty] at hlv),
      (fun h => by
        rcases h with hmem | h | ⟨h0, _⟩ | ⟨cap, hraw⟩ | ⟨_, h⟩ | ⟨q0, o, lc, hqo, hmpz⟩
        · obtain ⟨o, ho⟩ := (hDomH q).mpr hmem; exact ⟨o.cap, (hObjWf q o (Or.inl ho)).2.2.2.2.1⟩
        · cases h
        · exact absurd h0 (Nat.lt_irrefl 0)
        · exact ⟨cap, hRawIn q cap hraw⟩
        · cases h
        · exact False.elim ((hObjWf q0 o hqo).2.2.2.2.2.2.2 q lc hmpz))⟩) }
  have h1S : pSort ≠ 1#64 := fun heq => by subst heq; simp [isTaggedScalar] at hSns
  have h1D : pDs ≠ 1#64 := fun heq => by subst heq; simp [isTaggedScalar] at hDsNs
  let Rsl : Mem 64 → Prop :=
    region (pMut + 8#64) 8 ⋆ region pCval 32 ⋆ region pAxVal 32 ⋆ region pAxDecl 16
  have hInvM : (lkDecodeModel.inv witRt st (bagAdd (bagSingle pDs) (bagSingle pSort)) ⋆
      (LkDecodeEnvData.empty.mem st witEnvRaw ⋆ td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆
       witStructs512Mem pSlots pSort pMut ⋆ array64 pMut [pSort] ⋆ Rsl)) m7 := by
    refine sep_mono (P := w.mem) (fun _ hwm => ⟨w, fun q hq => by
      dsimp only [bagAdd, bagSingle] at hq
      by_cases hd : q = pDs; · subst hd; exact Or.inr (Or.inr ⟨witEmptyIndObj128, hHd⟩)
      by_cases hs : q = pSort; · subst hs; exact Or.inr (Or.inr ⟨witSort0Obj, hHs⟩)
      simp [hd, hs] at hq, fun q o hq c hc => by
      have hm := (hDomH q).mp ⟨o, hq⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      dsimp only [st] at hq
      rcases hm with rfl | rfl
      · rw [hHs] at hq; cases hq; simp [witSort0Obj, LkObjPayload.children] at hc; subst hc
        exact Or.inr (Or.inl (by decide))
      · rw [hHd] at hq; cases hq; simp [witEmptyIndObj128, LkObjPayload.children] at hc
        rcases hc with rfl | rfl | rfl <;> exact Or.inr (Or.inl (by decide)), fun q eo hq => by
      have hm := (hDomH q).mp ⟨eo, hq⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      dsimp only [st] at hq
      rcases hm with rfl | rfl
      · rw [hHs] at hq; cases hq; right; simp [st, w, internalRefsAux, hHs, hHd, witSort0Obj,
          witEmptyIndObj128, LkObjPayload.children, countPtr, bagAdd, bagSingle, Ne.symm hDS,
          Ne.symm h1S]
      · rw [hHd] at hq; cases hq; right; simp [st, w, internalRefsAux, hHs, hHd, witSort0Obj,
          witEmptyIndObj128, LkObjPayload.children, countPtr, bagAdd, bagSingle, hDS,
          Ne.symm h1D], hwm⟩) ?_
    dsimp only [LkDecodeZoneData.mem, w, rm2, lkDelStackMem, lkHeapObjsMem, Rsl]
    rw [hHs, hHd]; simp only [↓reduceIte, sep_emp]; fperm hm7
  have hInvSc := lkDecodeInv_add_scalar1 hInvM
  rw [← show bagAdd LkDecodeEnvData.empty.bag (bagAdd td0.bag (bagAdd (bagSingle pDs)
      (bagSingle pSort))) = bagAdd (bagSingle 1#64) (bagAdd (bagSingle pDs) (bagSingle pSort)) by
    funext q; dsimp only [td0, LkDecodeEnvData.empty, LkDecodeEnvData.bag, bagOfEnvSlots,
      LkDecodeTcStateData.init, LkDecodeTcStateData.bag, LkDecodeExprMapData.empty,
      LkDecodeExprPsetData.empty, LkDecodeExprMapData.bag, LkDecodeExprPsetData.bag,
      bagOfExprMapSlots, bagOfExprPsetSlots, bagAdd, bagEmpty]; omega] at hInvSc
  have hTcInv : sfSafeTcInv st witStRaw witEnvRaw td0 := by
    refine ⟨by decide, by decide, ⟨.anonymous, by decide, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
  refine ⟨pDs, pSort, pSlots, pMut, st, m7, Rsl, hSl0, hSl40,
    ⟨by decide, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩,
    hTcInv, sfSafeTcInv_to_sfSafeMvTcInv (by decide) hTcInv,
    ⟨1#64, 1#64, 1#64, ⟨hDs0, hDsNs, Or.inl ⟨witEmptyIndObj128, hHd, rfl, rfl, rfl⟩⟩, rfl,
      Or.inl (Or.inl ⟨by simp [lkMaxSmallNat], by simp [lkBox]⟩), rfl⟩,
    ⟨1#64, ⟨hS0, hSns, Or.inl ⟨witSort0Obj, hHs, rfl, rfl, rfl⟩⟩, rfl, by
      unfold LkLevel.DepthBounded; decide⟩,
    Or.inl (Or.inl ⟨by simp [lkMaxSmallNat], by simp [lkBox]⟩),
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; rw [ite_eq_left rfl]; omega),
    TwoZoneReach.step (TwoZoneReach.root (p := pSort)
      (by dsimp only [bagAdd, bagSingle]; rw [ite_eq_left rfl]; omega))
      (Or.inl ⟨3, [1#64], scalarToBytes i64 (LkExpr.sort .zero).data,
        ⟨hS0, hSns, Or.inl ⟨witSort0Obj, hHs, rfl, rfl, rfl⟩⟩, by simp⟩), by fperm hInvSc⟩

/-! ## 4. Zero-Hypothesis (`isForall = false`) Master Witness Firing Bridge 1 + Bridge 2 -/
private theorem witPG_has_all :
    witProofGateEnv.Has "lk_sf_mk_expected_cs_type" witMvExpSpec ∧
    witProofGateEnv.Has "lk_sf_nb_mk_expected_type" witNbExpSpec ∧
    witProofGateEnv.Has "lk_env_const_proof_fastpath" witFpSpec ∧
    witProofGateEnv.Has "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) ∧
    (witProofGateEnv.Has "c0_mheap_malloc" c0MheapMallocSpec ∧
      witProofGateEnv.Has "c0_mheap_free" c0MheapFreeSpec) ∧
    (witProofGateEnv.Has "lk_tc_init" lkTcInitSpec ∧
      witProofGateEnv.Has "lk_tc_destroy" lkTcDestroyExtSpec) ∧
    (witProofGateEnv.Has "lk_list_nil" lkSfListNilSpec ∧
      witProofGateEnv.Has "lk_tc_check" witGlueCore.S_tcCheck) ∧
    (witProofGateEnv.Has "lk_tc_is_def_eq" witGlueCore.S_tcIsDefEq ∧
      witProofGateEnv.Has "lk_dec" lkDecReachSpec) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (unfold witProofGateEnv; envCons_has)
attribute [local irreducible] witProofGateEnv witGlueCore witGlueCoreSnap
public section
/-- Master `0`-hypothesis (`isForall = false`) witness on a single concrete real-mapped `Mem 64`
(via `c0MultiHeapMod` in `wit_base_9reg_heap`, `0` mocks) firing BOTH Bridge 1 (`sfCanonΓ3aIndPre`
`"lk_env_add_inductive"` via `sfTcCoreTotalSafe_of_tc4_and_addInd`) and Bridge 2 (compiled
`lk_sf_mode_v_check_proof.body` and `lk_sf_nb_check_proof.body` with `werr0 := 0#32` pinned!). -/
theorem nv_safeAddIndGlue_zero_hyp :
    ∃ (pDecl pSort pSlots pMut : BitVec 64) (m : Mem 64),
      let roots := bagAdd (bagSingle pDecl) (bagSingle pSort)
      (∃ (S_ind : Spec [i64, i64, i64, i64, i64] [i32]),
        (sfCanonΓ3aIndPre witGlueL1Mod witGlueL2PlainMod witGlueL2Mod id witGlueSemL2 false
          witStepSafeRo).Has "lk_env_add_inductive" S_ind ∧
        S_ind (witRt, 0#64, witEnvRaw, pDecl, pSlots + 40#64, ()) m
          (fun (_, ()) m' =>
            ∃ (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
              (innerErr : BitVec 32) (F1 : Mem 64 → Prop),
              sfSafeEnvInv st' witEnvRaw ed' ∧
              (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd td'.bag (bagAdd ed'.bag roots))) ⋆
               td'.mem st' witStRaw witRt 0#64 witEnvRaw ⋆ ed'.mem st' witEnvRaw ⋆
               lkSfCtxMem pSlots witStRaw 0#64 100#64 100#64 innerErr 0#32 ⋆
               lkSfIndTcOpsMem (pSlots + 40#64) witStepSafeIndAddrs.pWhnf witStepSafeIndAddrs.pInf
                 witStepSafeIndAddrs.pChk witStepSafeIndAddrs.pEs witStepSafeIndAddrs.pEt
                 witStepSafeIndAddrs.pDeq pSlots ⋆ F1) m') (fun _ _ _ _ => False)) ∧
      Func.wpRoInd witStepSafeRo witProofGateEnv sfBotCodeSpec lk_sf_mode_v_check_proof.body
        (witRt, pSlots + 96#64, pSlots + 240#64, ()) m
        (fun (prfOk, ()) m' =>
          ∃ (werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag) (mvTc' : LkDecodeTcStateData)
            (mvEnv' : BitVec 64) (F2 : Mem 64 → Prop),
            sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty ∧
            sfSafeMvTcInv st' witStRaw mvEnv' mvTc' ∧
            (prfOk ≠ 0#32 → werr' = 0#32 ∧ lkDecodeModel.den st' 1#64 (.nat 0)) ∧
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag (bagAdd mvTc'.bag roots))) ⋆
             TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
               0#64 0#64 0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆
             LkDecodeEnvData.empty.mem st' witEnvRaw ⋆ mvTc'.mem st' witStRaw witRt 0#64 mvEnv' ⋆
             lkSfWpTriggerMem (pSlots + 192#64) 0#32 0#32 1#64 1#64 0#64 0#64 pSort ⋆
             lkSfModeVCtxMem (pSlots + 240#64) witStRaw 0#64 (pSlots + 192#64) 0#64 0#64 pSort pSort
               0#64 0#64 0#64 100#64 100#64 0#64 ⋆ F2) m') (fun _ _ _ _ => False) ∧
      Func.wpRoInd witStepSafeRo witProofGateEnv sfBotCodeSpec lk_sf_nb_check_proof.body
        (witRt, pSlots + 96#64, pSlots + 344#64, ()) m
        (fun (prfOk, ()) m' =>
          ∃ (werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag) (mvTc' : LkDecodeTcStateData)
            (mvEnv' : BitVec 64) (F3 : Mem 64 → Prop),
            sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty ∧
            sfSafeMvTcInv st' witStRaw mvEnv' mvTc' ∧
            (prfOk ≠ 0#32 → werr' = 0#32 ∧ lkDecodeModel.den st' 1#64 (.nat 0)) ∧
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag (bagAdd mvTc'.bag roots))) ⋆
             TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
               0#64 0#64 0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆
             LkDecodeEnvData.empty.mem st' witEnvRaw ⋆ mvTc'.mem st' witStRaw witRt 0#64 mvEnv' ⋆
             lkSfNativeBinCtxMem (pSlots + 344#64) witStRaw 0#64 0#64 0#64 0#64 (pSlots + 448#64)
               pMut pSort pSort 0#64 100#64 100#64 0#64 ⋆
             array64 (pSlots + 448#64) [0#64, 1#64, 1#64, 0#64, 0#64, 0#64, pSort, 0#64] ⋆
             array64 pMut [pSort] ⋆ F3) m') (fun _ _ _ _ => False) := by
  obtain ⟨pDecl, pSort, pSlots, pMut, st, m, Rsl, hSl0, hSl40, hEnv, hTc, hMvTc, hDecl, hSort,
    hNat0, hRDecl, hRNat0, hm⟩ := wit_glue_mem_exists
  unfold witStructs512Mem at hm
  obtain ⟨hMvE, hNbE, hFp, hSync, ⟨hMal, hFree⟩, ⟨hTci, hTcd⟩, ⟨hNil, hChk⟩, ⟨hDeq, hDec⟩⟩ :=
    witPG_has_all
  have hRSortAll : HeapReach st.1 (fun q => 0 < bagAdd LkDecodeEnvData.empty.bag
      (bagAdd (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).bag
        (bagAdd (bagSingle pDecl) (bagSingle pSort))) q) pSort :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; rw [ite_eq_left rfl]; omega)
  have hRSortEnv : HeapReach st.1 (fun q => 0 < bagAdd LkDecodeEnvData.empty.bag
      (bagAdd (bagSingle pDecl) (bagSingle pSort)) q) pSort :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; rw [ite_eq_left rfl]; omega)
  refine ⟨pDecl, pSort, pSlots, pMut, m,
    ⟨witGlueCoreSnap.S_envAddInd, witGlueCoreSnap.hAddIndHas,
      witGlueCoreSnap.hAddIndSafe (envRaw := witEnvRaw) (indSt := witStRaw) (indCtx := pSlots)
        (indOps := pSlots + 40#64) (iAddrs := witStepSafeIndAddrs) (by decide) hSl0 hSl40 hEnv hTc
        hDecl hRDecl (by rw [show bagAdd (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw
          0#64)).bag (bagAdd LkDecodeEnvData.empty.bag (bagAdd (bagSingle pDecl)
          (bagSingle pSort))) = bagAdd LkDecodeEnvData.empty.bag (bagAdd (LkDecodeTcStateData.init
          1#64 (lkTcEnvVerTag witEnvRaw 0#64)).bag (bagAdd (bagSingle pDecl) (bagSingle pSort))) by
          funext q; dsimp only [bagAdd]; omega]; fperm hm)
        fun _ innerErr st' ex' ed' td' m' _ hEnv' hm' =>
          ⟨st', ex', ed', td', innerErr, _, hEnv', hm'⟩⟩,
    lk_sf_mode_v_check_proof_compiled_total_safe witStepSafeRo witProofGateEnv sfBotCodeSpec
      witGlueCore witDeqAfterChkSafe (S_eq := witExprEqSpec)
      (fun _ _ _ _ _ _ h hi => hi _ _ h) (fun _ _ _ h hQ => hQ _ _ h)
      hMvE hFp hSync hMal hFree hTci hTcd hNil hChk hDeq hDec
      (by decide) hEnv hMvTc (fun _ => ⟨hSort, hRSortAll⟩) (fun _ => ⟨hSort, hRSortAll⟩)
      hNat0 hNat0 hSort hRNat0 hRNat0 hRSortEnv (by fperm hm)
      fun _ werr' st' ex' mvTc' mvEnv' m' _ hEnv' hMvTc' hOk hm' =>
        ⟨werr', st', ex', mvTc', mvEnv', _, hEnv', hMvTc', fun h => ⟨(hOk h).1, (hOk h).2.1⟩, hm'⟩,
    lk_sf_nb_check_proof_compiled_total_safe witStepSafeRo witProofGateEnv sfBotCodeSpec
      witGlueCore witDeqAfterChkSafe (S_eq := witExprEqSpec)
      (fun _ _ _ _ _ _ h hi => hi _ _ h) (fun _ _ _ h hQ => hQ _ _ h)
      hNbE hFp hSync hMal hFree hTci hTcd hNil hChk hDeq hDec
      (idx := 0) (shW := [pSort]) (by simp)
      (by decide) hEnv hMvTc (fun _ => ⟨hSort, hRSortAll⟩) hSort hRSortAll hSort hRSortAll
      hNat0 hNat0 hSort hRNat0 hRNat0 hRSortEnv (by fperm hm)
      fun _ werr' st' ex' mvTc' mvEnv' m' _ hEnv' hMvTc' hOk hm' =>
        ⟨werr', st', ex', mvTc', mvEnv', _, hEnv', hMvTc', fun h => ⟨(hOk h).1, (hOk h).2.1⟩, hm'⟩⟩
end
-- Compile-time `isForall = false` (`0`-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let some info := (← Lean.getEnv).find? ``nv_safeAddIndGlue_zero_hyp | throwError "missing witness"
  if info.type.isForall then throwError "master witness must be 0-hyp (`isForall = false`)"
/-! ## 5. Direct `#assert_std3` Guard on 100% of Public Declarations -/
#assert_std3 witGlueL1Mod
#assert_std3 witGlueL2PlainMod
#assert_std3 witGlueL2Mod
#assert_std3 witGlueSemL2
#assert_std3 witProofGateEnv
#assert_std3 nv_safeAddIndGlue_zero_hyp
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueWitness
