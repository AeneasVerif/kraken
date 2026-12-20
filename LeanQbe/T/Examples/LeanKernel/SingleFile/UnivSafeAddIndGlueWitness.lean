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
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-! # Concrete Finite-`Mem 64` Non-Vacuity Witness (`SingleFile/UnivSafeAddIndGlueWitness`)
Zero-hypothesis (`isForall = false`), 100% arch-free (`0` ISA imports), `<= std3` witness on a
single real-mapped `c0MultiHeapMod` heap (`wit_base_9reg_heap`, with empty 33,500 B regions
refuting `MultiMayOom` for real `c0_mheap_malloc(120)`) and real compiled C0 bodies
(`lk_env_add_inductive`, `lk_sf_mode_v_check_proof.body`, `lk_sf_nb_check_proof.body`), paired
with abstract TC/precheck boundary specs (`witTcCheckSpec` [`lkIncSpec`-backed non-null],
`witTcIsDefEqSpec` [`1#32`], `witOom*Spec`, `witGlueL2Mod`, plus `witAcceptMkExpSpec` in the
explicit accept conjuncts). Fires:
1. Bridge 1 (`sfTcCoreTotalSafe_of_tc4_and_addInd` -> `sfCanonΓ3aIndPre` `"lk_env_add_inductive"`
   on the compiled precheck/OOM rejection path; `#64 UnivAddIndTotalSafeWitness` covers full core
   inductive state execution).
2. Bridge 2a & 2b (`lk_sf_mode_v_check_proof_compiled_total_safe` &
   `lk_sf_nb_check_proof_compiled_total_safe`, `werr0 := 0#32`).
3. Bridge 2c & 2d (explicit non-vacuous `lk_tc_check -> lk_tc_is_def_eq -> prfOk = 1#32` ACCEPT
   path on BOTH compiled `lk_sf_mode_v_check_proof.body` and `lk_sf_nb_check_proof.body`, proving
   `prfOk = 1#32 ∧ werr' = 0#32 ∧ lkDecodeModel.den st' pSort (.expr (.sort .zero)) ∧
   lkDecodeModel.den st' 1#64 (.nat 0)`). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap Runtime.LeanObj
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap (not_mayOom_small_empty)
open Runtime.Spec Runtime.ProofsLeanObj Core.Spec Core.Expr Core.ProofsTwoZone Env.Decl Env.Spec
open Env.ProofsEnv Env.Std3CleanCacheWp Env.Inductive Env.InductiveWp4 Env.InductiveNested
open Env.InductiveNestedWp Env.InductiveNestedWp2 Env.InductiveNestedWp4 TypeChecker.State
open TypeChecker.LocalCtx TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
open Kernel Wp Wp2 NativeBinCb NativeBinWpCore FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Plain
open FullWpL3Plain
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
private def witTcCheckSpec : Spec [i64, i64, i64] [i64] :=
  fun (_, e, _, ()) m Q _ => lkCps lkIncSpec (e, ()) (fun () m' => Q (e, ()) m') m
private def witAcceptMkExpSpec (off : BitVec 64) : Spec [i64, i64, i64] [i64] :=
  fun (_, _, trBuf, ()) m Q _ =>
    ∃ (e : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (trBuf + off) e ⋆ R) m ∧
      lkCps lkIncSpec (e, ()) (fun () m' => Q (e, ()) m') m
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
def witProofGateAcceptEnv : Env :=
  envCons "lk_sf_mk_expected_cs_type" (witAcceptMkExpSpec 40#64) <|
  envCons "lk_sf_nb_mk_expected_type" (witAcceptMkExpSpec 48#64) <|
  witProofGateEnv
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
private theorem witTcCheck_safe {envRaw stRaw tcRaw mrd fuel e arg3 : BitVec 64}
    {safety : BitVec 32} {eV : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hE : sfSafeEnvInv st envRaw envData) (hT : sfSafeTcInv st stRaw envRaw td)
    (hLive : LiveExprIn st.1 e eV)
    (hm : (lkDecodeModel.inv witRt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
      sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td.mem st stRaw witRt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m)
    (hQ : ∀ (r : BitVec 64) (lh ln lp : BitVec 64) (ds er : BitVec 32)
        (lps' rd' mrd' fuel' : BitVec 64) (err' pad' : BitVec 32)
        (de1 de2 dnm hooks' nms' : BitVec 64)
        (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (err' = 0#32 ∧ r ≠ 0#64 → ∃ eOut, LiveExprIn st'.1 r eOut) →
      (lkDecodeModel.inv witRt st'
          (bagAdd ex' (bagAdd (bagOfOptPtr r) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
            (bagAdd td'.bag (bagAdd envData.bag rest))))) ⋆
       sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
       td'.mem st' stRaw witRt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
      Q (r, ()) m') :
    witTcCheckSpec (tcRaw, e, arg3, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [witTcCheckSpec, lkCps]
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .expr eV) hLive) (by fperm hm)
    fun st1 m1 hp1 _ hle1 hm1 => ?_
  have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc hm1).2.2.1
  have hp1On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp1
  have hE1 := sfSafeEnvInv_preserve hE
    (hp1On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h) hwf1
  have hT1 := sfSafeTcInv_preserve hT
    (hp1On.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h)
  have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envRaw) hp1.2)
    (by fperm hm1)
  have h2 := sep_mono (fun _ => tcMem_mono_gl (d := td) (stRaw := stRaw) (rt := witRt)
    (pool := 0#64) (envRaw := envRaw) hp1.2) (by fperm h1)
  have hsc := witTcAdd1 (by fperm h2 : (lkDecodeModel.inv witRt st1 _ ⋆ _) m1)
  have hbo : bagOfOptPtr e = bagSingle e := by
    unfold bagOfOptPtr; rw [ite_eq_right (liveExprIn_ne_zero_pg hLive)]
  have hbag : bagAdd bagEmpty (bagAdd (bagOfOptPtr e) (bagAdd (bagOfTcTmp 1#64 0#64 0#64 0#64)
      (bagAdd td.bag (bagAdd envData.bag rest)))) =
      bagAdd bagEmpty (bagAdd (bagOfTcTmp 1#64 0#64 0#64 0#64)
        (bagAdd (bagSingle e) (bagAdd td.bag (bagAdd envData.bag rest)))) := by
    rw [hbo]; funext q; dsimp only [bagAdd]; omega
  exact hQ e 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel 0#32 0#32 0#64 0#64 0#64 0#64
    (128#64 * 1024#64 * 1024#64) st1 bagEmpty td m1
    ⟨hp1On.mono (fun _ hq => bagAdd_pos_right hq) fun _ _ => trivial,
     fun p o _ ho => hle1 p o trivial ho⟩
    hE1 hT1 (fun _ => ⟨eV, liveExprIn_mono hle1 hLive⟩) (by rw [hbag]; fperm hsc)
private def witGlueCore :
    SfTcCoreTotalSafe witGlueL1Mod witGlueL2PlainMod witGlueL2Mod id witGlueSemL2 false
      witStepSafeRo witRt where
  S_tcCheck := witTcCheckSpec; S_tcEnsureSort := witTcCheckSpec
  S_tcIsProp := witTcIsPropSpec; S_tcIsDefEq := witTcIsDefEqSpec
  S_envAddInd := lkEnvAddInductiveMonoSpec witGlueΓc
  hChkM := fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ h hi => lkCps_mono lkIncSpec_mono h (fun _ _ hq => hi _ _ hq)
  hEsM := fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ h hi => lkCps_mono lkIncSpec_mono h (fun _ _ hq => hi _ _ hq)
  hIpM := fun _ _ _ _ _ _ h hi => hi _ _ h; hDeqM := fun _ _ _ _ _ _ h hi => hi _ _ h
  hAddIndM := lkEnvAddInductiveMonoSpec_mono witGlueΓc
  hChkHas := g2Has (by decide) witBase_has_all.1.1
  hEsHas := g2Has (by decide) witBase_has_all.1.2.1
  hIpHas := g2Has (by decide) witBase_has_all.1.2.2.1
  hDeqHas := g2Has (by decide) witBase_has_all.1.2.2.2
  hAddIndHas := sfCanonΓ3aIndPre_has_env_add_inductive_glue false witStepSafeRo witGlueΓc_sub
  hChkSafe := fun _ _ hE hT _ hLive _ _ _ hm hQ => witTcCheck_safe hE hT hLive hm hQ
  hEsSafe := fun _ _ hE hT _ hLive _ _ _ hm hQ => witTcCheck_safe hE hT hLive hm hQ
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

/-! ## 3. Concrete Real-Mapped `Mem 64` Runtime (`c0MultiHeapMod` via `wit_base_9reg_heap`) -/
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
    ∃ (pDecl pSort pSlots pMut : BitVec 64) (st : DecodeSt) (m : Mem 64) (Rsl : Mem 64 → Prop)
      (w : LkDecodeZoneData witRt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty),
      let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      let roots := bagAdd (bagSingle pDecl) (bagSingle pSort)
      pSlots ≠ 0#64 ∧ pSlots + 40#64 ≠ 0#64 ∧ ¬ MultiMayOom w.regs 120 ∧
      w.addrs = [pSort, pDecl] ∧ st.1 pSort = some witSort0Obj ∧
      st.1 pDecl = some witEmptyIndObj128 ∧ pDecl ≠ pSort ∧ pSort ≠ 0#64 ∧
      isTaggedScalar pSort = false ∧ pSort ≠ 1#64 ∧ pDecl ≠ 1#64 ∧
      sfSafeEnvInv st witEnvRaw LkDecodeEnvData.empty ∧ sfSafeTcInv st witStRaw witEnvRaw td0 ∧
      sfSafeMvTcInv st witStRaw witEnvRaw td0 ∧ LiveDeclIn st.1 pDecl (.inductDecl [] 0 [] false) ∧
      LiveExprIn st.1 pSort (.sort .zero) ∧ LiveNatIn st.1 1#64 0 ∧
      HeapReach st.1 (fun q => 0 < roots q) pDecl ∧ HeapReach st.1 (fun q => 0 < roots q) 1#64 ∧
      (w.mem ⋆ LkDecodeEnvData.empty.mem st witEnvRaw ⋆ td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆
       witStructs512Mem pSlots pSort pMut ⋆ array64 pMut [pSort] ⋆ Rsl) m ∧
      (lkDecodeModel.inv witRt st (bagAdd LkDecodeEnvData.empty.bag (bagAdd td0.bag roots)) ⋆
       LkDecodeEnvData.empty.mem st witEnvRaw ⋆ td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆
       witStructs512Mem pSlots pSort pMut ⋆ array64 pMut [pSort] ⋆ Rsl) m := by
  obtain ⟨pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots, regs, m0,
    hDs0, hDsAl, _, _, _, _, _, _, hS0, hSAl, hSns, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hSl0, _, _, hSlLt, hNd7, hReg1, _, hm0⟩ := wit_base_9reg_heap
  have hNoOom : ¬ MultiMayOom regs 120 := fun hoom => by
    obtain ⟨i, hi, _, _, hle⟩ := hReg1
    have hmo := hoom (regs[i]'hi) (List.getElem_mem hi); rw [hle] at hmo
    exact not_mayOom_small_empty (by decide) hmo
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
  have hmW : (w.mem ⋆ LkDecodeEnvData.empty.mem st witEnvRaw ⋆
      td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆ witStructs512Mem pSlots pSort pMut ⋆
      array64 pMut [pSort] ⋆ Rsl) m7 := by
    dsimp only [LkDecodeZoneData.mem, w, rm2, lkDelStackMem, lkHeapObjsMem, Rsl]
    rw [hHs, hHd]; simp only [↓reduceIte, sep_emp]; fperm hm7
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
          Ne.symm h1D], hwm⟩) (by fperm hmW)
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
  refine ⟨pDs, pSort, pSlots, pMut, st, m7, Rsl, w, hSl0, hSl40, hNoOom, rfl, hHs, hHd, hDS, hS0,
    hSns, h1S, h1D,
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
        ⟨hS0, hSns, Or.inl ⟨witSort0Obj, hHs, rfl, rfl, rfl⟩⟩, by simp⟩),
    hmW, by fperm hInvSc⟩

/-! ## 4. Non-Vacuous `prfOk = 1#32` Accept Path & Zero-Hypothesis Master Witness -/
private def witSort0Obj2 : LkHeapObj := { witSort0Obj with hdr := lkIncRcN witSort0Obj.hdr 1 }
private theorem witAcceptMkExpSpec_mono (off : BitVec 64) : SpecMono (witAcceptMkExpSpec off) :=
  fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨e, R, hm, hk⟩ hi =>
    ⟨e, R, hm, lkCps_mono lkIncSpec_mono hk fun _ _ h => hi _ _ h⟩
private theorem witFpSpec_mono : SpecMono witFpSpec := by
  rintro ⟨rt0, pool0, env0, po0, et0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
  refine scCps_mono lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hb : cv = 0#32 ∨ po0 = 0#64 ∨ (po0 &&& 1#64) ≠ 0#64 ∨
      et0 = 0#64 ∨ (et0 &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hb] at h1 ⊢
  refine scCps_mono (fun ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi => by
    dsimp only [lkObjTagSpec] at h ⊢
    by_cases hsc : isTaggedScalar p = true
    · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
    · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩)
    h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases ht4 : tg ≠ 4#32; · rw [ite_eq_left ht4] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right ht4] at h2 ⊢
  refine scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩)
    h2 fun ⟨us, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hu1 : us ≠ 1#64; · rw [ite_eq_left hu1] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hu1] at h3 ⊢
  refine scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩)
    h3 fun ⟨c, ⟨⟩⟩ m4 h4 => scCps_mono lkEnvFindCleanCinfoSpec_mono h4 fun ⟨ci, ⟨⟩⟩ m5 h5 => ?_
  dsimp only at h5 ⊢; by_cases hci : ci = 0#64; · rw [ite_eq_left hci] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right hci] at h5 ⊢
  refine scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩ hi =>
    ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h5 fun ⟨lps, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases hl1 : lps ≠ 1#64; · rw [ite_eq_left hl1] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right hl1] at h6 ⊢
  refine scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩ hi =>
    ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h6 fun ⟨cty, ⟨⟩⟩ m7 h7 =>
    scCps_mono lkScFastAppLitEqRoSpec_mono h7 fun ⟨feq, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases hfe : feq ≠ 0#32; · rw [ite_eq_left hfe] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hfe] at h8 ⊢
  by_cases hrt0 : rt0 = 0#64; · rw [ite_eq_left hrt0] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hrt0] at h8 ⊢; exact hi _ _ h8
private theorem wit_empty_env_mem_irrel (st1 st2 : DecodeSt) :
    LkDecodeEnvData.empty.mem st1 witEnvRaw = LkDecodeEnvData.empty.mem st2 witEnvRaw := rfl
private theorem wit_init_td_mem_irrel (st1 st2 : DecodeSt) :
    (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).mem st1 witStRaw witRt 0#64
      witEnvRaw =
    (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).mem st2 witStRaw witRt 0#64
      witEnvRaw := by
  funext m
  simp only [LkDecodeTcStateData.init, LkDecodeTcStateData.mem, LkDecodeExprMapData.empty,
    LkDecodeExprMapData.mem, LkDecodeExprPsetData.empty, LkDecodeExprPsetData.mem, ↓reduceIte]
private theorem wit_accept_post_init_step
    {pDs pSort wctx tcRaw : BitVec 64} {cap : Nat} {st6 : DecodeSt}
    {F : Mem 64 → Prop} {m7 : Mem 64} {Q : Post [i32]}
    (hS0 : pSort ≠ 0#64) (htcNe : tcRaw ≠ 0#64) (hge120 : 120 ≤ cap)
    (hSort6 : LiveExprIn st6.1 pSort (.sort .zero))
    (hLiveTc6 : lkDecodeModel.rawLive st6 tcRaw 120 cap)
    (hm7' : let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      let roots := bagAdd (bagSingle pDs) (bagSingle pSort)
      let rest6 := bagAdd (bagSingle pSort) roots
      let W := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#32 0#32 0#32 0#32 0#64 0#64
      (lkDecodeModel.inv witRt st6 (bagAdd td0.bag (bagAdd LkDecodeEnvData.empty.bag rest6)) ⋆
       sfTcMem tcRaw witStRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 100#64 0#32 0#32
         0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td0.mem st6 witStRaw witRt 0#64 witEnvRaw ⋆ LkDecodeEnvData.empty.mem st6 witEnvRaw ⋆
       (lkDecodeModel.rawSlack tcRaw 120 cap ⋆ W ⋆ F)) m7)
    (hQ : let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      let roots := bagAdd (bagSingle pDs) (bagSingle pSort)
      let W := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#32 0#32 0#32 0#32 0#64 0#64
      ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty →
        sfSafeMvTcInv st' witStRaw witEnvRaw td0 →
        lkDecodeModel.den st' pSort (.expr (.sort .zero)) →
        lkDecodeModel.den st' 1#64 (.nat 0) →
        (lkDecodeModel.inv witRt st'
            (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag (bagAdd td0.bag roots))) ⋆
         W ⋆ LkDecodeEnvData.empty.mem st' witEnvRaw ⋆
         td0.mem st' witStRaw witRt 0#64 witEnvRaw ⋆ F) m' → Q (1#32, ()) m') :
    lkCps witTcCheckSpec (tcRaw, pSort, 1#64, ()) (fun (infTy, ()) m8 =>
      ∃ (chkErr : BitVec 32) (Rc8 : Mem 64 → Prop),
        (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc8) m8 ∧
        if infTy = 0#64 ∨ chkErr ≠ 0#32 then
          let kFail (m8b : Mem 64) : Prop :=
            lkCps lkTcDestroyExtSpec (tcRaw, ()) (fun () m9 =>
            lkCps c0MheapFreeSpec (witRt, tcRaw, ()) (fun () m10 =>
              sfPropOomToWctx wctx chkErr m10 fun m11 =>
                lkCps lkDecReachSpec (witRt, pSort, ())
                  (fun _ m12 => Q (0#32, ()) m12) m11) m9) m8b
          if infTy ≠ 0#64 then
            lkCps lkDecReachSpec (witRt, infTy, ()) (fun _ m8b => kFail m8b) m8
          else kFail m8
        else lkCps witTcIsDefEqSpec (tcRaw, infTy, pSort, ()) (fun (deq, ()) m9 =>
          ∃ (deqErr : BitVec 32) (Rd9 : Mem 64 → Prop),
            (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd9) m9 ∧
          lkCps lkDecReachSpec (witRt, infTy, ()) (fun _ m10 =>
          lkCps lkTcDestroyExtSpec (tcRaw, ()) (fun () m11 =>
          lkCps c0MheapFreeSpec (witRt, tcRaw, ()) (fun () m12 =>
            if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
              sfPropOomToWctx wctx deqErr m12 fun m13 =>
                lkCps lkDecReachSpec (witRt, pSort, ())
                  (fun _ m14 => Q (0#32, ()) m14) m13
            else lkCps lkDecReachSpec (witRt, pSort, ())
                  (fun _ m13 => Q (1#32, ()) m13) m12) m11) m10) m9) m8) m7 := by
  let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
  let roots := bagAdd (bagSingle pDs) (bagSingle pSort)
  let rest6 := bagAdd (bagSingle pSort) roots
  let W := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    0#32 0#32 0#32 0#32 0#64 0#64
  -- Step 6: `witTcCheckSpec` runs real `lkIncSpec (pSort)` -> returns `infTy = pSort ≠ 0#64`!
  dsimp only [witTcCheckSpec, lkCps]; dsimp only at hm7'
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .expr (.sort .zero)) hSort6) (by fperm hm7')
    fun st7 m8 hp67 _ hle67 hm8 => ?_
  refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm8; fperm hm8, ?_⟩
  rw [ite_eq_right (by simp [hS0])]
  -- Step 7: `witTcIsDefEqSpec` returns `deq = 1#32` (`deqErr = 0#32`)!
  dsimp only [witTcIsDefEqSpec]
  refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm8; fperm hm8, ?_⟩
  -- Step 8: `lkDecReachSpec (witRt, pSort)` drops `infTy`!
  refine ⟨st7, bagAdd td0.bag (bagAdd LkDecodeEnvData.empty.bag rest6), _, by fperm hm8,
    fun _ st8 ex8 m10 hp78 hle78 hm10 => ?_⟩
  have hSort7 : LiveExprIn st7.1 pSort (.sort .zero) := liveExprIn_mono hle67 hSort6
  have hRSort7 : HeapReach st7.1
      (fun q => 0 < bagAdd td0.bag (bagAdd LkDecodeEnvData.empty.bag rest6) q) pSort :=
    TwoZoneReach.root (by dsimp only [rest6, roots, bagAdd, bagSingle]; rw [ite_eq_left rfl]; omega)
  have hSort8 : LiveExprIn st8.1 pSort (.sort .zero) :=
    liveExprIn_mono_on hle78 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRSort7 hSort7
  have hLiveTc8 : lkDecodeModel.rawLive st8 tcRaw 120 cap :=
    hp78.2 _ _ _ (hp67.2 _ _ _ hLiveTc6)
  -- Step 9: `lk_tc_destroy` + `c0_mheap_free` via `sfSafeTc_destFree_step`!
  let rest8 := bagAdd ex8 (bagAdd td0.bag (bagAdd LkDecodeEnvData.empty.bag rest6))
  have hm10Sc : (lkDecodeModel.inv witRt st8 (bagAdd (bagOfTcTmp 1#64 0#64 0#64 0#64) rest8) ⋆
      sfTcMem tcRaw witStRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 100#64 0#32 0#32
        0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      lkDecodeModel.rawSlack tcRaw 120 cap ⋆ cell64 witStRaw witRt ⋆
      (cell64 (witStRaw + 8#64) 0#64 ⋆ cell64 (witStRaw + 16#64) witEnvRaw ⋆
       lkNameGenMem (witStRaw + 24#64) td0.ngPfx td0.ngIdx ⋆
       td0.c0.mem st6 (witStRaw + 40#64) ⋆ td0.c1.mem st6 (witStRaw + 64#64) ⋆
       td0.c2.mem st6 (witStRaw + 88#64) ⋆ td0.c3.mem st6 (witStRaw + 112#64) ⋆
       td0.c4.mem st6 (witStRaw + 136#64) ⋆ td0.s0.mem st6 (witStRaw + 160#64) ⋆
       td0.s1.mem st6 (witStRaw + 184#64) ⋆ cell64 (witStRaw + 208#64) td0.envVer ⋆
       LkDecodeEnvData.empty.mem st6 witEnvRaw ⋆ W ⋆ F)) m10 := by
    have h1 := witTcAdd1 (by fperm hm10 : (lkDecodeModel.inv witRt st8 rest8 ⋆ _) m10)
    rw [bagAdd_empty_left] at h1; unfold LkDecodeTcStateData.mem at h1; fperm h1
  refine sfSafeTc_destFree_step htcNe hge120 hLiveTc8 hm10Sc fun st9 ex9 m12 hp89 hm12 => ?_
  -- Step 10: `deq = 1#32 ∧ deqErr = 0#32` -> takes ACCEPT branch, `lkDecReachSpec` drops `expTy`!
  rw [ite_eq_right (by decide : ¬ ((1#32 : BitVec 32) ≠ 1#32 ∨ (0#32 : BitVec 32) ≠ 0#32))]
  have hRSort8 : HeapReach st8.1 (fun q => 0 < rest8 q) pSort :=
    TwoZoneReach.root (by
      dsimp only [rest8, rest6, roots, bagAdd, bagSingle]; rw [ite_eq_left rfl]; omega)
  have hSort9 : LiveExprIn st9.1 pSort (.sort .zero) :=
    liveExprIn_mono_on hp89.2 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRSort8 hSort8
  let rest9 := bagAdd (bagAdd ex9 ex8) (bagAdd LkDecodeEnvData.empty.bag (bagAdd td0.bag roots))
  have hB9 : bagAdd ex9 rest8 = bagAdd (bagSingle pSort) rest9 := by
    funext q; dsimp only [rest9, rest8, rest6, roots, bagAdd, bagSingle]; omega
  rw [hB9] at hm12
  refine ⟨st9, rest9, _, by fperm hm12, fun _ st10 ex10 m13 hp910 hle910 hm13 => ?_⟩
  have hRSort9 : HeapReach st9.1 (fun q => 0 < rest9 q) pSort :=
    TwoZoneReach.root (by dsimp only [rest9, roots, bagAdd, bagSingle]; rw [ite_eq_left rfl]; omega)
  have hSort10 : LiveExprIn st10.1 pSort (.sort .zero) :=
    liveExprIn_mono_on hle910 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRSort9 hSort9
  have hTc10 : sfSafeTcInv st10 witStRaw witEnvRaw td0 := by
    refine ⟨by decide, by decide, ⟨.anonymous, by decide, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
  have hm13' : (lkDecodeModel.inv witRt st10 (bagAdd (bagAdd ex10 (bagAdd ex9 ex8))
        (bagAdd LkDecodeEnvData.empty.bag (bagAdd td0.bag roots))) ⋆
      W ⋆ LkDecodeEnvData.empty.mem st10 witEnvRaw ⋆
      td0.mem st10 witStRaw witRt 0#64 witEnvRaw ⋆ F) m13 := by
    have hbf : bagAdd ex10 rest9 = bagAdd (bagAdd ex10 (bagAdd ex9 ex8))
        (bagAdd LkDecodeEnvData.empty.bag (bagAdd td0.bag roots)) := by
      funext q; dsimp only [rest9, bagAdd]; omega
    rw [hbf] at hm13
    have hm13r : (lkDecodeModel.inv witRt st10 (bagAdd (bagAdd ex10 (bagAdd ex9 ex8))
          (bagAdd LkDecodeEnvData.empty.bag (bagAdd td0.bag roots))) ⋆
        W ⋆ LkDecodeEnvData.empty.mem st6 witEnvRaw ⋆
        td0.mem st6 witStRaw witRt 0#64 witEnvRaw ⋆ F) m13 := by
      unfold LkDecodeTcStateData.mem; fperm hm13
    rw [wit_empty_env_mem_irrel st6 st10, wit_init_td_mem_irrel st6 st10] at hm13r; exact hm13r
  exact hQ st10 (bagAdd ex10 (bagAdd ex9 ex8)) m13
    ⟨by decide, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
    (sfSafeTcInv_to_sfSafeMvTcInv (by decide) hTc10)
    ⟨hS0, hSort10⟩ ⟨by decide, Or.inl (Or.inl ⟨by simp [lkMaxSmallNat], by simp [lkBox]⟩)⟩ hm13'
private theorem wit_accept_check_proof_core
    {pDs pSort wctx cbCtx trBuf proofOff : BitVec 64} {st : DecodeSt}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (w : LkDecodeZoneData witRt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty)
    (hNoOom : ¬ MultiMayOom w.regs 120)
    (hAddrs : w.addrs = [pSort, pDs]) (hHs : st.1 pSort = some witSort0Obj)
    (hHd : st.1 pDs = some witEmptyIndObj128) (hDS : pDs ≠ pSort)
    (hS0 : pSort ≠ 0#64) (hSns : isTaggedScalar pSort = false)
    (h1S : pSort ≠ 1#64) (h1D : pDs ≠ 1#64)
    (hCtxCells : ∀ mF, F mF →
      (∃ Rp, (cell64 (trBuf + proofOff) pSort ⋆ Rp) mF) ∧
      (∃ Rs, (cell64 cbCtx witStRaw ⋆ Rs) mF) ∧
      (∃ Rm, (cell64 (cbCtx + 80#64) 100#64 ⋆ cell64 (cbCtx + 88#64) 100#64 ⋆ Rm) mF))
    (hm : let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      (w.mem ⋆ LkDecodeEnvData.empty.mem st witEnvRaw ⋆ td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         0#32 0#32 0#32 0#32 0#64 0#64 ⋆ F) m)
    (hQ : let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      let roots := bagAdd (bagSingle pDs) (bagSingle pSort)
      ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty →
        sfSafeMvTcInv st' witStRaw witEnvRaw td0 →
        lkDecodeModel.den st' pSort (.expr (.sort .zero)) →
        lkDecodeModel.den st' 1#64 (.nat 0) →
        (lkDecodeModel.inv witRt st'
            (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag (bagAdd td0.bag roots))) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64 0#64
           0#32 0#32 0#32 0#32 0#64 0#64 ⋆
         LkDecodeEnvData.empty.mem st' witEnvRaw ⋆ td0.mem st' witStRaw witRt 0#64 witEnvRaw ⋆
         F) m' → Q (1#32, ()) m') :
    lkCps (witAcceptMkExpSpec proofOff) (witRt, cbCtx, trBuf, ()) (fun (expTy, ()) m4 =>
      if expTy = 0#64 then sfPropOomToWctx wctx 15#32 m4 fun m5 => Q (0#32, ()) m5
      else ∃ (proofE4 : BitVec 64) (Rp4 : Mem 64 → Prop),
        (cell64 (trBuf + proofOff) proofE4 ⋆ Rp4) m4 ∧
        lkCps witFpSpec (witRt, 0#64, witEnvRaw, proofE4, expTy, ()) (fun (fp, ()) m4b =>
          if fp ≠ 0#32 then
            lkCps lkDecReachSpec (witRt, expTy, ()) (fun _ m4c => Q (1#32, ()) m4c) m4b
          else ∃ (tcSt4 : BitVec 64) (Rs4 : Mem 64 → Prop),
            (cell64 cbCtx tcSt4 ⋆ Rs4) m4b ∧
            lkCps (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) (tcSt4, witEnvRaw, ())
              (fun () m5 => lkCps c0MheapMallocSpec (witRt, 120#64, ()) (fun (tcRaw, ()) m6 =>
                if tcRaw = 0#64 then
                  sfPropOomToWctx wctx 15#32 m6 fun m7 =>
                    lkCps lkDecReachSpec (witRt, expTy, ()) (fun _ m8 => Q (0#32, ()) m8) m7
                else ∃ (mrd6 fl6 : BitVec 64) (Rm6 : Mem 64 → Prop),
                  (cell64 (cbCtx + 80#64) mrd6 ⋆ cell64 (cbCtx + 88#64) fl6 ⋆ Rm6) m6 ∧
                  lkCps lkTcInitSpec (tcRaw, tcSt4, 1#32, mrd6, fl6, 0#64, ()) (fun () m7 =>
                    ∃ (proofE7 : BitVec 64) (Rp7 : Mem 64 → Prop),
                      (cell64 (trBuf + proofOff) proofE7 ⋆ Rp7) m7 ∧
                    lkCps witTcCheckSpec (tcRaw, proofE7, 1#64, ()) (fun (infTy, ()) m8 =>
                      ∃ (chkErr : BitVec 32) (Rc8 : Mem 64 → Prop),
                        (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc8) m8 ∧
                        if infTy = 0#64 ∨ chkErr ≠ 0#32 then
                          let kFail (m8b : Mem 64) : Prop :=
                            lkCps lkTcDestroyExtSpec (tcRaw, ()) (fun () m9 =>
                            lkCps c0MheapFreeSpec (witRt, tcRaw, ()) (fun () m10 =>
                              sfPropOomToWctx wctx chkErr m10 fun m11 =>
                                lkCps lkDecReachSpec (witRt, expTy, ())
                                  (fun _ m12 => Q (0#32, ()) m12) m11) m9) m8b
                          if infTy ≠ 0#64 then
                            lkCps lkDecReachSpec (witRt, infTy, ()) (fun _ m8b => kFail m8b) m8
                          else kFail m8
                        else lkCps witTcIsDefEqSpec (tcRaw, infTy, expTy, ()) (fun (deq, ()) m9 =>
                          ∃ (deqErr : BitVec 32) (Rd9 : Mem 64 → Prop),
                            (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd9) m9 ∧
                          lkCps lkDecReachSpec (witRt, infTy, ()) (fun _ m10 =>
                          lkCps lkTcDestroyExtSpec (tcRaw, ()) (fun () m11 =>
                          lkCps c0MheapFreeSpec (witRt, tcRaw, ()) (fun () m12 =>
                            if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                              sfPropOomToWctx wctx deqErr m12 fun m13 =>
                                lkCps lkDecReachSpec (witRt, expTy, ())
                                  (fun _ m14 => Q (0#32, ()) m14) m13
                            else lkCps lkDecReachSpec (witRt, expTy, ())
                                  (fun _ m13 => Q (1#32, ()) m13) m12)
                            m11) m10) m9) m8) m7) m6) m5) m4b) m4) m := by
  dsimp only at hm
  let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
  let roots := bagAdd (bagSingle pDs) (bagSingle pSort)
  let W := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx witEnvRaw 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    0#32 0#32 0#32 0#32 0#64 0#64
  have hLiftF : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (F ⋆ P) mx →
      (∃ Rp, (cell64 (trBuf + proofOff) pSort ⋆ Rp) mx) ∧
      (∃ Rs, (cell64 cbCtx witStRaw ⋆ Rs) mx) ∧
      (∃ Rm, (cell64 (cbCtx + 80#64) 100#64 ⋆ cell64 (cbCtx + 88#64) 100#64 ⋆ Rm) mx) := by
    intro P mx hmx; obtain ⟨mF, mP, hu, hd, hF, _⟩ := sep_iff.mp hmx
    obtain ⟨⟨Rp, h1⟩, ⟨Rs, h2⟩, ⟨Rm, h3⟩⟩ := hCtxCells mF hF
    exact ⟨⟨Rp ⋆ Eq mP, by have t := sep_iff.mpr ⟨mF, mP, hu, hd, h1, rfl⟩; fperm t⟩,
      ⟨Rs ⋆ Eq mP, by have t := sep_iff.mpr ⟨mF, mP, hu, hd, h2, rfl⟩; fperm t⟩,
      ⟨Rm ⋆ Eq mP, by have t := sep_iff.mpr ⟨mF, mP, hu, hd, h3, rfl⟩; fperm t⟩⟩
  -- Step 1: `witAcceptMkExpSpec` calls real `lkIncSpec` on `pSort` (`rc: 1 -> 2`), returns `pSort`.
  obtain ⟨⟨Rp0, hmP0⟩, _, _⟩ := hLiftF (by fperm hm : (F ⋆ _) m)
  refine ⟨pSort, Rp0, hmP0, ?_⟩
  dsimp only [lkCps, lkIncSpec]; rw [ite_eq_right (by simp [hS0, hSns])]
  have hmUnp : (LeanObjHdr.bytesRep.atPtr pSort witSort0Obj.hdr ⋆
      (witSort0Obj.pay.atPtr pSort witSort0Obj.cap ⋆ witEmptyIndObj128.atPtr pDs ⋆
       MultiHeapInv witRt w.regs w.live ⋆ lkRtMetaMem witRt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       LkDecodeEnvData.empty.mem st witEnvRaw ⋆ td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆
       W ⋆ F)) m := by
    have h1 := hm; dsimp only [LkDecodeZoneData.mem] at h1
    rw [hAddrs] at h1; dsimp only [lkHeapObjsMem] at h1
    rw [hHs, hHd] at h1; dsimp only at h1
    rw [show witSort0Obj.atPtr pSort =
      (LeanObjHdr.bytesRep.atPtr pSort witSort0Obj.hdr ⋆
       witSort0Obj.pay.atPtr pSort witSort0Obj.cap) from rfl] at h1
    simp only [sep_emp] at h1; fperm h1
  refine ⟨witSort0Obj.hdr, _, hmUnp, fun m1 hm1 => ?_⟩
  rw [ite_eq_right hS0]
  -- Step 2: real `witFpSpec` (`cleanValid = 1`, `pSort.tag = 3 ≠ 4`) -> deterministic `fp = 0#32`!
  obtain ⟨⟨Rp4, hmP4⟩, _, _⟩ := hLiftF (by fperm hm1 : (F ⋆ _) m1)
  refine ⟨pSort, Rp4, hmP4, ?_⟩
  dsimp only [witFpSpec, lkEnvConstProofFastpathSpec, scCps, lkEnvCleanValidSpec]
  rw [ite_eq_right (by decide : ¬ witEnvRaw = 0#64)]
  have hEnv1 : (cell64 (witEnvRaw + 48#64) 0#64 ⋆ cell (t := i32) (witEnvRaw + 32#64) 256#32 ⋆
      cell64 (witEnvRaw + 40#64) 0#64 ⋆
      (cell64 witEnvRaw 0#64 ⋆ cell64 (witEnvRaw + 8#64) 0#64 ⋆
       cell64 (witEnvRaw + 16#64) 0#64 ⋆ cell64 (witEnvRaw + 24#64) 0#64 ⋆
       cell (t := i32) (witEnvRaw + 36#64) 0#32 ⋆ cell64 (witEnvRaw + 56#64) 0#64 ⋆
       LeanObjHdr.bytesRep.atPtr pSort (lkIncRcN witSort0Obj.hdr 1) ⋆
       witSort0Obj.pay.atPtr pSort witSort0Obj.cap ⋆ witEmptyIndObj128.atPtr pDs ⋆
       MultiHeapInv witRt w.regs w.live ⋆ lkRtMetaMem witRt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆ W ⋆ F)) m1 := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ :=
      sep_iff.mp (by fperm hm1 : (LkDecodeEnvData.empty.mem st witEnvRaw ⋆ _) m1)
    dsimp only [LkDecodeEnvData.empty, LkDecodeEnvData.mem, ↓reduceIte] at hA
    have hE := hA.2.2; unfold lkEnvFullMem lkEnvStructMem at hE
    have ht := sep_iff.mpr ⟨mA, mB, hu, hd, hE, hB⟩; fperm ht
  refine ⟨0#64, _, by fperm hEnv1, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨256#32, _, by fperm hEnv1, ?_⟩
  have hSbit : (pSort &&& 1#64) = 0#64 := by
    unfold isTaggedScalar at hSns; simpa [bne_eq_false_iff_eq] using hSns
  have hFpNotBad : ¬ ((if (256#32 &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32) = 0#32 ∨
      pSort = 0#64 ∨ (pSort &&& 1#64) ≠ 0#64 ∨ pSort = 0#64 ∨ (pSort &&& 1#64) ≠ 0#64) := by
    simp [hS0, hSbit]
  rw [ite_eq_right hFpNotBad]; dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hSns])]
  refine ⟨lkIncRcN witSort0Obj.hdr 1, _, by fperm hm1, ?_⟩
  rw [ite_eq_left (by decide : (lkIncRcN witSort0Obj.hdr 1).tag.setWidth 32 ≠ 4#32)]
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  -- Step 3: real `lkSfSyncCtxEnvSpec` -> deterministic no-op (`curEnv = witEnvRaw`, `curVer` eq)!
  obtain ⟨_, ⟨Rs4, hmS4⟩, _⟩ := hLiftF (by fperm hm1 : (F ⋆ _) m1)
  refine ⟨witStRaw, Rs4, hmS4, ?_⟩
  dsimp only [lkCps, lkSfSyncCtxEnvSpec]
  have hSync1 : (cell64 (witStRaw + 16#64) witEnvRaw ⋆
      cell64 (witStRaw + 208#64) (lkTcEnvVerTag witEnvRaw 0#64) ⋆
      cell64 (witEnvRaw + 40#64) 0#64 ⋆
      (cell64 witStRaw witRt ⋆ cell64 (witStRaw + 8#64) 0#64 ⋆
       lkNameGenMem (witStRaw + 24#64) td0.ngPfx td0.ngIdx ⋆
       td0.c0.mem st (witStRaw + 40#64) ⋆ td0.c1.mem st (witStRaw + 64#64) ⋆
       td0.c2.mem st (witStRaw + 88#64) ⋆ td0.c3.mem st (witStRaw + 112#64) ⋆
       td0.c4.mem st (witStRaw + 136#64) ⋆ td0.s0.mem st (witStRaw + 160#64) ⋆
       td0.s1.mem st (witStRaw + 184#64) ⋆
       cell64 (witEnvRaw + 48#64) 0#64 ⋆ cell (t := i32) (witEnvRaw + 32#64) 256#32 ⋆
       cell64 witEnvRaw 0#64 ⋆ cell64 (witEnvRaw + 8#64) 0#64 ⋆
       cell64 (witEnvRaw + 16#64) 0#64 ⋆ cell64 (witEnvRaw + 24#64) 0#64 ⋆
       cell (t := i32) (witEnvRaw + 36#64) 0#32 ⋆ cell64 (witEnvRaw + 56#64) 0#64 ⋆
       LeanObjHdr.bytesRep.atPtr pSort (lkIncRcN witSort0Obj.hdr 1) ⋆
       witSort0Obj.pay.atPtr pSort witSort0Obj.cap ⋆ witEmptyIndObj128.atPtr pDs ⋆
       MultiHeapInv witRt w.regs w.live ⋆ lkRtMetaMem witRt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ W ⋆ F)) m1 := by
    unfold LkDecodeTcStateData.mem at hEnv1; fperm hEnv1
  refine ⟨witEnvRaw, lkTcEnvVerTag witEnvRaw 0#64, 0#64, _,
    by rw [ite_eq_right (by decide : ¬ witEnvRaw = 0#64)]; fperm hSync1, ?_⟩
  rw [ite_eq_right (by decide : ¬ witEnvRaw ≠ witEnvRaw),
    ite_eq_right (fun h => h rfl : ¬ lkTcEnvVerTag witEnvRaw 0#64 ≠ lkSfMixEnvVer witEnvRaw 0#64)]
  -- Step 4: real `c0MheapMallocSpec(witRt, 120)` -> `¬ MultiMayOom w.regs 120` kills OOM!
  dsimp only [c0MheapMallocSpec]
  refine ⟨w.regs, w.live, _, by fperm hm1, fun tcRaw m6 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, _⟩ |
    ⟨regs', cap, _, htcNe, _, hge120, _, _, _, htcFit, htcNone, hm6⟩
  · exact False.elim (hNoOom hoom)
  rw [ite_eq_right htcNe]
  let H2 : LkHeapMap := (LkHeapMap.empty.insert pDs witEmptyIndObj128).insert pSort witSort0Obj2
  let raw6 : AllocMap := st.2.insert tcRaw cap
  let st6 : DecodeSt := (H2, raw6)
  have hH2s : H2 pSort = some witSort0Obj2 := by simp [H2, LkHeapMap.insert]
  have hH2d : H2 pDs = some witEmptyIndObj128 := by simp [H2, LkHeapMap.insert, hDS]
  have hDomH2 : ∀ q, (∃ o, H2 q = some o) ↔ q ∈ w.addrs := fun q => by
    rw [hAddrs]; dsimp only [H2, LkHeapMap.insert]
    by_cases h1 : q = pSort; · subst h1; simp
    by_cases h2 : q = pDs; · subst h2; simp [h1]
    simp [h1, h2, LkHeapMap.empty]
  have htcNotA : tcRaw ∉ w.addrs := fun h => by
    obtain ⟨_, h1⟩ := (w.domH tcRaw).mpr h; have := (w.objWf tcRaw _ (Or.inl h1)).2.2.2.2.1
    rw [htcNone] at this; cases this
  have htcH2n : H2 tcRaw = none := by
    cases h : H2 tcRaw with
    | none => rfl
    | some o => exact absurd ((hDomH2 tcRaw).mp ⟨o, h⟩) htcNotA
  have htcNeDS : 0 < w.rm.delCap → tcRaw ≠ w.rm.delStack := fun hp heq => by
    subst heq; have := (w.capPos hp).2.1; rw [htcNone] at this; cases this
  have hObjWf2 : ∀ q o, (H2 q = some o ∨ LkHeapMap.empty q = some o) →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
      (w.live.insert tcRaw cap) q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
      (∀ lp lc, o.pay.mpzBuf? = some (lp, lc) → False) := fun q o hqo => by
    rcases hqo with hq | hq
    · have hmem := (hDomH2 q).mp ⟨o, hq⟩; rw [hAddrs] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hne : q ≠ tcRaw := fun heq => htcNotA (heq ▸ (hDomH2 q).mp ⟨o, hq⟩)
      rcases hmem with rfl | rfl
      · rw [hH2s] at hq; cases hq
        have hw0 := w.objWf q witSort0Obj (Or.inl hHs)
        exact ⟨hw0.1, hw0.2.1, hw0.2.2.1, by decide,
          by rw [AllocMap.insert_ne _ hne]; exact hw0.2.2.2.2.1,
          hw0.2.2.2.2.2.1, hw0.2.2.2.2.2.2.1, fun lp lc hmb => by cases hmb⟩
      · rw [hH2d] at hq; cases hq
        have hw0 := w.objWf q witEmptyIndObj128 (Or.inl hHd)
        exact ⟨hw0.1, hw0.2.1, hw0.2.2.1, hw0.2.2.2.1,
          by rw [AllocMap.insert_ne _ hne]; exact hw0.2.2.2.2.1,
          hw0.2.2.2.2.2.1, hw0.2.2.2.2.2.2.1, fun lp lc hmb => by cases hmb⟩
    · cases hq
  let w6 : LkDecodeZoneData witRt H2 LkHeapMap.empty [] raw6 0 AllocMap.empty :=
    { w with
      regs := regs', live := w.live.insert tcRaw cap, disjHQ := fun _ => Or.inr rfl,
      domH := hDomH2, popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisjPop := fun _ _ _ => rfl,
      capPos := fun hp => let ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (htcNeDS hp))]; exact b, c, d, e⟩,
      rawInLive := fun q c hqc => by
        dsimp only [raw6] at hqc; by_cases hqt : q = tcRaw
        · subst hqt; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
          exact AllocMap.insert_self _ _ _
        · rw [AllocMap.insert_ne _ hqt] at hqc ⊢; exact w.rawInLive q c hqc,
      rawDisj := fun q c hqc => by
        dsimp only [raw6] at hqc; by_cases hqt : q = tcRaw
        · subst hqt; exact ⟨htcH2n, rfl, htcNeDS, fun q0 o lc hqo hmb =>
            (hObjWf2 q0 o hqo).2.2.2.2.2.2.2 q lc hmb⟩
        · rw [AllocMap.insert_ne _ hqt] at hqc
          have h0 := w.rawDisj q c hqc
          exact ⟨(by
            cases h : H2 q with
            | none => rfl
            | some o =>
              obtain ⟨o0, ho0⟩ := (w.domH q).mpr ((hDomH2 q).mp ⟨o, h⟩)
              rw [h0.1] at ho0; cases ho0),
            rfl, h0.2.2.1, fun q0 o lc hqo hmb => (hObjWf2 q0 o hqo).2.2.2.2.2.2.2 q lc hmb⟩,
      objWf := fun q o hqo => let ⟨a, b, c, d, e, f, g, h⟩ := hObjWf2 q o hqo
        ⟨a, b, c, d, e, f, g, fun lp lc hmb => False.elim (h lp lc hmb)⟩,
      mpzWf := (fun q o _ _ _ _ _ hqo hmb => by
        rcases hqo with hq | hq
        · have hm := (hDomH2 q).mp ⟨o, hq⟩; rw [hAddrs] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> (try rw [hH2s] at hq) <;> (try rw [hH2d] at hq) <;>
            cases hq <;> cases hmb
        · cases hq),
      liveDom := fun q => by
        by_cases hqt : q = tcRaw
        · subst hqt; simp [raw6, AllocMap.insert_self]
        · simp only [raw6, AllocMap.insert_ne _ hqt, w.liveDom q]
          have hNoMpz1 : ∀ q0 o lc, (st.1 q0 = some o ∨ LkHeapMap.empty q0 = some o) →
              o.pay.mpzBuf? = some (q, lc) → False := fun q0 o lc hqo hmb => by
            rcases hqo with hq | hq
            · have hm := (w.domH q0).mp ⟨o, hq⟩; rw [hAddrs] at hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> (try rw [hHs] at hq) <;> (try rw [hHd] at hq) <;>
                cases hq <;> cases hmb
            · cases hq
          constructor <;> (intro h; rcases h with h | h | h | h | h | ⟨q0, o, lc, hqo, hmb⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact False.elim (hNoMpz1 q0 o lc hqo hmb)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact False.elim ((hObjWf2 q0 o hqo).2.2.2.2.2.2.2 q lc hmb) }
  have hge120' : 120 ≤ cap := by simpa using hge120
  have hsp : region tcRaw cap =
      (region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 cap) := by
    dsimp only [lkDecodeModel, lkDecodeRawSlack]
    exact (region_merge_eq (by omega : 120 + (cap - 120) = cap) (by omega)).symm
  have hInv6Raw : (lkDecodeModel.inv witRt st6
        (bagAdd (bagSingle pSort) (bagAdd (bagSingle pDs) (bagSingle pSort))) ⋆
      (region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 cap ⋆
       LkDecodeEnvData.empty.mem st6 witEnvRaw ⋆ td0.mem st6 witStRaw witRt 0#64 witEnvRaw ⋆
       W ⋆ F)) m6 := by
    rw [hsp] at hm6
    rw [wit_empty_env_mem_irrel st st6, wit_init_td_mem_irrel st st6] at hm6
    have hm6' : (w6.mem ⋆ (region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 cap ⋆
        LkDecodeEnvData.empty.mem st6 witEnvRaw ⋆ td0.mem st6 witStRaw witRt 0#64 witEnvRaw ⋆
        W ⋆ F)) m6 := by
      dsimp only [LkDecodeZoneData.mem, w6]; rw [hAddrs]; dsimp only [lkHeapObjsMem]
      rw [hH2s, hH2d]; dsimp only
      rw [show witSort0Obj2.atPtr pSort =
        (LeanObjHdr.bytesRep.atPtr pSort (lkIncRcN witSort0Obj.hdr 1) ⋆
         witSort0Obj.pay.atPtr pSort witSort0Obj.cap) from rfl]
      simp only [sep_emp]; fperm hm6
    exact sep_mono (P := w6.mem) (P' := lkDecodeModel.inv witRt st6
        (bagAdd (bagSingle pSort) (bagAdd (bagSingle pDs) (bagSingle pSort)))) (fun _ hwm =>
      ⟨w6, fun q hq => by
      dsimp only [bagAdd, bagSingle] at hq
      by_cases hs : q = pSort; · subst hs; exact Or.inr (Or.inr ⟨witSort0Obj2, hH2s⟩)
      by_cases hd : q = pDs; · subst hd; exact Or.inr (Or.inr ⟨witEmptyIndObj128, hH2d⟩)
      simp [hs, hd] at hq, fun q o hq c hc => by
      have hm := (hDomH2 q).mp ⟨o, hq⟩; rw [hAddrs] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; dsimp only [st6] at hq
      rcases hm with rfl | rfl
      · rw [hH2s] at hq; cases hq; simp [witSort0Obj2, witSort0Obj, LkObjPayload.children] at hc
        subst hc; exact Or.inr (Or.inl (by decide))
      · rw [hH2d] at hq; cases hq; simp [witEmptyIndObj128, LkObjPayload.children] at hc
        rcases hc with rfl | rfl | rfl <;> exact Or.inr (Or.inl (by decide)), fun q eo hq => by
      have hm := (hDomH2 q).mp ⟨eo, hq⟩; rw [hAddrs] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; dsimp only [st6] at hq
      rcases hm with rfl | rfl
      · rw [hH2s] at hq; cases hq; right; dsimp only [st6, w6]; rw [hAddrs]
        simp [internalRefsAux, hH2s, hH2d, witSort0Obj2, witSort0Obj, witEmptyIndObj128,
          LkObjPayload.children, countPtr, bagAdd, bagSingle, Ne.symm hDS, Ne.symm h1S]; decide
      · rw [hH2d] at hq; cases hq; right; dsimp only [st6, w6]; rw [hAddrs]
        simp [internalRefsAux, hH2s, hH2d, witSort0Obj2, witSort0Obj, witEmptyIndObj128,
          LkObjPayload.children, countPtr, bagAdd, bagSingle, hDS, Ne.symm h1D], hwm⟩) hm6'
  have hInv6Sc := lkDecodeInv_add_scalar1 hInv6Raw
  let rest6 := bagAdd (bagSingle pSort) roots
  have hB6 : bagAdd (bagSingle 1#64) (bagAdd (bagSingle pSort) (bagAdd (bagSingle pDs)
      (bagSingle pSort))) = bagAdd td0.bag (bagAdd LkDecodeEnvData.empty.bag rest6) := by
    funext q; dsimp only [td0, rest6, roots, LkDecodeEnvData.empty, LkDecodeEnvData.bag,
      bagOfEnvSlots, LkDecodeTcStateData.init, LkDecodeTcStateData.bag, LkDecodeExprMapData.empty,
      LkDecodeExprPsetData.empty, LkDecodeExprMapData.bag, LkDecodeExprPsetData.bag,
      bagOfExprMapSlots, bagOfExprPsetSlots, bagAdd, bagEmpty]; omega
  rw [hB6] at hInv6Sc
  -- Step 5: real `lkTcInitSpec` -> initializes `sfTcMem tcRaw ... err=0#32`.
  obtain ⟨_, _, ⟨Rm6, hmR6⟩⟩ := hLiftF (by fperm hInv6Sc : (F ⋆ _) m6)
  refine ⟨100#64, 100#64, Rm6, hmR6, ?_⟩
  dsimp only [lkCps, lkTcInitSpec]
  refine ⟨0#64, _, by unfold LkDecodeTcStateData.mem at hInv6Sc; fperm hInv6Sc, fun m7 hm7 => ?_⟩
  have hm7' : (lkDecodeModel.inv witRt st6
        (bagAdd td0.bag (bagAdd LkDecodeEnvData.empty.bag rest6)) ⋆
      sfTcMem tcRaw witStRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 100#64 0#32 0#32
        0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td0.mem st6 witStRaw witRt 0#64 witEnvRaw ⋆ LkDecodeEnvData.empty.mem st6 witEnvRaw ⋆
      (lkDecodeModel.rawSlack tcRaw 120 cap ⋆ W ⋆ F)) m7 := by
    unfold LkDecodeTcStateData.mem sfTcMem sfLocalCtxMem sfKernelDiagMem
    unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem at hm7; fperm hm7
  -- Step 6: `witTcCheckSpec` (`lkIncSpec`-backed!) returns `infTy = pSort ≠ 0#64`, `chkErr = 0#32`!
  obtain ⟨⟨Rp7, hmP7⟩, _, _⟩ := hLiftF (by fperm hm7' : (F ⋆ _) m7)
  refine ⟨pSort, Rp7, hmP7, ?_⟩
  have hEnv6 : sfSafeEnvInv st6 witEnvRaw LkDecodeEnvData.empty :=
    ⟨by decide, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
  have hTc6 : sfSafeTcInv st6 witStRaw witEnvRaw td0 := by
    refine ⟨by decide, by decide, ⟨.anonymous, by decide, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
  have hSort6 : LiveExprIn st6.1 pSort (.sort .zero) :=
    ⟨1#64, ⟨hS0, hSns, Or.inl ⟨witSort0Obj2, hH2s, rfl, rfl, rfl⟩⟩, rfl, by
      unfold LkLevel.DepthBounded; decide⟩
  have hLiveTc6 : lkDecodeModel.rawLive st6 tcRaw 120 cap :=
    ⟨by simp [st6, raw6, AllocMap.insert_self], htcNe, hge120', by omega, htcFit⟩
  exact wit_accept_post_init_step hS0 htcNe hge120' hSort6 hLiveTc6 hm7' hQ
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
private theorem witPGA_has_all :
    witProofGateAcceptEnv.Has "lk_sf_mk_expected_cs_type" (witAcceptMkExpSpec 40#64) ∧
    witProofGateAcceptEnv.Has "lk_sf_nb_mk_expected_type" (witAcceptMkExpSpec 48#64) ∧
    witProofGateAcceptEnv.Has "lk_env_const_proof_fastpath" witFpSpec ∧
    witProofGateAcceptEnv.Has "lk_sf_sync_ctx_env"
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) ∧
    (witProofGateAcceptEnv.Has "c0_mheap_malloc" c0MheapMallocSpec ∧
      witProofGateAcceptEnv.Has "c0_mheap_free" c0MheapFreeSpec) ∧
    (witProofGateAcceptEnv.Has "lk_tc_init" lkTcInitSpec ∧
      witProofGateAcceptEnv.Has "lk_tc_destroy" lkTcDestroyExtSpec) ∧
    (witProofGateAcceptEnv.Has "lk_list_nil" lkSfListNilSpec ∧
      witProofGateAcceptEnv.Has "lk_tc_check" witTcCheckSpec) ∧
    (witProofGateAcceptEnv.Has "lk_tc_is_def_eq" witTcIsDefEqSpec ∧
      witProofGateAcceptEnv.Has "lk_dec" lkDecReachSpec) := by
  obtain ⟨_, _, hFp, hSync, ⟨hMal, hFree⟩, ⟨hTci, hTcd⟩, ⟨hNil, hChk⟩, ⟨hDeq, hDec⟩⟩ :=
    witPG_has_all
  refine ⟨by unfold witProofGateAcceptEnv; envCons_has,
    by unfold witProofGateAcceptEnv; envCons_has,
    ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (unfold witProofGateAcceptEnv; apply envCons_has_tail (by decide)
     apply envCons_has_tail (by decide); assumption)
attribute [local irreducible] witProofGateEnv witProofGateAcceptEnv witGlueCore witGlueCoreSnap
  witAcceptMkExpSpec witTcCheckSpec witTcIsDefEqSpec
private theorem wit_head_pair {A B R : Mem 64 → Prop} (p1 v1 p2 v2 : BitVec 64) {m : Mem 64}
    (hA : ∀ mA, A mA → ∃ Ra, (cell64 p1 v1 ⋆ Ra) mA)
    (hB : ∀ mB, B mB → ∃ Rb, (cell64 p2 v2 ⋆ Rb) mB)
    (hm : (A ⋆ (B ⋆ R)) m) : ∃ R0, (cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ R0) m := by
  obtain ⟨mA, mBR, hu1, hd1, hmA, hmBR⟩ := sep_iff.mp hm
  obtain ⟨mB, mR, hu2, hd2, hmB, _⟩ := sep_iff.mp hmBR
  obtain ⟨Ra, h1⟩ := hA mA hmA; obtain ⟨Rb, h2⟩ := hB mB hmB
  have h12 : ((cell64 p1 v1 ⋆ Ra) ⋆ ((cell64 p2 v2 ⋆ Rb) ⋆ Eq mR)) m :=
    sep_iff.mpr ⟨mA, mBR, hu1, hd1, h1, sep_iff.mpr ⟨mB, mR, hu2, hd2, h2, rfl⟩⟩
  exact ⟨Ra ⋆ Rb ⋆ Eq mR, by fperm h12⟩
private theorem wit_sep_lift_l {A B : Mem 64 → Prop} (P : Mem 64 → Prop) {m : Mem 64}
    (hA : ∀ mA, A mA → ∃ Ra, (P ⋆ Ra) mA) (h : (A ⋆ B) m) : ∃ R, (P ⋆ R) m := by
  obtain ⟨mA, mB, hu, hd, hmA, _⟩ := sep_iff.mp h; obtain ⟨Ra, h1⟩ := hA mA hmA
  have h12 : ((P ⋆ Ra) ⋆ Eq mB) m := sep_iff.mpr ⟨mA, mB, hu, hd, h1, rfl⟩
  exact ⟨Ra ⋆ Eq mB, by fperm h12⟩
private theorem wit_whnf_env_cell {wctx envP a b c d e f g : BitVec 64} {w u p q : BitVec 32}
    {x y : BitVec 64} {m : Mem 64}
    (h : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP a b c d e f g w u p q x y m) :
    ∃ R, (cell64 wctx envP ⋆ R) m := by
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h; exact ⟨_, by fperm h⟩
private theorem wit_trig_proof_cell {tr pN iN sL fu pf : BitVec 64} {k32 p32 : BitVec 32}
    {m : Mem 64} (h : lkSfWpTriggerMem tr k32 p32 pN iN sL fu pf m) :
    ∃ R, (cell64 (tr + 40#64) pf ⋆ R) m := by
  unfold lkSfWpTriggerMem at h; exact ⟨_, by fperm h⟩
private theorem wit_mv_trig_cell {mc blk hk tr roH pm cw cs pe u8 u9 mrd fl u12 : BitVec 64}
    {m : Mem 64} (h : lkSfModeVCtxMem mc blk hk tr roH pm cw cs pe u8 u9 mrd fl u12 m) :
    ∃ R, (cell64 (mc + 16#64) tr ⋆ R) m := by
  unfold lkSfModeVCtxMem at h; exact ⟨_, by fperm h⟩
private theorem wit_mv_blk_cell {mc blk hk tr roH pm cw cs pe u8 u9 mrd fl u12 : BitVec 64}
    {m : Mem 64} (h : lkSfModeVCtxMem mc blk hk tr roH pm cw cs pe u8 u9 mrd fl u12 m) :
    ∃ R, (cell64 mc blk ⋆ R) m := by
  unfold lkSfModeVCtxMem at h; exact ⟨_, by fperm h⟩
private theorem wit_mv_mrd_cell {mc blk hk tr roH pm cw cs pe u8 u9 mrd fl u12 : BitVec 64}
    {m : Mem 64} (h : lkSfModeVCtxMem mc blk hk tr roH pm cw cs pe u8 u9 mrd fl u12 m) :
    ∃ R, ((cell64 (mc + 80#64) mrd ⋆ cell64 (mc + 88#64) fl) ⋆ R) m := by
  unfold lkSfModeVCtxMem at h; exact ⟨_, by fperm h⟩
private theorem wit_nb_trbuf_cell {nc blk hk roH pm sh tr mp cw cs pe mrd fl u12 : BitVec 64}
    {m : Mem 64} (h : lkSfNativeBinCtxMem nc blk hk roH pm sh tr mp cw cs pe mrd fl u12 m) :
    ∃ R, (cell64 (nc + 40#64) tr ⋆ R) m := by
  unfold lkSfNativeBinCtxMem at h; exact ⟨_, by fperm h⟩
private theorem wit_nb_blk_cell {nc blk hk roH pm sh tr mp cw cs pe mrd fl u12 : BitVec 64}
    {m : Mem 64} (h : lkSfNativeBinCtxMem nc blk hk roH pm sh tr mp cw cs pe mrd fl u12 m) :
    ∃ R, (cell64 nc blk ⋆ R) m := by
  unfold lkSfNativeBinCtxMem at h; exact ⟨_, by fperm h⟩
private theorem wit_nb_mrd_cell {nc blk hk roH pm sh tr mp cw cs pe mrd fl u12 : BitVec 64}
    {m : Mem 64} (h : lkSfNativeBinCtxMem nc blk hk roH pm sh tr mp cw cs pe mrd fl u12 m) :
    ∃ R, ((cell64 (nc + 80#64) mrd ⋆ cell64 (nc + 88#64) fl) ⋆ R) m := by
  unfold lkSfNativeBinCtxMem at h; exact ⟨_, by fperm h⟩
private theorem wit_arr8_cell6 {base a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64} {m : Mem 64}
    (h : array64 base [a0, a1, a2, a3, a4, a5, a6, a7] m) :
    ∃ R, (cell64 (base + 48#64) a6 ⋆ R) m := by
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
  rw [show (8 : BitVec 64) + (8 + (8 + (8 + (8 + 8)))) = 48#64 by decide] at h
  exact ⟨_, by fperm h⟩
private theorem wit_sep_lift_r {A B C : Mem 64 → Prop} (P : Mem 64 → Prop) {m : Mem 64}
    (hB : ∀ mB, B mB → ∃ Rb, (P ⋆ Rb) mB) (h : (A ⋆ (B ⋆ C)) m) : ∃ R, (P ⋆ R) m := by
  obtain ⟨mA, mBC, hu1, hd1, _, hmBC⟩ := sep_iff.mp h
  obtain ⟨mB, mC, hu2, hd2, hmB, _⟩ := sep_iff.mp hmBC
  obtain ⟨Rb, h1⟩ := hB mB hmB
  have h12 : (Eq mA ⋆ ((P ⋆ Rb) ⋆ Eq mC)) m :=
    sep_iff.mpr ⟨mA, mBC, hu1, hd1, rfl, sep_iff.mpr ⟨mB, mC, hu2, hd2, h1, rfl⟩⟩
  exact ⟨Eq mA ⋆ Rb ⋆ Eq mC, by fperm h12⟩
private theorem wit_mode_v_accept_spec {pDecl pSort pSlots pMut : BitVec 64} {st : DecodeSt}
    {m : Mem 64} {Rsl : Mem 64 → Prop}
    (w : LkDecodeZoneData witRt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty)
    (hNoOom : ¬ MultiMayOom w.regs 120) (hAddrs : w.addrs = [pSort, pDecl])
    (hHs : st.1 pSort = some witSort0Obj) (hHd : st.1 pDecl = some witEmptyIndObj128)
    (hDS : pDecl ≠ pSort) (hS0 : pSort ≠ 0#64) (hSns : isTaggedScalar pSort = false)
    (h1S : pSort ≠ 1#64) (h1D : pDecl ≠ 1#64)
    (hmW : let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      (w.mem ⋆ LkDecodeEnvData.empty.mem st witEnvRaw ⋆ td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆
       witStructs512Mem pSlots pSort pMut ⋆ array64 pMut [pSort] ⋆ Rsl) m) :
    let roots := bagAdd (bagSingle pDecl) (bagSingle pSort)
    lkSfModeVCheckProofSpec (witAcceptMkExpSpec 40#64) witFpSpec
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) c0MheapMallocSpec c0MheapFreeSpec
      lkTcInitSpec lkTcDestroyExtSpec witTcCheckSpec witTcIsDefEqSpec lkDecReachSpec
      (witRt, pSlots + 96#64, pSlots + 240#64, ()) m
      (fun (prfOk, ()) m' =>
        ∃ (werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag) (mvTc' : LkDecodeTcStateData)
          (F4 : Mem 64 → Prop),
          prfOk = 1#32 ∧ werr' = 0#32 ∧
          sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty ∧
          sfSafeMvTcInv st' witStRaw witEnvRaw mvTc' ∧
          lkDecodeModel.den st' pSort (.expr (.sort .zero)) ∧
          lkDecodeModel.den st' 1#64 (.nat 0) ∧
          (lkDecodeModel.inv witRt st'
              (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag (bagAdd mvTc'.bag roots))) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
             0#64 0#64 0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆
           LkDecodeEnvData.empty.mem st' witEnvRaw ⋆
           mvTc'.mem st' witStRaw witRt 0#64 witEnvRaw ⋆ F4) m') (fun _ _ _ _ => False) := by
  dsimp only at hmW; unfold witStructs512Mem at hmW
  dsimp only [lkSfModeVCheckProofSpec]
  obtain ⟨R0, hR0⟩ := wit_head_pair (pSlots + 96#64) witEnvRaw (pSlots + 240#64 + 16#64)
    (pSlots + 192#64) (fun _ => wit_whnf_env_cell) (fun _ => wit_mv_trig_cell)
    (by fperm hmW :
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#64 0#64 ⋆
       (lkSfModeVCtxMem (pSlots + 240#64) witStRaw 0#64 (pSlots + 192#64) 0#64 0#64 pSort pSort
         0#64 0#64 0#64 100#64 100#64 0#64 ⋆ _)) m)
  refine ⟨witEnvRaw, pSlots + 192#64, R0, hR0, ?_⟩
  let Qmv : Post [i32] := fun (prfOk, ()) m' =>
    ∃ (werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag) (mvTc' : LkDecodeTcStateData)
      (F4 : Mem 64 → Prop),
      prfOk = 1#32 ∧ werr' = 0#32 ∧
      sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty ∧
      sfSafeMvTcInv st' witStRaw witEnvRaw mvTc' ∧
      lkDecodeModel.den st' pSort (.expr (.sort .zero)) ∧
      lkDecodeModel.den st' 1#64 (.nat 0) ∧
      (lkDecodeModel.inv witRt st'
          (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag
            (bagAdd mvTc'.bag (bagAdd (bagSingle pDecl) (bagSingle pSort))))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
         0#64 0#64 0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆
       LkDecodeEnvData.empty.mem st' witEnvRaw ⋆
       mvTc'.mem st' witStRaw witRt 0#64 witEnvRaw ⋆ F4) m'
  exact wit_accept_check_proof_core (pDs := pDecl) (pSort := pSort) (wctx := pSlots + 96#64)
    (cbCtx := pSlots + 240#64) (trBuf := pSlots + 192#64) (proofOff := 40#64) (Q := Qmv)
    w hNoOom hAddrs hHs hHd hDS hS0 hSns h1S h1D
    (F := lkSfWpTriggerMem (pSlots + 192#64) 0#32 0#32 1#64 1#64 0#64 0#64 pSort ⋆
      (lkSfModeVCtxMem (pSlots + 240#64) witStRaw 0#64 (pSlots + 192#64) 0#64 0#64 pSort pSort
         0#64 0#64 0#64 100#64 100#64 0#64 ⋆
       (lkSfCtxMem pSlots witStRaw 0#64 100#64 100#64 0#32 0#32 ⋆
        lkSfIndTcOpsMem (pSlots + 40#64) witStepSafeIndAddrs.pWhnf witStepSafeIndAddrs.pInf
          witStepSafeIndAddrs.pChk witStepSafeIndAddrs.pEs witStepSafeIndAddrs.pEt
          witStepSafeIndAddrs.pDeq pSlots ⋆
        lkSfNativeBinCtxMem (pSlots + 344#64) witStRaw 0#64 0#64 0#64 0#64 (pSlots + 448#64)
          pMut pSort pSort 0#64 100#64 100#64 0#64 ⋆
        array64 (pSlots + 448#64) [0#64, 1#64, 1#64, 0#64, 0#64, 0#64, pSort, 0#64] ⋆
        array64 pMut [pSort] ⋆ Rsl)))
    (fun _ hF =>
      ⟨wit_sep_lift_l _ (fun _ => wit_trig_proof_cell) hF,
       wit_sep_lift_r _ (fun _ => wit_mv_blk_cell) hF,
       wit_sep_lift_r _ (fun _ => wit_mv_mrd_cell) hF⟩)
    (by dsimp only; fperm hmW)
    fun st' ex' m' hE' hMv' hDS' hDN' hm' => ⟨0#32, st', ex', _, _, rfl, rfl, hE', hMv', hDS',
      hDN', hm'⟩
private theorem wit_mode_v_accept {pDecl pSort pSlots pMut : BitVec 64} {st : DecodeSt}
    {m : Mem 64} {Rsl : Mem 64 → Prop}
    (w : LkDecodeZoneData witRt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty)
    (hNoOom : ¬ MultiMayOom w.regs 120) (hAddrs : w.addrs = [pSort, pDecl])
    (hHs : st.1 pSort = some witSort0Obj) (hHd : st.1 pDecl = some witEmptyIndObj128)
    (hDS : pDecl ≠ pSort) (hS0 : pSort ≠ 0#64) (hSns : isTaggedScalar pSort = false)
    (h1S : pSort ≠ 1#64) (h1D : pDecl ≠ 1#64)
    (hmW : let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      (w.mem ⋆ LkDecodeEnvData.empty.mem st witEnvRaw ⋆ td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆
       witStructs512Mem pSlots pSort pMut ⋆ array64 pMut [pSort] ⋆ Rsl) m) :
    let roots := bagAdd (bagSingle pDecl) (bagSingle pSort)
    Func.wpRoInd witStepSafeRo witProofGateAcceptEnv sfBotCodeSpec lk_sf_mode_v_check_proof.body
      (witRt, pSlots + 96#64, pSlots + 240#64, ()) m
      (fun (prfOk, ()) m' =>
        ∃ (werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag) (mvTc' : LkDecodeTcStateData)
          (F4 : Mem 64 → Prop),
          prfOk = 1#32 ∧ werr' = 0#32 ∧
          sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty ∧
          sfSafeMvTcInv st' witStRaw witEnvRaw mvTc' ∧
          lkDecodeModel.den st' pSort (.expr (.sort .zero)) ∧
          lkDecodeModel.den st' 1#64 (.nat 0) ∧
          (lkDecodeModel.inv witRt st'
              (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag (bagAdd mvTc'.bag roots))) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
             0#64 0#64 0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆
           LkDecodeEnvData.empty.mem st' witEnvRaw ⋆
           mvTc'.mem st' witStRaw witRt 0#64 witEnvRaw ⋆ F4) m') (fun _ _ _ _ => False) := by
  obtain ⟨hAMvE, _, hAFp, hASync, ⟨hAMal, hAFree⟩, ⟨hATci, hATcd⟩, ⟨hANil, hAChk⟩,
    ⟨hADeq, hADec⟩⟩ := witPGA_has_all
  have hChkM : SpecMono witTcCheckSpec := by
    unfold witTcCheckSpec
    exact fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ h hi => lkCps_mono lkIncSpec_mono h fun _ _ hq => hi _ _ hq
  have hDeqM : SpecMono witTcIsDefEqSpec := by
    unfold witTcIsDefEqSpec; exact fun _ _ _ _ _ _ h hi => hi _ _ h
  have hTciM : SpecMono lkTcInitSpec := fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨pl, R, hm0, hk⟩ hi =>
    ⟨pl, R, hm0, fun m' hm' => hi _ _ (hk m' hm')⟩
  exact lk_sf_mode_v_check_proof_wp witStepSafeRo witProofGateAcceptEnv sfBotCodeSpec
    (witAcceptMkExpSpec_mono 40#64) witFpSpec_mono
    (lkSfSyncCtxEnvSpec_mono lkTcStateClearCachesExtSpec_mono)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hTciM lkTcDestroyExtSpec_mono hChkM hDeqM
    lkDecReachSpec_mono hAMvE hAFp hASync hAMal hAFree hATci hATcd hANil hAChk hADeq hADec
    _ m _ _ (wit_mode_v_accept_spec w hNoOom hAddrs hHs hHd hDS hS0 hSns h1S h1D hmW)
private theorem wit_nb_accept_spec {pDecl pSort pSlots pMut : BitVec 64} {st : DecodeSt}
    {m : Mem 64} {Rsl : Mem 64 → Prop}
    (w : LkDecodeZoneData witRt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty)
    (hNoOom : ¬ MultiMayOom w.regs 120) (hAddrs : w.addrs = [pSort, pDecl])
    (hHs : st.1 pSort = some witSort0Obj) (hHd : st.1 pDecl = some witEmptyIndObj128)
    (hDS : pDecl ≠ pSort) (hS0 : pSort ≠ 0#64) (hSns : isTaggedScalar pSort = false)
    (h1S : pSort ≠ 1#64) (h1D : pDecl ≠ 1#64)
    (hmW : let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      (w.mem ⋆ LkDecodeEnvData.empty.mem st witEnvRaw ⋆ td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆
       witStructs512Mem pSlots pSort pMut ⋆ array64 pMut [pSort] ⋆ Rsl) m) :
    let roots := bagAdd (bagSingle pDecl) (bagSingle pSort)
    lkSfNbCheckProofSpec (witAcceptMkExpSpec 48#64) witFpSpec
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) c0MheapMallocSpec c0MheapFreeSpec
      lkTcInitSpec lkTcDestroyExtSpec witTcCheckSpec witTcIsDefEqSpec lkDecReachSpec
      (witRt, pSlots + 96#64, pSlots + 344#64, ()) m
      (fun (prfOk, ()) m' =>
        ∃ (werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag) (mvTc' : LkDecodeTcStateData)
          (F5 : Mem 64 → Prop),
          prfOk = 1#32 ∧ werr' = 0#32 ∧
          sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty ∧
          sfSafeMvTcInv st' witStRaw witEnvRaw mvTc' ∧
          lkDecodeModel.den st' pSort (.expr (.sort .zero)) ∧
          lkDecodeModel.den st' 1#64 (.nat 0) ∧
          (lkDecodeModel.inv witRt st'
              (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag (bagAdd mvTc'.bag roots))) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
             0#64 0#64 0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆
           LkDecodeEnvData.empty.mem st' witEnvRaw ⋆
           mvTc'.mem st' witStRaw witRt 0#64 witEnvRaw ⋆ F5) m') (fun _ _ _ _ => False) := by
  dsimp only at hmW; unfold witStructs512Mem at hmW
  dsimp only [lkSfNbCheckProofSpec]
  obtain ⟨R0, hR0⟩ := wit_head_pair (pSlots + 96#64) witEnvRaw (pSlots + 344#64 + 40#64)
    (pSlots + 448#64) (fun _ => wit_whnf_env_cell) (fun _ => wit_nb_trbuf_cell)
    (by fperm hmW :
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 0#32 0#32 0#32 0#32 0#64 0#64 ⋆
       (lkSfNativeBinCtxMem (pSlots + 344#64) witStRaw 0#64 0#64 0#64 0#64 (pSlots + 448#64)
         pMut pSort pSort 0#64 100#64 100#64 0#64 ⋆ _)) m)
  refine ⟨witEnvRaw, pSlots + 448#64, R0, hR0, ?_⟩
  let Qnb : Post [i32] := fun (prfOk, ()) m' =>
    ∃ (werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag) (mvTc' : LkDecodeTcStateData)
      (F5 : Mem 64 → Prop),
      prfOk = 1#32 ∧ werr' = 0#32 ∧
      sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty ∧
      sfSafeMvTcInv st' witStRaw witEnvRaw mvTc' ∧
      lkDecodeModel.den st' pSort (.expr (.sort .zero)) ∧
      lkDecodeModel.den st' 1#64 (.nat 0) ∧
      (lkDecodeModel.inv witRt st'
          (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag
            (bagAdd mvTc'.bag (bagAdd (bagSingle pDecl) (bagSingle pSort))))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
         0#64 0#64 0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆
       LkDecodeEnvData.empty.mem st' witEnvRaw ⋆
       mvTc'.mem st' witStRaw witRt 0#64 witEnvRaw ⋆ F5) m'
  exact wit_accept_check_proof_core (pDs := pDecl) (pSort := pSort) (wctx := pSlots + 96#64)
    (cbCtx := pSlots + 344#64) (trBuf := pSlots + 448#64) (proofOff := 48#64) (Q := Qnb)
    w hNoOom hAddrs hHs hHd hDS hS0 hSns h1S h1D
    (F := array64 (pSlots + 448#64) [0#64, 1#64, 1#64, 0#64, 0#64, 0#64, pSort, 0#64] ⋆
      (lkSfNativeBinCtxMem (pSlots + 344#64) witStRaw 0#64 0#64 0#64 0#64 (pSlots + 448#64)
         pMut pSort pSort 0#64 100#64 100#64 0#64 ⋆
       (lkSfCtxMem pSlots witStRaw 0#64 100#64 100#64 0#32 0#32 ⋆
        lkSfIndTcOpsMem (pSlots + 40#64) witStepSafeIndAddrs.pWhnf witStepSafeIndAddrs.pInf
          witStepSafeIndAddrs.pChk witStepSafeIndAddrs.pEs witStepSafeIndAddrs.pEt
          witStepSafeIndAddrs.pDeq pSlots ⋆
        lkSfWpTriggerMem (pSlots + 192#64) 0#32 0#32 1#64 1#64 0#64 0#64 pSort ⋆
        lkSfModeVCtxMem (pSlots + 240#64) witStRaw 0#64 (pSlots + 192#64) 0#64 0#64 pSort pSort
          0#64 0#64 0#64 100#64 100#64 0#64 ⋆
        array64 pMut [pSort] ⋆ Rsl)))
    (fun _ hF =>
      ⟨wit_sep_lift_l _ (fun _ => wit_arr8_cell6) hF,
       wit_sep_lift_r _ (fun _ => wit_nb_blk_cell) hF,
       wit_sep_lift_r _ (fun _ => wit_nb_mrd_cell) hF⟩)
    (by dsimp only; fperm hmW)
    fun st' ex' m' hE' hMv' hDS' hDN' hm' => ⟨0#32, st', ex', _, _, rfl, rfl, hE', hMv', hDS',
      hDN', hm'⟩
private theorem wit_nb_accept {pDecl pSort pSlots pMut : BitVec 64} {st : DecodeSt}
    {m : Mem 64} {Rsl : Mem 64 → Prop}
    (w : LkDecodeZoneData witRt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty)
    (hNoOom : ¬ MultiMayOom w.regs 120) (hAddrs : w.addrs = [pSort, pDecl])
    (hHs : st.1 pSort = some witSort0Obj) (hHd : st.1 pDecl = some witEmptyIndObj128)
    (hDS : pDecl ≠ pSort) (hS0 : pSort ≠ 0#64) (hSns : isTaggedScalar pSort = false)
    (h1S : pSort ≠ 1#64) (h1D : pDecl ≠ 1#64)
    (hmW : let td0 := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      (w.mem ⋆ LkDecodeEnvData.empty.mem st witEnvRaw ⋆ td0.mem st witStRaw witRt 0#64 witEnvRaw ⋆
       witStructs512Mem pSlots pSort pMut ⋆ array64 pMut [pSort] ⋆ Rsl) m) :
    let roots := bagAdd (bagSingle pDecl) (bagSingle pSort)
    Func.wpRoInd witStepSafeRo witProofGateAcceptEnv sfBotCodeSpec lk_sf_nb_check_proof.body
      (witRt, pSlots + 96#64, pSlots + 344#64, ()) m
      (fun (prfOk, ()) m' =>
        ∃ (werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag) (mvTc' : LkDecodeTcStateData)
          (F5 : Mem 64 → Prop),
          prfOk = 1#32 ∧ werr' = 0#32 ∧
          sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty ∧
          sfSafeMvTcInv st' witStRaw witEnvRaw mvTc' ∧
          lkDecodeModel.den st' pSort (.expr (.sort .zero)) ∧
          lkDecodeModel.den st' 1#64 (.nat 0) ∧
          (lkDecodeModel.inv witRt st'
              (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag (bagAdd mvTc'.bag roots))) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
             0#64 0#64 0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆
           LkDecodeEnvData.empty.mem st' witEnvRaw ⋆
           mvTc'.mem st' witStRaw witRt 0#64 witEnvRaw ⋆ F5) m') (fun _ _ _ _ => False) := by
  obtain ⟨_, hANbE, hAFp, hASync, ⟨hAMal, hAFree⟩, ⟨hATci, hATcd⟩, ⟨hANil, hAChk⟩,
    ⟨hADeq, hADec⟩⟩ := witPGA_has_all
  have hChkM : SpecMono witTcCheckSpec := by
    unfold witTcCheckSpec
    exact fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ h hi => lkCps_mono lkIncSpec_mono h fun _ _ hq => hi _ _ hq
  have hDeqM : SpecMono witTcIsDefEqSpec := by
    unfold witTcIsDefEqSpec; exact fun _ _ _ _ _ _ h hi => hi _ _ h
  have hTciM : SpecMono lkTcInitSpec := fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨pl, R, hm0, hk⟩ hi =>
    ⟨pl, R, hm0, fun m' hm' => hi _ _ (hk m' hm')⟩
  exact lk_sf_nb_check_proof_wp witStepSafeRo witProofGateAcceptEnv sfBotCodeSpec
    (witAcceptMkExpSpec_mono 48#64) witFpSpec_mono
    (lkSfSyncCtxEnvSpec_mono lkTcStateClearCachesExtSpec_mono)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hTciM lkTcDestroyExtSpec_mono hChkM hDeqM
    lkDecReachSpec_mono hANbE hAFp hASync hAMal hAFree hATci hATcd hANil hAChk hADeq hADec
    _ m _ _ (wit_nb_accept_spec w hNoOom hAddrs hHs hHd hDS hS0 hSns h1S h1D hmW)
public section
/-- Master `0`-hypothesis (`isForall = false`) witness on a single concrete real-mapped `Mem 64`
(`c0MultiHeapMod` via `wit_base_9reg_heap` with empty 33,500 B regions refuting `MultiMayOom` for
real `c0_mheap_malloc(120)`, paired with abstract TC/precheck boundary specs `witTcCheckSpec`
[`lkIncSpec`-backed], `witTcIsDefEqSpec` [`1#32`], `witOom*Spec`, `witGlueL2Mod`, and
`witAcceptMkExpSpec` in the accept conjuncts). Fires:
1. Bridge 1 (`sfCanonΓ3aIndPre` `"lk_env_add_inductive"` via `sfTcCoreTotalSafe_of_tc4_and_addInd`,
   exercising the compiled precheck/OOM rejection path; `#64 UnivAddIndTotalSafeWitness` covers
   full core inductive state execution).
2. Bridge 2a & 2b (`lk_sf_mode_v_check_proof_compiled_total_safe` &
   `lk_sf_nb_check_proof_compiled_total_safe`, `werr0 := 0#32`).
3. Bridge 2c & 2d (explicit non-vacuous `lk_tc_check -> lk_tc_is_def_eq -> prfOk = 1#32` ACCEPT
   execution on BOTH compiled `lk_sf_mode_v_check_proof.body` and `lk_sf_nb_check_proof.body`,
   proving `prfOk = 1#32 ∧ werr' = 0#32 ∧ lkDecodeModel.den st' pSort (.expr (.sort .zero)) ∧
   lkDecodeModel.den st' 1#64 (.nat 0)`). -/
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
             array64 pMut [pSort] ⋆ F3) m') (fun _ _ _ _ => False) ∧
      Func.wpRoInd witStepSafeRo witProofGateAcceptEnv sfBotCodeSpec lk_sf_mode_v_check_proof.body
        (witRt, pSlots + 96#64, pSlots + 240#64, ()) m
        (fun (prfOk, ()) m' =>
          ∃ (werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag) (mvTc' : LkDecodeTcStateData)
            (F4 : Mem 64 → Prop),
            prfOk = 1#32 ∧ werr' = 0#32 ∧
            sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty ∧
            sfSafeMvTcInv st' witStRaw witEnvRaw mvTc' ∧
            lkDecodeModel.den st' pSort (.expr (.sort .zero)) ∧
            lkDecodeModel.den st' 1#64 (.nat 0) ∧
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag (bagAdd mvTc'.bag roots))) ⋆
             TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
               0#64 0#64 0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆
             LkDecodeEnvData.empty.mem st' witEnvRaw ⋆
             mvTc'.mem st' witStRaw witRt 0#64 witEnvRaw ⋆ F4) m') (fun _ _ _ _ => False) ∧
      Func.wpRoInd witStepSafeRo witProofGateAcceptEnv sfBotCodeSpec lk_sf_nb_check_proof.body
        (witRt, pSlots + 96#64, pSlots + 344#64, ()) m
        (fun (prfOk, ()) m' =>
          ∃ (werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag) (mvTc' : LkDecodeTcStateData)
            (F5 : Mem 64 → Prop),
            prfOk = 1#32 ∧ werr' = 0#32 ∧
            sfSafeEnvInv st' witEnvRaw LkDecodeEnvData.empty ∧
            sfSafeMvTcInv st' witStRaw witEnvRaw mvTc' ∧
            lkDecodeModel.den st' pSort (.expr (.sort .zero)) ∧
            lkDecodeModel.den st' 1#64 (.nat 0) ∧
            (lkDecodeModel.inv witRt st'
                (bagAdd ex' (bagAdd LkDecodeEnvData.empty.bag (bagAdd mvTc'.bag roots))) ⋆
             TypeChecker.LiveAccelWp.lkWhnfCtxMem (pSlots + 96#64) witEnvRaw 0#64 0#64 0#64 0#64
               0#64 0#64 0#64 werr' 0#32 0#32 0#32 0#64 0#64 ⋆
             LkDecodeEnvData.empty.mem st' witEnvRaw ⋆
             mvTc'.mem st' witStRaw witRt 0#64 witEnvRaw ⋆ F5) m') (fun _ _ _ _ => False) := by
  obtain ⟨pDecl, pSort, pSlots, pMut, st, m, Rsl, w, hSl0, hSl40, hNoOom, hAddrs, hHs, hHd, hDS,
    hS0, hSns, h1S, h1D, hEnv, hTc, hMvTc, hDecl, hSort, hNat0, hRDecl, hRNat0, hmW, hm⟩ :=
    wit_glue_mem_exists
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
        ⟨werr', st', ex', mvTc', mvEnv', _, hEnv', hMvTc', fun h => ⟨(hOk h).1, (hOk h).2.1⟩, hm'⟩,
    wit_mode_v_accept w hNoOom hAddrs hHs hHd hDS hS0 hSns h1S h1D hmW,
    wit_nb_accept w hNoOom hAddrs hHs hHd hDS hS0 hSns h1S h1D hmW⟩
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
#assert_std3 witProofGateAcceptEnv
#assert_std3 nv_safeAddIndGlue_zero_hyp
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueWitness
