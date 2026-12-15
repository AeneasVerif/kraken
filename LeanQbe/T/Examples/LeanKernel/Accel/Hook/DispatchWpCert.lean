/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.CertBridge
public import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateProofs
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpProofs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed Whole-Module Certificate for `lkWpHookMod` (`Accel/Hook/DispatchWpCert`)

Assembles the closed whole-module soundness certificate for ALL `71` acyclic functions of
`lkWpHookMod` (`54` `lkHookDispatchMod` fns + `14` `ProofGate` fns + `3` `DispatchWp` fns;
`0` externs, `0` exits, `XPost := False`, `ModuleNoStackAlloc`, `<= std3`, `0` ISA imports):

1. Segment certificates `lkHookProofGateSegCert`, `lkHookDispatchWpSegCert`, and closed 71-fn
   `lkWpHookSegCert`, `lkWpHookMod_moduleOk`, `lkWpHookUnit`, `lkWpHookMod_noStackAlloc`.
2. Closed entrypoint corollaries under `lkWpHookFullEnv`:
   - `lk_ro_name_is_std3_axiom_sound`, `lk_ro_name_is_std_quot_sound`,
   - `lk_ro_cinfo_is_safe_decl_sound`, `lk_ro_cinfo_is_safe_decl_rejects_badQuot_sound`,
   - `lk_ro_check_expr_std3_sound`,
   - `lk_ro_check_expr_std3_rejects_falseElim_fvar_sound` (contradictory-context defense-in-depth),
   - `lk_ro_recognize_wp_trigger_sound`, `lk_hook_prepare_wp_ro_sound`.
3. Arch-parametric `LinkedCertScc` lifting theorem `lkWpHook_linkedCertScc_prepare_wp_ro_sound`
   (valid for both x86-64 and AArch64 with zero ISA imports).
4. Concrete persistent (`m_rc == 0`) `Mem 64` non-vacuity witnesses:
   - `nv_roThmValAt_sat`: `RoConstInfo (.thmInfo _)` + `RoThmValAt` (`TheoremVal.value` at `+16`),
   - `nv_lk_hook_prepare_wp_ro_sat`: `RoProofEnvRep` with `axInfo` (`propext`) + `defnInfo`
     (referencing `propext`), `RoWpHookConfig`, ground 4-arg `evalWpLqb0` trigger, `cap_pairs = 64`
     (128 zero words, genuinely taking the `rc = 0` path), `RoExprClosedStd3`,
     `roVerifyEnvPinnedPure = true`, and `Func.wp` preserving `Eq m_ro`.
5. `#assert_std3` axiom-hygiene guards on EVERY exported theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateProofs
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpProofs
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert

/-! ## 1. Segment Specification Tables (`54 + 14 + 3 = 71` Fns) -/

public section

@[expose] def lkHookProofGateSpecs : List SpecEntry :=
  [ ⟨"lk_ro_str_eq_packed", [i64, i64, i64, i64], [i32], lkRoStrEqPackedSpec, false⟩
  , ⟨"lk_ro_name_is_std3_axiom", [i64], [i32], lkRoNameIsStd3AxiomSpec, false⟩
  , ⟨"lk_ro_std_quot_tag", [i64], [i32], lkRoStdQuotTagSpec, false⟩
  , ⟨"lk_ro_name_is_std_quot", [i64], [i32], lkRoNameIsStdQuotSpec, false⟩
  , ⟨"lk_ro_cinfo_is_safe_decl", [i64], [i32], lkRoCinfoIsSafeDeclSpec, false⟩
  , ⟨"lk_ro_vis_contains", [i64, i64, i64], [i32], lkRoVisContainsSpec, false⟩
  , ⟨"lk_ro_vis_enqueue", [i64, i64, i64, i64], [i32], lkRoVisEnqueueSpec, false⟩
  , ⟨"lk_ro_enqueue_name_list", [i64, i64, i64, i64], [i32], lkRoEnqueueNameListSpec, false⟩
  , ⟨"lk_ro_enqueue_rec_ctors", [i64, i64, i64, i64], [i32], lkRoEnqueueRecCtorsSpec, false⟩
  , ⟨"lk_ro_enqueue_cinfo_names", [i64, i64, i64, i64], [i32], lkRoEnqueueCinfoNamesSpec, false⟩
  , ⟨"lk_ro_push_rec_rules", [i64, i64, i64, i64], [i32], lkRoPushRecRulesSpec, false⟩
  , ⟨"lk_ro_push_cinfo_exprs", [i64, i64, i64, i64], [i32], lkRoPushCinfoExprsSpec, false⟩
  , ⟨"lk_ro_scan_expr_stk", [i64, i64, i64], [i64], lkRoScanExprStkSpec, false⟩
  , ⟨"lk_ro_check_expr_std3", [i64, i64, i64], [i32], lkRoCheckExprStd3Spec, false⟩ ]

@[expose] def lkHookDispatchWpSpecs : List SpecEntry :=
  [ ⟨"lk_ro_fill_wp_base", [i64, i64, i64, i64, i64], [i32], lkRoFillWpBaseSpec, false⟩
  , ⟨"lk_ro_recognize_wp_trigger", [i64, i64, i64, i64], [i32], lkRoRecognizeWpTriggerSpec, false⟩
  , ⟨"lk_hook_prepare_wp_ro", [i64, i64, i64, i64, i64], [i32], lkHookPrepareWpRoSpec, false⟩ ]

@[expose] def lkWpHookFullSpecs : List SpecEntry :=
  lkHookFullSpecs ++ lkHookProofGateSpecs ++ lkHookDispatchWpSpecs

abbrev lkWpHookFullEnv : Env :=
  Env.ofTable lkWpHookFullSpecs

end

/-! ## 2. Segment Certificates & Closed 71-Function `ModuleOk` -/

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem allFns_wf_of_ball :
    ∀ {fs : List Fn}, (∀ f ∈ fs, f.Wf) → AllFns Fn.Wf fs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨h _ List.mem_cons_self, allFns_wf_of_ball fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

public section

theorem lkWpHookMod_checkAcyclicTrie : lkWpHookMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkHookProofGateSpecs_sigs :
    lkHookProofGateSpecs.map SpecEntry.sig = lkHookProofGate_fns.map Fn.sig := by rfl

theorem lkHookDispatchWpSpecs_sigs :
    lkHookDispatchWpSpecs.map SpecEntry.sig = lkHookDispatchWp_fns.map Fn.sig := by rfl

theorem lkWpHookFullSpecs_sigs :
    lkWpHookFullSpecs.map SpecEntry.sig = lkWpHookMod.fns.map Fn.sig := by rfl

theorem lkWpHookFullSpecs_nodup : (lkWpHookFullSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkWpHookFullSpecs.map SpecEntry.name = lkWpHookMod.fns.map Fn.name :=
    names_eq_of_sigs_eq lkWpHookFullSpecs_sigs
  exact nodup_of_checkAcyclicTrie lkWpHookMod_checkAcyclicTrie hnames

/-- Closed segment certificate for the 14 read-only `Hook/ProofGate` functions. -/
theorem lkHookProofGateSegCert :
    SegCert lkHookFullSpecs lkHookProofGate_fns lkHookProofGateSpecs := by
  intro Γ hDeps hOwn
  have hLeft := Env.Sat.left hDeps
  have hMid := Env.Sat.right hLeft
  have hCodec := Env.Sat.left hMid
  have hEnv := Env.Sat.right hMid
  have hPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec :=
    has_of_sat_mem hEnv (by simp [lkHookEnvSpecs])
  have hEData : Γ.Has "lk_ro_expr_data" lkRoExprDataSpec :=
    has_of_sat_mem hEnv (by simp [lkHookEnvSpecs])
  have hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec :=
    has_of_sat_mem hEnv (by simp [lkHookEnvSpecs])
  have hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec :=
    has_of_sat_mem hEnv (by simp [lkHookEnvSpecs])
  have hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hQuotTag : Γ.Has "lk_ro_std_quot_tag" lkRoStdQuotTagSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hStdQ : Γ.Has "lk_ro_name_is_std_quot" lkRoNameIsStdQuotSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hSafe : Γ.Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hVis : Γ.Has "lk_ro_vis_contains" lkRoVisContainsSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hEnqNms : Γ.Has "lk_ro_enqueue_name_list" lkRoEnqueueNameListSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hEnqRec : Γ.Has "lk_ro_enqueue_rec_ctors" lkRoEnqueueRecCtorsSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hEnqCi : Γ.Has "lk_ro_enqueue_cinfo_names" lkRoEnqueueCinfoNamesSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hPushRec : Γ.Has "lk_ro_push_rec_rules" lkRoPushRecRulesSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  have hScan : Γ.Has "lk_ro_scan_expr_stk" lkRoScanExprStkSpec :=
    has_of_sat_mem hOwn (by simp [lkHookProofGateSpecs])
  simp only [TableImpl, lkHookProofGate_fns, lkHookProofGateCore_fns, lkHookProofGateWalk_fns,
    List.cons_append, List.nil_append, lkHookProofGateSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_ro_str_eq_packed_wp Γ hPtr hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_name_is_std3_axiom_wp Γ hPtr hTag hGet hStrP⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_std_quot_tag_wp Γ hPtr hTag hGet hStrP⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_name_is_std_quot_wp Γ hQuotTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_cinfo_is_safe_decl_wp Γ hPtr hTag hGet hGet8 hStd3 hQuotTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_vis_contains_wp Γ hNameEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_vis_enqueue_wp Γ hVis⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_enqueue_name_list_wp Γ hPtr hTag hGet hEnq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_enqueue_rec_ctors_wp Γ hPtr hTag hGet hEnq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_enqueue_cinfo_names_wp Γ hTag hGet hEnq hEnqNms hEnqRec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_push_rec_rules_wp Γ hPtr hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_push_cinfo_exprs_wp Γ hTag hGet hPushRec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_scan_expr_stk_wp Γ hPtr hTag hGet hEData hEnq⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      lk_ro_check_expr_std3_wp Γ hPtr hTag hGet hGround hEnvFind hStd3 hStdQ hSafe
        hEnqCi hPushCi hScan⟩,
    trivial⟩

/-- Closed segment certificate for the 3 read-only `Hook/DispatchWp` functions. -/
theorem lkHookDispatchWpSegCert :
    SegCert (lkHookFullSpecs ++ lkHookProofGateSpecs)
      lkHookDispatchWp_fns lkHookDispatchWpSpecs := by
  intro Γ hDeps hOwn
  have hBase := Env.Sat.left hDeps
  have hPg := Env.Sat.right hDeps
  have hLeft := Env.Sat.left hBase
  have hDisp := Env.Sat.right hBase
  have hMid := Env.Sat.right hLeft
  have hCodec := Env.Sat.left hMid
  have hEnv := Env.Sat.right hMid
  have hPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hNatU64 : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec :=
    has_of_sat_mem hCodec (by simp [lkHookCodecSpecs])
  have hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec :=
    has_of_sat_mem hEnv (by simp [lkHookEnvSpecs])
  have hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec :=
    has_of_sat_mem hEnv (by simp [lkHookEnvSpecs])
  have hVerify : Γ.Has "lk_ro_verify_env_pinned" lkRoVerifyEnvPinnedSpec :=
    has_of_sat_mem hEnv (by simp [lkHookEnvSpecs])
  have hExtNat : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec :=
    has_of_sat_mem hDisp (by simp [lkHookDispatchSpecs])
  have hGate : Γ.Has "lk_ro_check_expr_std3" lkRoCheckExprStd3Spec :=
    has_of_sat_mem hPg (by simp [lkHookProofGateSpecs])
  have hFill : Γ.Has "lk_ro_fill_wp_base" lkRoFillWpBaseSpec :=
    has_of_sat_mem hOwn (by simp [lkHookDispatchWpSpecs])
  have hRec : Γ.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSpec :=
    has_of_sat_mem hOwn (by simp [lkHookDispatchWpSpecs])
  simp only [TableImpl, lkHookDispatchWp_fns, lkHookDispatchWpSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_ro_fill_wp_base_wp Γ hPtr hNatU64 hGround hExtNat⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      lk_ro_recognize_wp_trigger_wp Γ hPtr hTag hGet hNatU64 hNameEq hGround hExtNat hFill⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hook_prepare_wp_ro_wp Γ hRec hGate hVerify⟩,
    trivial⟩

/-- Closed whole-module segment certificate for ALL `71` functions in `lkWpHookMod`. -/
theorem lkWpHookSegCert : SegCert [] lkWpHookMod.fns lkWpHookFullSpecs := by
  intro Γ _ hOwn
  have hL := Env.Sat.left hOwn
  have hDispWp := Env.Sat.right hOwn
  have hBase := Env.Sat.left hL
  have hPg := Env.Sat.right hL
  have hMidImpl :=
    TableImpl.append_sigs (lkHookSegCert Γ (Env.Sat.nil Γ) hBase)
      lkHookFullSpecs_sigs (lkHookProofGateSegCert Γ hBase hPg)
  exact TableImpl.append_sigs hMidImpl
    (by simp only [List.map_append]; rw [lkHookFullSpecs_sigs, lkHookProofGateSpecs_sigs])
    (lkHookDispatchWpSegCert Γ hL hDispWp)

theorem lkWpHookFullEnv_sat : lkWpHookFullEnv.Sat lkWpHookFullSpecs :=
  Env.Sat.ofTable_self lkWpHookFullSpecs_nodup

theorem lkWpHookMod_allFns_wf : AllFns Fn.Wf lkWpHookMod.fns :=
  AllFns.append (AllFns.append lkHookDispatchMod_allFns_wf
    (allFns_wf_of_ball lkHookProofGate_fns_wf))
    (allFns_wf_of_ball lkHookDispatchWp_fns_wf)

/-- Closed whole-module soundness certificate (`ModuleOk`) for ALL `71` functions of
`lkWpHookMod`! -/
theorem lkWpHookMod_moduleOk : LeanQbe.T.ModuleOk lkWpHookFullEnv lkWpHookMod :=
  ModuleOk.ofCanonicalTrie lkWpHookMod_checkAcyclicTrie lkWpHookMod_allFns_wf
    (names_eq_of_sigs_eq lkWpHookFullSpecs_sigs)
    (fun Γ hOwn => lkWpHookSegCert Γ (Env.Sat.nil Γ) hOwn)

theorem lkWpHookMod_fn_sound {fn : Fn} (hfn : fn ∈ lkWpHookMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkWpHookFullEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkWpHookFullEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclicTrie lkWpHookMod_checkAcyclicTrie)
    (lkWpHookSegCert lkWpHookFullEnv (Env.Sat.nil lkWpHookFullEnv) lkWpHookFullEnv_sat)
    fn hfn xs m Q X hspec

/-- Closed verified `QbeUnit` bundling all `71` read-only functions of `lkWpHookMod`. -/
@[expose] def lkWpHookUnit : QbeUnit :=
  ⟨lkWpHookMod, lkWpHookFullEnv, lkWpHookMod_moduleOk⟩

instance lkWpHookMod_noStackAlloc : ModuleNoStackAlloc lkWpHookMod :=
  ⟨by t_kernel_rfl⟩

/-! ## 3. Closed Entrypoint Corollaries & Dual-Arch `LinkedCertScc` Lifting -/

private theorem has_wp {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkWpHookFullSpecs) : lkWpHookFullEnv.Has nm S :=
  has_of_sat_mem lkWpHookFullEnv_sat h

theorem lk_ro_name_is_std3_axiom_sound :
    ∀ xs m Q X, lkRoNameIsStd3AxiomSpec xs m Q X →
      Func.wp lkWpHookFullEnv lk_ro_name_is_std3_axiom.body xs m Q X :=
  lk_ro_name_is_std3_axiom_wp lkWpHookFullEnv
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))

theorem lk_ro_name_is_std_quot_sound :
    ∀ xs m Q X, lkRoNameIsStdQuotSpec xs m Q X →
      Func.wp lkWpHookFullEnv lk_ro_name_is_std_quot.body xs m Q X :=
  lk_ro_name_is_std_quot_wp lkWpHookFullEnv
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))

theorem lk_ro_cinfo_is_safe_decl_sound :
    ∀ xs m Q X, lkRoCinfoIsSafeDeclSpec xs m Q X →
      Func.wp lkWpHookFullEnv lk_ro_cinfo_is_safe_decl.body xs m Q X :=
  lk_ro_cinfo_is_safe_decl_wp lkWpHookFullEnv
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))

theorem lk_ro_cinfo_is_safe_decl_rejects_badQuot_sound
    {m_ro m : Mem 64} {R : Mem 64 → Prop} {ciPtr h : BitVec 64}
    {lps : List RoNameVal} {ty : RoExprVal} {qk : BitVec 8}
    (hci : RoConstInfo m_ro ciPtr (.quotInfo ⟨badQuotName h, lps, ty⟩ qk))
    (hm : (Eq m_ro ⋆ R) m) :
    Func.wp lkWpHookFullEnv lk_ro_cinfo_is_safe_decl.body (ciPtr, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  lk_ro_cinfo_is_safe_decl_rejects_badQuot_wp lkWpHookFullEnv
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    hci hm

theorem lk_ro_check_expr_std3_sound :
    ∀ xs m Q X, lkRoCheckExprStd3Spec xs m Q X →
      Func.wp lkWpHookFullEnv lk_ro_check_expr_std3.body xs m Q X :=
  lk_ro_check_expr_std3_wp lkWpHookFullEnv
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookEnvSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookEnvSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))

theorem lk_ro_recognize_wp_trigger_sound :
    ∀ xs m Q X, lkRoRecognizeWpTriggerSpec xs m Q X →
      Func.wp lkWpHookFullEnv lk_ro_recognize_wp_trigger.body xs m Q X :=
  lk_ro_recognize_wp_trigger_wp lkWpHookFullEnv
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookEnvSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookEnvSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookDispatchSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookDispatchWpSpecs]))

/-- Closed end-to-end soundness of `lk_hook_prepare_wp_ro` under `lkWpHookFullEnv` (`71` functions,
preserving `Eq m_ro` identically on upstream Lean heap memory). -/
theorem lk_hook_prepare_wp_ro_sound :
    ∀ xs m Q X, lkHookPrepareWpRoSpec xs m Q X →
      Func.wp lkWpHookFullEnv lk_hook_prepare_wp_ro.body xs m Q X :=
  lk_hook_prepare_wp_ro_wp lkWpHookFullEnv
    (has_wp (by simp [lkWpHookFullSpecs, lkHookDispatchWpSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookEnvSpecs]))

/-- Closed contradictory-context rejection under `lkWpHookFullEnv`: `False.elim (fvar x)` is
provably rejected (`r = 0#32`) even when `Expr.Data` cache bits are corrupted to `0#64`! -/
theorem lk_ro_check_expr_std3_rejects_falseElim_fvar_sound
    {m_ro m : Mem 64} {pe : RoProofEnv} {d dF dX h1 h2 hX : BitVec 64}
    {env proofPtr scPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps
      pairsPtr capPairs wlMaxSteps : BitVec 64}
    {stkWs visWs wlWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hpe : RoProofEnvRep m_ro env pe)
    (hpr : RoExpr m_ro proofPtr (falseElimFVarExpr d dF dX h1 h2 hX))
    (hsc : scPtr ≠ 0#64)
    (hsL : stkWs.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hvL : visWs.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hwL : wlWs.length = 2 * capPairs.toNat) (hw16 : 16 * capPairs.toNat < 2 ^ 64)
    (hm : (Eq m_ro ⋆ proofGateScratchMem scPtr exprStk exprCap exprSp visBuf visCap visLen
      maxSteps pairsPtr capPairs wlMaxSteps stkWs visWs wlWs ⋆ R) m) :
    Func.wp lkWpHookFullEnv lk_ro_check_expr_std3.body (env, proofPtr, scPtr, ()) m
      (fun (r, ()) m' => r = 0#32 ∧ ∃ R', (Eq m_ro ⋆ R') m') (fun _ _ _ _ => False) :=
  lk_ro_check_expr_std3_rejects_falseElim_fvar_wp lkWpHookFullEnv
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookEnvSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookEnvSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    (has_wp (by simp [lkWpHookFullSpecs, lkHookProofGateSpecs]))
    hpe hpr hsc hsL hs8 hvL hv8 hwL hw16 hm

/-- Arch-parametric `LinkedCertScc` lifting (valid for both x86-64 and AArch64):
every acyclic compiled certificate of ALL `71` functions of `lkWpHookMod` preserves
`lkHookPrepareWpRoSpec` directly in the machine-target semantics `cert.sem`! -/
theorem lkWpHook_linkedCertScc_prepare_wp_ro_sound {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCertScc T L lt hcl lkWpHookMod [] [] nX maxBound [])
    (hacyc : cert.AllAcyc) :
    ∀ xs m Q X, lkHookPrepareWpRoSpec xs m Q X →
      cert.sem (fun _ _ _ _ _ _ _ => False) "lk_hook_prepare_wp_ro"
        [i64, i64, i64, i64, i64] [i32] xs m Q X := by
  intro xs m Q X hspec
  refine cert.sem_of_moduleOk lkWpHookMod_moduleOk hacyc _
    (fun _ _ _ hx => nomatch hx) (f := lk_hook_prepare_wp_ro) ?_ ?_
  · simp [lkWpHookMod, lkHookDispatchWp_fns]
  · exact lkWpHookFullEnv_sat ⟨"lk_hook_prepare_wp_ro", _, _, lkHookPrepareWpRoSpec, false⟩
      (by simp [lkWpHookFullSpecs, lkHookDispatchWpSpecs]) xs m Q X hspec

/-! ## 4. Concrete Persistent (`m_rc == 0`) `Mem 64` Non-Vacuity Witnesses -/

private def nvWpBase : BitVec 64 := 0x10000#64
private def nvWpWord (i : Nat) : BitVec 64 := nvWpBase + BitVec.ofNat 64 (i * 8)
private def nvWpU64B (v : BitVec 64) : List UInt8 := Int.toBytes 8 v.toInt

private def nvWpPropextNm : RoNameVal := propextName 0x33#64
private def nvWpEvalNm : RoNameVal := .str .anon [0x65, 0x00] 0x55#64
private def nvWpTy : RoExprVal := .sort 0#64 .zero
private def nvWpPropextExpr : RoExprVal := .const 0#64 nvWpPropextNm []
private def nvWpEvalExpr : RoExprVal := .const 0#64 nvWpEvalNm []

private def nvWpPropextCi : RoConstInfoVal := .axInfo ⟨nvWpPropextNm, [], nvWpTy⟩ 0#8
private def nvWpEvalCi : RoConstInfoVal :=
  .defnInfo ⟨nvWpEvalNm, [], nvWpTy⟩ nvWpPropextExpr .opaque_ 1#8 []
private def nvWpPin : RoPinSpec := ⟨nvWpEvalNm, nvWpEvalCi, 1#32⟩

private def nvWpEnvBase : RoEnvModel :=
  { localMap := fun _ => none
    importedLookup := fun n =>
      if n == nvWpPropextNm then .found nvWpPropextCi
      else if n == nvWpEvalNm then .found nvWpEvalCi
      else .missing }

private def nvWpProofEnv : RoProofEnv :=
  { base := nvWpEnvBase, thmVal := fun _ => none }

private def nvWpTrigExpr : RoExprVal :=
  .app 0#64 (.app 0#64 (.app 0#64 (.app 0#64 (.const 0#64 nvWpEvalNm [])
    (.lit 0#64 (.natVal 1))) (.lit 0#64 (.natVal 1)))
    (.lit 0#64 (.natVal 0))) nvWpEvalExpr

private def nvWpRoWords : List (BitVec 64) :=
  [ -- [0..4] RoString "propext\0" (len 8)
    packLkHdr 0#32 0#16 0#8 249#8, 8#64, 8#64, 7#64, 0x00747865706F7270#64,
    -- [5..8] RoName nvWpPropextNm
    packLkHdr 0#32 24#16 2#8 1#8, 1#64, nvWpWord 0, 0x33#64,
    -- [9..13] RoString "e\0" (len 2)
    packLkHdr 0#32 0#16 0#8 249#8, 2#64, 2#64, 1#64, 0x65#64,
    -- [14..17] RoName nvWpEvalNm
    packLkHdr 0#32 24#16 2#8 1#8, 1#64, nvWpWord 9, 0x55#64,
    -- [18..20] RoExpr nvWpTy (.sort 0 .zero)
    packLkHdr 0#32 24#16 1#8 3#8, 1#64, 0#64,
    -- [21..24] RoExpr nvWpPropextExpr (.const 0 propext [])
    packLkHdr 0#32 32#16 2#8 4#8, nvWpWord 5, 1#64, 0#64,
    -- [25..28] RoExpr nvWpEvalExpr (.const 0 eval [])
    packLkHdr 0#32 32#16 2#8 4#8, nvWpWord 14, 1#64, 0#64,
    -- [29..32] RoConstValRep propext
    packLkHdr 0#32 32#16 3#8 0#8, nvWpWord 5, 1#64, nvWpWord 18,
    -- [33..35] LkAxiomVal propext (isUnsafe = 0) + [36..37] ConstantInfo.axInfo
    packLkHdr 0#32 24#16 1#8 0#8, nvWpWord 29, 0#64,
    packLkHdr 0#32 16#16 1#8 0#8, nvWpWord 33,
    -- [38..41] RoConstValRep eval
    packLkHdr 0#32 32#16 3#8 0#8, nvWpWord 14, 1#64, nvWpWord 18,
    -- [42..47] DefinitionVal eval (value = propextExpr, safety = 1) + [48..49] defnInfo
    packLkHdr 0#32 48#16 4#8 0#8, nvWpWord 38, nvWpWord 21, 1#64, 1#64, 1#64,
    packLkHdr 0#32 16#16 1#8 1#8, nvWpWord 42,
    -- [50..55] ConstTrie.leaf propext (50), eval (53)
    packLkHdr 0#32 24#16 2#8 0#8, nvWpWord 5, nvWpWord 36,
    packLkHdr 0#32 24#16 2#8 0#8, nvWpWord 14, nvWpWord 48,
    -- [56..60] Array [leaf_propext, leaf_eval]
    packLkHdr 0#32 0#16 0#8 246#8, 2#64, 2#64, nvWpWord 50, nvWpWord 53,
    -- [61..63] ConstTrie.inner (.anon, [2 leaves])
    packLkHdr 0#32 24#16 2#8 1#8, 1#64, nvWpWord 56,
    -- [64..66] ImportedTree.mod (.anon, inner)
    packLkHdr 0#32 24#16 2#8 0#8, 1#64, nvWpWord 61,
    -- [67..69] ImportedConsts (cache? = none, tree = mod)
    packLkHdr 0#32 24#16 2#8 0#8, 1#64, nvWpWord 64,
    -- [70..72] ConstMap (map1 = iconsts, map2 = empty scalar 1)
    packLkHdr 0#32 24#16 2#8 0#8, nvWpWord 67, 1#64,
    -- [73..74] Kernel.Environment (constants = cmap)
    packLkHdr 0#32 16#16 1#8 0#8, nvWpWord 70,
    -- [75..78] LkPinEntry [nvWpPin] (32 B)
    nvWpWord 14, nvWpWord 48, 1#64, 0#64,
    -- [79..82] LkWpHookConfig (rsl = 0, eval = nvWpEvalNm, pins = [nvWpPin], num_pins = 1)
    0#64, nvWpWord 14, nvWpWord 75, 1#64,
    -- [83..86] Literal.natVal 1 (scalar 3), Literal.natVal 0 (scalar 1)
    packLkHdr 0#32 16#16 1#8 0#8, 3#64,
    packLkHdr 0#32 16#16 1#8 0#8, 1#64,
    -- [87..92] Expr.lit 0 (.natVal 1), Expr.lit 0 (.natVal 0)
    packLkHdr 0#32 24#16 1#8 9#8, nvWpWord 83, 0#64,
    packLkHdr 0#32 24#16 1#8 9#8, nvWpWord 85, 0#64,
    -- [93..108] 4-arg Expr.app spine ending with nvWpEvalExpr (word 25)
    packLkHdr 0#32 32#16 2#8 5#8, nvWpWord 25, nvWpWord 87, 0#64,
    packLkHdr 0#32 32#16 2#8 5#8, nvWpWord 93, nvWpWord 87, 0#64,
    packLkHdr 0#32 32#16 2#8 5#8, nvWpWord 97, nvWpWord 90, 0#64,
    packLkHdr 0#32 32#16 2#8 5#8, nvWpWord 101, nvWpWord 25, 0#64,
    -- [109..114] Persistent TheoremVal (cval = evalCv, value = propextExpr, all = nil) + thmInfo
    packLkHdr 0#32 32#16 3#8 0#8, nvWpWord 38, nvWpWord 21, 1#64,
    packLkHdr 0#32 16#16 1#8 2#8, nvWpWord 109 ]

private def nvWpRoBytes : List UInt8 := nvWpRoWords.flatMap nvWpU64B
private def nvWpRoMem : Mem 64 := nvWpRoBytes.At nvWpBase

private theorem nvWp_flatMap_len :
    ∀ ws : List (BitVec 64), (ws.flatMap nvWpU64B).length = ws.length * 8
  | [] => rfl
  | w :: ws => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, nvWp_flatMap_len ws]
    have hl : (nvWpU64B w).length = 8 := Int.toBytes_length 8 _
    omega

private theorem nvWpRoWords_len : nvWpRoWords.length = 115 := rfl

private theorem nvWpRoBytes_len : nvWpRoBytes.length = 920 := by
  rw [nvWpRoBytes, nvWp_flatMap_len, nvWpRoWords_len]

private theorem nvWpRo_w {i : Nat} {v : BitVec 64} (hi : nvWpRoWords[i]? = some v) :
    RoCell64 nvWpRoMem (nvWpWord i) v := by
  have hilt : i < nvWpRoWords.length := (List.getElem?_eq_some_iff.mp hi).1
  have hv : nvWpRoWords[i] = v := (List.getElem?_eq_some_iff.mp hi).2
  have hsp : nvWpRoWords = nvWpRoWords.take i ++ (v :: nvWpRoWords.drop (i + 1)) := by
    have h1 := List.take_append_drop i nvWpRoWords
    have h2 : nvWpRoWords.drop i = v :: nvWpRoWords.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hilt, hv]
    rw [h2] at h1; exact h1.symm
  have hlenW := nvWpRoWords_len
  have htakeL : (nvWpRoWords.take i).length = i := List.length_take_of_le (by omega)
  have hflat : nvWpRoBytes =
      (nvWpRoWords.take i).flatMap nvWpU64B ++
        (nvWpU64B v ++ (nvWpRoWords.drop (i + 1)).flatMap nvWpU64B) := by
    calc nvWpRoBytes = nvWpRoWords.flatMap nvWpU64B := rfl
      _ = (nvWpRoWords.take i ++ (v :: nvWpRoWords.drop (i + 1))).flatMap nvWpU64B := by rw [← hsp]
      _ = (nvWpRoWords.take i).flatMap nvWpU64B ++
            (nvWpU64B v ++ (nvWpRoWords.drop (i + 1)).flatMap nvWpU64B) := by
          simp only [List.flatMap_append, List.flatMap_cons]
  have h0 : Eq (((nvWpRoWords.take i).flatMap nvWpU64B ++
      (nvWpU64B v ++ (nvWpRoWords.drop (i + 1)).flatMap nvWpU64B)).At nvWpBase) nvWpRoMem := by
    change _ = nvWpRoBytes.At nvWpBase; rw [← hflat]
  have htot : ((nvWpRoWords.take i).flatMap nvWpU64B).length +
      (nvWpU64B v ++ (nvWpRoWords.drop (i + 1)).flatMap nvWpU64B).length ≤ 2 ^ 64 := by
    rw [← List.length_append, ← hflat, nvWpRoBytes_len]; decide
  rw [eq_append_At nvWpBase _ _ htot, nvWp_flatMap_len, htakeL] at h0
  have htot2 : (nvWpU64B v).length +
      ((nvWpRoWords.drop (i + 1)).flatMap nvWpU64B).length ≤ 2 ^ 64 := by
    have hlv : (nvWpU64B v).length = 8 := Int.toBytes_length 8 v.toInt
    rw [hlv, nvWp_flatMap_len, List.length_drop, hlenW]; omega
  rw [eq_append_At (nvWpBase + BitVec.ofNat 64 (i * 8)) (nvWpU64B v) _ htot2] at h0
  refine ⟨Eq (((nvWpRoWords.take i).flatMap nvWpU64B).At nvWpBase) ⋆
    Eq (((nvWpRoWords.drop (i + 1)).flatMap nvWpU64B).At
      (nvWpBase + BitVec.ofNat 64 (i * 8) + BitVec.ofNat 64 (nvWpU64B v).length)), ?_⟩
  change (Eq ((nvWpU64B v).At (nvWpBase + BitVec.ofNat 64 (i * 8))) ⋆ _) nvWpRoMem
  sep_ac h0

private theorem nvWpRo_wa (i : Nat) {p v : BitVec 64} (hi : nvWpRoWords[i]? = some v)
    (hp : p = nvWpWord i) : RoCell64 nvWpRoMem p v := hp ▸ nvWpRo_w hi

private theorem nvWpRo_w32a (i : Nat) {p v : BitVec 64} (hi : nvWpRoWords[i]? = some v)
    (hp : p = nvWpWord i) (v32 : BitVec 32) (hsuf : List UInt8)
    (hsp : nvWpU64B v = Int.toBytes 4 v32.toInt ++ hsuf) :
    RoCell32 nvWpRoMem p v32 := by
  subst hp
  obtain ⟨R, hR⟩ := nvWpRo_w hi
  have h0 : (Eq ((Int.toBytes 4 v32.toInt ++ hsuf).At (nvWpWord i)) ⋆ R) nvWpRoMem := by
    change (Eq ((nvWpU64B v).At (nvWpWord i)) ⋆ R) nvWpRoMem at hR; rwa [← hsp]
  rw [eq_append_At (nvWpWord i) (Int.toBytes 4 v32.toInt) hsuf
    (by rw [← List.length_append, ← hsp, nvWpU64B, Int.toBytes_length]; decide)] at h0
  refine ⟨Eq (hsuf.At (nvWpWord i + BitVec.ofNat 64 (Int.toBytes 4 v32.toInt).length)) ⋆ R, ?_⟩
  sep_ac h0

private theorem nvWpRo_w8a (i : Nat) {p v : BitVec 64} (hi : nvWpRoWords[i]? = some v)
    (hp : p = nvWpWord i) (v8 : BitVec 8) (hsuf : List UInt8)
    (hsp : nvWpU64B v = Int.toBytes 1 v8.toInt ++ hsuf) :
    RoCell8 nvWpRoMem p v8 := by
  subst hp
  obtain ⟨R, hR⟩ := nvWpRo_w hi
  have h0 : (Eq ((Int.toBytes 1 v8.toInt ++ hsuf).At (nvWpWord i)) ⋆ R) nvWpRoMem := by
    change (Eq ((nvWpU64B v).At (nvWpWord i)) ⋆ R) nvWpRoMem at hR; rwa [← hsp]
  rw [eq_append_At (nvWpWord i) (Int.toBytes 1 v8.toInt) hsuf
    (by rw [← List.length_append, ← hsp, nvWpU64B, Int.toBytes_length]; decide)] at h0
  refine ⟨Eq (hsuf.At (nvWpWord i + BitVec.ofNat 64 (Int.toBytes 1 v8.toInt).length)) ⋆ R, ?_⟩
  sep_ac h0

private theorem nvWpRo_bsa (i : Nat) {p v : BitVec 64} (hi : nvWpRoWords[i]? = some v)
    (hp : p = nvWpWord i) (pre suf : List UInt8) (hsp : nvWpU64B v = pre ++ suf) :
    RoBytes nvWpRoMem p pre := by
  subst hp
  obtain ⟨R, hR⟩ := nvWpRo_w hi
  have h0 : (Eq ((pre ++ suf).At (nvWpWord i)) ⋆ R) nvWpRoMem := by
    change (Eq ((nvWpU64B v).At (nvWpWord i)) ⋆ R) nvWpRoMem at hR; rwa [← hsp]
  rw [eq_append_At (nvWpWord i) pre suf
    (by rw [← List.length_append, ← hsp, nvWpU64B, Int.toBytes_length]; decide)] at h0
  refine ⟨Eq (suf.At (nvWpWord i + BitVec.ofNat 64 pre.length)) ⋆ R, ?_⟩
  sep_ac h0

private theorem nvWpRo_propextNm : RoName nvWpRoMem (nvWpWord 5) nvWpPropextNm := by
  have hstr : RoString nvWpRoMem (nvWpWord 0) std3PropextBytes :=
    ⟨packLkHdr 0#32 0#16 0#8 249#8, by decide, by decide, by decide, by decide,
      nvWpRo_w (i := 0) rfl, nvWpRo_wa 1 rfl (by decide),
      nvWpRo_bsa 4 rfl (by decide) std3PropextBytes [] rfl⟩
  exact ⟨packLkHdr 0#32 24#16 2#8 1#8, 1#64, nvWpWord 0, by decide, by decide, by decide,
    nvWpRo_w (i := 5) rfl, nvWpRo_wa 6 rfl (by decide), nvWpRo_wa 7 rfl (by decide),
    nvWpRo_wa 8 rfl (by decide), rfl, hstr⟩

private theorem nvWpRo_evalNm : RoName nvWpRoMem (nvWpWord 14) nvWpEvalNm := by
  have hstr : RoString nvWpRoMem (nvWpWord 9) [0x65, 0x00] :=
    ⟨packLkHdr 0#32 0#16 0#8 249#8, by decide, by decide, by decide, by decide,
      nvWpRo_w (i := 9) rfl, nvWpRo_wa 10 rfl (by decide),
      nvWpRo_bsa 13 rfl (by decide) [0x65, 0x00] (List.replicate 6 0) rfl⟩
  exact ⟨packLkHdr 0#32 24#16 2#8 1#8, 1#64, nvWpWord 9, by decide, by decide, by decide,
    nvWpRo_w (i := 14) rfl, nvWpRo_wa 15 rfl (by decide), nvWpRo_wa 16 rfl (by decide),
    nvWpRo_wa 17 rfl (by decide), rfl, hstr⟩

private theorem nvWpRo_ty : RoExpr nvWpRoMem (nvWpWord 18) nvWpTy :=
  ⟨1#64, ⟨packLkHdr 0#32 24#16 1#8 3#8, by decide, by decide, by decide, by decide,
    nvWpRo_w (i := 18) rfl, nvWpRo_wa 20 rfl (by decide)⟩, nvWpRo_wa 19 rfl (by decide), rfl⟩

private theorem nvWpRo_propextExpr : RoExpr nvWpRoMem (nvWpWord 21) nvWpPropextExpr :=
  ⟨nvWpWord 5, 1#64, ⟨packLkHdr 0#32 32#16 2#8 4#8, by decide, by decide, by decide, by decide,
    nvWpRo_w (i := 21) rfl, nvWpRo_wa 24 rfl (by decide)⟩,
    nvWpRo_wa 22 rfl (by decide), nvWpRo_wa 23 rfl (by decide), nvWpRo_propextNm, rfl⟩

private theorem nvWpRo_evalExpr : RoExpr nvWpRoMem (nvWpWord 25) nvWpEvalExpr :=
  ⟨nvWpWord 14, 1#64, ⟨packLkHdr 0#32 32#16 2#8 4#8, by decide, by decide, by decide, by decide,
    nvWpRo_w (i := 25) rfl, nvWpRo_wa 28 rfl (by decide)⟩,
    nvWpRo_wa 26 rfl (by decide), nvWpRo_wa 27 rfl (by decide), nvWpRo_evalNm, rfl⟩

private theorem nvWpRo_propextCi : RoConstInfo nvWpRoMem (nvWpWord 36) nvWpPropextCi := by
  have hcv : RoConstValRep nvWpRoMem (nvWpWord 29) ⟨nvWpPropextNm, [], nvWpTy⟩ :=
    ⟨nvWpWord 5, 1#64, nvWpWord 18, by decide, by decide,
      nvWpRo_wa 30 rfl (by decide), nvWpRo_wa 31 rfl (by decide), nvWpRo_wa 32 rfl (by decide),
      nvWpRo_propextNm, rfl, nvWpRo_ty⟩
  exact ⟨packLkHdr 0#32 16#16 1#8 0#8, nvWpWord 33, nvWpWord 29,
    by decide, by decide, by decide, by decide, by decide,
    nvWpRo_w (i := 36) rfl, nvWpRo_wa 37 rfl (by decide), nvWpRo_wa 34 rfl (by decide),
    nvWpRo_w8a 35 rfl (by decide) 0#8 (List.replicate 7 0) rfl, hcv⟩

private theorem nvWpRo_evalCv : RoConstValRep nvWpRoMem (nvWpWord 38) ⟨nvWpEvalNm, [], nvWpTy⟩ :=
  ⟨nvWpWord 14, 1#64, nvWpWord 18, by decide, by decide,
    nvWpRo_wa 39 rfl (by decide), nvWpRo_wa 40 rfl (by decide), nvWpRo_wa 41 rfl (by decide),
    nvWpRo_evalNm, rfl, nvWpRo_ty⟩

private theorem nvWpRo_evalCi : RoConstInfo nvWpRoMem (nvWpWord 48) nvWpEvalCi :=
  ⟨packLkHdr 0#32 16#16 1#8 1#8, nvWpWord 42, nvWpWord 38, nvWpWord 21, 1#64, 1#64,
    by decide, by decide, by decide, by decide, by decide,
    nvWpRo_w (i := 48) rfl, nvWpRo_wa 49 rfl (by decide), nvWpRo_wa 43 rfl (by decide),
    nvWpRo_wa 44 rfl (by decide), nvWpRo_wa 45 rfl (by decide), nvWpRo_wa 46 rfl (by decide),
    nvWpRo_w8a 47 rfl (by decide) 1#8 (List.replicate 7 0) rfl,
    nvWpRo_evalCv, nvWpRo_propextExpr, rfl, rfl⟩

/-- Concrete persistent (`m_rc == 0`) witness for `RoConstInfo (.thmInfo cv)` + `RoThmValAt`
(verifying exact `TheoremVal.value` at `v + 16#64` on concrete `Mem 64`). -/
theorem nv_roThmValAt_sat :
    ∃ (m_ro : Mem 64) (ciPtr : BitVec 64) (cv : RoConstVal) (val : RoExprVal),
      RoConstInfo m_ro ciPtr (.thmInfo cv) ∧ RoThmValAt m_ro ciPtr val := by
  refine ⟨nvWpRoMem, nvWpWord 113, ⟨nvWpEvalNm, [], nvWpTy⟩, nvWpPropextExpr,
    ⟨packLkHdr 0#32 16#16 1#8 2#8, nvWpWord 109, nvWpWord 38,
      by decide, by decide, by decide, by decide, by decide,
      nvWpRo_w (i := 113) rfl, nvWpRo_wa 114 rfl (by decide), nvWpRo_wa 110 rfl (by decide),
      nvWpRo_evalCv⟩,
    ⟨nvWpWord 109, nvWpWord 21, nvWpRo_wa 114 rfl (by decide), nvWpRo_wa 111 rfl (by decide),
      nvWpRo_propextExpr⟩⟩

private theorem nvWpRo_proofEnv : RoProofEnvRep nvWpRoMem (nvWpWord 73) nvWpProofEnv := by
  have hmp : RoPHashMap nvWpRoMem 1#64 nvWpEnvBase.localMap := .inl ⟨.inr rfl, fun _ => rfl⟩
  have harr : RoArray nvWpRoMem (nvWpWord 56) [nvWpWord 50, nvWpWord 53] := by
    refine ⟨packLkHdr 0#32 0#16 0#8 246#8, by decide, by decide, by decide, by decide,
      nvWpRo_w (i := 56) rfl, nvWpRo_wa 57 rfl (by decide), ?_⟩
    have hsp : nvWpRoWords = nvWpRoWords.take 59 ++
        ([nvWpWord 50, nvWpWord 53] ++ nvWpRoWords.drop 61) := rfl
    have hflat : nvWpRoBytes = (nvWpRoWords.take 59).flatMap nvWpU64B ++
        (([nvWpWord 50, nvWpWord 53].flatMap nvWpU64B) ++
          (nvWpRoWords.drop 61).flatMap nvWpU64B) := by
      calc nvWpRoBytes = nvWpRoWords.flatMap nvWpU64B := rfl
        _ = (nvWpRoWords.take 59 ++ ([nvWpWord 50, nvWpWord 53] ++
              nvWpRoWords.drop 61)).flatMap nvWpU64B := by rw [← hsp]
        _ = _ := by simp only [List.flatMap_append]
    have h0 : Eq (((nvWpRoWords.take 59).flatMap nvWpU64B ++
        ([nvWpWord 50, nvWpWord 53].flatMap nvWpU64B ++
          (nvWpRoWords.drop 61).flatMap nvWpU64B)).At nvWpBase) nvWpRoMem := by
      change _ = nvWpRoBytes.At nvWpBase; rw [← hflat]
    have hlt59 : ((nvWpRoWords.take 59).flatMap nvWpU64B).length = 59 * 8 := by
      rw [nvWp_flatMap_len, List.length_take_of_le (by rw [nvWpRoWords_len]; omega)]
    have hlt2 : ([nvWpWord 50, nvWpWord 53].flatMap nvWpU64B).length = 16 := by
      rw [nvWp_flatMap_len]; rfl
    have hltD : ((nvWpRoWords.drop 61).flatMap nvWpU64B).length = 54 * 8 := by
      rw [nvWp_flatMap_len, List.length_drop, nvWpRoWords_len]
    rw [eq_append_At nvWpBase _ _ (by simp only [List.length_append, hlt59, hlt2, hltD]; omega),
      hlt59] at h0
    rw [eq_append_At (nvWpBase + BitVec.ofNat 64 (59 * 8)) _ _ (by omega)] at h0
    have haddr : nvWpBase + BitVec.ofNat 64 (59 * 8) = nvWpWord 56 + 24#64 := by decide
    rw [haddr] at h0
    have h2 : array64 (nvWpWord 56 + 24#64) [nvWpWord 50, nvWpWord 53]
        (([nvWpWord 50, nvWpWord 53].flatMap nvWpU64B).At (nvWpWord 56 + 24#64)) := by
      unfold array64
      have hlen1 : (nvWpU64B (nvWpWord 50)).length = 8 := Int.toBytes_length 8 _
      have hlen2 : (nvWpU64B (nvWpWord 53)).length = 8 := Int.toBytes_length 8 _
      have hcat : [nvWpWord 50, nvWpWord 53].flatMap nvWpU64B =
          nvWpU64B (nvWpWord 50) ++ nvWpU64B (nvWpWord 53) := by simp [List.flatMap_cons]
      have ha : Eq (([nvWpWord 50, nvWpWord 53].flatMap nvWpU64B).At (nvWpWord 56 + 24#64))
          (([nvWpWord 50, nvWpWord 53].flatMap nvWpU64B).At (nvWpWord 56 + 24#64)) := rfl
      rw [hcat, eq_append_At _ _ _ (by simp [hlen1, hlen2]), hlen1] at ha
      simpa [cell64, nvWpU64B, sep_emp] using ha
    let R0 : Mem 64 → Prop :=
      Eq (((nvWpRoWords.take 59).flatMap nvWpU64B).At nvWpBase) ⋆
      Eq (((nvWpRoWords.drop 61).flatMap nvWpU64B).At
        (nvWpWord 56 + 24#64 +
          BitVec.ofNat 64 ([nvWpWord 50, nvWpWord 53].flatMap nvWpU64B).length))
    have h1 : (Eq (([nvWpWord 50, nvWpWord 53].flatMap nvWpU64B).At (nvWpWord 56 + 24#64)) ⋆ R0)
        nvWpRoMem := by dsimp only [R0]; sep_ac h0
    exact ⟨R0, sep_mono (fun _ heq => heq ▸ h2) h1⟩
  let mp : RoNameVal → Option RoConstInfoVal := fun n =>
    if n == nvWpPropextNm then some nvWpPropextCi
    else if n == nvWpEvalNm then some nvWpEvalCi
    else none
  have hct : RoCTrie nvWpRoMem 64 (nvWpWord 61) .anon mp := by
    refine ⟨packLkHdr 0#32 24#16 2#8 1#8, by decide, by decide, nvWpRo_w (i := 61) rfl,
      .inr (.inl ⟨by decide, nvWpWord 56, [nvWpWord 50, nvWpWord 53],
        nvWpRo_wa 63 rfl (by decide), harr, ?_⟩)⟩
    intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl
    · refine ⟨nvWpWord 5, nvWpPropextNm, rfl,
        ⟨packLkHdr 0#32 24#16 2#8 0#8, by decide, by decide, nvWpRo_w (i := 50) rfl,
          nvWpRo_wa 51 rfl (by decide), nvWpRo_propextNm⟩,
        ⟨packLkHdr 0#32 24#16 2#8 0#8, by decide, by decide, nvWpRo_w (i := 50) rfl,
          .inl ⟨by decide, nvWpWord 36, nvWpPropextCi, nvWpRo_wa 52 rfl (by decide),
            nvWpRo_propextCi, by simp [mp]⟩⟩⟩
    · refine ⟨nvWpWord 14, nvWpEvalNm, rfl,
        ⟨packLkHdr 0#32 24#16 2#8 0#8, by decide, by decide, nvWpRo_w (i := 53) rfl,
          nvWpRo_wa 54 rfl (by decide), nvWpRo_evalNm⟩,
        ⟨packLkHdr 0#32 24#16 2#8 0#8, by decide, by decide, nvWpRo_w (i := 53) rfl,
          .inl ⟨by decide, nvWpWord 48, nvWpEvalCi, nvWpRo_wa 55 rfl (by decide),
            nvWpRo_evalCi, by
              dsimp only [mp]
              rw [show (nvWpEvalNm == nvWpPropextNm) = false from by decide,
                show (nvWpEvalNm == nvWpEvalNm) = true from rfl]
              rfl⟩⟩⟩
  have hit : RoITree nvWpRoMem 64 (nvWpWord 64) .anon nvWpEnvBase.importedLookup :=
    ⟨packLkHdr 0#32 24#16 2#8 0#8, by decide, by decide, nvWpRo_w (i := 64) rfl,
      .inl ⟨by decide, nvWpWord 61, mp, nvWpRo_wa 66 rfl (by decide), hct,
        fun n c h => by
          dsimp only [mp] at h; dsimp only [nvWpEnvBase]
          split at h
          · cases Option.some.inj h; simp [*]
          · split at h
            · cases Option.some.inj h; simp [*]
            · cases h⟩⟩
  refine ⟨⟨nvWpWord 70, 1#64, nvWpWord 67, nvWpWord 64,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      nvWpRo_wa 74 rfl (by decide), nvWpRo_wa 71 rfl (by decide),
      nvWpRo_wa 72 rfl (by decide), nvWpRo_wa 69 rfl (by decide), hmp, hit⟩, ?_⟩
  intro nm ci hfind
  dsimp only [roEnvFindPure, nvWpProofEnv, nvWpEnvBase] at hfind
  by_cases h1 : nm = nvWpPropextNm
  · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at hfind
    cases Option.some.inj hfind
    exact ⟨⟨(fun _ h => nomatch h), fun e he nm' hnm' => by
      change e ∈ [nvWpTy] at he; rw [List.mem_singleton] at he; subst he
      simp [nvWpTy, roExprConsts] at hnm'⟩, trivial⟩
  · simp only [beq_false_of_ne h1] at hfind
    by_cases h2 : nm = nvWpEvalNm
    · subst h2; simp only [beq_self_eq_true, ↓reduceIte] at hfind
      cases Option.some.inj hfind
      refine ⟨⟨(fun _ h => nomatch h), fun e he nm' hnm' => ?_⟩, trivial⟩
      change e ∈ [nvWpTy, nvWpPropextExpr] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp [nvWpTy, roExprConsts] at hnm'
      · change nm' ∈ [nvWpPropextNm] at hnm'
        rw [List.mem_singleton] at hnm'; subst hnm'; decide
    · simp [beq_false_of_ne h2] at hfind

private theorem nvWpRo_cfg :
    RoWpHookConfig nvWpRoMem (nvWpWord 79) none (some nvWpEvalNm) [nvWpPin] := by
  refine ⟨0#64, nvWpWord 14, nvWpWord 75, by decide,
    nvWpRo_w (i := 79) rfl, nvWpRo_wa 80 rfl (by decide),
    nvWpRo_wa 81 rfl (by decide), nvWpRo_wa 82 rfl (by decide),
    rfl, ⟨by decide, nvWpRo_evalNm, by decide⟩, fun _ => by decide, by decide, ?_⟩
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  exact ⟨nvWpWord 14, nvWpWord 48,
    nvWpRo_wa 75 rfl (by decide), nvWpRo_wa 76 rfl (by decide),
    nvWpRo_w32a 77 rfl (by decide) 1#32 (List.replicate 4 0) rfl,
    nvWpRo_evalNm, (by change nvWpEvalNm.depth ≤ 64; decide), nvWpRo_evalCi⟩

private theorem nvWpRo_trig : RoExpr nvWpRoMem (nvWpWord 105) nvWpTrigExpr := by
  have hl1 : RoExpr nvWpRoMem (nvWpWord 87) (.lit 0#64 (.natVal 1)) :=
    ⟨nvWpWord 83, ⟨packLkHdr 0#32 24#16 1#8 9#8, by decide, by decide, by decide, by decide,
      nvWpRo_w (i := 87) rfl, nvWpRo_wa 89 rfl (by decide)⟩, nvWpRo_wa 88 rfl (by decide),
      ⟨packLkHdr 0#32 16#16 1#8 0#8, 3#64, by decide, by decide, by decide,
        nvWpRo_w (i := 83) rfl, nvWpRo_wa 84 rfl (by decide), .inl ⟨by decide, by decide⟩⟩⟩
  have hl0 : RoExpr nvWpRoMem (nvWpWord 90) (.lit 0#64 (.natVal 0)) :=
    ⟨nvWpWord 85, ⟨packLkHdr 0#32 24#16 1#8 9#8, by decide, by decide, by decide, by decide,
      nvWpRo_w (i := 90) rfl, nvWpRo_wa 92 rfl (by decide)⟩, nvWpRo_wa 91 rfl (by decide),
      ⟨packLkHdr 0#32 16#16 1#8 0#8, 1#64, by decide, by decide, by decide,
        nvWpRo_w (i := 85) rfl, nvWpRo_wa 86 rfl (by decide), .inl ⟨by decide, by decide⟩⟩⟩
  have ha1 : RoExpr nvWpRoMem (nvWpWord 93)
      (.app 0#64 (.const 0#64 nvWpEvalNm []) (.lit 0#64 (.natVal 1))) :=
    ⟨nvWpWord 25, nvWpWord 87, ⟨packLkHdr 0#32 32#16 2#8 5#8, by decide, by decide, by decide,
      by decide, nvWpRo_w (i := 93) rfl, nvWpRo_wa 96 rfl (by decide)⟩,
      nvWpRo_wa 94 rfl (by decide), nvWpRo_wa 95 rfl (by decide), nvWpRo_evalExpr, hl1⟩
  have ha2 : RoExpr nvWpRoMem (nvWpWord 97)
      (.app 0#64 (.app 0#64 (.const 0#64 nvWpEvalNm []) (.lit 0#64 (.natVal 1)))
        (.lit 0#64 (.natVal 1))) :=
    ⟨nvWpWord 93, nvWpWord 87, ⟨packLkHdr 0#32 32#16 2#8 5#8, by decide, by decide, by decide,
      by decide, nvWpRo_w (i := 97) rfl, nvWpRo_wa 100 rfl (by decide)⟩,
      nvWpRo_wa 98 rfl (by decide), nvWpRo_wa 99 rfl (by decide), ha1, hl1⟩
  have ha3 : RoExpr nvWpRoMem (nvWpWord 101)
      (.app 0#64 (.app 0#64 (.app 0#64 (.const 0#64 nvWpEvalNm []) (.lit 0#64 (.natVal 1)))
        (.lit 0#64 (.natVal 1))) (.lit 0#64 (.natVal 0))) :=
    ⟨nvWpWord 97, nvWpWord 90, ⟨packLkHdr 0#32 32#16 2#8 5#8, by decide, by decide, by decide,
      by decide, nvWpRo_w (i := 101) rfl, nvWpRo_wa 104 rfl (by decide)⟩,
      nvWpRo_wa 102 rfl (by decide), nvWpRo_wa 103 rfl (by decide), ha2, hl0⟩
  exact ⟨nvWpWord 101, nvWpWord 25, ⟨packLkHdr 0#32 32#16 2#8 5#8, by decide, by decide, by decide,
    by decide, nvWpRo_w (i := 105) rfl, nvWpRo_wa 108 rfl (by decide)⟩,
    nvWpRo_wa 106 rfl (by decide), nvWpRo_wa 107 rfl (by decide), ha3, nvWpRo_evalExpr⟩

private theorem nvWp_closed_std3 : RoExprClosedStd3 nvWpProofEnv nvWpEvalExpr := by
  refine ⟨⟨(by decide : (0#64 &&& lkNoFVarMVarLParamMask) = 0#64), fun _ hm => nomatch hm⟩,
    fun nm hreach => ?_⟩
  rcases hreach with ⟨nm0, hnm0, hr⟩
  change nm0 ∈ [nvWpEvalNm] at hnm0; rw [List.mem_singleton] at hnm0; subst hnm0
  cases hr with
  | refl =>
    exact ⟨nvWpEvalCi, by decide, by decide, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ => by decide),
      fun e he => by
        change e ∈ [nvWpTy, nvWpPropextExpr] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨by decide, trivial⟩
        · exact ⟨by decide, fun _ hm => nomatch hm⟩⟩
  | step hstep hr2 =>
    rcases hstep with ⟨ci, hf, hdep⟩
    have hci : ci = nvWpEvalCi := by
      have : roEnvFindPure nvWpProofEnv.base nvWpEvalNm = some nvWpEvalCi := by decide
      rw [this] at hf; exact (Option.some.inj hf).symm
    subst hci
    rcases hdep with hnm | ⟨e, he, hmem⟩
    · simp [nvWpEvalCi, roConstInfoDeclNames] at hnm
    · change e ∈ [nvWpTy, nvWpPropextExpr] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp [nvWpTy, roExprConsts] at hmem
      · change _ ∈ [nvWpPropextNm] at hmem; rw [List.mem_singleton] at hmem; subst hmem
        cases hr2 with
        | refl =>
          exact ⟨nvWpPropextCi, by decide, by decide, (fun _ _ _ => by decide),
            (fun _ _ h => by cases h), (fun _ => by decide), fun e' he' => by
              change e' ∈ [nvWpTy] at he'; rw [List.mem_singleton] at he'; subst he'
              exact ⟨by decide, trivial⟩⟩
        | step hstep2 _ =>
          rcases hstep2 with ⟨ci2, hf2, hdep2⟩
          have hci2 : ci2 = nvWpPropextCi := by
            have : roEnvFindPure nvWpProofEnv.base nvWpPropextNm = some nvWpPropextCi := by decide
            rw [this] at hf2; exact (Option.some.inj hf2).symm
          subst hci2
          rcases hdep2 with hnm2 | ⟨e2, he2, hmem2⟩
          · simp [nvWpPropextCi, roConstInfoDeclNames] at hnm2
          · change e2 ∈ [nvWpTy] at he2; rw [List.mem_singleton] at he2; subst he2
            simp [nvWpTy, roExprConsts] at hmem2

private theorem nvWp_words_array64 (p : BitVec 64) :
    ∀ (ws : List (BitVec 64)), ws.length * 8 < 2 ^ 64 →
      array64 p ws ((ws.flatMap nvWpU64B).At p)
  | [], _ => by simp only [List.flatMap_nil, array64, emp_iff]; exact list_At_nil_eq_empty p
  | w :: rest, hk => by
    have hl : (nvWpU64B w).length = 8 := Int.toBytes_length 8 _
    have hrl : (rest.flatMap nvWpU64B).length = rest.length * 8 := nvWp_flatMap_len rest
    have hm : Eq ((nvWpU64B w ++ rest.flatMap nvWpU64B).At p)
        (((w :: rest).flatMap nvWpU64B).At p) := rfl
    rw [eq_append_At p (nvWpU64B w) _ (by simp only [hl, hrl]; simp at hk; omega), hl] at hm
    have ih := nvWp_words_array64 (p + 8#64) rest (by simp at hk; omega)
    exact sep_mono_r (fun _ h => h ▸ ih) hm

private theorem nvWp_array64_split (p : BitVec 64) :
    ∀ (a b : List (BitVec 64)),
      array64 p (a ++ b) = (array64 p a ⋆ array64 (p + BitVec.ofNat 64 (a.length * 8)) b)
  | [], b => by ext m; simp [array64, emp_sep]
  | w :: a, b => by
    ext m; simp only [List.cons_append, List.length_cons, array64]
    have h8 : (8 : BitVec 64) = 8#64 := rfl
    rw [h8, nvWp_array64_split (p + 8#64) a b,
      show p + 8#64 + BitVec.ofNat 64 (a.length * 8) =
        p + BitVec.ofNat 64 ((a.length + 1) * 8) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      ← sep_assoc]

private theorem nvWp_zero_cell64_to_two32 (p : BitVec 64) :
    cell64 p 0#64 = (cell (t := i32) p 0#32 ⋆ cell (t := i32) (p + 4#64) 0#32) := by
  have hsp : Int.toBytes 8 (0#64 : BitVec 64).toInt =
      Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt := rfl
  ext m
  have hAt := eq_append_At p (Int.toBytes 4 (0#32 : BitVec 32).toInt)
    (Int.toBytes 4 (0#32 : BitVec 32).toInt) (by decide)
  change (Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At p)) m ↔ _
  rw [hsp, hAt]; rfl

private def nvWpMutBase : BitVec 64 := nvWpBase + 920#64
private def nvWpPgPtr : BitVec 64 := nvWpMutBase
private def nvWpStkPtr : BitVec 64 := nvWpMutBase + 80#64
private def nvWpVisPtr : BitVec 64 := nvWpMutBase + 112#64
private def nvWpPairsPtr : BitVec 64 := nvWpMutBase + 144#64
private def nvWpTrigPtr : BitVec 64 := nvWpMutBase + 1168#64

private def nvWpPgHdrWords : List (BitVec 64) :=
  [nvWpStkPtr, 4#64, 0#64, nvWpVisPtr, 4#64, 0#64, 64#64, nvWpPairsPtr, 64#64, 64#64]
private def nvWpStkWords : List (BitVec 64) := [0#64, 0#64, 0#64, 0#64]
private def nvWpVisWords : List (BitVec 64) := [0#64, 0#64, 0#64, 0#64]
private def nvWpPairsWords : List (BitVec 64) := List.replicate 128 0#64
private def nvWpTrigWords : List (BitVec 64) := [0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
private def nvWpMutWords : List (BitVec 64) :=
  nvWpPgHdrWords ++ nvWpStkWords ++ nvWpVisWords ++ nvWpPairsWords ++ nvWpTrigWords

/-- Concrete persistent (`m_rc == 0`) `Mem 64` non-vacuity witness for `lk_hook_prepare_wp_ro_sound`
with a real `defnInfo` -> `propext` transitive chain, `wl.cap_pairs = 64` (128 zero words, taking
the genuine `rc = 0` path), `RoProofEnvRep`, `RoWpHookConfig`, `RoExprClosedStd3`,
`roVerifyEnvPinnedPure = true`, `roRecognizeWpTriggerPure = some _`, and `Eq nvWpRoMem`
preserved! -/
theorem nv_lk_hook_prepare_wp_ro_sat :
    ∃ (m_ro m0 : Mem 64) (pe : RoProofEnv) (ex proofEx : RoExprVal) (evalNm : RoNameVal)
      (pins : List RoPinSpec) (envPtr exprPtr cfgPtr pgPtr trigPtr : BitVec 64),
      pins ≠ [] ∧
      RoProofEnvRep m_ro envPtr pe ∧
      RoExpr m_ro exprPtr ex ∧
      RoWpHookConfig m_ro cfgPtr none (some evalNm) pins ∧
      roVerifyEnvPinnedPure pe.base pins = true ∧
      (roRecognizeWpTriggerPure ex none (some evalNm)).isSome = true ∧
      RoExprClosedStd3 pe proofEx ∧
      Func.wp lkWpHookFullEnv lk_hook_prepare_wp_ro.body
        (envPtr, exprPtr, cfgPtr, pgPtr, trigPtr, ()) m0
        (fun _ m' => ∃ R, (Eq m_ro ⋆ R) m')
        (fun _ _ _ _ => False) := by
  let mutBytes : List UInt8 := nvWpMutWords.flatMap nvWpU64B
  let m0 : Mem 64 := (nvWpRoBytes ++ mutBytes).At nvWpBase
  refine ⟨nvWpRoMem, m0, nvWpProofEnv, nvWpTrigExpr, nvWpEvalExpr, nvWpEvalNm, [nvWpPin],
    nvWpWord 73, nvWpWord 105, nvWpWord 79, nvWpPgPtr, nvWpTrigPtr,
    by decide, nvWpRo_proofEnv, nvWpRo_trig, nvWpRo_cfg, by decide, by decide,
    nvWp_closed_std3, ?_⟩
  have hL0 : nvWpPgHdrWords.length = 10 := rfl
  have hL1 : nvWpStkWords.length = 4 := rfl
  have hL2 : nvWpVisWords.length = 4 := rfl
  have hL3 : nvWpPairsWords.length = 128 := List.length_replicate
  have hL4 : nvWpTrigWords.length = 6 := rfl
  have hLmut : nvWpMutWords.length = 152 := by
    unfold nvWpMutWords; simp only [List.length_append, hL0, hL1, hL2, hL3, hL4]
  have hsplit0 : (Eq nvWpRoMem ⋆ Eq (mutBytes.At nvWpMutBase)) m0 := by
    have h0 : Eq ((nvWpRoBytes ++ mutBytes).At nvWpBase) m0 := rfl
    have hlen := nvWpRoBytes_len
    have hmlen : mutBytes.length = 1216 := by rw [nvWp_flatMap_len, hLmut]
    rw [eq_append_At nvWpBase nvWpRoBytes mutBytes (by omega), hlen] at h0; exact h0
  have hmutArr : array64 nvWpMutBase nvWpMutWords (mutBytes.At nvWpMutBase) :=
    nvWp_words_array64 nvWpMutBase nvWpMutWords (by rw [hLmut]; decide)
  have hsp1 : array64 nvWpMutBase nvWpMutWords =
      (array64 nvWpPgPtr nvWpPgHdrWords ⋆ array64 nvWpStkPtr nvWpStkWords ⋆
        array64 nvWpVisPtr nvWpVisWords ⋆ array64 nvWpPairsPtr nvWpPairsWords ⋆
        array64 nvWpTrigPtr nvWpTrigWords) := by
    unfold nvWpMutWords
    rw [nvWp_array64_split, nvWp_array64_split, nvWp_array64_split, nvWp_array64_split]
    have e1 : nvWpMutBase + BitVec.ofNat 64 (nvWpPgHdrWords.length * 8) = nvWpStkPtr := by
      rw [hL0]; decide
    have e2 : nvWpMutBase + BitVec.ofNat 64 ((nvWpPgHdrWords ++ nvWpStkWords).length * 8) =
        nvWpVisPtr := by simp only [List.length_append, hL0, hL1]; decide
    have e3 : nvWpMutBase + BitVec.ofNat 64
        (((nvWpPgHdrWords ++ nvWpStkWords) ++ nvWpVisWords).length * 8) = nvWpPairsPtr := by
      simp only [List.length_append, hL0, hL1, hL2]; decide
    have e4 : nvWpMutBase + BitVec.ofNat 64
        ((((nvWpPgHdrWords ++ nvWpStkWords) ++ nvWpVisWords) ++ nvWpPairsWords).length * 8) =
          nvWpTrigPtr := by simp only [List.length_append, hL0, hL1, hL2, hL3]; decide
    rw [e1, e2, e3, e4]; rfl
  have hpgEq : (array64 nvWpPgPtr nvWpPgHdrWords ⋆ array64 nvWpStkPtr nvWpStkWords ⋆
      array64 nvWpVisPtr nvWpVisWords ⋆ array64 nvWpPairsPtr nvWpPairsWords) =
      proofGateScratchMem nvWpPgPtr nvWpStkPtr 4#64 0#64 nvWpVisPtr 4#64 0#64 64#64
        nvWpPairsPtr 64#64 64#64 nvWpStkWords nvWpVisWords nvWpPairsWords := by
    unfold nvWpPgHdrWords proofGateScratchMem proofGateScratchHdrMem worklistMem
    simp only [array64, sep_emp]
    have h8 : (8 : BitVec 64) = 8#64 := rfl
    have e : nvWpPgPtr + 8#64 + 8#64 = nvWpPgPtr + 16#64 ∧
        nvWpPgPtr + 16#64 + 8#64 = nvWpPgPtr + 24#64 ∧
        nvWpPgPtr + 24#64 + 8#64 = nvWpPgPtr + 32#64 ∧
        nvWpPgPtr + 32#64 + 8#64 = nvWpPgPtr + 40#64 ∧
        nvWpPgPtr + 40#64 + 8#64 = nvWpPgPtr + 48#64 ∧
        nvWpPgPtr + 48#64 + 8#64 = nvWpPgPtr + 56#64 ∧
        nvWpPgPtr + 56#64 + 8#64 = nvWpPgPtr + 56#64 + 8#64 ∧
        nvWpPgPtr + 56#64 + 8#64 + 8#64 = nvWpPgPtr + 56#64 + 16#64 := by decide
    rcases e with ⟨e2, e3, e4, e5, e6, e7, _, e9⟩
    rw [h8, e2, e3, e4, e5, e6, e7, e9]
    ext m; constructor <;> intro h <;> sep_ac h
  have htrEq : array64 nvWpTrigPtr nvWpTrigWords =
      triggerMem nvWpTrigPtr 0#32 0#32 0#64 0#64 0#64 0#64 0#64 := by
    unfold nvWpTrigWords triggerMem
    simp only [array64, sep_emp]
    rw [← nvWp_zero_cell64_to_two32 nvWpTrigPtr]
    have h8 : (8 : BitVec 64) = 8#64 := rfl
    have e : nvWpTrigPtr + 8#64 + 8#64 = nvWpTrigPtr + 16#64 ∧
        nvWpTrigPtr + 16#64 + 8#64 = nvWpTrigPtr + 24#64 ∧
        nvWpTrigPtr + 24#64 + 8#64 = nvWpTrigPtr + 32#64 ∧
        nvWpTrigPtr + 32#64 + 8#64 = nvWpTrigPtr + 40#64 := by decide
    rcases e with ⟨e2, e3, e4, e5⟩
    rw [h8, e2, e3, e4, e5]
    ext m; constructor <;> intro h <;> sep_ac h
  rw [hsp1, hpgEq, htrEq] at hmutArr
  have hfull : (Eq nvWpRoMem ⋆
      proofGateScratchMem nvWpPgPtr nvWpStkPtr 4#64 0#64 nvWpVisPtr 4#64 0#64 64#64
        nvWpPairsPtr 64#64 64#64 nvWpStkWords nvWpVisWords nvWpPairsWords ⋆
      triggerMem nvWpTrigPtr 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆ emp) m0 := by
    have h1 := sep_mono_r (fun _ h => h ▸ hmutArr) hsplit0
    simp only [sep_emp]; sep_ac h1
  apply lk_hook_prepare_wp_ro_sound
  exact ⟨nvWpRoMem, nvWpProofEnv, nvWpTrigExpr, none, some nvWpEvalNm, [nvWpPin],
    nvWpStkPtr, 4#64, 0#64, nvWpVisPtr, 4#64, 0#64, 64#64, nvWpPairsPtr, 64#64, 64#64,
    nvWpStkWords, nvWpVisWords, nvWpPairsWords, 0#32, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64, emp,
    nvWpRo_proofEnv, nvWpRo_trig,
    (fun nm hnm => by
      change nm ∈ [nvWpEvalNm, nvWpEvalNm] at hnm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl <;> decide),
    nvWpRo_cfg, by decide, by decide, by decide,
    hL1, by decide, hL2, by decide, hL3, by decide,
    hfull,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm' => by
      repeat rw [sep_assoc] at hm'
      exact ⟨_, hm'⟩⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (All Exported Theorems) -/

#assert_std3 ProofGate.lkHookProofGateMod_checkAcyclic
#assert_std3 DispatchWp.lkWpHookMod_checkAcyclic
#assert_std3 ProofGateCoreProofs.lk_ro_str_eq_packed_wp
#assert_std3 ProofGateCoreProofs.lk_ro_name_is_std3_axiom_wp
#assert_std3 ProofGateCoreProofs.lk_ro_std_quot_tag_wp
#assert_std3 ProofGateCoreProofs.lk_ro_name_is_std_quot_wp
#assert_std3 ProofGateCoreProofs.lk_ro_cinfo_is_safe_decl_wp
#assert_std3 ProofGateCoreProofs.lk_ro_vis_contains_wp
#assert_std3 ProofGateCoreProofs.lk_ro_vis_enqueue_wp
#assert_std3 ProofGateCoreProofs.lk_ro_enqueue_name_list_wp
#assert_std3 ProofGateCoreProofs.lk_ro_enqueue_rec_ctors_wp
#assert_std3 ProofGateCoreProofs.lk_ro_enqueue_cinfo_names_wp
#assert_std3 ProofGateCoreProofs.lk_ro_push_rec_rules_wp
#assert_std3 ProofGateCoreProofs.lk_ro_push_cinfo_exprs_wp
#assert_std3 ProofGateProofs.lk_ro_scan_expr_stk_wp
#assert_std3 ProofGateProofs.lk_ro_check_expr_std3_wp
#assert_std3 ProofGateProofs.roNameIsStd3AxiomPure_propext
#assert_std3 ProofGateProofs.roNameIsStd3AxiomPure_quot_sound
#assert_std3 ProofGateProofs.roNameIsStd3AxiomPure_classical_choice
#assert_std3 ProofGateProofs.roNameIsStd3AxiomPure_rejects_sorryAx
#assert_std3 ProofGateProofs.roNameIsStd3AxiomPure_rejects_ofReduceBool
#assert_std3 ProofGateProofs.roNameIsStd3AxiomPure_rejects_trustCompiler
#assert_std3 ProofGateProofs.roNameIsStdQuotPure_quot
#assert_std3 ProofGateProofs.roNameIsStdQuotPure_quot_mk
#assert_std3 ProofGateProofs.roNameIsStdQuotPure_quot_lift
#assert_std3 ProofGateProofs.roNameIsStdQuotPure_quot_ind
#assert_std3 ProofGateProofs.roNameIsStdQuotPure_rejects_badQuot
#assert_std3 ProofGateProofs.lk_ro_name_is_std3_axiom_rejects_sorryAx_wp
#assert_std3 ProofGateProofs.lk_ro_name_is_std3_axiom_rejects_ofReduceBool_wp
#assert_std3 ProofGateProofs.lk_ro_name_is_std3_axiom_rejects_trustCompiler_wp
#assert_std3 ProofGateProofs.lk_ro_cinfo_is_safe_decl_rejects_badQuot_wp
#assert_std3 ProofGateProofs.lk_ro_check_expr_std3_rejects_of_not_ok
#assert_std3 ProofGateProofs.not_roExprClosedStd3_of_sorryAx
#assert_std3 ProofGateProofs.not_roExprClosedStd3_of_custom_axiom
#assert_std3 ProofGateProofs.not_roExprClosedStd3_of_badQuot
#assert_std3 ProofGateProofs.not_roExprClosedStd3_of_proj_induct_ctor_badAx
#assert_std3 ProofGateProofs.not_roExprClosedStd3_of_forged_root_dirty_child
#assert_std3 ProofGateProofs.not_roExprClosedStd3_of_unsafe_or_partial_def
#assert_std3 ProofGateProofs.not_roExprClosedStd3_of_opaque
#assert_std3 ProofGateProofs.not_roExprClosedStd3_of_unforced_thunk
#assert_std3 ProofGateProofs.loose_bvar_forged_data_rejected_by_dfs
#assert_std3 ProofGateProofs.level_mvar_forged_data_rejected_by_dfs
#assert_std3 ProofGateProofs.shadowed_defn_quot_rejected_by_safe_decl
#assert_std3 ProofGateProofs.exprDataIsGround_false_of_flags
#assert_std3 ProofGateProofs.not_callSafe_progOobLoad
#assert_std3 ProofGateProofs.axiomsOnly_accepts_falseElim_fvar
#assert_std3 ProofGateProofs.falseElim_fvar_rejected_by_ground_gate
#assert_std3 ProofGateProofs.falseElim_fvar_rejected_by_dfs_even_if_cache_corrupted
#assert_std3 ProofGateProofs.lk_ro_check_expr_std3_rejects_falseElim_fvar_wp
#assert_std3 DispatchWpProofs.lk_ro_fill_wp_base_wp
#assert_std3 DispatchWpProofs.lk_ro_recognize_wp_trigger_wp
#assert_std3 DispatchWpProofs.lk_hook_prepare_wp_ro_wp
#assert_std3 lkWpHookMod_checkAcyclicTrie
#assert_std3 lkHookProofGateSegCert
#assert_std3 lkHookDispatchWpSegCert
#assert_std3 lkWpHookSegCert
#assert_std3 lkWpHookFullEnv_sat
#assert_std3 lkWpHookMod_moduleOk
#assert_std3 lkWpHookMod_fn_sound
#assert_std3 lkWpHookUnit
#assert_std3 lkWpHookMod_noStackAlloc
#assert_std3 lk_ro_name_is_std3_axiom_sound
#assert_std3 lk_ro_name_is_std_quot_sound
#assert_std3 lk_ro_cinfo_is_safe_decl_sound
#assert_std3 lk_ro_cinfo_is_safe_decl_rejects_badQuot_sound
#assert_std3 lk_ro_check_expr_std3_sound
#assert_std3 lk_ro_recognize_wp_trigger_sound
#assert_std3 lk_hook_prepare_wp_ro_sound
#assert_std3 lk_ro_check_expr_std3_rejects_falseElim_fvar_sound
#assert_std3 lkWpHook_linkedCertScc_prepare_wp_ro_sound
#assert_std3 nv_roThmValAt_sat
#assert_std3 nv_lk_hook_prepare_wp_ro_sat

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
