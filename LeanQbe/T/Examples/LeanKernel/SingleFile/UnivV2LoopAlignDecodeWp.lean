/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpDec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpPin
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpExpr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpFile
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpMv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignDecode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoTop
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.Core.Abstract
import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpSpecs
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp5
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Arch-Free `NoMd` Decode WPs Capstone
(`SingleFile/UnivV2LoopAlignDecodeWp`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. Lifts all non-`.mdata` `DecodeBaseSpecs`, Mode-V linear finishers, all 16 non-expr decode
   helpers (via `wp_noCallee_transfer`), `lk_sf_dec_expr_one`, `lk_sf_dec_exprs`,
   `lk_sf_decode_file`, and `lk_sf_decode_mode_v_blob` onto `lkDecodeModelV2NoMd` inside the
   closed `foldFnEnv` of `lkDecodeBridgeMod`, then embeds directly into `sfCanonΓL1 lkSfRtLiveMod`
   via `sfCanonΓL1_embeds_decodeBridge_of_moduleOk`.
2. Headline theorems:
   - **`sfCanonΓL1_has_decode_file_v2NoMd`** (+ `sfCanonΓL1_has_decode_file_roDisj_v2NoMd` and
     `sfCanonΓL1_has_decode_file_twoZoneExt_v2NoMd` delivering
     `LkTwoZoneExtInv + v2HeapInv + LkMpzAllocClosedOn`!).
   - **`sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMd`**: dual mutable/`.rodata` compiled
     `lk_sf_decode_mode_v_blob` over `lkDecodeModelV2NoMd` for EVERY `ro : RoState` and EVERY
     blob with `sfLkmvNoTag13 blob = true` (proved via `foldFnEnv_db_conj_aux` fusing
     `UnivV2DecMvRoTop.sfCanonΓL1_has_decode_mode_v_blob_ro` with our pure `NoMd` WP!).
   - **`lk_sf_v2_loop_align_decode_wp_zero_hyp`**: compile-time `0`-hypothesis witness
     (`raw.isForall = false` AND `(Meta.whnf raw).isForall = false`) exercising BOTH headline
     theorems on `bs_kissat` and `mv_kissat`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWp

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.RbMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsLeanObj2 Runtime.ProofsLeanObjDec Runtime.ProofsMpzBridge2
open Runtime.ProofsTwoZoneExt
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Abstract Core.ExprMap Core.Spec
open Core.ProofsTwoZone Core.ProofsExprCtors Core.ProofsReplaceUpdaters
open Env.Decl Env.WhnfCore Env.C0pp1Prelude Env.Spec
open TypeChecker.LocalCtx
open Accel.Hook.DispatchWp
open SingleFile.Kernel SingleFile.Decode SingleFile.KissatWitness
open SingleFile.FullWpCanon SingleFile.FullWpEmbed SingleFile.FullWpDecode
open SingleFile.UnivDecodeSpec
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp2
open SingleFile.UnivDecodeHelpersWp3 SingleFile.UnivDecodeHelpersWp4
open SingleFile.UnivDecodeHelpersWp5 SingleFile.UnivDecodeHelpersWp6
open SingleFile.UnivDecodeHelpersWp7 SingleFile.UnivDecodeHelpersWp8
open SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivDecodeBridgeWpBase SingleFile.UnivDecodeBridgeWpDec
open SingleFile.UnivDecodeBridgeWpSpecs
open SingleFile.UnivArenaDriverWpBase
open SingleFile.UnivV2DriverWpRo SingleFile.UnivV2DriverWpTopBase
open SingleFile.UnivV2CapstoneWireGates SingleFile.UnivV2DecMvRoTop
open SingleFile.UnivLeafQuotSafeWitness
open SingleFile.UnivV2SimpleIndSafeState (v2HeapInv)
open SingleFile.UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open SingleFile.UnivTcWhnfDeepWpBase (rcSupp)
open SingleFile.UnivV2LoopInvAlignState
open SingleFile.UnivV2LoopInvAlignDecode
open SingleFile.UnivV2LoopAlignDecodeWpDecGeom
open SingleFile.UnivV2LoopAlignDecodeWpOps
open SingleFile.UnivV2LoopAlignDecodeWpDec
open SingleFile.UnivV2LoopAlignDecodeWpCore
open SingleFile.UnivV2LoopAlignDecodeWpEnv
open SingleFile.UnivV2LoopAlignDecodeWpPin
open SingleFile.UnivV2LoopAlignDecodeWpExpr
open SingleFile.UnivV2LoopAlignDecodeWpFile
open SingleFile.UnivV2LoopAlignDecodeWpMv
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDecodeWp leaked arch imports: {arch.toList}"

/-! ## 1. Closed `foldFnEnv` over `lkDecodeBridgeMod` (`Γ_db`) & Embedding Helpers -/

private def Γ_db : Env :=
  foldFnEnv RoState.empty sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) lkDecodeBridgeMod.fns

private theorem db_nodup : (lkDecodeBridgeMod.fns.map Fn.name).Nodup := by
  have h := lkDecodeBridgeMod_moduleOk.nodup
  simpa [Module.namesNodup, Module.names, lkDecodeBridgeMod] using h

private theorem db_all_noRoInd :
    ∀ f ∈ lkDecodeBridgeMod.fns, f.Wf ∧ tflatNoRoInd (reifyFunc f.body) = true := by
  have hchk : lkDecodeBridgeMod.fns.all (fun f => tflatNoRoInd (reifyFunc f.body)) = true := by
    t_kernel_rfl
  intro f hf
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact ⟨(lkDecodeBridgeMod_moduleOk.fnsOk pre f post hsp).1, List.all_eq_true.mp hchk f hf⟩

private theorem db_all_noCallInd :
    ∀ f ∈ lkDecodeBridgeMod.fns, fnNoCallInd f = true := by
  have hchk : lkDecodeBridgeMod.fns.all fnNoCallInd = true := by t_kernel_rfl
  exact fun f hf => List.all_eq_true.mp hchk f hf

private theorem mem_inter_empty (m : Mem 64) : m.inter ∅ = ∅ := by
  apply ExtHashMap.ext_getElem?; intro k
  rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_empty]
  exact ExtHashMap.getElem?_eq_none (by simp [ExtHashMap.mem_inter_iff])

private theorem mem_union_empty (m : Mem 64) : m.union ∅ = m := by
  apply ExtHashMap.ext_getElem?; intro k
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_empty, Option.none_or]

private theorem bot_xfree : EnvXFree (fun _ _ _ _ _ _ _ => False) :=
  fun _ _ _ _ _ _ _ _ h => False.elim h

private theorem db_moduleOk : ModuleOk Γ_db lkDecodeBridgeMod where
  nodup := lkDecodeBridgeMod_moduleOk.nodup
  fnsOk := fun pre fn post hsp =>
    let ⟨hwf, hcalls, _⟩ := lkDecodeBridgeMod_moduleOk.fnsOk pre fn post hsp
    ⟨hwf, hcalls, fun xs m Q X h =>
      (wp_iff_wpRoInd_empty _ m).mpr
        (foldFnEnv_wp bot_xfree (fun _ _ _ _ _ _ _ h0 => False.elim h0)
          db_nodup (fun _ _ h0 => List.not_mem_nil h0)
          fn (by rw [hsp]; simp) xs m Q X h)⟩

private theorem db_conj {g : Sym} {a b : List Ty} {xs : Tup Val a} {m : Mem 64}
    {P₁ P₂ : Post b} {E : XPost}
    (h1 : Γ_db g a b xs m P₁ E) (h2 : Γ_db g a b xs m P₂ (fun _ _ _ _ => False)) :
    Γ_db g a b xs m (fun r m' => P₁ r m' ∧ P₂ r m') E := by
  have h1' : Γ_db g a b xs m P₁ (fun _ _ _ _ => False) :=
    foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ E (fun _ _ _ _ => False) h1
  have hRoMem : RoState.empty.mem = ∅ := rfl
  have h12 := foldFnEnv_wpRoInd_conj_wp RoState.empty sfBotCodeSpec lkDecodeBridgeMod.fns
    db_all_noRoInd (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ => False)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)
    g a b xs m P₁ P₂ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    (hRoMem ▸ mem_inter_empty m) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    h1' (by rw [hRoMem, mem_union_empty]; exact h2)
  have hclean : (fun r m' => P₁ r m' ∧ m'.inter RoState.empty.mem = ∅ ∧
      P₂ r (m'.union RoState.empty.mem)) = (fun r m' => P₁ r m' ∧ P₂ r m') := by
    funext r m'; rw [hRoMem, mem_inter_empty, mem_union_empty]; simp
  rw [hclean] at h12
  exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ (fun _ _ _ _ => False) E h12

private theorem db_has_of_wp {f : Fn} (hf : f ∈ lkDecodeBridgeMod.fns) {S : Spec f.as f.rs}
    (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ_db f.body xs m Q (fun _ _ _ _ => False)) :
    Γ_db.Has f.name S := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  have hnd := db_nodup; rw [hsp, List.map_append, List.map_cons, List.nodup_append] at hnd
  rcases hnd with ⟨_, hndPost, hdisj⟩
  have hnotPost : f.name ∉ post.map Fn.name := (List.nodup_cons.mp hndPost).1
  have hPreDisj : ∀ nm ∈ pre.map Fn.name, nm ∉ (f :: post).map Fn.name :=
    fun nm hnm hm => by
      have hm' : nm ∈ f.name :: post.map Fn.name := by simpa using hm
      exact hdisj nm hnm nm hm' rfl
  obtain ⟨hwf, hcalls, _⟩ := lkDecodeBridgeMod_moduleOk.fnsOk pre f post hsp
  have hcalls' : f.callsOk (pre.map Fn.sig ++ []) [] := by
    simpa [lkDecodeBridgeMod] using hcalls
  unfold Γ_db; rw [hsp]
  exact foldFnEnv_has_of_full_funcWp bot_xfree
    hnotPost hPreDisj (fun _ h => (List.not_mem_nil h).elim) hwf hcalls' (db_all_noCallInd f hf) hxf
    (fun xs m Q hs => by rw [← hsp]; exact hwp xs m Q hs)

private theorem db_of_bridge {f : Fn} (hf : f ∈ lkDecodeBridgeMod.fns) {S : Spec f.as f.rs}
    (hhas : lkDecodeBridgeEnv.Has f.name S) : Γ_db.Has f.name S :=
  fun xs m Q E hs =>
    foldFnEnv_embeds_moduleOk_sublist (ro := RoState.empty) (Ψ := sfBotCodeSpec) bot_xfree
      db_nodup (List.Sublist.refl _) lkDecodeBridgeMod_moduleOk rfl rfl f hf xs m Q E E
      (hhas xs m Q E hs)

private theorem db_xfree : EnvXFree Γ_db :=
  foldFnEnv_xFree _ _ _ _

attribute [local irreducible] Γ_db

private theorem db_sat_split :
    lkDecodeBridgeEnv.Sat multiHeapSpecs ∧ lkDecodeBridgeEnv.Sat lkDecodeBridgeExtraSpecs :=
  ⟨fun e he => lkDecodeBridgeEnv_sat e (List.mem_append_left _ he),
   fun e he => lkDecodeBridgeEnv_sat e (List.mem_append_right _ he)⟩

private theorem mem_db_mh (i : Nat) {f : Fn} (h : c0MultiHeapMod.fns[i]? = some f) :
    f ∈ lkDecodeBridgeMod.fns := List.mem_append_left _ (List.mem_of_getElem? h)

private theorem mem_db_ex (i : Nat) {f : Fn} (h : lkDecodeBridgeExtraFns[i]? = some f) :
    f ∈ lkDecodeBridgeMod.fns := List.mem_append_right _ (List.mem_of_getElem? h)

private theorem mem_tbl_idx {tbl : List SpecEntry} (i : Nat) {e : SpecEntry}
    (h : tbl[i]? = some e) : e ∈ tbl := List.mem_of_getElem? h

local macro "has_br_mh" fn:ident i:num : tactic =>
  `(tactic|
    exact db_of_bridge (f := $fn) (mem_db_mh $i rfl)
      (Env.Sat.has_of_noExit_false db_sat_split.1 (mem_tbl_idx $i rfl) rfl))

local macro "has_br_ex" fn:ident i:num : tactic =>
  `(tactic|
    exact db_of_bridge (f := $fn) (mem_db_ex $i rfl)
      (Env.Sat.has_of_noExit_false db_sat_split.2 (mem_tbl_idx $i rfl) rfl))

/-! ## 2. Lifting `DecodeBaseSpecs` (41 non-`.mdata`) + Mode-V Finishers onto `Γ_db` -/

private theorem db_has_dec_v2NoMd {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) :
    Γ_db.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)) := by
  have hDelPush : Γ_db.Has "lk_del_push" lkDelPushFreshSpec := by
    has_br_ex lk_del_push 5
  have hDecCh : Γ_db.Has "lk_dec_child" (lkDecChildGeomSpec G) :=
    db_has_of_wp (f := lk_dec_child) (mem_db_ex 6 rfl) (lkDecChildGeomSpec_xfree G)
      (fun xs m Q hs => lk_dec_child_geom_wp hG Γ_db hDelPush xs m Q _ hs)
  have hFree : Γ_db.Has "c0_mheap_free" c0MheapFreeSpec := by has_br_mh c0_mheap_free 32
  have hDropCh : Γ_db.Has "lk_drop_children" (lkDropChildrenGeomSpec G) :=
    db_has_of_wp (f := lk_drop_children) (mem_db_ex 7 rfl) (lkDropChildrenGeomSpec_xfree G)
      (fun xs m Q hs => lk_drop_children_geom_wp hG Γ_db hDecCh hFree xs m Q _ hs)
  exact db_has_of_wp (f := lk_dec) (mem_db_ex 8 rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_dec_obj_v2NoMd_wp hG Γ_db hDropCh hFree xs m Q _ hs)

private theorem db_has_decode_base_noMd {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    {Γ' : Env}
    (hNe : ∀ g a b xs m P E, g ≠ "lk_expr_mk_mdata" → Γ_db g a b xs m P E → Γ' g a b xs m P E)
    (hMd : Γ'.Has "lk_expr_mk_mdata" (lkCtor2ObjSpec (lkDecodeModelV2NoMdGeom G) (fun a b c =>
      ∃ e, a = .mdataNil ∧ b = .expr e ∧ c = .expr (.mdata [] e)))) :
    DecodeBaseSpecs (lkDecodeModelV2NoMdGeom G) Γ' := by
  have lift {nm : Sym} {as bs : List Ty} {S : Spec as bs} (hne : nm ≠ "lk_expr_mk_mdata")
      (h : Γ_db.Has nm S) : Γ'.Has nm S :=
    fun xs m Q X hs => hNe nm as bs xs m Q X hne (h xs m Q X hs)
  have hMalRaw : Γ_db.Has "c0_mheap_malloc" c0MheapMallocSpec := by has_br_mh c0_mheap_malloc 30
  have hFreeRaw : Γ_db.Has "c0_mheap_free" c0MheapFreeSpec := by has_br_mh c0_mheap_free 32
  have hIncRaw : Γ_db.Has "lk_inc" lkIncSpec := by has_br_ex lk_inc 4
  have hAllocCRaw : Γ_db.Has "lk_alloc_ctor" lkAllocCtorRegionSpec := by has_br_ex lk_alloc_ctor 9
  have hSet : Γ_db.Has "lk_ctor_set" lkCtorSetSpec := by has_br_ex lk_ctor_set 11
  have hSetU8 : Γ_db.Has "lk_ctor_set_uint8" lkCtorSetU8Spec := by has_br_ex lk_ctor_set_uint8 13
  have hSetU64 : Γ_db.Has "lk_ctor_set_uint64" lkCtorSetU64Spec := by
    has_br_ex lk_ctor_set_uint64 16
  have hAllocStrRaw : Γ_db.Has "lk_alloc_string" lkAllocStringSpec := by
    has_br_ex lk_alloc_string 20
  have hNatU64Raw : Γ_db.Has "lk_nat_from_u64" lkNatFromU64Spec := by has_br_ex lk_nat_from_u64 22
  have hMpzLimbsRaw : Γ_db.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec := by
    has_br_ex lk_alloc_mpz_limbs 23
  have hRhRegRaw : Γ_db.Has "lk_rh_mk_regular" lkRhMkRegularSpec := by has_br_ex lk_rh_mk_regular 67
  have hNmH : Γ_db.Has "lk_name_hash" lkNameHashSpec := by has_br_ex lk_name_hash 29
  have hSH : Γ_db.Has "lk_string_hash" lkStringHashSpec := by has_br_ex lk_string_hash 44
  have hNumH : Γ_db.Has "lk_name_num_hash_part" lkNameNumHashPartSpec := by
    has_br_ex lk_name_num_hash_part 27
  have hMix : Γ_db.Has "lk_mix_hash" lkMixHashSpec := by has_br_ex lk_mix_hash 24
  have hMix32 : Γ_db.Has "lk_mix_hash32" lkMixHash32Spec := by has_br_ex lk_mix_hash32 25
  have hLvD : Γ_db.Has "lk_level_data" lkLevelDataSpec := by has_br_ex lk_level_data 35
  have hLvH : Γ_db.Has "lk_level_hash" lkLevelHashSpec := by has_br_ex lk_level_hash 36
  have hLvM : Γ_db.Has "lk_level_has_mvar" lkLevelHasMVarSpec := by has_br_ex lk_level_has_mvar 37
  have hLvP : Γ_db.Has "lk_level_has_param" lkLevelHasParamSpec := by
    has_br_ex lk_level_has_param 38
  have hLvMkD : Γ_db.Has "lk_level_mk_data" lkLevelMkDataSpec := by has_br_ex lk_level_mk_data 33
  have hLLH : Γ_db.Has "lk_list_level_hash" lkListLevelHashSpec := by
    has_br_ex lk_list_level_hash 39
  have hLLF : Γ_db.Has "lk_list_level_flags" lkListLevelFlagsSpec := by
    has_br_ex lk_list_level_flags 40
  have hED : Γ_db.Has "lk_expr_data" lkExprDataSpec := by has_br_ex lk_expr_data 17
  have hEMkD : Γ_db.Has "lk_expr_mk_data" lkExprMkDataSpec := by has_br_ex lk_expr_mk_data 41
  have hEAppD : Γ_db.Has "lk_expr_mk_app_data" lkExprMkAppDataSpec := by
    has_br_ex lk_expr_mk_app_data 42
  have hLitH : Γ_db.Has "lk_lit_hash" lkLitHashSpec := by has_br_ex lk_lit_hash 45
  have hDec := db_has_dec_v2NoMd hG
  have hDeclW : Γ_db.Has "lk_decl_mk_wrap" (lkDeclMkWrapNoMdSpec G) :=
    db_has_of_wp (f := lk_decl_mk_wrap) (mem_db_ex 75 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_decl_mk_wrap_v2NoMd_wp hG Γ_db hDec hAllocCRaw hSet xs m Q _ hs)
  exact
    { hMal := lift (by decide)
        (fun ⟨_, _, ⟨⟩⟩ m Q X h => hMalRaw _ m Q X (lkV2NoMdInv_mheap_malloc hG h))
    , hFree := lift (by decide)
        (fun ⟨_, _, ⟨⟩⟩ m Q X h => hFreeRaw _ m Q X (lkV2NoMdInv_mheap_free hG h))
    , hInc := lift (by decide) (fun ⟨_, ⟨⟩⟩ m Q X h => hIncRaw _ m Q X (lkV2NoMdInv_inc h))
    , hDec := lift (by decide) hDec
    , hAllocStr := lift (by decide)
        (fun ⟨_, _, _, _, ⟨⟩⟩ m Q X h => hAllocStrRaw _ m Q X (lkV2NoMdInv_alloc_string hG h))
    , hNatU64 := lift (by decide)
        (fun ⟨_, _, ⟨⟩⟩ m Q X h => hNatU64Raw _ m Q X (lkV2NoMdInv_nat_from_u64 hG h))
    , hMpzLimbs := lift (by decide)
        (fun ⟨_, _, _, ⟨⟩⟩ m Q X h => hMpzLimbsRaw _ m Q X (lkV2NoMdInv_alloc_mpz_limbs hG h))
    , hListNil := lift (by decide) (by has_br_ex lk_list_nil 30)
    , hListCons := lift (by decide) (db_has_of_wp (f := lk_list_cons) (mem_db_ex 46 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_list_cons_v2NoMd_wp hG Γ_db hAllocCRaw hDec hSet
          xs m Q _ hs))
    , hNameAnon := lift (by decide) (by has_br_ex lk_name_anon 28)
    , hNameStr := lift (by decide) (db_has_of_wp (f := lk_name_mk_str) (mem_db_ex 47 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_name_mk_str_v2NoMd_wp hG Γ_db hNmH hSH hMix
          hAllocCRaw hDec hSet hSetU64 xs m Q _ hs))
    , hNameNum := lift (by decide) (db_has_of_wp (f := lk_name_mk_num) (mem_db_ex 48 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_name_mk_num_v2NoMd_wp hG Γ_db hNmH hNumH hMix
          hAllocCRaw hDec hSet hSetU64 xs m Q _ hs))
    , hLvlZero := lift (by decide) (by has_br_ex lk_level_zero 34)
    , hLvlSucc := lift (by decide) (db_has_of_wp (f := lk_level_mk_succ) (mem_db_ex 49 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_level_mk_succ_v2NoMd_wp hG Γ_db hLvD hDec hMix
          hLvMkD hAllocCRaw hSet hSetU64 xs m Q _ hs))
    , hLvlMax := lift (by decide) (db_has_of_wp (f := lk_level_mk_max_raw) (mem_db_ex 50 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_level_mk_max_raw_v2NoMd_wp hG Γ_db hLvD hDec
          hMix hLvMkD hAllocCRaw hSet hSetU64 xs m Q _ hs))
    , hLvlImax := lift (by decide) (db_has_of_wp (f := lk_level_mk_imax_raw) (mem_db_ex 51 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_level_mk_imax_raw_v2NoMd_wp hG Γ_db hLvD hDec
          hMix hLvMkD hAllocCRaw hSet hSetU64 xs m Q _ hs))
    , hLvlParam := lift (by decide) (db_has_of_wp (f := lk_level_mk_param) (mem_db_ex 52 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_level_mk_param_v2NoMd_wp hG Γ_db hNmH hMix
          hLvMkD hAllocCRaw hDec hSet hSetU64 xs m Q _ hs))
    , hLitNat := lift (by decide) (db_has_of_wp (f := lk_lit_mk_nat) (mem_db_ex 53 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_lit_mk_nat_v2NoMd_wp hG Γ_db hAllocCRaw hDec
          hSet xs m Q _ hs))
    , hLitStr := lift (by decide) (db_has_of_wp (f := lk_lit_mk_str) (mem_db_ex 54 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_lit_mk_str_v2NoMd_wp hG Γ_db hAllocCRaw hDec
          hSet xs m Q _ hs))
    , hExprBvar := lift (by decide) (db_has_of_wp (f := lk_expr_mk_bvar) (mem_db_ex 55 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_mk_bvar_v2NoMd_wp hG Γ_db hDec hMix hEMkD
          hAllocCRaw hSet hSetU64 xs m Q _ hs))
    , hExprSort := lift (by decide) (db_has_of_wp (f := lk_expr_mk_sort) (mem_db_ex 56 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_mk_sort_v2NoMd_wp hG Γ_db hLvH hLvM hLvP
          hMix hEMkD hAllocCRaw hDec hSet hSetU64 xs m Q _ hs))
    , hExprConst := lift (by decide) (db_has_of_wp (f := lk_expr_mk_const) (mem_db_ex 57 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_mk_const_v2NoMd_wp hG Γ_db hNmH hLLH hLLF
          hMix hEMkD hAllocCRaw hDec hSet hSetU64 xs m Q _ hs))
    , hExprApp := lift (by decide) (db_has_of_wp (f := lk_expr_mk_app) (mem_db_ex 58 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_mk_app_v2NoMd_wp hG Γ_db hED hEAppD
          hAllocCRaw hDec hSet hSetU64 xs m Q _ hs))
    , hExprLam := lift (by decide) (db_has_of_wp (f := lk_expr_mk_lam) (mem_db_ex 59 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_mk_lam_v2NoMd_wp hG Γ_db hDec hAllocCRaw
          hSet hSetU8 hSetU64 hED hMix32 hEMkD xs m Q _ hs))
    , hExprForall := lift (by decide) (db_has_of_wp (f := lk_expr_mk_forall) (mem_db_ex 60 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_mk_forall_v2NoMd_wp hG Γ_db hDec hAllocCRaw
          hSet hSetU8 hSetU64 hED hMix32 hEMkD xs m Q _ hs))
    , hExprLet := lift (by decide) (db_has_of_wp (f := lk_expr_mk_let) (mem_db_ex 61 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_mk_let_v2NoMd_wp hG Γ_db hDec hAllocCRaw
          hSet hSetU8 hSetU64 hED hMix32 hEMkD xs m Q _ hs))
    , hExprLit := lift (by decide) (db_has_of_wp (f := lk_expr_mk_lit) (mem_db_ex 62 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_mk_lit_v2NoMd_wp hG Γ_db hLitH hMix hEMkD
          hAllocCRaw hDec hSet hSetU64 xs m Q _ hs))
    , hExprMdata := hMd
    , hExprProj := lift (by decide) (db_has_of_wp (f := lk_expr_mk_proj) (mem_db_ex 64 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_mk_proj_v2NoMd_wp hG Γ_db hDec hAllocCRaw
          hSet hSetU64 hED hMix hMix32 hNmH hEMkD xs m Q _ hs))
    , hRhOpaque := lift (by decide) (by has_br_ex lk_rh_opaque 65)
    , hRhAbbrev := lift (by decide) (by has_br_ex lk_rh_abbrev 66)
    , hRhRegular := lift (by decide)
        (fun ⟨_, _, ⟨⟩⟩ m Q X h => hRhRegRaw _ m Q X (lkV2NoMdInv_rh_regular hG h))
    , hCvalMk := lift (by decide) (db_has_of_wp (f := lk_cval_mk) (mem_db_ex 69 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cval_mk_v2NoMd_wp hG Γ_db hDec hAllocCRaw hSet
          xs m Q _ hs))
    , hAxValMk := lift (by decide) (db_has_of_wp (f := lk_ax_val_mk) (mem_db_ex 70 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_ax_val_mk_v2NoMd_wp hG Γ_db hDec hAllocCRaw hSet
          hSetU8 xs m Q _ hs))
    , hDefnValMk := lift (by decide) (db_has_of_wp (f := lk_defn_val_mk) (mem_db_ex 71 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_defn_val_mk_v2NoMd_wp hG Γ_db hDec hAllocCRaw
          hSet hSetU8 xs m Q _ hs))
    , hThmValMk := lift (by decide) (db_has_of_wp (f := lk_thm_val_mk) (mem_db_ex 72 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_thm_val_mk_v2NoMd_wp hG Γ_db hDec hAllocCRaw
          hSet xs m Q _ hs))
    , hCtorDeclMk := lift (by decide) (db_has_of_wp (f := lk_ctor_decl_mk) (mem_db_ex 73 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_ctor_decl_mk_v2NoMd_wp hG Γ_db hDec hAllocCRaw
          hSet xs m Q _ hs))
    , hIndtypeMk := lift (by decide) (db_has_of_wp (f := lk_indtype_mk) (mem_db_ex 74 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_indtype_mk_v2NoMd_wp hG Γ_db hDec hAllocCRaw
          hSet hSetU8 xs m Q _ hs))
    , hDeclAx := lift (by decide) (db_has_of_wp (f := lk_decl_mk_ax) (mem_db_ex 76 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_decl_mk_ax_v2NoMd_wp Γ_db hDeclW xs m Q _ hs))
    , hDeclDefn := lift (by decide) (db_has_of_wp (f := lk_decl_mk_defn) (mem_db_ex 77 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_decl_mk_defn_v2NoMd_wp Γ_db hDeclW xs m Q _ hs))
    , hDeclThm := lift (by decide) (db_has_of_wp (f := lk_decl_mk_thm) (mem_db_ex 78 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_decl_mk_thm_v2NoMd_wp Γ_db hDeclW xs m Q _ hs))
    , hDeclQuot := lift (by decide) (by has_br_ex lk_decl_quot 68)
    , hDeclInduct := lift (by decide) (db_has_of_wp (f := lk_decl_mk_induct) (mem_db_ex 79 rfl)
        (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_decl_mk_induct_v2NoMd_wp hG Γ_db hDec hAllocCRaw
          hSet hSetU8 xs m Q _ hs)) }

private def Γ_fake (G : List RegionEntry → Prop) : Env := fun g a b ys m P E =>
  if g = "lk_expr_mk_mdata" then
    ∃ (ha : a = [i64, i64, i64]) (hb : b = [i64]),
      lkCtor2ObjSpec (lkDecodeModelV2NoMdGeom G)
        (fun x y z => ∃ e, x = .mdataNil ∧ y = .expr e ∧ z = .expr (.mdata [] e))
        (ha ▸ ys) m (hb ▸ P) E
  else Γ_db g a b ys m P E

private theorem db_to_fake {G : List RegionEntry → Prop} {g : Sym} {a b : List Ty}
    {ys : Tup Val a} {m : Mem 64} {P : Post b} {E : XPost}
    (hne : g ≠ "lk_expr_mk_mdata") (h : Γ_db g a b ys m P E) :
    Γ_fake G g a b ys m P E := by
  dsimp only [Γ_fake]; rw [ite_eq_right hne]; exact h

private theorem fake_to_db {G : List RegionEntry → Prop} {g : Sym} {a b : List Ty}
    {ys : Tup Val a} {m : Mem 64} {P : Post b} {E : XPost}
    (hne : g ≠ "lk_expr_mk_mdata") (h : Γ_fake G g a b ys m P E) :
    Γ_db g a b ys m P E := by
  dsimp only [Γ_fake] at h; rwa [ite_eq_right hne] at h

private theorem fake_base {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) :
    DecodeBaseSpecs (lkDecodeModelV2NoMdGeom G) (Γ_fake G) :=
  db_has_decode_base_noMd hG (fun _ _ _ _ _ _ _ hne h => db_to_fake hne h)
    (fun ys m P E h => by dsimp only [Γ_fake]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, h⟩)

private theorem db_has_of_fake_wp {G : List RegionEntry → Prop} {f : Fn}
    (hf : f ∈ lkDecodeBridgeMod.fns)
    (hno : fnNoCallee "lk_expr_mk_mdata" f = true) {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (Γ_fake G) f.body xs m Q (fun _ _ _ _ => False)) :
    Γ_db.Has f.name S := by
  refine db_has_of_wp hf hxf fun xs m Q hs =>
    wp_noCallee_transfer (db_all_noRoInd f hf).1 hno
      (fun _ _ _ _ _ _ _ hne h => fake_to_db hne h) (hwp xs m Q hs)

/-! ## 3. Lifting All Decoder Stages (`decode_file` & `decode_mode_v_blob`) onto `Γ_db` -/

private theorem db_has_decode_file_and_mv_v2NoMd {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) :
    Γ_db.Has "lk_sf_decode_file" (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G)) ∧
    Γ_db.Has "lk_sf_decode_mode_v_blob"
      (univDecodeModeVBlobNo13Spec (lkDecodeModelV2NoMdGeom G)) := by
  let M := lkDecodeModelV2NoMdGeom G
  have hU8 : Γ_db.Has "lk_sf_cur_u8" univCurU8Spec := by has_br_ex lk_sf_cur_u8 119
  have hU32 : Γ_db.Has "lk_sf_cur_u32" univCurU32Spec := by has_br_ex lk_sf_cur_u32 120
  have hU64 : Γ_db.Has "lk_sf_cur_u64" univCurU64Spec := by has_br_ex lk_sf_cur_u64 121
  have hFB := fake_base hG
  have hMal : Γ_db.Has "c0_mheap_malloc" (mheapMallocObjSpec M) :=
    fun xs m Q X hs => fake_to_db (by decide) (hFB.hMal xs m Q X hs)
  have hFree : Γ_db.Has "c0_mheap_free" (mheapFreeObjSpec M) :=
    fun xs m Q X hs => fake_to_db (by decide) (hFB.hFree xs m Q X hs)
  have hInc : Γ_db.Has "lk_inc" (lkIncObjSpec M) :=
    fun xs m Q X hs => fake_to_db (by decide) (hFB.hInc xs m Q X hs)
  have hDec : Γ_db.Has "lk_dec" (lkDecObjSpec M) :=
    fun xs m Q X hs => fake_to_db (by decide) (hFB.hDec xs m Q X hs)
  have hAllocStr : Γ_db.Has "lk_alloc_string" (lkAllocStringObjSpec M) :=
    fun xs m Q X hs => fake_to_db (by decide) (hFB.hAllocStr xs m Q X hs)
  have hListNil : Γ_db.Has "lk_list_nil" (lkConstScalarSpec 1#64) := by has_br_ex lk_list_nil 30
  have hListCons : Γ_db.Has "lk_list_cons" (lkCtor2ObjSpec M LkDecListConsStep) :=
    fun xs m Q X hs => fake_to_db (by decide) (hFB.hListCons xs m Q X hs)
  have hFreeArr : Γ_db.Has "lk_sf_free_obj_array" (univFreeObjArraySpec M) :=
    db_has_of_wp (f := lk_sf_free_obj_array) (mem_db_ex 122 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_free_obj_array_univ_wp M Γ_db hDec hFree xs m Q _ hs)
  have hAllocZ : Γ_db.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec M) :=
    db_has_of_wp (f := lk_sf_alloc_zero_u64s) (mem_db_ex 123 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_alloc_zero_u64s_univ_wp M Γ_db hMal xs m Q _ hs)
  have hOpt : Γ_db.Has "lk_sf_opt_table_get" (univOptTableGetSpec M) :=
    db_has_of_wp (f := lk_sf_opt_table_get) (mem_db_ex 124 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_opt_table_get_univ_wp M Γ_db hInc xs m Q _ hs)
  have hDecStr : Γ_db.Has "lk_sf_dec_string" (univDecStringSpec M) :=
    db_has_of_wp (f := lk_sf_dec_string) (mem_db_ex 125 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_string_univ_wp M Γ_db hU32 hAllocStr xs m Q _ hs)
  have hIdx : Γ_db.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M) :=
    db_has_of_wp (f := lk_sf_dec_idx_list) (mem_db_ex 126 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_idx_list_univ_wp M Γ_db hU32 hListNil hInc hDec
        hListCons xs m Q _ hs)
  have hU8F : (Γ_fake G).Has "lk_sf_cur_u8" univCurU8Spec :=
    fun xs m Q X hs => db_to_fake (by decide) (hU8 xs m Q X hs)
  have hU32F : (Γ_fake G).Has "lk_sf_cur_u32" univCurU32Spec :=
    fun xs m Q X hs => db_to_fake (by decide) (hU32 xs m Q X hs)
  have hU64F : (Γ_fake G).Has "lk_sf_cur_u64" univCurU64Spec :=
    fun xs m Q X hs => db_to_fake (by decide) (hU64 xs m Q X hs)
  have hDecStrF : (Γ_fake G).Has "lk_sf_dec_string" (univDecStringSpec M) :=
    fun xs m Q X hs => db_to_fake (by decide) (hDecStr xs m Q X hs)
  have hIdxF : (Γ_fake G).Has "lk_sf_dec_idx_list" (univDecIdxListSpec M) :=
    fun xs m Q X hs => db_to_fake (by decide) (hIdx xs m Q X hs)
  have hAllocZF : (Γ_fake G).Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec M) :=
    fun xs m Q X hs => db_to_fake (by decide) (hAllocZ xs m Q X hs)
  have hFreeArrF : (Γ_fake G).Has "lk_sf_free_obj_array" (univFreeObjArraySpec M) :=
    fun xs m Q X hs => db_to_fake (by decide) (hFreeArr xs m Q X hs)
  have hDecNames : Γ_db.Has "lk_sf_dec_names" (univDecNamesSpec M) :=
    db_has_of_fake_wp (G := G) (f := lk_sf_dec_names) (mem_db_ex 127 rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_names_univ_wp M (Γ_fake G) hU8F hU32F hU64F
        hDecStrF hFB xs m Q _ hs)
  have hDecLevels : Γ_db.Has "lk_sf_dec_levels" (univDecLevelsSpec M) :=
    db_has_of_fake_wp (G := G) (f := lk_sf_dec_levels) (mem_db_ex 128 rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_levels_univ_wp M (Γ_fake G) hU8F hU32F hFB
        xs m Q _ hs)
  have hNatLimbs : Γ_db.Has "lk_sf_dec_nat_limbs_expr" (univDecNatLimbsExprSpec M) :=
    db_has_of_fake_wp (G := G) (f := lk_sf_dec_nat_limbs_expr) (mem_db_ex 129 rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_nat_limbs_expr_univ_wp M (Γ_fake G) hU32F hU64F
        hFB xs m Q _ hs)
  have hExprOne : Γ_db.Has "lk_sf_dec_expr_one" (univDecExprOneNo13Spec M) :=
    db_has_of_wp (f := lk_sf_dec_expr_one) (mem_db_ex 130 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_expr_one_v2NoMd_wp Γ_db
        (fun ys m' P₁ P₂ E h1 h2 => db_conj h1 (hU8 ys m' P₂ _ h2))
        hU8 hU32 hU64 hDecStr hIdx hNatLimbs
        (fun _ hne hmd => db_has_decode_base_noMd hG hne hmd) xs m Q _ hs)
  have hDecExprs : Γ_db.Has "lk_sf_dec_exprs" (univDecExprsNo13Spec M) :=
    db_has_of_wp (f := lk_sf_dec_exprs) (mem_db_ex 131 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_exprs_no13_wp M Γ_db hExprOne xs m Q _ hs)
  have hHints : Γ_db.Has "lk_sf_dec_hints" (univDecHintsSpec M) :=
    db_has_of_fake_wp (G := G) (f := lk_sf_dec_hints) (mem_db_ex 132 rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_hints_univ_wp M (Γ_fake G) hU8F hU32F hFB
        xs m Q _ hs)
  have hHintsF : (Γ_fake G).Has "lk_sf_dec_hints" (univDecHintsSpec M) :=
    fun xs m Q X hs => db_to_fake (by decide) (hHints xs m Q X hs)
  have hCval : Γ_db.Has "lk_sf_dec_cval" (univDecCvalSpec M) :=
    db_has_of_fake_wp (G := G) (f := lk_sf_dec_cval) (mem_db_ex 133 rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_cval_univ_wp M (Γ_fake G) hU32F hIdxF hFB
        xs m Q _ hs)
  have hCvalF : (Γ_fake G).Has "lk_sf_dec_cval" (univDecCvalSpec M) :=
    fun xs m Q X hs => db_to_fake (by decide) (hCval xs m Q X hs)
  have hIndtype : Γ_db.Has "lk_sf_dec_indtype" (univDecIndtypeSpec M) :=
    db_has_of_fake_wp (G := G) (f := lk_sf_dec_indtype) (mem_db_ex 134 rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_indtype_univ_wp M (Γ_fake G) hU32F hAllocZF
        hFreeArrF hFB xs m Q _ hs)
  have hIndtypeF : (Γ_fake G).Has "lk_sf_dec_indtype" (univDecIndtypeSpec M) :=
    fun xs m Q X hs => db_to_fake (by decide) (hIndtype xs m Q X hs)
  have hDeclOne : Γ_db.Has "lk_sf_dec_decl_one" (univDecDeclOneSpec M) :=
    db_has_of_fake_wp (G := G) (f := lk_sf_dec_decl_one) (mem_db_ex 135 rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_decl_one_univ_wp M (Γ_fake G) hU8F hU32F hU64F
        hAllocZF hFreeArrF hIdxF hHintsF hCvalF hIndtypeF hFB xs m Q _ hs)
  have hDecFile : Γ_db.Has "lk_sf_decode_file" (univDecodeFileNo13Spec M) :=
    db_has_of_wp (f := lk_sf_decode_file) (mem_db_ex 136 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_decode_file_no13_wp M Γ_db hMal hFree hU32 hAllocZ
        hFreeArr hDecNames hDecLevels hDecExprs hDeclOne xs m Q _ hs)
  -- Mode-V finishers & `lk_sf_decode_mode_v_blob`
  have hAllocCRaw : Γ_db.Has "lk_alloc_ctor" lkAllocCtorRegionSpec := by has_br_ex lk_alloc_ctor 9
  have hSet : Γ_db.Has "lk_ctor_set" lkCtorSetSpec := by has_br_ex lk_ctor_set 11
  have hSetU8 : Γ_db.Has "lk_ctor_set_uint8" lkCtorSetU8Spec := by has_br_ex lk_ctor_set_uint8 13
  have hFreeMv : Γ_db.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec M) :=
    db_has_of_wp (f := lk_sf_free_mode_v_spec) (mem_db_ex 137 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_free_mode_v_spec_univ_wp M Γ_db hDec hFree
        xs m Q _ hs)
  have hQuotValMk : Γ_db.Has "lk_quot_val_mk" (lkCtor1U32ObjSpec M fun a qk out =>
      ∃ cv, a = .cval cv ∧ out = .quotVal ⟨cv, univDecQuotKindClamp qk.toNat⟩) :=
    db_has_of_wp (f := lk_quot_val_mk) (mem_db_ex 80 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_quot_val_mk_v2NoMd_wp hG Γ_db hDec hAllocCRaw hSet hSetU8 xs m Q _ hs)
  have hIndMk : Γ_db.Has "lk_induct_val_mk" (lkInductValMkLiveNoMdSpec G) :=
    db_has_of_wp (f := lk_induct_val_mk) (mem_db_ex 81 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_induct_val_mk_v2NoMd_wp hG Γ_db hDec hAllocCRaw hSet hSetU8 xs m Q _ hs)
  have hIndFin : Γ_db.Has "lk_induct_val_finish" (lkInductValFinishLiveNoMdSpec G) :=
    db_has_of_wp (f := lk_induct_val_finish) (mem_db_ex 82 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_induct_val_finish_v2NoMd_wp Γ_db hDec hSet hSetU8 xs m Q _ hs)
  have hCtorMk : Γ_db.Has "lk_ctor_val_mk" (lkCtorValMkLiveNoMdSpec G) :=
    db_has_of_wp (f := lk_ctor_val_mk) (mem_db_ex 83 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_ctor_val_mk_v2NoMd_wp hG Γ_db hDec hAllocCRaw hSet hSetU8 xs m Q _ hs)
  have hCtorSetU : Γ_db.Has "lk_ctor_val_set_unsafe" (lkCtorValSetUnsafeLiveNoMdSpec G) :=
    db_has_of_wp (f := lk_ctor_val_set_unsafe) (mem_db_ex 84 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_ctor_val_set_unsafe_v2NoMd_wp Γ_db hSetU8 xs m Q _ hs)
  have hCiTag : Γ_db.Has "lk_cinfo_mk_tag" (lkCinfoMkTagNoMdSpec G) :=
    db_has_of_wp (f := lk_cinfo_mk_tag) (mem_db_ex 85 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_cinfo_mk_tag_v2NoMd_wp hG Γ_db hDec hAllocCRaw hSet xs m Q _ hs)
  have hCiDefn : Γ_db.Has "lk_cinfo_mk_defn" (lkCtor1ObjSpec M fun a out =>
      ∃ v, a = .defnVal v ∧ out = .cinfo (.defnInfo v)) :=
    db_has_of_wp (f := lk_cinfo_mk_defn) (mem_db_ex 86 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_cinfo_mk_defn_v2NoMd_wp Γ_db hCiTag xs m Q _ hs)
  have hCiThm : Γ_db.Has "lk_cinfo_mk_thm" (lkCtor1ObjSpec M fun a out =>
      ∃ v, a = .thmVal v ∧ out = .cinfo (.thmInfo v)) :=
    db_has_of_wp (f := lk_cinfo_mk_thm) (mem_db_ex 87 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_cinfo_mk_thm_v2NoMd_wp Γ_db hCiTag xs m Q _ hs)
  have hCiQuot : Γ_db.Has "lk_cinfo_mk_quot" (lkCtor1ObjSpec M fun a out =>
      ∃ v, a = .quotVal v ∧ out = .cinfo (.quotInfo v)) :=
    db_has_of_wp (f := lk_cinfo_mk_quot) (mem_db_ex 88 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_cinfo_mk_quot_v2NoMd_wp Γ_db hCiTag xs m Q _ hs)
  have hCiInd : Γ_db.Has "lk_cinfo_mk_induct" (lkCtor1ObjSpec M fun a out =>
      ∃ v, a = .inductVal v ∧ out = .cinfo (.inductInfo v)) :=
    db_has_of_wp (f := lk_cinfo_mk_induct) (mem_db_ex 89 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_cinfo_mk_induct_v2NoMd_wp Γ_db hCiTag xs m Q _ hs)
  have hCiCtor : Γ_db.Has "lk_cinfo_mk_ctor" (lkCtor1ObjSpec M fun a out =>
      ∃ v, a = .ctorVal v ∧ out = .cinfo (.ctorInfo v)) :=
    db_has_of_wp (f := lk_cinfo_mk_ctor) (mem_db_ex 90 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_cinfo_mk_ctor_v2NoMd_wp Γ_db hCiTag xs m Q _ hs)
  have hPinOne : Γ_db.Has "lk_sf_dec_pin_one" (univDecPinOneSpec M) :=
    db_has_of_fake_wp (G := G) (f := lk_sf_dec_pin_one) (mem_db_ex 138 rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_pin_one_v2NoMd_wp (Γ_fake G) hU8F hU32F hU64F hIdxF hHintsF hFB
        (fun y m' P E h => db_to_fake (by decide) (hQuotValMk y m' P E h))
        (fun y m' P E h => db_to_fake (by decide) (hIndMk y m' P E h))
        (fun y m' P E h => db_to_fake (by decide) (hIndFin y m' P E h))
        (fun y m' P E h => db_to_fake (by decide) (hCtorMk y m' P E h))
        (fun y m' P E h => db_to_fake (by decide) (hCtorSetU y m' P E h))
        (fun y m' P E h => db_to_fake (by decide) (hCiDefn y m' P E h))
        (fun y m' P E h => db_to_fake (by decide) (hCiThm y m' P E h))
        (fun y m' P E h => db_to_fake (by decide) (hCiQuot y m' P E h))
        (fun y m' P E h => db_to_fake (by decide) (hCiInd y m' P E h))
        (fun y m' P E h => db_to_fake (by decide) (hCiCtor y m' P E h)) xs m Q _ hs)
  have hDecMv : Γ_db.Has "lk_sf_dec_mode_v_spec" (univDecModeVSpecSpec M) :=
    db_has_of_wp (f := lk_sf_dec_mode_v_spec) (mem_db_ex 139 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_dec_mode_v_spec_univ_wp M Γ_db hMal hU32 hOpt
        hFreeMv hPinOne xs m Q _ hs)
  have hDecMvBlob : Γ_db.Has "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobNo13Spec M) :=
    db_has_of_wp (f := lk_sf_decode_mode_v_blob) (mem_db_ex 140 rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_decode_mode_v_blob_no13_wp M Γ_db hMal hFree hU32
        hU64 hAllocZ hFreeArr hFreeMv hDecNames hDecLevels hDecExprs hDecMv xs m Q _ hs)
  exact ⟨hDecFile, hDecMvBlob⟩

/-! ## 4. Headline `sfCanonΓL1` Theorems (`decode_file` & RO `decode_mode_v_blob`) -/

private theorem foldFnEnv_mem_of_bot {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ {fs : List Fn} {g : Sym} {a b : List Ty} {xs : Tup Val a} {m : Mem 64}
      {P : Post b} {E : XPost},
      foldFnEnv ro Ψ (fun _ _ _ _ _ _ _ => False) fs g a b xs m P E →
      g ∈ fs.map Fn.name
  | [], _, _, _, _, _, _, _, h => False.elim h
  | fn :: fs, g, a, b, xs, m, P, E, h => by
    by_cases hIn : g ∈ fs.map Fn.name
    · exact List.mem_cons_of_mem _ hIn
    · rw [foldFnEnv_cons, foldFnEnv_eq_of_not_mem hIn] at h
      dsimp only [extendFnEnv] at h
      by_cases hgn : g = fn.name
      · subst hgn; exact List.mem_cons_self
      · rw [ite_eq_right hgn] at h; exact False.elim h

private def laDbIdxAll : List Nat :=
  [0, 1] ++
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 18, 19] ++
  [23, 21, 22] ++ [24, 25, 43, 44, 26, 27, 28, 29, 47, 48] ++
  [30, 46, 31, 32, 33, 34, 35, 36, 37, 38, 49, 50, 51, 52] ++
  [41, 42, 53, 54, 45, 39, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] ++
  [65, 66, 67, 69, 70, 71, 72, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 73, 74, 75, 76, 77,
   78, 68, 79] ++
  [91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] ++
  [104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122,
   123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 137, 124, 139, 140]

private theorem la_sublist_of_filter {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist

private theorem db_mem_rtLive {f : Fn} (hf : f ∈ lkDecodeBridgeMod.fns)
    (hlive : lkSfRtLiveNames.contains f.name = true) : f ∈ lkSfRtLiveMod.fns := by
  let pick := fun is : List Nat => is.filterMap (lkDecodeBridgeExtraFns[·]?)
  have h0 : List.Sublist (pick [0, 1]) lkMpzLimbPrims :=
    la_sublist_of_filter (fun g => ((pick [0, 1]).map Fn.name).contains g.name) rfl
  have h1 : List.Sublist (pick [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 18, 19])
      lkObj_fns :=
    la_sublist_of_filter (fun g => ((pick [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
      20, 18, 19]).map Fn.name).contains g.name) rfl
  have h2 : List.Sublist (pick [23, 21, 22]) lkMpz_fns :=
    la_sublist_of_filter (fun g => ((pick [23, 21, 22]).map Fn.name).contains g.name) rfl
  have h3 : List.Sublist (pick [24, 25, 43, 44, 26, 27, 28, 29, 47, 48]) lkName_fns :=
    la_sublist_of_filter (fun g =>
      ((pick [24, 25, 43, 44, 26, 27, 28, 29, 47, 48]).map Fn.name).contains g.name) rfl
  have h4 : List.Sublist (pick [30, 46, 31, 32, 33, 34, 35, 36, 37, 38, 49, 50, 51, 52])
      lkLevel_fns :=
    la_sublist_of_filter (fun g => ((pick [30, 46, 31, 32, 33, 34, 35, 36, 37, 38, 49, 50, 51,
      52]).map Fn.name).contains g.name) rfl
  have h5 : List.Sublist (pick [41, 42, 53, 54, 45, 39, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64])
      lkExpr_fns :=
    la_sublist_of_filter (fun g => ((pick [41, 42, 53, 54, 45, 39, 40, 55, 56, 57, 58, 59, 60, 61,
      62, 63, 64]).map Fn.name).contains g.name) rfl
  have h6 : List.Sublist (pick [65, 66, 67, 69, 70, 71, 72, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
      90, 73, 74, 75, 76, 77, 78, 68, 79]) lkDecl_fns :=
    la_sublist_of_filter (fun g => ((pick [65, 66, 67, 69, 70, 71, 72, 80, 81, 82, 83, 84, 85, 86,
      87, 88, 89, 90, 73, 74, 75, 76, 77, 78, 68, 79]).map Fn.name).contains g.name) rfl
  have h7 : List.Sublist (pick [91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103])
      lkWpHookMod.fns :=
    la_sublist_of_filter (fun g => ((pick [91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102,
      103]).map Fn.name).contains g.name) rfl
  have h8 : List.Sublist (pick [104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116,
      117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136,
      138, 137, 124, 139, 140]) lkSfDecodeLayer1_fns :=
    la_sublist_of_filter (fun g => ((pick [104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114,
      115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134,
      135, 136, 138, 137, 124, 139, 140]).map Fn.name).contains g.name) rfl
  have hCore : List.Sublist (c0MultiHeapMod.fns ++ pick [0, 1] ++
      pick [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 18, 19] ++
      pick [23, 21, 22] ++ pick [24, 25, 43, 44, 26, 27, 28, 29, 47, 48] ++
      pick [30, 46, 31, 32, 33, 34, 35, 36, 37, 38, 49, 50, 51, 52] ++
      pick [41, 42, 53, 54, 45, 39, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64])
      lkCoreFullMod.fns := by
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    have s0 := ((List.Sublist.refl c0MultiHeapMod.fns).append h0).append h1
    have s1 := ((((s0.append h2).append h3).append h4).append h5)
    exact s1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))
  have hTop : List.Sublist (c0MultiHeapMod.fns ++ pick laDbIdxAll) lkSfRtCoreEnv_fns := by
    have hEq : c0MultiHeapMod.fns ++ pick laDbIdxAll =
        (c0MultiHeapMod.fns ++ pick [0, 1] ++
         pick [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 18, 19] ++
         pick [23, 21, 22] ++ pick [24, 25, 43, 44, 26, 27, 28, 29, 47, 48] ++
         pick [30, 46, 31, 32, 33, 34, 35, 36, 37, 38, 49, 50, 51, 52] ++
         pick [41, 42, 53, 54, 45, 39, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]) ++
        pick [65, 66, 67, 69, 70, 71, 72, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 73, 74, 75,
          76, 77, 78, 68, 79] ++
        pick [91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] ++
        pick [104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120,
          121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 137, 124,
          139, 140] := by
      dsimp only [laDbIdxAll, pick]; simp only [List.filterMap_append, List.append_assoc]
    rw [hEq]; dsimp only [lkSfRtCoreEnv_fns]
    have a0 : List.Sublist ((c0MultiHeapMod.fns ++ pick [0, 1] ++
        pick [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 18, 19] ++
        pick [23, 21, 22] ++ pick [24, 25, 43, 44, 26, 27, 28, 29, 47, 48] ++
        pick [30, 46, 31, 32, 33, 34, 35, 36, 37, 38, 49, 50, 51, 52] ++
        pick [41, 42, 53, 54, 45, 39, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]) ++
        pick [65, 66, 67, 69, 70, 71, 72, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 73, 74, 75,
          76, 77, 78, 68, 79])
        (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
         Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++ lkWhnfCore_fns ++ lkC0pp1Util_fns ++
         lkRbMap_fns ++ lkSfBufferCore_fns ++ lkExprMap_fns ++ lkLocalCtx_fns ++
         Env.Quot.lkQuot_fns) :=
      (hCore.append h6).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _))))))))))
    exact (a0.append h7).append h8
  have hAllCov : ∀ k < 141, k ∈ laDbIdxAll := by
    have hdec : (List.range 141).all (fun k => laDbIdxAll.contains k) = true := by decide
    intro k hk; exact List.contains_iff_mem.mp (List.all_eq_true.mp hdec k (List.mem_range.mpr hk))
  have hfPerm : f ∈ c0MultiHeapMod.fns ++ pick laDbIdxAll := by
    rcases List.mem_append.mp hf with h1 | h2
    · exact List.mem_append_left _ h1
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h2
      have hk141 : k < 141 := by simpa [show lkDecodeBridgeExtraFns.length = 141 from rfl] using hk
      exact List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨k, hAllCov k hk141, List.getElem?_eq_getElem hk⟩)
  exact List.mem_filter.mpr ⟨hTop.subset hfPerm, hlive⟩

private theorem db_mem_rtLive_of_nm {f : Fn} (hf : f ∈ lkDecodeBridgeMod.fns)
    (hnm : f.name ∈ lkSfRtLiveMod.fns.map Fn.name) : f ∈ lkSfRtLiveMod.fns := by
  have hlive : lkSfRtLiveNames.contains f.name = true := by
    obtain ⟨g0, hg0, hgnm⟩ := List.mem_map.mp hnm
    rw [← hgnm]; exact (List.mem_filter.mp hg0).2
  exact db_mem_rtLive hf hlive

private theorem foldFnEnv_db_conj_aux (ro : RoState) (fnsL : List Fn)
    (hnd : (fnsL.map Fn.name).Nodup)
    (hSub : ∀ f ∈ lkDecodeBridgeMod.fns, f.name ∈ fnsL.map Fn.name → f ∈ fnsL) :
    ∀ (pre post : List Fn), lkDecodeBridgeMod.fns = pre ++ post →
      (∀ f ∈ pre, ∀ xs m_mut P1 P2, m_mut.inter ro.mem = ∅ →
        foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fnsL
          f.name f.as f.rs xs m_mut P1 (fun _ _ _ _ => False) →
        Γ_db f.name f.as f.rs xs (m_mut.union ro.mem) P2 (fun _ _ _ _ => False) →
        foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fnsL
          f.name f.as f.rs xs m_mut
          (fun r m' => P1 r m' ∧ m'.inter ro.mem = ∅ ∧ P2 r (m'.union ro.mem))
          (fun _ _ _ _ => False)) →
      ∀ f ∈ lkDecodeBridgeMod.fns, ∀ xs m_mut P1 P2, m_mut.inter ro.mem = ∅ →
        foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fnsL
          f.name f.as f.rs xs m_mut P1 (fun _ _ _ _ => False) →
        Γ_db f.name f.as f.rs xs (m_mut.union ro.mem) P2 (fun _ _ _ _ => False) →
        foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fnsL
          f.name f.as f.rs xs m_mut
          (fun r m' => P1 r m' ∧ m'.inter ro.mem = ∅ ∧ P2 r (m'.union ro.mem))
          (fun _ _ _ _ => False)
  | pre, [], hsp, hpre => by
    have heq : lkDecodeBridgeMod.fns = pre := by simpa using hsp
    rw [heq]; exact hpre
  | pre, fn :: post, hsp, hpre => by
    have hsp' : lkDecodeBridgeMod.fns = (pre ++ [fn]) ++ post := by
      simpa [List.append_assoc] using hsp
    apply foldFnEnv_db_conj_aux ro fnsL hnd hSub (pre ++ [fn]) post hsp'
    intro f hf xs m_mut P1 P2 hd h1 h2
    rcases List.mem_append.mp hf with hInPre | hEqFn
    · exact hpre f hInPre xs m_mut P1 P2 hd h1 h2
    · have rflFn : f = fn := List.mem_singleton.mp hEqFn; subst rflFn
      have hfnMem : f ∈ lkDecodeBridgeMod.fns := by rw [hsp]; simp
      have hfInL : f ∈ fnsL := hSub f hfnMem (foldFnEnv_mem_of_bot h1)
      obtain ⟨preL, postL, hspL⟩ := List.append_of_mem hfInL
      have hndL := hnd; rw [hspL, List.map_append, List.map_cons, List.nodup_append] at hndL
      have hnotPostL : f.name ∉ postL.map Fn.name := (List.nodup_cons.mp hndL.2.1).1
      have h1' := h1
      rw [hspL, foldFnEnv_append _ _ bot_xfree, foldFnEnv,
          foldFnEnv_eq_of_not_mem hnotPostL] at h1'
      dsimp only [extendFnEnv] at h1'
      rw [ite_eq_left rfl] at h1'
      rcases h1' with ⟨_, _, hwpRo1⟩
      obtain ⟨hwf, hcalls, hdbWp⟩ := db_moduleOk.fnsOk pre f post hsp
      have hwp2 : Func.wp Γ_db f.body xs (m_mut.union ro.mem) P2 (fun _ _ _ _ => False) :=
        hdbWp xs (m_mut.union ro.mem) P2 (fun _ _ _ _ => False) h2
      let Γ_pre : Env := fun g a b ys m' P E =>
        (∃ gFn ∈ pre, gFn.name = g ∧ gFn.as = a ∧ gFn.rs = b) ∧ Γ_db g a b ys m' P E
      have hcalls' : f.callsOk (pre.map Fn.sig ++ []) [] := by
        simpa [lkDecodeBridgeMod] using hcalls
      have hwp2Pre : Func.wp Γ_pre f.body xs (m_mut.union ro.mem) P2 (fun _ _ _ _ => False) := by
        have hRo := func_wp_to_wpRoInd (ro := RoState.empty) (Ψ := sfBotCodeSpec) hwp2
        have hRo' : Func.wpRoInd RoState.empty Γ_pre sfBotCodeSpec f.body xs
            (m_mut.union ro.mem) P2 (fun _ _ _ _ => False) :=
          func_wpRoInd_callsOk_conseq hwf hcalls' (fun g a b hg y m' P' E' hG => by
            simp only [List.append_nil, List.mem_map] at hg
            obtain ⟨gFn, hgMem, hgSig⟩ := hg
            have hsig : gFn.name = g ∧ gFn.as = a ∧ gFn.rs = b := by simpa [Fn.sig] using hgSig
            exact ⟨⟨gFn, hgMem, hsig⟩, hG⟩)
            (fun h => by rw [db_all_noCallInd f hfnMem] at h; cases h) hRo
        exact (wp_iff_wpRoInd_empty _ _).mpr hRo'
      have h12 := func_wpRoInd_conj_wp hwf (db_all_noRoInd f hfnMem).2
        (fun g a b ys m0 Q1 Q2 E1 E2 hd0 _ _ hg1 hg2 => by
          have hgInPreL : g ∈ preL.map Fn.name := foldFnEnv_mem_of_bot hg1
          have hgNotPostL : g ∉ (f :: postL).map Fn.name := fun hm =>
            hndL.2.2 g hgInPreL g (by simpa using hm) rfl
          have hEqEnv : ∀ P,
              foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) preL g a b ys m0 P
                (fun _ _ _ _ => False) ↔
              foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fnsL g a b ys m0 P
                (fun _ _ _ _ => False) := by
            intro P
            rw [hspL, foldFnEnv_append _ _ bot_xfree, foldFnEnv_eq_of_not_mem hgNotPostL]
          have hg1' : foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fnsL
              g a b ys m0 Q1 (fun _ _ _ _ => False) :=
            (hEqEnv Q1).mp (foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ E1 (fun _ _ _ _ => False) hg1)
          rcases hg2 with ⟨⟨gFn, hgMem, rfl, rfl, rfl⟩, hgDb⟩
          have hgDb' : Γ_db gFn.name gFn.as gFn.rs ys (m0.union ro.mem) Q2
              (fun _ _ _ _ => False) :=
            db_xfree _ _ _ _ _ _ E2 (fun _ _ _ _ => False) hgDb
          exact (hEqEnv _).mpr (hpre gFn hgMem ys m0 Q1 Q2 hd0 hg1' hgDb'))
        hd hwpRo1 hwp2Pre
      rw [hspL, foldFnEnv_append _ _ bot_xfree, foldFnEnv, foldFnEnv_eq_of_not_mem hnotPostL]
      dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
      exact ⟨rfl, rfl, h12⟩

private theorem mem_union_cancel_right {m1 m2 r : Mem 64}
    (h1 : m1.inter r = ∅) (h2 : m2.inter r = ∅) (hu : m1.union r = m2.union r) : m1 = m2 := by
  apply ExtHashMap.ext_getElem?; intro k
  have hk := congrArg (fun mp : Mem 64 => mp[k]?) hu
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hk
  by_cases hkr : k ∈ r
  · have h1n : k ∉ m1 := fun hm => by
      have hi : k ∈ m1.inter r := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hm, hkr⟩
      rw [h1] at hi; exact ExtHashMap.not_mem_empty hi
    have h2n : k ∉ m2 := fun hm => by
      have hi : k ∈ m2.inter r := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hm, hkr⟩
      rw [h2] at hi; exact ExtHashMap.not_mem_empty hi
    rw [ExtHashMap.getElem?_eq_none h1n, ExtHashMap.getElem?_eq_none h2n]
  · rw [ExtHashMap.getElem?_eq_none hkr] at hk
    simpa [Option.or_none] using hk

private theorem foldFnEnv_post_mono (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fs : List Fn) (Γ₀ : Env),
      (∀ g a b xs m P1 P2, (∀ r m', P1 r m' → P2 r m') →
        Γ₀ g a b xs m P1 (fun _ _ _ _ => False) → Γ₀ g a b xs m P2 (fun _ _ _ _ => False)) →
      ∀ g a b xs m P1 P2, (∀ r m', P1 r m' → P2 r m') →
        foldFnEnv ro Ψ Γ₀ fs g a b xs m P1 (fun _ _ _ _ => False) →
        foldFnEnv ro Ψ Γ₀ fs g a b xs m P2 (fun _ _ _ _ => False)
  | [], _, h0 => fun g a b xs m P1 P2 hP h => by
    dsimp only [foldFnEnv] at h ⊢; exact h0 g a b xs m P1 P2 hP h
  | fn :: fs, Γ₀, h0 =>
    foldFnEnv_post_mono ro Ψ fs (extendFnEnv ro Ψ Γ₀ fn)
      fun g a b xs m P1 P2 hP h => by
        dsimp only [extendFnEnv] at h ⊢
        by_cases hnm : g = fn.name
        · rw [ite_eq_left hnm] at h ⊢
          rcases h with ⟨ha, hr, hwp⟩; subst ha; subst hr
          exact ⟨rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl ro)
            (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => hp)
            hP (fun _ _ _ _ hf => False.elim hf) _ m hwp⟩
        · rw [ite_eq_right hnm] at h ⊢
          exact h0 g a b xs m P1 P2 hP h

attribute [local irreducible] sfCanonΓL1

private theorem lkDecodeModelV2NoMdGeom_true_eq :
    lkDecodeModelV2NoMdGeom (fun _ => True) = lkDecodeModelV2NoMd := by
  have h := lkV2NoMdGeomInv_true_eq
  unfold lkDecodeModelV2NoMdGeom lkDecodeModelV2NoMd
  congr 1

public section

/-- Geometry-preserving `sfCanonΓL1 lkSfRtLiveMod ro "lk_sf_decode_file"` over
`lkDecodeModelV2NoMdGeom G` for any `SameRegionsGeom`-preserved `G`. -/
theorem sfCanonΓL1_has_decode_file_v2NoMdGeom {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file"
      (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G)) :=
  fun xs m Q X hs =>
    sfCanonΓL1_embeds_decodeBridge_of_moduleOk db_moduleOk ro hnd
      lk_sf_decode_file (mem_db_ex 136 rfl) (by decide) xs m Q X X
      ((db_has_decode_file_and_mv_v2NoMd hG).1 xs m Q X hs)

/-- RO-disjoint lift of `sfCanonΓL1_has_decode_file_v2NoMdGeom`. -/
theorem sfCanonΓL1_has_decode_file_roDisj_v2NoMdGeom {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G))) :=
  sfCanonΓL1_has_roDisj_of_has ro (sfCanonΓL1_has_decode_file_v2NoMdGeom hG ro hnd)

/-- **Headline Theorem 1 (`sfCanonΓL1_has_decode_file_v2NoMd`):**
compiled `sfCanonΓL1 lkSfRtLiveMod ro "lk_sf_decode_file"` over `lkDecodeModelV2NoMd` for EVERY
`ro : RoState` and EVERY stream `bs` satisfying `sfLksfNoTag13 bs = true` (100% of malformed
streams + 100% of `.mdata`-free LKSF streams, including `bs_kissat*`)! -/
theorem sfCanonΓL1_has_decode_file_v2NoMd (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file"
      (univDecodeFileNo13Spec lkDecodeModelV2NoMd) := by
  rw [← lkDecodeModelV2NoMdGeom_true_eq]
  exact sfCanonΓL1_has_decode_file_v2NoMdGeom (fun _ _ _ h => h) ro hnd

/-- RO-disjoint lift of `sfCanonΓL1_has_decode_file_v2NoMd`. -/
theorem sfCanonΓL1_has_decode_file_roDisj_v2NoMd (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileNo13Spec lkDecodeModelV2NoMd)) :=
  sfCanonΓL1_has_roDisj_of_has ro (sfCanonΓL1_has_decode_file_v2NoMd ro hnd)

/-- Direct post-decode `LkTwoZoneExtInv + v2HeapInv + LkMpzAllocClosedOn` corollary of
`sfCanonΓL1_has_decode_file_v2NoMd` via `lkV2NoMdInv_to_twoZoneExt_v2HeapInv`! -/
theorem sfCanonΓL1_has_decode_file_twoZoneExt_v2NoMd (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt inPtr inLen outD outN oldD oldN : BitVec 64} {bs : List UInt8}
    {st : DecodeSt} {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrt : rt ≠ 0#64) (hip : inPtr ≠ 0#64) (hoD : outD ≠ 0#64) (hoN : outN ≠ 0#64)
    (hfit : bs.length < 2 ^ 64) (hlen : inLen = BitVec.ofNat 64 bs.length)
    (hno13 : sfLksfNoTag13 bs = true)
    (hm : (lkV2NoMdInv rt st roots ⋆ bytes inPtr bs ⋆ cell64 outD oldD ⋆ cell64 outN oldN ⋆ R) m)
    (herr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModelV2NoMd.PreservesRoots st st' roots →
      (LkTwoZoneExtInv rt st'.1 LkPersistMap.empty st'.2 ⋆ bytes inPtr bs ⋆
        cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) m' →
      v2HeapInv st'.1 (bagAdd extra roots) →
      LkMpzAllocClosedOn st'.1 (rcSupp (bagAdd extra roots)) →
      Q (rc, ()) m')
    (hok : ∀ (st' : DecodeSt) (extra : Bag) (declsPtr : BitVec 64) (dPtrs : List (BitVec 64))
      (tokD : Option Nat) (declsM : List LkDecl) (m' : Mem 64),
      let roots' := bagAdd extra (bagAdd (bagOfNzList dPtrs) roots)
      lkDecodeModelV2NoMd.PreservesRoots st st' roots →
      univDecodeFilePure bs = some declsM →
      (hdLen : dPtrs.length = declsM.length) → declsM.length ≤ 65536 →
      (∀ (i : Nat) (hi : i < declsM.length),
        lkDecodeModelV2NoMd.denDecl st' (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi)) →
      (LkTwoZoneExtInv rt st'.1 LkPersistMap.empty st'.2 ⋆
        optRawArray64 lkDecodeModelV2NoMd st' declsPtr dPtrs tokD ⋆ bytes inPtr bs ⋆
        cell64 outD declsPtr ⋆ cell64 outN (BitVec.ofNat 64 declsM.length) ⋆ R) m' →
      v2HeapInv st'.1 roots' →
      LkMpzAllocClosedOn st'.1 (rcSupp roots') →
      Q (0#32, ()) m') :
    sfCanonΓL1 lkSfRtLiveMod ro "lk_sf_decode_file" [i64, i64, i64, i64, i64] [i32]
      (rt, inPtr, inLen, outD, outN, ()) m Q X :=
  sfCanonΓL1_has_decode_file_v2NoMd ro hnd (rt, inPtr, inLen, outD, outN, ()) m Q X
    ⟨hrt, hip, hoD, hoN, bs, st, roots, oldD, oldN, R, hfit, hlen, hno13, hm,
     fun rc st' extra m' hrc hp hm' => by
       dsimp only [lkDecodeModelV2NoMd] at hm'
       have ⟨htz, hv2, hcl⟩ := lkV2NoMdInv_to_twoZoneExt_v2HeapInv (rt := rt) (st := st')
         (roots := bagAdd extra roots) (m := m')
         (F := bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R)
         (by framecalc using hm')
       exact herr rc st' extra m' hrc hp (by framecalc using htz) hv2 hcl,
     fun st' extra dp dptrs tokD dm m' hp hdec hdLen hmax hden hm' => by
       change (lkV2NoMdInv rt st' (bagAdd extra (bagAdd (bagOfNzList dptrs) roots)) ⋆
         optRawArray64 lkDecodeModelV2NoMd st' dp dptrs tokD ⋆ bytes inPtr bs ⋆
         cell64 outD dp ⋆ cell64 outN (BitVec.ofNat 64 dm.length) ⋆ R) m' at hm'
       have ⟨htz, hv2, hcl⟩ := lkV2NoMdInv_to_twoZoneExt_v2HeapInv (rt := rt) (st := st')
         (roots := bagAdd extra (bagAdd (bagOfNzList dptrs) roots)) (m := m')
         (F := optRawArray64 lkDecodeModelV2NoMd st' dp dptrs tokD ⋆ bytes inPtr bs ⋆
           cell64 outD dp ⋆ cell64 outN (BitVec.ofNat 64 dm.length) ⋆ R)
         (by framecalc using hm')
       exact hok st' extra dp dptrs tokD dm m' hp hdec hdLen hmax hden
         (by framecalc using htz) hv2 hcl⟩

/-- Pure mutable-heap `sfCanonΓL1` `lk_sf_decode_mode_v_blob` WP over `lkDecodeModelV2NoMd`. -/
theorem sfCanonΓL1_has_decode_mode_v_blob_live_v2NoMd (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
      (univDecodeModeVBlobNo13Spec lkDecodeModelV2NoMd) := by
  rw [← lkDecodeModelV2NoMdGeom_true_eq]
  exact fun xs m Q X hs =>
    sfCanonΓL1_embeds_decodeBridge_of_moduleOk db_moduleOk ro hnd
      lk_sf_decode_mode_v_blob (mem_db_ex 140 rfl) (by decide) xs m Q X X
      ((db_has_decode_file_and_mv_v2NoMd (G := fun _ => True) (fun _ _ _ h => h)).2 xs m Q X hs)

/-- Dual-source (mutable heap OR `.rodata`) no-tag-13 (`sfLkmvNoTag13 bs = true`) WP spec for
`lk_sf_decode_mode_v_blob` under `ro`, matching `univDecodeModeVBlobRoSpec ro M` 1:1. -/
@[expose] def univDecodeModeVBlobRoNo13Spec (ro : RoState) (M : DecodeModel) :
    Spec [i64, i64, i64] [i32] :=
  fun (rt, mvPtr, outMv, ()) m Q X =>
    univDecodeModeVBlobNo13Spec M (rt, mvPtr, outMv, ()) m Q X ∨
    (rt ≠ 0#64 ∧ mvPtr ≠ 0#64 ∧ outMv ≠ 0#64 ∧ m.inter ro.mem = ∅ ∧
      ∃ (bs : List UInt8) (st : M.St) (roots : Bag) (mvPad : BitVec 32)
        (Rmut Rro : Mem 64 → Prop),
        8 ≤ bs.length ∧ bs.length < 2 ^ 64 ∧ sfLkmvNoTag13 bs = true ∧
        (∀ totalLen rest, univDecU64 bs = some (totalLen, rest) →
          32 ≤ totalLen → totalLen ≤ 16777216 → totalLen ≤ bs.length) ∧
        (bytes mvPtr bs ⋆ Rro) ro.mem ∧
        (M.inv rt st roots ⋆
          sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m ∧
        (∀ (rc : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
          rc ≠ 0#32 → M.PreservesRoots st st' roots →
          (M.inv rt st' (bagAdd extra roots) ⋆
            sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
          Q (rc, ()) m') ∧
        (∀ (st' : M.St) (extra : Bag) (rsl ev roH pm cw cs pins np : BitVec 64)
          (pes : List PinEntryTuple) (tokP : M.RawTok) (mvM : UnivModeVBlob) (m' : Mem 64),
          M.PreservesRoots st st' roots →
          univDecodeModeVBlobPure bs = some mvM →
          1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧ pes.length = np.toNat ∧
          M.rawLive st' pins (np.toNat * 32) tokP ∧
          ModeVBlobDen M st' rsl ev roH pm cw cs pes mvM →
          (M.inv rt st' (bagAdd extra (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
            (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
              (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
                roots)))))))) ⋆
            sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
            univPinArrayMem pins pes ⋆ M.rawSlack pins (np.toNat * 32) tokP ⋆ Rmut) m' →
          Q (0#32, ()) m'))

theorem univDecodeModeVBlobRoNo13Spec_mono (ro : RoState) (M : DecodeModel) :
    SfSpecMono (univDecodeModeVBlobRoNo13Spec ro M) := by
  rintro ⟨rt, mp, om, ⟨⟩⟩ m Q1 Q2 X1 X2 h imp
  rcases h with hMut |
    ⟨h1, h2, h3, hd, bs, st, roots, mvPad, Rmut, Rro, h8, hf, hno13, htl, hro, hm, herr, hok⟩
  · exact Or.inl (univDecodeModeVBlobNo13Spec_mono M _ m Q1 Q2 X1 X2 hMut imp)
  · exact Or.inr ⟨h1, h2, h3, hd, bs, st, roots, mvPad, Rmut, Rro, h8, hf, hno13, htl, hro, hm,
      fun rc st' ex m' a b c => imp _ _ (herr rc st' ex m' a b c),
      fun st' ex rsl ev roH pm cw cs pins np pes tokP mvM m' a b c d =>
        imp _ _ (hok st' ex rsl ev roH pm cw cs pins np pes tokP mvM m' a b c d)⟩

theorem univDecodeModeVBlobRoNo13Spec_to_framed (ro : RoState) (M : DecodeModel) :
    ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ →
      univDecodeModeVBlobRoNo13Spec ro M args m_mut Q X →
      univDecodeModeVBlobNo13Spec M args (m_mut.union ro.mem)
        (fun rets m' => (Q rets ⋆ Eq ro.mem) m') (fun _ _ _ _ => False) := by
  rintro ⟨rt, mvPtr, outMv, ⟨⟩⟩ m_mut Q X hdisj h
  rcases h with
    ⟨h1, h2, h3, bs, st, roots, mvPad, R, h8, hfit, hno13, htl, hm, herr, hok⟩ |
    ⟨h1, h2, h3, _, bs, st, roots, mvPad, Rmut, Rro, h8, hfit, hno13, htl, hro, hm, herr, hok⟩
  · refine ⟨h1, h2, h3, bs, st, roots, mvPad, R ⋆ Eq ro.mem, h8, hfit, hno13, htl, ?_, ?_, ?_⟩
    · have hu : ((M.inv rt st roots ⋆ bytes mvPtr bs ⋆
          sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ R) ⋆
          Eq ro.mem) (m_mut.union ro.mem) :=
        sep_iff.mpr ⟨m_mut, ro.mem, rfl, hdisj, hm, rfl⟩
      framecalc using hu
    · intro rc st' ex m' hrc hpr hm'
      have hs : ((M.inv rt st' (bagAdd ex roots) ⋆ bytes mvPtr bs ⋆
          sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ R) ⋆
          Eq ro.mem) m' := by framecalc using hm'
      rcases sep_iff.mp hs with ⟨m1, m2, hu, hd, h1m, h2m⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd, herr rc st' ex m1 hrc hpr h1m, h2m⟩
    · intro st' ex rsl ev roH pm cw cs pins np pes tokP mvM m' hpr hdec hmeta hm'
      have hs : ((M.inv rt st' (bagAdd ex (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
          (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
            (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
              roots)))))))) ⋆
          bytes mvPtr bs ⋆
          sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
          univPinArrayMem pins pes ⋆ M.rawSlack pins (np.toNat * 32) tokP ⋆ R) ⋆
          Eq ro.mem) m' := by framecalc using hm'
      rcases sep_iff.mp hs with ⟨m1, m2, hu, hd, h1m, h2m⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd,
        hok st' ex rsl ev roH pm cw cs pins np pes tokP mvM m1 hpr hdec hmeta h1m, h2m⟩
  · rcases sep_iff.mp hro with ⟨mBs, mRoRest, huRo, hdRo, hBsEq, _⟩
    have hRoEq : Eq ro.mem = (bytes mvPtr bs ⋆ Eq mRoRest) := by
      funext mX; apply propext; constructor
      · rintro rfl; exact sep_iff.mpr ⟨mBs, mRoRest, huRo, hdRo, hBsEq, rfl⟩
      · intro hX
        rcases sep_iff.mp hX with ⟨m1, m2, huX, _, h1X, h2X⟩
        have h1e : m1 = mBs := h1X.symm.trans hBsEq
        subst h1e; subst h2X; exact huRo.symm.trans huX
    refine ⟨h1, h2, h3, bs, st, roots, mvPad, Rmut ⋆ Eq mRoRest, h8, hfit, hno13, htl, ?_, ?_, ?_⟩
    · have hu : ((M.inv rt st roots ⋆
          sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) ⋆
          (bytes mvPtr bs ⋆ Eq mRoRest)) (m_mut.union ro.mem) :=
        sep_iff.mpr ⟨m_mut, ro.mem, rfl, hdisj, hm, hRoEq ▸ rfl⟩
      framecalc using hu
    · intro rc st' ex m' hrc hpr hm'
      have hs : ((M.inv rt st' (bagAdd ex roots) ⋆
          sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) ⋆
          (bytes mvPtr bs ⋆ Eq mRoRest)) m' := by framecalc using hm'
      rw [← hRoEq] at hs
      rcases sep_iff.mp hs with ⟨m1, m2, hu, hd, h1m, h2m⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd, herr rc st' ex m1 hrc hpr h1m, h2m⟩
    · intro st' ex rsl ev roH pm cw cs pins np pes tokP mvM m' hpr hdec hmeta hm'
      have hs : ((M.inv rt st' (bagAdd ex (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
          (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
            (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
              roots)))))))) ⋆
          sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
          univPinArrayMem pins pes ⋆ M.rawSlack pins (np.toNat * 32) tokP ⋆ Rmut) ⋆
          (bytes mvPtr bs ⋆ Eq mRoRest)) m' := by framecalc using hm'
      rw [← hRoEq] at hs
      rcases sep_iff.mp hs with ⟨m1, m2, hu, hd, h1m, h2m⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd,
        hok st' ex rsl ev roH pm cw cs pins np pes tokP mvM m1 hpr hdec hmeta h1m, h2m⟩

/-- Geometry-preserving dual-source (`mutable` or `.rodata`) compiled
`sfCanonΓL1 lkSfRtLiveMod ro "lk_sf_decode_mode_v_blob"` over `lkDecodeModelV2NoMdGeom G`. -/
theorem sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMdGeom {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoNo13Spec ro (lkDecodeModelV2NoMdGeom G))) := by
  rintro ⟨rt, mvPtr, outMv, ⟨⟩⟩ m_mut Q X ⟨hd, hSpec⟩
  -- 1. RO-safety witness (`Q := True`) from existing `UnivV2DecMvRoTop`
  have hRoTrue :
      sfCanonΓL1 lkSfRtLiveMod ro "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32]
        (rt, mvPtr, outMv, ()) m_mut (fun _ _ => True) (fun _ _ _ _ => False) := by
    apply sfCanonΓL1_has_decode_mode_v_blob_ro ro hnd (rt, mvPtr, outMv, ()) m_mut _ _
    refine ⟨hd, ?_⟩
    rcases hSpec with
      ⟨h1, h2, h3, bs, st, roots, mvPad, R, h8, hf, _, htl, hm, _, _⟩ |
      ⟨h1, h2, h3, hdm, bs, st, roots, mvPad, Rmut, Rro, h8, hf, _, htl, hro, hm, _, _⟩
    · exact Or.inl ⟨h1, h2, h3, bs, st, roots, mvPad, R, h8, hf, htl,
        by dsimp only [lkDecodeModelV2NoMdGeom] at hm
           have hdec := (lkV2NoMdGeomInv_to_decodeInv (rt := rt) (st := st) (roots := roots)
             (m := m_mut) (R := bytes mvPtr bs ⋆ sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64
               0#64 0#64 0#64 0#32 mvPad ⋆ R) (by framecalc using hm)).1
           dsimp only [lkDecodeModel]; framecalc using hdec,
        fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
    · exact Or.inr ⟨h1, h2, h3, hdm, bs, st, roots, mvPad, Rmut, Rro, h8, hf, htl, hro,
        by dsimp only [lkDecodeModelV2NoMdGeom] at hm
           have hdec := (lkV2NoMdGeomInv_to_decodeInv (rt := rt) (st := st) (roots := roots)
             (m := m_mut) (R := sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
               0#32 mvPad ⋆ Rmut) (by framecalc using hm)).1
           dsimp only [lkDecodeModel]; framecalc using hdec,
        fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
  -- 2. Pure `NoMdGeom` functional correctness on `m_mut.union ro.mem` (preserving `Eq ro.mem`)
  have hDbNoMd :
      Γ_db "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32]
        (rt, mvPtr, outMv, ()) (m_mut.union ro.mem)
        (fun r m' => ((fun rets m1 => m1.inter ro.mem = ∅ → Q rets m1) r ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False) :=
    (db_has_decode_file_and_mv_v2NoMd hG).2 (rt, mvPtr, outMv, ()) (m_mut.union ro.mem) _ _
      (univDecodeModeVBlobRoNo13Spec_to_framed ro (lkDecodeModelV2NoMdGeom G)
        (rt, mvPtr, outMv, ()) m_mut _ X hd hSpec)
  -- 3. Fuse via `foldFnEnv_db_conj_aux` (176 `lkDecodeBridgeMod` fns) and cancel `Eq ro.mem`!
  have hSubL : ∀ f ∈ lkDecodeBridgeMod.fns,
      f.name ∈ lkSfRtLiveMod.fns.map Fn.name → f ∈ lkSfRtLiveMod.fns :=
    fun _ hf hnm => db_mem_rtLive_of_nm hf hnm
  unfold sfCanonΓL1 at hRoTrue ⊢
  generalize lkSfRtLiveMod.fns = fns at hnd hSubL hRoTrue ⊢
  have hFused := foldFnEnv_db_conj_aux ro fns hnd hSubL [] lkDecodeBridgeMod.fns rfl
    (fun _ h => nomatch h) lk_sf_decode_mode_v_blob (mem_db_ex 140 rfl)
    (rt, mvPtr, outMv, ()) m_mut _ _ hd hRoTrue hDbNoMd
  have hImp : ∀ r m',
      (True ∧ m'.inter ro.mem = ∅ ∧
        ((fun rets m1 => m1.inter ro.mem = ∅ → Q rets m1) r ⋆ Eq ro.mem) (m'.union ro.mem)) →
      Q r m' := by
    intro r m' ⟨_, hd', hsep⟩
    rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd12, hq1, hm2⟩
    subst hm2
    have hEq : m1 = m' := mem_union_cancel_right hd12 hd' hu
    subst hEq; exact hq1 hd'
  exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ (fun _ _ _ _ => False) X
    (foldFnEnv_post_mono ro sfBotCodeSpec fns
      (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ _ h => False.elim h)
      "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32] (rt, mvPtr, outMv, ()) m_mut _ Q
      hImp hFused)

/-- **Headline Theorem 2 (`sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMd`):**
compiled `sfCanonΓL1 lkSfRtLiveMod ro "lk_sf_decode_mode_v_blob"` over `lkDecodeModelV2NoMd`
for EVERY `ro : RoState` and EVERY mutable or `.rodata` blob with `sfLkmvNoTag13 blob = true`
(e.g. `mv_kissat`), proved via `foldFnEnv_db_conj_aux` with ZERO `.rodata` duplication! -/
theorem sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMd (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoNo13Spec ro lkDecodeModelV2NoMd)) := by
  rw [← lkDecodeModelV2NoMdGeom_true_eq]
  exact sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMdGeom (fun _ _ _ h => h) ro hnd

/-! ## 5. Compile-Time `0`-Hypothesis Witness (`bs_kissat` & `mv_kissat`) -/

/-- **Zero-Hypothesis (`0` Binders) Compile-Time Witness**
(`lk_sf_v2_loop_align_decode_wp_zero_hyp`): exercises BOTH headline theorems
(`sfCanonΓL1_has_decode_file_v2NoMd` + `lkV2NoMdInv_to_twoZoneExt_v2HeapInv` on `bs_kissat` AND
`sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMd` on `mv_kissat`) with ZERO hypotheses
(`raw.isForall = false` AND `(Meta.whnf raw).isForall = false`)! -/
theorem lk_sf_v2_loop_align_decode_wp_zero_hyp :
    sfLksfNoTag13 bs_kissat = true ∧
    sfLkmvNoTag13 mv_kissat = true ∧
    lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) (8 * 1024 * 1024) #[bs_kissat] = true ∧
    (∀ ro : RoState,
      (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file"
        (lkSfV2RoDisjSpec ro.mem (univDecodeFileNo13Spec lkDecodeModelV2NoMd))) ∧
    (∀ ro : RoState,
      (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
        (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoNo13Spec ro lkDecodeModelV2NoMd))) ∧
    (∀ {rt : BitVec 64} {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64},
      (lkV2NoMdInv rt st roots ⋆ F) m →
      (LkTwoZoneExtInv rt st.1 LkPersistMap.empty st.2 ⋆ F) m ∧
      v2HeapInv st.1 roots ∧ LkMpzAllocClosedOn st.1 (rcSupp roots)) :=
  ⟨sfLksfNoTag13_bs_kissat,
   sfLkmvNoTag13_mv_kissat,
   lkSfV2SingleFileStd3NoMDataDom_bs_kissat,
   fun ro => sfCanonΓL1_has_decode_file_roDisj_v2NoMd ro lkSfRtLiveMod_fns_nodup,
   fun ro => sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMd ro lkSfRtLiveMod_fns_nodup,
   fun hm => lkV2NoMdInv_to_twoZoneExt_v2HeapInv hm⟩

end

-- Compile-time zero-hypothesis (`raw & Meta.whnf isForall = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``lk_sf_v2_loop_align_decode_wp_zero_hyp
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "lk_sf_v2_loop_align_decode_wp_zero_hyp must have 0 binders!"

#assert_std3 sfCanonΓL1_has_decode_file_v2NoMdGeom
#assert_std3 sfCanonΓL1_has_decode_file_roDisj_v2NoMdGeom
#assert_std3 sfCanonΓL1_has_decode_file_v2NoMd
#assert_std3 sfCanonΓL1_has_decode_file_roDisj_v2NoMd
#assert_std3 sfCanonΓL1_has_decode_file_twoZoneExt_v2NoMd
#assert_std3 sfCanonΓL1_has_decode_mode_v_blob_live_v2NoMd
#assert_std3 univDecodeModeVBlobRoNo13Spec
#assert_std3 univDecodeModeVBlobRoNo13Spec_mono
#assert_std3 univDecodeModeVBlobRoNo13Spec_to_framed
#assert_std3 sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMdGeom
#assert_std3 sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMd
#assert_std3 lk_sf_v2_loop_align_decode_wp_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWp
