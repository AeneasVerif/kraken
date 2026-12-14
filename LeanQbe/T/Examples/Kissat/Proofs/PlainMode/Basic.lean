/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.PlainMode
public import LeanQbe.T.Examples.Kissat.Spec.PlainMode.kissat_solve_bytes_cfg
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_extend_cap
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_delaying
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compacting
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_eagerly_subsume_last_learned
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_binary_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_large_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_set_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_set_configuration
public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_flag
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_preprocess
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.SearchCalls
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Leaf FrameCalc Proofs, Call-Renaming Equivalence & 13-Option Parity (`Proofs.PlainMode.Basic`)

Proves:
1. `plainOptions13Ok_cfgPlain` & `cfgOfId_plain`: `cfgIdPlain = 1#64` maps to `cfgPlain`, which
   disables all `12` advanced options of upstream `set_plain_options`, sets `stable = 2`, and
   retains core CDCL `restart` / `reduce` / `minimize`.
2. `wp_renameFuncCalls`: `Func.wp` equivalence under `renameFuncCalls` / `renameEnv`.
3. Zero-loop `FrameCalc` WP proofs (`set_option framecalc.check true`, `0` `public section`) for all
   `13` plain-mode leaf functions in `Src.PlainMode`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.PlainMode

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.PlainMode
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Kissat.Src.PlainMode

/-! ## 1. Exact 13-Option `set_plain_options` Preset Theorems -/

public theorem cfgOfId_plain : cfgOfId? cfgIdPlain = some cfgPlain := rfl

public theorem plainOptions13Ok_cfgPlain : PlainOptions13Ok cfgPlain := by
  refine ⟨?_, rfl, ?_⟩
  · intro f hf
    simp only [plainDisabledFlags, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro f hf
    simp only [plainRetainedCoreFlags, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rfl

public theorem solveBytesCfgDualSpec_xfree : Spec.XFree solveBytesCfgDualSpec := by
  unfold solveBytesCfgDualSpec Spec.Lib.FnContract.toSpec
  xfree

/-! ## 2. PHOAS Call-Renaming `Func.wp` Equivalence -/

/-- Pull back an environment `Γ` along symbol map `ren : Sym → Sym`. -/
@[expose] public def renameEnv (Γ : Env) (ren : Sym → Sym) : Env :=
  fun f as rs xs m Q X => Γ (ren f) as rs xs m Q X

mutual
private theorem wp_renameCall {Γ : Env} {ren : Sym → Sym} {rs : List Ty}
    (e : Expr Val Cont rs) {Q : Post rs} {X : XPost} {m : Mem 64} :
    wp (renameEnv Γ ren) Q X e m ↔ wp Γ Q X (renameCallExpr ren e) m := by
  cases e with
  | ret _ | hlt | roAddr _ _ | fnAddr _ _ | callInd _ _ _ | jump _ _ | exit _ _ => exact Iff.rfl
  | let_ _ k =>
      exact ⟨fun h => Op.wp_mono (fun r hr => (wp_renameCall (k r)).1 hr) h,
        fun h => Op.wp_mono (fun r hr => (wp_renameCall (k r)).2 hr) h⟩
  | load _ _ k =>
      exact ⟨fun ⟨v, hv, hk⟩ => ⟨v, hv, (wp_renameCall (k v)).1 hk⟩,
        fun ⟨v, hv, hk⟩ => ⟨v, hv, (wp_renameCall (k v)).2 hk⟩⟩
  | store _ _ k =>
      exact ⟨fun ⟨hs, hk⟩ => ⟨hs, (wp_renameCall k).1 hk⟩,
        fun ⟨hs, hk⟩ => ⟨hs, (wp_renameCall k).2 hk⟩⟩
  | jnz _ t e =>
      exact ⟨fun ⟨ht, he⟩ => ⟨fun hc => (wp_renameCall t).1 (ht hc),
          fun hc => (wp_renameCall e).1 (he hc)⟩,
        fun ⟨ht, he⟩ => ⟨fun hc => (wp_renameCall t).2 (ht hc),
          fun hc => (wp_renameCall e).2 (he hc)⟩⟩
  | call _ _ k _ =>
      exact ⟨fun ⟨P, E, hc, hP, hE⟩ =>
          ⟨P, E, hc, fun r m' hp => (wp_renameCall (k r)).1 (hP r m' hp), hE⟩,
        fun ⟨P, E, hc, hP, hE⟩ =>
          ⟨P, E, hc, fun r m' hp => (wp_renameCall (k r)).2 (hP r m' hp), hE⟩⟩
  | callTable tbl _ _ k =>
      constructor
      · rintro ⟨f, hf, P, E, hc, hP, hE⟩
        refine ⟨ren f, ?_, P, E, hc,
          fun r m' hp => (wp_renameCall (k r)).1 (hP r m' hp), hE⟩
        simp only [List.getElem?_map, hf, Option.map_some]
      · rintro ⟨f', hf', P, E, hc, hP, hE⟩
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hf'
        rcases hf' with ⟨f, hf, rfl⟩
        exact ⟨f, hf, P, E, hc, fun r m' hp => (wp_renameCall (k r)).2 (hP r m' hp), hE⟩
  | stackalloc _ _ body k =>
      exact ⟨fun ⟨hok, hall⟩ => ⟨hok, fun p bs hal hlen m_all hm done hdone =>
          (wp_renameCall (body p done)).1 (hall p bs hal hlen m_all hm done
            fun res m_out ⟨m', hm', hwp⟩ =>
              hdone res m_out ⟨m', hm', (wp_renameCall (k res)).1 hwp⟩)⟩,
        fun ⟨hok, hall⟩ => ⟨hok, fun p bs hal hlen m_all hm done hdone =>
          (wp_renameCall (body p done)).2 (hall p bs hal hlen m_all hm done
            fun res m_out ⟨m', hm', hwp⟩ =>
              hdone res m_out ⟨m', hm', (wp_renameCall (k res)).2 hwp⟩)⟩⟩
  | group bodies k =>
      exact ⟨fun h Js hCl =>
          (wp_renameCall (k Js)).1 (h Js ((closed_renameBlocks (bodies Js)).2 hCl)),
        fun h Js hCl =>
          (wp_renameCall (k Js)).2 (h Js ((closed_renameBlocks (bodies Js)).1 hCl))⟩
termination_by structural e

private theorem closed_renameBlocks {Γ : Env} {ren : Sym → Sym} {rs : List Ty}
    {bss : List (List Ty)} (bs : Blocks Val Cont rs bss)
    {Q : Post rs} {X : XPost} {Js : Tup Cont bss} :
    Closed (renameEnv Γ ren) Q X bs Js ↔ Closed Γ Q X (renameCallBlocks ren bs) Js := by
  cases bs with
  | nil => exact Iff.rfl
  | cons b bs =>
      rcases Js with ⟨_, _⟩
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun xs m hm => h1 xs m ((wp_renameCall (b xs)).2 hm),
          (closed_renameBlocks bs).1 h2⟩,
        fun ⟨h1, h2⟩ => ⟨fun xs m hm => h1 xs m ((wp_renameCall (b xs)).1 hm),
          (closed_renameBlocks bs).2 h2⟩⟩
termination_by structural bs
end

public theorem wp_renameFuncCalls {Γ : Env} {ren : Sym → Sym} {as rs : List Ty}
    {f : Func as rs} {S : Spec as rs}
    (hwp : ∀ xs m Q X, S xs m Q X → Func.wp (renameEnv Γ ren) f xs m Q X) :
    ∀ xs m Q X, S xs m Q X → Func.wp Γ (renameFuncCalls ren f) xs m Q X :=
  fun xs m Q X hs => (wp_renameCall (f Val Cont xs)).1 (hwp xs m Q X hs)

/-! ## 3. Leaf `FrameCalc` WP Proofs (`13` Zero-Loop Functions) -/

public theorem plain_calc_extend_cap_sound (Γ : Env) :
    ∀ xs m Q X, Spec.Internal.kissatCalcExtendCapSpec xs m Q X →
      Func.wp Γ kissat_plain_calc_extend_cap_body xs m Q X := by
  rintro ⟨rem, ⟨⟩⟩ m Q X hQ
  unfold Func.wp kissat_plain_calc_extend_cap_body
  rw [wp_ret]
  exact hQ 0#64 (by decide) (fun _ => rfl) (Nat.zero_le _)

public theorem plain_delaying_sound (Γ : Env) :
    ∀ xs m Q X, Spec.Tiers.delayingSpec xs m Q X →
      Func.wp Γ kissat_plain_delaying_body xs m Q X := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  unfold Func.wp kissat_plain_delaying_body
  rw [wp_ret]
  exact hQ true ext m hm6 (fun hi => ⟨hi, fun _ _ _ => rfl⟩) hm

public theorem plain_no_compact_sound (Γ : Env) :
    ∀ xs m Q X, Spec.Compact.compactNeededSpec xs m Q X →
      Func.wp Γ kissat_plain_no_compact_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, fl, R, _, _, _, _, hQ⟩
  unfold Func.wp kissat_plain_no_compact_body
  rw [wp_ret]
  exact hQ false (fun h => Bool.noConfusion h)

public theorem plain_no_eager_subsume_sound (Γ : Env) :
    ∀ xs m Q X, Spec.Learn.eagerSubsumeSpec xs m Q X →
      Func.wp Γ kissat_plain_no_eager_subsume_body xs m Q X := by
  rintro ⟨hp, new_ref, ⟨⟩⟩ m Q X ⟨h, lm, vals, tmp, ar, ll, lvl, rsns, R, hpre, hm, hQ⟩
  unfold Func.wp kissat_plain_no_eager_subsume_body
  rw [wp_ret]
  have hhdr : eagerSubsumeHdr h h.arena_garbage h.num_redundant h.eager_sub_cnt = h := by
    cases h; rfl
  refine hQ h.arena_garbage h.num_redundant h.eager_sub_cnt ar ll m
    (EagerSubsumeArenaRel.refl h vals lvl rsns ar) hpre.ll_len ?_ ?_
  · rw [hhdr]; exact hpre.last_learned_wf
  · rw [hhdr]; exact hm

private theorem deduceCut_shrink {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat}
    {h : FullHdr} {vs : ArrVals} (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hiu : idx_u < cut) :
    DeduceCutCoreInvW F0 F_cur idx_u h vs :=
  { toDeduceOtfsCoreInvW := hw.toDeduceOtfsCoreInvW
    cut_le := Nat.le_of_lt (Nat.lt_of_lt_of_le hiu hw.cut_le)
    reason_inv_cut := fun idx hlt => hw.reason_inv_cut idx (Nat.lt_trans hlt hiu)
    reason_lit_mem_cut := fun idx hlt => hw.reason_lit_mem_cut idx (Nat.lt_trans hlt hiu) }

public theorem plain_no_bin_otfs_sound (Γ : Env) :
    ∀ xs m Q X, Spec.Deduce.binaryOtfsSpec xs m Q X →
      Func.wp Γ kissat_plain_no_bin_otfs_body xs m Q X := by
  rintro ⟨hp, cref, uip, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, cut, idx_u, h, vs, R, hok, hw, _, _, _, hiu, _, _, _, _, hm, hQ⟩
  unfold Func.wp kissat_plain_no_bin_otfs_body
  rw [wp_ret]
  have hvs :
      { vs with
        flags := vs.flags, arena := vs.arena, watch_vec := vs.watch_vec,
        watch_stk := vs.watch_stk, wsort := vs.wsort, glue_used := vs.glue_used } = vs := by
    cases vs; rfl
  refine hQ false h vs.flags vs.arena vs.watch_vec vs.watch_stk vs.wsort vs.glue_used m
    ⟨DeduceHdrFrame.refl h, rfl, rfl, rfl, rfl, rfl⟩
    (by rw [hvs]; exact hok)
    (by rw [hvs]; exact deduceCut_shrink hw hiu)
    rfl rfl
    (by rw [hvs]; exact id)
    (fun _ _ _ => rfl)
    (fun h => Bool.noConfusion h)
    (by rw [hvs]; exact hm)

public theorem plain_no_large_otfs_sound (Γ : Env) :
    ∀ xs m Q X, Spec.Deduce.largeOtfsSpec xs m Q X →
      Func.wp Γ kissat_plain_no_large_otfs_body xs m Q X := by
  rintro ⟨hp, cref, uip, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, cut, idx_u, h, vs, R, hok, hw, hsp0, _, _, _, hiu, _, _, _, _, hm, hQ⟩
  unfold Func.wp kissat_plain_no_large_otfs_body
  rw [wp_ret]
  have hvs :
      { vs with
        flags := vs.flags, arena := vs.arena, watch_vec := vs.watch_vec,
        watch_stk := vs.watch_stk, wsort := vs.wsort, glue_used := vs.glue_used } = vs := by
    cases vs; rfl
  refine hQ false h vs.flags vs.arena vs.watch_vec vs.watch_stk vs.wsort vs.glue_used m
    ⟨⟨DeduceHdrFrame.refl h, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by rw [hvs]; exact hok)
    (by rw [hvs]; exact deduceCut_shrink hw hiu)
    rfl rfl
    (by rw [hvs]; exact hsp0)
    (fun _ _ _ => rfl)
    (fun h => Bool.noConfusion h)
    (by rw [hvs]; exact hm)

private theorem m6Geom_wm4Write {hp : BitVec 64} {ext : List (BitVec 64)}
    (hm6 : M6Geom hp ext) (v : BitVec 64) : M6Geom hp (wm4Write ext v) := by
  unfold wm4Write
  split
  · exact hm6.set _ _
  · exact hm6

public theorem plain_classify_reduce_sound (Γ : Env)
    (hCls : Γ.Has "kissat_classify" Proofs.Reduce.classifySpec)
    (hGet : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hSet : Γ.Has "kissat_set_watermark4" setWatermark4Spec) :
    ∀ xs m Q X, Proofs.Reduce.classifySpec xs m Q X →
      Func.wp Γ kissat_plain_classify_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  unfold Func.wp kissat_plain_classify_body
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply hCls
  refine ⟨h, ext, R, hm6, hm, fun ext1 m1 hm61 hm1 => ?_⟩
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply hGet
  refine ⟨ext1, Eq (h.At hp) ⋆ R, hm61, by fperm hm1, fun r _ hm2 => ?_⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only [vals, Arg.val]
      apply hSet
      refine ⟨ext1, Eq (h.At hp) ⋆ R, hm61, hm2, fun ext2 m3 hext2 hm3 => ?_⟩
      dsimp only
      rw [wp_ret]
      subst hext2
      exact hQ _ m3 (m6Geom_wm4Write hm61 _) (by fperm hm3)

public theorem plain_classify_search_le :
    (m6ScalarUpdateSpec []).Le Proofs.Reduce.classifySpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  exact ⟨h, ext, R, hm6, hm, fun ext' m' hm6' hm' => hQ h ext' m' hm6' rfl rfl rfl hm'⟩

public theorem plain_switch_mode_sound (Γ : Env)
    (hSw : Γ.Has "kissat_switch_search_mode" (searchM6ScalarSpecWith [] empHdrFrame)) :
    ∀ xs m Q X, (searchM6ScalarSpecWith [] empHdrFrame) xs m Q X →
      Func.wp Γ kissat_plain_switch_mode_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  have hm_pre := hm
  unfold SearchMem at hm
  unfold Func.wp kissat_plain_switch_mode_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ h ext vs m hm6 rfl rfl rfl hl hsp hm_pre
    · ftactic =>
        clear hm
        refine wp_call_of_spec _ _ ?_
        dsimp only [vals, Arg.val]
        apply hSw
        refine ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm_pre,
          fun h1 ext1 vs1 m1 hm61 hv1 hf1 ho1 hl1 hsp1 hm1 => ?_⟩
        unfold SearchMem at hm1
        sym =>
          fsteps_nogrp
          ftactic =>
            let h2 := ((h1.set_switched 0#64).set_mode_count 0#64).set_mode_tick_lim
              0xFFFFFFFFFFFFFFFF#64
            have hv2 : searchView h2 = searchView h1 := rfl
            have hce2 : h1.CfgEq h2 := rfl
            have hl2 := arrLensOk_of_cfgEq hce2 hl1
            have hsp2 := searchSparseInv_of_view hv2 hsp1
            refine hQ h2 ext1 vs1 _ hm61 (hv2.trans hv1) hf1 ho1 hl2 hsp2 ?_
            unfold empHdrFrame at *
            rw [← ArrSet.congr_hdr hce2, swpSchedRegion_cfgEq hce2]
            framecalc

public theorem plain_reorder_sound (Γ : Env) :
    ∀ xs m Q X, Proofs.Search.reorderSpec xs m Q X →
      Func.wp Γ kissat_plain_reorder_body xs m Q X := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold Func.wp kissat_plain_reorder_body
  rw [wp_ret]
  exact hQ 1#64 h ext vs m hm6 rfl hb hl hsp rfl rfl hm

public theorem plain_rephase_sound (Γ : Env) :
    ∀ xs m Q X, Proofs.Search.rephaseSpec xs m Q X →
      Func.wp Γ kissat_plain_rephase_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold Func.wp kissat_plain_rephase_body
  rw [wp_ret]
  exact hQ h ext vs m hm6 rfl hb hl hsp (Nat.le_refl _) (Nat.le_refl _) hm

public theorem plain_restart_sound (Γ : Env)
    (hBack : Γ.Has "kissat_backtrack" Proofs.Search.backtrackSpec) :
    ∀ xs m Q X, Proofs.Search.restartSpec xs m Q X →
      Func.wp Γ kissat_plain_restart_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  unfold Func.wp kissat_plain_restart_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let h1 := h.set_restarts (h.restarts + 1#64)
      have hv1 : searchView h1 = searchView h := rfl
      have hb1 := searchHdrBounds_of_view hv1 hb
      have hce1 : h.CfgEq h1 := rfl
      have hl1 := arrLensOk_of_cfgEq hce1 hl
      have hsp1 := searchSparseInv_of_view hv1 hsp
      have hl_prep := arrLensOk_subset preprocessArrs_subset_searchArrs hl1
      rw [searchArrs_carve_preprocess] at hm
      refine wp_call_of_spec _ _ ?_
      dsimp only [vals, Arg.val]
      apply hBack
      refine ⟨F0, h1, ext, vs, ArrSet h1 (searchArrs.filter (· ∉ preprocessArrs)) vs ⋆ R,
        Nat.zero_le _, hm6, hb1, hl_prep, hsp1, ?_,
        fun h2 ext2 vs2 m2 hm62 hce2 hb2 hl2 hsp2 hcl2 hfl2 _ _ hm2 => ?_⟩
      · unfold SearchPrepMem
        rw [← ArrSet.congr_hdr hce1, ← ArrSet.congr_hdr hce1, swpSchedRegion_cfgEq hce1]
        framecalc
      dsimp only
      rw [wp_ret]
      let vs'' : ArrVals := ArrVals.ofFn fun a => if a ∈ preprocessArrs then vs2 a else vs a
      have heq_sub : ∀ a ∈ preprocessArrs, vs'' a = vs2 a := fun _ ha => arrVals_merge_eq_left ha
      have heq_out : ∀ a ∉ preprocessArrs, vs'' a = vs a := fun _ ha => arrVals_merge_eq_right ha
      have hset_in : ArrSet h2 preprocessArrs vs2 = ArrSet h2 preprocessArrs vs'' :=
        ArrSet.congr_vals fun a ha => (heq_sub a ha).symm
      have hset_rest : ArrSet h1 (searchArrs.filter (· ∉ preprocessArrs)) vs =
          ArrSet h2 (searchArrs.filter (· ∉ preprocessArrs)) vs'' := by
        rw [ArrSet.congr_hdr hce2]
        exact ArrSet.congr_vals fun a ha => by
          simp only [List.mem_filter, decide_eq_true_eq] at ha
          exact (heq_out a ha.2).symm
      have hm_srch : (SearchMem hp h2 ext2 vs'' ⋆ R) m2 := by
        unfold SearchMem
        rw [← ArrSet.merge preprocessArrs preprocessArrs_subset_searchArrs searchArrs_nodup
          preprocessArrs_nodup, ← hset_in, ← hset_rest]
        unfold SearchPrepMem at hm2
        fperm hm2
      have hl'' : ArrLensOk h2 searchArrs vs'' :=
        arrLensOk_compat_merge (.of_cfgEq hce2)
          (fun a ha => by rw [heq_sub a ha]; exact hl2 a ha) hl1 heq_out
      have hsp'' : SearchSparseInv F0 h2 vs'' :=
        searchSparseInv_congr_lucky (fun a ha => heq_sub a (by revert a ha; decide))
          (heq_sub .glue_used (by decide)) hsp2
      have hcl_le : h2.cur_level.toNat ≤ h.cur_level.toNat := by
        rw [hcl2]; exact Nat.min_le_left _ _
      exact hQ h2 ext2 vs'' m2 hm62 hce2 hb2 hl'' hsp'' hfl2 hcl_le hm_srch

public theorem plain_simplify_sound (Γ : Env)
    (hBack : Γ.Has "kissat_backtrack" Proofs.Search.backtrackSpec) :
    ∀ xs m Q X, Spec.Search.simplifySpec xs m Q X →
      Func.wp Γ kissat_plain_simplify_body xs m Q X := by
  rintro ⟨hp, dp, de, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hm0, hQ⟩
  have mk1 : ∀ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (m' : Mem 64),
      M6Geom hp ext → h0.CfgEq h → SearchHdrBounds h → ArrLensOk h preprocessArrs vs →
      SearchSparseInv F0 h vs → h.fuel = h0.fuel → (dp = true → h.cur_level = 0#64) →
      (SearchPrepMem hp h ext vs ⋆ R) m' → Q (1#64, ()) m' := by
    intro h ext vs m' hm6 hce hb hl hsp hfl hdp hm'
    exact hQ 1#64 h ext vs m' hm6 (.of_cfgEq hce) hb hl (.inr (.inl rfl))
      (Nat.le_of_eq (congrArg BitVec.toNat hfl)) (fun x => absurd x (by decide))
      (fun _ => ⟨hsp, hdp⟩) hm'
  unfold Func.wp kissat_plain_simplify_body
  refine wp_join0 (fun m1 => ∃ h1 ext1 vs1,
      M6Geom hp ext1 ∧ h0.CfgEq h1 ∧ SearchHdrBounds h1 ∧ ArrLensOk h1 preprocessArrs vs1 ∧
      SearchSparseInv F0 h1 vs1 ∧ h1.fuel = h0.fuel ∧ (dp = true → h1.cur_level = 0#64) ∧
      (SearchPrepMem hp h1 ext1 vs1 ⋆ R) m1) ?_ ?_
  · intro _ m1 ⟨h1, ext1, vs1, hm61, hce1, hb1, hl1, hsp1, hfl1, hdp1, hm1⟩
    change wp Γ Q X (Expr.ret (Arg.imm 1, ())) m1
    rw [wp_ret]
    exact mk1 h1 ext1 vs1 m1 hm61 hce1 hb1 hl1 hsp1 hfl1 hdp1 hm1
  · intro J hJ
    have hm_raw := hm0
    unfold SearchPrepMem at hm_raw
    cases dp
    · sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨h0, ext0, vs0, hm60, rfl, hb0, hl0, hsp0, rfl,
            (fun x => Bool.noConfusion x), hm0⟩
    · sym =>
        fsteps_nogrp
        · ftactic =>
            clear hm_raw
            refine wp_call_of_spec _ _ ?_
            dsimp only [vals, Arg.val]
            apply hBack
            refine ⟨F0, h0, ext0, vs0, R, Nat.zero_le _, hm60, hb0, hl0, hsp0, hm0,
              fun h1 ext1 vs1 m1 hm61 hce1 hb1 hl1 hsp1 hcl1 hfl1 _ _ hm1 => ?_⟩
            dsimp only
            rw [wp_jump]
            have hcl0 : h1.cur_level = 0#64 := by
              apply BitVec.eq_of_toNat_eq
              simpa using hcl1
            exact hJ _ ⟨h1, ext1, vs1, hm61, hce1, hb1, hl1, hsp1, hfl1, (fun _ => hcl0), hm1⟩
        · ftactic =>
            have hcl0 : h0.cur_level = 0#64 := by
              have hnot : ¬ (0#64 < h0.cur_level) := by assumption
              bv_omega
            exact ⟨h0, ext0, vs0, hm60, rfl, hb0, hl0, hsp0, rfl, (fun _ => hcl0), hm0⟩

public theorem plain_preprocess_sound (Γ : Env)
    (hSetCfg : Γ.Has "kissat_set_configuration" setConfigurationSpec)
    (hFlag : Γ.Has "kissat_config_flag" configFlagSpec)
    (hProp : Γ.Has "kissat_search_propagate" Proofs.Search.searchPropagateSpec) :
    ∀ xs m Q X, Spec.Search.preprocessSpec xs m Q X →
      Func.wp Γ kissat_plain_preprocess_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hcl0, hm0, hQ⟩
  have hm_pre : (SearchPrepMem hp h0 ext0 vs0 ⋆ R) m := hm0
  have mkOut : ∀ (r : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (m' : Mem 64), M6Geom hp ext → h0.CfgEq h → SearchHdrBounds h →
      ArrLensOk h preprocessArrs vs →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) → h.fuel.toNat ≤ h0.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h vs ∧ h.cur_level = 0#64) →
      (r = 10#64 → h.extend_len.toNat ≤ h.extend_cap.toNat) →
      (SearchPrepMem hp h ext vs ⋆ R) m' → Q (r, ()) m' :=
    fun r h ext vs m' hm6 hce hb hl hr hfl h20 h1 h10 hm' =>
      hQ r h ext vs m' hm6 (.of_cfgEq hce) hb hl hr hfl h20 h1 h10 hm'
  unfold Func.wp kissat_plain_preprocess_body
  -- 1. kissat_set_configuration(h, CFG_ID_PLAIN)
  have hm_wm0 : (wmMem false hp h0.switched ext0 ⋆
      (bytes hp ((FullHdr.toBytes h0).take 560) ⋆
       bytes (hp + 568#64) ((FullHdr.toBytes h0).drop 568) ⋆
       (ArrSet h0 preprocessArrs vs0 ⋆ swpSchedRegion h0 ⋆ R))) m := by
    have hpre' : (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
        (ArrSet h0 preprocessArrs vs0 ⋆ swpSchedRegion h0 ⋆ R)) m := by
      unfold SearchPrepMem at hm_pre; fperm hm_pre
    rwa [Proofs.Tiers.hdr_ext_to_wmMem_false] at hpre'
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply hSetCfg
  refine ⟨false, ext0, h0.switched, _, hm60.len, (fun h => Bool.noConfusion h), hm_wm0, ?_⟩
  change ∀ (ext1 : List (BitVec 64)) (m1 : Mem 64), Spec.Config.M6ExtInitOk ext1 → _ → _ → _ →
    cfgWordOfExt ext1 = cfgPlain → _ → _
  intro ext1 m1 hinit1 _ _ _ hword1 hm1_wm
  have hm61 : M6Geom hp ext1 := ⟨hm60.cfg, hinit1.1⟩
  have hm1_full : (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      (ArrSet h0 preprocessArrs vs0 ⋆ swpSchedRegion h0 ⋆ R)) m1 := by
    rwa [← Proofs.Tiers.hdr_ext_to_wmMem_false] at hm1_wm
  -- Branch on `!true` is false; step straight to `kissat_config_flag(h, CFG_STABLE_ONLY)`
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only [vals, Arg.val]
      apply hFlag
      refine ⟨true, ext1, h0.switched, Eq (h0.At hp) ⋆
        (ArrSet h0 preprocessArrs vs0 ⋆ swpSchedRegion h0 ⋆ R),
        hinit1.1, (fun _ => hinit1), ?_, fun ext2 m2 _ heq2 hm2 => ?_⟩
      · rw [Proofs.Tiers.wmMem_true_eq]; fperm hm1_full
      rw [heq2 hinit1] at hm2
      rw [hword1]
      refine wp_jnz_true rfl ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_of_spec _ _ ?_
          dsimp only [vals, Arg.val]
          apply hFlag
          refine ⟨true, ext1, h0.switched, Eq (h0.At hp) ⋆
            (ArrSet h0 preprocessArrs vs0 ⋆ swpSchedRegion h0 ⋆ R),
            hinit1.1, (fun _ => hinit1), hm2, fun ext3 m3 _ heq3 hm3 => ?_⟩
          rw [heq3 hinit1] at hm3
          rw [hword1]
          refine wp_jnz_false rfl ?_
          rw [Proofs.Tiers.wmMem_true_eq] at hm3
          have hm3_prep : (SearchPrepMem hp h0 ext1 vs0 ⋆ R) m3 := by
            unfold SearchPrepMem; fperm hm3
          clear hm3
          have hm3_raw := hm3_prep
          unfold SearchPrepMem at hm3_raw
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact mkOut 0#64 h0 ext1 vs0 m3 hm61 rfl hb0 hl0 (.inl rfl) (Nat.le_refl _)
                  (fun x => absurd x (by decide)) (fun x => absurd x (by decide))
                  (fun x => absurd x (by decide)) hm3_prep
            · ftactic =>
                exact mkOut 0#64 h0 ext1 vs0 m3 hm61 rfl hb0 hl0 (.inl rfl) (Nat.le_refl _)
                  (fun x => absurd x (by decide)) (fun x => absurd x (by decide))
                  (fun x => absurd x (by decide)) hm3_prep
            · ftactic =>
                let h1 := ((((h0.set_chrono_levels 0xFFFFFFFFFFFFFFFF#64).set_mode_confl_lim
                  0#64).set_rephase_limit 0xFFFFFFFFFFFFFFFF#64).set_probe_limit
                  0xFFFFFFFFFFFFFFFF#64).set_elim_limit 0xFFFFFFFFFFFFFFFF#64
                have hv1 : searchView h1 = searchView h0 := rfl
                have hb1 := searchHdrBounds_of_view hv1 hb0
                have hl1 := arrLensOk_of_cfgEq (h := h0) (h' := h1) rfl hl0
                have hsp1 := searchSparseInv_of_view hv1 hsp0
                exact mkOut 20#64 h1 ext1 vs0 _ hm61 rfl hb1 hl1 (.inr (.inr (.inr rfl)))
                  (Nat.le_refl _)
                  (fun _ => searchSparseInv_inconsistent_unsat hsp1 (by assumption))
                  (fun x => absurd x (by decide)) (fun x => absurd x (by decide))
                  (by rw [← ArrSet.congr_hdr (h := h0) (h' := h1) rfl,
                        swpSchedRegion_cfgEq (h := h0) (h' := h1) rfl]; framecalc)
            · ftactic =>
                let h1 := ((((h0.set_chrono_levels 0xFFFFFFFFFFFFFFFF#64).set_mode_confl_lim
                  0#64).set_rephase_limit 0xFFFFFFFFFFFFFFFF#64).set_probe_limit
                  0xFFFFFFFFFFFFFFFF#64).set_elim_limit 0xFFFFFFFFFFFFFFFF#64
                have hv1 : searchView h1 = searchView h0 := rfl
                have hb1 := searchHdrBounds_of_view hv1 hb0
                have hl1 := arrLensOk_of_cfgEq (h := h0) (h' := h1) rfl hl0
                have hsp1 := searchSparseInv_of_view hv1 hsp0
                obtain ⟨F_cur1, hw1⟩ := hsp1
                refine wp_call_of_spec _ _ ?_
                dsimp only [vals, Arg.val]
                apply hProp
                refine ⟨F0, F_cur1, h1, ext1, vs0, R, hm61, hb1, hl1, hw1,
                  (by dsimp only [SearchPrepMem]
                      rw [← ArrSet.congr_hdr (h := h0) (h' := h1) rfl,
                        swpSchedRegion_cfgEq (h := h0) (h' := h1) rfl]
                      framecalc),
                  fun r2 h2 ext2 vs2 m4 hm62 hce2 hb2 hl2 hw2 _ hcl2 hfl2 _ _ _ _ h1_2 _ hm4 => ?_⟩
                have hcl2_0 : h2.cur_level = 0#64 := hcl2.trans hcl0
                have hsp2 : SearchSparseInv F0 h2 vs2 := ⟨F_cur1, hw2⟩
                dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hconfl := (h1_2 (by assumption)).2.2
                      exact mkOut 20#64 h2 ext2 vs2 m4 hm62 hce2 hb2 hl2
                        (.inr (.inr (.inr rfl))) hfl2
                        (fun _ => level0_unsat_of_conflict hw2 hcl2_0 hconfl)
                        (fun x => absurd x (by decide)) (fun x => absurd x (by decide)) hm4
                  · ftactic =>
                      exact mkOut 0#64 h2 ext2 vs2 m4 hm62 hce2 hb2 hl2 (.inl rfl) hfl2
                        (fun x => absurd x (by decide)) (fun x => absurd x (by decide))
                        (fun x => absurd x (by decide)) hm4
                  · ftactic =>
                      exact mkOut 0#64 h2 ext2 vs2 m4 hm62 hce2 hb2 hl2 (.inl rfl) hfl2
                        (fun x => absurd x (by decide)) (fun x => absurd x (by decide))
                        (fun x => absurd x (by decide)) hm4
                  · ftactic =>
                      exact mkOut 10#64 h2 ext2 vs2 m4 hm62 hce2 hb2 hl2
                        (.inr (.inr (.inl rfl))) hfl2
                        (fun x => absurd x (by decide)) (fun x => absurd x (by decide))
                        (fun _ => hw2.extend_len_le) hm4
                  · ftactic =>
                      exact mkOut 1#64 h2 ext2 vs2 m4 hm62 hce2 hb2 hl2
                        (.inr (.inl rfl)) hfl2
                        (fun x => absurd x (by decide)) (fun _ => ⟨hsp2, hcl2_0⟩)
                        (fun x => absurd x (by decide)) hm4

end LeanQbe.T.Examples.Kissat.Proofs.PlainMode
