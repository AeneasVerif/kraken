/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
public import LeanQbe.T.Examples.Kissat.Src.Clause
import LeanQbe.T.Examples.Kissat.Proof.Clause.ShimBase
import LeanQbe.T.Examples.Kissat.Proofs.Clause
import LeanQbe.T.Examples.Kissat.Proof.Clause.Helpers
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts4

/-!
# Stage-2b Legacy Shim for `Kissat.Clause` (`Proof.Clause.Shim`)

Refines `Proof.Clause.Spec` (`fullAddClauseSpec`, `fullAddBinSpec`,
`fullAddUnitSpec`) onto canonical FrameCalc proofs (`Proofs.Clause.*`) and
assembles `cert : SegCert deps Src.Clause.fns specs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proof.Clause.Shim

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. `kissat_new_clause` Legacy Refinement -/

private theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

/-- Legacy refinement for `kissat_new_clause`. -/
public theorem addClause_legacy_le (Γ : Env) (hDeps : Γ.Sat Proof.Clause.Spec.deps) :
    Proof.Clause.Spec.fullAddClauseSpec.Le (Func.wp Γ Src.Clause.kissat_new_clause_body) := by
  rintro ⟨hp, sz, glue, red, ⟨⟩⟩ m Q X
    ⟨fcfg, F0, F_cur, s, R, rfl, hlen, hw, hd0, hsz_le, htmp_c, hm, hQ⟩
  have hAlloc := allocClauseSpec_of_full hlen
    (Proof.Arena.Spec.has_kissat_allocate_clause (deps_sat_arena hDeps))
  have hPush := pushWatchSpec_of_full newClauseArrs_nodup (by decide) watchSortArrs_sub_newClause
    hlen (Proof.Watch.Spec.has_kissat_push_watch (deps_sat_watch hDeps))
  have hPop := popWatchSpec_of_full hlen
    (Proof.Watch.Spec.has_kissat_pop_watch (deps_sat_watch hDeps))
  have hm_c := fullMem_to_clauseFrame newClauseArrs_nodup hm
  obtain ⟨hmv, hac, hwc, _, _, _, _⟩ := hdr_cap_toNat_eqs fcfg s
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs fcfg s hlen
  have hwat_s : Proof.Spec.WatchesInv F_cur s.core := by
    have hm_w := hw.watches
    dsimp only [Proof.Spec.ModeWatchesInv] at hm_w
    rw [ite_eq_left hd0] at hm_w
    exact hm_w
  have hok : NewClauseOk F_cur (toFullHdr fcfg s) (toArrVals s) :=
    ⟨hmv.symm ▸ fcfg.hmaxv, hac.symm ▸ fcfg.harena, hwc.symm ▸ fcfg.hwcap,
     by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
     by rw [hal, hac]; exact hlen.core_ok.arena_len_le,
     by rw [hwl, hwc]; exact hlen.core_ok.wlen_le,
     hd0, arrLensOk_of_legacy hlen (by decide),
     by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw.arena,
     by rw [hcv, hal, hwl]; exact watchesInv_of_legacy hwat_s⟩
  have htmp : NewClauseTmpOk F_cur (toFullHdr fcfg s) (toArrVals s) sz :=
    ⟨by rw [hmv]; exact hsz_le, fun hge2 => by
      obtain ⟨hlts, hnd, hent⟩ := htmp_c hge2
      refine ⟨fun l hl => ?_, hnd, hent⟩
      rw [hcv]; exact hlts l hl⟩
  refine kissat_new_clause_wp_framed Γ (clauseHoleFrame fcfg s newClauseArrs)
    (clauseHoleFrame_cfgEq fcfg s newClauseArrs) fullHdrCoreOk hAlloc hPush hPop
    hok htmp (fullHdrCoreOk_of_legacy hlen)
    (fun _ _ => fullHdrCoreOk_set_arena_len) (fun _ _ _ => fullHdrCoreOk_pushWatchHdr)
    hm_c ?_ ?_ ?_
  · intro hlt _; rw [ite_eq_left hlt] at hQ; exact hQ
  · intro h2 r wlen' wu' nb' vs' m' hpost hm'
    have hlt2 : ¬ sz.toNat < 2 := by omega
    rw [ite_eq_right hlt2, ite_eq_left h2] at hQ
    have hwlen'_lt : wlen'.toNat < 2 ^ 64 := by
      have := hpost.ok.wlen_le
      have := hwc.symm ▸ fcfg.hwcap; unfold dimacsBound at this; omega
    let s' : FullState :=
      { core :=
          { s.core with
            wlen := wlen'.toNat, wusable := wu', num_binary := nb',
            flags := vs'.flags, wvec := vs'.watch_vec, wstk := vs'.watch_stk }
        scratch := { s.scratch with wsort := vs'.wsort } }
    have hs'_hdr : toFullHdr fcfg s' = newClauseBinHdr (toFullHdr fcfg s) wlen' wu' nb' := by
      dsimp only [toFullHdr, newClauseBinHdr, s', FullHdr.set_wlen, FullHdr.set_wusable,
        FullHdr.set_num_binary]
      simp only [bv64_ofNat_toNat]
    have hslen' : s'.LengthsOk fcfg := by
      have ha' := hpost.ok.arr_lens
      have hwc' : (newClauseBinHdr (toFullHdr fcfg s) wlen' wu' nb').wcap.toNat = fcfg.wcap := hwc
      have hmv' : (newClauseBinHdr (toFullHdr fcfg s) wlen' wu' nb').max_vars.toNat =
          fcfg.max_vars := hmv
      refine ⟨⟨hlen.core_ok.vals_len, hlen.core_ok.lit_mark_len, hlen.core_ok.mrk_len,
          (ha' .flags (by decide)).trans (by simp [expectedArrLen, hmv']),
          hlen.core_ok.lvl_len, hlen.core_ok.rsns_len, hlen.core_ok.trl_len,
          hlen.core_ok.trail_pos_len, hlen.core_ok.tmp_len_arr, hlen.core_ok.min_clr_len_arr,
          hlen.core_ok.frame_trail_len, hlen.core_ok.frame_dec_len,
          (ha' .watch_vec (by decide)).trans (by dsimp only [expectedArrLen]; rw [hmv']),
          hlen.core_ok.repr_len, hlen.core_ok.min_stk_len, hlen.core_ok.arena_len_arr,
          (ha' .watch_stk (by decide)).trans (by dsimp only [expectedArrLen]; rw [hwc']),
          hlen.core_ok.cur_vars_ge, hlen.core_ok.cur_vars_le, hlen.core_ok.arena_len_le,
          by rw [← hwc']; exact hpost.ok.wlen_le,
          hlen.core_ok.trail_end_le, hlen.core_ok.propagated_le, hlen.core_ok.tmp_len_le,
          hlen.core_ok.min_clr_len_le⟩, ?_⟩
      rcases hlen.scratch_ok with
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _, a13, a14, a15, a16, a17, a18,
         a19, a20, a21, a22, a23, a24⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
        (ha' .wsort (by decide)).trans (by dsimp only [expectedArrLen]; rw [hmv']),
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩
    have hwat' : Proof.Spec.ModeWatchesInv F_cur s'.core := by
      dsimp only [Proof.Spec.ModeWatchesInv]
      rw [ite_eq_left hd0]
      refine watchesInv_to_legacy ?_
      have hw_d := hpost.ok.watches
      dsimp only [newClauseBinHdr, FullHdr.set_wlen, FullHdr.set_wusable,
        FullHdr.set_num_binary] at hw_d
      rw [hcv, hal, hpost.arena_eq] at hw_d
      exact hw_d
    have hw_bcp : FullBcpInv s'.core :=
      fullWatchExtend_bin_bcpInv hw.bcp_ok hw.watches rfl rfl rfl rfl (fun l hl => by
        obtain ⟨hsz, hpf, hnew⟩ := hpost.watch_ext l (by rw [hcv]; exact hl)
        refine ⟨hsz, hpf, fun j hj1 hj2 => ?_⟩
        obtain ⟨w0, hw0, hmsb, _⟩ := hnew j hj1 hj2
        dsimp only [s', fullWatchOffCore, fullWatchSizeCore, Spec.Dense.watchOff,
          Spec.Dense.watchSize] at hw0 ⊢
        rw [hw0, Option.getD_some]; exact hmsb)
    have hw' : FullWitnessInv fcfg F0 F_cur s'.core :=
      fullWitnessInv_with_watches_meta hw hwat' hw_bcp
    have hm_full : (FullMem fcfg s' ⋆ R) m' := by
      have hout : ∀ a, a ∉ newClauseArrs → (toArrVals s').get a = (toArrVals s).get a := by
        intro a ha
        cases a <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact False.elim (ha (by decide))
      have hsub' : ArrSet (toFullHdr fcfg s') newClauseArrs (toArrVals s') =
          ArrSet (newClauseBinHdr (toFullHdr fcfg s) wlen' wu' nb') newClauseArrs vs' := by
        rw [hs'_hdr]
        apply ArrSet.congr_vals
        intro a ha
        have htmp_e := hpost.tmp_eq
        have har_e := hpost.arena_eq
        cases a <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | exact har_e.symm | exact htmp_e.symm | rfl | exact absurd ha (by decide)
      rw [hs'_hdr] at hsub'
      refine fullMem_of_clauseFrame_state (hp := fcfg.hdr) newClauseArrs_nodup
        (by rw [hs'_hdr]; rfl) hout ?_
      rw [hs'_hdr, hsub']
      exact hm'
    exact hQ r vs'.flags vs'.watch_vec vs'.watch_stk wlen'.toNat wu' nb' vs'.wsort m'
      (by simpa [BitVec.ofNat_toNat] using hpost.ret) hslen' hw' hm_full
  · intro hge3 r alen' wlen' wu' fred' ni' nr' vs' m' hpost hraw hm'
    have hlt2 : ¬ sz.toNat < 2 := by omega
    have hne2 : ¬ sz.toNat = 2 := by omega
    rw [ite_eq_right hlt2, ite_eq_right hne2] at hQ
    let hdr_out := newClauseLargeHdr (toFullHdr fcfg s) alen' wlen' wu' fred' ni' nr'
    have hwlen'_lt : wlen'.toNat < 2 ^ 64 := by
      have := hpost.ok.wlen_le
      have := hwc.symm ▸ fcfg.hwcap; unfold dimacsBound at this; omega
    have halen'_le : alen'.toNat ≤ fcfg.arena_cap := by
      have := hpost.ok.arena_len_le; rw [← hac]; exact this
    let s' : FullState :=
      { core :=
          { s.core with
            arena_len := alen'.toNat, wlen := wlen'.toNat, wusable := wu',
            first_reducible := fred', num_irred := ni', num_redundant := nr',
            wvec := vs'.watch_vec, arena := vs'.arena, wstk := vs'.watch_stk }
        scratch := { s.scratch with wsort := vs'.wsort } }
    have hs'_hdr : toFullHdr fcfg s' = hdr_out := by
      dsimp only [toFullHdr, hdr_out, newClauseLargeHdr, s', FullHdr.set_arena_len,
        FullHdr.set_wlen, FullHdr.set_wusable, FullHdr.set_first_reducible,
        FullHdr.set_num_irred, FullHdr.set_num_redundant]
      simp only [bv64_ofNat_toNat]
    have hslen' : s'.LengthsOk fcfg := by
      have ha' := hpost.ok.arr_lens
      have hmv' : hdr_out.max_vars.toNat = fcfg.max_vars := hmv
      have hac' : hdr_out.arena_cap.toNat = fcfg.arena_cap := hac
      have hwc' : hdr_out.wcap.toNat = fcfg.wcap := hwc
      refine ⟨⟨hlen.core_ok.vals_len, hlen.core_ok.lit_mark_len, hlen.core_ok.mrk_len,
          hlen.core_ok.flags_len,
          hlen.core_ok.lvl_len, hlen.core_ok.rsns_len, hlen.core_ok.trl_len,
          hlen.core_ok.trail_pos_len, hlen.core_ok.tmp_len_arr, hlen.core_ok.min_clr_len_arr,
          hlen.core_ok.frame_trail_len, hlen.core_ok.frame_dec_len,
          (ha' .watch_vec (by decide)).trans (by dsimp only [expectedArrLen]; rw [hmv']),
          hlen.core_ok.repr_len, hlen.core_ok.min_stk_len,
          (ha' .arena (by decide)).trans (by dsimp only [expectedArrLen]; rw [hac']),
          (ha' .watch_stk (by decide)).trans (by dsimp only [expectedArrLen]; rw [hwc']),
          hlen.core_ok.cur_vars_ge, hlen.core_ok.cur_vars_le, halen'_le,
          by rw [← hwc']; exact hpost.ok.wlen_le,
          hlen.core_ok.trail_end_le, hlen.core_ok.propagated_le, hlen.core_ok.tmp_len_le,
          hlen.core_ok.min_clr_len_le⟩, ?_⟩
      rcases hlen.scratch_ok with
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _, a13, a14, a15, a16, a17, a18,
         a19, a20, a21, a22, a23, a24⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
        (ha' .wsort (by decide)).trans (by dsimp only [expectedArrLen]; rw [hmv']),
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩
    have hw_dense : Spec.Dense.WatchesInv F_cur s.core.cur_vars alen'.toNat wlen'.toNat
        vs'.arena vs'.watch_vec vs'.watch_stk := by
      have hw_d := hpost.ok.watches
      dsimp only [hdr_out, newClauseLargeHdr, FullHdr.set_arena_len, FullHdr.set_wlen,
        FullHdr.set_wusable, FullHdr.set_first_reducible, FullHdr.set_num_irred,
        FullHdr.set_num_redundant] at hw_d
      rw [hcv] at hw_d
      exact hw_d
    have hwat' : Proof.Spec.ModeWatchesInv F_cur s'.core := by
      dsimp only [Proof.Spec.ModeWatchesInv]
      rw [ite_eq_left hd0]
      exact watchesInv_to_legacy hw_dense
    have hw' : FullWitnessInv fcfg F0 F_cur s'.core := by
      rcases hpost.ret with rfl | rfl
      · have hal_eq : alen' = (toFullHdr fcfg s).arena_len := hraw.2.1 rfl
        have hal_n : alen'.toNat = s.core.arena_len := by rw [hal_eq, hal]
        let k_rb : FullCoreState :=
          { s.core with arena := vs'.arena, wvec := vs'.watch_vec, wstk := vs'.watch_stk,
                        wlen := wlen'.toNat, wusable := wu' }
        have hwat_rb : Proof.Spec.ModeWatchesInv F_cur k_rb := by
          dsimp only [Proof.Spec.ModeWatchesInv, k_rb]
          rw [ite_eq_left hd0]
          exact watchesInv_to_legacy (by rw [← hal_n]; exact hw_dense)
        have hrel_rb : s.core.dense_mode = 0#64 → ∀ l < 2 * s.core.cur_vars,
            fullWatchSizeCore k_rb l = fullWatchSizeCore s.core l ∧
            ∀ idx < fullWatchSizeCore s.core l,
              vs'.watch_stk[fullWatchOffCore k_rb l + idx]? =
                s.core.wstk[fullWatchOffCore s.core l + idx]? := fun _ l hl => by
          simpa only [k_rb, toArrVals, fullWatchSizeCore, fullWatchOffCore, Spec.Dense.watchSize,
            Spec.Dense.watchOff] using hpost.on_fail_watches rfl l (by rw [hcv]; exact hl)
        have hrb := rollback_preserves_fullWitness hw
          (by rw [hlen.core_ok.arena_len_arr]; exact hlen.core_ok.arena_len_le)
          (by rw [hslen'.core_ok.arena_len_arr]; exact hlen.core_ok.arena_len_le)
          (fun i hi => hraw.1 i (by rw [hal]; exact hi)) hwat_rb hrel_rb
        have hmeta := fullWitnessInv_with_watches_meta hrb
          (flags' := s.core.flags) (wvec' := vs'.watch_vec) (wstk' := vs'.watch_stk)
          (wlen' := wlen'.toNat) (wusable' := wu') (fred' := fred') (ni' := ni') (nr' := nr')
          (nb' := s.core.num_binary) (oom' := s.core.oom) (by
            dsimp only [Proof.Spec.ModeWatchesInv, k_rb]
            rw [ite_eq_left hd0]
            exact watchesInv_to_legacy (by rw [← hal_n]; exact hw_dense))
          ⟨hrb.bcp_ok.srch_ok, hrb.bcp_ok.watch_ok⟩
        have hs'_eq_rb :
            { k_rb with
              flags := s.core.flags, wvec := vs'.watch_vec, wstk := vs'.watch_stk,
              wlen := wlen'.toNat, wusable := wu', first_reducible := fred',
              num_irred := ni', num_redundant := nr',
              num_binary := s.core.num_binary, oom := s.core.oom } = s'.core := by
          dsimp only [k_rb, s']; rw [hal_n]
        rwa [← hs'_eq_rb]
      · obtain ⟨hcap_ok, hbit1, hbit2, hsz_get, hcpy⟩ := hraw.2.2 rfl
        obtain ⟨hlts, hnd, hent⟩ := htmp_c (by omega)
        have har_len' : vs'.arena.length = fcfg.arena_cap := hslen'.core_ok.arena_len_arr
        have hpre' : ∀ i < s.core.arena_len, vs'.arena[i]? = s.core.arena[i]? :=
          fun i hi => hraw.1 i (by rw [hal]; exact hi)
        have hok_on := hpost.on_ok rfl
        have hal'_n : alen'.toNat = s.core.arena_len + 3 + sz.toNat := by
          have := hok_on.1
          dsimp only [hdr_out, newClauseLargeHdr, FullHdr.set_arena_len, FullHdr.set_wlen,
            FullHdr.set_wusable, FullHdr.set_first_reducible, FullHdr.set_num_irred,
            FullHdr.set_num_redundant] at this
          rw [hal] at this
          exact this
        have hadd := addArenaClause_preserves_fullWitness hlen hw hge3 hsz_le har_len'
          (by rw [← hal, ← hac]; exact hcap_ok) hlts hnd hent hpre'
          (by rw [← hal]; exact hbit1) (by rw [← hal]; exact hbit2)
          (by rw [← hal]; exact hpost.on_ok_srch rfl)
          (by rw [← hal]; exact hsz_get) (fun i hi => by rw [← hal]; exact hcpy i hi)
        have hw_mid := hadd.1
        have htmp_len : sz.toNat ≤ s.core.tmp.length := by
          rw [hlen.core_ok.tmp_len_arr]; exact hsz_le
        let lit_a := s.core.tmp[0]?.getD 0#32
        let lit_b := s.core.tmp[1]?.getD 0#32
        let c32 := BitVec.setWidth 32 (toFullHdr fcfg s).arena_len
        have ha_mem : lit_a.toNat ∈ (s.core.tmp.take sz.toNat).map BitVec.toNat := by
          refine List.mem_map.mpr ⟨lit_a, List.mem_take_iff_getElem.mpr ⟨0, by omega, ?_⟩, rfl⟩
          dsimp only [lit_a]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hb_mem : lit_b.toNat ∈ (s.core.tmp.take sz.toNat).map BitVec.toNat := by
          refine List.mem_map.mpr ⟨lit_b, List.mem_take_iff_getElem.mpr ⟨1, by omega, ?_⟩, rfl⟩
          dsimp only [lit_b]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have ha_lt : lit_a.toNat < 2 * s.core.cur_vars := hlts _ ha_mem
        have hb_lt : lit_b.toNat < 2 * s.core.cur_vars := hlts _ hb_mem
        have hne_ab : lit_a.toNat ≠ lit_b.toNat := by
          rcases htl_eq : s.core.tmp with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
          · simp [htl_eq] at htmp_len; omega
          · simp [htl_eq] at htmp_len; omega
          · have htk : List.take sz.toNat (x0 :: x1 :: xs) =
                x0 :: x1 :: List.take (sz.toNat - 2) xs := by
              cases hsz_m : sz.toNat with
              | zero => omega
              | succ s1 => cases s1 with | zero => omega | succ s2 => simp
            rw [htl_eq, htk, List.map_cons, List.map_cons, List.nodup_cons] at hnd
            dsimp only [lit_a, lit_b]
            simp only [htl_eq, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            intro heq; apply hnd.1; simp only [List.mem_cons, List.mem_map]
            left; exact congrArg (· / 2) heq
        have hc32_eq : c32.toNat = s.core.arena_len := by
          have := hlen.core_ok.arena_len_le
          have := fcfg.harena; unfold dimacsBound at this
          dsimp only [c32]; rw [BitVec.toNat_setWidth, hal, Nat.mod_eq_of_lt (by omega)]
        have hc_not_old : ∀ l < 2 * s.core.cur_vars,
            c32.toNat ∉ (watchLargePairs s.core.wstk (fullWatchOffCore s.core l)
              (fullWatchSizeCore s.core l)).map (·.2.toNat) := by
          intro l hl; rw [List.mem_map]; rintro ⟨pr, hp, heq⟩
          have h0 := (hw.bcp_ok.watch_ok hd0 l hl).2 pr hp
          have h1 := (hw.arena.refs_wf pr.2.toNat h0.2.1).1
          rw [hc32_eq] at heq; omega
        have hslot0 : (s'.core.arena[c32.toNat + 3]?.getD 0#32).toNat = lit_a.toNat := by
          have h0 := hcpy 0 (by omega)
          rw [hal, Nat.add_zero] at h0
          dsimp only [s']; rw [hc32_eq, h0]; rfl
        have hslot1 : (s'.core.arena[c32.toNat + 4]?.getD 0#32).toNat = lit_b.toNat := by
          have h1 := hcpy 1 (by omega)
          rw [hal] at h1
          dsimp only [s']; rw [hc32_eq, show s.core.arena_len + 4 = s.core.arena_len + 3 + 1 by
            omega, h1]; rfl
        have hw_on := hpost.on_ok_watches rfl
        have hs'_core :
            { (addArenaState s vs'.arena sz.toNat).core with
              flags := s.core.flags, wvec := vs'.watch_vec, wstk := vs'.watch_stk,
              wlen := wlen'.toNat, wusable := wu', first_reducible := fred',
              num_irred := ni', num_redundant := nr',
              num_binary := s.core.num_binary, oom := s.core.oom } = s'.core := by
          dsimp only [s', addArenaState]; rw [hal'_n]
        have hbcp_ok := fullPushLarge2_bcpInv hw_mid.bcp_ok hw_mid.watches
          (k' := s'.core) (hcv := rfl) (hdm := rfl)
          (har := by dsimp [s', addArenaState]) (hal := hal'_n)
          ha_lt hb_lt hne_ab
          (by rw [hc32_eq]; change s.core.arena_len ∈ fullArenaClauseRefsCore s'.core
              rw [← hs'_core]
              change s.core.arena_len ∈ fullArenaClauseRefs (addArenaState s vs'.arena sz.toNat)
              rw [hadd.2.1]; simp)
          (fun _ => hc_not_old lit_a.toNat ha_lt) (fun _ => hc_not_old lit_b.toNat hb_lt)
          hslot0 hslot1 (bv32_large_msb_zero _) (bv32_large_msb_zero _)
          (by have := lit_lt_0x7FFFFFFF hlen.core_ok.cur_vars_le hb_lt
              rw [FullBvaFwdTactics.bv32_and_mask_eq (by omega)]; exact hb_lt)
          (by have := lit_lt_0x7FFFFFFF hlen.core_ok.cur_vars_le ha_lt
              rw [FullBvaFwdTactics.bv32_and_mask_eq (by omega)]; exact ha_lt)
          hw_on.1 hw_on.2.1 hw_on.2.2.1 hw_on.2.2.2.1
          hw_on.2.2.2.2.1 hw_on.2.2.2.2.2.1 hw_on.2.2.2.2.2.2.1 hw_on.2.2.2.2.2.2.2.1
          (fun l hl hla hlb => hw_on.2.2.2.2.2.2.2.2 l (by rw [hcv]; exact hl) hla hlb)
        exact hs'_core ▸ fullWitnessInv_with_watches_meta hw_mid
          (flags' := s.core.flags) (wvec' := vs'.watch_vec) (wstk' := vs'.watch_stk)
          (wlen' := wlen'.toNat) (wusable' := wu') (fred' := fred') (ni' := ni') (nr' := nr')
          (nb' := s.core.num_binary) (oom' := s.core.oom) (by rw [hs'_core]; exact hwat')
          (by rw [hs'_core]; exact hbcp_ok)
    have hm_full : (FullMem fcfg s' ⋆ R) m' := by
      have hout : ∀ a, a ∉ newClauseArrs → (toArrVals s').get a = (toArrVals s).get a := by
        intro a ha
        cases a <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact False.elim (ha (by decide))
      have hsub' : ArrSet hdr_out newClauseArrs (toArrVals s') =
          ArrSet hdr_out newClauseArrs vs' := by
        apply ArrSet.congr_vals
        intro a ha
        have htmp_e := hpost.tmp_eq
        have hflg_e := hpost.flags_eq
        cases a <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | exact hflg_e.symm | exact htmp_e.symm | rfl | exact absurd ha (by decide)
      refine fullMem_of_clauseFrame_state (hp := fcfg.hdr) newClauseArrs_nodup
        (by rw [hs'_hdr]; rfl) hout ?_
      rw [hs'_hdr, hsub']
      exact hm'
    have hrefs_pres : ∀ ref, ref ∈ fullArenaClauseRefs s → ref ∈ fullArenaClauseRefs s' := by
      intro ref href
      have href' : ref ∈ Spec.Dense.arenaClauseRefs (toArrVals s).arena
          (toFullHdr fcfg s).arena_len.toNat := by
        rw [hal]; change ref ∈ Spec.Dense.arenaClauseRefs s.core.arena s.core.arena_len
        rwa [arenaClauseRefs_eq_legacy]
      have h2 := (hpost.old_refs ref href').1
      dsimp only [hdr_out, newClauseLargeHdr, FullHdr.set_arena_len, FullHdr.set_wlen,
        FullHdr.set_wusable, FullHdr.set_first_reducible, FullHdr.set_num_irred,
        FullHdr.set_num_redundant] at h2
      change ref ∈ fullArenaClauseRefsCore s'.core
      rw [← arenaClauseRefs_eq_legacy]
      exact h2
    have hnodup_pres : FullArenaVarsNodup s → FullArenaVarsNodup s' := fun hnd_s => by
      have hnd1 := arenaVarsNodup_of_legacy hnd_s
      rw [← hal] at hnd1
      have hnd2 := hpost.nodup_pres hnd1
      dsimp only [hdr_out, newClauseLargeHdr, FullHdr.set_arena_len, FullHdr.set_wlen,
        FullHdr.set_wusable, FullHdr.set_first_reducible, FullHdr.set_num_irred,
        FullHdr.set_num_redundant] at hnd2
      exact arenaVarsNodup_to_legacy hnd2
    have hon_ok : r = BitVec.ofNat 64 s.core.arena_len →
        alen'.toNat = s.core.arena_len + 3 + sz.toNat ∧
          s.core.arena_len ∈ fullArenaClauseRefs s' ∧
          fullArenaClauseGarb s' s.core.arena_len = false ∧
          fullArenaClauseLits s' s.core.arena_len =
            List.map BitVec.toNat (List.take sz.toNat s.core.tmp) := fun hr => by
      have hr' : r = (toFullHdr fcfg s).arena_len := by
        rw [← hal, BitVec.ofNat_toNat] at hr; exact hr
      obtain ⟨h1, h2, h3, h4⟩ := hpost.on_ok hr'
      dsimp only [hdr_out, newClauseLargeHdr, FullHdr.set_arena_len, FullHdr.set_wlen,
        FullHdr.set_wusable, FullHdr.set_first_reducible, FullHdr.set_num_irred,
        FullHdr.set_num_redundant] at h1 h2
      rw [hal] at h1 h2
      rw [hal] at h3 h4
      refine ⟨h1, ?_, h3, h4⟩
      change s.core.arena_len ∈ fullArenaClauseRefsCore s'.core
      rw [← arenaClauseRefs_eq_legacy]
      exact h2
    exact hQ r vs'.arena alen'.toNat vs'.watch_vec vs'.watch_stk wlen'.toNat wu'
      fred' ni' nr' vs'.wsort m'
      (by
        have hret := hpost.ret
        rwa [show (toFullHdr fcfg s).arena_len = BitVec.ofNat 64 s.core.arena_len from rfl]
          at hret)
      hslen' hw' hrefs_pres hnodup_pres hon_ok hm_full

/-! ## 2. `kissat_new_binary_clause_impl` & `kissat_new_binary_clause` -/

private theorem modeWatchesInv_push_bin {fcfg : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} {h_in : FullHdr} {wlen' wu' : BitVec 64}
    {wvec' wstk' wsort' : List (BitVec 32)} {lit other : BitVec 32} {ok : Bool}
    (hcur_le : k.cur_vars ≤ fcfg.max_vars)
    (hcv_eq : h_in.cur_vars.toNat = k.cur_vars)
    (hmw : Proof.Spec.ModeWatchesInv F_cur k)
    (hlt_o : other.toNat < 2 * k.cur_vars)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, other.toNat]))
    (hpost : PushWatchPost h_in k.wvec k.wstk lit
      ((other &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 ok wlen' wvec' wstk' wsort')
    (flags' : List (BitVec 32) := k.flags) (nb' : BitVec 64 := k.num_binary)
    (oom' : BitVec 64 := k.oom) :
    Proof.Spec.ModeWatchesInv F_cur
      { k with
        flags := flags', wlen := wlen'.toNat, wusable := wu', wvec := wvec',
        wstk := wstk', num_binary := nb', oom := oom' } := by
  let k' : FullCoreState :=
    { k with
      flags := flags', wlen := wlen'.toNat, wusable := wu', wvec := wvec',
      wstk := wstk', num_binary := nb', oom := oom' }
  have hlay' : Proof.Spec.WatchStackLayout k' := by
    refine watchStackLayout_to_legacy ?_
    simpa only [k', hcv_eq] using hpost.2.2.2.2.1
  have ho_31 : other.toNat < 0x7FFFFFFF := lit_lt_0x7FFFFFFF hcur_le hlt_o
  have ho_mask : (other &&& 0x7FFFFFFF#32) = other :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 by decide]
      exact (Nat.and_two_pow_sub_one_eq_mod other.toNat 31).trans
        (Nat.mod_eq_of_lt (by omega)))
  have ho_unmask : (((other &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat =
      other.toNat := by
    rw [Proof.Clause.bv32_tag_bin_unmask, ho_mask]
  have hcnt1 : (1#32 : BitVec 32).toNat = 1 := rfl
  refine fullWatchPush_preserves_modeWatchesInv (k' := k') (lit := lit)
    (w0 := (other &&& 0x7FFFFFFF#32) ||| 0x80000000#32) (w1 := 0#32) (cnt := 1#32)
    (ok := ok) hmw hlay' rfl rfl (fun _ hr => hr) ?_ (fun h2 => absurd h2 (by decide))
    ?_ ?_ ?_
  · intro _
    refine ⟨Proof.Clause.bv32_tag_bin_msb_ne other,
      Proof.Clause.bv32_tag_bin_ne_sent ho_31, ?_, ?_⟩
    · rw [ho_unmask]; exact hlt_o
    · rw [ho_unmask]; exact hent
  · intro l hl hne
    have hl' : l < 2 * h_in.cur_vars.toNat := by rw [hcv_eq]; exact hl
    simpa only [k', Proof.Spec.fullWatchSizeCore, Proof.Spec.fullWatchOffCore,
      Spec.Dense.watchSize, Spec.Dense.watchOff] using hpost.2.2.2.2.2.1 l hl' hne
  · intro hok
    have h1 := hpost.2.2.2.2.2.2.1 hok
    refine ⟨by rw [← hcv_eq]; exact h1.1, Or.inl hcnt1, ?_, ?_, ?_, fun hc => absurd hc (by decide)⟩
    · simpa only [k', Proof.Spec.fullWatchSizeCore, Spec.Dense.watchSize, hcnt1] using h1.2.2.1
    · intro idx hidx
      simpa only [k', Proof.Spec.fullWatchOffCore, Proof.Spec.fullWatchSizeCore,
        Spec.Dense.watchOff, Spec.Dense.watchSize] using h1.2.2.2.1 idx hidx
    · simpa only [k', Proof.Spec.fullWatchOffCore, Proof.Spec.fullWatchSizeCore,
        Spec.Dense.watchOff, Spec.Dense.watchSize] using h1.2.2.2.2.1
  · intro hok hl
    have hl' : lit.toNat < 2 * h_in.cur_vars.toNat := by rw [hcv_eq]; exact hl
    have h1 := hpost.2.2.2.2.2.2.2 hok hl'
    exact ⟨by simpa only [k', Proof.Spec.fullWatchSizeCore, Spec.Dense.watchSize] using h1.1,
      fun idx hidx => by
        simpa only [k', Proof.Spec.fullWatchOffCore, Proof.Spec.fullWatchSizeCore,
          Spec.Dense.watchOff, Spec.Dense.watchSize] using h1.2 idx hidx⟩

private theorem lengthsOk_of_oom {fcfg : FullCfg} {s : FullState} {oom0 : BitVec 64}
    (hlen : s.LengthsOk fcfg) :
    ({ s with core := { s.core with oom := oom0 } } : FullState).LengthsOk fcfg :=
  ⟨{ hlen.core_ok with cur_vars_ge := hlen.core_ok.cur_vars_ge }, hlen.scratch_ok⟩

private theorem clauseTrailOk_of_fullWitness_oom {fcfg : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} {oom0 : BitVec 64}
    (hw : FullWitnessInv fcfg F0 F_cur { s.core with oom := oom0 })
    (hlen : s.LengthsOk fcfg) :
    ClauseTrailOk F0 F_cur (toFullHdr fcfg s) (toArrVals s) := by
  have h := clauseTrailOk_of_fullWitness hw (lengthsOk_of_oom (oom0 := oom0) hlen)
  exact ⟨h.ext_sound, h.inconsistent_sound, h.cur_level_le, h.trail_lits_lt, h.trail_vars_nodup,
    h.vals_domain, h.vals_true_iff, h.vals_false_iff, h.lvl_le, h.dec_earliest, h.levels_inhabited,
    h.level0_sound, h.trail_pos_inv, h.level0_rsn_none, h.frame_trail_lt, h.frame_trail_mono,
    h.frame_trail_before_lt⟩

/-- Legacy refinement for `kissat_new_binary_clause_impl`. -/
public theorem addBinImpl_legacy_le (Γ : Env) (hDeps : Γ.Sat Proof.Clause.Spec.deps) :
    Proof.Spec.fullAddBinSpec.Le (Func.wp Γ Src.Clause.kissat_new_binary_clause_impl_body) := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X
    ⟨fcfg, F0, F_cur, s, R, rfl, hlen, ⟨oom0, hoom0, hw⟩, hcl0, hent, hm, hQ⟩
  let s_o : FullState := { s with core := { s.core with oom := oom0 } }
  have hHasBin := hasBinSpec_of_full hlen hw
    (Proof.Watch.Spec.has_kissat_has_binary (deps_sat_watch hDeps))
  have hAssign := assignAtLevelSpec_of_full addBinArrs_nodup (by decide)
    assignLvlArrs_sub_addBin hlen
    (Proof.Backtrack.Spec.has_kissat_assign_at_level (deps_sat_backtrack hDeps))
  have hPush := pushWatchSpec_of_full addBinArrs_nodup (by decide)
    watchSortArrs_sub_addBin hlen
    (Proof.Watch.Spec.has_kissat_push_watch (deps_sat_watch hDeps))
  have hm_c := fullMem_to_clauseFrame addBinArrs_nodup hm
  obtain ⟨hmv, _, hwc, _, _, _, _⟩ := hdr_cap_toNat_eqs fcfg s
  obtain ⟨hcv, _, hwl, hte, hpr, _, _⟩ := hdr_cur_toNat_eqs fcfg s hlen
  have hcl_bv : (toFullHdr fcfg s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl0]
  have hwat_s : Proof.Spec.ModeWatchesInv F_cur s.core :=
    hw.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
  have hok : AddBinOk F0 F_cur (toFullHdr fcfg s) (toArrVals s) :=
    ⟨hmv.symm ▸ fcfg.hmaxv, hwc.symm ▸ fcfg.hwcap,
     by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
     by rw [hwl, hwc]; exact hlen.core_ok.wlen_le,
     by rw [hte, hcv]; exact hlen.core_ok.trail_end_le,
     by rw [hpr, hte]; exact hlen.core_ok.propagated_le,
     hcl_bv, arrLensOk_of_legacy hlen (by decide),
     clauseTrailOk_of_fullWitness_oom hw hlen,
     by have hm_w := hwat_s
        dsimp only [Proof.Spec.ModeWatchesInv] at hm_w
        have hl : Proof.Spec.WatchStackLayout s.core := by
          split at hm_w <;> exact hm_w.layout
        rw [hcv, hwl]; exact watchStackLayout_of_legacy hl⟩
  refine kissat_new_binary_clause_impl_wp_framed Γ F0 F_cur
    (clauseHoleFrame fcfg s addBinArrs) (clauseHoleFrame_cfgEq fcfg s addBinArrs)
    (fun h' vs' => h' = toFullHdr fcfg s ∧ vs' = toArrVals s) fullHdrCoreOk
    hHasBin hAssign hPush hok ⟨rfl, rfl⟩
    (fullHdrCoreOk_of_legacy hlen) (fun _ _ _ => fullHdrCoreOk_pushWatchHdr)
    (fun ha hb => by rw [hcv] at ha hb; exact hent ha hb) hm_c
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact hQ 0#64 s.core.vals s.core.flags s.core.lvl s.core.rsns s.core.trl s.core.trail_pos
      s.core.trail_end s.core.unassigned s.core.unflushed s.core.wvec s.core.wstk s.core.wlen
      s.core.wusable s.core.num_binary s.core.oom s.core.inconsistent s.scratch.phases
      s.scratch.wsort m hlen ⟨oom0, hoom0, hw⟩ id (Or.inl rfl)
      (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide)) hm
  · intro _ _ _ _ huns m' hm'
    let s' : FullState := { core := { s.core with inconsistent := 1#64 }, scratch := s.scratch }
    have hs'_hdr : toFullHdr fcfg s' = (toFullHdr fcfg s).set_inconsistent 1#64 := rfl
    have hslen' : s'.LengthsOk fcfg := by
      obtain ⟨hc, hs_ok⟩ := hlen
      refine ⟨?_, hs_ok⟩
      rcases hc with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
        a18, a19, a20, a21, a22, a23, a24, a25⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
        a19, a20, a21, a22, a23, a24, a25⟩
    have hw' : FullWitnessInv fcfg F0 F_cur { s'.core with oom := oom0 } :=
      FullBvaFwdHelpers.fullWitnessInv_set_inconsistent hw huns
    have hm_full : (FullMem fcfg s' ⋆ R) m' := by
      have hout : ∀ x, x ∉ addBinArrs → (toArrVals s').get x = (toArrVals s).get x :=
        fun _ _ => rfl
      refine fullMem_of_clauseFrame_state (hp := fcfg.hdr) addBinArrs_nodup
        (by rw [hs'_hdr]; rfl) hout ?_
      rw [hs'_hdr]
      exact hm'
    exact hQ 20#64 s.core.vals s.core.flags s.core.lvl s.core.rsns s.core.trl s.core.trail_pos
      s.core.trail_end s.core.unassigned s.core.unflushed s.core.wvec s.core.wstk s.core.wlen
      s.core.wusable s.core.num_binary s.core.oom 1#64 s.scratch.phases s.scratch.wsort m'
      hslen' ⟨oom0, hoom0, hw'⟩
      (fun hws => FullBvaFwdHelpers.fullWitnessInv_set_inconsistent hws huns)
      (Or.inr (Or.inr (Or.inr rfl))) (fun _ => ⟨hw.ext_sound.2 huns, by decide⟩)
      (fun hc => absurd hc (by decide)) hm_full
  · intro unit _ hlt_u hz_u hent_u flags' phases' unass' unfl' m' hfl hph hm'
    let v := unit.toNat / 2
    let hdr_out := assignLvlHdr (toFullHdr fcfg s) unass' unfl'
    let vals' := (s.core.vals.set unit.toNat 1#8).set (unit.toNat ^^^ 1) 255#8
    let lvl' := s.core.lvl.set v 0#32
    let rsns' := s.core.rsns.set v 4294967295#32
    let trl' := s.core.trl.set s.core.trail_end unit
    let tp' := s.core.trail_pos.set v (BitVec.ofNat 32 s.core.trail_end)
    let s' : FullState :=
      { core :=
          { s.core with
            unassigned := unass', unflushed := unfl', trail_end := s.core.trail_end + 1,
            vals := vals', flags := flags', lvl := lvl', rsns := rsns', trl := trl',
            trail_pos := tp' }
        scratch := { s.scratch with phases := phases' } }
    have hte_lt : s.core.trail_end < s.core.cur_vars := by
      have htr := clauseTrailOk_trail_end_lt_of_unassigned
        (clauseTrailOk_of_fullWitness_oom hw hlen) hlt_u hz_u
      rwa [hte, hcv] at htr
    have hte1_lt : s.core.trail_end + 1 ≤ fcfg.max_vars := by
      have := hlen.core_ok.cur_vars_le; omega
    have hs'_hdr : toFullHdr fcfg s' = hdr_out := by
      have hte64 : s.core.trail_end + 1 < 2 ^ 64 := by
        have := fcfg.hmaxv; unfold dimacsBound at this; omega
      have hte1_bv : BitVec.ofNat 64 (s.core.trail_end + 1) =
          BitVec.ofNat 64 s.core.trail_end + 1#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [ofNat64_toNat_of_lt hte64, BitVec.toNat_add,
          ofNat64_toNat_of_lt (by omega : s.core.trail_end < 2 ^ 64)]
        have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [h1n, Nat.mod_eq_of_lt hte64]
      dsimp only [toFullHdr, hdr_out, assignLvlHdr, s', FullHdr.set_trail_end,
        FullHdr.set_unassigned, FullHdr.set_unflushed]
      rw [hte1_bv]
    have hslen' : s'.LengthsOk fcfg := by
      rw [hmv] at hfl hph
      refine ⟨⟨by simp [vals', s', hlen.core_ok.vals_len], hlen.core_ok.lit_mark_len,
          hlen.core_ok.mrk_len, hfl, by simp [lvl', s', hlen.core_ok.lvl_len],
          by simp [rsns', s', hlen.core_ok.rsns_len], by simp [trl', s', hlen.core_ok.trl_len],
          by simp [tp', s', hlen.core_ok.trail_pos_len], hlen.core_ok.tmp_len_arr,
          hlen.core_ok.min_clr_len_arr, hlen.core_ok.frame_trail_len, hlen.core_ok.frame_dec_len,
          hlen.core_ok.wvec_len, hlen.core_ok.repr_len, hlen.core_ok.min_stk_len,
          hlen.core_ok.arena_len_arr, hlen.core_ok.wstk_len_arr,
          hlen.core_ok.cur_vars_ge, hlen.core_ok.cur_vars_le, hlen.core_ok.arena_len_le,
          hlen.core_ok.wlen_le, by change s.core.trail_end + 1 ≤ s.core.cur_vars; omega,
          by
            change s.core.propagated ≤ s.core.trail_end + 1
            have := hlen.core_ok.propagated_le; omega,
          hlen.core_ok.tmp_len_le, hlen.core_ok.min_clr_len_le⟩, ?_⟩
      rcases hlen.scratch_ok with
        ⟨a1, _, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
         a19, a20, a21, a22, a23, a24⟩
      exact ⟨a1, hph, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
        a18, a19, a20, a21, a22, a23, a24⟩
    have hw' : FullWitnessInv fcfg F0 F_cur { s'.core with oom := oom0 } :=
      assignLevel0_preserves_fullWitness (lengthsOk_of_oom (oom0 := oom0) hlen) hw hcl0
        (by rw [← hcv]; exact hlt_u) hz_u hent_u flags' unass' unfl'
    have hm_full : (FullMem fcfg s' ⋆ R) m' := by
      have hout : ∀ x, x ∉ addBinArrs → (toArrVals s').get x = (toArrVals s).get x := by
        intro x hx
        cases x <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact absurd (by decide) hx
      have hsub' : ArrSet hdr_out addBinArrs (toArrVals s') =
          ArrSet hdr_out addBinArrs
            { toArrVals s with
              values := vals', flags := flags', level := lvl', reason := rsns',
              trail := trl', trail_pos := tp', phases := phases' } := by
        apply ArrSet.congr_vals
        intro x hx
        cases x <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact absurd hx (by decide)
      refine fullMem_of_clauseFrame_state (hp := fcfg.hdr) addBinArrs_nodup
        (by rw [hs'_hdr]; rfl) hout ?_
      rw [hte] at hm'
      rw [hs'_hdr, hsub']; exact hm'
    exact hQ 1#64 vals' flags' lvl' rsns' trl' tp' (s.core.trail_end + 1) unass' unfl'
      s.core.wvec s.core.wstk s.core.wlen s.core.wusable s.core.num_binary s.core.oom
      s.core.inconsistent phases' s.scratch.wsort m' hslen' ⟨oom0, hoom0, hw'⟩
      (fun hws => assignLevel0_preserves_fullWitness hlen hws hcl0 (by rw [← hcv]; exact hlt_u)
        hz_u hent_u flags' unass' unfl')
      (Or.inr (Or.inl rfl)) (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide))
      hm_full
  · intro hlt_a hlt_b _ _ wlen1 wu1 wvec1 wstk1 wsort1 m' hpost1 hm'
    let hdr_out := (pushWatchHdr (toFullHdr fcfg s) wlen1 wu1).set_oom 1#64
    have hwl1_lt : wlen1.toNat < 2 ^ 64 := by
      have := hpost1.1; have := hwc.symm ▸ fcfg.hwcap; unfold dimacsBound at this; omega
    let s' : FullState :=
      { core :=
          { s.core with
            wlen := wlen1.toNat, wusable := wu1, oom := 1#64,
            wvec := wvec1, wstk := wstk1 }
        scratch := { s.scratch with wsort := wsort1 } }
    have hs'_hdr : toFullHdr fcfg s' = hdr_out := by
      dsimp only [toFullHdr, hdr_out, pushWatchHdr, s', FullHdr.set_wlen, FullHdr.set_wusable,
        FullHdr.set_oom]
      simp only [bv64_ofNat_toNat]
    have hslen' : s'.LengthsOk fcfg := by
      refine ⟨⟨hlen.core_ok.vals_len, hlen.core_ok.lit_mark_len, hlen.core_ok.mrk_len,
          hlen.core_ok.flags_len, hlen.core_ok.lvl_len, hlen.core_ok.rsns_len,
          hlen.core_ok.trl_len, hlen.core_ok.trail_pos_len, hlen.core_ok.tmp_len_arr,
          hlen.core_ok.min_clr_len_arr, hlen.core_ok.frame_trail_len, hlen.core_ok.frame_dec_len,
          hmv ▸ hpost1.2.1, hlen.core_ok.repr_len,
          hlen.core_ok.min_stk_len, hlen.core_ok.arena_len_arr,
          hwc ▸ hpost1.2.2.1,
          hlen.core_ok.cur_vars_ge, hlen.core_ok.cur_vars_le, hlen.core_ok.arena_len_le,
          hwc ▸ hpost1.1,
          hlen.core_ok.trail_end_le, hlen.core_ok.propagated_le, hlen.core_ok.tmp_len_le,
          hlen.core_ok.min_clr_len_le⟩, ?_⟩
      rcases hlen.scratch_ok with
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _, a13, a14, a15, a16, a17, a18,
         a19, a20, a21, a22, a23, a24⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
        hmv ▸ hpost1.2.2.2.1,
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩
    have hwat1 : Proof.Spec.ModeWatchesInv F_cur s'.core :=
      modeWatchesInv_push_bin (wu' := wu1) (oom' := 1#64) hlen.core_ok.cur_vars_le hcv
        hwat_s (by rwa [← hcv]) (by rw [hcv] at hlt_a hlt_b; exact hent hlt_a hlt_b)
        hpost1
    have hp1_f := hpost1.2.2.2.2.2.2.2 rfl hlt_a
    have hbcp1 : FullBcpInv s'.core :=
      (fullWatchPush_bin_bcpInv (w1 := 0#32) (ok := false) hw.bcp_ok hw.watches
        (bv32_tag_bin_msb_ne b)
        (fun l hl hne => by
          simpa only [s', s_o, toArrVals, fullWatchSizeCore, fullWatchOffCore, Spec.Dense.watchSize,
            Spec.Dense.watchOff] using hpost1.2.2.2.2.2.1 l (by rw [hcv]; exact hl) hne)
        (fun hc => absurd hc (by decide))
        (fun _ _ => by
          simpa only [s', s_o, toArrVals, fullWatchSizeCore, fullWatchOffCore, Spec.Dense.watchSize,
            Spec.Dense.watchOff] using hp1_f)
        (fun hc => absurd hc (by decide))).with_eq rfl rfl rfl rfl rfl rfl
    have hw' : FullWitnessInv fcfg F0 F_cur s'.core :=
      fullWitnessInv_with_watches_meta hw hwat1 hbcp1
    have hm_full : (FullMem fcfg s' ⋆ R) m' := by
      have hout : ∀ x, x ∉ addBinArrs → (toArrVals s').get x = (toArrVals s).get x := by
        intro x hx
        cases x <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact absurd (by decide) hx
      have hsub' : ArrSet hdr_out addBinArrs (toArrVals s') =
          ArrSet hdr_out addBinArrs
            { toArrVals s with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 } := by
        apply ArrSet.congr_vals
        intro x hx
        cases x <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact absurd hx (by decide)
      refine fullMem_of_clauseFrame_state (hp := fcfg.hdr) addBinArrs_nodup
        (by rw [hs'_hdr]; rfl) hout ?_
      rw [hs'_hdr, hsub']; exact hm'
    exact hQ 2#64 s.core.vals s.core.flags s.core.lvl s.core.rsns s.core.trl s.core.trail_pos
      s.core.trail_end s.core.unassigned s.core.unflushed wvec1 wstk1 wlen1.toNat wu1
      s.core.num_binary 1#64 s.core.inconsistent s.scratch.phases wsort1 m' hslen'
      ⟨1#64, fun _ => rfl, hw'⟩ (fun _ => hw')
      (Or.inr (Or.inr (Or.inl rfl))) (fun hc => absurd hc (by decide))
      (fun _ => by decide) hm_full
  · intro hlt_a hlt_b _ _ wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2 m'
      hpost1 hpost2 hm'
    let h1 := pushWatchHdr (toFullHdr fcfg s) wlen1 wu1
    let hdr_out := (pushWatchHdr h1 wlen2 wu2).set_oom 1#64
    have hwl2_lt : wlen2.toNat < 2 ^ 64 := by
      have := hpost2.1; have := hwc.symm ▸ fcfg.hwcap; unfold dimacsBound at this; omega
    let s1 : FullState :=
      { core :=
          { s.core with
            wlen := wlen1.toNat, wusable := wu1, wvec := wvec1, wstk := wstk1 }
        scratch := { s.scratch with wsort := wsort1 } }
    let s' : FullState :=
      { core :=
          { s.core with
            wlen := wlen2.toNat, wusable := wu2, oom := 1#64,
            wvec := wvec2, wstk := wstk2 }
        scratch := { s.scratch with wsort := wsort2 } }
    have hs'_hdr : toFullHdr fcfg s' = hdr_out := by
      dsimp only [toFullHdr, hdr_out, h1, pushWatchHdr, s', FullHdr.set_wlen,
        FullHdr.set_wusable, FullHdr.set_oom]
      simp only [bv64_ofNat_toNat]
    have hslen' : s'.LengthsOk fcfg := by
      refine ⟨⟨hlen.core_ok.vals_len, hlen.core_ok.lit_mark_len, hlen.core_ok.mrk_len,
          hlen.core_ok.flags_len, hlen.core_ok.lvl_len, hlen.core_ok.rsns_len,
          hlen.core_ok.trl_len, hlen.core_ok.trail_pos_len, hlen.core_ok.tmp_len_arr,
          hlen.core_ok.min_clr_len_arr, hlen.core_ok.frame_trail_len, hlen.core_ok.frame_dec_len,
          hmv ▸ hpost2.2.1,
          hlen.core_ok.repr_len, hlen.core_ok.min_stk_len, hlen.core_ok.arena_len_arr,
          hwc ▸ hpost2.2.2.1,
          hlen.core_ok.cur_vars_ge, hlen.core_ok.cur_vars_le, hlen.core_ok.arena_len_le,
          hwc ▸ hpost2.1,
          hlen.core_ok.trail_end_le, hlen.core_ok.propagated_le, hlen.core_ok.tmp_len_le,
          hlen.core_ok.min_clr_len_le⟩, ?_⟩
      rcases hlen.scratch_ok with
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _, a13, a14, a15, a16, a17, a18,
         a19, a20, a21, a22, a23, a24⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
        hmv ▸ hpost2.2.2.2.1,
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩
    have hwat1 := modeWatchesInv_push_bin (wu' := wu1) hlen.core_ok.cur_vars_le hcv hwat_s
      (by rwa [← hcv]) (by rw [hcv] at hlt_a hlt_b; exact hent hlt_a hlt_b) hpost1
    have hwat2 : Proof.Spec.ModeWatchesInv F_cur s'.core :=
      modeWatchesInv_push_bin (k := s1.core) (wu' := wu2) (oom' := 1#64)
        hlen.core_ok.cur_vars_le hcv hwat1
        (by rwa [← hcv])
        (entails_swap2 (by rw [hcv] at hlt_a hlt_b; exact hent hlt_a hlt_b)) hpost2
    have hp1_t := hpost1.2.2.2.2.2.2.1 rfl
    have hp2_f := hpost2.2.2.2.2.2.2.2 rfl (by dsimp only [h1, pushWatchHdr]; exact hlt_b)
    have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
    have hbcp1_o : FullBcpInv { s1.core with oom := oom0 } :=
      (fullWatchPush_bin_bcpInv (k := s_o.core) (w1 := 0#32) (ok := true) hw.bcp_ok hw.watches
        (bv32_tag_bin_msb_ne b)
        (fun l hl hne => by
          simpa only [s1, s_o, toArrVals, fullWatchSizeCore, fullWatchOffCore, Spec.Dense.watchSize,
            Spec.Dense.watchOff] using hpost1.2.2.2.2.2.1 l (by rw [hcv]; exact hl) hne)
        (fun _ => ⟨by rw [hcv] at hlt_a; exact hlt_a, Or.inl rfl,
          by simpa only [s1, s_o, toArrVals, fullWatchSizeCore, Spec.Dense.watchSize, h1n] using
            hp1_t.2.2.1,
          fun idx hidx => by
            simpa only [s1, s_o, toArrVals, fullWatchOffCore, fullWatchSizeCore,
              Spec.Dense.watchOff,
              Spec.Dense.watchSize] using hp1_t.2.2.2.1 idx hidx,
          by simpa only [s1, s_o, toArrVals, fullWatchOffCore, fullWatchSizeCore,
            Spec.Dense.watchOff,
              Spec.Dense.watchSize] using hp1_t.2.2.2.2.1,
          fun hc => absurd hc (by decide)⟩)
        (fun hc => absurd hc (by decide)) (fun h => h)).with_eq rfl rfl rfl rfl rfl rfl
    have hbcp2 : FullBcpInv s'.core :=
      (fullWatchPush_bin_bcpInv (w1 := 0#32) (ok := false) hbcp1_o
        (hwat1.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr))
        (bv32_tag_bin_msb_ne a)
        (fun l hl hne => by
          simpa only [s', s1, fullWatchSizeCore, fullWatchOffCore, Spec.Dense.watchSize,
            Spec.Dense.watchOff] using hpost2.2.2.2.2.2.1 l (by
              change l < 2 * (toFullHdr fcfg s).cur_vars.toNat; rw [hcv]; exact hl) hne)
        (fun hc => absurd hc (by decide))
        (fun _ _ => by
          simpa only [s', s1, fullWatchSizeCore, fullWatchOffCore, Spec.Dense.watchSize,
            Spec.Dense.watchOff] using hp2_f)
        (fun hc => absurd hc (by decide))).with_eq rfl rfl rfl rfl rfl rfl
    have hw' : FullWitnessInv fcfg F0 F_cur s'.core :=
      fullWitnessInv_with_watches_meta hw hwat2 hbcp2
    have hm_full : (FullMem fcfg s' ⋆ R) m' := by
      have hout : ∀ x, x ∉ addBinArrs → (toArrVals s').get x = (toArrVals s).get x := by
        intro x hx
        cases x <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact absurd (by decide) hx
      have hsub' : ArrSet hdr_out addBinArrs (toArrVals s') =
          ArrSet hdr_out addBinArrs
            { toArrVals s with watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 } := by
        apply ArrSet.congr_vals
        intro x hx
        cases x <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact absurd hx (by decide)
      refine fullMem_of_clauseFrame_state (hp := fcfg.hdr) addBinArrs_nodup
        (by rw [hs'_hdr]; rfl) hout ?_
      rw [hs'_hdr, hsub']; exact hm'
    exact hQ 2#64 s.core.vals s.core.flags s.core.lvl s.core.rsns s.core.trl s.core.trail_pos
      s.core.trail_end s.core.unassigned s.core.unflushed wvec2 wstk2 wlen2.toNat wu2
      s.core.num_binary 1#64 s.core.inconsistent s.scratch.phases wsort2 m' hslen'
      ⟨1#64, fun _ => rfl, hw'⟩ (fun _ => hw')
      (Or.inr (Or.inr (Or.inl rfl))) (fun hc => absurd hc (by decide))
      (fun _ => by decide) hm_full
  · intro hlt_a hlt_b _ _ wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2 flags' m'
      hfl hpost1 hpost2 hm'
    let h1 := pushWatchHdr (toFullHdr fcfg s) wlen1 wu1
    let h2 := pushWatchHdr h1 wlen2 wu2
    let hdr_out := h2.set_num_binary (h2.num_binary + 1#64)
    have hwl2_lt : wlen2.toNat < 2 ^ 64 := by
      have := hpost2.1; have := hwc.symm ▸ fcfg.hwcap; unfold dimacsBound at this; omega
    let s1 : FullState :=
      { core :=
          { s.core with
            wlen := wlen1.toNat, wusable := wu1, wvec := wvec1, wstk := wstk1 }
        scratch := { s.scratch with wsort := wsort1 } }
    let s' : FullState :=
      { core :=
          { s.core with
            wlen := wlen2.toNat, wusable := wu2, num_binary := s.core.num_binary + 1#64,
            flags := flags', wvec := wvec2, wstk := wstk2 }
        scratch := { s.scratch with wsort := wsort2 } }
    have hs'_hdr : toFullHdr fcfg s' = hdr_out := by
      dsimp only [toFullHdr, hdr_out, h2, h1, pushWatchHdr, s', FullHdr.set_wlen,
        FullHdr.set_wusable, FullHdr.set_num_binary]
      simp only [bv64_ofNat_toNat]
    have hslen' : s'.LengthsOk fcfg := by
      rw [hmv] at hfl
      refine ⟨⟨hlen.core_ok.vals_len, hlen.core_ok.lit_mark_len, hlen.core_ok.mrk_len, hfl,
          hlen.core_ok.lvl_len, hlen.core_ok.rsns_len, hlen.core_ok.trl_len,
          hlen.core_ok.trail_pos_len, hlen.core_ok.tmp_len_arr, hlen.core_ok.min_clr_len_arr,
          hlen.core_ok.frame_trail_len, hlen.core_ok.frame_dec_len,
          hmv ▸ hpost2.2.1,
          hlen.core_ok.repr_len, hlen.core_ok.min_stk_len, hlen.core_ok.arena_len_arr,
          hwc ▸ hpost2.2.2.1,
          hlen.core_ok.cur_vars_ge, hlen.core_ok.cur_vars_le, hlen.core_ok.arena_len_le,
          hwc ▸ hpost2.1,
          hlen.core_ok.trail_end_le, hlen.core_ok.propagated_le, hlen.core_ok.tmp_len_le,
          hlen.core_ok.min_clr_len_le⟩, ?_⟩
      rcases hlen.scratch_ok with
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _, a13, a14, a15, a16, a17, a18,
         a19, a20, a21, a22, a23, a24⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
        hmv ▸ hpost2.2.2.2.1,
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩
    have hwat1 := modeWatchesInv_push_bin (wu' := wu1) hlen.core_ok.cur_vars_le hcv hwat_s
      (by rwa [← hcv]) (by rw [hcv] at hlt_a hlt_b; exact hent hlt_a hlt_b) hpost1
    have hwat2 : Proof.Spec.ModeWatchesInv F_cur s'.core :=
      modeWatchesInv_push_bin (k := s1.core) (wu' := wu2) (flags' := flags')
        (nb' := s.core.num_binary + 1#64) hlen.core_ok.cur_vars_le hcv hwat1
        (by rwa [← hcv])
        (entails_swap2 (by rw [hcv] at hlt_a hlt_b; exact hent hlt_a hlt_b)) hpost2
    have hwat2_o : Proof.Spec.ModeWatchesInv F_cur { s'.core with oom := oom0 } :=
      hwat2.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
    have hp1_t := hpost1.2.2.2.2.2.2.1 rfl
    have hp2_t := hpost2.2.2.2.2.2.2.1 rfl
    have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
    have mk_bcp : ∀ {oom_v : BitVec 64} (hb : FullBcpInv { s.core with oom := oom_v })
        (hw_v : ModeWatchesInv F_cur { s.core with oom := oom_v }),
        FullBcpInv { s'.core with oom := oom_v } := by
      intro oom_v hb hw_v
      have hb1 : FullBcpInv { s1.core with oom := oom_v } :=
        (fullWatchPush_bin_bcpInv (k := { s.core with oom := oom_v }) (w1 := 0#32) (ok := true)
          hb hw_v (bv32_tag_bin_msb_ne b)
          (fun l hl hne => by
            simpa only [s1, toArrVals, fullWatchSizeCore, fullWatchOffCore, Spec.Dense.watchSize,
              Spec.Dense.watchOff] using hpost1.2.2.2.2.2.1 l (by rw [hcv]; exact hl) hne)
          (fun _ => ⟨by rw [hcv] at hlt_a; exact hlt_a, Or.inl rfl,
            by simpa only [s1, toArrVals, fullWatchSizeCore, Spec.Dense.watchSize, h1n] using
              hp1_t.2.2.1,
            fun idx hidx => by
              simpa only [s1, toArrVals, fullWatchOffCore, fullWatchSizeCore, Spec.Dense.watchOff,
                Spec.Dense.watchSize] using hp1_t.2.2.2.1 idx hidx,
            by simpa only [s1, toArrVals, fullWatchOffCore, fullWatchSizeCore, Spec.Dense.watchOff,
                Spec.Dense.watchSize] using hp1_t.2.2.2.2.1,
            fun hc => absurd hc (by decide)⟩)
          (fun hc => absurd hc (by decide)) (fun h => h)).with_eq rfl rfl rfl rfl rfl rfl
      have hwat1_v : ModeWatchesInv F_cur { s1.core with oom := oom_v } :=
        hwat1.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
      exact (fullWatchPush_bin_bcpInv (k := { s1.core with oom := oom_v }) (w1 := 0#32)
        (ok := true) hb1 hwat1_v (bv32_tag_bin_msb_ne a)
        (fun l hl hne => by
          simpa only [s', s1, fullWatchSizeCore, fullWatchOffCore, Spec.Dense.watchSize,
            Spec.Dense.watchOff] using hpost2.2.2.2.2.2.1 l (by
              change l < 2 * (toFullHdr fcfg s).cur_vars.toNat; rw [hcv]; exact hl) hne)
        (fun _ => ⟨by rw [hcv] at hlt_b; exact hlt_b, Or.inl rfl,
          by simpa only [s', s1, fullWatchSizeCore, Spec.Dense.watchSize, h1n] using hp2_t.2.2.1,
          fun idx hidx => by
            simpa only [s', s1, fullWatchOffCore, fullWatchSizeCore, Spec.Dense.watchOff,
              Spec.Dense.watchSize] using hp2_t.2.2.2.1 idx hidx,
          by simpa only [s', s1, fullWatchOffCore, fullWatchSizeCore, Spec.Dense.watchOff,
              Spec.Dense.watchSize] using hp2_t.2.2.2.2.1,
          fun hc => absurd hc (by decide)⟩)
        (fun hc => absurd hc (by decide)) (fun h => h)).with_eq rfl rfl rfl rfl rfl rfl
    have hw' : FullWitnessInv fcfg F0 F_cur { s'.core with oom := oom0 } :=
      fullWitnessInv_with_watches_meta hw hwat2_o (mk_bcp hw.bcp_ok hw.watches)
    have hm_full : (FullMem fcfg s' ⋆ R) m' := by
      have hout : ∀ x, x ∉ addBinArrs → (toArrVals s').get x = (toArrVals s).get x := by
        intro x hx
        cases x <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact absurd (by decide) hx
      have hsub' : ArrSet hdr_out addBinArrs (toArrVals s') =
          ArrSet hdr_out addBinArrs
            { toArrVals s with
              watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2, flags := flags' } := by
        apply ArrSet.congr_vals
        intro x hx
        cases x <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact absurd hx (by decide)
      refine fullMem_of_clauseFrame_state (hp := fcfg.hdr) addBinArrs_nodup
        (by rw [hs'_hdr]; rfl) hout ?_
      rw [hs'_hdr, hsub']; exact hm'
    exact hQ 1#64 s.core.vals flags' s.core.lvl s.core.rsns s.core.trl s.core.trail_pos
      s.core.trail_end s.core.unassigned s.core.unflushed wvec2 wstk2 wlen2.toNat wu2
      (s.core.num_binary + 1#64) s.core.oom s.core.inconsistent s.scratch.phases wsort2 m'
      hslen' ⟨oom0, hoom0, hw'⟩
      (fun hws => fullWitnessInv_with_watches_meta hws hwat2 (mk_bcp hws.bcp_ok hws.watches))
      (Or.inr (Or.inl rfl))
      (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide)) hm_full

/-- Legacy refinement for `kissat_new_binary_clause`. -/
public theorem addBin_legacy_le (Γ : Env) (hRows : Γ.Sat Proof.Clause.Spec.specs) :
    Proof.Spec.fullAddBinSpec.Le (Func.wp Γ Src.Clause.kissat_new_binary_clause_body) := by
  have hImpl : Γ.Has "kissat_new_binary_clause_impl" Proof.Spec.fullAddBinSpec :=
    Proof.Clause.Spec.has_kissat_new_binary_clause_impl hRows
  exact kissat_new_binary_clause_wp_framed Γ Proof.Spec.fullAddBinSpec hImpl

/-! ## 3. `kissat_assign_unit` Legacy Refinement & `SegCert` -/

/-- Legacy refinement for `kissat_assign_unit`. -/
public theorem addUnit_legacy_le (Γ : Env) (hDeps : Γ.Sat Proof.Clause.Spec.deps) :
    Proof.Spec.fullAddUnitSpec.Le (Func.wp Γ Src.Clause.kissat_assign_unit_body) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨fcfg, F0, F_cur, s, R, rfl, hlen, ⟨oom0, hoom0, hw⟩, hent, hm, hQ⟩
  have hBt := backtrackSpec_of_full (fcfg := fcfg) (F0 := F0) (F_cur := F_cur) (s0 := s)
    (Proof.Backtrack.Spec.has_kissat_backtrack (deps_sat_backtrack hDeps))
  have hAssign := assignAtLevelSpec_of_full assignUnitArrs_nodup (by decide)
    assignLvlArrs_sub_assignUnit hlen
    (Proof.Backtrack.Spec.has_kissat_assign_at_level (deps_sat_backtrack hDeps))
  have hm_c := fullMem_to_clauseFrame assignUnitArrs_nodup hm
  obtain ⟨hmv, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs fcfg s
  obtain ⟨hcv, _, _, hte, hpr, _, _⟩ := hdr_cur_toNat_eqs fcfg s hlen
  have hcl_lt : (toFullHdr fcfg s).cur_level.toNat < 2 ^ 64 := by
    have hcl_le : s.core.cur_level ≤ s.core.trail_end := hw.cur_level_le
    have := hlen.core_ok.trail_end_le
    have := hlen.core_ok.cur_vars_le; have := fcfg.hmaxv; unfold dimacsBound at this
    dsimp only [toFullHdr]; rw [ofNat64_toNat_of_lt (by omega)]; omega
  have hok : AssignUnitOk F0 F_cur (toFullHdr fcfg s) (toArrVals s) :=
    ⟨hmv.symm ▸ fcfg.hmaxv,
     by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
     by rw [hte, hcv]; exact hlen.core_ok.trail_end_le,
     by rw [hpr, hte]; exact hlen.core_ok.propagated_le,
     hcl_lt, arrLensOk_of_legacy hlen (by decide),
     clauseTrailOk_of_fullWitness_oom hw hlen⟩
  have hW0 : assignUnitBtPred fcfg F0 F_cur s (toFullHdr fcfg s) (toArrVals s) :=
    ⟨s, rfl, rfl, FullHdr.CfgEq.refl _, fun _ _ => rfl, rfl, hlen,
     ⟨oom0, fun h => hoom0 (.inl h), hw⟩, id,
     fun hpos => by have := hoom0 (.inr (Nat.ne_of_gt hpos)); rwa [this] at hw⟩
  have hWbt : ∀ h1 vs1, assignUnitBtPred fcfg F0 F_cur s h1 vs1 →
      ClauseTrailOk F0 F_cur h1 vs1 := by
    rintro h1 vs1 ⟨s1, rfl, rfl, _, _, _, hs1_len, ⟨oom1, _, hw1⟩, _⟩
    exact clauseTrailOk_of_fullWitness_oom hw1 hs1_len
  have hW_ass : ∀ h1 vs1, assignUnitBtPred fcfg F0 F_cur s h1 vs1 → fullHdrCoreOk h1 := by
    rintro h1 vs1 ⟨s1, rfl, rfl, _, _, _, hs1_len, _⟩
    exact fullHdrCoreOk_of_legacy hs1_len
  refine kissat_assign_unit_wp_framed Γ F0 F_cur (clauseHoleFrame fcfg s assignUnitArrs)
    (clauseHoleFrame_cfgEq fcfg s assignUnitArrs)
    (assignUnitBtPred fcfg F0 F_cur s) hWbt hBt fullHdrCoreOk hW_ass hAssign hok hW0
    (fun hlt => by rw [hcv] at hlt; exact hent hlt) hm_c ?_ ?_ ?_ ?_
  · intro h1 vs1 m1 hst hoob hm1
    rcases hst.2.2.2.2.2.2.2.1 with
      ⟨s1, rfl, rfl, hcfg1, hout1, hrel1, hs1_len, ⟨oom1, hoom1, hw1⟩, hw1_fn, _⟩
    have hm_full := fullMem_of_clauseFrame_state assignUnitArrs_nodup hcfg1 hout1 hm1
    have hcv1 := (hdr_cur_toNat_eqs fcfg s1 hs1_len).1
    have hcv_eq : s1.core.cur_vars = s.core.cur_vars := by
      rw [← hcv1, hst.2.2.1, hcv]
    have hcl1 : s1.core.cur_level = 0 := by
      have h1_cl := hst.2.2.2.1
      have hcl_s1 : s1.core.cur_level ≤ s1.core.trail_end := hw1.cur_level_le
      have := hs1_len.core_ok.trail_end_le; have := hs1_len.core_ok.cur_vars_le
      have := fcfg.hmaxv; unfold dimacsBound at this
      have : (toFullHdr fcfg s1).cur_level.toNat = s1.core.cur_level := by
        dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
      rw [h1_cl] at this; exact this.symm
    have hs1_eq : { s with
        core := { s.core with
          unassigned := s1.core.unassigned, unflushed := s1.core.unflushed,
          trail_end := s1.core.trail_end, propagated := s1.core.propagated,
          cur_level := 0, inconsistent := s1.core.inconsistent,
          vals := s1.core.vals, flags := s1.core.flags, lvl := s1.core.lvl,
          rsns := s1.core.rsns, trl := s1.core.trl, trail_pos := s1.core.trail_pos }
        scratch := { s.scratch with
          heap_len := s1.scratch.heap_len, target_assigned := s1.scratch.target_assigned,
          best_assigned := s1.scratch.best_assigned,
          q_search_idx := s1.scratch.q_search_idx,
          q_search_stamp := s1.scratch.q_search_stamp,
          phases := s1.scratch.phases, phases_target := s1.scratch.phases_target,
          phases_best := s1.scratch.phases_best,
          heap := s1.scratch.heap, pos := s1.scratch.pos } } = s1 :=
      by rw [← hcl1]; exact assignUnitStateRel_ext (s2 := s1) hrel1 rfl
    have hcore1 : { s1.core with oom := oom1 } =
        { { s with
            core := { s.core with
              unassigned := s1.core.unassigned, unflushed := s1.core.unflushed,
              trail_end := s1.core.trail_end, propagated := s1.core.propagated,
              cur_level := 0, inconsistent := s1.core.inconsistent,
              vals := s1.core.vals, flags := s1.core.flags, lvl := s1.core.lvl,
              rsns := s1.core.rsns, trl := s1.core.trl, trail_pos := s1.core.trail_pos }
            scratch := s1.scratch }.core with oom := oom1 } :=
      congrArg (fun x => { x.core with oom := oom1 }) hs1_eq.symm
    refine hQ false s1.core.vals s1.core.flags s1.core.lvl s1.core.rsns s1.core.trl
      s1.core.trail_pos s1.core.trail_end s1.core.propagated 0 s1.core.unassigned
      s1.core.unflushed s1.core.inconsistent s1.scratch.phases s1.scratch.target_assigned
      s1.scratch.best_assigned s1.scratch.phases_target s1.scratch.phases_best s1.scratch.heap
      s1.scratch.pos s1.scratch.heap_len s1.scratch.q_search_idx s1.scratch.q_search_stamp m1
      ?_ ⟨oom1, hoom1, ?_⟩ (fun hws => by rw [hs1_eq]; exact hw1_fn hws) rfl ?_ ?_ ?_
    · rw [hs1_eq]; exact hs1_len
    · rw [← hcore1]; exact hw1
    · intro hlt _; rw [hcv1] at hoob; rw [← hcv_eq] at hlt; omega
    · intro _; left; rw [hcv1] at hoob; rw [← hcv_eq]; exact hoob
    · rw [hs1_eq]; exact hm_full
  · intro h1 vs1 m1 hst _ _ hm1
    rcases hst.2.2.2.2.2.2.2.1 with
      ⟨s1, rfl, rfl, hcfg1, hout1, hrel1, hs1_len, ⟨oom1, hoom1, hw1⟩, hw1_fn, _⟩
    have hm_full := fullMem_of_clauseFrame_state assignUnitArrs_nodup hcfg1 hout1 hm1
    have hcl1 : s1.core.cur_level = 0 := by
      have h1_cl := hst.2.2.2.1
      have hcl_s1 : s1.core.cur_level ≤ s1.core.trail_end := hw1.cur_level_le
      have := hs1_len.core_ok.trail_end_le
      have := hs1_len.core_ok.cur_vars_le; have := fcfg.hmaxv; unfold dimacsBound at this
      have : (toFullHdr fcfg s1).cur_level.toNat = s1.core.cur_level := by
        dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
      rw [h1_cl] at this; exact this.symm
    have hs1_eq : { s with
        core := { s.core with
          unassigned := s1.core.unassigned, unflushed := s1.core.unflushed,
          trail_end := s1.core.trail_end, propagated := s1.core.propagated,
          cur_level := 0, inconsistent := s1.core.inconsistent,
          vals := s1.core.vals, flags := s1.core.flags, lvl := s1.core.lvl,
          rsns := s1.core.rsns, trl := s1.core.trl, trail_pos := s1.core.trail_pos }
        scratch := { s.scratch with
          heap_len := s1.scratch.heap_len, target_assigned := s1.scratch.target_assigned,
          best_assigned := s1.scratch.best_assigned,
          q_search_idx := s1.scratch.q_search_idx,
          q_search_stamp := s1.scratch.q_search_stamp,
          phases := s1.scratch.phases, phases_target := s1.scratch.phases_target,
          phases_best := s1.scratch.phases_best,
          heap := s1.scratch.heap, pos := s1.scratch.pos } } = s1 :=
      by rw [← hcl1]; exact assignUnitStateRel_ext (s2 := s1) hrel1 rfl
    have hcore1 : { s1.core with oom := oom1 } =
        { { s with
            core := { s.core with
              unassigned := s1.core.unassigned, unflushed := s1.core.unflushed,
              trail_end := s1.core.trail_end, propagated := s1.core.propagated,
              cur_level := 0, inconsistent := s1.core.inconsistent,
              vals := s1.core.vals, flags := s1.core.flags, lvl := s1.core.lvl,
              rsns := s1.core.rsns, trl := s1.core.trl, trail_pos := s1.core.trail_pos }
            scratch := s1.scratch }.core with oom := oom1 } :=
      congrArg (fun x => { x.core with oom := oom1 }) hs1_eq.symm
    exact hQ true s1.core.vals s1.core.flags s1.core.lvl s1.core.rsns s1.core.trl
      s1.core.trail_pos s1.core.trail_end s1.core.propagated 0 s1.core.unassigned
      s1.core.unflushed s1.core.inconsistent s1.scratch.phases s1.scratch.target_assigned
      s1.scratch.best_assigned s1.scratch.phases_target s1.scratch.phases_best s1.scratch.heap
      s1.scratch.pos s1.scratch.heap_len s1.scratch.q_search_idx s1.scratch.q_search_stamp m1
      (by rw [hs1_eq]; exact hs1_len) ⟨oom1, hoom1, by rw [← hcore1]; exact hw1⟩
      (fun hws => by rw [hs1_eq]; exact hw1_fn hws) rfl
      (fun _ hc => absurd hc (by decide)) (fun hc => absurd hc (by decide))
      (by rw [hs1_eq]; exact hm_full)
  · intro h1 vs1 m1' hst _ _ huns hm1'
    rcases hst.2.2.2.2.2.2.2.1 with
      ⟨s1, rfl, rfl, hcfg1, hout1, hrel1, hs1_len, ⟨oom1, hoom1, hw1⟩, hw1_fn, _⟩
    have hcl1 : s1.core.cur_level = 0 := by
      have h1_cl := hst.2.2.2.1
      have hcl_s1 : s1.core.cur_level ≤ s1.core.trail_end := hw1.cur_level_le
      have := hs1_len.core_ok.trail_end_le
      have := hs1_len.core_ok.cur_vars_le; have := fcfg.hmaxv; unfold dimacsBound at this
      have : (toFullHdr fcfg s1).cur_level.toNat = s1.core.cur_level := by
        dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
      rw [h1_cl] at this; exact this.symm
    let s' : FullState :=
      { core := { s1.core with inconsistent := 1#64 }, scratch := s1.scratch }
    have hs'_hdr : toFullHdr fcfg s' = (toFullHdr fcfg s1).set_inconsistent 1#64 := rfl
    have hcfg' : (toFullHdr fcfg s).CfgEq (toFullHdr fcfg s') := by
      rw [hs'_hdr]; exact hcfg1.trans rfl
    have hout' : ∀ a, a ∉ assignUnitArrs → (toArrVals s').get a = (toArrVals s).get a :=
      fun a ha => hout1 a ha
    have hm_full : (FullMem fcfg s' ⋆ R) m1' := by
      refine fullMem_of_clauseFrame_state (hp := fcfg.hdr) assignUnitArrs_nodup hcfg' hout' ?_
      rw [hs'_hdr]; exact hm1'
    have hslen' : s'.LengthsOk fcfg := by
      obtain ⟨hc, hs_ok⟩ := hs1_len
      refine ⟨?_, hs_ok⟩
      rcases hc with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
        a18, a19, a20, a21, a22, a23, a24, a25⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
        a19, a20, a21, a22, a23, a24, a25⟩
    have hw'_o : FullWitnessInv fcfg F0 F_cur { s'.core with oom := oom1 } :=
      FullBvaFwdHelpers.fullWitnessInv_set_inconsistent hw1 huns
    have hs'_eq : { s with
        core := { s.core with
          unassigned := s1.core.unassigned, unflushed := s1.core.unflushed,
          trail_end := s1.core.trail_end, propagated := s1.core.propagated,
          cur_level := 0, inconsistent := 1#64,
          vals := s1.core.vals, flags := s1.core.flags, lvl := s1.core.lvl,
          rsns := s1.core.rsns, trl := s1.core.trl, trail_pos := s1.core.trail_pos }
        scratch := { s.scratch with
          heap_len := s1.scratch.heap_len, target_assigned := s1.scratch.target_assigned,
          best_assigned := s1.scratch.best_assigned,
          q_search_idx := s1.scratch.q_search_idx,
          q_search_stamp := s1.scratch.q_search_stamp,
          phases := s1.scratch.phases, phases_target := s1.scratch.phases_target,
          phases_best := s1.scratch.phases_best,
          heap := s1.scratch.heap, pos := s1.scratch.pos } } = s' :=
      by simpa only [s', hcl1] using assignUnitStateRel_ext (s2 := s') hrel1 rfl
    have hcore_o : { s'.core with oom := oom1 } =
        { { s with
            core := { s.core with
              unassigned := s1.core.unassigned, unflushed := s1.core.unflushed,
              trail_end := s1.core.trail_end, propagated := s1.core.propagated,
              cur_level := 0, inconsistent := 1#64,
              vals := s1.core.vals, flags := s1.core.flags, lvl := s1.core.lvl,
              rsns := s1.core.rsns, trl := s1.core.trl, trail_pos := s1.core.trail_pos }
            scratch := s1.scratch }.core with oom := oom1 } :=
      congrArg (fun x => { x.core with oom := oom1 }) hs'_eq.symm
    exact hQ false s1.core.vals s1.core.flags s1.core.lvl s1.core.rsns s1.core.trl
      s1.core.trail_pos s1.core.trail_end s1.core.propagated 0 s1.core.unassigned
      s1.core.unflushed 1#64 s1.scratch.phases s1.scratch.target_assigned
      s1.scratch.best_assigned s1.scratch.phases_target s1.scratch.phases_best s1.scratch.heap
      s1.scratch.pos s1.scratch.heap_len s1.scratch.q_search_idx s1.scratch.q_search_stamp m1'
      (by rw [hs'_eq]; exact hslen') ⟨oom1, hoom1, by rw [← hcore_o]; exact hw'_o⟩
      (fun hws => by
        rw [hs'_eq]; exact FullBvaFwdHelpers.fullWitnessInv_set_inconsistent (hw1_fn hws) huns)
      rfl (fun _ _ => ⟨hw1.ext_sound.2 huns, by decide⟩)
      (fun _ => Or.inr ⟨hw1.ext_sound.2 huns, by decide⟩)
      (by rw [hs'_eq]; exact hm_full)
  · intro h1 vs1 flags' phases' unass' unfl' m2 hst hlt1 hz1 hfl hph hm2
    rcases hst.2.2.2.2.2.2.2.1 with
      ⟨s1, rfl, rfl, hcfg1, hout1, hrel1, hs1_len, ⟨oom1, hoom1, hw1⟩, hw1_fn, _⟩
    have hcv1 := (hdr_cur_toNat_eqs fcfg s1 hs1_len).1
    have hte1 := (hdr_cur_toNat_eqs fcfg s1 hs1_len).2.2.2.1
    have hmv1 := (hdr_cap_toNat_eqs fcfg s1).1
    have hcl1 : s1.core.cur_level = 0 := by
      have h1_cl := hst.2.2.2.1
      have hcl_s1 : s1.core.cur_level ≤ s1.core.trail_end := hw1.cur_level_le
      have := hs1_len.core_ok.trail_end_le
      have := hs1_len.core_ok.cur_vars_le; have := fcfg.hmaxv; unfold dimacsBound at this
      have : (toFullHdr fcfg s1).cur_level.toNat = s1.core.cur_level := by
        dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
      rw [h1_cl] at this; exact this.symm
    let v := lit.toNat / 2
    let vals' := (s1.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 255#8
    let lvl' := s1.core.lvl.set v 0#32
    let rsns' := s1.core.rsns.set v 4294967295#32
    let trl' := s1.core.trl.set s1.core.trail_end lit
    let tp' := s1.core.trail_pos.set v (BitVec.ofNat 32 s1.core.trail_end)
    let hdr_out := assignLvlHdr (toFullHdr fcfg s1) unass' unfl'
    let s' : FullState :=
      { core :=
          { s1.core with
            unassigned := unass', unflushed := unfl', trail_end := s1.core.trail_end + 1,
            vals := vals', flags := flags', lvl := lvl', rsns := rsns', trl := trl',
            trail_pos := tp' }
        scratch := { s1.scratch with phases := phases' } }
    have hte_lt : s1.core.trail_end < s1.core.cur_vars := by
      have htr := clauseTrailOk_trail_end_lt_of_unassigned
        (clauseTrailOk_of_fullWitness_oom hw1 hs1_len) hlt1 hz1
      rwa [hte1, hcv1] at htr
    have hs'_hdr : toFullHdr fcfg s' = hdr_out := by
      have hte64 : s1.core.trail_end + 1 < 2 ^ 64 := by
        have := hs1_len.core_ok.cur_vars_le; have := fcfg.hmaxv; unfold dimacsBound at this
        omega
      have hte1_bv : BitVec.ofNat 64 (s1.core.trail_end + 1) =
          BitVec.ofNat 64 s1.core.trail_end + 1#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [ofNat64_toNat_of_lt hte64, BitVec.toNat_add,
          ofNat64_toNat_of_lt (by omega : s1.core.trail_end < 2 ^ 64)]
        have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [h1n, Nat.mod_eq_of_lt hte64]
      dsimp only [toFullHdr, hdr_out, assignLvlHdr, s', FullHdr.set_trail_end,
        FullHdr.set_unassigned, FullHdr.set_unflushed]
      rw [hte1_bv]
    have hslen' : s'.LengthsOk fcfg := by
      rw [hmv1] at hfl hph
      refine ⟨⟨by simp [vals', s', hs1_len.core_ok.vals_len], hs1_len.core_ok.lit_mark_len,
          hs1_len.core_ok.mrk_len, hfl, by simp [lvl', s', hs1_len.core_ok.lvl_len],
          by simp [rsns', s', hs1_len.core_ok.rsns_len],
          by simp [trl', s', hs1_len.core_ok.trl_len],
          by simp [tp', s', hs1_len.core_ok.trail_pos_len], hs1_len.core_ok.tmp_len_arr,
          hs1_len.core_ok.min_clr_len_arr, hs1_len.core_ok.frame_trail_len,
          hs1_len.core_ok.frame_dec_len, hs1_len.core_ok.wvec_len, hs1_len.core_ok.repr_len,
          hs1_len.core_ok.min_stk_len, hs1_len.core_ok.arena_len_arr,
          hs1_len.core_ok.wstk_len_arr, hs1_len.core_ok.cur_vars_ge, hs1_len.core_ok.cur_vars_le,
          hs1_len.core_ok.arena_len_le, hs1_len.core_ok.wlen_le,
          by change s1.core.trail_end + 1 ≤ s1.core.cur_vars; omega,
          by change s1.core.propagated ≤ s1.core.trail_end + 1
             have := hs1_len.core_ok.propagated_le; omega,
          hs1_len.core_ok.tmp_len_le, hs1_len.core_ok.min_clr_len_le⟩, ?_⟩
      rcases hs1_len.scratch_ok with
        ⟨a1, _, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
         a19, a20, a21, a22, a23, a24⟩
      exact ⟨a1, hph, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
        a18, a19, a20, a21, a22, a23, a24⟩
    have hent_s1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]) := by
      have hlt_s : lit.toNat < 2 * s.core.cur_vars := by
        have := congrArg BitVec.toNat hst.2.2.1
        rw [hcv1, hcv] at this; rw [hcv1] at hlt1; omega
      exact hent hlt_s
    have hw'_o : FullWitnessInv fcfg F0 F_cur { s'.core with oom := oom1 } :=
      assignLevel0_preserves_fullWitness (lengthsOk_of_oom (oom0 := oom1) hs1_len) hw1 hcl1
        (by rw [← hcv1]; exact hlt1) hz1 hent_s1 flags' unass' unfl'
    have hcfg' : (toFullHdr fcfg s).CfgEq (toFullHdr fcfg s') := by
      rw [hs'_hdr]; exact hcfg1.trans rfl
    have hm_full : (FullMem fcfg s' ⋆ R) m2 := by
      have hout' : ∀ a, a ∉ assignUnitArrs → (toArrVals s').get a = (toArrVals s).get a := by
        intro a ha
        rw [← hout1 a ha]
        cases a <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact False.elim (ha (by decide))
      have hsub' : ArrSet hdr_out assignUnitArrs (toArrVals s') =
          ArrSet hdr_out assignUnitArrs
            { toArrVals s1 with
              values := vals', flags := flags', level := lvl', reason := rsns',
              trail := trl', trail_pos := tp', phases := phases' } := by
        apply ArrSet.congr_vals
        intro x hx
        cases x <;>
          simp only [toArrVals, s', ArrVals.get] <;>
          first | rfl | exact absurd hx (by decide)
      refine fullMem_of_clauseFrame_state (hp := fcfg.hdr) assignUnitArrs_nodup hcfg' hout' ?_
      rw [hte1] at hm2
      rw [hs'_hdr, hsub']; exact hm2
    have hs'_eq : { s with
        core := { s.core with
          unassigned := unass', unflushed := unfl', trail_end := s1.core.trail_end + 1,
          propagated := s1.core.propagated, cur_level := 0,
          inconsistent := s1.core.inconsistent,
          vals := vals', flags := flags', lvl := lvl', rsns := rsns', trl := trl',
          trail_pos := tp' }
        scratch := { s.scratch with
          heap_len := s1.scratch.heap_len, target_assigned := s1.scratch.target_assigned,
          best_assigned := s1.scratch.best_assigned,
          q_search_idx := s1.scratch.q_search_idx,
          q_search_stamp := s1.scratch.q_search_stamp,
          phases := phases', phases_target := s1.scratch.phases_target,
          phases_best := s1.scratch.phases_best,
          heap := s1.scratch.heap, pos := s1.scratch.pos } } = s' :=
      by simpa only [s', hcl1] using assignUnitStateRel_ext (s2 := s') hrel1 rfl
    have hcore_o : { s'.core with oom := oom1 } =
        { { s with
            core := { s.core with
              unassigned := unass', unflushed := unfl', trail_end := s1.core.trail_end + 1,
              propagated := s1.core.propagated, cur_level := 0,
              inconsistent := s1.core.inconsistent,
              vals := vals', flags := flags', lvl := lvl', rsns := rsns', trl := trl',
              trail_pos := tp' }
            scratch := s1.scratch }.core with oom := oom1 } :=
      congrArg (fun x => { x.core with oom := oom1 }) hs'_eq.symm
    exact hQ true vals' flags' lvl' rsns' trl' tp' (s1.core.trail_end + 1) s1.core.propagated
      0 unass' unfl' s1.core.inconsistent phases' s1.scratch.target_assigned
      s1.scratch.best_assigned s1.scratch.phases_target s1.scratch.phases_best s1.scratch.heap
      s1.scratch.pos s1.scratch.heap_len s1.scratch.q_search_idx s1.scratch.q_search_stamp m2
      (by rw [hs'_eq]; exact hslen') ⟨oom1, hoom1, by rw [← hcore_o]; exact hw'_o⟩
      (fun hws => by
        rw [hs'_eq]
        exact assignLevel0_preserves_fullWitness hs1_len (hw1_fn hws) hcl1
          (by rw [← hcv1]; exact hlt1) hz1 hent_s1 flags' unass' unfl')
      rfl (fun _ hc => absurd hc (by decide)) (fun hc => absurd hc (by decide))
      (by rw [hs'_eq]; exact hm_full)

/-- Segment certificate matching `Proof.Clause.Spec.specs` onto `Src.Clause.fns`. -/
public theorem cert :
    SegCert Proof.Clause.Spec.deps Src.Clause.fns Proof.Clause.Spec.specs := by
  intro Γ hDeps hRows
  simp only [Src.Clause.fns, Src.Clause.clause_fns, Proof.Clause.Spec.specs, TableImpl]
  refine ⟨SpecEntry.Impl.of (addClause_legacy_le Γ hDeps),
    SpecEntry.Impl.of (addBinImpl_legacy_le Γ hDeps),
    SpecEntry.Impl.of (addBin_legacy_le Γ hRows),
    SpecEntry.Impl.of (addUnit_legacy_le Γ hDeps), trivial⟩

end LeanQbe.T.Examples.Kissat.Proof.Clause.Shim
