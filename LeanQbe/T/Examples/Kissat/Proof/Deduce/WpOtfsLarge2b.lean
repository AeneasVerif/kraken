/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Deduce.WpOtfsLarge2
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Deduce.WpCommon
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.ControlComb

/-!
# Large OTFS Full WP (`Proof.Deduce.WpOtfsLarge2b`)

Proves `kissat_large_on_the_fly_strengthen_wp` against `Proof.Deduce.Spec.step13OtfsLargeSpec` using
`WpOtfsLarge0`/`1`/`2` helpers (`<= 1,500`L/file, `<= 450`L/decl, `<= 100` cols).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Deduce

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open Kraken.Bedrock2.Test

open scoped FullArenaTactics DeduceTactics

/-! ## 1. Pure Watch & Arena Preservation Helpers -/

private def otfsBest (lvl ar : List (BitVec 32)) (cb : Nat) (uip : BitVec 32) : Nat → Nat × BitVec 32
  | 0 => (0, uip)
  | k + 1 =>
    let acc := otfsBest lvl ar cb uip k
    if k < 2 then acc else
      let ot := ar[cb + k]?.getD 0#32
      let cl := (lvl[ot.toNat / 2]?.getD 0#32).toNat
      if acc.1 < cl then (cl, ot) else acc

private theorem otfsBest_pos (lvl ar : List (BitVec 32)) (cb : Nat) (uip : BitVec 32) :
    ∀ n, (0 < (otfsBest lvl ar cb uip n).1 →
        ∃ j, 2 ≤ j ∧ j < n ∧ (otfsBest lvl ar cb uip n).2 = ar[cb + j]?.getD 0#32) ∧
      (∀ j, 2 ≤ j → j < n → 0 < (lvl[(ar[cb + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
        0 < (otfsBest lvl ar cb uip n).1)
  | 0 => ⟨fun h => absurd h (Nat.lt_irrefl 0), fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1 => by
    have ih := otfsBest_pos lvl ar cb uip k; dsimp only [otfsBest]
    by_cases hk2 : k < 2
    · rw [ite_eq_left hk2]; exact ⟨fun h => let ⟨j, hj1, hj2, he⟩ := ih.1 h; ⟨j, hj1, Nat.lt_succ_of_lt hj2, he⟩, fun j hj1 hj2 => ih.2 j hj1 (by omega)⟩
    · rw [ite_eq_right hk2]
      by_cases hcmp : (otfsBest lvl ar cb uip k).1 < (lvl[(ar[cb + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
      · rw [ite_eq_left hcmp]; exact ⟨fun _ => ⟨k, by omega, Nat.lt_succ_self k, rfl⟩, fun _ _ _ _ => by omega⟩
      · rw [ite_eq_right hcmp]; refine ⟨fun h => let ⟨j, hj1, hj2, he⟩ := ih.1 h; ⟨j, hj1, Nat.lt_succ_of_lt hj2, he⟩, fun j hj1 hj2 hpos => ?_⟩
        by_cases hjk : j = k; · subst hjk; exact Nat.lt_of_lt_of_le hpos (Nat.le_of_not_lt hcmp)
        · exact ih.2 j hj1 (by omega) hpos

private theorem otfsActCnt_pos_ex {k : FullCoreState} {cref n : Nat} (h : 1 ≤ otfsActCnt k cref n) :
    ∃ j, 2 ≤ j ∧ j < n ∧ 0 < (k.lvl[(k.arena[cref + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
  unfold otfsActCnt at h; obtain ⟨j, hj, hp⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h)
  have hj2 : 2 ≤ j := by rcases List.getElem_of_mem hj with ⟨t, _, rfl⟩; simp [List.getElem_drop, List.getElem_range]
  exact ⟨j, hj2, List.mem_range.mp (List.mem_of_mem_drop hj), of_decide_eq_true hp⟩

private theorem s13_otfs_lits_all_ok {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {s : FullState} {cref : BitVec 32} {old_sz : Nat}
    (hlen : s.LengthsOk c) (hw : FullWitnessCutInv c F0 F_cur cut s.core)
    (har_len : s.core.arena.length = c.arena_cap) (h3o : cref.toNat + 3 + old_sz ≤ c.arena_cap)
    (hsz_eq : old_sz = fullArenaClauseSize s cref.toNat) (hcref : cref.toNat ∈ fullArenaClauseRefs s)
    (hng : fullArenaClauseGarb s cref.toNat = false) :
    ∀ j < old_sz, (s.core.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * s.core.cur_vars ∧
      s.core.arena[cref.toNat + 3 + j]?.getD 0#32 ≠ 4294967295#32 := by
  intro j hj; subst hsz_eq
  have hmem : (s.core.arena[cref.toNat + 3 + j]?.getD 0#32).toNat ∈ fullArenaClauseLits s cref.toNat := by
    have hj_ar : cref.toNat + 3 + j < s.core.arena.length := by rw [har_len]; omega
    have hj_tk : j < (List.take (fullArenaClauseSize s cref.toNat) (List.drop (cref.toNat + 3) s.core.arena)).length := by
      rw [List.length_take, List.length_drop, har_len]; omega
    unfold fullArenaClauseLits fullArenaClauseLitsCore; refine List.mem_map.mpr ⟨_, List.getElem_mem hj_tk, ?_⟩
    change (List.take (fullArenaClauseSize s cref.toNat) (List.drop (cref.toNat + 3) s.core.arena))[j].toNat = _
    rw [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem hj_ar, Option.getD_some]
  have hlt := hw.arena.lits_lt cref.toNat hcref hng _ hmem; have hm_lt := c.hmaxv; change c.max_vars < 2 * 268435456 at hm_lt; have hcv := hlen.core_ok.cur_vars_le
  exact ⟨hlt, fun h => by have hto := congrArg BitVec.toNat h; simp only [BitVec.reduceToNat] at hto; omega⟩

private theorem s13_otfs_swap01_sw_ok {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {s s1 : FullState} {cref l0 uip : BitVec 32} {wv1 ws1 : List (BitVec 32)} {wl1 : Nat} {wu1 : BitVec 64}
    (hw_s1 : FullWitnessCutMid c F0 F_cur cut cref.toNat s1.core) (hnd_s1 : FullArenaVarsNodup s1)
    (hs1_len : s1.LengthsOk c) (hs1_c : s1.core = { s.core with wvec := wv1, wstk := ws1, wlen := wl1, wusable := wu1 })
    (har_len : s.core.arena.length = c.arena_cap) (hcref : cref.toNat ∈ fullArenaClauseRefs s)
    (hng : fullArenaClauseGarb s cref.toNat = false) (hdm : s.core.dense_mode = 0#64)
    (hs01 : (l0 = s.core.arena[cref.toNat + 3]?.getD 0#32 ∧ s.core.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = s.core.arena[cref.toNat + 4]?.getD 0#32 ∧ s.core.arena[cref.toNat + 3]?.getD 0#32 = uip)) :
    let ar1 := (s.core.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip
    let s_sw : FullState := { s1 with core := { s1.core with arena := ar1 } }
    s_sw.LengthsOk c ∧ FullWitnessCutMid c F0 F_cur cut cref.toNat s_sw.core ∧ FullArenaVarsNodup s_sw ∧
    WatchesInv F_cur s_sw.core ∧ fullArenaClauseRefs s_sw = fullArenaClauseRefs s1 ∧ fullArenaClauseGarb s_sw cref.toNat = false := by
  intro ar1 s_sw
  obtain ⟨hw_sw, hnd_sw, hrefs_sw, _, hng_sw, _, _, _⟩ := otfs_large_swap01 hs1_len hw_s1 hnd_s1
    (by change cref.toNat ∈ fullArenaClauseRefsCore s1.core; unfold fullArenaClauseRefsCore; rw [hs1_c]; exact hcref)
    (by change fullArenaClauseGarbCore s1.core cref.toNat = false; rw [hs1_c]; exact hng) (by rw [hs1_c]; exact hs01)
  have hsw_eq : ({ s1 with core := { s1.core with arena := (s1.core.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip } } : FullState) = s_sw :=
    congrArg (fun a => { s1 with core := { s1.core with arena := a } })
      (congrArg (fun x : List (BitVec 32) => (x.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip) (congrArg FullCoreState.arena hs1_c))
  have hw_sw' : FullWitnessCutMid c F0 F_cur cut cref.toNat s_sw.core := hsw_eq ▸ hw_sw
  refine ⟨⟨{ hs1_len.core_ok with arena_len_arr := by simp [s_sw, ar1, har_len] }, hs1_len.scratch_ok⟩,
    hw_sw', hsw_eq ▸ hnd_sw, ?_, hsw_eq ▸ hrefs_sw, hsw_eq ▸ hng_sw⟩
  simpa only [ModeWatchesInv, s_sw, hs1_c, hdm, ↓reduceIte] using fcutMid_watches hw_sw'

private theorem s13_otfs_s2_refs_ng {s s1 s_sw s2 : FullState} {cref : BitVec 32}
    {wv1 ws1 wv2 ws2 : List (BitVec 32)} {wl1 : Nat} {wu1 wu2 : BitVec 64}
    (hs1_c : s1.core = { s.core with wvec := wv1, wstk := ws1, wlen := wl1, wusable := wu1 })
    (hs_sw_c : s_sw.core = { s.core with wvec := wv1, wstk := ws1, wlen := wl1, wusable := wu1, arena := s_sw.core.arena })
    (hs2_c : s2.core = { s.core with wvec := wv2, wstk := ws2, wlen := wl1, wusable := wu2, arena := s_sw.core.arena })
    (hrefs_sw : fullArenaClauseRefs s_sw = fullArenaClauseRefs s1) (hng_sw : fullArenaClauseGarb s_sw cref.toNat = false) :
    fullArenaClauseRefs s2 = fullArenaClauseRefs s ∧ fullArenaClauseGarb s2 cref.toNat = false := by
  refine ⟨?_, ?_⟩
  · change fullArenaClauseRefsCore s2.core = fullArenaClauseRefsCore s.core
    change fullArenaClauseRefsCore s_sw.core = fullArenaClauseRefsCore s1.core at hrefs_sw
    have h2 : fullArenaClauseRefsCore s1.core = fullArenaClauseRefsCore s.core := by unfold fullArenaClauseRefsCore; rw [hs1_c]
    have h1 : fullArenaClauseRefsCore s2.core = fullArenaClauseRefsCore s_sw.core := by unfold fullArenaClauseRefsCore; rw [hs2_c, hs_sw_c]
    exact h1.trans (hrefs_sw.trans h2)
  · change fullArenaClauseGarbCore s2.core cref.toNat = false
    change fullArenaClauseGarbCore s_sw.core cref.toNat = false at hng_sw
    unfold fullArenaClauseGarbCore fullArenaHdrCore at hng_sw ⊢; rw [hs2_c]; rw [hs_sw_c] at hng_sw; exact hng_sw

private abbrev S13OtfsHPost (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (idx_u : Nat)
    (s : FullState) (cref : BitVec 32) (Q : Post [.bool]) (R : Mem 64 → Prop) : Prop :=
  ∀ (ok : Bool) fl' ar' wv' ws' wl' wu' oom' sc' m',
    let s' : FullState := ⟨{ s.core with flags := fl', arena := ar', wvec := wv', wstk := ws', wlen := wl', wusable := wu', oom := oom' }, sc'⟩
    s'.LengthsOk c → FullWitnessCutInv c F0 F_cur idx_u s'.core → FullArenaVarsNodup s' →
    FullExtScratchPres s s' → sc'.work_stk1 = s.scratch.work_stk1 →
    sc'.work_stk2 = s.scratch.work_stk2 → sc'.res_sz = s.scratch.res_sz →
    fullArenaClauseRefs s' = fullArenaClauseRefs s →
    WatchLargePairs0 s'.core ∧
    (ok = true → cref.toNat ∈ fullArenaClauseRefs s' ∧ fullArenaClauseGarb s' cref.toNat = false ∧
      ∀ l ∈ fullArenaClauseLits s' cref.toNat, s'.core.vals[l]?.getD 0#8 = 0xFF#8 ∧
        ((s'.core.lvl[l / 2]?.getD 0#32).toNat = s'.core.cur_level →
          ∃ m < idx_u, (s'.core.trl[m]?.getD 0#32).toNat = l ^^^ 1)) →
    (FullMem c s' ⋆ R) m' → Q (ok, ()) m'

private theorem s13_otfs_oom_hpost {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {s s1 : FullState} {Q : Post [.bool]} {R : Mem 64 → Prop} {ml_o : Mem 64}
    {cref : BitVec 32} {wv1 ws1 wso1 : List (BitVec 32)} {wl1 : Nat} {wu1 : BitVec 64}
    (hw : FullWitnessCutInv c F0 F_cur cut s.core) (hwl0 : WatchLargePairs0 s.core)
    (hnd : FullArenaVarsNodup s) (hdm : s.core.dense_mode = 0#64) (hiu_cut : idx_u < cut)
    (hs1_len : s1.LengthsOk c) (hs1_c : s1.core = { s.core with wvec := wv1, wstk := ws1, wlen := wl1, wusable := wu1 })
    (hs1_sc : s1.scratch = { s.scratch with wsort := wso1 }) (hmw1 : ModeWatchesInv F_cur s1.core)
    (hsub : s.core.dense_mode = 0#64 → ∀ l < 2 * s.core.cur_vars,
      (watchLargePairs ws1 (fullWatchOffCore s1.core l) (fullWatchSizeCore s1.core l)).Sublist
        (watchLargePairs s.core.wstk (fullWatchOffCore s.core l) (fullWatchSizeCore s.core l)))
    (hml_o : (FullMem c { s1 with core := { s1.core with oom := 1#64 } } ⋆ R) ml_o)
    (hPost : S13OtfsHPost c F0 F_cur idx_u s cref Q R) : Q (false, ()) ml_o := by
  obtain ⟨hlo, hwo, hndo, hmo⟩ := s13_otfs_oom_core hw hnd hiu_cut hs1_len hs1_c hmw1 hsub hml_o
  exact hPost false s.core.flags s.core.arena wv1 ws1 wl1 wu1 1#64 s1.scratch ml_o hlo hwo hndo
    ⟨by simp [hs1_sc], by simp [hs1_sc]⟩ (by simp [hs1_sc]) (by simp [hs1_sc]) (by simp [hs1_sc]) rfl
    ⟨watchLargePairs0_of_sublist hwl0 rfl rfl rfl rfl (fun l hl => by
        have hs := hsub hdm l hl
        rw [hs1_c] at hs
        unfold fullWatchOffCore fullWatchSizeCore at hs ⊢
        exact hs),
      fun h => absurd h (by decide)⟩ hmo

private theorem s13_otfs_loop2_post_fin {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {s s2 s3 s4 s5 : FullState} {Q : Post [.bool]} {R : Mem 64 → Prop}
    {m5 : Mem 64} {cref uip : BitVec 32} {fl3 ar3 ar4 wv2 ws2 wstk' wso1 : List (BitVec 32)}
    {wl1 : Nat} {wu2 otfs' : BitVec 64}
    (hlen : s.LengthsOk c) (hw : FullWitnessCutInv c F0 F_cur cut s.core)
    (hcref : cref.toNat ∈ fullArenaClauseRefs s) (hng : fullArenaClauseGarb s cref.toNat = false)
    (hiu_cut : idx_u < cut) (hiu_te : idx_u < s.core.trail_end)
    (ht_u : (s.core.trl[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : s.core.rsns[uip.toNat / 2]?.getD 4294967295#32 = cref)
    (hs2_c : s2.core = { s.core with wvec := wv2, wstk := ws2, wlen := wl1, wusable := wu2, arena := s2.core.arena })
    (hs2_sc : s2.scratch = { s.scratch with wsort := wso1 }) (hrefs2 : fullArenaClauseRefs s2 = fullArenaClauseRefs s)
    (hs3_eq : s3 = { s2 with core := { s2.core with arena := ar3, flags := fl3 } })
    (hrefs3 : fullArenaClauseRefs s3 = fullArenaClauseRefs s2)
    (hsub3 : ∀ l ∈ fullArenaClauseLits s3 cref.toNat, l ≠ uip.toNat ∧ l ∈ fullArenaClauseLits s cref.toNat)
    (hs4_eq : s4 = { s3 with core := { s3.core with arena := ar4 } })
    (hrefs4 : fullArenaClauseRefs s4 = fullArenaClauseRefs s3)
    (hperm4 : (fullArenaClauseLits s4 cref.toNat).Perm (fullArenaClauseLits s3 cref.toNat))
    (hs5_eq : s5 = { s4 with core := { s4.core with wstk := wstk' }, scratch := { s4.scratch with otfs_cnt := otfs' } })
    (hlen5 : s5.LengthsOk c) (hw5 : FullWitnessCutInv c F0 F_cur idx_u s5.core)
    (hwl5 : WatchLargePairs0 s5.core) (hnd5 : FullArenaVarsNodup s5)
    (hrefs5 : fullArenaClauseRefs s5 = fullArenaClauseRefs s4) (hng5 : fullArenaClauseGarb s5 cref.toNat = false)
    (hlits5 : fullArenaClauseLits s5 cref.toNat = fullArenaClauseLits s4 cref.toNat)
    (hm5 : (FullMem c s5 ⋆ R) m5) (hPost : S13OtfsHPost c F0 F_cur idx_u s cref Q R) : Q (true, ()) m5 := by
  let core5 : FullCoreState := { s.core with flags := fl3, arena := ar4, wvec := wv2, wstk := wstk', wlen := wl1, wusable := wu2, oom := s.core.oom }
  let sc5 : FullScratch := { s.scratch with wsort := wso1, otfs_cnt := otfs' }
  have hs5_c : s5.core = core5 := by rw [hs5_eq]; dsimp only; rw [hs4_eq, hs3_eq, hs2_c]
  have hs5_sc : s5.scratch = sc5 := by rw [hs5_eq]; dsimp only; rw [hs4_eq, hs3_eq, hs2_sc]
  have hs5_f : s5 = ⟨core5, sc5⟩ := congr (congrArg FullState.mk hs5_c) hs5_sc
  have hrefs5_s : fullArenaClauseRefs s5 = fullArenaClauseRefs s := by rw [hrefs5, hrefs4]; exact hrefs3.trans hrefs2
  have hsub5 : ∀ l ∈ fullArenaClauseLits s5 cref.toNat, l ≠ uip.toNat ∧ l ∈ fullArenaClauseLits s cref.toNat := fun l hl => by
    rw [hlits5] at hl; exact hsub3 l (hperm4.subset hl)
  have hfin := s13_otfs_large_fin hlen hw hcref hng hiu_cut hiu_te ht_u hr_u (by rw [hs5_c]) (by rw [hs5_c]) (by rw [hs5_c]) (by rw [hs5_c]) hsub5
  have hfin_s' : ∀ l ∈ fullArenaClauseLits ⟨core5, sc5⟩ cref.toNat, core5.vals[l]?.getD 0#8 = 0xFF#8 ∧
      ((core5.lvl[l / 2]?.getD 0#32).toNat = core5.cur_level → ∃ m < idx_u, (core5.trl[m]?.getD 0#32).toNat = l ^^^ 1) := fun l hl => by
    rw [← hs5_f] at hl; rw [← hs5_c]; exact (hfin l hl).2.2
  exact hPost true fl3 ar4 wv2 wstk' wl1 wu2 s.core.oom sc5 m5 (hs5_f ▸ hlen5)
    (by change FullWitnessCutInv c F0 F_cur idx_u core5; rw [← hs5_c]; exact hw5) (hs5_f ▸ hnd5)
    ⟨rfl, rfl⟩ rfl rfl rfl (hs5_f ▸ hrefs5_s)
    ⟨by change WatchLargePairs0 core5; rw [← hs5_c]; exact hwl5,
      fun _ => ⟨by rw [← hs5_f, hrefs5_s]; exact hcref,
        by rw [← hs5_f]; exact hng5, hfin_s'⟩⟩ (hs5_f ▸ hm5)

private theorem s13_otfs_init_idx_facts {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {s : FullState} {cref : BitVec 32} (hw : FullWitnessCutInv c F0 F_cur cut s.core)
    (har_len : s.core.arena.length = c.arena_cap) (hal : s.core.arena_len ≤ c.arena_cap) (hcap : c.arena_cap < 2 ^ 31 - 1)
    (hcref : cref.toNat ∈ fullArenaClauseRefs s) :
    let old_sz := fullArenaClauseSize s cref.toNat
    3 ≤ old_sz ∧ cref.toNat + 3 + old_sz ≤ c.arena_cap ∧ (cref.setWidth 64 + (2 : BitVec 64)).toNat = cref.toNat + 2 ∧
    (cref.setWidth 64 + 3#64).toNat = cref.toNat + 3 ∧ (cref.setWidth 64 + 3#64 + 1#64).toNat = cref.toNat + 4 ∧
    (cref.setWidth 64 + (2 : BitVec 64)).toNat < s.core.arena.length ∧ (cref.setWidth 64 + 3#64).toNat < s.core.arena.length ∧
    (cref.setWidth 64 + 3#64 + 1#64).toNat < s.core.arena.length ∧
    s.core.arena[(cref.setWidth 64 + (2 : BitVec 64)).toNat]'(by
      have hwf := hw.arena.refs_wf cref.toNat hcref; have := hwf.2.2.1; have := hwf.2.2.2.1
      change cref.toNat + 3 + fullArenaClauseSizeCore s.core cref.toNat ≤ _ at *; rw [BitVec.toNat_add, zext_toNat _ (by decide), show ((2 : BitVec 64)).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega), har_len]; omega) =
      BitVec.ofNat 32 old_sz := by
  have hwf := hw.arena.refs_wf cref.toNat hcref; have hwf3 := hwf.2.2.1
  have h3o : cref.toNat + 3 + fullArenaClauseSize s cref.toNat ≤ c.arena_cap := by
    change cref.toNat + 3 + fullArenaClauseSizeCore s.core cref.toNat ≤ fullArenaNextOff s.core.arena s.core.arena_len cref.toNat at hwf3; exact Nat.le_trans hwf3 (Nat.le_trans hwf.2.2.2.1 hal)
  have h2z : (cref.setWidth 64 + (2 : BitVec 64)).toNat = cref.toNat + 2 := by rw [BitVec.toNat_add, zext_toNat _ (by decide), show ((2 : BitVec 64)).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h3z : (cref.setWidth 64 + 3#64).toNat = cref.toNat + 3 := by rw [BitVec.toNat_add, zext_toNat _ (by decide), show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h4z := otfs_bv_idx4_64 cref (by omega); have hsz3 : 3 ≤ fullArenaClauseSize s cref.toNat := hwf.2.1
  refine ⟨hwf.2.1, h3o, h2z, h3z, h4z, by rw [h2z, har_len]; omega, by rw [h3z, har_len]; omega, by rw [h4z, har_len]; omega, ?_⟩
  have hbd2 : cref.toNat + 2 < s.core.arena.length := by rw [har_len]; omega
  have h1 : fullArenaClauseSize s cref.toNat = (s.core.arena[cref.toNat + 2]?.getD 0#32).toNat := rfl
  rw [List.getElem?_eq_getElem hbd2, Option.getD_some] at h1; rw [getElem_eq_of_idx h2z]
  exact BitVec.eq_of_toNat_eq (by rw [bv32_ofNat_toNat (by omega), h1])

private theorem s13_otfs_hdr_prep {c : FullCfg} {s s2 : FullState} {ar1 ar_cur : List (BitVec 32)}
    {cref l0 uip : BitVec 32} {old_sz nsz : Nat} (har_len : s.core.arena.length = c.arena_cap)
    (h3o : cref.toNat + 3 + old_sz ≤ c.arena_cap) (har1_def : ar1 = (s.core.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip)
    (har2_eq : s2.core.arena = ar1) (hout_cur : ∀ q, q < cref.toNat + 4 ∨ cref.toNat + 3 + nsz ≤ q → ar_cur[q]? = ar1[q]?) :
    ar_cur[cref.toNat]? = some (fullArenaHdrCore s2.core cref.toNat) ∧
    (∀ q, 2 ≤ q → ar1[cref.toNat + 3 + q]? = s.core.arena[cref.toNat + 3 + q]?) ∧
    (∀ i, i < cref.toNat + 3 ∨ cref.toNat + 5 ≤ i → ar1[i]? = s2.core.arena[i]?) := by
  refine ⟨?_, fun q hq => by rw [har1_def, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)], fun i _ => by rw [har2_eq]⟩
  rw [hout_cur _ (Or.inl (by omega))]; unfold fullArenaHdrCore; rw [har2_eq, har1_def, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]

private theorem s13_otfs_s4_watchLargePairs0 {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {cut cut4 : Nat} {s s4 : FullState} {cref l0 l1 : BitVec 32}
    (hw : FullWitnessCutInv c F0 F_cur cut s.core) (hwl0 : WatchLargePairs0 s.core)
    (hdm : s.core.dense_mode = 0#64) (hcref : cref.toNat ∈ fullArenaClauseRefs s)
    (hw4_mid : FullWitnessCutMid c F0 F_cur cut4 cref.toNat s4.core)
    (hrefs4 : fullArenaClauseRefsCore s4.core = fullArenaClauseRefs s)
    (hsub4_s : ∀ l < 2 * s.core.cur_vars,
      ∀ pr ∈ watchLargePairs s4.core.wstk
          (fullWatchOffCore s4.core l) (fullWatchSizeCore s4.core l),
        pr.2.toNat ≠ cref.toNat →
        pr ∈ watchLargePairs s.core.wstk (fullWatchOffCore s.core l) (fullWatchSizeCore s.core l))
    (hc_only01 : ∀ l < 2 * s4.core.cur_vars,
      ∀ pr ∈ watchLargePairs s4.core.wstk
          (fullWatchOffCore s4.core l) (fullWatchSizeCore s4.core l),
        pr.2.toNat = cref.toNat → l = l0.toNat ∨ l = l1.toNat)
    (hs4_l0 : s4.core.arena[cref.toNat + 3]? = some l0)
    (hs4_l1 : s4.core.arena[cref.toNat + 4]? = some l1)
    (hout_s4 : ∀ i, i < cref.toNat ∨ cref.toNat + 3 + fullArenaClauseSize s cref.toNat ≤ i →
      s4.core.arena[i]? = s.core.arena[i]?)
    (hcv4 : s4.core.cur_vars = s.core.cur_vars) :
    WatchLargePairs0 s4.core := fun hdm4 l hl4 => by
  have hb4 := (fcutMid_bcp hw4_mid).2 hdm4 l hl4
  refine ⟨hb4.1, fun pr hpr => ?_⟩
  have hp := hb4.2 pr hpr
  refine ⟨hp.1, hp.2.1, fun _ hng4 => ?_⟩
  by_cases hcr : pr.2.toNat = cref.toNat
  · rcases hc_only01 l hl4 pr hpr hcr with rfl | rfl
    · left; rw [hcr, hs4_l0, Option.getD_some]
    · right; rw [hcr, hs4_l1, Option.getD_some]
  · have hmem_s : pr.2.toNat ∈ fullArenaClauseRefs s := hrefs4 ▸ hp.2.1
    have hcwf := hw.arena.refs_wf cref.toNat hcref
    have hrwf := hw.arena.refs_wf pr.2.toNat hmem_s
    have hdisj : pr.2.toNat + 3 + fullArenaClauseSizeCore s.core pr.2.toNat ≤ cref.toNat ∨
        cref.toNat + 3 + fullArenaClauseSizeCore s.core cref.toNat ≤ pr.2.toNat := by
      rcases Nat.lt_or_gt_of_ne hcr with hlt | hgt
      · left; have := fullArenaScanRefs_disjoint hmem_s hcref hlt; omega
      · right; have := fullArenaScanRefs_disjoint hcref hmem_s hgt; omega
    have hr3 : 3 ≤ fullArenaClauseSizeCore s.core pr.2.toNat := hrwf.2.1
    have hout_d : ∀ d ≤ 4, s4.core.arena[pr.2.toNat + d]? = s.core.arena[pr.2.toNat + d]? :=
      fun d hd => hout_s4 (pr.2.toNat + d) (match hdisj with
        | .inl h => .inl (by omega)
        | .inr h => .inr (by
            change cref.toNat + 3 + fullArenaClauseSize s cref.toNat ≤ pr.2.toNat at h; omega))
    have h0 : s4.core.arena[pr.2.toNat]? = s.core.arena[pr.2.toNat]? := by
      simpa only [Nat.add_zero] using hout_d 0 (by omega)
    have h3 : s4.core.arena[pr.2.toNat + 3]? = s.core.arena[pr.2.toNat + 3]? := hout_d 3 (by omega)
    have h4 : s4.core.arena[pr.2.toNat + 4]? = s.core.arena[pr.2.toNat + 4]? := hout_d 4 (by omega)
    have hngs : fullArenaClauseGarbCore s.core pr.2.toNat = false := by
      unfold fullArenaClauseGarbCore fullArenaHdrCore at hng4 ⊢; rwa [← h0]
    have hprs := hsub4_s l (hcv4 ▸ hl4) pr hpr hcr
    have hlit := ((hwl0 hdm l (hcv4 ▸ hl4)).2 pr hprs).2.2 rfl hngs
    rwa [h3, h4]

/-! ## 2. Full `kissat_large_on_the_fly_strengthen_wp` -/

theorem kissat_large_on_the_fly_strengthen_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" fullWstackDefragSpec)
    (hUnw : Γ.Has "kissat_unwatch_large" fullUnwatchLargeSpec)
    (hPush : Γ.Has "kissat_push_watch" fullWatchPushSpec) :
    ∀ a m Q X, Spec.step13OtfsLargeSpec a m Q X →
      Func.wp Γ Src.Deduce.kissat_large_on_the_fly_strengthen_body a m Q X := by
  rintro ⟨h, cref, uip, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, cut, idx_u, s, R, rfl, hlen, hw, hnd, hwl0, hdm, hcref, hng,
      huip_lt, hiu_cut, ht_u, hr_u, hlu_eq, hent_orig, hm, hPost⟩
  have hcap : c.arena_cap < 2 ^ 31 - 1 := by
    have ha := c.harena; change c.arena_cap < 2 * 268435456 at ha; omega
  have hal := hlen.core_ok.arena_len_le; have har_len := hlen.core_ok.arena_len_arr
  have hlvl_len := hlen.core_ok.lvl_len; have hcv_le := hlen.core_ok.cur_vars_le
  have hiu_te : idx_u < s.core.trail_end := Nat.lt_of_lt_of_le hiu_cut hw.cut_le
  have hret_false_id : Q (false, ()) m :=
    hPost false s.core.flags s.core.arena s.core.wvec s.core.wstk s.core.wlen s.core.wusable
      s.core.oom s.scratch m hlen (s13_otfs_cut_shrink hw (Nat.le_of_lt hiu_cut)) hnd
      (fullExtScratchPres_refl s) rfl rfl rfl rfl ⟨hwl0, fun h => absurd h (by decide)⟩ hm
  let old_sz := fullArenaClauseSize s cref.toNat
  obtain ⟨h3_old, h3o, hcr2_z, hcr3_z, hcr4_z, hcr2_bd, hcr3_bd, hcr4_bd, hsz_eq⟩ := s13_otfs_init_idx_facts hw har_len hal hcap hcref
  have hlits_all := s13_otfs_lits_all_ok hlen hw har_len h3o rfl hcref hng
  unfold Func.wp Src.Deduce.kissat_large_on_the_fly_strengthen_body; c0_hstraight
  refine wp_join_group (ts := [i32]) (fun (l0, ()) ml => ml = m ∧
      ((l0 = s.core.arena[cref.toNat + 3]?.getD 0#32 ∧ s.core.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
        (l0 = s.core.arena[cref.toNat + 4]?.getD 0#32 ∧ s.core.arena[cref.toNat + 3]?.getD 0#32 = uip))) ?_ ?_
  · rintro Js ⟨l0, ⟨⟩⟩ ml ⟨hm1, hs01⟩; subst ml
    have hl0_bd : l0.toNat < 2 * s.core.cur_vars ∧ l0 ≠ 0xFFFFFFFF#32 := by
      rcases hs01 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hlits_all 0 (by omega); exact hlits_all 1 (by omega)
    c0_hstraight; have hcr3_of : BitVec.setWidth 64 cref + (3 : BitVec 64) = BitVec.setWidth 64 cref + 3#64 := rfl
    simp only [hsz_eq, hcr3_of]
    refine s13_otfs_loop1_wp hlen hm hcap h3o h3_old (fun j hj => (hlits_all j hj).1) (fun p_nsz => _) (fun nsz_p1 _ h3_p1 => ?_)
    c0_hstraight; c0_hstep_np
    · c0_hstraight; exact hret_false_id
    · have hact_ge : 3 ≤ 1 + otfsActCnt s.core cref.toNat old_sz := by
        have hc' : ¬ nsz_p1.toNat < (3#32 : BitVec 32).toNat := by c0_bound
        exact h3_p1 (Nat.le_of_not_lt hc')
      have h4_old : 4 ≤ old_sz := by have := otfsActCnt_le s.core cref.toNat old_sz; omega
      clear hc
      refine wp_loop_inv (ts := [i32, i32, i32])
        (fun (i_v, bl_v, l1_v, ()) m1 => m1 = m ∧ ∃ i_nat : Nat, 2 ≤ i_nat ∧ i_nat ≤ old_sz ∧
          i_v = BitVec.ofNat 32 i_nat ∧ (bl_v.toNat, l1_v) = otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip i_nat)
        (fun (i_v, _, _, ()) _ => old_sz - i_v.toNat) ?_ ?_
      · intro J0 hL0; c0_hstraight; exact hL0 (2#32, 0#32, uip, ()) m ⟨rfl, 2, Nat.le_refl _, by omega, rfl, by simp [otfsBest]⟩
      · rintro J0 ⟨i_v, bl_v, l1_v, ⟨⟩⟩ m1 ⟨hm1, i_nat, hi2, hile, rfl, hbest⟩ hL0; subst m1
        have hi_32 : (BitVec.ofNat 32 i_nat).toNat = i_nat := bv32_ofNat_toNat (by omega)
        have hold_32 : (BitVec.ofNat 32 old_sz).toNat = old_sz := bv32_ofNat_toNat (by omega)
        c0_hstraight; c0_hstep_np
        · have hilt : i_nat < old_sz := by
            have hc' : (BitVec.ofNat 32 i_nat).toNat < (BitVec.ofNat 32 old_sz).toNat := by c0_bound
            rwa [hi_32, hold_32] at hc'
          obtain ⟨hz_idx, hidx_bd⟩ := s13_otfs_ar_idx3_lt_len hcap har_len h3o hilt
          have har_bd : cref.toNat + 3 + i_nat < s.core.arena.length := by rw [har_len]; omega
          let idx := (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth 64).toNat
          have hot_eq : s.core.arena[idx]'hidx_bd = s.core.arena[cref.toNat + 3 + i_nat]'har_bd := getElem_eq_of_idx hz_idx
          have hv_bd : (s.core.arena[cref.toNat + 3 + i_nat]'har_bd).toNat / 2 < s.core.lvl.length := by
            have := (hlits_all i_nat hilt).1; rw [List.getElem?_eq_getElem har_bd, Option.getD_some] at this; rw [hlvl_len]; omega
          have hlvl_bd : (BitVec.setWidth 64 ((s.core.arena[idx]'hidx_bd) >>> 1#32)).toNat < s.core.lvl.length := by
            rw [otfs_bv32_lshr1_zext_toNat, hot_eq]; exact hv_bd
          have hlvl_bd' : (s.core.arena[idx]'hidx_bd).toNat / 2 < s.core.lvl.length := by rw [hot_eq]; exact hv_bd
          have hi1_32 : BitVec.ofNat 32 i_nat + 1 = BitVec.ofNat 32 (i_nat + 1) := otfs_bv32_ofNat_add1 i_nat
          have hot_opt : s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32 = s.core.arena[idx]'hidx_bd := by
            rw [hot_eq, List.getElem?_eq_getElem har_bd, Option.getD_some]
          have hcl_opt : (s.core.lvl[(s.core.arena[idx]'hidx_bd).toNat / 2]'hlvl_bd').toNat =
              (s.core.lvl[(s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
            rw [hot_opt, List.getElem?_eq_getElem hlvl_bd', Option.getD_some]
          have hhc_ml : (cref.toNat + 3 + i_nat % 2 ^ 32) % 2 ^ 64 = idx := by
            dsimp only [idx]; rw [hz_idx, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hcl_bv_opt : (s.core.lvl[(BitVec.setWidth 64
                (s.core.arena[(cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth 64).toNat]'hidx_bd >>> 1#32)).toNat]'hlvl_bd).toNat =
              (s.core.lvl[(s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
            rw [otfs_lvl_lshr_eq s.core.lvl (s.core.arena[idx]'hidx_bd) hlvl_bd hlvl_bd', hcl_opt]
          clear hc; c0_hstraight
          refine wp_join_group (ts := [i32, i32]) (fun (bl', l1', ()) m2 =>
            m2 = m ∧ (bl'.toNat, l1') = otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip (i_nat + 1)) ?_ ?_
          · rintro J1 ⟨bl', l1', ⟨⟩⟩ m2 ⟨hm2, hb'⟩; subst m2; c0_hstraight
            exact hL0 (_, bl', l1', ()) m (by dsimp only; rw [hi1_32, bv32_ofNat_toNat (by omega), hi_32]; omega)
              ⟨rfl, i_nat + 1, by omega, by omega, hi1_32, hb'⟩
          · intro J1 hJ1; c0_hstraight; c0_hstep_np
            · have hlt_cl : bl_v.toNat < (s.core.lvl[(s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
                rw [← hcl_opt, ← otfs_lvl_idx_eq _ hidx_bd _ hlvl_bd' hhc_ml]; exact hc
              c0_hstraight; refine hJ1 (_, _, ()) m ⟨rfl, ?_⟩
              rw [otfsBest, ite_eq_right (by omega)]; dsimp only; rw [← hbest, ite_eq_left hlt_cl]
              exact Prod.ext hcl_bv_opt hot_opt.symm
            · have hle_cl : ¬ bl_v.toNat < (s.core.lvl[(s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
                rw [← hcl_opt, ← otfs_lvl_idx_eq _ hidx_bd _ hlvl_bd' hhc_ml]; exact hc
              c0_hstraight; refine hJ1 (_, _, ()) m ⟨rfl, ?_⟩
              rw [otfsBest, ite_eq_right (by omega)]; dsimp only; rw [← hbest, ite_eq_right hle_cl]
        · have heq_ml : i_nat = old_sz := by
            have hc' : ¬ (BitVec.ofNat 32 i_nat).toNat < (BitVec.ofNat 32 old_sz).toNat := by c0_bound
            rw [hi_32, hold_32] at hc'; omega
          clear hc; subst heq_ml; c0_hstraight; let l1 := l1_v
          have hc_best := otfsBest_pos s.core.lvl s.core.arena (cref.toNat + 3) uip old_sz
          obtain ⟨j_act, hj_2, hj_lt, hj_pos⟩ := otfsActCnt_pos_ex (by omega : 1 ≤ otfsActCnt s.core cref.toNat old_sz)
          have hbl_eq_b : bl_v.toNat = (otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip old_sz).1 := congrArg Prod.fst hbest
          have hl1_eq_b : l1_v = (otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip old_sz).2 := congrArg Prod.snd hbest
          have hbl_pos : 0 < bl_v.toNat := by rw [hbl_eq_b]; exact hc_best.2 j_act hj_2 hj_lt hj_pos
          obtain ⟨j_win, hjw2, hjw_lt, hl1_win⟩ := hc_best.1 (by rw [← hbl_eq_b]; exact hbl_pos)
          have hl1_win' : l1 = s.core.arena[cref.toNat + 3 + j_win]?.getD 0#32 := hl1_eq_b.trans hl1_win
          have hl1_lt : l1.toNat < 2 * s.core.cur_vars := by rw [hl1_win']; exact (hlits_all j_win hjw_lt).1
          have hnodup_j : ∀ j1 j2, j1 < old_sz → j2 < old_sz → j1 ≠ j2 →
              s.core.arena[cref.toNat + 3 + j1]?.getD 0#32 ≠ s.core.arena[cref.toNat + 3 + j2]?.getD 0#32 := fun j1 j2 hj1 hj2 hne heq => by
            let raw := (s.core.arena.drop (cref.toNat + 3)).take old_sz
            have hrl : raw.length = old_sz := by simp [raw, List.length_take, List.length_drop, har_len]; omega
            have hrw : ∀ j (hj : j < old_sz), raw[j]'(hrl ▸ hj) = s.core.arena[cref.toNat + 3 + j]?.getD 0#32 := fun j hj => by
              simp [raw, List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem (by rw [har_len]; omega : cref.toNat + 3 + j < s.core.arena.length)]
            exact hne (nodup_map_getElem_inj (fun l : BitVec 32 => l.toNat / 2) (hrl ▸ hj1) (hrl ▸ hj2)
              (by simpa [fullArenaClauseLits, fullArenaClauseLitsCore, raw, List.map_map, Function.comp_def, old_sz] using hnd cref.toNat hcref hng)
              (by rw [hrw j1 hj1, hrw j2 hj2, heq]))
          have hl1_ne_01 : l1 ≠ l0 ∧ l1 ≠ uip := by
            have hne0 : l1 ≠ s.core.arena[cref.toNat + 3]?.getD 0#32 := by rw [hl1_win']; exact hnodup_j j_win 0 hjw_lt (by omega) (by omega)
            have hne1 : l1 ≠ s.core.arena[cref.toNat + 4]?.getD 0#32 := by rw [hl1_win']; exact hnodup_j j_win 1 hjw_lt (by omega) (by omega)
            rcases hs01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hne0, hne1⟩
            · exact ⟨hne1, hne0⟩
          have hc_not_l1 : cref.toNat ∉
              (watchLargePairs s.core.wstk (fullWatchOffCore s.core l1.toNat) (fullWatchSizeCore s.core l1.toNat)).map (·.2.toNat) := by
            intro hm_l1; obtain ⟨pr, hpr, hpeq⟩ := List.mem_map.mp hm_l1
            rcases ((hwl0 hdm l1.toNat hl1_lt).2 pr hpr).2.2 rfl
                (by rw [hpeq]; exact hng) with h3_eq | h4_eq
            · rw [hpeq] at h3_eq; rcases hs01 with ⟨hl0_e, _⟩ | ⟨_, hu_e⟩
              · exact hl1_ne_01.1 (BitVec.eq_of_toNat_eq (by rw [← h3_eq, hl0_e]))
              · exact hl1_ne_01.2 (BitVec.eq_of_toNat_eq (by rw [← h3_eq, hu_e]))
            · rw [hpeq] at h4_eq; rcases hs01 with ⟨_, hu_e⟩ | ⟨hl0_e, _⟩
              · exact hl1_ne_01.2 (BitVec.eq_of_toNat_eq (by rw [← h4_eq, hu_e]))
              · exact hl1_ne_01.1 (BitVec.eq_of_toNat_eq (by rw [← h4_eq, hl0_e]))
          refine wp_join_group (ts := [])
            (fun _ ml_d => ∃ s_d wv_d ws_d wl_d wu_d wso_d,
              s_d.core = { s.core with wvec := wv_d, wstk := ws_d, wlen := wl_d, wusable := wu_d } ∧
              s_d.scratch = { s.scratch with wsort := wso_d } ∧ s_d.LengthsOk c ∧ ModeWatchesInv F_cur s_d.core ∧
              (∀ l < 2 * s.core.cur_vars, fullWatchSize s_d l = fullWatchSize s l ∧
                ∀ k < fullWatchSize s l, s_d.core.wstk[fullWatchOff s_d l + k]? = s.core.wstk[fullWatchOff s l + k]?) ∧
              (FullMem c s_d ⋆ R) ml_d) ?_ ?_
          · intro Js_e _ ml_d ⟨s_d, wv_d, ws_d, wl_d, wu_d, wso_d, hsd_c, hsd_sc, hsd_len, hmw_d, hpr_d, hml_d⟩
            c0_hstraight
            have hsub_d : s.core.dense_mode = 0#64 → ∀ l < 2 * s.core.cur_vars,
                (watchLargePairs ws_d (fullWatchOffCore s_d.core l) (fullWatchSizeCore s_d.core l)).Sublist
                  (watchLargePairs s.core.wstk (fullWatchOffCore s.core l) (fullWatchSizeCore s.core l)) := fun _ l hl => by
              rw [show fullWatchSizeCore s_d.core l = fullWatchSizeCore s.core l by
                  simpa [fullWatchSize, fullWatchSizeCore, hsd_c] using (hpr_d l hl).1,
                watchLargePairs_congr (w1 := ws_d) (w2 := s.core.wstk)
                  (p1 := fullWatchOffCore s_d.core l) (p2 := fullWatchOffCore s.core l) fun k hk => by
                    simpa [fullWatchOff, fullWatchOffCore, hsd_c] using (hpr_d l hl).2 k hk]
              exact List.Sublist.refl _
            obtain ⟨hw_d, hnd_d⟩ := s13_otfs_cut_nd_of_watch_eq hw hnd hsd_c hmw_d hsub_d
            have hmw_d' : WatchesInv F_cur s_d.core := by simpa only [ModeWatchesInv, hsd_c, hdm, ↓reduceIte] using hmw_d
            refine wp_call_of_spec _ _ (hPush _ _ _ _ ?_); dsimp only [vals, Arg.val]
            refine ⟨c, s_d, R, rfl, hsd_len, hmw_d'.layout, fun h => absurd h (by decide),
              fun _ => ⟨fun h => by have h31 := congrArg (fun v : BitVec 32 => v.getLsbD 31) h; simp at h31,
                fun h => by have := congrArg BitVec.toNat h; simp at this; omega⟩,
              hml_d, fun ok_p wv1 ws1 wl1 wu1 wso1 m1 hs1_len hlay1 hother1 hok1T hok1F hm1 => ?_⟩
            let s1 : FullState := { s_d with core := { s_d.core with wvec := wv1, wstk := ws1, wlen := wl1, wusable := wu1 }, scratch := { s_d.scratch with wsort := wso1 } }
            have hs1_c : s1.core = { s.core with wvec := wv1, wstk := ws1, wlen := wl1, wusable := wu1 } := by dsimp only [s1]; rw [hsd_c]
            have hs1_sc : s1.scratch = { s.scratch with wsort := wso1 } := by dsimp only [s1]; rw [hsd_sc]
            by_cases hok1 : ok_p = true
            · subst hok1; obtain ⟨hl1_lt', _, hsz1, hpres1, hw0_1, hw1_1⟩ := hok1T rfl
              have hw0_and : (l0 &&& 2147483647#32) &&& 2147483648#32 = 0#32 := by
                rw [BitVec.and_assoc, show (2147483647#32 &&& 2147483648#32 : BitVec 32) = 0#32 from rfl, BitVec.and_zero]
              have hcref_s1 : cref.toNat ∈ fullArenaClauseRefsCore s1.core := by rw [hs1_c]; exact hcref
              have hmw1 : ModeWatchesInv F_cur s1.core := by
                refine fullWatchPush_preserves_modeWatchesInv (ok := true) hmw_d hlay1 rfl rfl
                  (fun _ h => by simpa only [fullArenaClauseRefsCore, s1] using h) (fun hc => absurd hc (by decide))
                  (fun _ => ⟨hw0_and, fun hd => absurd (by simpa [hsd_c] using hdm) hd,
                    by have h := hcap; rw [← har_len] at h; omega, hcref_s1⟩)
                  (fun l hl hne => by simpa only [fullWatchSize, fullWatchOff, fullWatchSizeCore, fullWatchOffCore, s1] using hother1 l hl hne)
                  (fun _ => ⟨hl1_lt', Or.inr rfl, hsz1, hpres1, hw0_1, fun _ => hw1_1 rfl⟩) (fun hc => absurd hc (by decide))
              have hs1_bcp : FullBcpExceptInv s1.core cref.toNat := by
                have hb_d := hw_d.bcp_ok
                refine ⟨fun r hr hng' _ => hb_d.srch_ok r (by unfold fullArenaClauseRefsCore at hr ⊢; simpa [hs1_c, hsd_c] using hr)
                  (by unfold fullArenaClauseGarbCore fullArenaHdrCore at hng' ⊢; simpa [hs1_c, hsd_c] using hng'), fun hdm' l hl => ?_⟩
                have hl_d : l < 2 * s_d.core.cur_vars := by simpa [hs1_c, hsd_c] using hl
                have hprev := hb_d.watch_ok (by simpa [hs1_c, hsd_c] using hdm') l hl_d
                by_cases hll1 : l = l1.toNat
                · subst hll1
                  have hws0 := hmw_d'.slices _ (by rw [hsd_c]; exact hl1_lt)
                  have hpres1' : ∀ idx < fullWatchSizeCore s_d.core l1.toNat,
                      ws1[fullWatchOffCore s1.core l1.toNat + idx]? = s_d.core.wstk[fullWatchOffCore s_d.core l1.toNat + idx]? := by
                    simpa [s1, fullWatchOff, fullWatchOffCore, fullWatchSize, fullWatchSizeCore] using hpres1
                  have ha := watchLargePairs_append (k := { s_d.core with wstk := ws1 }) (p := fullWatchOffCore s1.core l1.toNat)
                    (n1 := fullWatchSizeCore s_d.core l1.toNat) (n2 := 2) (fullWatchSlice_relocate (k := s_d.core)
                      (k' := { s_d.core with wstk := ws1 }) (CNF.entails_refl _) (Nat.le_refl _) (fun _ r => r) hpres1' hws0)
                  have heq_p : watchLargePairs s1.core.wstk (fullWatchOffCore s1.core l1.toNat) (fullWatchSizeCore s1.core l1.toNat) =
                      watchLargePairs s_d.core.wstk (fullWatchOffCore s_d.core l1.toNat) (fullWatchSizeCore s_d.core l1.toNat) ++
                        [(l0 &&& 2147483647#32, cref)] := by
                    change watchLargePairs ws1 (fullWatchOffCore s1.core l1.toNat) (fullWatchSizeCore s1.core l1.toNat) = _
                    rw [show fullWatchSizeCore s1.core l1.toNat = fullWatchSizeCore s_d.core l1.toNat + 2 by
                        simpa [s1, fullWatchSize, fullWatchSizeCore] using hsz1, ha, watchLargePairs_congr hpres1']
                    have hw0_1' : ws1[fullWatchOffCore s1.core l1.toNat + fullWatchSizeCore s_d.core l1.toNat]? = some (l0 &&& 2147483647#32) := by
                      simpa [s1, fullWatchOff, fullWatchOffCore, fullWatchSize, fullWatchSizeCore] using hw0_1
                    have hw1_1' : ws1[fullWatchOffCore s1.core l1.toNat + fullWatchSizeCore s_d.core l1.toNat + 1]? = some cref := by
                      simpa [s1, fullWatchOff, fullWatchOffCore, fullWatchSize, fullWatchSizeCore] using hw1_1 rfl
                    simp [watchLargePairs, hw0_1', hw1_1', hw0_and]
                  have hnot_d : cref.toNat ∉ (watchLargePairs s_d.core.wstk (fullWatchOffCore s_d.core l1.toNat) (fullWatchSizeCore s_d.core l1.toNat)).map (·.2.toNat) := by
                    rw [show fullWatchSizeCore s_d.core l1.toNat = fullWatchSizeCore s.core l1.toNat by
                        simpa [fullWatchSize, fullWatchSizeCore, hsd_c] using (hpr_d l1.toNat hl1_lt).1,
                      watchLargePairs_congr (w1 := s_d.core.wstk) (w2 := s.core.wstk)
                        (p1 := fullWatchOffCore s_d.core l1.toNat) (p2 := fullWatchOffCore s.core l1.toNat) fun k hk => by
                          simpa [fullWatchOff, fullWatchOffCore, hsd_c] using (hpr_d l1.toNat hl1_lt).2 k hk]; exact hc_not_l1
                  rw [heq_p]; refine ⟨by rw [List.map_append, List.nodup_append]; exact ⟨hprev.1, by simp, fun a ha b hb => by simp at hb; subst hb; rintro rfl; exact hnot_d ha⟩, fun pr hmem => ?_⟩
                  rcases List.mem_append.mp hmem with hm0 | hm1
                  · have hp := hprev.2 pr hm0
                    exact ⟨by simpa [hs1_c, hsd_c] using hp.1,
                      by simpa [fullArenaClauseRefsCore, hs1_c, hsd_c] using hp.2.1,
                      fun _ ho hng' => by
                        simpa [hs1_c, hsd_c] using hp.2.2 (by simpa [hs1_c, hsd_c] using ho)
                          (by simpa [fullArenaClauseGarbCore, fullArenaHdrCore, hs1_c, hsd_c]
                            using hng')⟩
                  · rw [List.mem_singleton.mp hm1]
                    exact ⟨by simpa [hs1_c] using Nat.lt_of_le_of_lt Nat.and_le_left hl0_bd.1,
                      hcref_s1, fun hne _ _ => absurd rfl hne⟩
                · obtain ⟨hsz', hslice'⟩ := hother1 l hl_d hll1
                  have heq_p :
                      watchLargePairs s1.core.wstk (fullWatchOffCore s1.core l)
                        (fullWatchSizeCore s1.core l) =
                      watchLargePairs s_d.core.wstk (fullWatchOffCore s_d.core l)
                        (fullWatchSizeCore s_d.core l) := by
                    rw [show fullWatchSizeCore s1.core l = fullWatchSizeCore s_d.core l by
                      simpa [s1, fullWatchSize, fullWatchSizeCore] using hsz']
                    exact watchLargePairs_congr
                      (by simpa [s1, fullWatchOff, fullWatchOffCore] using hslice')
                  rw [heq_p]; refine ⟨hprev.1, fun pr hmem => ?_⟩; have hp := hprev.2 pr hmem
                  exact ⟨by simpa [hs1_c, hsd_c] using hp.1,
                    by simpa [fullArenaClauseRefsCore, hs1_c, hsd_c] using hp.2.1,
                    fun _ ho hng' => by
                      simpa [hs1_c, hsd_c] using hp.2.2 (by simpa [hs1_c, hsd_c] using ho)
                        (by simpa [fullArenaClauseGarbCore, fullArenaHdrCore, hs1_c, hsd_c]
                          using hng')⟩
              have hsub1_s : ∀ l < 2 * s.core.cur_vars,
                  ∀ pr ∈ watchLargePairs s1.core.wstk
                      (fullWatchOffCore s1.core l) (fullWatchSizeCore s1.core l),
                    pr.2.toNat ≠ cref.toNat →
                    pr ∈ watchLargePairs s.core.wstk
                      (fullWatchOffCore s.core l) (fullWatchSizeCore s.core l) :=
                  fun l hl pr hpr hne => by
                have hl_d : l < 2 * s_d.core.cur_vars := by simpa [hsd_c] using hl
                have hpr_d_mem : pr ∈ watchLargePairs s_d.core.wstk
                    (fullWatchOffCore s_d.core l) (fullWatchSizeCore s_d.core l) := by
                  by_cases hll1 : l = l1.toNat
                  · subst hll1
                    have hws0 := hmw_d'.slices _ (by rw [hsd_c]; exact hl1_lt)
                    have hpres1' : ∀ idx < fullWatchSizeCore s_d.core l1.toNat,
                        ws1[fullWatchOffCore s1.core l1.toNat + idx]? =
                          s_d.core.wstk[fullWatchOffCore s_d.core l1.toNat + idx]? := by
                      simpa [s1, fullWatchOff, fullWatchOffCore,
                        fullWatchSize, fullWatchSizeCore] using hpres1
                    have ha := watchLargePairs_append (k := { s_d.core with wstk := ws1 })
                      (p := fullWatchOffCore s1.core l1.toNat)
                      (n1 := fullWatchSizeCore s_d.core l1.toNat) (n2 := 2)
                      (fullWatchSlice_relocate (k := s_d.core) (k' := { s_d.core with wstk := ws1 })
                        (CNF.entails_refl _) (Nat.le_refl _) (fun _ r => r) hpres1' hws0)
                    have hw0_1' :
                        ws1[fullWatchOffCore s1.core l1.toNat +
                            fullWatchSizeCore s_d.core l1.toNat]? =
                          some (l0 &&& 2147483647#32) := by
                      simpa [s1, fullWatchOff, fullWatchOffCore,
                        fullWatchSize, fullWatchSizeCore] using hw0_1
                    have hw1_1' :
                        ws1[fullWatchOffCore s1.core l1.toNat +
                            fullWatchSizeCore s_d.core l1.toNat + 1]? =
                          some cref := by
                      simpa [s1, fullWatchOff, fullWatchOffCore,
                        fullWatchSize, fullWatchSizeCore] using hw1_1 rfl
                    have heq_p :
                        watchLargePairs s1.core.wstk (fullWatchOffCore s1.core l1.toNat)
                          (fullWatchSizeCore s1.core l1.toNat) =
                        watchLargePairs s_d.core.wstk (fullWatchOffCore s_d.core l1.toNat)
                          (fullWatchSizeCore s_d.core l1.toNat) ++
                          [(l0 &&& 2147483647#32, cref)] := by
                      change watchLargePairs ws1 (fullWatchOffCore s1.core l1.toNat)
                        (fullWatchSizeCore s1.core l1.toNat) = _
                      rw [show fullWatchSizeCore s1.core l1.toNat =
                            fullWatchSizeCore s_d.core l1.toNat + 2 by
                          simpa [s1, fullWatchSize, fullWatchSizeCore] using hsz1,
                        ha, watchLargePairs_congr hpres1']
                      simp [watchLargePairs, hw0_1', hw1_1', hw0_and]
                    rw [heq_p] at hpr
                    rcases List.mem_append.mp hpr with hm | hm
                    · exact hm
                    · rw [List.mem_singleton.mp hm] at hne; exact absurd rfl hne
                  · obtain ⟨hsz', hslice'⟩ := hother1 l hl_d hll1
                    have heq_p :
                        watchLargePairs s1.core.wstk (fullWatchOffCore s1.core l)
                          (fullWatchSizeCore s1.core l) =
                        watchLargePairs s_d.core.wstk (fullWatchOffCore s_d.core l)
                          (fullWatchSizeCore s_d.core l) := by
                      rw [show fullWatchSizeCore s1.core l = fullWatchSizeCore s_d.core l by
                        simpa [s1, fullWatchSize, fullWatchSizeCore] using hsz']
                      exact watchLargePairs_congr
                        (by simpa [s1, fullWatchOff, fullWatchOffCore] using hslice')
                    rwa [← heq_p]
                rwa [show fullWatchSizeCore s_d.core l = fullWatchSizeCore s.core l by
                    simpa [fullWatchSize, fullWatchSizeCore, hsd_c] using (hpr_d l hl).1,
                  watchLargePairs_congr (w1 := s_d.core.wstk) (w2 := s.core.wstk)
                    (p1 := fullWatchOffCore s_d.core l)
                    (p2 := fullWatchOffCore s.core l) fun k hk => by
                      simpa [fullWatchOff, fullWatchOffCore, hsd_c] using
                        (hpr_d l hl).2 k hk] at hpr_d_mem
              have hw_s1 : FullWitnessCutMid c F0 F_cur cut cref.toNat s1.core := by
                obtain ⟨k0, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, har, _, hrefs, hp, _⟩ := fcut_toMid hw_d cref.toNat
                exact ⟨k0, h0, by simpa [s1] using h1, by simpa [s1] using h2, by simpa [s1] using h3, by simpa [s1] using h4,
                  by simpa [s1] using h5, by simpa [s1] using h6, by simpa [s1] using h7, by simpa [s1] using h8,
                  by simpa [s1] using h9, by simpa [s1] using h10, by simpa [s1] using h11, by simpa [s1] using h12,
                  by simpa [s1] using h13, ⟨har.len_ok, har.refs_wf, har.shrk_term, har.lits_lt, har.entails⟩, hmw1,
                  by simpa [fullArenaClauseRefsCore, s1] using hrefs,
                  fun r hr => by simpa only [s1, fullArenaClauseGarbCore, fullArenaHdrCore, fullArenaClauseLitsCore, fullArenaClauseSizeCore] using hp r hr, hs1_bcp⟩
              have hcr3_bd1 : (cref.setWidth 64 + 3#64).toNat < s1.core.arena.length := by rw [hs1_c, hcr3_z, har_len]; omega
              have hcr4_bd1 : (cref.setWidth 64 + 3#64 + 1#64).toNat < (s1.core.arena.set (cref.setWidth 64 + 3#64).toNat l0).length := by
                rw [List.length_set, hs1_c, hcr4_z, har_len]; omega
              let ar1 := (s.core.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip
              let s_sw : FullState := { s1 with core := { s1.core with arena := ar1 } }
              have har1_eq : ((s1.core.arena.set (cref.setWidth 64 + 3#64).toNat l0).set (cref.setWidth 64 + 3#64 + 1#64).toNat uip) = ar1 := by
                dsimp only [ar1]; rw [hs1_c, hcr3_z, hcr4_z]
              obtain ⟨hs_sw_len, hw_sw', hnd_sw', hmw_sw', hrefs_sw, hng_sw⟩ :=
                s13_otfs_swap01_sw_ok hw_s1 hnd_d hs1_len hs1_c har_len hcref hng hdm hs01
              c0_hstep_np
              · c0_hstraight; refine wp_call_of_spec _ _ (hUnw _ _ _ _ ?_); dsimp only [vals, Arg.val]
                refine ⟨c, s_sw, R, rfl, hs_sw_len, hmw_sw'.layout, by dsimp only [s_sw]; rw [← har1_eq]; exact (by assumption),
                  fun wv2 ws2 wu2 m2 hs2_len hlay2 hmw2 hsub2 huw2 hm2 => ?_⟩
                let s2 : FullState := { s_sw with core := { s_sw.core with wvec := wv2, wstk := ws2, wusable := wu2 } }
                have hs2_c : s2.core = { s.core with wvec := wv2, wstk := ws2, wlen := wl1, wusable := wu2, arena := ar1 } := by
                  dsimp only [s2, s_sw]; rw [hs1_c]
                have hs2_sc : s2.scratch = { s.scratch with wsort := wso1 } := by dsimp only [s2, s_sw]; rw [hs1_sc]
                have hmw_sw_m : ModeWatchesInv F_cur s_sw.core := fcutMid_watches hw_sw'
                obtain ⟨hw2, hnd2⟩ := s13_otfs_cutMid_nd_of_watch_eq hw_sw' hnd_sw' rfl (hmw2 F_cur hmw_sw_m)
                  (fun hd l hl => by simpa [s2, fullWatchOff, fullWatchOffCore, fullWatchSize, fullWatchSizeCore] using hsub2 hd F_cur hmw_sw' l hl)
                have hsub2_s : ∀ l < 2 * s.core.cur_vars,
                    ∀ pr ∈ watchLargePairs s2.core.wstk
                        (fullWatchOffCore s2.core l) (fullWatchSizeCore s2.core l),
                      pr.2.toNat ≠ cref.toNat →
                      pr ∈ watchLargePairs s.core.wstk
                        (fullWatchOffCore s.core l) (fullWatchSizeCore s.core l) := by
                  intro l hl pr hpr hne
                  have hdm_sw : s_sw.core.dense_mode = 0#64 := by
                    dsimp only [s_sw]; rw [hs1_c]; exact hdm
                  have hl_sw : l < 2 * s_sw.core.cur_vars := by
                    dsimp only [s_sw]; rw [hs1_c]; exact hl
                  have hsub_l :
                      (watchLargePairs s2.core.wstk (fullWatchOffCore s2.core l)
                        (fullWatchSizeCore s2.core l)).Sublist
                      (watchLargePairs s1.core.wstk (fullWatchOffCore s1.core l)
                        (fullWatchSizeCore s1.core l)) := by
                    simpa only [s2, s_sw, fullWatchOff, fullWatchOffCore,
                      fullWatchSize, fullWatchSizeCore] using hsub2 hdm_sw F_cur hmw_sw' l hl_sw
                  exact hsub1_s l hl pr (hsub_l.subset hpr) hne
                have hs_sw_c : s_sw.core = { s.core with wvec := wv1, wstk := ws1, wlen := wl1, wusable := wu1, arena := s_sw.core.arena } := by
                  dsimp only [s_sw]; rw [hs1_c]
                have hcref_sw : cref.toNat ∈ fullArenaClauseRefsCore s_sw.core := by
                  change cref.toNat ∈ fullArenaClauseRefs s_sw; rw [hrefs_sw]; change cref.toNat ∈ fullArenaClauseRefsCore s1.core; exact hcref_s1
                have hwf_sw := (fcutMid_arena hw_sw').refs_wf cref.toNat hcref_sw
                have hc_s2_only01 : ∀ l < 2 * s2.core.cur_vars, ∀ pr ∈ watchLargePairs s2.core.wstk
                    (fullWatchOffCore s2.core l) (fullWatchSizeCore s2.core l), pr.2.toNat = cref.toNat → l = l0.toNat ∨ l = l1.toNat := by
                  intro l hl pr hpr hpeq
                  by_cases h0 : l = l0.toNat; · exact Or.inl h0
                  by_cases h1 : l = l1.toNat; · exact Or.inr h1
                  exfalso; have hl_s : l < 2 * s.core.cur_vars := by rw [hs2_c] at hl; exact hl
                  by_cases hu : l = uip.toNat
                  · subst hu
                    have hu_nd := ((fcutMid_bcp hw_sw').2 (by simpa [s_sw, hs1_c] using hdm) uip.toNat (by simpa [s_sw, hs1_c] using huip_lt)).1
                    have hcr_lt30 : cref.toNat < 1073741824 := by
                      have := hwf_sw.2.1; have := hwf_sw.2.2.1; have := hwf_sw.2.2.2.1
                      have := hlen.core_ok.arena_len_le; have := c.harena; unfold dimacsBound at *
                      rw [show s_sw.core.arena_len = s.core.arena_len by rw [hs_sw_c]] at *; omega
                    have hcr30 : cref &&& 3221225472#32 = 0#32 := BitVec.eq_of_getElem_eq fun i hi => by
                      rw [BitVec.getElem_and, BitVec.getElem_zero]
                      by_cases hi30 : i < 30
                      · rw [show (3221225472#32 : BitVec 32)[i]'hi = false from (by decide : ∀ k (hk : k < 32), k < 30 → (3221225472#32 : BitVec 32)[k]'hk = false) i hi hi30, Bool.and_false]
                      · rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hcr_lt30 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 30 ≤ i))), Bool.false_and]
                    exact huw2 (by simpa [s_sw, hs1_c] using huip_lt) hcr30
                      (by simpa [s_sw, hs1_c] using hdm) F_cur hmw_sw' (by simpa [s_sw, fullWatchOff, fullWatchSize] using hu_nd)
                      pr (by simpa [s2, fullWatchOff, fullWatchSize] using hpr) (BitVec.eq_of_toNat_eq hpeq)
                  · have hpr_sw := (hsub2 (by simpa [s_sw, hs1_c] using hdm) F_cur hmw_sw' l
                      (by rw [hs_sw_c]; exact hl_s)).subset (by simpa [s2, fullWatchOff, fullWatchSize] using hpr)
                    obtain ⟨hsz1', hsl1'⟩ := hother1 l (by rw [hsd_c]; exact hl_s) h1
                    have hpr_d_mem : pr ∈ watchLargePairs s_d.core.wstk (fullWatchOffCore s_d.core l) (fullWatchSizeCore s_d.core l) := by
                      change pr ∈ watchLargePairs s1.core.wstk (fullWatchOffCore s1.core l) (fullWatchSizeCore s1.core l) at hpr_sw
                      rwa [show fullWatchSizeCore s1.core l = fullWatchSizeCore s_d.core l by simpa [s1, fullWatchSize, fullWatchSizeCore] using hsz1',
                        watchLargePairs_congr (w1 := s1.core.wstk) (w2 := s_d.core.wstk)
                          (p1 := fullWatchOffCore s1.core l) (p2 := fullWatchOffCore s_d.core l) (by simpa [s1, fullWatchOff, fullWatchOffCore] using hsl1')] at hpr_sw
                    have hpr_s : pr ∈ watchLargePairs s.core.wstk (fullWatchOffCore s.core l) (fullWatchSizeCore s.core l) := by
                      rwa [show fullWatchSizeCore s_d.core l = fullWatchSizeCore s.core l by simpa [fullWatchSize, fullWatchSizeCore, hsd_c] using (hpr_d l hl_s).1,
                        watchLargePairs_congr (w1 := s_d.core.wstk) (w2 := s.core.wstk)
                          (p1 := fullWatchOffCore s_d.core l) (p2 := fullWatchOffCore s.core l) fun k hk => by
                            simpa [fullWatchOff, fullWatchOffCore, hsd_c] using (hpr_d l hl_s).2 k hk] at hpr_d_mem
                    rcases ((hwl0 hdm l hl_s).2 pr hpr_s).2.2 rfl
                        (by rw [hpeq]; exact hng) with h3_eq | h4_eq
                    · rw [hpeq] at h3_eq; rcases hs01 with ⟨hl0_e, _⟩ | ⟨_, hu_e⟩
                      · exact h0 (by rw [← h3_eq, hl0_e])
                      · exact hu (by rw [← h3_eq, hu_e])
                    · rw [hpeq] at h4_eq; rcases hs01 with ⟨_, hu_e⟩ | ⟨hl0_e, _⟩
                      · exact hu (by rw [← h4_eq, hu_e])
                      · exact h0 (by rw [← h4_eq, hl0_e])
                obtain ⟨hrefs2, hng2⟩ := s13_otfs_s2_refs_ng hs1_c hs_sw_c hs2_c hrefs_sw hng_sw
                have har2_eq : s2.core.arena = ar1 := by rw [hs2_c]
                have hlvl2_eq : s2.core.lvl = s.core.lvl := by rw [hs2_c]
                have hcv2_eq : s2.core.cur_vars = s.core.cur_vars := by rw [hs2_c]
                have har2_len := hs2_len.core_ok.arena_len_arr; have hlvl2_len := hs2_len.core_ok.lvl_len
                obtain ⟨orig0, hinv0⟩ := s13_otfs_loop2_init har_len h3o h4_old hs01; dsimp only
                refine wp_loop_inv (ts := [i32, i32, i32, i32])
                  (fun (i_v, nsz_v, bp_v, bl_v, ()) m' => ∃ i_nat nsz bp ar_cur origMap,
                    i_v = BitVec.ofNat 32 i_nat ∧ nsz_v = BitVec.ofNat 32 nsz ∧ bp_v = BitVec.ofNat 32 bp ∧
                    (nsz = 1 → bp = 1 ∧ bl_v = 0#32) ∧ (2 ≤ nsz → 1 ≤ bp ∧ bp < nsz ∧ 0 < bl_v.toNat) ∧
                    bl_v.toNat = (otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip i_nat).1 ∧
                    (0 < bl_v.toNat → ar_cur[cref.toNat + 3 + bp]? = some (otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip i_nat).2) ∧
                    S13OtfsShrinkInv c s ar1 cref l0 uip old_sz (old_sz - i_nat) i_nat nsz ar_cur origMap ∧
                    (FullMem c { s2 with core := { s2.core with arena := ar_cur } } ⋆ R) m')
                  (fun (i_v, _, _, _, ()) _ => old_sz - i_v.toNat) ?_ ?_
                · intro J2 hL2; c0_hstraight
                  have hm0 : (FullMem c { s2 with core := { s2.core with arena := ar1 } } ⋆ R) m2 := by
                    have hs2_eta : { s2 with core := { s2.core with arena := ar1 } } = s2 :=
                      congrArg (fun a => { s2 with core := { s2.core with arena := a } }) har2_eq.symm
                    rw [hs2_eta]; exact hm2
                  exact hL2 (2#32, 1#32, 1#32, 0#32, ()) m2 ⟨2, 1, 1, ar1, orig0, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
                    fun h => absurd h (by omega), by simp [otfsBest], fun h => absurd h (Nat.lt_irrefl 0), hinv0, hm0⟩
                · rintro J2 ⟨i_v, nsz_v, bp_v, bl_v, ⟨⟩⟩ m2' ⟨i_nat, nsz, bp, ar_cur, origMap, rfl, rfl, rfl, hbp1, hbp2, hbl_eq, hbp_ar, hinv, hm2'⟩ hL2
                  have hinv_cp := hinv; obtain ⟨har_c, _, hi2, hile, hns1, _, _, _, _, _, _, _, hout⟩ := hinv
                  have hnsz_lt_i : nsz < i_nat ∨ (i_nat = 2 ∧ nsz = 1) := by have := otfsActCnt_le s.core cref.toNat i_nat; omega
                  have hi_32 : (BitVec.ofNat 32 i_nat).toNat = i_nat := bv32_ofNat_toNat (by omega)
                  have hns_32 : (BitVec.ofNat 32 nsz).toNat = nsz := bv32_ofNat_toNat (by omega)
                  have hold_32 : (BitVec.ofNat 32 old_sz).toNat = old_sz := bv32_ofNat_toNat (by omega)
                  have hbp_le : bp ≤ nsz := by rcases Nat.eq_or_lt_of_le hns1 with rfl | hgt; exact (hbp1 rfl).1 ▸ Nat.le_refl 1; exact Nat.le_of_lt (hbp2 hgt).2.1
                  have hbp_ge1 : 1 ≤ bp := by rcases Nat.eq_or_lt_of_le hns1 with rfl | hgt; exact (hbp1 rfl).1 ▸ Nat.le_refl 1; exact (hbp2 hgt).1
                  have hbp_32 : (BitVec.ofNat 32 bp).toNat = bp := bv32_ofNat_toNat (by omega)
                  c0_hstraight; c0_hstep_np
                  · have hilt : i_nat < old_sz := by
                      have hc' : (BitVec.ofNat 32 i_nat).toNat < (BitVec.ofNat 32 old_sz).toNat := by c0_bound
                      rwa [hi_32, hold_32] at hc'
                    have hnsz_lt_i' : nsz < i_nat := by omega
                    obtain ⟨hz_idx, hidx_bd⟩ := s13_otfs_ar_idx3_lt_len hcap har_c h3o hilt
                    have har_bd : cref.toNat + 3 + i_nat < s.core.arena.length := by rw [har_len]; omega
                    let idx := (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth 64).toNat
                    have hot_c_eq : ar_cur[idx]'hidx_bd = s.core.arena[cref.toNat + 3 + i_nat]'har_bd := by
                      dsimp only [idx]; rw [← Option.some_inj, ← List.getElem?_eq_getElem har_bd, ← List.getElem?_eq_getElem hidx_bd, hz_idx,
                        hout _ (Or.inr (by omega))]; dsimp only [ar1]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    have hv_bd : (s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2 < s.core.lvl.length := by
                      have := (hlits_all i_nat hilt).1; rw [hlvl_len]; omega
                    have hlvl_bd : (BitVec.setWidth 64 ((ar_cur[idx]'hidx_bd) >>> 1#32)).toNat < s2.core.lvl.length := by
                      rw [otfs_bv32_lshr1_zext_toNat, hot_c_eq, hlvl2_eq]; rw [List.getElem?_eq_getElem har_bd, Option.getD_some] at hv_bd; exact hv_bd
                    have hlvl_bd' : (ar_cur[idx]'hidx_bd).toNat / 2 < s2.core.lvl.length := by
                      rw [hot_c_eq, hlvl2_eq]; rw [List.getElem?_eq_getElem har_bd, Option.getD_some] at hv_bd; exact hv_bd
                    have hi1_32 : BitVec.ofNat 32 i_nat + 1 = BitVec.ofNat 32 (i_nat + 1) := otfs_bv32_ofNat_add1 i_nat
                    have hot_opt : s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32 = s.core.arena[cref.toNat + 3 + i_nat]'har_bd := by
                      rw [List.getElem?_eq_getElem har_bd, Option.getD_some]
                    have hcl_opt : (s2.core.lvl[(ar_cur[idx]'hidx_bd).toNat / 2]'hlvl_bd').toNat =
                        (s.core.lvl[(s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
                      symm; rw [hot_opt, ← hot_c_eq, ← hlvl2_eq, List.getElem?_eq_getElem hlvl_bd', Option.getD_some]
                    have hhc : (cref.toNat + 3 + i_nat % 2 ^ 32) % 2 ^ 64 = idx := by
                      dsimp only [idx]; rw [hz_idx, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                    have hcl_bv_opt : (s2.core.lvl[(BitVec.setWidth 64
                          (ar_cur[(cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth 64).toNat]'hidx_bd >>> 1#32)).toNat]'hlvl_bd).toNat =
                        (s.core.lvl[(s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
                      rw [otfs_lvl_lshr_eq s2.core.lvl (ar_cur[idx]'hidx_bd) hlvl_bd hlvl_bd', hcl_opt]
                    c0_hstraight
                    refine wp_join_group (ts := [i32, i32, i32])
                      (fun (nsz_next, bp_next, bl_next, ()) m3 => ∃ nsz' bp' ar' origMap',
                        nsz_next = BitVec.ofNat 32 nsz' ∧ bp_next = BitVec.ofNat 32 bp' ∧
                        (nsz' = 1 → bp' = 1 ∧ bl_next = 0#32) ∧ (2 ≤ nsz' → 1 ≤ bp' ∧ bp' < nsz' ∧ 0 < bl_next.toNat) ∧
                        bl_next.toNat = (otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip (i_nat + 1)).1 ∧
                        (0 < bl_next.toNat → ar'[cref.toNat + 3 + bp']? = some (otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip (i_nat + 1)).2) ∧
                        S13OtfsShrinkInv c s ar1 cref l0 uip old_sz (old_sz - (i_nat + 1)) (i_nat + 1) nsz' ar' origMap' ∧
                        (FullMem c { s2 with core := { s2.core with arena := ar' } } ⋆ R) m3) ?_ ?_
                    · rintro J3 ⟨nsz_next, bp_next, bl_next, ⟨⟩⟩ m3 ⟨nsz', bp', ar', origMap', hns', hbp', h1', h2', hbl', har', hinv', hm3⟩
                      c0_hstraight; exact hL2 (_, _, _, _, ()) m3 (by dsimp only; rw [hi1_32, bv32_ofNat_toNat (by omega), hi_32]; omega)
                        ⟨i_nat + 1, nsz', bp', ar', origMap', hi1_32, hns', hbp', h1', h2', hbl', har', hinv', hm3⟩
                    · intro J3 hJ3; c0_hstraight; c0_hstep_np
                      · have hpos0 : (0#32 : BitVec 32).toNat < (s2.core.lvl[(ar_cur[idx]'hidx_bd).toNat / 2]'hlvl_bd').toNat := by
                          rw [otfs_lvl_idx_eq _ hidx_bd _ hlvl_bd' hhc] at hc; exact hc
                        have hlv_pos := s13_otfs_p2_lv_pos har_bd hv_bd hlvl2_eq hot_c_eq hpos0
                        obtain ⟨hz_ns, hns_bd⟩ := s13_otfs_ar_idx3_lt_len hcap har_c h3o (j := nsz) (by omega)
                        let idx_ns := (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 nsz).setWidth 64).toNat
                        let ar_nxt := ar_cur.set (cref.toNat + 3 + nsz) (s.core.arena[cref.toNat + 3 + i_nat]'har_bd)
                        have har_set_eq : ar_cur.set idx_ns (ar_cur[idx]'hidx_bd) = ar_nxt := by dsimp only [idx_ns, ar_nxt]; rw [hz_ns, hot_c_eq]
                        have hstep := s13_otfs_shrink_loop_step har_len hinv_cp hilt h3o hlv_pos
                        c0_hstraight
                        refine wp_join_group (ts := [i32, i32])
                          (fun (bp_next, bl_next, ()) m3 => ∃ bp', bp_next = BitVec.ofNat 32 bp' ∧ 1 ≤ bp' ∧ bp' < nsz + 1 ∧
                            0 < bl_next.toNat ∧ bl_next.toNat = (otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip (i_nat + 1)).1 ∧
                            ar_nxt[cref.toNat + 3 + bp']? = some (otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip (i_nat + 1)).2 ∧
                            (FullMem c { s2 with core := { s2.core with arena := ar_nxt } } ⋆ R) m3) ?_ ?_
                        · rintro J4 ⟨bp_next, bl_next, ⟨⟩⟩ m3 ⟨bp', hbp', hge1', hlt', hpos', hbl', har', hm3⟩
                          c0_hstraight; exact hJ3 (_, _, _, ()) m3 ⟨nsz + 1, bp', ar_nxt, origMap ++ [i_nat], otfs_bv32_ofNat_add1 nsz, hbp',
                            fun h => absurd h (by omega), fun _ => ⟨hge1', hlt', hpos'⟩, hbl', fun _ => har', hstep, hm3⟩
                        · intro J4 hJ4; c0_hstraight; c0_hstep_np
                          · have hc_bv : bl_v.toNat < (s2.core.lvl[(BitVec.setWidth 64 ((ar_cur[idx]'hidx_bd) >>> 1#32)).toNat]'hlvl_bd).toNat := by
                              simpa only [otfs_lvl_lshr_eq _ _ hlvl_bd hlvl_bd', otfs_lvl_idx_eq _ hidx_bd _ hlvl_bd' hhc] using hc
                            have hcl_gt : bl_v.toNat < (s.core.lvl[(s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
                              rw [← hcl_bv_opt]; exact hc_bv
                            have hb_un : otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip (i_nat + 1) =
                                ((s.core.lvl[(s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat,
                                  s.core.arena[cref.toNat + 3 + i_nat]'har_bd) := by
                              rw [otfsBest, ite_eq_right (by omega)]; dsimp only; rw [← hbl_eq, ite_eq_left hcl_gt, hot_opt]
                            c0_hstraight
                            refine hJ4 (_, _, ()) _ ⟨nsz, rfl, hns1, Nat.lt_succ_self _,
                              by dsimp only; erw [hcl_bv_opt]; omega, by dsimp only; rw [hb_un]; exact hcl_bv_opt,
                              by rw [hb_un]; dsimp only [ar_nxt]; rw [List.getElem?_set_self (by rw [har_c]; omega)], by rw [← har_set_eq]; assumption⟩
                          · rcases Nat.eq_or_lt_of_le hns1 with rfl | hgt
                            · exfalso; obtain ⟨_, rfl⟩ := hbp1 rfl
                              exact (by rw [otfs_lvl_idx_eq _ hidx_bd _ hlvl_bd' hhc] at hc; exact hc :
                                ¬ (0#32 : BitVec 32).toNat < (s2.core.lvl[(ar_cur[idx]'hidx_bd).toNat / 2]'hlvl_bd').toNat) hpos0
                            · have hc_bv : ¬ bl_v.toNat < (s2.core.lvl[(BitVec.setWidth 64 ((ar_cur[idx]'hidx_bd) >>> 1#32)).toNat]'hlvl_bd).toNat := by
                                simpa only [otfs_lvl_lshr_eq _ _ hlvl_bd hlvl_bd', otfs_lvl_idx_eq _ hidx_bd _ hlvl_bd' hhc] using hc
                              have hcl_le : ¬ bl_v.toNat < (s.core.lvl[(s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
                                rw [← hcl_bv_opt]; exact hc_bv
                              have hb_un : otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip (i_nat + 1) = otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip i_nat := by
                                rw [otfsBest, ite_eq_right (by omega)]; dsimp only; rw [← hbl_eq, ite_eq_right hcl_le]
                              obtain ⟨hbp_1, hbp_n, hbl_p⟩ := hbp2 hgt; c0_hstraight
                              refine hJ4 (_, _, ()) _ ⟨bp, rfl, hbp_1, Nat.lt_succ_of_lt hbp_n, hbl_p, by rw [hb_un, hbl_eq],
                                by rw [hb_un]; dsimp only [ar_nxt]; rw [List.getElem?_set_ne (by omega)]; exact hbp_ar hbl_p, by rw [← har_set_eq]; assumption⟩
                      · have hzero0 : ¬ (0#32 : BitVec 32).toNat < (s2.core.lvl[(ar_cur[idx]'hidx_bd).toNat / 2]'hlvl_bd').toNat := by
                          rw [otfs_lvl_idx_eq _ hidx_bd _ hlvl_bd' hhc] at hc; exact hc
                        have hcl_z : (s.core.lvl[(s.core.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
                          rw [← hcl_opt]; exact Nat.eq_zero_of_not_pos hzero0
                        have hb_un : otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip (i_nat + 1) = otfsBest s.core.lvl s.core.arena (cref.toNat + 3) uip i_nat := by
                          rw [otfsBest, ite_eq_right (by omega)]; dsimp only; rw [hcl_z, ite_eq_right (Nat.not_lt_zero _)]
                        c0_hstraight
                        exact hJ3 (_, _, _, ()) m2' ⟨nsz, bp, ar_cur, origMap, rfl, rfl, hbp1, hbp2,
                          by rw [hb_un, hbl_eq], fun h => by rw [hb_un]; exact hbp_ar h,
                          s13_otfs_p2_skip_inv hinv_cp hilt har_bd hv_bd hlvl2_eq hot_c_eq hzero0, hm2'⟩
                  · have heq_old : i_nat = old_sz := by
                      have hc' : ¬ (BitVec.ofNat 32 i_nat).toNat < (BitVec.ofNat 32 old_sz).toNat := by c0_bound
                      rw [hi_32, hold_32] at hc'; omega
                    subst heq_old; dsimp only [ar1] at hinv_cp; rw [Nat.sub_self] at hinv_cp
                    obtain ⟨har_c, _, _, _, _, hnsz_act, hlm, hpw, hlt_m, h01, hcov, hmapeq, hout_cur⟩ := hinv_cp
                    have h3_nsz : 3 ≤ nsz := by omega
                    have hnsz_lt : nsz < old_sz := by omega
                    obtain ⟨hbp_ge1', hbp_lt', hbl_pos'⟩ := hbp2 (by omega)
                    have har_bp_l1 : ar_cur[cref.toNat + 3 + bp]? = some l1 := by dsimp only [l1]; rw [hbp_ar hbl_pos', ← hl1_eq_b]
                    obtain ⟨hhdr_cur, har1_2', har1_s2'⟩ := s13_otfs_hdr_prep har_len h3o rfl har2_eq hout_cur
                    refine s13_otfs_hdr_wp (R := R) (_l0 := l0) hs2_len hm2' har_len har_c hcap
                      h3o h4_old h3_nsz hnsz_lt (by rw [hcv2_eq]; exact huip_lt) hlits_all hcv2_eq hmapeq
                      (fun k hk => by rw [List.getElem?_eq_getElem (by rw [hlm]; exact hk), Option.getD_some]; exact hlt_m _ (List.getElem_mem _))
                      hout_cur har1_2' har1_s2' hhdr_cur _ (fun ml3 hpost_hdr => ?_)
                    obtain ⟨s3, _, _, ⟨ar3, fl3, hs3_eq⟩, hm3', hlen3, hw3, hnd3, hrefs3, _, hsz3,
                        hng3, hs3_l0, hs3_1, hs3_map, hsub3, hs3_out⟩ :=
                      s13_otfs_shrink_ok_of_hdrPost hlen hw hnd hs2_len hw2 hnd2 hcv2_eq (by rw [hs2_c]) (by rw [hs2_c]) hlvl2_eq (by rw [hs2_c]) (by rw [hs2_c])
                        hcref hng (hrefs2 ▸ hcref) hng2 rfl (by
                          change fullArenaClauseSizeCore s2.core cref.toNat = fullArenaClauseSizeCore s.core cref.toNat
                          unfold fullArenaClauseSizeCore; rw [hs2_c]; dsimp only [ar1]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
                        hiu_cut hiu_te ht_u hr_u hlu_eq hent_orig h3o h3_nsz hnsz_lt hlm hpw hlt_m h01 hcov hpost_hdr
                    have hcref3 : cref.toNat ∈ fullArenaClauseRefs s3 := by
                      change cref.toNat ∈ fullArenaClauseRefsCore s3.core; rw [hrefs3]; change cref.toNat ∈ fullArenaClauseRefs s2; rw [hrefs2]; exact hcref
                    have hs3_bp : s3.core.arena[cref.toNat + 3 + bp]? = some l1 := by rw [hs3_map bp hbp_lt', ← hmapeq bp hbp_lt']; exact har_bp_l1
                    refine s13_otfs_swap_wp hlen3 hw3 hnd3 hm3' hcap hcref3 hng3 hbp_ge1'
                      (by change bp < fullArenaClauseSizeCore s3.core cref.toNat; rw [hsz3]; exact hbp_lt') _
                      (fun s4 m4 ⟨ar4, hs4_eq⟩ hlen4 hw4_mid hnd4 hrefs4 hng4 hperm4 hs4_1 hs4_3
                          hs4_4 hs4_out hm4 => ?_)
                    have hl0_4 : l0.toNat < 2 * s4.core.cur_vars := by rw [hs4_eq, hs3_eq, hs2_c]; exact hl0_bd.1
                    have hdm4 : s4.core.dense_mode = 0#64 := by rw [hs4_eq, hs3_eq, hs2_c]; exact hdm
                    have hcref4 : cref.toNat ∈ fullArenaClauseRefs s4 := by rw [hrefs4]; exact hcref3
                    have hw4 : FullWitnessCutInv c F0 F_cur idx_u s4.core :=
                      fcutMid_to_fullWitnessCut hw4_mid
                        (fun _ _ => by rw [hs4_1.trans hs3_1, Option.getD_some, show (2#32 : BitVec 32).toNat = 2 from rfl]
                                       exact ⟨Nat.le_refl _, by have := (fcutMid_arena hw4_mid).refs_wf cref.toNat hcref4; omega⟩)
                        (fun _ _ l hl pr hpr hpeq => by
                          have hst : s4.core.wstk = s2.core.wstk := by rw [hs4_eq, hs3_eq]
                          have hwv : s4.core.wvec = s2.core.wvec := by rw [hs4_eq, hs3_eq]
                          have hcv42 : s4.core.cur_vars = s2.core.cur_vars := by rw [hs4_eq, hs3_eq]
                          rw [hst, show fullWatchOffCore s4.core l = fullWatchOffCore s2.core l by unfold fullWatchOffCore; rw [hwv],
                            show fullWatchSizeCore s4.core l = fullWatchSizeCore s2.core l by unfold fullWatchSizeCore; rw [hwv]] at hpr
                          rcases hc_s2_only01 l (hcv42 ▸ hl) pr hpr hpeq with rfl | rfl
                          · left; rw [hs4_3.trans hs3_l0, Option.getD_some]
                          · right; rw [hs4_4.trans hs3_bp, Option.getD_some])
                    have hwl4 : WatchLargePairs0 s4.core :=
                      s13_otfs_s4_watchLargePairs0 hw hwl0 hdm hcref hw4_mid
                        (hrefs4.trans (hrefs3.trans hrefs2))
                        (fun l hl pr hpr hne => by
                          have hst : s4.core.wstk = s2.core.wstk := by rw [hs4_eq, hs3_eq]
                          have hwv : s4.core.wvec = s2.core.wvec := by rw [hs4_eq, hs3_eq]
                          rw [hst,
                            show fullWatchOffCore s4.core l = fullWatchOffCore s2.core l by
                              unfold fullWatchOffCore; rw [hwv],
                            show fullWatchSizeCore s4.core l = fullWatchSizeCore s2.core l by
                              unfold fullWatchSizeCore; rw [hwv]] at hpr
                          exact hsub2_s l hl pr hpr hne)
                        (fun l hl pr hpr hpeq => by
                          have hst : s4.core.wstk = s2.core.wstk := by rw [hs4_eq, hs3_eq]
                          have hwv : s4.core.wvec = s2.core.wvec := by rw [hs4_eq, hs3_eq]
                          have hcv42 : s4.core.cur_vars = s2.core.cur_vars := by rw [hs4_eq, hs3_eq]
                          rw [hst,
                            show fullWatchOffCore s4.core l = fullWatchOffCore s2.core l by
                              unfold fullWatchOffCore; rw [hwv],
                            show fullWatchSizeCore s4.core l = fullWatchSizeCore s2.core l by
                              unfold fullWatchSizeCore; rw [hwv]] at hpr
                          exact hc_s2_only01 l (hcv42 ▸ hl) pr hpr hpeq)
                        (hs4_3.trans hs3_l0) (hs4_4.trans hs3_bp)
                        (fun i hi => by
                          have h1 := hs4_out i (hi.elim (fun h => Or.inl (by omega))
                            (fun h => Or.inr (by
                              change cref.toNat + 3 + fullArenaClauseSizeCore s3.core cref.toNat ≤ i
                              rw [hsz3]; omega)))
                          rw [h1, hs3_out i hi, har2_eq]; dsimp only [ar1]
                          rcases hi with h | h <;>
                            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
                        (by rw [hs4_eq, hs3_eq, hs2_c])
                    refine s13_otfs_loop4_wp hlen4 hw4 hwl4 hnd4 hdm4 hm4 hcap hcref4 hng4 hl0_4 ?_
                    intro wstk' otfs' m5 s5 hlen5 hw5 hwl5 hnd5 hrefs5 hng5 hlits5 hm5
                    exact s13_otfs_loop2_post_fin hlen hw hcref hng hiu_cut hiu_te ht_u hr_u
                      hs2_c hs2_sc hrefs2 hs3_eq hrefs3 hsub3 hs4_eq hrefs4 hperm4 rfl
                      hlen5 hw5 hwl5 hnd5 hrefs5 hng5 hlits5 hm5 hPost
              · exact absurd hc (by decide)
            · have hok1f : ok_p = false := Bool.eq_false_iff.mpr hok1; subst hok1f; obtain ⟨hother_l, _⟩ := hok1F rfl
              have hmw1 : ModeWatchesInv F_cur s1.core := by
                refine fullWstackDefrag_preserves_modeWatchesInv hmw_d hlay1 rfl rfl (fun _ h => by simpa only [fullArenaClauseRefsCore, s1] using h) fun l hl => ?_
                by_cases hll : l = l1.toNat
                · subst hll; simpa only [fullWatchSize, fullWatchOff, fullWatchSizeCore, fullWatchOffCore, s1] using hother_l hl
                · simpa only [fullWatchSize, fullWatchOff, fullWatchSizeCore, fullWatchOffCore, s1] using hother1 l hl hll
              have hsub1 : s.core.dense_mode = 0#64 → ∀ l < 2 * s.core.cur_vars,
                  (watchLargePairs ws1 (fullWatchOffCore s1.core l) (fullWatchSizeCore s1.core l)).Sublist
                    (watchLargePairs s.core.wstk (fullWatchOffCore s.core l) (fullWatchSizeCore s.core l)) := fun hd l hl => by
                have hsd := hsub_d hd l hl; have hws_d : ws_d = s_d.core.wstk := by rw [hsd_c]
                rw [hws_d] at hsd; have hl_d : l < 2 * s_d.core.cur_vars := by rw [hsd_c]; exact hl
                by_cases hll : l = l1.toNat
                · subst hll; rw [show fullWatchSizeCore s1.core l1.toNat = fullWatchSizeCore s_d.core l1.toNat by simpa [s1, fullWatchSize, fullWatchSizeCore] using (hother_l hl_d).1,
                    watchLargePairs_congr (w1 := ws1) (w2 := s_d.core.wstk) (p1 := fullWatchOffCore s1.core l1.toNat) (p2 := fullWatchOffCore s_d.core l1.toNat)
                      (by simpa [s1, fullWatchOff, fullWatchOffCore] using (hother_l hl_d).2)]; exact hsd
                · obtain ⟨hsz', hsl'⟩ := hother1 l hl_d hll
                  rw [show fullWatchSizeCore s1.core l = fullWatchSizeCore s_d.core l by simpa [s1, fullWatchSize, fullWatchSizeCore] using hsz',
                    watchLargePairs_congr (w1 := ws1) (w2 := s_d.core.wstk) (p1 := fullWatchOffCore s1.core l) (p2 := fullWatchOffCore s_d.core l)
                      (by simpa [s1, fullWatchOff, fullWatchOffCore] using hsl')]; exact hsd
              c0_hsteps_nogrp
              exact s13_otfs_oom_hpost hw hwl0 hnd hdm hiu_cut hs1_len hs1_c hs1_sc hmw1 hsub1
                (by assumption) hPost
          · intro Js_e hJs_e
            refine otfs_wstack_ensure2_ret_false_wp hDefrag hlen hdm hw.watches hm ?_ hJs_e
            intro s_i wv_i ws_i wl_i wu_i wso_i ml_o hsi_c hsi_sc hsi_len hmw_i hpr_i hml_o
            exact s13_otfs_oom_hpost hw hwl0 hnd hdm hiu_cut hsi_len hsi_c hsi_sc hmw_i
              (fun _ l hl => by
              rw [show fullWatchSizeCore s_i.core l = fullWatchSizeCore s.core l by simpa [fullWatchSize, fullWatchSizeCore, hsi_c] using (hpr_i l hl).1,
                watchLargePairs_congr (w1 := ws_i) (w2 := s.core.wstk) (p1 := fullWatchOffCore s_i.core l) (p2 := fullWatchOffCore s.core l)
                  fun k hk => by simpa [fullWatchOff, fullWatchOffCore, hsi_c] using (hpr_i l hl).2 k hk]; exact List.Sublist.refl _) hml_o hPost
  · intro Js hJs
    have hbd3 : cref.toNat + 3 < s.core.arena.length := by rw [har_len]; omega
    have hbd4 : cref.toNat + 4 < s.core.arena.length := by rw [har_len]; omega
    have h3m : (cref.toNat + (3 : BitVec 64).toNat) % 2 ^ 64 = cref.toNat + 3 := by rw [show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h4m : (cref.toNat + (3 : BitVec 64).toNat + (1 : BitVec 64).toNat) % 2 ^ 64 = cref.toNat + 4 := by
      rw [show (3 : BitVec 64).toNat = 3 from rfl, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    c0_hstraight; c0_hstep_np
    · c0_hstraight; refine hJs _ m ⟨rfl, Or.inr ⟨(getElem_eq_of_idx (hj := hbd4) hcr4_z).trans (by rw [List.getElem?_eq_getElem hbd4, Option.getD_some]), ?_⟩⟩
      rw [List.getElem?_eq_getElem hbd3, Option.getD_some, ← getElem_eq_of_idx (hj := hbd3) h3m]; exact hc
    · clear hc; c0_hstraight; c0_hstep_np
      · c0_hstraight; exact hret_false_id
      · c0_hstraight; refine hJs _ m ⟨rfl, Or.inl ⟨(getElem_eq_of_idx (hj := hbd3) hcr3_z).trans (by rw [List.getElem?_eq_getElem hbd3, Option.getD_some]), ?_⟩⟩
        rw [List.getElem?_eq_getElem hbd4, Option.getD_some, ← getElem_eq_of_idx (hj := hbd4) h4m]; exact hc

end LeanQbe.T.Examples.Kissat.Proof.Deduce
