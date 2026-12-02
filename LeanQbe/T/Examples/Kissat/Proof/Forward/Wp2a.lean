/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Proof.Forward.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Forward.Lemmas
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import Kraken.Mem
import Kraken.Separation
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics

/-!
# Forward WP Proofs Part 2a (`Proof.Forward.Wp2a`)

1. `kissat_forward_scan_literal_wp` (`fullFwdScanLitM7Spec`)
2. `kissat_forward_connect_subsumer_wp` (`fullFwdConnectSubsumerM7Spec`)

Zero legacy imports (`Full*`, `PatchModule`, `Solver`), `0` `@[expose]` on theorems/lemmas,
every file `<= 1,500`L, every decl `<= 450`L, every line `<= 100` cols.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Forward

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Dense.Spec
open LeanQbe.T.Examples.Kissat.Proof.Forward.Spec
open Kraken.Bedrock2.Test

open scoped FullArenaTactics

local macro "fwd_call" h:term : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_))

/-! ## 1. Pure & Self-Subsumption Helpers -/

private theorem fwd_selfsub_bin {F : CNF Nat} {C : List Nat} {scan_lit ot : Nat}
    (hC : F.EntailsClause (cnfClause C)) (hbin : F.EntailsClause (cnfClause [scan_lit, ot]))
    (hscan : scan_lit ∈ C) (hne : ot ^^^ 1 ≠ scan_lit) :
    F.EntailsClause (cnfClause (C.filter (· != (ot ^^^ 1)))) := by
  rw [CNF.entails_clause_def] at hC hbin ⊢; intro α hα
  have hb := (clause_sat_cnfClause_iff α _).mp (hbin α hα)
  have hc := (clause_sat_cnfClause_iff α _).mp (hC α hα)
  rw [clause_sat_cnfClause_iff]; obtain ⟨lb, hlb, hsb⟩ := hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlb
  rcases hlb with hlb | hlb
  · rw [hlb] at hsb; exact ⟨scan_lit, List.mem_filter.mpr ⟨hscan, bne_iff_ne.mpr hne.symm⟩, hsb⟩
  · obtain ⟨lc, hlc, hsc⟩ := hc
    refine ⟨lc, List.mem_filter.mpr ⟨hlc, bne_iff_ne.mpr fun heq => ?_⟩, hsc⟩
    rw [heq] at hsc; rw [hlb] at hsb; exact fwd_lit_compl_conflict hsb hsc

private theorem fwd_selfsub_clause {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} (hw : FullWitnessInv c F0 F_cur k) (hl0 : k.cur_level = 0)
    {C D : List Nat} {drop : Nat} (hC : (cnfOfClauses F_cur).EntailsClause (cnfClause C))
    (hD : (cnfOfClauses F_cur).EntailsClause (cnfClause D))
    (hD_lt : ∀ l ∈ D, l < 2 * k.cur_vars) (hD_nd : (D.map (· / 2)).Nodup)
    (hneg_mem : drop ^^^ 1 ∈ D)
    (hD_ok : ∀ l ∈ D, l ∈ C ∨ k.vals[l]?.getD 0#8 = 0xFF#8 ∨ l = drop ^^^ 1) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (C.filter (· != drop))) := by
  have hdrop_not_D : drop ∉ D := by
    intro hmem; obtain ⟨i, hi, heq1⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨j, hj, heq2⟩ := List.mem_iff_getElem.mp hneg_mem
    have hij : i ≠ j := fun h => by
      subst h; rw [heq1] at heq2
      have hmod := fwd_xor1_mod2 drop; have := congrArg (· % 2) heq2; omega
    have hdiv : (D.map (· / 2))[i]'(by simp [hi]) = (D.map (· / 2))[j]'(by simp [hj]) := by
      simp only [List.getElem_map, heq1, heq2, fullInv_var_xor1]
    exact hij (by
      rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim ((List.pairwise_iff_getElem.mp hD_nd) i j (by simp [hi]) (by simp [hj])
          hlt hdiv)
      · rfl
      · exact False.elim ((List.pairwise_iff_getElem.mp hD_nd) j i (by simp [hj]) (by simp [hi])
          hgt hdiv.symm))
  rw [CNF.entails_clause_def] at hC hD ⊢; intro α hα
  have hd := (clause_sat_cnfClause_iff α _).mp (hD α hα)
  have hc := (clause_sat_cnfClause_iff α _).mp (hC α hα)
  rw [clause_sat_cnfClause_iff]; obtain ⟨ld, hld, hsd⟩ := hd
  rcases hD_ok ld hld with hmemC | hfalse | hcompl
  · exact ⟨ld, List.mem_filter.mpr ⟨hmemC, bne_iff_ne.mpr (fun heq => hdrop_not_D (heq ▸ hld))⟩,
      hsd⟩
  · exfalso
    have hneg := fwd_vals_neg_entails hw hl0 (hD_lt ld hld) hfalse
    have hsn := (clause_sat_cnfClause_iff α _).mp ((CNF.entails_clause_def.mp hneg) α hα)
    obtain ⟨l', hl', hs'⟩ := hsn; rw [List.mem_singleton] at hl'; rw [hl'] at hs'
    exact fwd_lit_compl_conflict hsd hs'
  · obtain ⟨lc, hlc, hsc⟩ := hc
    refine ⟨lc, List.mem_filter.mpr ⟨hlc, bne_iff_ne.mpr fun heq => ?_⟩, hsc⟩
    rw [heq] at hsc; rw [hcompl] at hsd; exact fwd_lit_compl_conflict hsc hsd

private theorem fwd_scan_lm_mem {c : FullCfg} {s0 : FullState} {cref : BitVec 32}
    (hlen0 : s0.LengthsOk c) (hcv : s0.core.cur_vars ≤ c.max_vars)
    (hlm_iff : ∀ x < 2 * s0.core.cur_vars,
      s0.core.lit_mark[x]?.getD 0#8 ≠ 0#8 ↔ x ∈ fullArenaClauseLits s0 cref.toNat)
    {x : BitVec 32} (hx_lt : x.toNat < 2 * s0.core.cur_vars) {idx : Nat}
    (heq : idx = x.toNat) (hb : idx < s0.core.lit_mark.length)
    (hnz : BitVec.setWidth 32 (s0.core.lit_mark[idx]'hb) ≠ 0#32) :
    x.toNat ∈ fullArenaClauseLits s0 cref.toNat := by
  apply (hlm_iff x.toNat hx_lt).mp
  have hlt_l : x.toNat < s0.core.lit_mark.length := by rw [hlen0.core_ok.lit_mark_len]; omega
  rw [List.getElem?_eq_getElem hlt_l, Option.getD_some]; intro heq0; apply hnz
  rw [fwd_getElem_congr heq hb hlt_l, heq0]; rfl

private theorem fwd_scan_vals_ff {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 : FullState} (hlen0 : s0.LengthsOk c) (hw0 : FullWitnessInv c F0 F_cur s0.core)
    {dl : BitVec 32} (hdl_lt : dl.toNat < 2 * s0.core.cur_vars) {idx : Nat}
    (heq : idx = dl.toNat) (hb : idx < s0.core.vals.length)
    (hneg : ¬ ((0#32).sle ((s0.core.vals[idx]'hb).signExtend 32) = true)) :
    s0.core.vals[dl.toNat]?.getD 0#8 = 0xFF#8 := by
  have hcv := hlen0.core_ok.cur_vars_le
  have hlt_v : dl.toNat < s0.core.vals.length := by rw [hlen0.core_ok.vals_len]; omega
  have hdom := hw0.vals_domain dl.toNat hdl_lt
  rw [List.getElem?_eq_getElem hlt_v, Option.getD_some] at hdom ⊢
  rcases hdom with h0 | h1 | hff
  · exfalso; apply hneg; rw [fwd_getElem_congr heq hb hlt_v, h0]; decide
  · exfalso; apply hneg; rw [fwd_getElem_congr heq hb hlt_v, h1]; decide
  · exact hff

private theorem fwd_not_sle_of_not_slt_ne {x : BitVec 32}
    (hlt : (0#32).slt x = false) (hne : x ≠ 0#32) : ¬ (0#32).sle x = true := by
  unfold BitVec.slt at hlt; unfold BitVec.sle
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hlt ⊢
  intro h; apply hne; apply BitVec.eq_of_toInt_eq; omega

private theorem fwd_scan_lm_nz_mem {c : FullCfg} {s0 sp : FullState} {cref : BitVec 32}
    (hlen0 : s0.LengthsOk c) (hcv : s0.core.cur_vars ≤ c.max_vars)
    (hlm_iff : ∀ x < 2 * s0.core.cur_vars,
      s0.core.lit_mark[x]?.getD 0#8 ≠ 0#8 ↔ x ∈ fullArenaClauseLits s0 cref.toNat)
    {x : BitVec 32} (hx_lt : x.toNat < 2 * s0.core.cur_vars) {idx : Nat}
    {hb : idx < sp.core.lit_mark.length}
    (hnz : BitVec.setWidth 32 (sp.core.lit_mark[idx]'hb) ≠ 0#32)
    (heq : idx = x.toNat) (hlm_eq : sp.core.lit_mark = s0.core.lit_mark) :
    x.toNat ∈ fullArenaClauseLits s0 cref.toNat := by
  have hbm : idx < s0.core.lit_mark.length := hlm_eq ▸ hb
  have heql : sp.core.lit_mark[idx]'hb = s0.core.lit_mark[idx]'hbm := by simp [hlm_eq]
  exact fwd_scan_lm_mem hlen0 hcv hlm_iff hx_lt heq hbm (by rw [← heql]; exact hnz)

private theorem fwd_scan_vals_ff_c0 {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 sp : FullState} (hlen0 : s0.LengthsOk c) (hw0 : FullWitnessInv c F0 F_cur s0.core)
    {dl : BitVec 32} (hdl_lt : dl.toNat < 2 * s0.core.cur_vars) {idx : Nat}
    {hb : idx < sp.core.vals.length}
    (hlt : (0#32).slt (BitVec.signExtend 32 (sp.core.vals[idx]'hb)) = false)
    (hne : BitVec.signExtend 32 (sp.core.vals[idx]'hb) ≠ 0#32)
    (heq : idx = dl.toNat) (hvs_eq : sp.core.vals = s0.core.vals) :
    s0.core.vals[dl.toNat]?.getD 0#8 = 0xFF#8 := by
  have hbm : idx < s0.core.vals.length := hvs_eq ▸ hb
  have heqv : s0.core.vals[idx]'hbm = sp.core.vals[idx]'hb := by simp [hvs_eq]
  exact fwd_scan_vals_ff hlen0 hw0 hdl_lt heq hbm
    (by rw [heqv]; exact fwd_not_sle_of_not_slt_ne hlt hne)

/-! ## 2. `kissat_forward_scan_literal_wp` -/

private def ScanLoopInv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s0 : FullState) (cref : BitVec 32) (scan_lit off_s end_s p q : Nat)
    (sp : FullState) : Prop :=
  ∃ (ar_p : List (BitVec 32)) (ag_p : BitVec 64) (fl_p wstk_p : List (BitVec 32)),
    let s_ar : FullState :=
      { s0 with core := { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p } }
    sp = { s_ar with core := { s_ar.core with wstk := wstk_p } } ∧
    s_ar.LengthsOk c ∧ FullWitnessInv c F0 F_cur s_ar.core ∧ FullArenaVarsNodup s_ar ∧
    fullArenaClauseRefs s_ar = fullArenaClauseRefs s0 ∧
    fullArenaHdr s_ar cref.toNat = fullArenaHdr s0 cref.toNat ∧
    fullArenaClauseGarb s_ar cref.toNat = false ∧
    fullArenaClauseSize s_ar cref.toNat = fullArenaClauseSize s0 cref.toNat ∧
    fullArenaClauseLits s_ar cref.toNat = fullArenaClauseLits s0 cref.toNat ∧
    wstk_p.length = c.wcap ∧ off_s ≤ q ∧ q ≤ p ∧ p ≤ end_s ∧
    (∀ idx, idx < off_s ∨ end_s ≤ idx → wstk_p[idx]? = s0.core.wstk[idx]?) ∧
    (∀ idx, p ≤ idx → idx < end_s → wstk_p[idx]? = s0.core.wstk[idx]?) ∧
    DenseWatchSliceOk F_cur sp.core scan_lit off_s (q - off_s) ∧
    DenseWatchSliceOk F_cur sp.core scan_lit p (end_s - p)

private theorem fwd_scan_slice_step {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : DenseWatchSliceOk F_cur k lit p rem) (hpos : 0 < rem) :
    (∃ r1 w0, rem = r1 + 1 ∧ k.wstk[p]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
      w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * k.cur_vars ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
      DenseWatchSliceOk F_cur k lit (p + 1) r1) ∨
    (∃ r2 w0 cr, rem = r2 + 2 ∧ k.wstk[p]? = some w0 ∧ k.wstk[p + 1]? = some cr ∧
      (w0 &&& 0x80000000#32) = 0#32 ∧ 3 ≤ w0.toNat ∧ cr.toNat < 0x80000000 ∧
      cr.toNat ∈ fullArenaClauseRefsCore k ∧
      DenseWatchSliceOk F_cur k lit (p + 2) r2) := by
  cases h with
  | empty => omega
  | @bin _ r1 w0 hw hf hn hl he hr => exact Or.inl ⟨r1, w0, rfl, hw, hf, hn, hl, he, hr⟩
  | @occ _ r2 w0 cr hw hw1 hf hs hl hr hrest =>
    exact Or.inr ⟨r2, w0, cr, rfl, hw, hw1, hf, hs, hl, hr, hrest⟩

private theorem fwd_scan_push_bin {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 sp : FullState} {cref : BitVec 32} {scan_lit off_s end_s p q : Nat}
    (h : ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s p q sp)
    (hp_lt : p < end_s) (hp_ws : p < sp.core.wstk.length)
    (hflag : (sp.core.wstk[p]'hp_ws &&& 0x80000000#32) ≠ 0#32) :
    let w0 := sp.core.wstk[p]'hp_ws
    q < sp.core.wstk.length ∧ w0 ≠ 0xFFFFFFFF#32 ∧
    (w0 &&& 0x7FFFFFFF#32).toNat < 2 * sp.core.cur_vars ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [scan_lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s (p + 1) (q + 1)
      { sp with core := { sp.core with wstk := sp.core.wstk.set q w0 } } := by
  obtain ⟨ar_p, ag_p, fl_p, wstk_p, rfl, hlen_ar, hw_ar, hnd_ar, hrefs_ar, hhdr_ar, hng_ar, hsz_ar,
    hlits_ar, hws_l, hq_ge, hq_le, hp_le, hout, hrem_eq, hpref, hsuf⟩ := h
  rcases fwd_scan_slice_step hsuf (by omega) with
    ⟨r1, w0, h1eq, hw0_some, _, hneff, hot_lt, hent, hsuf_next⟩ |
    ⟨_, w0, _, _, hw0_some, _, hbin_eq, _, _, _, _⟩
  · have hw0_val : wstk_p[p]'hp_ws = w0 := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    have hq_ws : q < wstk_p.length := by dsimp only at hp_ws; omega
    let wstk2 := wstk_p.set q (wstk_p[p]'hp_ws)
    let k1 : FullCoreState :=
      { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p, wstk := wstk_p }
    let k2 : FullCoreState :=
      { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p, wstk := wstk2 }
    refine ⟨hq_ws, hw0_val.symm ▸ hneff, hw0_val.symm ▸ hot_lt, hw0_val.symm ▸ hent,
      ar_p, ag_p, fl_p, wstk2, rfl, hlen_ar, hw_ar, hnd_ar, hrefs_ar, hhdr_ar, hng_ar, hsz_ar,
      hlits_ar, by simp [wstk2, hws_l], by omega, by omega, by omega,
      fun idx hidx => by
        dsimp only [wstk2]; rw [List.getElem?_set_ne (by omega)]; exact hout idx hidx,
      fun idx hi1 hi2 => by
        dsimp only [wstk2]; rw [List.getElem?_set_ne (by omega)]; exact hrem_eq idx (by omega) hi2,
      ?_, ?_⟩
    · rw [show q + 1 - off_s = (q - off_s) + 1 by omega]
      have hq_s : wstk2[off_s + (q - off_s)]? = some w0 := by
        dsimp only [wstk2]; rw [show off_s + (q - off_s) = q by omega, hw0_val]
        exact List.getElem?_set_self hq_ws
      exact DenseWatchSliceOk.append_bin (k := k1) (k' := k2) (Nat.le_refl _) (fun _ hr => hr)
        (fun idx hi => by dsimp only [k2, k1, wstk2]; exact List.getElem?_set_ne (by omega))
        hpref hq_s (by simpa only [hw0_val] using hflag)
        (hw0_val.symm ▸ hneff) (hw0_val.symm ▸ hot_lt) (hw0_val.symm ▸ hent)
    · rw [show end_s - (p + 1) = r1 by omega]
      exact DenseWatchSliceOk.mono (k := k1) (k' := k2)
        (by rw [CNF.entails_def]; exact fun _ h => h) (Nat.le_refl _) (fun _ hr => hr)
        (fun idx hi1 hi2 => by dsimp only [k2, k1, wstk2]; exact List.getElem?_set_ne (by omega))
        hsuf_next
  · have hw0_val : wstk_p[p]'hp_ws = w0 := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    exact absurd (hw0_val.symm ▸ hbin_eq) hflag

private theorem fwd_scan_occ_info {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 sp : FullState} {cref : BitVec 32} {scan_lit off_s end_s p q : Nat}
    (h : ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s p q sp)
    (hp_lt : p < end_s) (hp_ws : p < sp.core.wstk.length)
    (hflag : (sp.core.wstk[p]'hp_ws &&& 0x80000000#32) = 0#32) :
    p + 1 < end_s ∧
    ∀ (hp1_ws : p + 1 < sp.core.wstk.length),
      let w0 := sp.core.wstk[p]'hp_ws
      let cr := sp.core.wstk[p + 1]'hp1_ws
      cr.toNat < 0x80000000 ∧ cr.toNat ∈ fullArenaClauseRefs s0 ∧
      ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s (p + 2) q sp ∧
      q + 1 < sp.core.wstk.length ∧
      ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s (p + 2) (q + 2)
        { sp with core := { sp.core with wstk := (sp.core.wstk.set q w0).set (q + 1) cr } } := by
  obtain ⟨ar_p, ag_p, fl_p, wstk_p, rfl, hlen_ar, hw_ar, hnd_ar, hrefs_ar, hhdr_ar, hng_ar, hsz_ar,
    hlits_ar, hws_l, hq_ge, hq_le, hp_le, hout, hrem_eq, hpref, hsuf⟩ := h
  rcases fwd_scan_slice_step hsuf (by omega) with
    ⟨_, w0, _, hw0_some, hbin_ne, _, _, _, _⟩ |
    ⟨r2, w0, cr, h2eq, hw0_some, hcr_some, hbin_eq, hw0_sz3, hcr_lt, hcr_mem, hsuf_next⟩
  · have hw0_val : wstk_p[p]'hp_ws = w0 := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    exact absurd (hw0_val ▸ hflag) hbin_ne
  · refine ⟨by omega, fun hp1_ws => ?_⟩
    have hw0_val : wstk_p[p]'hp_ws = w0 := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    have hcr_val : wstk_p[p + 1]'hp1_ws = cr := by
      rw [List.getElem?_eq_getElem hp1_ws] at hcr_some; exact Option.some.inj hcr_some
    have hcr_mem0 : cr.toNat ∈ fullArenaClauseRefs s0 := by
      rw [← hrefs_ar]; exact hcr_mem
    have hq_ws : q < wstk_p.length := by dsimp only at hp_ws; omega
    have hq1_ws : q + 1 < wstk_p.length := by dsimp only at hp1_ws; omega
    have hsuf2 : DenseWatchSliceOk F_cur
        { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p, wstk := wstk_p }
        scan_lit (p + 2) (end_s - (p + 2)) := by
      rw [show end_s - (p + 2) = r2 by omega]; exact hsuf_next
    have hskip : ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s (p + 2) q
        { s0 with core :=
          { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p, wstk := wstk_p } } :=
      ⟨ar_p, ag_p, fl_p, wstk_p, rfl, hlen_ar, hw_ar, hnd_ar, hrefs_ar, hhdr_ar, hng_ar, hsz_ar,
        hlits_ar, hws_l, hq_ge, by omega, by omega, hout,
        fun idx hi1 hi2 => hrem_eq idx (by omega) hi2, hpref, hsuf2⟩
    let wstk2 := (wstk_p.set q (wstk_p[p]'hp_ws)).set (q + 1) (wstk_p[p + 1]'hp1_ws)
    let k1 : FullCoreState :=
      { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p, wstk := wstk_p }
    let k2 : FullCoreState :=
      { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p, wstk := wstk2 }
    have hpush : ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s (p + 2) (q + 2)
        { s0 with core :=
          { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p, wstk := wstk2 } } :=
      ⟨ar_p, ag_p, fl_p, wstk2, rfl, hlen_ar, hw_ar, hnd_ar, hrefs_ar, hhdr_ar, hng_ar, hsz_ar,
        hlits_ar, by simp [wstk2, hws_l], by omega, by omega, by omega,
        fun idx hidx => by
          dsimp only [wstk2]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          exact hout idx hidx,
        fun idx hi1 hi2 => by
          dsimp only [wstk2]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          exact hrem_eq idx (by omega) hi2,
        by
          rw [show q + 2 - off_s = (q - off_s) + 2 by omega]
          have hq0_s : wstk2[off_s + (q - off_s)]? = some w0 := by
            dsimp only [wstk2]
            rw [show off_s + (q - off_s) = q by omega, List.getElem?_set_ne (by omega),
              List.getElem?_set_self hq_ws, hw0_val]
          have hq1_s : wstk2[off_s + (q - off_s) + 1]? = some cr := by
            dsimp only [wstk2]
            rw [show off_s + (q - off_s) + 1 = q + 1 by omega,
              List.getElem?_set_self (by simp [hq1_ws]), hcr_val]
          exact DenseWatchSliceOk.append_occ (k := k1) (k' := k2) (Nat.le_refl _)
            (fun _ hr => hr) (fun idx hi => by
              dsimp only [k2, k1, wstk2]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
            hpref hq0_s hq1_s hbin_eq hw0_sz3 hcr_lt hcr_mem,
        DenseWatchSliceOk.mono (k := k1) (k' := k2)
          (by rw [CNF.entails_def]; exact fun _ h => h) (Nat.le_refl _) (fun _ hr => hr)
          (fun idx hi1 hi2 => by
            dsimp only [k2, k1, wstk2]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
          hsuf2⟩
    exact ⟨hcr_val.symm ▸ hcr_lt, hcr_val.symm ▸ hcr_mem0, hskip, hq1_ws, hpush⟩

private theorem fwd_scan_mark_garb {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 sp : FullState} {cref : BitVec 32} {scan_lit off_s end_s p q : Nat}
    (h : ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s p q sp)
    (hl0 : s0.core.cur_level = 0) (href0 : cref.toNat ∈ fullArenaClauseRefs s0)
    {cr : Nat} (hcr : cr ∈ fullArenaClauseRefs s0) (hne : cr ≠ cref.toNat) (ag' : BitVec 64) :
    let ar' := sp.core.arena.set cr (fullArenaHdr sp cr ||| 0x00080000#32)
    ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s p q
      { sp with core := { sp.core with arena := ar', arena_garbage := ag' } } := by
  obtain ⟨ar_p, ag_p, fl_p, wstk_p, rfl, hlen_ar, hw_ar, hnd_ar, hrefs_ar, hhdr_ar, hng_ar, hsz_ar,
    hlits_ar, hws_l, hq_ge, hq_le, hp_le, hout, hrem_eq, hpref, hsuf⟩ := h
  let s_ar : FullState :=
    { s0 with core := { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p } }
  have hcr_ar : cr ∈ fullArenaClauseRefs s_ar := hrefs_ar.symm ▸ hcr
  have href_ar : cref.toNat ∈ fullArenaClauseRefs s_ar := hrefs_ar.symm ▸ href0
  have hmg := fwd_witnessInv_markGarb hlen_ar hw_ar hl0 hnd_ar hcr_ar ag'
  have hoth := hmg.2.2.2.2 cref.toNat href_ar hne.symm
  let s_ar' : FullState :=
    { s0 with core := { s0.core with
        arena := ar_p.set cr (fullArenaHdr s_ar cr ||| 0x00080000#32),
        arena_garbage := ag', flags := fl_p } }
  let k1 : FullCoreState :=
    { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p, wstk := wstk_p }
  let k2 : FullCoreState := { s_ar'.core with wstk := wstk_p }
  have href_k2 : ∀ r ∈ fullArenaClauseRefsCore k1, r ∈ fullArenaClauseRefsCore k2 := fun r hr => by
    change r ∈ fullArenaClauseRefs s_ar'; rw [hmg.2.2.2.1]; exact hr
  have hent_r : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  exact ⟨_, ag', fl_p, wstk_p, rfl, hmg.1, hmg.2.1, hmg.2.2.1,
    hmg.2.2.2.1.trans hrefs_ar, hoth.1.trans hhdr_ar, hoth.2.1.trans hng_ar,
    hoth.2.2.1.trans hsz_ar, hoth.2.2.2.trans hlits_ar,
    hws_l, hq_ge, hq_le, hp_le, hout, hrem_eq,
    DenseWatchSliceOk.mono (k := k1) (k' := k2) hent_r (Nat.le_refl _) href_k2
      (fun _ _ _ => rfl) hpref,
    DenseWatchSliceOk.mono (k := k1) (k' := k2) hent_r (Nat.le_refl _) href_k2
      (fun _ _ _ => rfl) hsuf⟩

private theorem fwd_scan_mark_garb_eq {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 sp : FullState} {cref : BitVec 32} {scan_lit off_s end_s p q : Nat}
    (h : ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s p q sp)
    (hl0 : s0.core.cur_level = 0) (href0 : cref.toNat ∈ fullArenaClauseRefs s0)
    {cr : Nat} (hcr : cr ∈ fullArenaClauseRefs s0) (hne : cr ≠ cref.toNat)
    {ar' : List (BitVec 32)}
    (har' : ar' = sp.core.arena.set cr (fullArenaHdr sp cr ||| 0x00080000#32))
    (ag' : BitVec 64) :
    ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s p q
      { sp with core := { sp.core with arena := ar', arena_garbage := ag' } } := by
  subst har'; exact fwd_scan_mark_garb h hl0 href0 hcr hne ag'

private theorem fwd_scan_with_flags {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 sp : FullState} {cref : BitVec 32} {scan_lit off_s end_s p q : Nat}
    (h : ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s p q sp)
    {fl' : List (BitVec 32)} (hfl' : fl'.length = c.max_vars) :
    ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s p q
      { sp with core := { sp.core with flags := fl' } } := by
  obtain ⟨ar_p, ag_p, fl_p, wstk_p, rfl, hlen_ar, hw_ar, hnd_ar, hrefs_ar, hhdr_ar, hng_ar, hsz_ar,
    hlits_ar, hws_l, hq_ge, hq_le, hp_le, hout, hrem_eq, hpref, hsuf⟩ := h
  let s_ar' : FullState :=
    { s0 with core := { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl' } }
  have hlen_ar' : s_ar'.LengthsOk c :=
    ⟨{ hlen_ar.core_ok with flags_len := hfl' }, hlen_ar.scratch_ok⟩
  have hw_ar' : FullWitnessInv c F0 F_cur s_ar'.core :=
    { hw_ar with
      arena := { hw_ar.arena with len_ok := hw_ar.arena.len_ok }
      watches := hw_ar.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
      bcp_ok := hw_ar.bcp_ok.with_eq rfl rfl rfl rfl rfl rfl }
  let k1 : FullCoreState :=
    { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p, wstk := wstk_p }
  let k2 : FullCoreState := { s_ar'.core with wstk := wstk_p }
  have hent_r : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  exact ⟨ar_p, ag_p, fl', wstk_p, rfl, hlen_ar', hw_ar', hnd_ar, hrefs_ar, hhdr_ar, hng_ar, hsz_ar,
    hlits_ar, hws_l, hq_ge, hq_le, hp_le, hout, hrem_eq,
    DenseWatchSliceOk.mono (k := k1) (k' := k2) hent_r (Nat.le_refl _) (fun _ hr => hr)
      (fun _ _ _ => rfl) hpref,
    DenseWatchSliceOk.mono (k := k1) (k' := k2) hent_r (Nat.le_refl _) (fun _ hr => hr)
      (fun _ _ _ => rfl) hsuf⟩

private def ScanPostOk (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s0 sf : FullState) (cref : BitVec 32) : Prop :=
  sf.LengthsOk c ∧ FullWitnessInv c F0 F_cur sf.core ∧ FullArenaVarsNodup sf ∧
  sf.core.cur_vars = s0.core.cur_vars ∧ sf.core.cur_level = 0 ∧
  sf.core.dense_mode ≠ 0#64 ∧ sf.core.arena_len = s0.core.arena_len ∧
  sf.core.fuel = s0.core.fuel ∧ sf.core.mrk = s0.core.mrk ∧
  sf.core.lit_mark = s0.core.lit_mark ∧
  sf.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
  sf.scratch.red_refs = s0.scratch.red_refs ∧
  sf.scratch.last_learned = s0.scratch.last_learned ∧
  sf.scratch.extend_len = s0.scratch.extend_len ∧
  fullArenaClauseRefs sf = fullArenaClauseRefs s0 ∧
  fullArenaHdr sf cref.toNat = fullArenaHdr s0 cref.toNat ∧
  fullArenaClauseGarb sf cref.toNat = false ∧
  fullArenaClauseSize sf cref.toNat = fullArenaClauseSize s0 cref.toNat ∧
  fullArenaClauseLits sf cref.toNat = fullArenaClauseLits s0 cref.toNat

private theorem ScanPostOk.with_ant_sz {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 sf : FullState} {cref : BitVec 32} (h : ScanPostOk c F0 F_cur s0 sf cref) (v : BitVec 64) :
    ScanPostOk c F0 F_cur s0 { sf with scratch := { sf.scratch with ant_sz := v } } cref := by
  obtain ⟨hlen, hw, hnd, hcv, hl0, hdm, hal, hfl, hmrk, hlm, htm, hrr, hll, hel, hrefs, hhdr, hng,
    hsz, hlits⟩ := h
  exact ⟨⟨hlen.core_ok, { hlen.scratch_ok with }⟩, hw, hnd, hcv, hl0, hdm, hal, hfl, hmrk, hlm,
    htm, hrr, hll, hel, hrefs, hhdr, hng, hsz, hlits⟩

private theorem ScanPostOk.toQ {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 sf : FullState} {cref r : BitVec 32} {R : Mem 64 → Prop} {mf : Mem 64}
    {Q : Post [i32]} (h : ScanPostOk c F0 F_cur s0 sf cref)
    (hres : r = 0xFFFFFFFF#32 ∨ r = 0xFFFFFFFE#32 ∨ (r.toNat ∈ fullArenaClauseLits s0 cref.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((fullArenaClauseLits s0 cref.toNat).filter (· != r.toNat)))))
    (hmf : (FullMem c sf ⋆ R) mf)
    (hQ : ∀ (r : BitVec 32) s' m',
      s'.LengthsOk c → FullWitnessInv c F0 F_cur s'.core →
      s'.core.cur_vars = s0.core.cur_vars → s'.core.cur_level = 0 →
      s'.core.dense_mode ≠ 0#64 → FullArenaVarsNodup s' →
      s'.core.arena_len = s0.core.arena_len → s'.core.fuel = s0.core.fuel →
      s'.core.mrk = s0.core.mrk → s'.core.lit_mark = s0.core.lit_mark →
      s'.scratch.tarjan_mark = s0.scratch.tarjan_mark →
      s'.scratch.red_refs = s0.scratch.red_refs →
      s'.scratch.last_learned = s0.scratch.last_learned →
      s'.scratch.extend_len = s0.scratch.extend_len →
      fullArenaClauseRefs s' = fullArenaClauseRefs s0 →
      fullArenaHdr s' cref.toNat = fullArenaHdr s0 cref.toNat →
      fullArenaClauseGarb s' cref.toNat = false →
      fullArenaClauseSize s' cref.toNat = fullArenaClauseSize s0 cref.toNat →
      fullArenaClauseLits s' cref.toNat = fullArenaClauseLits s0 cref.toNat →
      (r = 0xFFFFFFFF#32 ∨ r = 0xFFFFFFFE#32 ∨
        (r.toNat ∈ fullArenaClauseLits s0 cref.toNat ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause ((fullArenaClauseLits s0 cref.toNat).filter (· != r.toNat))))) →
      (FullMem c s' ⋆ R) m' → Q (r, ()) m') : Q (r, ()) mf := by
  obtain ⟨hlen, hw, hnd, hcv, hl0, hdm, hal, hfl, hmrk, hlm, htm, hrr, hll, hel, hrefs, hhdr, hng,
    hsz, hlits⟩ := h
  exact hQ r sf mf hlen hw hcv hl0 hdm hnd hal hfl hmrk hlm htm hrr hll hel hrefs hhdr hng hsz
    hlits hres hmf

private theorem fwd_scan_finalize_shrink {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 sp : FullState} {cref : BitVec 32} {scan_lit off_s end_s p q q_fin : Nat}
    (h : ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s p q sp)
    (hl0 : s0.core.cur_level = 0) (hdm0 : s0.core.dense_mode ≠ 0#64)
    (hsl : scan_lit < 2 * s0.core.cur_vars)
    (hoff_eq : off_s = fullWatchOffCore s0.core scan_lit)
    (hsz_eq : end_s - off_s = fullWatchSizeCore s0.core scan_lit)
    {wstk_c : List (BitVec 32)} {wu' : BitVec 64}
    (hwl : wstk_c.length = c.wcap) (hq_ge : off_s ≤ q_fin) (hq_ge_q : q ≤ q_fin)
    (hq_le : q_fin ≤ end_s) (hq_fin_eq : q_fin - q = end_s - p)
    (hout : ∀ idx, idx < off_s ∨ end_s ≤ idx → wstk_c[idx]? = s0.core.wstk[idx]?)
    (hpref_c : ∀ idx < q - off_s, wstk_c[off_s + idx]? = sp.core.wstk[off_s + idx]?)
    (hsuf_c : ∀ idx < end_s - p, wstk_c[q + idx]? = sp.core.wstk[p + idx]?) :
    let wvec' := sp.core.wvec.set (2 * scan_lit + 1) (BitVec.ofNat 32 (q_fin - off_s))
    ScanPostOk c F0 F_cur s0
      { sp with core := { sp.core with wvec := wvec', wstk := wstk_c, wusable := wu' } } cref := by
  obtain ⟨ar_p, ag_p, fl_p, wstk_p, rfl, hlen_ar, hw_ar, hnd_ar, hrefs_ar, hhdr_ar, hng_ar, hsz_ar,
    hlits_ar, hws_l, hq_ge0, hq_le0, hp_le0, hout0, hrem_eq0, hpref0, hsuf0⟩ := h
  let s_ar : FullState :=
    { s0 with core := { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p } }
  let k_p : FullCoreState := { s_ar.core with wstk := wstk_p }
  let k_c : FullCoreState := { s_ar.core with wstk := wstk_c }
  have hent_r : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ hx => hx
  have h1 : DenseWatchSliceOk F_cur k_c scan_lit off_s (q - off_s) :=
    DenseWatchSliceOk.mono (k := k_p) (k' := k_c) hent_r (Nat.le_refl _) (fun _ hr => hr)
      (fun idx hi1 hi2 => by
        have := hpref_c (idx - off_s) (by omega)
        rwa [show off_s + (idx - off_s) = idx by omega] at this)
      hpref0
  have h2 : DenseWatchSliceOk F_cur k_c scan_lit (off_s + (q - off_s)) (end_s - p) := by
    rw [show off_s + (q - off_s) = q by omega]
    exact DenseWatchSliceOk.relocate (k := k_p) (k' := k_c) hent_r (Nat.le_refl _)
      (fun _ hr => hr) (fun idx hi => hsuf_c idx hi) hsuf0
  have hcat : DenseWatchSliceOk F_cur k_c scan_lit off_s (q_fin - off_s) := by
    rw [show q_fin - off_s = (q - off_s) + (end_s - p) by omega]
    exact fwd_denseWatchSliceOk_append h1 h2
  have hmws : ModeWatchSliceOk F_cur k_c scan_lit (fullWatchOffCore s_ar.core scan_lit)
      (q_fin - off_s) := by
    unfold ModeWatchSliceOk
    have hdm_ar : k_c.dense_mode = s0.core.dense_mode := rfl
    have hoff_ar : fullWatchOffCore s_ar.core scan_lit = off_s := hoff_eq.symm
    rw [hdm_ar, ite_eq_right hdm0, hoff_ar]; exact hcat
  have hshr :=
    fwd_witnessInv_of_shrink_watch hlen_ar hw_ar (l := scan_lit) (nsz := q_fin - off_s) hsl
    (by change q_fin - off_s ≤ fullWatchSizeCore s0.core scan_lit; rw [← hsz_eq]; omega)
    (wu' := wu') hwl
    (fun idx hidx => hout idx (by
      change idx < fullWatchOffCore s0.core scan_lit ∨
        fullWatchOffCore s0.core scan_lit + fullWatchSizeCore s0.core scan_lit ≤ idx at hidx
      rw [← hoff_eq, ← hsz_eq] at hidx; omega)) hmws
    (fun hz => absurd hz hdm0)
  exact ⟨hshr.1, hshr.2, hnd_ar, rfl, hl0, hdm0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hrefs_ar, hhdr_ar, hng_ar, hsz_ar, hlits_ar⟩

private theorem fwd_scan_finalize_eq {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 sp : FullState} {cref : BitVec 32} {scan_lit off_s end_s p q : Nat}
    (h : ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s p q sp)
    (hl0 : s0.core.cur_level = 0) (hdm0 : s0.core.dense_mode ≠ 0#64)
    (hsl : scan_lit < 2 * s0.core.cur_vars)
    (hoff_eq : off_s = fullWatchOffCore s0.core scan_lit)
    (hsz_eq : end_s - off_s = fullWatchSizeCore s0.core scan_lit) (heq : p = q) :
    ScanPostOk c F0 F_cur s0 sp cref := by
  subst heq
  have hs := fwd_scan_finalize_shrink h hl0 hdm0 hsl hoff_eq hsz_eq
    (wstk_c := sp.core.wstk) (wu' := sp.core.wusable) (q_fin := end_s)
    (by obtain ⟨_, _, _, _, rfl, hlen_ar, _, _, _, _, _, _, _, hws_l, _⟩ := h; exact hws_l)
    (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hq_ge, hq_le, hp_le, _⟩ := h; omega)
    (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hq_ge, hq_le, hp_le, _⟩ := h; omega)
    (Nat.le_refl _) rfl
    (by obtain ⟨_, _, _, _, rfl, _, _, _, _, _, _, _, _, _, _, _, _, hout, _⟩ := h; exact hout)
    (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨ar_p, ag_p, fl_p, wstk_p, rfl, hlen_ar, _, _⟩ := h
  have hlen_wv : 2 * scan_lit + 1 < s0.core.wvec.length := by
    rw [hlen_ar.core_ok.wvec_len]
    have : s0.core.cur_vars ≤ c.max_vars := hlen_ar.core_ok.cur_vars_le
    have := hlen_ar.core_ok.wlen_le; omega
  have hwv_self : s0.core.wvec.set (2 * scan_lit + 1) (BitVec.ofNat 32 (end_s - off_s)) =
      s0.core.wvec := by
    rw [hsz_eq]; unfold fullWatchSizeCore
    rw [List.getElem?_eq_getElem hlen_wv, Option.getD_some, BitVec.ofNat_toNat]
    simp [BitVec.setWidth_eq]
  dsimp only at hs; rw [hwv_self] at hs; exact hs

private def ScanCompactInv (c : FullCfg) (s0 sb : FullState) (off_s end_s p_b q_b p_c q_c : Nat)
    (R : Mem 64 → Prop) (mc : Mem 64) : Prop :=
  ∃ wstk_c : List (BitVec 32),
    wstk_c.length = c.wcap ∧ q_b ≤ q_c ∧ p_b ≤ p_c ∧ q_c ≤ p_c ∧ p_c ≤ end_s ∧
    q_c - q_b = p_c - p_b ∧
    (∀ idx, idx < off_s ∨ end_s ≤ idx → wstk_c[idx]? = s0.core.wstk[idx]?) ∧
    (∀ idx < q_b - off_s, wstk_c[off_s + idx]? = sb.core.wstk[off_s + idx]?) ∧
    (∀ idx < q_c - q_b, wstk_c[q_b + idx]? = sb.core.wstk[p_b + idx]?) ∧
    (∀ idx, p_c ≤ idx → idx < end_s → wstk_c[idx]? = sb.core.wstk[idx]?) ∧
    (FullMem c { sb with core := { sb.core with wstk := wstk_c } } ⋆ R) mc

private theorem ScanCompactInv.step {c : FullCfg} {s0 sb : FullState}
    {off_s end_s p_b q_b p_c q_c : Nat} {R : Mem 64 → Prop} {mc : Mem 64}
    {wstk_c : List (BitVec 32)}
    (hwc_l : wstk_c.length = c.wcap) (hqb_off : off_s ≤ q_b)
    (hqc_ge : q_b ≤ q_c) (hpc_ge : p_b ≤ p_c)
    (hqc_le : q_c ≤ p_c) (hpc_lt : p_c < end_s) (hdiff : q_c - q_b = p_c - p_b)
    (hout_c : ∀ idx, idx < off_s ∨ end_s ≤ idx → wstk_c[idx]? = s0.core.wstk[idx]?)
    (hpref_c : ∀ idx < q_b - off_s, wstk_c[off_s + idx]? = sb.core.wstk[off_s + idx]?)
    (hmid_c : ∀ idx < q_c - q_b, wstk_c[q_b + idx]? = sb.core.wstk[p_b + idx]?)
    (hsuf_c : ∀ idx, p_c ≤ idx → idx < end_s → wstk_c[idx]? = sb.core.wstk[idx]?)
    (hpc_ws : p_c < wstk_c.length) (hqc_ws : q_c < wstk_c.length)
    (hmn : (FullMem c { sb with core :=
      { sb.core with wstk := wstk_c.set q_c (wstk_c[p_c]'hpc_ws) } } ⋆ R) mc) :
    ScanCompactInv c s0 sb off_s end_s p_b q_b (p_c + 1) (q_c + 1) R mc := by
  refine ⟨_, by simp [hwc_l], by omega, by omega, by omega, by omega, by omega,
    fun idx hidx => by rw [List.getElem?_set_ne (by omega)]; exact hout_c idx hidx,
    fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hpref_c idx hi,
    fun idx hi => ?_,
    fun idx hi1 hi2 => by rw [List.getElem?_set_ne (by omega)]; exact hsuf_c idx (by omega) hi2,
    hmn⟩
  rcases Nat.lt_or_eq_of_le (by omega : idx ≤ q_c - q_b) with h | h
  · rw [List.getElem?_set_ne (by omega)]; exact hmid_c idx h
  · rw [show q_b + idx = q_c by omega, List.getElem?_set_self hqc_ws,
      show p_b + idx = p_c by omega, ← List.getElem?_eq_getElem hpc_ws]
    exact hsuf_c p_c (Nat.le_refl _) hpc_lt

private def ScanZeroInv (c : FullCfg) (s0 sb : FullState) (off_s end_s p_b q_b q_c cd : Nat)
    (R : Mem 64 → Prop) (md : Mem 64) : Prop :=
  ∃ wstk_d : List (BitVec 32),
    wstk_d.length = c.wcap ∧ q_c ≤ cd ∧ cd ≤ end_s ∧
    (∀ idx, idx < off_s ∨ end_s ≤ idx → wstk_d[idx]? = s0.core.wstk[idx]?) ∧
    (∀ idx < q_b - off_s, wstk_d[off_s + idx]? = sb.core.wstk[off_s + idx]?) ∧
    (∀ idx < q_c - q_b, wstk_d[q_b + idx]? = sb.core.wstk[p_b + idx]?) ∧
    (FullMem c { sb with core := { sb.core with wstk := wstk_d } } ⋆ R) md

private theorem ScanZeroInv.step {c : FullCfg} {s0 sb : FullState}
    {off_s end_s p_b q_b q_c cd : Nat} {R : Mem 64 → Prop} {md : Mem 64}
    {wstk_d : List (BitVec 32)}
    (hwd_l : wstk_d.length = c.wcap) (hqb_off : off_s ≤ q_b) (hqb_le : q_b ≤ q_c)
    (hcd_ge : q_c ≤ cd) (hcd_lt : cd < end_s)
    (hout_d : ∀ idx, idx < off_s ∨ end_s ≤ idx → wstk_d[idx]? = s0.core.wstk[idx]?)
    (hpref_d : ∀ idx < q_b - off_s, wstk_d[off_s + idx]? = sb.core.wstk[off_s + idx]?)
    (hmid_d : ∀ idx < q_c - q_b, wstk_d[q_b + idx]? = sb.core.wstk[p_b + idx]?)
    (_hcd_ws : cd < wstk_d.length)
    (hm : (FullMem c { sb with core := { sb.core with wstk := wstk_d.set cd 0xFFFFFFFF#32 } } ⋆
      R) md) :
    ScanZeroInv c s0 sb off_s end_s p_b q_b q_c (cd + 1) R md :=
  ⟨_, by simp [hwd_l], by omega, by omega,
   fun idx hidx => by rw [List.getElem?_set_ne (by omega)]; exact hout_d idx hidx,
   fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hpref_d idx hi,
   fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hmid_d idx hi, hm⟩

private theorem fwd_scan_ng_of_and {sp : FullState} {cr : Nat}
    (har_len : cr < sp.core.arena.length)
    (hc : (sp.core.arena[cr]'har_len &&& 524288#32) = 0#32) :
    fullArenaClauseGarb sp cr = false := by
  unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
  rw [List.getElem?_eq_getElem har_len, Option.getD_some, hc]; rfl

private def OccJPost {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    (s0 sp : FullState) (cref : BitVec 32) (scan_lit off_s end_s p q : Nat)
    (dsz cr : BitVec 32) (R : Mem 64 → Prop) (mp : Mem 64)
    (miss_b cand_b : BitVec 32) (sat_cr_b : Bool) (j_b : BitVec 32) (ms : Mem 64) : Prop :=
  (sat_cr_b = true → ∃ sg : FullState,
    ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s (p + 2) q sg ∧ (FullMem c sg ⋆ R) ms) ∧
  (sat_cr_b = false → ms = mp ∧
    (miss_b = 0#32 → j_b = dsz ∧ (cand_b ≠ 0xFFFFFFFF#32 →
      cand_b.toNat ∈ fullArenaClauseLits s0 cref.toNat ∧
      cand_b.toNat ^^^ 1 ∈ fullArenaClauseLits sp cr.toNat ∧
      ∀ t < dsz.toNat,
        let dl := (sp.core.arena[cr.toNat + 3 + t]?.getD 0#32).toNat
        dl ∈ fullArenaClauseLits s0 cref.toNat ∨ s0.core.vals[dl]?.getD 0#8 = 0xFF#8 ∨
        dl = cand_b.toNat ^^^ 1)))

private def OccJLoopInv (s0 sp : FullState) (cref cr dsz cand_j j : BitVec 32) : Prop :=
  j.toNat ≤ dsz.toNat ∧
  (cand_j = 0xFFFFFFFF#32 → ∀ t < j.toNat,
    let dl := (sp.core.arena[cr.toNat + 3 + t]?.getD 0#32).toNat
    dl ∈ fullArenaClauseLits s0 cref.toNat ∨ s0.core.vals[dl]?.getD 0#8 = 0xFF#8) ∧
  (cand_j ≠ 0xFFFFFFFF#32 →
    cand_j.toNat ∈ fullArenaClauseLits s0 cref.toNat ∧
    cand_j.toNat ^^^ 1 ∈ fullArenaClauseLits sp cr.toNat ∧
    ∀ t < j.toNat,
      let dl := (sp.core.arena[cr.toNat + 3 + t]?.getD 0#32).toNat
      dl ∈ fullArenaClauseLits s0 cref.toNat ∨ s0.core.vals[dl]?.getD 0#8 = 0xFF#8 ∨
      dl = cand_j.toNat ^^^ 1)

private theorem fwd_scan_occ_subsumed {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 : FullState} {cref : BitVec 32} {scan_lit off_s end_s p q : Nat} {sp : FullState}
    (hinv_p : ScanLoopInv c F0 F_cur s0 cref scan_lit off_s end_s p q sp)
    (hl0 : s0.core.cur_level = 0) (href0 : cref.toNat ∈ fullArenaClauseRefs s0)
    {cr dsz cand_b : BitVec 32} (hal : sp.core.arena.length = c.arena_cap)
    (hcr_lt : cr.toNat + 3 + dsz.toNat ≤ c.arena_cap)
    (href_cr : cr.toNat ∈ fullArenaClauseRefs sp) (hng_cr : fullArenaClauseGarb sp cr.toNat = false)
    (hdsz : dsz.toNat = fullArenaClauseSizeCore sp.core cr.toNat)
    (hnegD : cand_b.toNat ^^^ 1 ∈ fullArenaClauseLits sp cr.toNat)
    (hallD : ∀ t < dsz.toNat,
      let dl := (sp.core.arena[cr.toNat + 3 + t]?.getD 0#32).toNat
      dl ∈ fullArenaClauseLits s0 cref.toNat ∨ s0.core.vals[dl]?.getD 0#8 = 0xFF#8 ∨
      dl = cand_b.toNat ^^^ 1) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((fullArenaClauseLits s0 cref.toNat).filter (· != cand_b.toNat))) := by
  obtain ⟨ar_p, ag_p, fl_p, wstk_p, rfl, hlen_ar, hw_ar, hnd_ar, hrefs_ar, _, hng_ar, _, hlits_ar,
      _⟩ := hinv_p
  let s_ar : FullState :=
    { s0 with core := { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p } }
  have hD_ok : ∀ l ∈ fullArenaClauseLits s_ar cr.toNat,
      l ∈ fullArenaClauseLits s_ar cref.toNat ∨ s_ar.core.vals[l]?.getD 0#8 = 0xFF#8 ∨
      l = cand_b.toNat ^^^ 1 := by
    intro l hl; change l ∈ fullArenaClauseLitsCore s_ar.core cr.toNat at hl
    change dsz.toNat = fullArenaClauseSizeCore s_ar.core cr.toNat at hdsz
    have hlt_ar : cr.toNat + 3 + fullArenaClauseSizeCore s_ar.core cr.toNat ≤
        s_ar.core.arena.length := by
      rw [hlen_ar.core_ok.arena_len_arr, ← hdsz]; exact hcr_lt
    rw [mem_fullArenaClauseLitsCore_iff hlt_ar] at hl
    obtain ⟨t, ht, rfl⟩ := hl
    rw [← hdsz] at ht
    have hlt_t : cr.toNat + 3 + t < ar_p.length := by
      rw [hlen_ar.core_ok.arena_len_arr]; omega
    have hok := hallD t ht
    rw [hlits_ar]; simpa [List.getElem?_eq_getElem hlt_t] using hok
  rw [← hlits_ar]
  exact fwd_selfsub_clause hw_ar hl0
    (hw_ar.arena.entails cref.toNat (show cref.toNat ∈ fullArenaClauseRefs s_ar from
      hrefs_ar.symm ▸ href0) hng_ar)
    (hw_ar.arena.entails cr.toNat (by exact href_cr) (by exact hng_cr))
    (hw_ar.arena.lits_lt cr.toNat (by exact href_cr) (by exact hng_cr))
    (hnd_ar cr.toNat (by exact href_cr) (by exact hng_cr)) (by exact hnegD) hD_ok

private theorem fwd_scan_j_keep {s0 sp : FullState} {cref cr dsz cand_j j dl : BitVec 32}
    (hinv : OccJLoopInv s0 sp cref cr dsz cand_j j)
    (hdl_eq : sp.core.arena[cr.toNat + 3 + j.toNat]?.getD 0#32 = dl)
    (hok : dl.toNat ∈ fullArenaClauseLits s0 cref.toNat ∨ s0.core.vals[dl.toNat]?.getD 0#8 = 0xFF#8)
    (hj1_le : j.toNat + 1 ≤ dsz.toNat) :
    OccJLoopInv s0 sp cref cr dsz cand_j (j + 1#32) := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hj1]; exact hj1_le, fun hcn t ht => ?_, fun hcs => ?_⟩
  · rw [hj1] at ht; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | h
    · exact hinv.2.1 hcn t h
    · subst h; rw [hdl_eq]; exact hok
  · obtain ⟨hmC, hnD, hall⟩ := hinv.2.2 hcs
    refine ⟨hmC, hnD, fun t ht => ?_⟩
    rw [hj1] at ht; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | h
    · exact hall t h
    · subst h; rw [hdl_eq]; exact hok.imp id (fun hf => Or.inl hf)

private theorem fwd_scan_j_cand {s0 sp : FullState} {cref cr dsz j dl : BitVec 32}
    (hc_none : ∀ t < j.toNat,
      let dl := (sp.core.arena[cr.toNat + 3 + t]?.getD 0#32).toNat
      dl ∈ fullArenaClauseLits s0 cref.toNat ∨ s0.core.vals[dl]?.getD 0#8 = 0xFF#8)
    (hdl_eq : sp.core.arena[cr.toNat + 3 + j.toNat]?.getD 0#32 = dl)
    (hmem_dln : (dl ^^^ 1#32).toNat ∈ fullArenaClauseLits s0 cref.toNat)
    (hdl_memD : dl.toNat ∈ fullArenaClauseLits sp cr.toNat)
    (hne_ff : (dl ^^^ 1#32) ≠ 0xFFFFFFFF#32) (hj1_le : j.toNat + 1 ≤ dsz.toNat) :
    OccJLoopInv s0 sp cref cr dsz (dl ^^^ 1#32) (j + 1#32) := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hneg_eq : (dl ^^^ 1#32).toNat ^^^ 1 = dl.toNat := by
    change (dl.toNat ^^^ 1) ^^^ 1 = dl.toNat; exact litNeg_litNeg dl.toNat
  refine ⟨by rw [hj1]; exact hj1_le, fun h => absurd h hne_ff, fun _ =>
    ⟨hmem_dln, by rw [hneg_eq]; exact hdl_memD, fun t ht => ?_⟩⟩
  rw [hj1] at ht; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | h
  · exact (hc_none t h).imp id (fun hf => Or.inl hf)
  · subst h; rw [hdl_eq]; exact Or.inr (Or.inr hneg_eq.symm)

private theorem fwd_scan_bin_drop_mem {c : FullCfg} {s0 sp : FullState}
    {cref w_c0 ot : BitVec 32} (hlen0 : s0.LengthsOk c) (hcv : s0.core.cur_vars ≤ c.max_vars)
    (hlm_iff : ∀ x < 2 * s0.core.cur_vars,
      s0.core.lit_mark[x]?.getD 0#8 ≠ 0#8 ↔ x ∈ fullArenaClauseLits s0 cref.toNat)
    (hotn_lt : (ot ^^^ 1#32).toNat < 2 * s0.core.cur_vars)
    (hw_eq : w_c0 &&& 0x7FFFFFFF#32 = ot) (hlm_sp : sp.core.lit_mark = s0.core.lit_mark)
    (hbd : ((w_c0 &&& 0x7FFFFFFF#32).toNat ^^^ 1) < sp.core.lit_mark.length)
    (hnz : BitVec.setWidth 32 (sp.core.lit_mark[(w_c0 &&& 0x7FFFFFFF#32).toNat ^^^ 1]'hbd) ≠
      0#32) :
    (ot ^^^ 1#32).toNat ∈ fullArenaClauseLits s0 cref.toNat := by
  have hne_c0 : (w_c0 &&& 0x7FFFFFFF#32 ^^^ 1#32) = ot ^^^ 1#32 := by rw [hw_eq]
  apply (hlm_iff _ hotn_lt).mp
  have hlt_l : (ot ^^^ 1#32).toNat < s0.core.lit_mark.length := by
    rw [hlen0.core_ok.lit_mark_len]; omega
  rw [List.getElem?_eq_getElem hlt_l, Option.getD_some]; intro heq0; apply hnz
  have hlm_eq : s0.core.lit_mark[(w_c0 &&& 0x7FFFFFFF#32).toNat ^^^ 1]'(by
      rw [hw_eq]; change (ot ^^^ 1#32).toNat < _; omega) =
      s0.core.lit_mark[(ot ^^^ 1#32).toNat]'hlt_l :=
    fwd_getElem_congr (congrArg BitVec.toNat hne_c0) _ _
  have h0 : BitVec.setWidth 32 (s0.core.lit_mark[(w_c0 &&& 0x7FFFFFFF#32).toNat ^^^ 1]'(by
      rw [hw_eq]; change (ot ^^^ 1#32).toNat < _; omega)) = 0#32 := by rw [hlm_eq, heq0]; rfl
  simpa only [hlm_sp] using h0

private theorem fwd_scan_dl_bounds {c : FullCfg} {s0 sp : FullState}
    {cr dsz j : BitVec 32} (hlen_ar : sp.core.arena.length = c.arena_cap)
    (hlits_lt : ∀ l ∈ fullArenaClauseLits sp cr.toNat, l < 2 * s0.core.cur_vars)
    (hcap : c.arena_cap < 2 * 2 ^ 28) (_href : cr.toNat ∈ fullArenaClauseRefs sp)
    (_hng : fullArenaClauseGarb sp cr.toNat = false)
    (hdsz : dsz.toNat = fullArenaClauseSizeCore sp.core cr.toNat)
    (hcr_lt : cr.toNat + 3 + dsz.toNat ≤ c.arena_cap) (hj_lt : j.toNat < dsz.toNat)
    (hcrj : (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat < sp.core.arena.length) :
    let dl := sp.core.arena[(cr.setWidth 64 + 3#64 + j.setWidth 64).toNat]'hcrj
    sp.core.arena[cr.toNat + 3 + j.toNat]?.getD 0#32 = dl ∧
    dl.toNat ∈ fullArenaClauseLits sp cr.toNat ∧
    dl.toNat < 2 * s0.core.cur_vars ∧ (dl ^^^ 1#32).toNat < 2 * s0.core.cur_vars := by
  intro dl
  have hdl_eq : sp.core.arena[cr.toNat + 3 + j.toNat]?.getD 0#32 = dl := by
    rw [List.getElem?_eq_getElem (by rw [hlen_ar]; omega), Option.getD_some]
    exact fwd_getElem_congr (by c0_bound) _ _
  have hdl_memD : dl.toNat ∈ fullArenaClauseLits sp cr.toNat := by
    change dl.toNat ∈ fullArenaClauseLitsCore sp.core cr.toNat
    rw [mem_fullArenaClauseLitsCore_iff (by rw [hlen_ar]; omega)]
    exact ⟨j.toNat, by rw [← hdsz]; exact hj_lt,
      congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _)⟩
  have hdl_lt : dl.toNat < 2 * s0.core.cur_vars := hlits_lt _ hdl_memD
  have hdln_lt : (dl ^^^ 1#32).toNat < 2 * s0.core.cur_vars := by
    change dl.toNat ^^^ 1 < 2 * s0.core.cur_vars
    have := fullInv_var_xor1 dl.toNat; omega
  exact ⟨hdl_eq, hdl_memD, hdl_lt, hdln_lt⟩

private theorem fwd_scan_dl_c0_info {c : FullCfg} {s0 sp : FullState}
    {cr wcr dsz j : BitVec 32} (hwcr_eq : wcr = cr)
    (hlen_ar : sp.core.arena.length = c.arena_cap)
    (hlm_len : sp.core.lit_mark.length = 2 * c.max_vars)
    (hval_len : sp.core.vals.length = 2 * c.max_vars) (hcv_le : s0.core.cur_vars ≤ c.max_vars)
    (hlits_lt : ∀ l ∈ fullArenaClauseLits sp cr.toNat, l < 2 * s0.core.cur_vars)
    (hcap : c.arena_cap < 2 * 2 ^ 28) (href : cr.toNat ∈ fullArenaClauseRefs sp)
    (hng : fullArenaClauseGarb sp cr.toNat = false)
    (hdsz : dsz.toNat = fullArenaClauseSizeCore sp.core cr.toNat)
    (hcr_lt : cr.toNat + 3 + dsz.toNat ≤ c.arena_cap) (hj_lt : j.toNat < dsz.toNat)
    (hcrj : (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat < sp.core.arena.length) :
    let dl := sp.core.arena[(cr.setWidth 64 + 3#64 + j.setWidth 64).toNat]'hcrj
    sp.core.arena[cr.toNat + 3 + j.toNat]?.getD 0#32 = dl ∧
    dl.toNat ∈ fullArenaClauseLits sp cr.toNat ∧
    dl.toNat < 2 * s0.core.cur_vars ∧ (dl ^^^ 1#32).toNat < 2 * s0.core.cur_vars ∧
    (∃ hcrj_c0 : (BitVec.setWidth 64 wcr + 3#64 + j.setWidth 64).toNat < sp.core.arena.length,
      (BitVec.setWidth 64 (sp.core.arena[(BitVec.setWidth 64 wcr + 3#64 +
          j.setWidth 64).toNat]'hcrj_c0)).toNat < sp.core.lit_mark.length ∧
      (BitVec.setWidth 64 (sp.core.arena[(BitVec.setWidth 64 wcr + 3#64 +
          j.setWidth 64).toNat]'hcrj_c0)).toNat < sp.core.vals.length ∧
      (BitVec.setWidth 64 ((sp.core.arena[(BitVec.setWidth 64 wcr + 3#64 +
          j.setWidth 64).toNat]'hcrj_c0) ^^^ 1#32)).toNat < sp.core.lit_mark.length ∧
      sp.core.arena[(BitVec.setWidth 64 wcr + 3#64 + j.setWidth 64).toNat]'hcrj_c0 = dl) ∧
    (∀ hbd : (wcr.toNat + BitVec.toNat (3 : BitVec 64) + j.toNat) % 2 ^ 64 <
        sp.core.arena.length,
      sp.core.arena[(wcr.toNat + BitVec.toNat (3 : BitVec 64) + j.toNat) % 2 ^ 64]'hbd = dl) := by
  subst hwcr_eq
  intro dl
  obtain ⟨hdl_eq, hdl_memD, hdl_lt, hdln_lt⟩ :=
    fwd_scan_dl_bounds hlen_ar hlits_lt hcap href hng hdsz hcr_lt hj_lt hcrj
  refine ⟨hdl_eq, hdl_memD, hdl_lt, hdln_lt, ⟨hcrj, ?_, ?_, ?_, rfl⟩, fun _ =>
    fwd_getElem_congr (by c0_bound) _ _⟩
  · rw [hlm_len, fwd_zext32_toNat]; exact Nat.lt_of_lt_of_le hdl_lt (Nat.mul_le_mul_left 2 hcv_le)
  · rw [hval_len, fwd_zext32_toNat]; exact Nat.lt_of_lt_of_le hdl_lt (Nat.mul_le_mul_left 2 hcv_le)
  · rw [hlm_len, fwd_zext32_toNat]; exact Nat.lt_of_lt_of_le hdln_lt (Nat.mul_le_mul_left 2 hcv_le)

private theorem fwd_scan_watch_bounds {c : FullCfg} {F_cur : List (List Nat)} {s0 : FullState}
    {scan_lit : BitVec 32} (hlen0 : s0.LengthsOk c) (hdw0 : DenseWatchesInv F_cur s0.core)
    (hscan_lt : scan_lit.toNat < 2 * s0.core.cur_vars)
    (hlv0 : (scan_lit.setWidth 64 <<< (1 : Nat)).toNat < s0.core.wvec.length)
    (hlv1 : (scan_lit.setWidth 64 <<< (1 : Nat) + 1#64).toNat < s0.core.wvec.length)
    {off_s sz_s end_s : BitVec 64}
    (hoff_def : off_s =
      (s0.core.wvec[(scan_lit.setWidth 64 <<< (1 : Nat)).toNat]'hlv0).setWidth 64)
    (hsz_def : sz_s =
      (s0.core.wvec[(scan_lit.setWidth 64 <<< (1 : Nat) + 1#64).toNat]'hlv1).setWidth 64)
    (hend_def : end_s = off_s + sz_s) :
    off_s.toNat = fullWatchOffCore s0.core scan_lit.toNat ∧
    sz_s.toNat = fullWatchSizeCore s0.core scan_lit.toNat ∧
    end_s.toNat = off_s.toNat + sz_s.toNat ∧
    ((s0.core.wvec[2 * scan_lit.toNat % 2 ^ 64]'(by
        rw [hlen0.core_ok.wvec_len]; have := hlen0.core_ok.cur_vars_le
        have := c.hmaxv; unfold dimacsBound at this; omega)).toNat +
      (s0.core.wvec[(2 * scan_lit.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64]'(by
        rw [hlen0.core_ok.wvec_len]; have := hlen0.core_ok.cur_vars_le
        have := c.hmaxv; unfold dimacsBound at this; simp; omega)).toNat) % 2 ^ 64 =
      end_s.toNat ∧
    end_s.toNat ≤ c.wcap := by
  have hmx := c.hmaxv; have hwc := c.hwcap; unfold dimacsBound at hmx hwc
  have hcv_le := hlen0.core_ok.cur_vars_le; have hwlen_le := hlen0.core_ok.wlen_le
  have hbd := hdw0.layout.bounds scan_lit.toNat hscan_lt
  have hoff_eq : off_s.toNat = fullWatchOffCore s0.core scan_lit.toNat := by
    rw [hoff_def]; unfold fullWatchOffCore
    rw [List.getElem?_eq_getElem (by rw [hlen0.core_ok.wvec_len]; omega), Option.getD_some,
      fwd_zext32_toNat]
    exact congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _)
  have hsz_s_eq : sz_s.toNat = fullWatchSizeCore s0.core scan_lit.toNat := by
    rw [hsz_def]; unfold fullWatchSizeCore
    rw [List.getElem?_eq_getElem (by rw [hlen0.core_ok.wvec_len]; omega), Option.getD_some,
      fwd_zext32_toNat]
    exact congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _)
  have hend_eq : end_s.toNat = off_s.toNat + sz_s.toNat := by
    rw [hend_def, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hoff_eq, hsz_s_eq, hend_eq, ?_, by
    rw [hend_eq, hoff_eq, hsz_s_eq]; exact Nat.le_trans hbd hwlen_le⟩
  have h1 : (s0.core.wvec[2 * scan_lit.toNat % 2 ^ 64]'(by
      rw [hlen0.core_ok.wvec_len]; omega)).toNat = off_s.toNat := by
    rw [hoff_eq]; unfold fullWatchOffCore
    rw [List.getElem?_eq_getElem (by rw [hlen0.core_ok.wvec_len]; omega), Option.getD_some]
    exact congrArg BitVec.toNat (fwd_getElem_congr (by omega) _ _)
  have h2 : (s0.core.wvec[(2 * scan_lit.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64]'(by
      rw [hlen0.core_ok.wvec_len]; simp; omega)).toNat = sz_s.toNat := by
    rw [hsz_s_eq]; unfold fullWatchSizeCore
    rw [List.getElem?_eq_getElem (by rw [hlen0.core_ok.wvec_len]; omega), Option.getD_some]
    exact congrArg BitVec.toNat (fwd_getElem_congr (by simp; omega) _ _)
  rw [h1, h2, Nat.mod_eq_of_lt (by omega), hend_eq]

private theorem fwd_scan_dsz_info {c : FullCfg} {sp : FullState}
    {p : BitVec 64} {cr : BitVec 32} (hlen_ar : sp.core.arena.length = c.arena_cap)
    (hws_l : sp.core.wstk.length = c.wcap) (hend_wc : p.toNat + 1 < c.wcap)
    (hcap : c.arena_cap < 2 * 2 ^ 28) (hcr_lt : cr.toNat + 3 ≤ c.arena_cap)
    (hcr_eq : sp.core.wstk[(p.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64]'(by
      rw [hws_l]; simp; omega) = cr)
    (hcr2_ar : (cr.setWidth 64 + 2#64).toNat < sp.core.arena.length) :
    let dsz := sp.core.arena[(cr.setWidth 64 + 2#64).toNat]'hcr2_ar
    dsz.toNat = fullArenaClauseSizeCore sp.core cr.toNat ∧
    ∀ (hw1 : (p + (1 : BitVec 64)).toNat < sp.core.wstk.length)
      (hbd : (BitVec.setWidth 64 (sp.core.wstk[(p + (1 : BitVec 64)).toNat]'hw1) +
        (2 : BitVec 64)).toNat < sp.core.arena.length),
      sp.core.wstk[(p + (1 : BitVec 64)).toNat]'hw1 = cr ∧
      sp.core.arena[(sp.core.wstk[(p.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64].toNat +
        BitVec.toNat (2 : BitVec 64)) % 2 ^ 64] = dsz := by
  intro dsz
  have hdsz_eq : dsz.toNat = fullArenaClauseSizeCore sp.core cr.toNat := by
    unfold dsz fullArenaClauseSizeCore
    rw [List.getElem?_eq_getElem (by rw [hlen_ar]; omega), Option.getD_some]
    exact congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _)
  refine ⟨hdsz_eq, fun hw1 _ => ?_⟩
  have hcr_p1' : sp.core.wstk[(p + (1 : BitVec 64)).toNat]'hw1 = cr :=
    (fwd_getElem_congr (BitVec.toNat_add _ _) _ _).trans hcr_eq
  have hdsz_idx : (sp.core.wstk[(p.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64].toNat +
      BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 = (cr.setWidth 64 + 2#64).toNat := by
    rw [hcr_eq]; c0_bound
  exact ⟨hcr_p1', fwd_getElem_congr hdsz_idx _ _⟩

private abbrev sL {ts rs : List Ty} (op : OpCode ts rs) (args : Tup (Arg Val) ts)
    (k : Tup Val rs → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := ts, code := op, args := args } k

private abbrev fwdScanGarbFlagsExpr (c : FullCfg) (cr_v dsz_v cand_j j : Val i32)
    (Bj : Cont [i32, i32, Ty.bool, i32]) : Expr Val Cont [i32] :=
  Expr.group
    (fun (Js : Tup Cont [[i32]]) =>
      Blocks.cons
        (fun (p_1 : Tup Val [i32]) =>
          sL (OpCode.cmp CmpOp.ult i32 Ty.bool) (Arg.var p_1.fst, Arg.var dsz_v, ()) fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (sL (OpCode.zext 32 64) (Arg.var cr_v, ()) fun p =>
             sL (OpCode.add i64) (Arg.var p.fst, Arg.imm 3, ()) fun p =>
             sL (OpCode.zext 32 64) (Arg.var p_1.fst, ()) fun p_3 =>
             sL (OpCode.add i64) (Arg.var p.fst, Arg.var p_3.fst, ()) fun p =>
             sL (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
             sL (OpCode.add i64) (Arg.var c.pArena, Arg.var p.fst, ()) fun p =>
             Expr.load i32 (Arg.var p.fst) fun ld =>
             Expr.group
               (fun (_Js1 : Tup Cont [[]]) =>
                 Blocks.cons
                   (fun (_p : Tup Val []) =>
                     sL (OpCode.add i32) (Arg.var p_1.fst, Arg.imm 1, ()) fun p =>
                     Expr.jump Js.fst (Arg.var p.fst, ()))
                   Blocks.nil)
               fun Js_in =>
               sL (OpCode.zext 32 64) (Arg.var ld, ()) fun p =>
               sL (OpCode.add i64) (Arg.var c.pVals, Arg.var p.fst, ()) fun p =>
               Expr.load i8 (Arg.var p.fst) fun ld_1 =>
               sL (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p =>
               sL (OpCode.sext 8 32) (Arg.var ld_1, ()) fun p_4 =>
               sL (OpCode.sext 8 32) (Arg.var p.fst, ()) fun p =>
               sL (OpCode.cmp CmpOp.eq i32 Ty.bool) (Arg.var p_4.fst, Arg.var p.fst, ()) fun p =>
               Expr.jnz (Arg.var p.fst)
                 (sL (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p =>
                  sL (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p =>
                  sL (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
                  sL (OpCode.add i64) (Arg.var c.pFlags, Arg.var p.fst, ()) fun p_addr =>
                  sL (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p_5 =>
                  sL (OpCode.zext 32 64) (Arg.var p_5.fst, ()) fun p_6 =>
                  sL (OpCode.mul i64) (Arg.var p_6.fst, Arg.imm 4, ()) fun p =>
                  sL (OpCode.add i64) (Arg.var c.pFlags, Arg.var p.fst, ()) fun p =>
                  Expr.load i32 (Arg.var p.fst) fun ld =>
                  sL (OpCode.or i32) (Arg.var ld, Arg.imm 16, ()) fun p =>
                  Expr.store (Arg.var p.fst) (Arg.var p_addr.fst) (Expr.jump Js_in.fst ()))
                 (Expr.jump Js_in.fst ()))
            (Expr.jump (Bj, ()).fst
              (Arg.imm 0, Arg.var cand_j, Arg.imm true, Arg.var j, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem fwd_scan_garb_flags_wp (Γ : Env) (c : FullCfg) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (s0 sp sg0 : FullState) (R : Mem 64 → Prop)
    (cref cr_v dsz_v cr cand_j j : BitVec 32) (scan_lit : BitVec 32)
    (off_s end_s : Nat) (p q : BitVec 64) (m mj_occ : Mem 64)
    (Q : Post [i32]) (X : XPost) (Bj : Cont [i32, i32, Ty.bool, i32])
    (hcr2_ar : (cr.setWidth 64 + 2#64).toNat < sp.core.arena.length)
    (hcr_v : cr_v = cr) (hdsz_v : dsz_v = sp.core.arena[(cr.setWidth 64 + 2#64).toNat]'hcr2_ar)
    (hmx : c.max_vars < 2 * 2 ^ 28) (harc : c.arena_cap < 2 * 2 ^ 28)
    (hcv_le : s0.core.cur_vars ≤ c.max_vars)
    (_hlen0 : FullState.LengthsOk c s0) (hlen_ar : sp.core.arena.length = c.arena_cap)
    (hcr_dsz_cap : cr.toNat + 3 + (sp.core.arena[(cr.setWidth 64 + 2#64).toNat]'hcr2_ar).toNat ≤
      c.arena_cap)
    (hdsz_eq : (sp.core.arena[(cr.setWidth 64 + 2#64).toNat]'hcr2_ar).toNat =
      fullArenaClauseSizeCore sp.core cr.toNat)
    (hlits_sp : ∀ l ∈ fullArenaClauseLits sp cr.toNat, l < 2 * s0.core.cur_vars)
    (har_g_len : sg0.core.arena.length = c.arena_cap)
    (hfl_g_len : sg0.core.flags.length = c.max_vars)
    (hvals_g_len : sg0.core.vals.length = 2 * c.max_vars)
    (hsg0_ar : ∀ (i : Nat) (h1 : i < sg0.core.arena.length) (h2 : i < sp.core.arena.length),
      i ≠ cr.toNat → sg0.core.arena[i]'h1 = sp.core.arena[i]'h2)
    (hcr_ne : ∀ idx < (sp.core.arena[(cr.setWidth 64 + 2#64).toNat]'hcr2_ar).toNat,
      cr.toNat + 3 + idx ≠ cr.toNat)
    (hinv_g : ScanLoopInv c F0 F_cur s0 cref scan_lit.toNat off_s end_s (p.toNat + 2) q.toNat sg0)
    (hm : (FullMem c sg0 ⋆ R) m)
    (hBj : ∀ (r : Tup Val [i32, i32, Ty.bool, i32]) (m' : Mem 64),
      (match r with
        | (miss_b, cand_b, sat_cr_b, j_b, PUnit.unit) =>
          @OccJPost c F0 F_cur s0 sp cref scan_lit.toNat off_s end_s p.toNat q.toNat
            (sp.core.arena[(cr.setWidth 64 + 2#64).toNat]'hcr2_ar) cr R mj_occ
            miss_b cand_b sat_cr_b j_b m') → Bj r m') :
    wp Γ Q X (fwdScanGarbFlagsExpr c cr_v dsz_v cand_j j Bj) m := by
  let dsz := sp.core.arena[(BitVec.setWidth 64 cr + 2#64).toNat]'hcr2_ar
  rw [hcr_v, hdsz_v]
  change wp Γ Q X (fwdScanGarbFlagsExpr c cr dsz cand_j j Bj) m
  dsimp only [fwdScanGarbFlagsExpr, sL]
  refine wp_loop_group (ts := [i32])
    (fun rem_m (mj, ()) mm => ∃ fl_m : List (BitVec 32),
      fl_m.length = c.max_vars ∧ mj.toNat ≤ dsz.toNat ∧ rem_m = dsz.toNat - mj.toNat ∧
      (FullMem c { sg0 with core := { sg0.core with flags := fl_m } } ⋆ R) mm)
    ?_ ?_
  · rintro Lm rem_m ⟨mj, ⟨⟩⟩ mm hLm ⟨fl_m, hflm, hmj_le, rfl, hmm⟩
    have hcr_dsz_le : cr.toNat + 3 + dsz.toNat ≤ c.arena_cap := by
      simpa only [dsz, BitVec.toNat_add, fwd_zext32_toNat, show (2#64).toNat = 2 from rfl] using
        hcr_dsz_cap
    c0_hsplit
    · have hmj_lt : mj.toNat < dsz.toNat := hc
      have hcr_mj : (cr.setWidth 64 + 3#64 + mj.setWidth 64).toNat < sg0.core.arena.length := by
        rw [har_g_len]; c0_bound
      have hmj_c0 : cr.toNat + 3 + mj.toNat =
          (cr.setWidth 64 + 3#64 + mj.setWidth 64).toNat := by c0_bound
      have hml_eq : sg0.core.arena[(cr.setWidth 64 + 3#64 + mj.setWidth 64).toNat]'hcr_mj =
          sp.core.arena[cr.toNat + 3 + mj.toNat]'(by rw [hlen_ar]; omega) := by
        rw [← fwd_getElem_congr hmj_c0 (by rw [hmj_c0]; exact hcr_mj) hcr_mj]
        exact hsg0_ar _ _ _ (hcr_ne mj.toNat hmj_lt)
      have hml_mem : (sg0.core.arena[(cr.setWidth 64 + 3#64 + mj.setWidth 64).toNat]'hcr_mj).toNat ∈
          fullArenaClauseLits sp cr.toNat := by
        rw [hml_eq]
        have hlt_ar_sp : cr.toNat + 3 + fullArenaClauseSizeCore sp.core cr.toNat ≤
            sp.core.arena.length := by
          rw [hlen_ar, ← hdsz_eq]; exact hcr_dsz_cap
        change (sp.core.arena[cr.toNat + 3 + mj.toNat]'_).toNat ∈
          fullArenaClauseLitsCore sp.core cr.toNat
        rw [mem_fullArenaClauseLitsCore_iff hlt_ar_sp]
        exact ⟨mj.toNat, by rw [← hdsz_eq]; exact hmj_lt, rfl⟩
      have hml_lt := hlits_sp _ hml_mem
      have hml_vals : ((sg0.core.arena[(cr.setWidth 64 + 3#64 +
          mj.setWidth 64).toNat]'hcr_mj).setWidth 64).toNat < sg0.core.vals.length := by
        rw [hvals_g_len, fwd_zext32_toNat]; omega
      have hml_fl : ((sg0.core.arena[(cr.setWidth 64 + 3#64 + mj.setWidth 64).toNat]'hcr_mj >>>
          (1 : Nat)).setWidth 64).toNat < fl_m.length := by rw [hflm]; c0_bound
      have hmj1 : (mj + 1#32).toNat = mj.toNat + 1 :=
        BitVec.toNat_add_of_lt (Nat.lt_of_le_of_lt hmj_lt dsz.isLt)
      c0_hsteps_nogrp
      refine wp_join0 (P := fun mj_m => ∃ fl' : List (BitVec 32), fl'.length = c.max_vars ∧
          (FullMem c { sg0 with core := { sg0.core with flags := fl' } } ⋆ R) mj_m)
        (fun _ mj_m ⟨fl', hfl', hmj_m⟩ => by
          c0_hsteps!; exact hLm (dsz.toNat - (mj + 1#32).toNat) (mj + 1#32, ()) mj_m
            (by omega) ⟨fl', hfl', by omega, rfl, hmj_m⟩)
        (fun J hJ => by
          c0_hsplit
          · c0_hsteps!; exact hJ _ ⟨_, by simp [hflm], hm⟩
          · c0_hsteps!; exact hJ mm ⟨fl_m, hflm, hmm⟩)
    · c0_hsteps!
      exact hBj (0#32, cand_j, true, j, ()) mm
        ⟨fun _ => ⟨_, fwd_scan_with_flags hinv_g hflm, hmm⟩,
         fun h => False.elim (Bool.noConfusion h)⟩
  · intro Lm hLm; c0_hsteps!
    exact hLm dsz.toNat (0#32, ()) _ ⟨sg0.core.flags, hfl_g_len, Nat.zero_le _, by simp, hm⟩

private abbrev fwdScanCompactExpr (c : FullCfg) (scan_lit : Val i32) (h_hdr : Val i64)
    (p_b q_b off_s end_s : Val i64) (Jf : Cont [i64, i64]) : Expr Val Cont [i32] :=
  sL (OpCode.cmp CmpOp.ne i64 Ty.bool) (Arg.var p_b, Arg.var q_b, ()) fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.group
      (fun (Js : Tup Cont [[i64, i64]]) =>
        Blocks.cons
          (fun (p : Tup Val [i64, i64]) =>
            sL (OpCode.cmp CmpOp.ult i64 Ty.bool) (Arg.var p.fst, Arg.var end_s, ()) fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (sL (OpCode.mul i64) (Arg.var p.snd.fst, Arg.imm 4, ()) fun p_2 =>
               sL (OpCode.add i64) (Arg.var c.pWstk, Arg.var p_2.fst, ()) fun p_3 =>
               sL (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p_4 =>
               sL (OpCode.add i64) (Arg.var c.pWstk, Arg.var p_4.fst, ()) fun p_5 =>
               Expr.load i32 (Arg.var p_5.fst) fun ld =>
               Expr.store (Arg.var ld) (Arg.var p_3.fst)
                 (sL (OpCode.add i64) (Arg.var p.snd.fst, Arg.imm 1, ()) fun p_6 =>
                  sL (OpCode.add i64) (Arg.var p.fst, Arg.imm 1, ()) fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, Arg.var p_6.fst, ())))
              (Expr.group
                (fun (Js : Tup Cont [[i64]]) =>
                  Blocks.cons
                    (fun (p_2 : Tup Val [i64]) =>
                      sL (OpCode.cmp CmpOp.ult i64 Ty.bool)
                        (Arg.var p_2.fst, Arg.var end_s, ()) fun p_3 =>
                      Expr.jnz (Arg.var p_3.fst)
                        (sL (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 4, ()) fun p =>
                         sL (OpCode.add i64) (Arg.var c.pWstk, Arg.var p.fst, ()) fun p =>
                         Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
                           (sL (OpCode.add i64) (Arg.var p_2.fst, Arg.imm 1, ()) fun p =>
                            Expr.jump Js.fst (Arg.var p.fst, ())))
                        (sL (OpCode.zext 32 64) (Arg.var scan_lit, ()) fun p_4 =>
                         sL (OpCode.sext 32 64) (Arg.imm 1, ()) fun p_5 =>
                         sL (OpCode.shl i64) (Arg.var p_4.fst, Arg.var p_5.fst, ()) fun p_6 =>
                         sL (OpCode.add i64) (Arg.var p_6.fst, Arg.imm 1, ()) fun p_7 =>
                         sL (OpCode.mul i64) (Arg.var p_7.fst, Arg.imm 4, ()) fun p_8 =>
                         sL (OpCode.add i64) (Arg.var c.pWvec, Arg.var p_8.fst, ()) fun p_9 =>
                         sL (OpCode.sub i64) (Arg.var p.snd.fst, Arg.var off_s, ()) fun p_10 =>
                         sL (OpCode.trunc 64 32) (Arg.var p_10.fst, ()) fun p_11 =>
                         Expr.store (Arg.var p_11.fst) (Arg.var p_9.fst)
                           (sL (OpCode.add i64) (Arg.var h_hdr, Arg.imm 464, ()) fun p_12 =>
                            Expr.load i64 (Arg.var p_12.fst) fun ld =>
                            sL (OpCode.sub i64) (Arg.var end_s, Arg.var p.snd.fst, ()) fun p_13 =>
                            sL (OpCode.add i64) (Arg.var ld, Arg.var p_13.fst, ()) fun p_14 =>
                            sL (OpCode.add i64) (Arg.var h_hdr, Arg.imm 464, ()) fun p_15 =>
                            Expr.store (Arg.var p_14.fst) (Arg.var p_15.fst)
                              (Expr.jump (Jf, ()).fst (Arg.var p.fst, Arg.var p.snd.fst, ())))))
                    Blocks.nil)
                fun Js => Expr.jump Js.fst (Arg.var p.snd.fst, ())))
          Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.var p_b, Arg.var q_b, ()))
    (Expr.jump (Jf, ()).fst (Arg.var p_b, Arg.var q_b, ()))

private theorem fwd_scan_compact_wp (Γ : Env) {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 sb : FullState} {R : Mem 64 → Prop}
    {cref scan_lit : BitVec 32} {p_b q_b off_s sz_s end_s : BitVec 64}
    {mb : Mem 64} {Q : Post [i32]} {X : XPost} {Jf : Cont [i64, i64]}
    (hmx : c.max_vars < 2 * 2 ^ 28) (hwc : c.wcap < 2 * 2 ^ 28)
    (hcv_le : s0.core.cur_vars ≤ c.max_vars) (hwlen_le : s0.core.wlen ≤ c.wcap)
    (hl0 : s0.core.cur_level = 0) (hdm0 : s0.core.dense_mode ≠ 0#64)
    (hscan_lt : scan_lit.toNat < 2 * s0.core.cur_vars)
    (hoff_eq : off_s.toNat = fullWatchOff s0 scan_lit.toNat)
    (hsz_s_eq : sz_s.toNat = fullWatchSize s0 scan_lit.toNat)
    (hend_eq : end_s.toNat = off_s.toNat + sz_s.toNat)
    (hsz_lt32 : sz_s.toNat < 2 ^ 32)
    (hbd : fullWatchOff s0 scan_lit.toNat + fullWatchSize s0 scan_lit.toNat ≤ s0.core.wlen)
    (hinv_b : ScanLoopInv c F0 F_cur s0 cref scan_lit.toNat off_s.toNat end_s.toNat
      p_b.toNat q_b.toNat sb)
    (hwvec_len_b : (scan_lit.setWidth 64 <<< (1 : Nat) + 1#64).toNat < sb.core.wvec.length)
    (hmb : (FullMem c sb ⋆ R) mb)
    (hJf : ∀ (x : BitVec 64 × BitVec 64 × FullState) (mf : Mem 64),
      ScanPostOk c F0 F_cur s0 x.2.2 cref ∧ (FullMem c x.2.2 ⋆ R) mf →
      Jf (x.1, x.2.1, ()) mf) :
    wp Γ Q X (fwdScanCompactExpr c scan_lit c.hdr p_b q_b off_s end_s Jf) mb := by
  dsimp only [fwdScanCompactExpr, sL]
  have hinv_b0 := hinv_b
  obtain ⟨_, _, _, _, hsb_eq, _, _, _, _, _, _, _, _, hws_b, hqb_ge, hqb_le, hpb_le,
    hout_b, _, _, _⟩ := hinv_b0
  have hsz_core : end_s.toNat - off_s.toNat = fullWatchSizeCore s0.core scan_lit.toNat := by
    dsimp only [fullWatchSize] at hsz_s_eq; rw [hend_eq, hsz_s_eq]; omega
  have hend_wlen : end_s.toNat ≤ s0.core.wlen := by
    dsimp only [fullWatchOff, fullWatchSize] at hoff_eq hsz_s_eq
    rw [hend_eq, hoff_eq, hsz_s_eq]; exact hbd
  c0_hsplit
  · have hne_nat : p_b.toNat ≠ q_b.toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    c0_hsteps_nogrp
    refine wp_loop_group (ts := [i64, i64]) (fun rem_c (p_c, q_c, ()) mc =>
      rem_c = end_s.toNat - p_c.toNat ∧ ScanCompactInv c s0 sb off_s.toNat end_s.toNat
        p_b.toNat q_b.toNat p_c.toNat q_c.toNat R mc) ?_ ?_
    · rintro Lc rem_c ⟨p_c, q_c, ⟨⟩⟩ mc hLc ⟨rfl, wstk_c, hwc_l, hqc_ge, hpc_ge,
        hqc_le, hpc_le, hdiff, hout_c, hpref_c, hmid_c, hsuf_c, hmc⟩
      c0_hsplit
      · have hpc_lt : p_c.toNat < end_s.toNat := hc
        have hlt_diff : q_c.toNat < p_c.toNat := by omega
        have hpc_ws : p_c.toNat < wstk_c.length := by rw [hwc_l]; omega
        have hqc_ws : q_c.toNat < wstk_c.length := by rw [hwc_l]; omega
        have hp1 : (p_c + 1#64).toNat = p_c.toNat + 1 := by c0_bound
        have hq1 : (q_c + 1#64).toNat = q_c.toNat + 1 := by c0_bound
        c0_hsteps!; exact hLc (end_s.toNat - (p_c + 1#64).toNat)
          (p_c + 1#64, q_c + 1#64, ()) _ (by rw [hp1]; omega) ⟨rfl, by
            rw [hp1, hq1]; exact ScanCompactInv.step hwc_l hqb_ge hqc_ge hpc_ge hqc_le
              hpc_lt hdiff hout_c hpref_c hmid_c hsuf_c hpc_ws hqc_ws hm⟩
      · have hpc_eq : p_c.toNat = end_s.toNat := by omega
        c0_hsteps_nogrp
        refine wp_loop_group (ts := [i64]) (fun rem_d (cd, ()) md =>
          rem_d = end_s.toNat - cd.toNat ∧ ScanZeroInv c s0 sb off_s.toNat end_s.toNat
            p_b.toNat q_b.toNat q_c.toNat cd.toNat R md) ?_ ?_
        · rintro Ld rem_d ⟨cd, ⟨⟩⟩ md hLd
            ⟨rfl, wstk_d, hwd_l, hcd_ge, hcd_le, hout_d, hpref_d, hmid_d, hmd⟩
          c0_hsplit
          · have hcd_lt : cd.toNat < end_s.toNat := hc
            have hcd_ws : cd.toNat < wstk_d.length := by rw [hwd_l]; omega
            have hcd1 : (cd + 1#64).toNat = cd.toNat + 1 := by c0_bound
            c0_hsteps!; exact hLd (end_s.toNat - (cd + 1#64).toNat) (cd + 1#64, ()) _
              (by rw [hcd1]; omega) ⟨rfl, by
                rw [hcd1]; exact ScanZeroInv.step hwd_l hqb_ge hqc_ge hcd_ge hcd_lt
                  hout_d hpref_d hmid_d hcd_ws hm⟩
          · have hcd_eq : cd.toNat = end_s.toNat := by omega
            have hqoff_lt : q_c.toNat - off_s.toNat < 2 ^ 32 := by omega
            have hqoff_bv : ((q_c - off_s).setWidth 32) =
                BitVec.ofNat 32 (q_c.toNat - off_s.toNat) := BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))])
            c0_hsteps!
            have hidx_w : (BitVec.setWidth 64 scan_lit <<< OfNat.ofNat 1 + 1).toNat =
                2 * scan_lit.toNat + 1 := by c0_bound
            have hs_post := fwd_scan_finalize_shrink hinv_b hl0 hdm0 hscan_lt hoff_eq hsz_core
              (wu' := sb.core.wusable + (end_s - q_c))
              hwd_l (by omega) hqc_ge (by omega) (by omega) hout_d hpref_d
              (fun idx hi => by rw [← hmid_d idx (by omega)])
            rw [← hqoff_bv, ← hidx_w] at hs_post
            exact hJf (p_c, q_c, _) _ ⟨hs_post, hm⟩
        · intro Ld hLd; c0_hsteps!; exact hLd (end_s.toNat - q_c.toNat) (q_c, ()) mc
            ⟨rfl, wstk_c, hwc_l, Nat.le_refl _, by omega, hout_c, hpref_c, hmid_c, hmc⟩
    · intro Lc hLc; c0_hsteps!; exact hLc (end_s.toNat - p_b.toNat) (p_b, q_b, ()) mb
        ⟨rfl, sb.core.wstk, by rw [hsb_eq]; exact hws_b, Nat.le_refl _, Nat.le_refl _,
         by omega, by omega, by simp, by rw [hsb_eq]; exact hout_b,
         fun _ _ => rfl, fun _ h => by simp at h, fun _ _ _ => rfl, hmb⟩
  · have heq_nat : p_b.toNat = q_b.toNat := congrArg BitVec.toNat hc
    c0_hsteps!; exact hJf (p_b, q_b, sb) mb
      ⟨fwd_scan_finalize_eq hinv_b hl0 hdm0 hscan_lt hoff_eq hsz_core heq_nat, hmb⟩

private abbrev ScanResOk (F_cur : List (List Nat)) (s0 : FullState) (cref res : BitVec 32) :
    Prop :=
  res = 0xFFFFFFFF#32 ∨ res = 0xFFFFFFFE#32 ∨
    (res.toNat ∈ fullArenaClauseLits s0 cref.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((fullArenaClauseLits s0 cref.toNat).filter (· != res.toNat))))

/-- Parametric `Func.wp` proof for `kissat_forward_scan_literal`. -/
theorem kissat_forward_scan_literal_wp (Γ : Env)
    (hOcc : Γ.Has "kissat_count_occurrences" fullDenseOccCntSpec) :
    ∀ a m Q X, fullFwdScanLitM7Spec a m Q X →
      Func.wp Γ kissat_forward_scan_literal_body a m Q X := by
  rintro ⟨h, cref, sz, scan_lit, check_bins, ⟨⟩⟩ m0 Q X hspec
  obtain ⟨c, F0, F_cur, s0, R, rfl, hlen0, hw0, hl0, hdm0, hnd0, href0, hng0, hsz0, hscan_lt,
    hcb_mem, hlm_iff, hm0, hQ⟩ := fullFwdScanLitM7Spec_elim hspec
  have hmx := c.hmaxv; have hwc := c.hwcap; have harc := c.harena
  unfold dimacsBound at hmx hwc harc
  have hcv_le := hlen0.core_ok.cur_vars_le; have hwlen_le := hlen0.core_ok.wlen_le
  have hdw0 : DenseWatchesInv F_cur s0.core := by
    have := hw0.watches; unfold ModeWatchesInv at this; rwa [ite_eq_right hdm0] at this
  have hbd := hdw0.layout.bounds scan_lit.toNat hscan_lt
  have hlv0 : (scan_lit.setWidth 64 <<< (1 : Nat)).toNat < s0.core.wvec.length := by
    rw [hlen0.core_ok.wvec_len]; c0_bound
  have hlv1 : (scan_lit.setWidth 64 <<< (1 : Nat) + 1#64).toNat < s0.core.wvec.length := by
    rw [hlen0.core_ok.wvec_len]; c0_bound
  unfold Func.wp kissat_forward_scan_literal_body; c0_hsteps_nogrp
  · c0_hsteps!; exact hQ 0xFFFFFFFF#32 s0 m0 hlen0 hw0 rfl hl0 hdm0 hnd0 rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl hng0 rfl rfl (Or.inl rfl) hm0
  · c0_hsteps_nogrp; fwd_call hOcc
    refine ⟨c, s0, R, rfl, hlen0, hdw0.layout, hscan_lt, hm0, fun _ => ?_⟩
    c0_hsplit
    · c0_hsteps!; exact hQ 0xFFFFFFFF#32 s0 m0 hlen0 hw0 rfl hl0 hdm0 hnd0 rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl hng0 rfl rfl (Or.inl rfl) hm0
    · let off_s := (s0.core.wvec[(scan_lit.setWidth 64 <<< (1 : Nat)).toNat]'hlv0).setWidth 64
      let sz_s := (s0.core.wvec[(scan_lit.setWidth 64 <<< (1 : Nat) + 1#64).toNat]'hlv1).setWidth 64
      let end_s := off_s + sz_s
      obtain ⟨hoff_eq, hsz_s_eq, hend_eq, hsum_c0, hbd_e⟩ := @fwd_scan_watch_bounds c F_cur s0
        scan_lit hlen0 hdw0 hscan_lt hlv0 hlv1 off_s sz_s end_s rfl rfl rfl
      have hent_C := hw0.arena.entails cref.toNat href0 hng0; c0_hsteps_nogrp
      refine wp_loop_break_group (brkTs := [i64, i64, i64, i32]) (lpTs := [i64, i64, i64, i32])
        (fun (steps_b, p_b, q_b, res_b, ()) mb => ∃ sb : FullState,
          ScanLoopInv c F0 F_cur s0 cref scan_lit.toNat off_s.toNat end_s.toNat p_b.toNat q_b.toNat
            sb ∧ ScanResOk F_cur s0 cref res_b ∧ (FullMem c sb ⋆ R) mb)
        (fun rem (_steps, p, q, res, ()) mp => ∃ sp : FullState,
          rem = end_s.toNat - p.toNat ∧
          ScanLoopInv c F0 F_cur s0 cref scan_lit.toNat off_s.toNat end_s.toNat p.toNat q.toNat
            sp ∧ ScanResOk F_cur s0 cref res ∧ (FullMem c sp ⋆ R) mp)
        ?_ ?_ ?_
      · rintro _ ⟨steps_b, p_b, q_b, res_b, ⟨⟩⟩ mb ⟨sb, hinv_b, hres_b, hmb⟩
        refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × FullState)
          (fun x => (x.1, x.2.1, ()))
          (fun x mf => ScanPostOk c F0 F_cur s0 x.2.2 cref ∧ (FullMem c x.2.2 ⋆ R) mf)
          (fun _ ⟨_, _, sf⟩ mf ⟨hpost, hmf⟩ => by
            c0_hsteps!; exact (hpost.with_ant_sz _).toQ hres_b hm hQ)
          (fun Jf hJf => by
            have hinv_b0 := hinv_b
            obtain ⟨_, _, _, _, hsb_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv_b0
            have hwvec_len_b : (scan_lit.setWidth 64 <<< (1 : Nat) + 1#64).toNat <
                sb.core.wvec.length := by rw [hsb_eq]; exact hlv1
            exact fwd_scan_compact_wp Γ hmx hwc hcv_le hwlen_le hl0 hdm0 hscan_lt
              hoff_eq hsz_s_eq hend_eq
              (by dsimp only [sz_s]; rw [fwd_zext32_toNat]; exact BitVec.isLt _)
              hbd hinv_b hwvec_len_b hmb hJf)
      · rintro B L rem ⟨steps, p, q, res, ⟨⟩⟩ mp hB hL ⟨sp, rfl, hinv_p, hres_p, hmp⟩
        have hinv_p0 := hinv_p
        obtain ⟨ar_p, ag_p, fl_p, wstk_p, hsp_eq, hlen_ar, hw_ar, hnd_ar, hrefs_ar, hhdr_ar,
          hng_ar, hsz_ar, hlits_ar, hws_l, hq_ge, hq_le, hp_le, hout_p, hrem_eq_p, hpref_p,
          hsuf_p⟩ := hinv_p0
        c0_hsplit
        · have hp_lt : p.toNat < end_s.toNat := by rw [hsum_c0] at hc; exact hc
          have hpw : p.toNat < sp.core.wstk.length := by rw [hsp_eq]; dsimp only; rw [hws_l]; omega
          have hp1_nat : (p + 1#64).toNat = p.toNat + 1 := by c0_bound
          have hq1_nat : (q + 1#64).toNat = q.toNat + 1 := by c0_bound
          generalize hrem_p : end_s.toNat - p.toNat = rem_p at hsuf_p
          cases hsuf_p with
          | empty => omega
          | @bin _ rem1 w0 hwp hflag _ hot_lt hent_bin hrest =>
            have hw0_eq : sp.core.wstk[p.toNat]'hpw = w0 := by
              rw [List.getElem?_eq_getElem hpw] at hwp; exact Option.some.inj hwp
            obtain ⟨hq_ws, _, _, _, hinv_bin⟩ :=
              fwd_scan_push_bin hinv_p hp_lt hpw (hw0_eq.symm ▸ hflag)
            let ot := w0 &&& 0x7FFFFFFF#32
            have hot_lt' : ot.toNat < 2 * s0.core.cur_vars := by rw [hsp_eq] at hot_lt; exact hot_lt
            have hot_lm : (ot.setWidth 64).toNat < sp.core.lit_mark.length := by
              rw [hsp_eq]; dsimp only; rw [hlen_ar.core_ok.lit_mark_len, fwd_zext32_toNat]; omega
            have hotn_lt : (ot ^^^ 1#32).toNat < 2 * s0.core.cur_vars := by
              change ot.toNat ^^^ 1 < 2 * s0.core.cur_vars; have := fullInv_var_xor1 ot.toNat; omega
            have hotn_lm : ((ot ^^^ 1#32).setWidth 64).toNat < sp.core.lit_mark.length := by
              rw [hsp_eq]; dsimp only; rw [hlen_ar.core_ok.lit_mark_len, fwd_zext32_toNat]; omega
            have hot_lm_c0 : (BitVec.setWidth 64 (sp.core.wstk[p.toNat] &&& 0x7FFFFFFF#32)).toNat <
                sp.core.lit_mark.length := by rw [hw0_eq]; exact hot_lm
            have hotn_lm_c0 : (BitVec.setWidth 64 ((sp.core.wstk[p.toNat] &&& 0x7FFFFFFF#32) ^^^
                1#32)).toNat < sp.core.lit_mark.length := by rw [hw0_eq]; exact hotn_lm
            c0_hsplit
            · let wstk_bin := sp.core.wstk.set q.toNat (sp.core.wstk[p.toNat]'hpw)
              let sp_bin : FullState := { sp with core := { sp.core with wstk := wstk_bin } }
              c0_hsteps_nogrp
              refine wp_join_state1 (t := i32) (α := BitVec 32) id
                (fun res_n mj => ScanResOk F_cur s0 cref res_n ∧ (FullMem c sp_bin ⋆ R) mj) ?_ ?_
              · intro _ res_n mj ⟨hres_n, hmj⟩; c0_hsteps!
                exact hL (end_s.toNat - (p + 1#64).toNat)
                  (steps, p + 1#64, q + 1#64, res_n, ()) mj (by omega)
                  ⟨sp_bin, rfl, by
                    rw [hp1_nat, hq1_nat]; simpa only [sp_bin, wstk_bin] using hinv_bin,
                   hres_n, hmj⟩
              · intro J44 hJ44
                c0_hsplit
                · have hcb_t : check_bins = true := by simpa using hc
                  c0_hsplit
                  · c0_hsteps!; exact hB (steps, p + 1#64, q + 1#64, 0xFFFFFFFE#32, ()) _
                      ⟨sp_bin, by
                        rw [hp1_nat, hq1_nat]; simpa only [sp_bin, wstk_bin] using hinv_bin,
                       Or.inr (Or.inl rfl), hm⟩
                  · have hot_c0 : (sp.core.wstk[p.toNat]'hpw &&& 0x7FFFFFFF#32) = ot := by
                      dsimp only [ot]; rw [hw0_eq]
                    have hne_c0 : (sp.core.wstk[p.toNat]'hpw &&& 0x7FFFFFFF#32 ^^^ 1#32) =
                        ot ^^^ 1#32 := by rw [hot_c0]
                    c0_hsplit
                    · have hne_scan : (ot ^^^ 1#32).toNat ≠ scan_lit.toNat := fun h =>
                        hc (hne_c0.symm ▸ BitVec.eq_of_toNat_eq h)
                      c0_hsplit
                      · have hmem_drop := fwd_scan_bin_drop_mem hlen0 hcv_le hlm_iff hotn_lt
                          hot_c0 (by rw [hsp_eq]) _ hc
                        have hss_drop :=
                          fwd_selfsub_bin hent_C hent_bin (hcb_mem hcb_t) hne_scan
                        c0_hsteps!
                        rw [show (sp.core.wstk[p.toNat]'hpw &&& (2147483647 : BitVec 32) ^^^
                          (1 : BitVec 32)) = ot ^^^ 1#32 from hne_c0]
                        exact hB (steps, p + 1#64, q + 1#64, ot ^^^ 1#32, ()) _ ⟨sp_bin, by
                            rw [hp1_nat, hq1_nat]; simpa only [sp_bin, wstk_bin] using hinv_bin,
                           Or.inr (Or.inr ⟨hmem_drop, hss_drop⟩), hm⟩
                      · c0_hsteps!; exact hJ44 _ _ ⟨hres_p, hm⟩
                    · c0_hsteps!; exact hJ44 _ _ ⟨hres_p, hm⟩
                · c0_hsteps!; exact hJ44 _ _ ⟨hres_p, hm⟩
            · rw [hw0_eq] at hc; exact absurd hc hflag
          | @occ _ rem2 w0 cr hwp hwp1 hflag _ _ href_cr hrest =>
            have hw0_eq : sp.core.wstk[p.toNat]'hpw = w0 := by
              rw [List.getElem?_eq_getElem hpw] at hwp; exact Option.some.inj hwp
            obtain ⟨hp1_lt, hocc_fn⟩ := fwd_scan_occ_info hinv_p hp_lt hpw (hw0_eq.symm ▸ hflag)
            have hp1_ws : (p + 1#64).toNat < sp.core.wstk.length := by
              rw [hp1_nat, hsp_eq]; dsimp only; rw [hws_l]; omega
            have hq_ws : q.toNat < sp.core.wstk.length := by
              rw [hsp_eq]; dsimp only; rw [hws_l]; omega
            have hp1_c0 : (p.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64 = p.toNat + 1 := by
              simp; omega
            have hwp1_s : sp.core.wstk[p.toNat + 1]'(hp1_nat ▸ hp1_ws) = cr := by
              rw [List.getElem?_eq_getElem (hp1_nat ▸ hp1_ws)] at hwp1; exact Option.some.inj hwp1
            have hcr_eq : sp.core.wstk[(p.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64]'(
                hp1_c0.symm ▸ hp1_nat ▸ hp1_ws) = cr :=
              (fwd_getElem_congr hp1_c0 _ _).trans hwp1_s
            have hocc1 := hocc_fn (hp1_nat ▸ hp1_ws)
            have hcr_lt8 : cr.toNat < 0x80000000 := by simpa only [hp1_nat, hwp1_s] using hocc1.1
            have hcr_mem0 : cr.toNat ∈ fullArenaClauseRefs s0 := by
              simpa only [hp1_nat, hwp1_s] using hocc1.2.1
            have hinv_skip := hocc1.2.2.1
            have hq1_ws : (q + 1#64).toNat < sp.core.wstk.length := by
              rw [hq1_nat]; exact hocc1.2.2.2.1
            have hcr_p1_ws : (p + (1 : BitVec 64)).toNat < sp.core.wstk.length := by
              rw [hsp_eq]; dsimp only; rw [hws_l]; c0_bound
            have hcr_p1' : sp.core.wstk[(p + (1 : BitVec 64)).toNat]'hcr_p1_ws = cr :=
              (fwd_getElem_congr (BitVec.toNat_add _ _) _ _).trans hcr_eq
            let wstk_push :=
              (sp.core.wstk.set q.toNat (sp.core.wstk[p.toNat]'hpw)).set
                (q + 1#64).toNat (sp.core.wstk[(p + (1 : BitVec 64)).toNat]'hcr_p1_ws)
            have hinv_push : ScanLoopInv c F0 F_cur s0 cref scan_lit.toNat off_s.toNat end_s.toNat
                (p.toNat + 2) (q.toNat + 2)
                { sp with core := { sp.core with wstk := wstk_push } } := by
              simpa only [wstk_push, hw0_eq, hq1_nat, hcr_p1', hwp1_s] using hocc1.2.2.2.2
            have hp2_nat : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by c0_bound
            have hq2_nat : (q + 2#64).toNat = q.toNat + 2 := by c0_bound
            have hwf_cr := hw_ar.arena.refs_wf cr.toNat (by rw [hsp_eq] at href_cr; exact href_cr)
            have hal_le := hlen_ar.core_ok.arena_len_le
            have har_len_cr : cr.toNat < sp.core.arena.length := by
              rw [hsp_eq]; dsimp only; rw [hlen_ar.core_ok.arena_len_arr]; omega
            have hcr_ar : (cr.setWidth 64).toNat < sp.core.arena.length := by
              rw [hsp_eq]; dsimp only; rw [hlen_ar.core_ok.arena_len_arr, fwd_zext32_toNat]; omega
            c0_hsplit
            · rw [hw0_eq] at hc; exact absurd hflag hc
            · c0_hsplit
              · rw [hsum_c0] at hc; simp at hc; omega
              · c0_hsplit
                · c0_hsteps!; exact hL (end_s.toNat - (p + 1#64 + 1#64).toNat)
                    (steps + 1#64, p + 1#64 + 1#64, q, res, ()) mp (by omega)
                    ⟨sp, by omega, by rw [hp2_nat]; exact hinv_skip, hres_p, hmp⟩
                · have hc_ng := hc
                  c0_hsteps_nogrp
                  refine wp_join0 (P := fun mj => mj = mp) ?_ ?_
                  · rintro _ mj rfl; c0_hsteps!
                    exact hL (end_s.toNat - (p + 1#64 + 1#64).toNat)
                      (steps + 1#64, p + 1#64 + 1#64, q + 2#64, res, ()) _ (by omega)
                      ⟨_, by omega, by rw [hp2_nat, hq2_nat]; exact hinv_push, hres_p, hm⟩
                  · intro J_keep hJ_keep
                    c0_hsplit
                    · c0_hsteps!; exact hJ_keep _ rfl
                    · c0_hsplit
                      · c0_hsteps!; exact hJ_keep _ rfl
                      · {
                      have hne_cref : cr.toNat ≠ cref.toNat := fun h => by
                        apply ‹(sp.core.wstk[(p.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64] =
                          cref → False)›
                        rw [hcr_eq]; exact BitVec.eq_of_toNat_eq h
                      simp only [hcr_eq] at hc hc_ng ⊢
                      have hng_cr := fwd_scan_ng_of_and har_len_cr hc_ng
                      have hcr2_ar : (cr.setWidth 64 + 2#64).toNat < sp.core.arena.length := by
                        rw [hsp_eq]; dsimp only; rw [hlen_ar.core_ok.arena_len_arr]; c0_bound
                      have hdsz_bd : (BitVec.setWidth 64 (sp.core.wstk[(p +
                          (1 : BitVec 64)).toNat]'hcr_p1_ws) + (2 : BitVec 64)).toNat <
                          sp.core.arena.length := by
                        rw [hcr_p1']; simpa [show ((2 : BitVec 64)) = 2#64 from rfl] using hcr2_ar
                      let dsz := sp.core.arena[(cr.setWidth 64 + 2#64).toNat]'hcr2_ar
                      have hcr3_cap : cr.toNat + 3 ≤ c.arena_cap := by
                        have hcr_c := har_len_cr; have h := hcr2_ar
                        rw [hsp_eq, hlen_ar.core_ok.arena_len_arr] at hcr_c h
                        rw [BitVec.toNat_add, fwd_zext32_toNat, show (2#64).toNat = 2 from rfl,
                          Nat.mod_eq_of_lt (by omega)] at h
                        omega
                      obtain ⟨hdsz_eq, hdsz_fn⟩ := fwd_scan_dsz_info (c := c) (sp := sp)
                        (by rw [hsp_eq]; exact hlen_ar.core_ok.arena_len_arr)
                        (by rw [hsp_eq]; exact hws_l) (Nat.lt_of_lt_of_le hp1_lt hbd_e)
                        harc hcr3_cap (by simpa only [hsp_eq] using hcr_eq) hcr2_ar
                      have ⟨_, hdsz_eq'⟩ := hdsz_fn hcr_p1_ws hdsz_bd
                      have hcr_dsz_cap : cr.toNat + 3 + dsz.toNat ≤ c.arena_cap := by
                        let k_ar : FullCoreState :=
                          { s0.core with arena := ar_p, arena_garbage := ag_p, flags := fl_p }
                        have hs : dsz.toNat = fullArenaClauseSizeCore k_ar cr.toNat := by
                          rw [hdsz_eq, hsp_eq]; rfl
                        rw [hs]
                        exact Nat.le_trans hwf_cr.2.2.1 (Nat.le_trans hwf_cr.2.2.2.1 hal_le)
                      c0_hsplit
                      · c0_hsteps!; exact hL (end_s.toNat - (p + 1#64 + 1#64).toNat)
                          (steps + 1#64, p + 1#64 + 1#64, q + 2#64, res, ()) _ (by omega)
                          ⟨_, by omega, by rw [hp2_nat, hq2_nat]; exact hinv_push, hres_p, hm⟩
                      · c0_hsteps_nogrp
                        refine wp_loop_break_group (brkTs := [i32, i32, .bool, i32])
                          (lpTs := [i32, i32])
                          (fun (miss_b, cand_b, sat_cr_b, j_b, ()) ms =>
                            @OccJPost c F0 F_cur s0 sp cref scan_lit.toNat off_s.toNat end_s.toNat
                              p.toNat q.toNat dsz cr R mp miss_b cand_b sat_cr_b j_b ms)
                          (fun rem_j (cand_j, j, ()) mj => mj = mp ∧
                            rem_j = dsz.toNat - j.toNat ∧ OccJLoopInv s0 sp cref cr dsz cand_j j)
                          ?_ ?_ ?_
                        · rintro _ ⟨miss_b, cand_b, sat_cr_b, j_b, ⟨⟩⟩ ms ⟨hsat, hnsat⟩
                          c0_hsplit
                          · obtain ⟨sg, hsg_inv, hmsg⟩ := hsat (by simpa using hc)
                            c0_hsteps!; exact hL (end_s.toNat - (p + 1#64 + 1#64).toNat)
                              (steps + 1#64, p + 1#64 + 1#64, q, res, ()) ms (by omega)
                              ⟨sg, by omega, by rw [hp2_nat]; exact hsg_inv, hres_p, hmsg⟩
                          · obtain ⟨hm_s, hpost⟩ := hnsat (by simpa using hc)
                            rcases hm_s.symm with rfl
                            c0_hsteps_nogrp
                            refine wp_join_group (ts := [i32])
                              (fun (r, ()) mj => mj = m ∧ ScanResOk F_cur s0 cref r) ?_ ?_
                            · rintro _ ⟨r, ⟨⟩⟩ mj ⟨hmj, hr⟩
                              subst mj
                              c0_hsteps!
                              exact hL (end_s.toNat - (p + 1#64 + 1#64).toNat)
                                (steps + 1#64, p + 1#64 + 1#64, q + 2#64, r, ()) m (by omega)
                                ⟨_, by omega, by rw [hp2_nat, hq2_nat]; exact hinv_push, hr, hm⟩
                            · intro Jr hJr
                              revert hJr; clear hc; intro hJr
                              c0_hsplit
                              · obtain ⟨_, hcand⟩ := hpost hc
                                revert hJr; clear hc; intro hJr
                                c0_hsplit
                                · c0_hsteps!; exact hB (steps + 1#64, p + 1#64 + 1#64,
                                    q + 2#64, 0xFFFFFFFE#32, ()) _
                                    ⟨_, by rw [hp2_nat, hq2_nat]; exact hinv_push,
                                     Or.inr (Or.inl rfl), hm⟩
                                · obtain ⟨hmemC, hnegD, hallD⟩ := hcand hc
                                  have hss := fwd_scan_occ_subsumed hinv_p hl0 href0
                                    (by rw [hsp_eq]; exact hlen_ar.core_ok.arena_len_arr)
                                    hcr_dsz_cap (by simpa only [hsp_eq] using href_cr) hng_cr
                                    hdsz_eq (by simpa only [hsp_eq] using hnegD)
                                    (by simpa only [hsp_eq] using hallD)
                                  c0_hsteps!
                                  exact hJr (cand_b, ()) m ⟨rfl, Or.inr (Or.inr ⟨hmemC, hss⟩)⟩
                              · c0_hsteps!; exact hJr (res, ()) m ⟨rfl, hres_p⟩
                        · rintro Bj Lj rem_j ⟨cand_j, j, ⟨⟩⟩ mj hBj hLj
                            ⟨rfl, rfl, hj_le, hc_none, hc_some⟩
                          c0_hsplit
                          · have hj_lt : j.toNat < dsz.toNat := by rw [hdsz_eq'] at hc; exact hc
                            have hcrj : (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat <
                                sp.core.arena.length := by
                              rw [hsp_eq]; dsimp only; rw [hlen_ar.core_ok.arena_len_arr]; c0_bound
                            let dl :=
                              sp.core.arena[(cr.setWidth 64 + 3#64 + j.setWidth 64).toNat]'hcrj
                            have hlits_sp : ∀ l ∈ fullArenaClauseLits sp cr.toNat,
                                l < 2 * s0.core.cur_vars := by
                              have h1 := href_cr; rw [hsp_eq] at h1
                              have h2 := hng_cr; rw [hsp_eq] at h2
                              change ∀ l ∈ fullArenaClauseLitsCore sp.core cr.toNat, _
                              rw [hsp_eq]; exact hw_ar.arena.lits_lt cr.toNat h1 h2
                            obtain ⟨hdl_eq, hdl_memD, hdl_lt, hdln_lt,
                              ⟨hcrj_c0, hdl_c0_lm, hdl_c0_v, hdln_c0_lm, hdl_c0_zext⟩, hdl_c0_fn⟩ :=
                              fwd_scan_dl_c0_info (sp := sp) hcr_p1'
                                (by rw [hsp_eq]; exact hlen_ar.core_ok.arena_len_arr)
                                (by rw [hsp_eq]; exact hlen_ar.core_ok.lit_mark_len)
                                (by rw [hsp_eq]; exact hlen_ar.core_ok.vals_len) hcv_le hlits_sp
                                harc href_cr hng_cr hdsz_eq hcr_dsz_cap hj_lt hcrj
                            have hj1 : (j + 1#32).toNat = j.toNat + 1 := by c0_bound
                            have hdl_c0_cr : sp.core.arena[((sp.core.wstk[(p.toNat + BitVec.toNat
                                (1 : BitVec 64)) % 2 ^ 64]'(hp1_c0.symm ▸ hp1_nat ▸
                                  hp1_ws)).toNat + BitVec.toNat (3 : BitVec 64) +
                                j.toNat) % 2 ^ 64]'(by
                                  rw [hcr_eq, show (cr.toNat + BitVec.toNat (3 : BitVec 64) +
                                    j.toNat) % 2 ^ 64 = (cr.setWidth 64 + 3#64 +
                                    j.setWidth 64).toNat by c0_bound]
                                  exact hcrj) = dl :=
                              fwd_getElem_congr (by rw [hcr_eq]; c0_bound) _ _
                            have hcr_ar_c0 : (BitVec.setWidth 64 (sp.core.wstk[(p +
                                (1 : BitVec 64)).toNat]'hcr_p1_ws)).toNat <
                                sp.core.arena.length := by rw [hcr_p1']; exact hcr_ar
                            c0_hsteps_nogrp
                            refine wp_join_state_pure (ts := [i32, i32, .bool])
                              (α := BitVec 32 × BitVec 32 × Bool) (fun x => (x.1, x.2.1, x.2.2, ()))
                              (fun x => OccJLoopInv s0 sp cref cr dsz x.2.1 (j + 1#32)) ?_ ?_
                            · rintro _ x hinv_n; c0_hsteps!; exact hLj
                                (dsz.toNat - (j + 1#32).toNat) (x.2.1, j + 1#32, ()) mj
                                (by omega) ⟨rfl, rfl, hinv_n⟩
                            · intro J75 hJ75
                              have hstep_keep : (dl.toNat ∈ fullArenaClauseLits s0 cref.toNat ∨
                                  s0.core.vals[dl.toNat]?.getD 0#8 = 0xFF#8) →
                                  J75 (0#32, cand_j, false, ()) mj := fun hok =>
                                hJ75 (0#32, cand_j, false)
                                  (fwd_scan_j_keep ⟨hj_le, hc_none, hc_some⟩ hdl_eq hok hj_lt)
                              c0_hsplit
                              · c0_hsplit
                                · c0_hsteps_nogrp
                                  have hcr_zext : (BitVec.setWidth 64 (sp.core.wstk[(p +
                                      (1 : BitVec 64)).toNat]'hcr_p1_ws)).toNat = cr.toNat := by
                                    rw [hcr_p1', fwd_zext32_toNat]
                                  have hchdr : sp.core.arena[(BitVec.setWidth 64 (sp.core.wstk[(p +
                                      (1 : BitVec 64)).toNat]'hcr_p1_ws)).toNat]'hcr_ar_c0 =
                                      fullArenaHdr sp cr.toNat := by
                                    unfold fullArenaHdr fullArenaHdrCore
                                    rw [List.getElem?_eq_getElem har_len_cr, Option.getD_some]
                                    exact fwd_getElem_congr hcr_zext _ _
                                  let ar_g := sp.core.arena.set (BitVec.setWidth 64 (sp.core.wstk[
                                    (p + (1 : BitVec 64)).toNat]'hcr_p1_ws)).toNat
                                    (sp.core.arena[(BitVec.setWidth 64 (sp.core.wstk[(p +
                                      (1 : BitVec 64)).toNat]'hcr_p1_ws)).toNat]'hcr_ar_c0 |||
                                      524288#32)
                                  let ag_g := sp.core.arena_garbage + 3#64 + BitVec.setWidth 64
                                    (sp.core.arena[(BitVec.setWidth 64 (sp.core.wstk[(p +
                                      (1 : BitVec 64)).toNat]'hcr_p1_ws) +
                                      2#64).toNat]'hdsz_bd)
                                  obtain ⟨sg0, hsg0_eq⟩ : ∃ sg0 : FullState, sg0 =
                                      { sp with core :=
                                        { sp.core with arena := ar_g, arena_garbage := ag_g } } :=
                                    ⟨_, rfl⟩
                                  have hinv_g : ScanLoopInv c F0 F_cur s0 cref scan_lit.toNat
                                      off_s.toNat end_s.toNat (p.toNat + 2) q.toNat sg0 := by
                                    rw [hsg0_eq]
                                    exact fwd_scan_mark_garb_eq hinv_skip hl0 href0 hcr_mem0
                                      hne_cref
                                      (by dsimp only [ar_g]
                                          rw [show (524288#32 : BitVec 32) = 0x00080000#32
                                            from rfl]
                                          exact congr (congrArg sp.core.arena.set hcr_zext)
                                            (congrArg (· ||| 0x00080000#32) hchdr)) ag_g
                                  have har_g_len : sg0.core.arena.length = c.arena_cap := by
                                    rw [hsg0_eq]; dsimp only [ar_g]; rw [List.length_set, hsp_eq]
                                    exact hlen_ar.core_ok.arena_len_arr
                                  have hfl_g_len : sg0.core.flags.length = c.max_vars := by
                                    rw [hsg0_eq]; dsimp only; rw [hsp_eq]
                                    exact hlen_ar.core_ok.flags_len
                                  have hsg0_ar : ∀ (i : Nat) (h1 : i < sg0.core.arena.length)
                                      (h2 : i < sp.core.arena.length), i ≠ cr.toNat →
                                      sg0.core.arena[i]'h1 = sp.core.arena[i]'h2 := by
                                    intro i h1 h2 hne
                                    simp only [hsg0_eq, ar_g]
                                    rw [List.getElem_set_ne (by rw [hcr_zext]; exact hne.symm)]
                                  exact fwd_scan_garb_flags_wp Γ c F0 F_cur s0 sp sg0 R cref
                                    (sp.core.wstk[(p + (1 : BitVec 64)).toNat]'hcr_p1_ws)
                                    (sp.core.arena[(sp.core.wstk[(p.toNat +
                                      BitVec.toNat (1 : BitVec 64)) % 2 ^ 64].toNat +
                                      BitVec.toNat (2 : BitVec 64)) % 2 ^ 64])
                                    cr cand_j j scan_lit off_s.toNat end_s.toNat p q m _ Q X Bj
                                    hcr2_ar hcr_p1' hdsz_eq' hmx harc hcv_le hlen0
                                    (by rw [hsp_eq]; exact hlen_ar.core_ok.arena_len_arr)
                                    hcr_dsz_cap hdsz_eq hlits_sp har_g_len hfl_g_len
                                    (by rw [hsg0_eq]; dsimp only; rw [hsp_eq]
                                        exact hlen_ar.core_ok.vals_len)
                                    hsg0_ar (fun idx _ => by omega) hinv_g
                                    (by rw [hsg0_eq]; exact hm) hBj
                                · have hslt_f := hc; c0_hsteps_nogrp
                                  refine wp_join_state_pure (ts := [i32, i32])
                                    (α := BitVec 32 × BitVec 32) (fun x => (x.1, x.2, ()))
                                    (fun x => OccJLoopInv s0 sp cref cr dsz x.2 (j + 1#32)) ?_ ?_
                                  · rintro _ x hinv_n; c0_hsteps!
                                    exact hJ75 (x.1, x.2, false) hinv_n
                                  · intro Jdv hJdv; c0_hsplit
                                    · c0_hsplit
                                      · have hlm_dln_nz := hc; c0_hsplit
                                        · have hmem_dln := fwd_scan_lm_nz_mem hlen0 hcv_le hlm_iff
                                            hdln_lt hlm_dln_nz (by
                                              simp only [hdl_c0_cr, BitVec.toNat_xor,
                                                show (1#32).toNat = 1 from rfl]; rfl)
                                            (by rw [hsp_eq])
                                          have hne_ff : (dl ^^^ 1#32) ≠ 0xFFFFFFFF#32 := fun h => by
                                            have hlt := hdln_lt; rw [h] at hlt
                                            have h2 : (0xFFFFFFFF#32).toNat = 4294967295 := rfl
                                            have := hcv_le; have := hmx; rw [h2] at hlt; omega
                                          c0_hsteps!
                                          exact (congrArg
                                            (fun x => Jdv (0#32, x ^^^ 1#32, ()) mj)
                                            hdl_c0_zext).mpr (hJdv (0#32, dl ^^^ 1#32)
                                              (fwd_scan_j_cand (hc_none hc) hdl_eq hmem_dln
                                                hdl_memD hne_ff hj_lt))
                                        · c0_hsteps!; exact hBj (1#32, cand_j, false, j, ()) mj
                                            ⟨fun h => False.elim (Bool.noConfusion h),
                                             fun _ => ⟨rfl, fun h => absurd h (by decide)⟩⟩
                                      · c0_hsteps!; exact hBj (1#32, cand_j, false, j, ()) mj
                                          ⟨fun h => False.elim (Bool.noConfusion h),
                                           fun _ => ⟨rfl, fun h => absurd h (by decide)⟩⟩
                                    · c0_hsteps!; exact hJdv (0#32, cand_j)
                                        (fwd_scan_j_keep ⟨hj_le, hc_none, hc_some⟩ hdl_eq
                                          (Or.inr (fwd_scan_vals_ff_c0 hlen0 hw0 hdl_lt hslt_f hc
                                            (congrArg BitVec.toNat hdl_c0_cr) (by rw [hsp_eq])))
                                          hj_lt)
                              · c0_hsteps!; exact hstep_keep (Or.inl (fwd_scan_lm_nz_mem hlen0
                                  hcv_le hlm_iff hdl_lt hc (congrArg BitVec.toNat hdl_c0_cr)
                                  (by rw [hsp_eq])))
                          · have hj_not_lt : ¬ j.toNat < dsz.toNat := by
                              have := congrArg BitVec.toNat hdsz_eq'; rw [this] at hc; exact hc
                            have hj_eq : j = dsz := BitVec.eq_of_toNat_eq (by omega)
                            c0_hsteps!; exact hBj (0#32, cand_j, false, j, ()) mj
                              ⟨fun h => False.elim (Bool.noConfusion h),
                               fun _ => ⟨rfl, fun _ => ⟨hj_eq, by subst hj_eq; exact hc_some⟩⟩⟩
                        · intro _ Lj _ hLj; c0_hsteps!
                          exact hLj dsz.toNat (0xFFFFFFFF#32, 0#32, ()) mp
                            ⟨rfl, rfl, Nat.zero_le _, fun _ _ ht => by simp at ht,
                             fun h => absurd rfl h⟩ }
        · c0_hsteps!; exact hB (steps, p, q, res, ()) mp ⟨sp, hinv_p, hres_p, hmp⟩
      · intro _ L _ hL; c0_hsteps!
        exact hL sz_s.toNat (1#64 + ((sz_s + 15#64) >>> (4 : Nat)), off_s, off_s, 0xFFFFFFFF#32, ())
          m0
          ⟨s0, by rw [hend_eq]; omega,
           ⟨s0.core.arena, s0.core.arena_garbage, s0.core.flags, s0.core.wstk, rfl,
           hlen0, hw0, hnd0, rfl, rfl, hng0, rfl, rfl, hlen0.core_ok.wstk_len_arr, Nat.le_refl _,
           Nat.le_refl _, by rw [hend_eq]; omega, fun _ _ => rfl, fun _ _ _ => rfl,
           by rw [Nat.sub_self]; exact DenseWatchSliceOk.empty,
           by rw [hend_eq, Nat.add_sub_cancel_left, hoff_eq, hsz_s_eq]
              exact hdw0.slices scan_lit.toNat hscan_lt⟩, Or.inl rfl, hm0⟩

/-! ## 3. `kissat_forward_connect_subsumer_wp` -/

/-- Parametric `Func.wp` proof for `kissat_forward_connect_subsumer`. -/
theorem kissat_forward_connect_subsumer_wp (Γ : Env)
    (hOcc : Γ.Has "kissat_count_occurrences" fullDenseOccCntSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" fullWatchPushSpec) :
    ∀ a m Q X, fullFwdConnectSubsumerM7Spec a m Q X →
      Func.wp Γ kissat_forward_connect_subsumer_body a m Q X := by
  rintro ⟨h, cref, ⟨⟩⟩ m0 Q X hspec
  obtain ⟨c, F0, F_cur, s0, R, rfl, hdw0, href, hm0, hQ⟩ :=
    fullFwdConnectSubsumerM7Spec_elim hspec
  have hmx := c.hmaxv; have harc := c.harena; unfold dimacsBound at hmx harc
  have hwf := hdw0.2.1.arena.refs_wf cref.toNat href
  have hal_le := hdw0.1.core_ok.arena_len_le
  have hlay0 : WatchStackLayout s0.core := (fwd_denseWatchesInv_of_w hdw0).layout
  have hcr_ar : (cref.setWidth 64).toNat < s0.core.arena.length := by
    rw [hdw0.1.core_ok.arena_len_arr, fwd_zext32_toNat]; omega
  have hcr2_ar : (cref.setWidth 64 + 2#64).toNat < s0.core.arena.length := by
    rw [hdw0.1.core_ok.arena_len_arr]; c0_bound
  let hdr := s0.core.arena[(cref.setWidth 64).toNat]'hcr_ar
  let sz := s0.core.arena[(cref.setWidth 64 + 2#64).toNat]'hcr2_ar
  have hsz_eq : sz.toNat = fullArenaClauseSizeCore s0.core cref.toNat := by
    unfold sz fullArenaClauseSizeCore
    rw [List.getElem?_eq_getElem (by rw [hdw0.1.core_ok.arena_len_arr]; omega), Option.getD_some]
    exact congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _)
  unfold Func.wp kissat_forward_connect_subsumer_body
  c0_hsplit
  · c0_hsteps!; exact hQ s0 m0 hdw0 rfl rfl rfl rfl rfl rfl rfl hm0
  · have hng : fullArenaClauseGarb s0 cref.toNat = false := by
      unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
      rw [List.getElem?_eq_getElem (by rw [hdw0.1.core_ok.arena_len_arr]; omega), Option.getD_some]
      have hget : s0.core.arena[cref.toNat]'(by rw [hdw0.1.core_ok.arena_len_arr]; omega) = hdr :=
        fwd_getElem_congr (fwd_zext32_toNat cref).symm _ _
      rw [hget]; rw [hget] at hc; rw [fwd_and_garb_zero_of_mask hc]; rfl
    c0_hsplit
    · c0_hsteps!; exact hQ s0 m0 hdw0 rfl rfl rfl rfl rfl rfl rfl hm0
    · have hsz3 : 3 ≤ sz.toNat := by omega
      have hcr3_ar : (cref.setWidth 64 + 3#64).toNat < s0.core.arena.length := by
        rw [hdw0.1.core_ok.arena_len_arr]; c0_bound
      have hl0_lt : (s0.core.arena[(cref.setWidth 64 + 3#64).toNat]'hcr3_ar).toNat <
          2 * s0.core.cur_vars := by
        have hmem : (s0.core.arena[(cref.setWidth 64 + 3#64).toNat]'hcr3_ar).toNat ∈
            fullArenaClauseLitsCore s0.core cref.toNat := by
          rw [mem_fullArenaClauseLitsCore_iff (by rw [hdw0.1.core_ok.arena_len_arr]; omega)]
          exact ⟨0, by omega, congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _)⟩
        exact hdw0.2.1.arena.lits_lt cref.toNat href hng _ hmem
      c0_hsteps_nogrp
      refine wp_loop_break_group (brkTs := [i32, i32, .bool, i32]) (lpTs := [i32, i32, i32])
        (fun (best_l, best_d, all_sub, _i, ()) m1 =>
          m1 = m0 ∧ (best_l = 0xFFFFFFFF#32 ∨ best_l.toNat < 2 * s0.core.cur_vars))
        (fun rem1 (best_l, best_d, i, ()) m1 =>
          m1 = m0 ∧ i.toNat ≤ sz.toNat ∧ rem1 = sz.toNat - i.toNat ∧
          (best_l = 0xFFFFFFFF#32 ∨ best_l.toNat < 2 * s0.core.cur_vars))
        ?_ ?_ ?_
      · rintro _ ⟨bl, bd, all_sub, _i, ⟨⟩⟩ m1 ⟨rfl, hbl_ok⟩
        refine wp_join0 (P := fun mj => ∃ sj : FullState,
            FullDenseInvW c F0 F_cur sj ∧ sj.core.cur_vars = s0.core.cur_vars ∧
            sj.core.arena = s0.core.arena ∧ sj.core.arena_len = s0.core.arena_len ∧
            sj.core.fuel = s0.core.fuel ∧ sj.core.inconsistent = s0.core.inconsistent ∧
            sj.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
            sj.scratch.red_refs = s0.scratch.red_refs ∧ (FullMem c sj ⋆ R) mj)
          (fun _ mj ⟨sj, hdwj, hcvj, harj, halj, hflj, hincj, htmkj, hrrj, hmj⟩ => by
            c0_hsteps!; exact hQ sj mj hdwj hcvj harj halj hflj hincj htmkj hrrj hmj)
          (fun Jret hJret => by
            c0_hsteps_nogrp
            c0_hsplit
            · c0_hsteps_nogrp
              c0_hsplit
              · have hbl_ne : bl ≠ 0xFFFFFFFF#32 := by
                  simpa using (by assumption : ¬bl = 4294967295#32)
                have hbl_lt : bl.toNat < 2 * s0.core.cur_vars := hbl_ok.resolve_left hbl_ne
                c0_hsteps_nogrp
                c0_hsplit
                · have hsz_lt31 : sz.toNat < 2 ^ 31 := by omega
                  have hsz_mask : (sz &&& 0x7FFFFFFF#32) = sz := fwd_sz_and_mask_eq hsz_lt31
                  refine wp_join0 (P := fun mj => ∃ sj : FullState,
                      FullDenseInvW c F0 F_cur sj ∧ sj.core.cur_vars = s0.core.cur_vars ∧
                      sj.core.arena = s0.core.arena ∧ sj.core.arena_len = s0.core.arena_len ∧
                      sj.core.fuel = s0.core.fuel ∧ sj.core.inconsistent = s0.core.inconsistent ∧
                      sj.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
                      sj.scratch.red_refs = s0.scratch.red_refs ∧ (FullMem c sj ⋆ R) mj)
                    (fun _ mj h => by c0_hsteps!; exact hJret mj h)
                    (fun Jw hJw => by
                      c0_hsteps_nogrp; fwd_call hWatchPush
                      refine ⟨c, s0, R, rfl, hdw0.1, hlay0, fun h => by simp at h,
                        fun _ => by
                          dsimp only; have hcr_lt : cref.toNat < 2 ^ 31 := by have := hwf.1; omega
                          refine ⟨?_, fwd_bv32_ne_sent_of_lt hcr_lt⟩
                          rw [show (s0.core.arena[(cref.setWidth 64 + 2).toNat]'hcr2_ar &&&
                              2147483647 : BitVec 32) = sz &&& 0x7FFFFFFF#32 from rfl, hsz_mask]
                          exact fwd_bv32_ne_sent_of_lt hsz_lt31,
                        hm0, ?_⟩
                      intro ok wvec' wstk' wlen' wu' wsort' m2
                      dsimp only
                      intro hlen2 hlay2 hoth2 hokt hokf hm2
                      let s2 : FullState :=
                        { s0 with
                          core := { s0.core with
                            wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' },
                          scratch := { s0.scratch with wsort := wsort' } }
                      have hdw2 : FullDenseInvW c F0 F_cur s2 :=
                        fwd_denseInvW_of_watchPush_occ hdw0 hlen2 hlay2 fwd_sz_and_mask_no_bin
                          (by rw [hsz_mask]; omega) (by omega) href hoth2
                          (fun ht => by
                            obtain ⟨h1, _, h3, h4, h5, h6⟩ := hokt ht
                            exact ⟨h1, h3, h4, h5, h6 rfl⟩) (fun hf => (hokf hf).1)
                      c0_hsplit
                      · c0_hsteps!
                        exact hJw m2 ⟨s2, hdw2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm2⟩
                      · c0_hsteps!
                        exact hJw m ⟨{ s2 with core := { s2.core with oom := 1#64 } },
                          fwd_denseInvW_with_oom hdw2 1#64, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩)
            all_goals c0_hsteps!
            all_goals exact hJret m1 ⟨s0, hdw0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm0⟩)
      · rintro B1 L1 rem1 ⟨best_l, best_d, i, ⟨⟩⟩ m1 hB1 hL1
          ⟨rfl, hi_le, rfl, hbl_ok⟩
        c0_hsplit
        · have hi_lt : i.toNat < sz.toNat := hc
          have hcri : (cref.setWidth 64 + 3#64 + i.setWidth 64).toNat < s0.core.arena.length := by
            rw [hdw0.1.core_ok.arena_len_arr]; c0_bound
          let l := s0.core.arena[(cref.setWidth 64 + 3#64 + i.setWidth 64).toNat]'hcri
          have hl_lt : l.toNat < 2 * s0.core.cur_vars := by
            have hmem : l.toNat ∈ fullArenaClauseLitsCore s0.core cref.toNat := by
              rw [mem_fullArenaClauseLitsCore_iff (by rw [hdw0.1.core_ok.arena_len_arr]; omega)]
              exact ⟨i.toNat, by omega, congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _)⟩
            exact hdw0.2.1.arena.lits_lt cref.toNat href hng _ hmem
          have hfl_idx : ((l >>> (1 : Nat)).setWidth 64).toNat < s0.core.flags.length := by
            rw [hdw0.1.core_ok.flags_len]; have := hdw0.1.core_ok.cur_vars_le; c0_bound
          have hi1 : (i + 1#32).toNat = i.toNat + 1 := by c0_bound
          c0_hsteps_nogrp
          refine wp_join_state_pure (ts := [i32, i32, .bool])
            (α := BitVec 32 × BitVec 32 × Bool) (fun p => (p.1, p.2.1, p.2.2, ()))
            (fun p => p.1 = 0xFFFFFFFF#32 ∨ p.1.toNat < 2 * s0.core.cur_vars)
            (fun _ p hp => by
              c0_hsteps!; exact hL1 (sz.toNat - (i + 1#32).toNat)
                (p.1, p.2.1, i + 1#32, ()) m1 (by omega)
                ⟨rfl, by omega, rfl, hp⟩)
            (fun J1 hJ1 => by
              c0_hsplit
              · c0_hsteps_nogrp
                c0_hsplit
                · c0_hsteps!; exact hB1 (best_l, best_d, false, i, ()) m1 ⟨rfl, hbl_ok⟩
                · c0_hsteps_nogrp; fwd_call hOcc
                  refine ⟨c, s0, R, rfl, hdw0.1, hlay0, hl_lt, hm0, fun _ => ?_⟩
                  c0_hsteps!
                  · exact hJ1 (l, _, true) (Or.inr hl_lt)
                  · exact hJ1 (l, _, true) (Or.inr hl_lt)
                  · exact hJ1 (best_l, best_d, true) hbl_ok
              · c0_hsteps!; exact hJ1 (best_l, best_d, true) hbl_ok)
        · c0_hsteps!; exact hB1 (best_l, best_d, true, i, ()) m1 ⟨rfl, hbl_ok⟩
      · intro _ L1 _ hL1; c0_hsteps!
        exact hL1 sz.toNat (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, ()) m0
          ⟨rfl, Nat.zero_le _, by simp, Or.inl rfl⟩

end LeanQbe.T.Examples.Kissat.Proof.Forward
