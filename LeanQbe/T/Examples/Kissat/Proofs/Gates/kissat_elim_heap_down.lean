/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_down
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Soundness Proof for `kissat_elim_heap_down`
(`Proofs.Gates.kissat_elim_heap_down`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

/-! ## Pure Arithmetic & Abstract Frame Helpers -/

private theorem bv32_zext64_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv64_add_zext32_eq {mv : BitVec 64} {v : BitVec 32}
    (hmv : mv.toNat < 2 * 2 ^ 28) :
    (mv + BitVec.setWidth 64 v).toNat = mv.toNat + v.toNat := by
  have hv := v.isLt
  rw [BitVec.toNat_add, bv32_zext64_eq]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv64_shl1_add1_eq {pi : BitVec 64} (hpi : pi.toNat < 2 * 2 ^ 28) :
    ((pi <<< (1 : Nat)) + 1#64).toNat = 2 * pi.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  have h1 : (pi.toNat * 2) % 2 ^ 64 = 2 * pi.toNat := by
    rw [Nat.mul_comm]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  change (2 * pi.toNat + 1) % 2 ^ 64 = 2 * pi.toNat + 1
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv64_add1_eq {l : BitVec 64} (hl : l.toNat < 2 * (2 * 2 ^ 28)) :
    (l + 1#64).toNat = l.toNat + 1 := by
  rw [BitVec.toNat_add]
  change (l.toNat + 1) % 2 ^ 64 = l.toNat + 1
  exact Nat.mod_eq_of_lt (by omega)

private theorem ehd_perm2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by framecalc

private theorem ehd_hdr_front {Hd Ws Ss R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ Ws ⋆ Ss ⋆ R) m) : (Hd ⋆ (Ws ⋆ Ss ⋆ R)) m := by framecalc

private theorem ehd_box_in {Hd Ws Ss R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ Ws ⋆ Ss ⋆ R) m) : (Ws ⋆ (Ss ⋆ (Hd ⋆ R))) m := by framecalc

private theorem ehd_box_out {Hd Ws Ss R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Ws ⋆ (Ss ⋆ (Hd ⋆ R))) m) : (Hd ⋆ Ws ⋆ Ss ⋆ R) m := by framecalc

/-! ## Subexpression Slices -/

private c0_subexpr_slice! ehdLoadHdr from kissat_elim_heap_down_body at []
  cut [kInit at [to_jnz, jnzF, to_jnz, jnzF, to_load 2, loadSkip]]
private c0_subexpr ehdFromInit from kissat_elim_heap_down_body
  at [to_jnz, jnzF, to_jnz, jnzF, to_load 2, loadSkip]
private c0_subexpr_slice! ehdInit from ehdFromInit at []
  cut [kGroup at [to_jnz, jnzF, to_group]]
private c0_subexpr ehdGroup from ehdFromInit at [to_jnz, jnzF, to_group]
private c0_subexpr ehdBrk from ehdGroup at [body 0]
private c0_subexpr ehdLoop from ehdGroup at [entry, body 0]
private c0_subexpr_slice! ehdLeft from ehdLoop at []
  cut [kJoin at [to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group]]
private c0_subexpr ehdJoin from ehdLoop
  at [to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group]
private c0_subexpr ehdSwap from ehdJoin at [body 0]
private c0_subexpr ehdRight from ehdJoin at [entry]

/-! ## Pure 2/3-Atom Building-Block Lemmas (Zero `FullHdr` after `ehdLoadHdr`!) -/

private theorem ehdLoadHdr_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp hlen : BitVec 64} {v : BitVec 32} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kInit : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont []}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hExit : Q () m)
    (hk : v.toNat < h.cur_vars.toNat → hlen.toNat ≤ h.cur_vars.toNat →
      wp Γ Q X (kInit h.cur_vars h.max_vars h.work_stk1 h.sim_sig) m) :
    wp Γ Q X (ehdLoadHdr hp hlen v kInit) m := by
  unfold ehdLoadHdr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hv : v.toNat < h.cur_vars.toNat := by
          have hc : ¬ h.cur_vars.toNat ≤ v.toNat % 2 ^ 64 := by assumption
          rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))] at hc
          exact Nat.lt_of_not_le hc
        have hlen_le : hlen.toNat ≤ h.cur_vars.toNat :=
          Nat.not_lt.mp (by assumption)
        exact hk hv hlen_le

private theorem ehdInit_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {pWs pSs hlen mv : BitVec 64} {v : BitVec 32}
    {ws1 : List (BitVec 32)} {ss : List (BitVec 64)} {R_sub : Mem 64 → Prop}
    {kGroup : BitVec 64 → BitVec 64 → Expr Val Cont []}
    (hmv : mv.toNat < 2 * 2 ^ 28)
    (hmv_v : mv.toNat + v.toNat < ws1.length)
    (hv_ss : v.toNat < ss.length)
    (hm : (array (t := i32) pWs ws1 ⋆ (array64 pSs ss ⋆ R_sub)) m)
    (hExit : Q () m)
    (hk : ∀ p0 kv : BitVec 64, p0.toNat < hlen.toNat → wp Γ Q X (kGroup p0 kv) m) :
    wp Γ Q X (ehdInit hlen v mv pWs pSs kGroup) m := by
  have hz_ws : (mv + BitVec.setWidth 64 v).toNat < ws1.length := by
    rw [bv64_add_zext32_eq hmv]; exact hmv_v
  have hz_ss : (BitVec.setWidth 64 v).toNat < ss.length := by
    rw [bv32_zext64_eq]; exact hv_ss
  have _ := hz_ws; have _ := hz_ss; have _ := hmv_v; have _ := hv_ss
  unfold ehdInit
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    · ftactic => rw [wp_ret]; exact hExit
    · ftactic =>
        have hp0_lt : (ws1[mv.toNat + v.toNat]'hmv_v).toNat < hlen.toNat := by
          have hc : ¬ hlen.toNat ≤ (ws1[mv.toNat + v.toNat]'hmv_v).toNat % 2 ^ 64 := by
            try rw [getElem_congr (bv64_add_zext32_eq hmv) hz_ws hmv_v] at *
            assumption
          rw [Nat.mod_eq_of_lt (Nat.lt_trans (ws1[mv.toNat + v.toNat]'hmv_v).isLt (by decide))]
            at hc
          exact Nat.lt_of_not_le hc
        have hp0_64 : (BitVec.setWidth 64 (ws1[mv.toNat + v.toNat]'hmv_v)).toNat < hlen.toNat := by
          rw [bv32_zext64_eq]; exact hp0_lt
        have hm_ss := ehd_perm2 hm
        clear hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              try rw [getElem_congr (bv64_add_zext32_eq hmv) hz_ws hmv_v]
              exact hk _ _ hp0_64

private theorem ehdBrk_wp {Γ : Env} {Q : Post []} {X : XPost} {mf : Mem 64}
    {pWs mv pf : BitVec 64} {v : BitVec 32}
    {ws1f : List (BitVec 32)} {R_ws : Mem 64 → Prop}
    (hmv : mv.toNat < 2 * 2 ^ 28)
    (hpf_ws : pf.toNat < ws1f.length)
    (hmv_v : mv.toNat + v.toNat < ws1f.length)
    (hmf : (array (t := i32) pWs ws1f ⋆ R_ws) mf)
    (hQ : ∀ (ws1' : List (BitVec 32)) (m_f : Mem 64),
      ws1'.length = ws1f.length → (array (t := i32) pWs ws1' ⋆ R_ws) m_f → Q () m_f) :
    wp Γ Q X (ehdBrk v mv pWs pf) mf := by
  have hz_mv : (mv + BitVec.setWidth 64 v).toNat < ws1f.length := by
    rw [bv64_add_zext32_eq hmv]; exact hmv_v
  have _ := hpf_ws; have _ := hz_mv; have _ := hmv_v
  unfold ehdBrk
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m1 pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
        exact hQ pk2 m2 (by rw [hpk2, List.length_set, hpk1, List.length_set]) hm2

private theorem ehdLeft_wp {Γ : Env} {Q : Post []} {X : XPost} {mi : Mem 64}
    {pWs pSs hlen cv pi : BitVec 64}
    {ws1i : List (BitVec 32)} {ss : List (BitVec 64)} {R_sub : Mem 64 → Prop}
    {kBrk : Cont [i64]}
    {kJoin : BitVec 64 → BitVec 32 → BitVec 64 → BitVec 64 → Expr Val Cont []}
    (hpi_bound : pi.toNat < 2 * 2 ^ 28)
    (hhlen_ws : hlen.toNat ≤ ws1i.length)
    (hcv_ss : cv.toNat ≤ ss.length)
    (hmi : (array (t := i32) pWs ws1i ⋆ (array64 pSs ss ⋆ R_sub)) mi)
    (hBrk : kBrk (pi, ()) mi)
    (hkJoin : ∀ (l : BitVec 64) (bv0 : BitVec 32) (bk0 : BitVec 64),
      l.toNat = 2 * pi.toNat + 1 →
      pi.toNat < l.toNat → l.toNat < hlen.toNat → bv0.toNat < cv.toNat →
      wp Γ Q X (kJoin l bv0 bk0 (l + 1#64)) mi) :
    wp Γ Q X (ehdLeft hlen cv pWs pSs (kBrk, ()) pi kJoin) mi := by
  have hl_eq := bv64_shl1_add1_eq hpi_bound
  unfold ehdLeft
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    · ftactic => rw [wp_jump]; exact hBrk
    · ftactic =>
        let l := (pi <<< (1 : Nat)) + 1#64
        have hl_lt : l.toNat < hlen.toNat := Nat.lt_of_not_le (by assumption)
        have hl_ws : l.toNat < ws1i.length := Nat.lt_of_lt_of_le hl_lt hhlen_ws
        have hl_ws' : 2 * pi.toNat + 1 < ws1i.length := hl_eq ▸ hl_ws
        have hl_gt : pi.toNat < l.toNat := by dsimp only [l]; rw [hl_eq]; omega
        have _ := hl_ws; have _ := hl_ws'
        sym =>
          fstep; fstep; fstep; fstep; fstep; fstep
          · ftactic => rw [wp_jump]; exact hBrk
          · ftactic =>
              have hbv0_lt : (ws1i[2 * pi.toNat + 1]'hl_ws').toNat < cv.toNat := by
                have hc : ¬ cv.toNat ≤ (ws1i[2 * pi.toNat + 1]'hl_ws').toNat % 2 ^ 64 := by
                  assumption
                rw [Nat.mod_eq_of_lt
                  (Nat.lt_trans (ws1i[2 * pi.toNat + 1]'hl_ws').isLt (by decide))] at hc
                exact Nat.lt_of_not_le hc
              have hbv0_ss :
                  (BitVec.setWidth 64 (ws1i[2 * pi.toNat + 1]'hl_ws')).toNat < ss.length := by
                rw [bv32_zext64_eq]; exact Nat.lt_of_lt_of_le hbv0_lt hcv_ss
              have hbv0_ss' : (ws1i[2 * pi.toNat + 1]'hl_ws').toNat < ss.length :=
                Nat.lt_of_lt_of_le hbv0_lt hcv_ss
              have hmi_ss := ehd_perm2 hmi
              clear hmi
              have _ := hbv0_ss; have _ := hbv0_ss'
              sym =>
                fsteps_nogrp
                · ftactic => exact hkJoin l _ _ hl_eq hl_gt hl_lt hbv0_lt

private theorem ehdRight_wp {Γ : Env} {Q : Post []} {X : XPost} {mi : Mem 64}
    {pWs pSs hlen cv pi l : BitVec 64} {bv0 : BitVec 32} {bk0 : BitVec 64}
    {ws1i : List (BitVec 32)} {ss : List (BitVec 64)} {R_sub : Mem 64 → Prop}
    {kJ : Cont [i32, i64, i64]}
    (hl_bound : l.toNat < 2 * (2 * 2 ^ 28))
    (hl_gt : pi.toNat < l.toNat) (hl_lt : l.toNat < hlen.toNat)
    (hbv0_lt : bv0.toNat < cv.toNat)
    (hhlen_ws : hlen.toNat ≤ ws1i.length)
    (hcv_ss : cv.toNat ≤ ss.length)
    (hmi : (array (t := i32) pWs ws1i ⋆ (array64 pSs ss ⋆ R_sub)) mi)
    (hJ : ∀ (bv : BitVec 32) (best bk : BitVec 64),
      pi.toNat < best.toNat → best.toNat < hlen.toNat → bv.toNat < cv.toNat →
      kJ (bv, best, bk, ()) mi) :
    wp Γ Q X (ehdRight hlen cv pWs pSs l bv0 bk0 (l + 1#64) (kJ, ())) mi := by
  have hr_eq := bv64_add1_eq hl_bound
  unfold ehdRight
  sym =>
    fstep; fstep
    · ftactic =>
        have hr_lt : (l + 1#64).toNat < hlen.toNat := by assumption
        have hr_ws : (l + 1#64).toNat < ws1i.length := Nat.lt_of_lt_of_le hr_lt hhlen_ws
        have hr_ws' : l.toNat + 1 < ws1i.length := hr_eq ▸ hr_ws
        have hr_gt : pi.toNat < (l + 1#64).toNat :=
          Nat.lt_trans hl_gt (by rw [hr_eq]; exact Nat.lt_succ_self _)
        have _ := hr_ws; have _ := hr_ws'
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_state_pure (ts := [i32, i64, i64])
                (α := BitVec 32 × BitVec 64 × BitVec 64)
                (fun s => (s.1, s.2.1, s.2.2, ()))
                (fun s => pi.toNat < s.2.1.toNat ∧ s.2.1.toNat < hlen.toNat ∧ s.1.toNat < cv.toNat)
                (fun _ s ⟨h1, h2, h3⟩ => by
                  rw [Blocks.get_here, wp_jump]; exact hJ s.1 s.2.1 s.2.2 h1 h2 h3) ?_
              intro J1 hJ1
              sym =>
                fstep; fstep; fstep
                · ftactic =>
                    have hrv_lt : (ws1i[l.toNat + 1]'hr_ws').toNat < cv.toNat := by
                      have hc : (ws1i[l.toNat + 1]'hr_ws').toNat % 2 ^ 64 < cv.toNat := by
                        assumption
                      rwa [Nat.mod_eq_of_lt
                        (Nat.lt_trans (ws1i[l.toNat + 1]'hr_ws').isLt (by decide))] at hc
                    have hrv_ss :
                        (BitVec.setWidth 64 (ws1i[l.toNat + 1]'hr_ws')).toNat < ss.length := by
                      rw [bv32_zext64_eq]; exact Nat.lt_of_lt_of_le hrv_lt hcv_ss
                    have hrv_ss' : (ws1i[l.toNat + 1]'hr_ws').toNat < ss.length :=
                      Nat.lt_of_lt_of_le hrv_lt hcv_ss
                    have hmi_ss := ehd_perm2 hmi
                    clear hmi
                    have _ := hrv_ss; have _ := hrv_ss'
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hJ1 (_, _, _) ⟨hr_gt, hr_lt, hrv_lt⟩
                      · ftactic => exact hJ1 (_, _, _) ⟨hl_gt, hl_lt, hbv0_lt⟩
                · ftactic => rw [wp_jump]; exact hJ1 (_, _, _) ⟨hl_gt, hl_lt, hbv0_lt⟩
    · ftactic => rw [wp_jump]; exact hJ bv0 l bk0 hl_gt hl_lt hbv0_lt

private theorem ehdSwap_wp {Γ : Env} {Q : Post []} {X : XPost} {mi : Mem 64}
    {pWs mv kv pi best bk : BitVec 64} {bv : BitVec 32}
    {ws1i : List (BitVec 32)} {R_ws : Mem 64 → Prop}
    {kBrk kLoop : Cont [i64]}
    (hmv : mv.toNat < 2 * 2 ^ 28)
    (hpi_ws : pi.toNat < ws1i.length)
    (hmv_bv : mv.toNat + bv.toNat < ws1i.length)
    (hmi : (array (t := i32) pWs ws1i ⋆ R_ws) mi)
    (hBrk : kBrk (pi, ()) mi)
    (hLoop : ∀ (ws1' : List (BitVec 32)) (m_n : Mem 64),
      ws1'.length = ws1i.length → (array (t := i32) pWs ws1' ⋆ R_ws) m_n →
      kLoop (best, ()) m_n) :
    wp Γ Q X (ehdSwap mv pWs kv (kBrk, ()) (kLoop, ()) pi bv best bk) mi := by
  have hz_mv : (mv + BitVec.setWidth 64 bv).toNat < ws1i.length := by
    rw [bv64_add_zext32_eq hmv]; exact hmv_bv
  have _ := hpi_ws; have _ := hz_mv; have _ := hmv_bv
  unfold ehdSwap
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m1 pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
        exact hLoop pk2 m2 (by rw [hpk2, List.length_set, hpk1, List.length_set]) hm2

/-! ## Standalone `FullHdr`-Free Loop Theorem & Public Entry Point -/

private theorem ehdGroup_wp {Γ : Env} {Q : Post []} {X : XPost} {m0 : Mem 64}
    {pWs pSs hlen cv mv p0 kv : BitVec 64} {v : BitVec 32}
    {ws1 : List (BitVec 32)} {ss : List (BitVec 64)} {R_sub : Mem 64 → Prop}
    (hmv : mv.toNat < 2 * 2 ^ 28) (hcv : cv.toNat ≤ mv.toNat)
    (hlen_le : hlen.toNat ≤ cv.toNat) (hv_lt : v.toNat < cv.toNat)
    (hws1 : ws1.length = 2 * mv.toNat) (hss : ss.length = mv.toNat)
    (hp0_lt : p0.toNat < hlen.toNat)
    (hm0 : (array (t := i32) pWs ws1 ⋆ (array64 pSs ss ⋆ R_sub)) m0)
    (hQ : ∀ (ws1' : List (BitVec 32)) (m' : Mem 64),
      ws1'.length = 2 * mv.toNat →
      (array (t := i32) pWs ws1' ⋆ (array64 pSs ss ⋆ R_sub)) m' →
      Q () m') :
    wp Γ Q X (ehdGroup hlen v cv mv pWs pSs p0 kv) m0 := by
  have hhlen_mv : hlen.toNat ≤ mv.toNat := Nat.le_trans hlen_le hcv
  have hcv_ss : cv.toNat ≤ ss.length := hss.symm ▸ hcv
  unfold ehdGroup
  refine wp_while_break_state (brkTs := [i64]) (lpTs := [i64])
    (β := BitVec 64) (α := BitVec 64)
    (fun pf => (pf, ()))
    (fun pf mf => ∃ ws1f : List (BitVec 32),
      ws1f.length = 2 * mv.toNat ∧ pf.toNat < hlen.toNat ∧
      (array (t := i32) pWs ws1f ⋆ (array64 pSs ss ⋆ R_sub)) mf)
    (fun pi => (pi, ()))
    (fun pi => hlen.toNat - pi.toNat)
    (fun pi mi => ∃ ws1i : List (BitVec 32),
      ws1i.length = 2 * mv.toNat ∧ pi.toNat < hlen.toNat ∧
      (array (t := i32) pWs ws1i ⋆ (array64 pSs ss ⋆ R_sub)) mi)
    ?_ ?_ ?_
  · rintro _ pf mf ⟨ws1f, hws1f, hpf_lt, hmf⟩
    rw [Blocks.get_here]
    have hpf_ws : pf.toNat < ws1f.length := by rw [hws1f]; omega
    have hmv_v : mv.toNat + v.toNat < ws1f.length := by rw [hws1f]; omega
    exact ehdBrk_wp hmv hpf_ws hmv_v hmf fun ws1' m_f hlen' hm_f =>
      hQ ws1' m_f (hlen'.trans hws1f) hm_f
  · rintro B L pi mi hB hL ⟨ws1i, hws1i, hpi_lt, hmi⟩
    rw [Blocks.get_here]
    have hpi_bound : pi.toNat < 2 * 2 ^ 28 := Nat.lt_trans (Nat.lt_of_lt_of_le hpi_lt hhlen_mv) hmv
    have hhlen_ws : hlen.toNat ≤ ws1i.length := by rw [hws1i]; omega
    refine ehdLeft_wp
      (kJoin := ehdJoin hlen cv mv pWs pSs kv (B, ()) (L, ()) pi)
      hpi_bound hhlen_ws hcv_ss hmi
      (hB pi mi ⟨ws1i, hws1i, hpi_lt, hmi⟩) ?_
    intro l bv0 bk0 hl_eq hl_gt hl_lt hbv0_lt
    unfold ehdJoin
    refine wp_join_state_pure (ts := [i32, i64, i64])
      (α := BitVec 32 × BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2.1, s.2.2, ()))
      (fun s => pi.toNat < s.2.1.toNat ∧ s.2.1.toNat < hlen.toNat ∧ s.1.toNat < cv.toNat)
      ?_ ?_
    · intro _ s ⟨hpi_best, hbest_lt, hbv_lt⟩
      rw [Blocks.get_here]
      have hpi_ws : pi.toNat < ws1i.length := Nat.lt_of_lt_of_le hpi_lt hhlen_ws
      have hmv_bv : mv.toNat + s.1.toNat < ws1i.length := by rw [hws1i]; omega
      exact ehdSwap_wp hmv hpi_ws hmv_bv hmi
        (hB pi mi ⟨ws1i, hws1i, hpi_lt, hmi⟩)
        fun ws1' m_n hlen' hm_n =>
          hL s.2.1 m_n (Nat.sub_lt_sub_left hpi_lt hpi_best)
            ⟨ws1', hlen'.trans hws1i, hbest_lt, hm_n⟩
    · intro J hJ
      have hl_bound : l.toNat < 2 * (2 * 2 ^ 28) := by rw [hl_eq]; omega
      exact ehdRight_wp hl_bound hl_gt hl_lt hbv0_lt hhlen_ws hcv_ss hmi
        fun bv best bk h1 h2 h3 => hJ (bv, best, bk) ⟨h1, h2, h3⟩
  · intro _ L _ hL
    rw [wp_jump]
    exact hL p0 m0 ⟨ws1, hws1, hp0_lt, hm0⟩

/-- Canonical FrameCalc WP proof for `kissat_elim_heap_down`. -/
public theorem kissat_elim_heap_down_wp (Γ : Env) :
    ∀ a m Q X, elimHeapDownSpec a m Q X →
      Func.wp Γ kissat_elim_heap_down_body a m Q X := by
  rintro ⟨hp, hlen, v, ⟨⟩⟩ m0 Q X ⟨h, ws1, ss, R, hb, hm0, hQ⟩
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hb.max_vars_lt
  have hcv := hb.cur_vars_le
  have hws1 := hb.ws1_len
  have hss := hb.ss_len
  refine wp_congr_expr (ehdLoadHdr_eq hp hlen v) ?_
  refine ehdLoadHdr_wp (kInit := ehdFromInit hlen v)
    (ehd_hdr_front hm0) (hQ ws1 m0 hws1 hm0) ?_
  intro hv_lt hlen_le
  have hmv_v : h.max_vars.toNat + v.toNat < ws1.length := by
    rw [hws1]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hv_lt _) (by omega)
  have hv_ss : v.toNat < ss.length := by
    rw [hss]; exact Nat.lt_of_lt_of_le hv_lt hcv
  have hm0_b := ehd_box_in hm0
  refine ehdInit_wp (kGroup := ehdGroup hlen v h.cur_vars h.max_vars h.work_stk1 h.sim_sig)
    hmx hmv_v hv_ss hm0_b (hQ ws1 m0 hws1 hm0) ?_
  intro p0 kv hp0_lt
  exact ehdGroup_wp hmx hcv hlen_le hv_lt hws1 hss hp0_lt hm0_b
    fun ws1' m' hlen' hm' => hQ ws1' m' hlen' (ehd_box_out hm')

end LeanQbe.T.Examples.Kissat.Proofs.Gates
