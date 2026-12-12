/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_elim_clause
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Soundness Proof for `kissat_match_ternary_clause`
(`Proofs.Gates.kissat_match_ternary_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## Pure Arithmetic & Abstract Frame Helpers -/

private theorem bv32_zext64_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv64_trunc32_eq {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

private theorem bv32_add1_eq {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hx

private theorem bv32_off_add_eq (off idx : BitVec 32) (hsum : off.toNat + idx.toNat ≤ 4002) :
    (off + idx).toNat = off.toNat + idx.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hsum (by decide))]

private theorem mod64_add2_lt (w ac : BitVec 32)
    (hc : (w.toNat + (2#64).toNat) % 2 ^ 64 < ac.toNat % 2 ^ 64) :
    w.toNat + 2 < ac.toNat := by
  have hw := w.isLt; have hac := ac.isLt
  change (w.toNat + 2) % 2 ^ 64 < ac.toNat % 2 ^ 64 at hc
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
  exact hc

private theorem mod64_add3_le (w sz ac : BitVec 32)
    (hc : (w.toNat + (3#64).toNat + sz.toNat) % 2 ^ 64 ≤ ac.toNat % 2 ^ 64) :
    w.toNat + 3 + sz.toNat ≤ ac.toNat := by
  have hw := w.isLt; have hsz := sz.isLt; have hac := ac.isLt
  change (w.toNat + 3 + sz.toNat) % 2 ^ 64 ≤ ac.toNat % 2 ^ 64 at hc
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
  exact hc

private theorem mod64_not_mul2_le (cv ld : BitVec 32)
    (hc : ¬ ((2#64).toNat * (cv.toNat % 2 ^ 64)) % 2 ^ 64 ≤ ld.toNat % 2 ^ 64) :
    ld.toNat < 2 * cv.toNat := by
  have hcv := cv.isLt; have hld := ld.isLt
  change ¬ (2 * (cv.toNat % 2 ^ 64)) % 2 ^ 64 ≤ ld.toNat % 2 ^ 64 at hc
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hc
  exact Nat.lt_of_not_le hc

private theorem zext32_add3_add_toNat (w k : BitVec 32) :
    (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k).toNat = w.toNat + 3 + k.toNat := by
  have hw := w.isLt; have hk := k.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, bv32_zext64_eq, bv32_zext64_eq]
  have h1 : (w.toNat + (3#64).toNat) % 2 ^ 64 = w.toNat + 3 := by
    change (w.toNat + 3) % 2 ^ 64 = w.toNat + 3; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]; exact Nat.mod_eq_of_lt (by omega)

private theorem mt_perm2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by framecalc

private theorem mt_perm_scan {Sc Ar Vl B : Mem 64 → Prop} {m : Mem 64}
    (hm : (Sc ⋆ (Ar ⋆ (Vl ⋆ B))) m) : (Ar ⋆ (Vl ⋆ (Sc ⋆ B))) m := by framecalc

private theorem mt_box_in {Hd Ar Vl Sc Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ (Ar ⋆ Vl ⋆ Sc ⋆ Rest) ⋆ R) m) :
    (Sc ⋆ (Ar ⋆ (Vl ⋆ (Hd ⋆ Rest ⋆ R)))) m := by framecalc

private theorem mt_box_out {Hd Ar Vl Sc Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Sc ⋆ (Ar ⋆ (Vl ⋆ (Hd ⋆ Rest ⋆ R)))) m) :
    (Hd ⋆ (Ar ⋆ Vl ⋆ Sc ⋆ Rest) ⋆ R) m := by framecalc

private theorem mt_hdr_front {Hd Ar Vl Sc Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ (Ar ⋆ Vl ⋆ Sc ⋆ Rest) ⋆ R) m) :
    (Hd ⋆ ((Ar ⋆ Vl ⋆ Sc ⋆ Rest) ⋆ R)) m := by framecalc

private theorem mt_hdr_unfront {Hd Ar Vl Sc Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ ((Ar ⋆ Vl ⋆ Sc ⋆ Rest) ⋆ R)) m) :
    (Hd ⋆ (Ar ⋆ Vl ⋆ Sc ⋆ Rest) ⋆ R) m := by framecalc

private def matchRestArrs : List ArrayFieldTag :=
  [.flags, .watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig]

private theorem arrSet_bveElim_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveElimClauseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h matchRestArrs vs) := by
  rw [bveElimClauseArrs, matchRestArrs]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
  funext m
  exact propext ⟨fun hm => by framecalc, fun hm => by framecalc⟩

private theorem matchRestArrs_congr_set_scr (h : FullHdr) (vs : ArrVals)
    (scr' : List (BitVec 32)) :
    ArrSet h matchRestArrs (vs.set .scratch_buf scr') = ArrSet h matchRestArrs vs := by
  refine ArrSet.congr_vals fun a ha => ?_
  have hne : a ≠ .scratch_buf := fun heq => by subst heq; simp [matchRestArrs] at ha
  exact ArrVals.get_set_ne vs hne scr'

private theorem scrFrame_4132_4134_trans_elim {scr0 scr1 scr2 : List (BitVec 32)}
    (h01 : ScrFrame scr0 scr1 4132 4134) (hlen2 : scr2.length = scr1.length)
    (h12 : ∀ k < scr1.length, k ≠ 4133 → scr2[k]? = scr1[k]?) :
    ScrFrame scr0 scr2 4132 4134 := by
  refine ⟨hlen2.trans h01.1, fun k hk hor => ?_⟩
  have hk1 : k < scr1.length := h01.1 ▸ hk
  have hne : k ≠ 4133 := by
    rcases hor with hlt | hge
    · exact Nat.ne_of_lt (Nat.lt_trans hlt (by decide : 4132 < 4133))
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 4133 < 4134) hge)
  exact (h12 k hk1 hne).trans (h01.2 k hk hor)

private theorem gatesBveHdrRel_fields {h h' : FullHdr} (hr : GatesBveHdrRel h h') :
    h'.cur_vars = h.cur_vars ∧ h'.max_vars = h.max_vars ∧
    h'.arena_cap = h.arena_cap ∧ h'.scratch_cap = h.scratch_cap ∧
    h'.wlen = h.wlen ∧
    h'.arena = h.arena ∧ h'.values = h.values ∧ h'.scratch_buf = h.scratch_buf := by
  rcases hr with ⟨_, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def MatchTailBox (hp : BitVec 64) (hj : FullHdr) (vsj : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hj.At hp) ⋆ ArrSet hj matchRestArrs vsj ⋆ R

private def MatchLoopInv (h : FullHdr) (hp : BitVec 64) (opp_off opp_n : BitVec 32)
    (vs : ArrVals) (R : Mem 64 → Prop) (j : BitVec 32)
    (hj : FullHdr) (vsj : ArrVals) (mj : Mem 64) : Prop :=
  j.toNat ≤ opp_n.toNat ∧
  GatesBveHdrRel h hj ∧
  ArrLensOk hj bveElimClauseArrs vsj ∧
  vsj.values = vs.values ∧
  vsj.watch_vec = vs.watch_vec ∧
  vsj.watch_stk = vs.watch_stk ∧
  vsj.q_stamp = vs.q_stamp ∧
  vsj.score = vs.score ∧
  BveFlagsRel vs.values vs.flags vsj.flags ∧
  GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat)
    vs.arena vsj.arena ∧
  ScrFrame vs.scratch_buf vsj.scratch_buf 4132 4134 ∧
  (vsj.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
  (array (t := i32) hj.scratch_buf vsj.scratch_buf ⋆
    (array (t := i32) hj.arena vsj.arena ⋆
      (array (t := i8) hj.values vs.values ⋆ MatchTailBox hp hj vsj R))) mj

private theorem matchLoopInv_unbox {hj : FullHdr} {hp : BitVec 64} {vs vsj : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hv : vsj.values = vs.values)
    (hm : (array (t := i32) hj.scratch_buf vsj.scratch_buf ⋆
      (array (t := i32) hj.arena vsj.arena ⋆
        (array (t := i8) hj.values vs.values ⋆ MatchTailBox hp hj vsj R))) m) :
    (Eq (hj.At hp) ⋆ ArrSet hj bveElimClauseArrs vsj ⋆ R) m := by
  rw [arrSet_bveElim_split, hv]
  exact mt_box_out hm

private theorem matchLoopInv_box {hj : FullHdr} {hp : BitVec 64} {vs vsj : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hv : vsj.values = vs.values)
    (hm : (Eq (hj.At hp) ⋆ ArrSet hj bveElimClauseArrs vsj ⋆ R) m) :
    (array (t := i32) hj.scratch_buf vsj.scratch_buf ⋆
      (array (t := i32) hj.arena vsj.arena ⋆
        (array (t := i8) hj.values vs.values ⋆ MatchTailBox hp hj vsj R))) m := by
  rw [arrSet_bveElim_split, hv] at hm
  exact mt_box_in hm

/-! ## Subexpression Slices -/

private c0_subexpr_slice! mtLoadHdr from kissat_match_ternary_clause_body at []
  cut [kOuter at [to_group]]
private c0_subexpr mtOuter from kissat_match_ternary_clause_body at [to_group]
private c0_subexpr! mtOuterLoop from mtOuter at [body 0]
private c0_subexpr_slice! mtOuterHead from mtOuterLoop at []
  cut [kIn at [to_jnz, jnzT], kOut at [to_jnz, jnzF]]
private c0_subexpr mtOuterIn from mtOuterLoop at [to_jnz, jnzT]
private c0_subexpr_slice! mtIncLoadW from mtOuterIn at []
  cut [kDispW at [to_group]]
private c0_subexpr mtDispW from mtOuterIn at [to_group]
private c0_subexpr mtBinBranch from mtDispW at [entry, to_jnz, jnzT]
private c0_subexpr mtNonBinOuter from mtDispW at [entry, to_jnz, jnzF]
private c0_subexpr_slice! mtCheckAr from mtNonBinOuter at []
  cut [kClause at [entry, to_jnz, jnzT, to_jnz, jnzT, to_group, entry, to_jnz, jnzT]]
private c0_subexpr mtClause from mtNonBinOuter
  at [entry, to_jnz, jnzT, to_jnz, jnzT, to_group, entry, to_jnz, jnzT]
private c0_subexpr mtAfterScan from mtClause at [body 0]
private c0_subexpr mtPostElim from mtAfterScan at [body 0]
private c0_subexpr mtScan from mtClause at [entry]
private c0_subexpr! mtScanBody from mtScan at [body 0]
private c0_subexpr_slice! mtScanHead from mtScanBody at []
  cut [kIn at [to_jnz, jnzT], kOut at [to_jnz, jnzF]]
private c0_subexpr mtScanIn from mtScanBody at [to_jnz, jnzT]
private c0_subexpr_slice! mtScanLoadLit from mtScanIn at []
  cut [kVal at [to_jnz, jnzF]]
private c0_subexpr mtScanVal from mtScanIn at [to_jnz, jnzF]
private c0_subexpr_slice! mtScanLoadVal from mtScanVal at []
  cut [kUpd at [to_group]]
private c0_subexpr mtScanUpd from mtScanVal at [to_group]

/-! ## Pure 0/2-Atom Building-Block Lemmas (Zero `FullHdr`!) -/

private theorem mtLoadHdr_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kOuter : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 →
      Expr Val Cont [i32]}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kOuter h.arena h.scratch_buf h.values
      (BitVec.setWidth 32 h.arena_cap) (BitVec.setWidth 32 h.cur_vars)) m) :
    wp Γ Q X (mtLoadHdr hp kOuter) m := by
  unfold mtLoadHdr
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem mtOuterHead_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {n idx : BitVec 32} {kIn kOut : Expr Val Cont [i32]}
    (hIn : idx.toNat < n.toNat → wp Γ Q X kIn m)
    (hOut : n.toNat ≤ idx.toNat → wp Γ Q X kOut m) :
    wp Γ Q X (mtOuterHead n idx kIn kOut) m := by
  unfold mtOuterHead
  sym =>
    fsteps_nogrp
    · ftactic => exact hIn (by assumption)
    · ftactic => exact hOut (Nat.le_of_not_lt (by assumption))

private theorem mtIncLoadW_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {opp_off j : BitVec 32} {scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    {kDispW : BitVec 32 → Expr Val Cont [i32]}
    (h4132 : 4132 < scr.length) (hsum : opp_off.toNat + j.toNat ≤ 4002)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hk : ∀ (m_s : Mem 64),
      let scr_s := scr.set 4132 (scr[4132]'h4132 + 1#32)
      ∀ (hoj_s : opp_off.toNat + j.toNat < scr_s.length),
      (array (t := i32) pScr scr_s ⋆ R_scr) m_s →
      wp Γ Q X (kDispW (scr_s[opp_off.toNat + j.toNat]'hoj_s)) m_s) :
    wp Γ Q X (mtIncLoadW opp_off pScr j kDispW) m := by
  have hadd := bv32_off_add_eq opp_off j hsum
  have hoj_lt : opp_off.toNat + j.toNat < scr.length :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hsum (by decide : 4002 < 4132)) h4132
  have hz : (BitVec.setWidth 64 (opp_off + j)).toNat = opp_off.toNat + j.toNat := by
    rw [bv32_zext64_eq, hadd]
  have _ := h4132; have _ := hoj_lt
  unfold mtIncLoadW
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m_s pk_s hpk_s _ hm_s
        have hlen_s : pk_s.length = scr.length := by rw [hpk_s, List.length_set]
        have hz_s : (BitVec.setWidth 64 (opp_off + j)).toNat < pk_s.length :=
          hz.symm ▸ (hlen_s.symm ▸ hoj_lt)
        have _ := hz_s
        sym =>
          fsteps_nogrp
          · ftactic =>
              subst pk_s
              have hoj_s :
                  opp_off.toNat + j.toNat < (scr.set 4132 (scr[4132]'h4132 + 1#32)).length :=
                List.length_set.symm ▸ hoj_lt
              have hsp := hk m_s hoj_s hm_s
              try rw [getElem_congr hadd _ hoj_s]
              try rw [getElem_congr
                (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hsum (by decide))) _ hoj_s]
              exact hsp

private theorem mtBinBranch_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {x y j w : BitVec 32} {kSkip : Cont []}
    (hHit : Q (j ||| 0x80000000#32, ()) m)
    (hSkip : kSkip () m) :
    wp Γ Q X (mtBinBranch x y j w (kSkip, ())) m := by
  unfold mtBinBranch
  refine wp_join0 (fun m' => m' = m)
    (fun _ m' hm' => by
      subst m'; rw [Blocks.get_here]
      sym => fsteps_nogrp) ?_
  intro Jb _
  sym =>
    fsteps_nogrp <;> ftactic => exact rfl

private theorem mtCheckAr_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {pAr : BitVec 64} {ac w : BitVec 32} {ar : List (BitVec 32)}
    {R_ar P_skip : Mem 64 → Prop} {kSkip : Cont []}
    {kClause : BitVec 32 → Tup Cont [[]] → Expr Val Cont [i32]}
    (har_len : ar.length = ac.toNat)
    (hm : (array (t := i32) pAr ar ⋆ R_ar) m)
    (hP_m : P_skip m)
    (hSkip : ∀ m', P_skip m' → kSkip () m')
    (hkClause : ∀ (sz : BitVec 32) (kSkip2 : Cont []) (hw2_lt : w.toNat + 2 < ar.length),
      sz = ar[w.toNat + 2]'hw2_lt →
      w.toNat + 3 + sz.toNat ≤ ar.length →
      (∀ m', P_skip m' → kSkip2 () m') →
      wp Γ Q X (kClause sz (kSkip2, ())) m) :
    wp Γ Q X (mtCheckAr pAr ac w (kSkip, ()) kClause) m := by
  unfold mtCheckAr
  refine wp_join0 P_skip
    (fun _ m' hm' => by rw [Blocks.get_here, wp_jump]; exact hSkip m' hm') ?_
  intro J1 hJ1
  sym =>
    fstep; fstep; fstep; fstep; fstep
    · ftactic =>
        have hw2_lt : w.toNat + 2 < ar.length :=
          har_len.symm ▸ mod64_add2_lt w ac (by assumption)
        have hw_lt : w.toNat < ar.length :=
          Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hw2_lt
        have _ := hw_lt; have _ := hw2_lt
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join0 P_skip
                (fun _ m' hm' => by rw [Blocks.get_here, wp_jump]; exact hJ1 m' hm') ?_
              intro J2 hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hw_sz : w.toNat + 3 + (ar[w.toNat + 2]'hw2_lt).toNat ≤ ar.length :=
                      har_len.symm ▸ mod64_add3_le w (ar[w.toNat + 2]'hw2_lt) ac (by assumption)
                    exact hkClause _ J2 hw2_lt rfl hw_sz hJ2
    · ftactic => rw [wp_jump]; exact hJ1 m hP_m

private theorem mtScanHead_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {sz k : BitVec 32} {kIn kOut : Expr Val Cont [i32]}
    (hIn : k.toNat < sz.toNat → wp Γ Q X kIn m)
    (hOut : sz.toNat ≤ k.toNat → wp Γ Q X kOut m) :
    wp Γ Q X (mtScanHead sz k kIn kOut) m := by
  unfold mtScanHead
  sym =>
    fsteps_nogrp
    · ftactic => exact hIn (by assumption)
    · ftactic => exact hOut (Nat.le_of_not_lt (by assumption))

private theorem mtScanLoadLit_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {pAr : BitVec 64} {cv w : BitVec 32} {sx sy : Bool} {k : BitVec 32}
    {ar : List (BitVec 32)} {R_ar : Mem 64 → Prop}
    {kOut : Cont [.bool, .bool, .bool, .bool, i32]}
    {kVal : BitVec 32 → Expr Val Cont [i32]}
    (hw3k : w.toNat + 3 + k.toNat < ar.length)
    (hm : (array (t := i32) pAr ar ⋆ R_ar) m)
    (hAbort : kOut (false, false, sx, sy, k, ()) m)
    (hkVal : (ar[w.toNat + 3 + k.toNat]'hw3k).toNat < 2 * cv.toNat →
      wp Γ Q X (kVal (ar[w.toNat + 3 + k.toNat]'hw3k)) m) :
    wp Γ Q X (mtScanLoadLit pAr cv w (kOut, ()) sx sy k kVal) m := by
  have hz3k : (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k).toNat =
      w.toNat + 3 + k.toNat := zext32_add3_add_toNat w k
  have hz_bd : (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k).toNat < ar.length :=
    hz3k.symm ▸ hw3k
  have hwk3_eq : w.toNat + k.toNat + 3 = w.toNat + 3 + k.toNat :=
    Nat.add_right_comm w.toNat k.toNat 3
  have hwk3_bd : w.toNat + k.toNat + 3 < ar.length := hwk3_eq.symm ▸ hw3k
  have _ := hz_bd; have _ := hwk3_bd
  unfold mtScanLoadLit
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hget : ar[w.toNat + k.toNat + 3]'hwk3_bd = ar[w.toNat + 3 + k.toNat]'hw3k :=
          getElem_congr hwk3_eq hwk3_bd hw3k
        have hlt : (ar[w.toNat + 3 + k.toNat]'hw3k).toNat < 2 * cv.toNat := by
          rw [← hget]
          exact mod64_not_mul2_le cv (ar[w.toNat + k.toNat + 3]'hwk3_bd) (by assumption)
        rw [hget]
        exact hkVal hlt

private theorem mtScanLoadVal_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {pVals : BitVec 64} {ld : BitVec 32} {vals : List (BitVec 8)} {R_v : Mem 64 → Prop}
    {kUpd : BitVec 8 → Expr Val Cont [i32]}
    (hld : ld.toNat < vals.length)
    (hm : (array (t := i8) pVals vals ⋆ R_v) m)
    (hkUpd : wp Γ Q X (kUpd (vals[ld.toNat]'hld)) m) :
    wp Γ Q X (mtScanLoadVal pVals ld kUpd) m := by
  have hz : (BitVec.setWidth 64 ld).toNat < vals.length := by
    rw [bv32_zext64_eq]; exact hld
  have _ := hz; have _ := hld
  unfold mtScanLoadVal
  sym =>
    fsteps_nogrp
    · ftactic => exact hkUpd

private theorem mtScanUpd_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {opp_lit x y : BitVec 32} {ok sat sx sy : Bool} {k ld : BitVec 32} {ld_1 : BitVec 8}
    {kLoop : Cont [.bool, .bool, .bool, .bool, i32]}
    (hLoop : ∀ ok' sat' sx' sy' : Bool,
      kLoop (ok', sat', sx', sy', k + 1#32, ()) m) :
    wp Γ Q X (mtScanUpd opp_lit x y (kLoop, ()) ok sat sx sy k ld ld_1) m := by
  unfold mtScanUpd
  refine wp_join_state_pure (ts := [.bool, .bool, .bool, .bool])
    (α := Bool × Bool × Bool × Bool)
    (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2, ())) (fun _ => True)
    (fun _ p _ => by
      rw [Blocks.get_here]
      sym => fsteps_nogrp) ?_
  intro Ju hJu
  sym =>
    fsteps_nogrp
    · ftactic => exact hJu (_, _, _, _) trivial
    · ftactic =>
        refine wp_join_state_pure (ts := [.bool, .bool, .bool])
          (α := Bool × Bool × Bool)
          (fun p => (p.1, p.2.1, p.2.2, ())) (fun _ => True)
          (fun _ p _ => by
            rw [Blocks.get_here, wp_jump]; exact hJu (p.1, sat, p.2.1, p.2.2) trivial) ?_
        intro Jv hJv
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_state_pure (ts := [.bool, .bool, .bool])
                (α := Bool × Bool × Bool)
                (fun p => (p.1, p.2.1, p.2.2, ())) (fun _ => True)
                (fun _ p _ => by
                  rw [Blocks.get_here, wp_jump]; exact hJv (p.1, p.2.1, p.2.2) trivial) ?_
              intro Jw hJw
              sym =>
                fsteps_nogrp
                · ftactic => exact hJw (_, _, _) trivial
                · ftactic =>
                    refine wp_join_state_pure (ts := [.bool, .bool])
                      (α := Bool × Bool)
                      (fun p => (p.1, p.2, ())) (fun _ => True)
                      (fun _ p _ => by
                        rw [Blocks.get_here, wp_jump]; exact hJw (p.1, sx, p.2) trivial) ?_
                    intro Jy hJy
                    sym => fsteps_nogrp <;> ftactic => exact hJy (_, _) trivial
          · ftactic => exact hJv (_, _, _) trivial
          · ftactic => exact hJv (_, _, _) trivial
          · ftactic => exact hJv (_, _, _) trivial

private abbrev MtScanSt : Type := Bool × Bool × Bool × Bool × BitVec 32

private theorem mtScan_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {pAr pVals : BitVec 64} {opp_lit x y cv w sz : BitVec 32}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)} {R_scan : Mem 64 → Prop}
    {kDone : Cont [.bool, .bool, .bool, .bool, i32]}
    (hw_sz : w.toNat + 3 + sz.toNat ≤ ar.length)
    (hcv_vals : 2 * cv.toNat ≤ vals.length)
    (hm : (array (t := i32) pAr ar ⋆ (array (t := i8) pVals vals ⋆ R_scan)) m)
    (hDone : ∀ (ok_f sat_f sx_f sy_f : Bool) (k_f : BitVec 32),
      (sat_f = true → ∀ k' < sz.toNat,
        (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * cv.toNat) →
      kDone (ok_f, sat_f, sx_f, sy_f, k_f, ()) m) :
    wp Γ Q X (mtScan opp_lit x y pAr pVals cv w sz (kDone, ())) m := by
  unfold mtScan
  refine wp_while_state_pure (ts := [.bool, .bool, .bool, .bool, i32]) (α := MtScanSt)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, ()))
    (fun st => sz.toNat - st.2.2.2.2.toNat)
    (fun st =>
      st.2.2.2.2.toNat ≤ sz.toNat ∧
      ∀ k' < st.2.2.2.2.toNat, (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * cv.toNat)
    ?_ ?_
  · intro L hL
    exact hL (true, false, false, false, 0#32)
      ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  · intro L st ⟨hk_le, hok_lits⟩ hRec
    let ok_k := st.1; let sat_k := st.2.1
    let sx_k := st.2.2.1; let sy_k := st.2.2.2.1; let k := st.2.2.2.2
    fsplit_wp (mtScanHead_wp
      (kIn := mtScanIn opp_lit x y pAr pVals cv w (kDone, ()) (L, ()) ok_k sat_k sx_k sy_k k)
      (kOut := Expr.jump kDone
        (Arg.var ok_k, Arg.var sat_k, Arg.var sx_k, Arg.var sy_k, Arg.var k, ()))
      ?_ ?_)
    · intro hk_lt
      have hw3k : w.toNat + 3 + k.toNat < ar.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hw_sz
      have hk1 : (k + 1#32).toNat = k.toNat + 1 :=
        bv32_add1_eq (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_lt) sz.isLt)
      refine mtScanLoadLit_wp
        (kVal := mtScanVal opp_lit x y pVals (L, ()) ok_k sat_k sx_k sy_k k)
        hw3k hm (hDone false false sx_k sy_k k fun h => Bool.noConfusion h) ?_
      intro hld_cv
      have hld_vals : (ar[w.toNat + 3 + k.toNat]'hw3k).toNat < vals.length :=
        Nat.lt_of_lt_of_le hld_cv hcv_vals
      refine mtScanLoadVal_wp
        (kUpd := mtScanUpd opp_lit x y (L, ()) ok_k sat_k sx_k sy_k k
          (ar[w.toNat + 3 + k.toNat]'hw3k))
        hld_vals (mt_perm2 hm) ?_
      refine mtScanUpd_wp fun ok' sat' sx' sy' =>
        hRec (ok', sat', sx', sy', k + 1#32)
          (by dsimp only; rw [hk1]; exact Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
          ⟨by dsimp only; rw [hk1]; exact Nat.succ_le_of_lt hk_lt,
            fun k' hk' => by
              dsimp only at hk'; rw [hk1] at hk'
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk') with hlt | rfl
              · exact hok_lits k' hlt
              · rw [List.getElem?_eq_getElem hw3k, Option.getD_some]; exact hld_cv⟩
    · intro hk_ge
      have hk_eq : k.toNat = sz.toNat := Nat.le_antisymm hk_le hk_ge
      exact hDone ok_k sat_k sx_k sy_k k fun _ k' hk' => hok_lits k' (hk_eq.symm ▸ hk')

private theorem mtPostElim_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {j : BitVec 32} {ok_f sx_f sy_f : Bool} {kNext : Cont []}
    (hExact : Q (j, ()) m)
    (hPartial : Q (j ||| 0x80000000#32, ()) m)
    (hSkip : kNext () m) :
    wp Γ Q X (mtPostElim j (kNext, ()) ok_f sx_f sy_f) m := by
  unfold mtPostElim
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join0 (fun m' => m' = m)
          (fun _ m' hm' => by
            subst m'; rw [Blocks.get_here]
            sym => fsteps_nogrp; ftactic => exact hPartial) ?_
        intro Jp _
        sym =>
          fsteps_nogrp
          · ftactic => exact hExact
          · ftactic => exact rfl
          · ftactic => exact rfl

/-! ## Non-Binary Clause Handler & Main Theorem -/

private theorem match_clause_wp {Γ : Env}
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec)
    {h hj : FullHdr} {hp : BitVec 64} {opp_lit x y opp_off opp_n j w sz : BitVec 32}
    {vs vsj : ArrVals} {scr_s : List (BitVec 32)} {R : Mem 64 → Prop} {m_s : Mem 64}
    {Q : Post [i32]} {X : XPost} {kNext : Cont []}
    (hb : GatesBveBounds h) (hcap16 : 16384 ≤ h.scratch_cap.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hon_le : opp_n.toNat ≤ 2001)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hrel_j : GatesBveHdrRel h hj) (hlen_j : ArrLensOk hj bveElimClauseArrs vsj)
    (hv_j : vsj.values = vs.values) (hwv_j : vsj.watch_vec = vs.watch_vec)
    (hws_j : vsj.watch_stk = vs.watch_stk) (hqs_j : vsj.q_stamp = vs.q_stamp)
    (hsc_j : vsj.score = vs.score) (hfl_j : BveFlagsRel vs.values vs.flags vsj.flags)
    (hgarb_j : GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat)
      vs.arena vsj.arena)
    (hj_lt : j.toNat < opp_n.toNat)
    (hw_mask : ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat w.toNat)
    (hw2_lt : w.toNat + 2 < vsj.arena.length)
    (hsz_eq : sz = vsj.arena[w.toNat + 2]'hw2_lt)
    (hw_sz : w.toNat + 3 + sz.toNat ≤ vsj.arena.length)
    (hscr_s_len : scr_s.length = h.scratch_cap.toNat)
    (hfr_s : ScrFrame vs.scratch_buf scr_s 4132 4134)
    (hhidx_s : (scr_s[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hm_s : (array (t := i32) hj.scratch_buf scr_s ⋆
      (array (t := i32) hj.arena vsj.arena ⋆
        (array (t := i8) hj.values vs.values ⋆ MatchTailBox hp hj vsj R))) m_s)
    (hQ : ∀ (r : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      GatesBveHdrRel h h' → ArrLensOk h' bveElimClauseArrs vs' →
      vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
      BveFlagsRel vs.values vs.flags vs'.flags →
      GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat)
        vs.arena vs'.arena →
      ScrFrame vs.scratch_buf vs'.scratch_buf 4132 4134 →
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
      (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ R) m' →
      Q (r, ()) m')
    (hkNext : ∀ m1, (∃ hj1 vs1, MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj1 vs1 m1) →
      kNext () m1) :
    wp Γ Q X (mtClause hp opp_lit x y h.arena h.values
      (BitVec.setWidth 32 h.cur_vars) j w sz (kNext, ())) m_s := by
  have hmx := hb.max_vars_lt
  have hcv := hb.cur_vars_le
  unfold dimacsBound at hmx
  have hcv32 : (BitVec.setWidth 32 h.cur_vars).toNat = h.cur_vars.toNat :=
    bv64_trunc32_eq (Nat.lt_of_le_of_lt hcv (Nat.lt_trans hmx (by decide)))
  have hflds_j := gatesBveHdrRel_fields hrel_j
  have hb_j : GatesBveBounds hj := gatesBveHdrRel_bounds hb hrel_j
  have hhidx_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap16
  let vs_s := vsj.set .scratch_buf scr_s
  have hlen_s : ArrLensOk hj bveElimClauseArrs vs_s :=
    arrLensOk_set hlen_j .scratch_buf scr_s
      (hscr_s_len.trans (by rw [expectedArrLen_scratch_buf, hflds_j.2.2.2.1]))
  have hrest_s : MatchTailBox hp hj vs_s R = MatchTailBox hp hj vsj R := by
    dsimp only [MatchTailBox]; rw [matchRestArrs_congr_set_scr]
  have hj_2001 : j.toNat < 2001 := Nat.lt_of_lt_of_le hj_lt hon_le
  have hj1_le : (j + 1#32).toNat ≤ opp_n.toNat := by
    rw [bv32_add1_eq (Nat.lt_trans (Nat.add_lt_add_right hj_2001 1) (by decide))]
    exact Nat.succ_le_of_lt hj_lt
  have hinv_s : MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj vs_s m_s := by
    refine ⟨hj1_le, hrel_j, hlen_s, hv_j, hwv_j, hws_j, hqs_j, hsc_j, hfl_j,
      hgarb_j, hfr_s, hhidx_s, ?_⟩
    rw [hrest_s]; simp only [vs_s, arrset_simp]; exact hm_s
  unfold mtClause
  refine wp_join_state_pure (ts := [.bool, .bool, .bool, .bool, i32]) (α := MtScanSt)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, ()))
    (fun st => st.2.1 = true → ∀ k' < sz.toNat,
      (vsj.arena[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ?_ ?_
  · intro _ st hsat_f
    rw [Blocks.get_here]
    refine wp_join0 (fun m1 => ∃ (hj1 : FullHdr) (vs1 : ArrVals),
      MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj1 vs1 m1) ?_ ?_
    · rintro _ m1 ⟨hj1, vs1, inv1⟩
      rw [Blocks.get_here]
      rcases inv1 with ⟨hj1_le', hrel_1, hlen_1, hv_1, hwv_1, hws_1, hqs_1, hsc_1,
        hfl_1, hgarb_1, hfr_1, hhidx_1, hm_1⟩
      have hm_1_out := matchLoopInv_unbox hv_1 hm_1
      have hr_j : (j &&& 0x7FFFFFFF#32).toNat < opp_n.toNat := by
        rw [u32_and7fff_self j (Nat.lt_trans hj_2001 (by decide))]; exact hj_lt
      have hr_or : ((j ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat < opp_n.toNat := by
        rw [u32_and7fff_or8000_toNat j (Nat.lt_trans hj_2001 (by decide))]; exact hj_lt
      exact mtPostElim_wp
        (hQ j hj1 vs1 m1 hrel_1 hlen_1 hv_1 hwv_1 hws_1 hqs_1 hsc_1 hfl_1
          hgarb_1 hfr_1 hhidx_1 (Or.inr hr_j) hm_1_out)
        (hQ (j ||| 0x80000000#32) hj1 vs1 m1 hrel_1 hlen_1 hv_1 hwv_1 hws_1 hqs_1 hsc_1 hfl_1
          hgarb_1 hfr_1 hhidx_1 (Or.inr hr_or) hm_1_out)
        (hkNext m1 ⟨hj1, vs1, hj1_le', hrel_1, hlen_1, hv_1, hwv_1, hws_1, hqs_1, hsc_1,
          hfl_1, hgarb_1, hfr_1, hhidx_1, hm_1⟩)
    · intro Jsat hJsat
      sym =>
        fstep
        · ftactic =>
            have hw_ok_j : GateClauseOk vsj.arena hj.cur_vars.toNat w.toNat := by
              rw [hflds_j.1]
              refine ⟨?_, ?_⟩
              · rw [List.getElem?_eq_getElem hw2_lt, Option.getD_some, ← hsz_eq]; exact hw_sz
              · intro k' hk'
                rw [List.getElem?_eq_getElem hw2_lt, Option.getD_some, ← hsz_eq] at hk'
                exact hsat_f (by assumption) k' hk'
            have hlay_j : WatchStackLayout hj.cur_vars.toNat hj.wlen.toNat
                vs_s.watch_vec vs_s.watch_stk := by
              rw [hflds_j.1, hflds_j.2.2.2.2.1]
              simp only [vs_s, arrset_simp]; rw [hwv_j, hws_j]; exact hlay
            have hhidx_sj : (vs_s.scratch_buf[bveHeapIdx hj]?.getD 0#32).toNat ≤
                hj.cur_vars.toNat := by
              rw [bveHeapIdx_eq_of_hdrRel hrel_j, hflds_j.1]; exact hhidx_s
            have hm_call : (Eq (hj.At hp) ⋆ ArrSet hj bveElimClauseArrs vs_s ⋆ R) m_s := by
              have hms' : (array (t := i32) hj.scratch_buf vs_s.scratch_buf ⋆
                  (array (t := i32) hj.arena vs_s.arena ⋆
                    (array (t := i8) hj.values vs.values ⋆ MatchTailBox hp hj vs_s R))) m_s := by
                rw [hrest_s]; simp only [vs_s, arrset_simp]; exact hm_s
              exact matchLoopInv_unbox (by simp only [vs_s, arrset_simp]; exact hv_j) hms'
            refine wp_call_of_spec _ _ (hElim _ _ _ X ?_)
            dsimp only [bveElimClauseSpec, vals, Arg.val]
            refine ⟨hj, vs_s, R, hb_j, hlen_s, hw_ok_j, hlay_j, hhidx_sj, hm_call,
              fun h' vs' m' hrel' hlen' hv' hwv' hws' hqs' hsc' hfl' hgarb' hfr' hhidx'
                hm' => ?_⟩
            have hfr_f := scrFrame_4132_4134_trans_elim hfr_s hfr'.1 (fun k' hk' hne =>
              hfr'.2 k' hk' (by
                rw [bveHeapIdx_eq_of_hdrRel hrel_j, hhidx_eq]
                exact Nat.lt_or_gt_of_ne hne))
            have hgarb_f : GateClausesMarkedGarb
                (ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat)
                vs.arena vs'.arena :=
              gateClausesMarkedGarb_trans hgarb_j
                (gateClausesMarkedGarb_mono hgarb' fun _ heq => heq ▸ hw_mask)
            have hhidx_f : (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤
                h.cur_vars.toNat := by
              rw [← bveHeapIdx_eq_of_hdrRel hrel_j, ← hflds_j.1]; exact hhidx'
            have hv'_orig : vs'.values = vs.values :=
              hv'.trans (by simp only [vs_s, arrset_simp]; exact hv_j)
            have hfl'_j : BveFlagsRel vs.values vsj.flags vs'.flags := by
              simp only [vs_s, arrset_simp] at hfl'; rw [hv_j] at hfl'; exact hfl'
            rw [wp_jump]
            exact hJsat m' ⟨h', vs', hj1_le, gatesBveHdrRel_trans hrel_j hrel', hlen',
              hv'_orig, hwv'.trans (by simp only [vs_s, arrset_simp]; exact hwv_j),
              hws'.trans (by simp only [vs_s, arrset_simp]; exact hws_j),
              hqs'.trans (by simp only [vs_s, arrset_simp]; exact hqs_j),
              hsc'.trans (by simp only [vs_s, arrset_simp]; exact hsc_j),
              bveFlagsRel_trans hfl_j hfl'_j, hgarb_f, hfr_f, hhidx_f,
              matchLoopInv_box hv'_orig hm'⟩
        · ftactic => rw [wp_jump]; exact hJsat m_s ⟨hj, vs_s, hinv_s⟩
  · intro Jx hJx
    have hcv_vals : 2 * (BitVec.setWidth 32 h.cur_vars).toNat ≤ vs.values.length := by
      rw [hcv32, hvals_len]; exact Nat.mul_le_mul_left 2 hcv
    have hm_ar : (array (t := i32) h.arena vsj.arena ⋆
        (array (t := i8) h.values vs.values ⋆
          (array (t := i32) hj.scratch_buf scr_s ⋆ MatchTailBox hp hj vsj R))) m_s := by
      rw [← hflds_j.2.2.2.2.2.1, ← hflds_j.2.2.2.2.2.2.1]
      exact mt_perm_scan hm_s
    exact mtScan_wp hw_sz hcv_vals hm_ar fun ok_f sat_f sx_f sy_f k_f hsat =>
      hJx (ok_f, sat_f, sx_f, sy_f, k_f) (by rw [hcv32] at hsat; exact hsat)

/-- Canonical FrameCalc WP proof for `kissat_match_ternary_clause`. -/
public theorem kissat_match_ternary_clause_wp (Γ : Env)
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec) :
    ∀ a m Q X, matchTernaryClauseSpec a m Q X →
      Func.wp Γ kissat_match_ternary_clause_body a m Q X := by
  rintro ⟨hp, opp_lit, x, y, opp_off, opp_n, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hcap16, hlen, hlay, hooff, hon, _hent_n, hhidx, hm0, hQ⟩
  have hac := hb.arena_cap_lt
  unfold dimacsBound at hac
  have hac32 : (BitVec.setWidth 32 h.arena_cap).toNat = h.arena_cap.toNat :=
    bv64_trunc32_eq (Nat.lt_trans hac (by decide))
  have hhidx_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap16
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  refine wp_congr_expr (mtLoadHdr_eq hp opp_lit x y opp_off opp_n) ?_
  have hm0_hdr : (Eq (h.At hp) ⋆ (ArrSet h bveElimClauseArrs vs ⋆ R)) m0 := by
    rw [arrSet_bveElim_split] at hm0 ⊢
    exact mt_hdr_front hm0
  refine mtLoadHdr_wp (kOuter := mtOuter hp opp_lit x y opp_off opp_n) hm0_hdr ?_
  unfold mtOuter
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × FullHdr × ArrVals)
    (fun st => (st.1, ())) (fun st => opp_n.toNat - st.1.toNat)
    (fun st mj => MatchLoopInv h hp opp_off opp_n vs R st.1 st.2.1 st.2.2 mj)
    ?_ ?_
  · intro L hL
    exact hL (0#32, h, vs) m0
      ⟨Nat.zero_le _, gatesBveHdrRel_refl h, hlen, rfl, rfl, rfl, rfl, rfl,
        bveFlagsRel_refl vs.values vs.flags, gateClausesMarkedGarb_refl _ vs.arena,
        scrFrame_refl vs.scratch_buf _ _, hhidx, matchLoopInv_box rfl hm0⟩
  · intro L st mj inv hRec
    let j := st.1; let hj := st.2.1; let vsj := st.2.2
    rcases inv with ⟨hj_le, hrel_j, hlen_j, hv_j, hwv_j, hws_j, hqs_j, hsc_j,
      hfl_j, hgarb_j, hfr_j, hhidx_j, hmj⟩
    have hflds_j := gatesBveHdrRel_fields hrel_j
    fsplit_wp (mtOuterHead_wp
      (kIn := mtOuterIn hp opp_lit x y opp_off h.arena h.scratch_buf h.values
        (BitVec.setWidth 32 h.arena_cap) (BitVec.setWidth 32 h.cur_vars) (L, ()) j)
      (kOut := Expr.ret (Arg.imm 4294967295, ())) ?_ ?_)
    · intro hj_lt
      have har_j_len : vsj.arena.length = (BitVec.setWidth 32 h.arena_cap).toNat :=
        (hlen_j .arena (by decide)).trans
          (by rw [expectedArrLen_arena, hflds_j.2.2.1, hac32])
      have hscr_j_len : vsj.scratch_buf.length = h.scratch_cap.toNat :=
        (hlen_j .scratch_buf (by decide)).trans
          (by rw [expectedArrLen_scratch_buf, hflds_j.2.2.2.1])
      have h4132_lt : 4132 < vsj.scratch_buf.length :=
        hscr_j_len.symm ▸ Nat.lt_of_lt_of_le (by decide : 4132 < 16384) hcap16
      have hj_sum : opp_off.toNat + j.toNat ≤ 4002 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj_lt) _) hooff
      have hj_2001 : j.toNat < 2001 := Nat.lt_of_lt_of_le hj_lt hon
      have hj1_eq : (j + 1#32).toNat = j.toNat + 1 :=
        bv32_add1_eq (Nat.lt_trans (Nat.add_lt_add_right hj_2001 1) (by decide))
      rw [hflds_j.2.2.2.2.2.2.2] at hmj
      refine mtIncLoadW_wp
        (kDispW := mtDispW hp opp_lit x y h.arena h.values
          (BitVec.setWidth 32 h.arena_cap) (BitVec.setWidth 32 h.cur_vars) (L, ()) j)
        h4132_lt hj_sum hmj ?_
      intro m_s scr_s hoj_s hm_s
      let w := scr_s[opp_off.toNat + j.toNat]'hoj_s
      let vs_s := vsj.set .scratch_buf scr_s
      have hscr_s_len : scr_s.length = h.scratch_cap.toNat :=
        List.length_set.trans hscr_j_len
      have hlen_s : ArrLensOk hj bveElimClauseArrs vs_s :=
        arrLensOk_set hlen_j .scratch_buf scr_s
          (hscr_s_len.trans (by rw [expectedArrLen_scratch_buf, hflds_j.2.2.2.1]))
      have hfr_s : ScrFrame vs.scratch_buf scr_s 4132 4134 :=
        scrFrame_trans hfr_j (scrFrame_set (by decide) (by decide))
      have hhidx_s : (scr_s[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat := by
        dsimp only [scr_s]
        rw [hhidx_eq, List.getElem?_set_ne (by decide)]
        rw [hhidx_eq] at hhidx_j; exact hhidx_j
      have hrest_s : MatchTailBox hp hj vs_s R = MatchTailBox hp hj vsj R := by
        dsimp only [MatchTailBox]; rw [matchRestArrs_congr_set_scr]
      have hm_s_hj : (array (t := i32) hj.scratch_buf scr_s ⋆
          (array (t := i32) hj.arena vsj.arena ⋆
            (array (t := i8) hj.values vs.values ⋆ MatchTailBox hp hj vsj R))) m_s := by
        rw [hflds_j.2.2.2.2.2.2.2]; exact hm_s
      have hinv_s : MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj vs_s m_s := by
        refine ⟨by rw [hj1_eq]; exact Nat.succ_le_of_lt hj_lt,
          hrel_j, hlen_s, hv_j, hwv_j, hws_j, hqs_j, hsc_j, hfl_j,
          hgarb_j, hfr_s, hhidx_s, ?_⟩
        rw [hrest_s]; simp only [vs_s, arrset_simp]; exact hm_s_hj
      unfold mtDispW
      refine wp_join0 (fun mj' => ∃ (hj1 : FullHdr) (vs1 : ArrVals),
        MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj1 vs1 mj')
        (fun _ mj' ⟨hj1, vs1, hinv1⟩ => by
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hRec (j + 1#32, hj1, vs1) mj'
                  (by dsimp only; rw [hj1_eq]; exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
                  hinv1) ?_
      intro Jj hJj
      sym =>
        fstep; fstep; fstep
        · ftactic =>
            have hr_or : ((j ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat < opp_n.toNat := by
              rw [u32_and7fff_or8000_toNat j (Nat.lt_trans hj_2001 (by decide))]; exact hj_lt
            have hm_out : (Eq (hj.At hp) ⋆ ArrSet hj bveElimClauseArrs vs_s ⋆ R) m_s := by
              have hms' : (array (t := i32) hj.scratch_buf vs_s.scratch_buf ⋆
                  (array (t := i32) hj.arena vs_s.arena ⋆
                    (array (t := i8) hj.values vs.values ⋆ MatchTailBox hp hj vs_s R))) m_s := by
                rw [hrest_s]; simp only [vs_s, arrset_simp]; exact hm_s_hj
              exact matchLoopInv_unbox (by simp only [vs_s, arrset_simp]; exact hv_j) hms'
            exact mtBinBranch_wp
              (hQ (j ||| 0x80000000#32) hj vs_s m_s hrel_j hlen_s
                (by simp only [vs_s, arrset_simp]; exact hv_j)
                (by simp only [vs_s, arrset_simp]; exact hwv_j)
                (by simp only [vs_s, arrset_simp]; exact hws_j)
                (by simp only [vs_s, arrset_simp]; exact hqs_j)
                (by simp only [vs_s, arrset_simp]; exact hsc_j)
                (by simp only [vs_s, arrset_simp]; exact hfl_j)
                (by simp only [vs_s, arrset_simp]; exact hgarb_j)
                hfr_s hhidx_s (Or.inr hr_or) hm_out)
              (hJj m_s ⟨hj, vs_s, hinv_s⟩)
        · ftactic =>
            have hw_nb : (w &&& 0x80000000#32) = 0#32 := by assumption
            have hoj_vs : opp_off.toNat + j.toNat < vs.scratch_buf.length :=
              hfr_s.1 ▸ hoj_s
            have hw_eq : vs.scratch_buf[opp_off.toNat + j.toNat]?.getD 0#32 = w := by
              rw [← hfr_s.2 (opp_off.toNat + j.toNat) hoj_vs
                (Or.inl (Nat.lt_of_le_of_lt hj_sum (by decide : 4002 < 4132))),
                List.getElem?_eq_getElem hoj_s, Option.getD_some]
            have hw_mask : ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat w.toNat :=
              ⟨j.toNat, hj_lt, by rw [hw_eq]; exact hw_nb, by rw [hw_eq]⟩
            have hm_ar : (array (t := i32) h.arena vsj.arena ⋆
                (array (t := i32) hj.scratch_buf scr_s ⋆
                  (array (t := i8) hj.values vs.values ⋆ MatchTailBox hp hj vsj R))) m_s := by
              rw [← hflds_j.2.2.2.2.2.1]; exact mt_perm2 hm_s_hj
            exact mtCheckAr_wp
              (P_skip := fun mj' => ∃ hj1 vs1,
                MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj1 vs1 mj')
              (kClause := mtClause hp opp_lit x y h.arena h.values
                (BitVec.setWidth 32 h.cur_vars) j w)
              har_j_len hm_ar ⟨hj, vs_s, hinv_s⟩ hJj
              fun sz kSkip2 hw2_lt hsz_eq hw_sz hSkip2 =>
                match_clause_wp hElim hb hcap16 hlay hon hvals_len hrel_j hlen_j
                  hv_j hwv_j hws_j hqs_j hsc_j hfl_j hgarb_j hj_lt hw_mask hw2_lt
                  hsz_eq hw_sz hscr_s_len hfr_s hhidx_s hm_s_hj hQ hSkip2
    · intro _
      exact hQ 0xFFFFFFFF#32 hj vsj mj hrel_j hlen_j hv_j hwv_j hws_j
        hqs_j hsc_j hfl_j hgarb_j hfr_j hhidx_j (Or.inl rfl)
        (matchLoopInv_unbox hv_j hmj)

end LeanQbe.T.Examples.Kissat.Proofs.Gates
