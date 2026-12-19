/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCombineProofs
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.CommRing.IntOpsProofs`: Profile B Neg / AddSub WP Proofs

Proves (`<= std3`):
* `crp_int_op_neg_wp`, `crp_int_op_addsub_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Arithmetic, `polySlice`, & Compact WP Helpers -/

private theorem bv_ite_pos {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem bv_ite_neg {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private theorem int_lt_2p64 {u k : Nat} (hu : 2048 + 16 * u < 2 ^ 58) (hk : k ≤ u) : k < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans
    (Nat.le_trans hk (Nat.le_mul_of_pos_left u (by decide))) (Nat.le_add_left _ _)) hu) (by decide)

private theorem int_fit_sub_le {unit ttop len : BitVec 64}
    (htt : ttop.toNat ≤ unit.toNat) (hc : len.toNat ≤ (unit - ttop).toNat) :
    ttop.toNat + len.toNat ≤ unit.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr htt)] at hc
  exact Nat.le_trans (Nat.add_le_add_left hc ttop.toNat) (Nat.le_of_eq (Nat.add_sub_of_le htt))

private theorem int_fit_sub2_le {unit ttop alen blen : BitVec 64}
    (hfitA : ttop.toNat + alen.toNat ≤ unit.toNat) (hc : blen.toNat ≤ (unit - ttop - alen).toNat) :
    ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat := by
  have htt := le_of_add_le_left hfitA
  have h1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr htt)
  have h2 := h1 ▸ int_fit_sub_le (h1.symm ▸ Nat.le_sub_of_add_le' hfitA) hc
  exact Nat.add_assoc _ _ _ ▸
    Nat.le_trans (Nat.add_le_add_left h2 _) (Nat.le_of_eq (Nat.add_sub_of_le htt))

private theorem nat_add_succ_le_of_lt {a j n : Nat} (h : a + j < n) : a + (j + 1) ≤ n := by
  rw [← Nat.add_assoc]; exact h

private theorem int_polySlice_termsValid {pool bnPool tm tc : List (BitVec 64)}
    {mtop btop base len : Nat} (htm : base + len ≤ tm.length) (htc : base + len ≤ tc.length)
    (hv : ∀ u < len, MonValid pool mtop (tm.getD (base + u) 0#64).toNat ∧
      CoefValid bnPool btop (tc.getD (base + u) 0#64)) :
    TermsValidB pool mtop bnPool btop (polySlice tm tc base len) := by
  intro t ht; rw [List.mem_iff_getElem] at ht; rcases ht with ⟨u, hu, rfl⟩
  have hul : u < len := polySlice_length tm tc base len htm htc ▸ hu
  rw [polySlice_getElem tm tc base len u hul htm htc,
    bv64_getElem_getD0 tm (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hul base) htm) rfl,
    bv64_getElem_getD0 tc (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hul base) htc) rfl]
  exact hv u hul

private theorem wp_hdr_load_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m)
    {k : BitVec 64 → Expr Val Cont rs} (hk : ∀ v, v = xs.getD i 0#64 → wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 i), .imm 8#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
      .load i64 (.var p2.1) k) m := by
  refine wp_mul_add (wp_load_array64 (i := i) (addr_mul8_imm base i) hi hm ?_)
  rw [bv64_getElem_getD0 xs hi rfl]; exact hk _ rfl

private theorem wp_hdr_load_slot {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work sp : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (c s : Nat) (hc : s ≤ c) (hcHi : c ≤ 256) (hspLo : s ≤ sp.toNat) (hspHi : sp.toNat ≤ 64)
    (hhL : hdr.length = 2048) (hm : (array64 work hdr ⋆ R) m) {k : BitVec 64 → Expr Val Cont rs}
    (hk : ∀ v, v = hdr.getD (c + (sp.toNat - s)) 0#64 → wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.imm (BitVec.ofNat 64 c), .var sp, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var p1.1, .imm (BitVec.ofNat 64 s), ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, .imm 8#64, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var work, .var p3.1, ())) fun p4 =>
      .load i64 (.var p4.1) k) m := by
  have hi : c + (sp.toNat - s) < hdr.length :=
    hhL ▸ Nat.lt_of_le_of_lt (Nat.add_le_add hcHi (Nat.le_trans (Nat.sub_le _ _) hspHi)) (by decide)
  refine wp_add_sub_mul_add
    (wp_load_array64 (addr_slot_sub work c s sp hc hcHi hspLo hspHi) hi hm ?_)
  rw [bv64_getElem_getD0 hdr hi rfl]; exact hk _ rfl

private theorem wp_hdr_store_slot {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work sp : BitVec 64} {v : Arg Val i64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (c s : Nat) (hc : s ≤ c) (hcHi : c ≤ 256) (hspLo : s ≤ sp.toNat)
    (hspHi : sp.toNat ≤ 64) (hhL : hdr.length = 2048) (hm : (array64 work hdr ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (array64 work (hdr.set (c + (sp.toNat - s)) v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.imm (BitVec.ofNat 64 c), .var sp, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var p1.1, .imm (BitVec.ofNat 64 s), ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, .imm 8#64, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var work, .var p3.1, ())) fun p4 => .store v (.var p4.1) k) m :=
  wp_add_sub_mul_add (wp_store_array64 (addr_slot_sub work c s sp hc hcHi hspLo hspHi)
    (hhL ▸ Nat.lt_of_le_of_lt (Nat.add_le_add hcHi (Nat.le_trans (Nat.sub_le _ _) hspHi))
      (by decide)) hm hk)

private theorem wp_ptrs {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {work unit : BitVec 64}
    {m : Mem 64} {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (intPtrTmon work unit, ()) (intPtrTcoef work unit, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm 2048#64, .imm 8#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var work, .var p1.1, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.imm 3#64, .var unit, ())) fun p3 =>
      .let_ (Op.mk (.mul i64) (.var p3.1, .imm 8#64, ())) fun p4 =>
      .let_ (Op.mk (.add i64) (.var p2.1, .var p4.1, ())) fun p5 =>
      .let_ (Op.mk (.mul i64) (.var unit, .imm 8#64, ())) fun p6 =>
      .let_ (Op.mk (.add i64) (.var p5.1, .var p6.1, ())) fun p7 => k p5 p7) m :=
  wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add hk)))

private theorem wp_load_add_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {arr a b v : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs} (h64 : a.toNat + b.toNat < 2 ^ 64)
    (hlt : a.toNat + b.toNat < xs.length) (hval : xs.getD (a.toNat + b.toNat) 0#64 = v)
    (hm : (array64 arr xs ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .var b, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var arr, .var p2.1, ())) fun p3 => .load i64 (.var p3.1) k) m := by
  refine wp_add_mul_add ?_; dsimp only [Arg.val]
  refine wp_load_array64 (addr_add_mul8 arr a b h64) hlt hm ?_
  rwa [bv64_getElem_getD0 xs hlt rfl, hval]

private theorem wp_copy_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {arr src dst i v : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hsrc64 : src.toNat + i.toNat < 2 ^ 64)
    (hdst64 : dst.toNat + i.toNat < 2 ^ 64) (hsrcLt : src.toNat + i.toNat < xs.length)
    (hdstLt : dst.toNat + i.toNat < xs.length) (hval : xs.getD (src.toNat + i.toNat) 0#64 = v)
    (hm : (array64 arr xs ⋆ R) m)
    (hk : ∀ m', (array64 arr (xs.set (dst.toNat + i.toNat) v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var dst, .var i, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var arr, .var p2.1, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var src, .var i, ())) fun q1 =>
      .let_ (Op.mk (.mul i64) (.var q1.1, .imm 8#64, ())) fun q2 =>
      .let_ (Op.mk (.add i64) (.var arr, .var q2.1, ())) fun q3 =>
      .load i64 (.var q3.1) fun w => .store (Arg.var (t := i64) w) (.var p3.1) k) m := by
  refine wp_add_mul_add (wp_add_mul_add ?_); dsimp only [Arg.val]
  refine wp_load_array64 (addr_add_mul8 arr src i hsrc64) hsrcLt hm ?_
  refine wp_store_array64 (addr_add_mul8 arr dst i hdst64) hdstLt hm fun m' hm' => ?_
  dsimp only [Arg.val] at hm'; rw [bv64_getElem_getD0 xs hsrcLt rfl, hval] at hm'; exact hk m' hm'

private theorem wp_call_int_neg {Γ : Env} {Q : Post [i64]} {X : XPost} {hint : InlineHint}
    {work unit c : BitVec 64}
    {hdrL pool tmL tcL tmpM tmpC ix ix2 bnPoolL bnA bnB bnOutL : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hIntNeg : Γ.Has "crp_int_neg" intNegSpec)
    (hwm : (IntWorkMem work unit.toNat hdrL pool tmL tcL tmpM tmpC ix ix2
      bnPoolL bnA bnB bnOutL ⋆ R) m)
    (hb1 : 1 ≤ (hdrL.getD 7 0#64).toNat) (hb2 : (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat)
    (hcv : CoefValid bnPoolL (hdrL.getD 7 0#64).toNat c)
    (hFail : ∀ hdr1 bnPool1 bnOut1 m1,
      (IntWorkMem work unit.toNat hdr1 pool tmL tcL tmpM tmpC ix ix2
        bnPool1 bnA bnB bnOut1 ⋆ R) m1 → Q (0#64, ()) m1)
    (hk : ∀ nc hdr1 bnPool1 bnOut1 m1 Rtc1,
      (array64 (intPtrTmon work unit) tmL ⋆ array64 (intPtrTcoef work unit) tcL ⋆ Rtc1) m1 →
      (∀ tm' tc' m', tm'.length = unit.toNat → tc'.length = unit.toNat →
        (array64 (intPtrTmon work unit) tm' ⋆ array64 (intPtrTcoef work unit) tc' ⋆ Rtc1) m' →
        (IntWorkMem work unit.toNat hdr1 pool tm' tc' tmpM tmpC ix ix2
          bnPool1 bnA bnB bnOut1 ⋆ R) m') →
      bnPool1.length = 4 * unit.toNat → (∀ u, u ≠ 7 → hdr1.getD u 0#64 = hdrL.getD u 0#64) →
      (hdrL.getD 7 0#64).toNat ≤ (hdr1.getD 7 0#64).toNat →
      (hdr1.getD 7 0#64).toNat ≤ 4 * unit.toNat →
      bnPool1.take (hdrL.getD 7 0#64).toNat = bnPoolL.take (hdrL.getD 7 0#64).toNat →
      CoefValid bnPool1 (hdr1.getD 7 0#64).toNat nc →
      coefVal bnPool1 nc = - coefVal bnPoolL c → wp Γ Q X (k (nc, ())) m1) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "crp_int_neg"
      (.var work, .var unit, .var c, ()) (fun r =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var r.1, .imm 0#64, ())) fun p =>
      .jnz (.var p.1) (.ret (.imm 0#64, ())) (k r)) hint) m := by
  refine call_step_vs hIntNeg (work, unit, c, ())
    ⟨hdrL, pool, tmL, tcL, tmpM, tmpC, ix, ix2, bnPoolL, bnA, bnB, bnOutL, R, hwm, hb1, hb2,
      hcv, fun nc hdr1 bnPool1 bnOut1 m1 hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP => ?_⟩
  refine wp_jnz_eq (fun _ => hFail hdr1 bnPool1 bnOut1 m1 hm1) fun hncNz => ?_
  dsimp only [Arg.val] at hncNz; have hnp := hnegP hncNz
  have hst := intWorkMem_split_tmc hm1; rcases hst.2.2.2.2 with ⟨Rtc1, hstR⟩
  exact hk nc hdr1 bnPool1 bnOut1 m1 Rtc1 hstR.1 hstR.2 (intWorkMem_split_hdr hm1).2.2.2.2.1
    hhdr1Oth hb1_1 hb1_2 hb1Pref hnp.1 hnp.2

/-! ## 2. Shared Postcondition & Copy/Neg Loop Invariant -/

private theorem int_wf_ext_ideal_top {unit topIdx spOut len : Nat}
    {hdr0 hdrL hF pool tm0 tc0 bnPool0 tmF tcF bnPoolF : List (BitVec 64)} {ttop : BitVec 64}
    (hpL : pool.length = 3 * unit) (htm0L : tm0.length = unit) (htmFL : tmF.length = unit)
    (htc0L : tc0.length = unit) (htcFL : tcF.length = unit) (hbp0L : bnPool0.length = 4 * unit)
    (hbpFL : bnPoolF.length = 4 * unit) (hwf0 : IntStateWf unit hdr0 pool tm0 tc0 bnPool0)
    (hideal0 : IntIdealSound hdr0 pool tm0 tc0 bnPool0) (httEq : ttop = hdr0.getD 1 0#64)
    (hfit : ttop.toNat + len ≤ unit) (htopSucc : topIdx + 1 = spOut)
    (hspOutLe : spOut ≤ (hdr0.getD 2 0#64).toNat) (hg0 : hF.getD 0 0#64 = hdr0.getD 0 0#64)
    (hg3 : hF.getD 3 0#64 = hdr0.getD 3 0#64) (hg4 : hF.getD 4 0#64 = hdr0.getD 4 0#64)
    (hg7 : hF.getD 7 0#64 = hdrL.getD 7 0#64) (hF1 : (hF.getD 1 0#64).toNat = ttop.toNat + len)
    (hF2 : (hF.getD 2 0#64).toNat = spOut)
    (hgHyp : ∀ h, hF.getD (256 + h) 0#64 = hdr0.getD (256 + h) 0#64 ∧
      hF.getD (512 + h) 0#64 = hdr0.getD (512 + h) 0#64)
    (hgStp : ∀ t, hF.getD (768 + t) 0#64 = hdr0.getD (768 + t) 0#64 ∧
      hF.getD (1280 + t) 0#64 = hdr0.getD (1280 + t) 0#64)
    (hgStk : ∀ s < topIdx, hF.getD (64 + s) 0#64 = hdr0.getD (64 + s) 0#64 ∧
      hF.getD (128 + s) 0#64 = hdr0.getD (128 + s) 0#64 ∧
      hF.getD (192 + s) 0#64 = hdr0.getD (192 + s) 0#64)
    (hb1 : (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat)
    (hb2 : (hdrL.getD 7 0#64).toNat ≤ 4 * unit)
    (hbPref : bnPoolF.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat)
    (htmPref : tmF.take ttop.toNat = tm0.take ttop.toNat)
    (htcPref : tcF.take ttop.toNat = tc0.take ttop.toNat)
    (hvOut : ∀ u < len,
      MonValid pool (hdr0.getD 0 0#64).toNat (tmF.getD (ttop.toNat + u) 0#64).toNat ∧
      CoefValid bnPoolF (hdrL.getD 7 0#64).toNat (tcF.getD (ttop.toNat + u) 0#64))
    (htopBnd : (hF.getD (64 + topIdx) 0#64).toNat + (hF.getD (128 + topIdx) 0#64).toNat ≤
      ttop.toNat + len)
    (htopId : hF.getD (192 + topIdx) 0#64 = 0#64 ∨ hF.getD (192 + topIdx) 0#64 = 1#64)
    (htopZero : ∀ {α : Type} [CommRing α] (ctx : Context α),
      (∀ s < (hdr0.getD 2 0#64).toNat, hdr0.getD (192 + s) 0#64 = 1#64 →
        intStkDen ctx hdr0 pool tm0 tc0 bnPool0 s = 0) →
      hF.getD (192 + topIdx) 0#64 = 1#64 → intStkDen ctx hF pool tmF tcF bnPoolF topIdx = 0) :
    IntStateWf unit hF pool tmF tcF bnPoolF ∧ IntIdealSound hF pool tmF tcF bnPoolF ∧
    IntExtends hdr0 pool tm0 tc0 bnPool0 hF pool tmF tcF bnPoolF := by
  have hwfF : IntStateWf unit hF pool tmF tcF bnPoolF := by
    refine ⟨hg0 ▸ hwf0.1, hg0 ▸ hwf0.2.1, hwf0.2.2.1,
      hg7 ▸ Nat.le_trans hwf0.2.2.2.1 hb1, hg7 ▸ hb2,
      hF1 ▸ hfit, hF2 ▸ Nat.le_trans hspOutLe hwf0.2.2.2.2.2.2.1,
      hg3 ▸ hwf0.2.2.2.2.2.2.2.1, hg4 ▸ hwf0.2.2.2.2.2.2.2.2.1,
      fun k hk => ?_, fun s hs => ?_, fun h hh => ?_, fun t ht => ?_⟩
    · rw [hF1] at hk; rw [hg0, hg7]; have htt_u := le_of_add_le_left hfit
      by_cases hkt : k < ttop.toNat
      · rw [list_getD_prefix 0#64 htmPref hkt (htm0L ▸ htt_u) (htmFL ▸ htt_u),
            list_getD_prefix 0#64 htcPref hkt (htc0L ▸ htt_u) (htcFL ▸ htt_u)]
        have h := hwf0.2.2.2.2.2.2.2.2.2.1 k (httEq ▸ hkt)
        exact ⟨h.1, (coefValid_prefix hbPref hb1 (hbpFL ▸ hb2) h.2).1⟩
      · have hkt_ge := Nat.not_lt.mp hkt
        have h := hvOut (k - ttop.toNat) (Nat.sub_lt_left_of_lt_add hkt_ge hk)
        rwa [Nat.add_sub_of_le hkt_ge] at h
    · rw [hF2] at hs; rw [hF1]
      by_cases hst : s < topIdx
      · have g := hgStk s hst; rw [g.1, g.2.1, g.2.2]
        have h := hwf0.2.2.2.2.2.2.2.2.2.2.1 s (Nat.lt_of_lt_of_le hs hspOutLe)
        exact ⟨Nat.le_trans (httEq.symm ▸ h.1) (Nat.le_add_right _ _), h.2⟩
      · rw [eq_of_lt_succ_not_lt (htopSucc.symm ▸ hs) hst]; exact ⟨htopBnd, htopId⟩
    · rw [hg3] at hh; have g := hgHyp h; rw [hF1, g.1, g.2]
      exact Nat.le_trans (httEq.symm ▸ hwf0.2.2.2.2.2.2.2.2.2.2.2.1 h hh) (Nat.le_add_right _ _)
    · rw [hg4] at ht; have g := hgStp t; rw [hF1, g.1, g.2]
      exact Nat.le_trans (httEq.symm ▸ hwf0.2.2.2.2.2.2.2.2.2.2.2.2 t ht) (Nat.le_add_right _ _)
  have hextF : IntExtends hdr0 pool tm0 tc0 bnPool0 hF pool tmF tcF bnPoolF :=
    ⟨hg0 ▸ Nat.le_refl _, by rw [hF1, httEq]; exact Nat.le_add_right _ _, hg7 ▸ hb1, rfl,
      httEq ▸ htmPref, httEq ▸ htcPref, hbPref, hg3, hg4 ▸ Nat.le_refl _,
      fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hidealF : IntIdealSound hF pool tmF tcF bnPoolF := by
    intro α _ ctx hhypsF
    have hb0 := hideal0 ctx fun h hh => by
      rw [← intExtends_hypDen hwf0 hpL hpL htm0L htmFL htc0L htcFL hbp0L hbpFL hextF hwfF hh ctx]
      exact hhypsF h (hg3.symm ▸ hh)
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hF2] at hs
      by_cases hst : s < topIdx
      · have g := hgStk s hst; rw [g.2.2] at hid
        have hs0 := Nat.lt_of_lt_of_le hs hspOutLe
        rw [intExtends_stkDen hwf0 hpL hpL htm0L htmFL htc0L htcFL hbp0L hbpFL hextF hwfF
          hs0 g.1 g.2.1 ctx]
        exact hb0.1 s hs0 hid
      · rw [eq_of_lt_succ_not_lt (htopSucc.symm ▸ hs) hst] at hid ⊢; exact htopZero ctx hb0.1 hid
    · rw [hg4] at ht
      rw [intExtends_stepDen hwf0 hpL hpL htm0L htmFL htc0L htcFL hbp0L hbpFL hextF hwfF ht ctx]
      exact hb0.2 t ht
  exact ⟨hwfF, hidealF, hextF⟩

private def intCopyNegSt (work unit neg_b : BitVec 64)
    (hdr0 pool tm0 tc0 tm1 tc1 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 : List (BitVec 64))
    (R : Mem 64 → Prop) (dst0 bbase0 blen0 : Nat) (j : BitVec 64)
    (hdrL tm2 tc2 bnPoolL bnOutL : List (BitVec 64)) (ml : Mem 64) : Prop :=
  (IntWorkMem work unit.toNat hdrL pool tm2 tc2 tmpM0 tmpC0 ix0 ix20
    bnPoolL bnA0 bnB0 bnOutL ⋆ R) ml ∧
  (∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
  (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
  (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
  bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
  tm2.take dst0 = tm1.take dst0 ∧ tc2.take dst0 = tc1.take dst0 ∧ j.toNat ≤ blen0 ∧
  (∀ u < j.toNat, MonValid pool (hdr0.getD 0 0#64).toNat (tm2.getD (dst0 + u) 0#64).toNat ∧
    CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tc2.getD (dst0 + u) 0#64)) ∧
  (∀ {α : Type} [CommRing α] (ctx : Context α),
    polyDenB ctx pool bnPoolL (polySlice tm2 tc2 dst0 j.toNat) =
      if neg_b ≠ 0#64 then - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase0 j.toNat)
      else polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase0 j.toNat))

private theorem intCopyNegSt_init {work unit neg_b : BitVec 64}
    {hdr0 pool tm0 tc0 tm1 tc1 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {dst0 bbase0 blen0 : Nat} {ml : Mem 64}
    (hwm : (IntWorkMem work unit.toNat hdr0 pool tm1 tc1 tmpM0 tmpC0 ix0 ix20
      bnPool0 bnA0 bnB0 bnOut0 ⋆ R) ml) (hbp2 : (hdr0.getD 7 0#64).toNat ≤ 4 * unit.toNat) :
    ∃ hdrL tm2 tc2 bnPoolL bnOutL, intCopyNegSt work unit neg_b hdr0 pool tm0 tc0 tm1 tc1
      tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 R dst0 bbase0 blen0 0#64
      hdrL tm2 tc2 bnPoolL bnOutL ml :=
  ⟨hdr0, tm1, tc1, bnPool0, bnOut0, hwm, fun _ _ => rfl, Nat.le_refl _, hbp2, rfl, rfl, rfl,
    Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _), fun ctx => by
      simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polyDenB]
      by_cases h : neg_b ≠ 0#64
      · rw [bv_ite_pos h, AddCommGroup.neg_zero]
      · rw [bv_ite_neg h]⟩

private theorem intCopyNegSt_step {work unit neg_b : BitVec 64}
    {hdr0 pool tm0 tc0 tm1 tc1 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {dst0 bbase0 blen0 : Nat}
    {hdrL hdr1 tm2 tc2 bnPoolL bnPool1 bnOutL bnOut1 : List (BitVec 64)}
    {j cNew : BitVec 64} {ml m2 : Mem 64}
    (hpL : pool.length = 3 * unit.toNat) (hmle : (hdr0.getD 0 0#64).toNat ≤ 3 * unit.toNat)
    (htm0L : tm0.length = unit.toNat) (htc0L : tc0.length = unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hbp1L : bnPool1.length = 4 * unit.toNat) (hjlt : j.toNat < blen0)
    (hbbjU : bbase0 + j.toNat < unit.toNat) (hdstU : dst0 + j.toNat < unit.toNat)
    (hj1 : (j + 1).toNat = j.toNat + 1)
    (hwm2 : (IntWorkMem work unit.toNat hdr1 pool
      (tm2.set (dst0 + j.toNat) (tm0.getD (bbase0 + j.toNat) 0#64))
      (tc2.set (dst0 + j.toNat) cNew) tmpM0 tmpC0 ix0 ix20 bnPool1 bnA0 bnB0 bnOut1 ⋆ R) m2)
    (h : intCopyNegSt work unit neg_b hdr0 pool tm0 tc0 tm1 tc1 tmpM0 tmpC0 ix0 ix20
      bnPool0 bnA0 bnB0 R dst0 bbase0 blen0 j hdrL tm2 tc2 bnPoolL bnOutL ml)
    (hhdr1Oth : ∀ u, u ≠ 7 → hdr1.getD u 0#64 = hdrL.getD u 0#64)
    (hb1_1 : (hdrL.getD 7 0#64).toNat ≤ (hdr1.getD 7 0#64).toNat)
    (hb1_2 : (hdr1.getD 7 0#64).toNat ≤ 4 * unit.toNat)
    (hb1Pref : bnPool1.take (hdrL.getD 7 0#64).toNat = bnPoolL.take (hdrL.getD 7 0#64).toNat)
    (hmSrcV : MonValid pool (hdr0.getD 0 0#64).toNat (tm0.getD (bbase0 + j.toNat) 0#64).toNat)
    (hcNewV : CoefValid bnPool1 (hdr1.getD 7 0#64).toNat cNew)
    (hcNewVal : coefVal bnPool1 cNew =
      if neg_b ≠ 0#64 then - coefVal bnPool0 (tc0.getD (bbase0 + j.toNat) 0#64)
      else coefVal bnPool0 (tc0.getD (bbase0 + j.toNat) 0#64)) :
    ∃ hdr' tm' tc' bp' bo', intCopyNegSt work unit neg_b hdr0 pool tm0 tc0 tm1 tc1 tmpM0 tmpC0
      ix0 ix20 bnPool0 bnA0 bnB0 R dst0 bbase0 blen0 (j + 1) hdr' tm' tc' bp' bo' m2 := by
  refine ⟨hdr1, _, _, bnPool1, bnOut1, hwm2, fun u hu => (hhdr1Oth u hu).trans (h.2.1 u hu),
    Nat.le_trans h.2.2.1 hb1_1, hb1_2, take_prefix_trans h.2.2.1 h.2.2.2.2.1 hb1Pref,
    by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact h.2.2.2.2.2.1,
    by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact h.2.2.2.2.2.2.1,
    hj1 ▸ hjlt, fun u hu => ?_, fun ctx => ?_⟩
  · rw [hj1] at hu
    by_cases huj : u < j.toNat
    · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left huj _)),
          bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left huj _))]
      have hv := h.2.2.2.2.2.2.2.2.1 u huj
      exact ⟨hv.1, (coefValid_prefix hb1Pref hb1_1 (hbp1L ▸ hb1_2) hv.2).1⟩
    · rw [eq_of_lt_succ_not_lt hu huj, bv64_getD_set_self _ _ _ (htm2L ▸ hdstU),
        bv64_getD_set_self _ _ _ (htc2L ▸ hdstU)]
      exact ⟨hmSrcV, hcNewV⟩
  · rw [hj1]
    have htm2L' : dst0 + (j.toNat + 1) ≤ tm2.length := htm2L ▸ nat_add_succ_le_of_lt hdstU
    have htc2L' : dst0 + (j.toNat + 1) ≤ tc2.length := htc2L ▸ nat_add_succ_le_of_lt hdstU
    have htv2 := int_polySlice_termsValid (htm2L ▸ Nat.le_of_lt hdstU)
      (htc2L ▸ Nat.le_of_lt hdstU) h.2.2.2.2.2.2.2.2.1
    have hs1 := polySlice_succ (tm2.set (dst0 + j.toNat) (tm0.getD (bbase0 + j.toNat) 0#64))
      (tc2.set (dst0 + j.toNat) cNew) dst0 j.toNat
      (by rw [List.length_set]; exact htm2L') (by rw [List.length_set]; exact htc2L')
    rw [List.getElem_set_self (by rw [List.length_set]; exact htm2L ▸ hdstU),
      List.getElem_set_self (by rw [List.length_set]; exact htc2L ▸ hdstU),
      polySlice_prefix (bv64_take_set_ge _ _ _ _ (Nat.le_refl _))
        (bv64_take_set_ge _ _ _ _ (Nat.le_refl _)) (Nat.le_refl _) (htm2L ▸ Nat.le_of_lt hdstU)
        (by rw [List.length_set]; exact htm2L ▸ Nat.le_of_lt hdstU) (htc2L ▸ Nat.le_of_lt hdstU)
        (by rw [List.length_set]; exact htc2L ▸ Nat.le_of_lt hdstU)] at hs1
    have hs0 := polySlice_succ tm0 tc0 bbase0 j.toNat
      (htm0L ▸ nat_add_succ_le_of_lt hbbjU) (htc0L ▸ nat_add_succ_le_of_lt hbbjU)
    rw [bv64_getElem_getD0 tm0 (htm0L ▸ hbbjU) rfl,
      bv64_getElem_getD0 tc0 (htc0L ▸ hbbjU) rfl] at hs0
    rw [hs1, hs0, polyDenB_append, polyDenB_append,
      (polyDenB_prefix ctx rfl (Nat.le_refl _) (hpL ▸ hmle) hb1Pref hb1_1
        (hbp1L ▸ hb1_2) htv2).2, h.2.2.2.2.2.2.2.2.2 ctx]
    simp only [polyDenB, AddCommMonoid.add_zero]; rw [hcNewVal]
    by_cases hneg : neg_b ≠ 0#64
    · rw [bv_ite_pos hneg, bv_ite_pos hneg, bv_ite_pos hneg, zsmul_neg_eq, AddCommGroup.neg_add]
    · rw [bv_ite_neg hneg, bv_ite_neg hneg, bv_ite_neg hneg]

/-! ## 3. `crp_int_op_neg_wp` -/

/-- `crp_int_op_neg` satisfies `intOpNegSpec`. -/
public theorem crp_int_op_neg_wp (Γ : Env) (hIntNeg : Γ.Has "crp_int_neg" intNegSpec) :
    ∀ xs m Q X, intOpNegSpec xs m Q X → Func.wp Γ crp_int_op_neg_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr0, pool, tm0, tc0, tmpM, tmpC, ix, ix2, bnPool0, bnA, bnB, bnOut0, R,
      hm, hwf0, hideal0, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr0 tm0 tc0 bnPool0 bnOut0 mem hm (fun h => absurd rfl h)
  have hsh := intWorkMem_split_hdr hm; rcases hsh.2.2.2.2.2.2.2 with ⟨Rhdr, hshR⟩
  have huLt64 : unit.toNat < 2 ^ 64 := int_lt_2p64 hsh.2.2.2.2.2.2.1 (Nat.le_refl _)
  have h1ne : (1#64 : BitVec 64) ≠ 0#64 := by decide
  dsimp only [Func.wp, crp_int_op_neg_body, op1, op2]
  refine wp_hdr_load_imm 2 (hsh.1 ▸ by decide) hshR.1 fun sp hspEq =>
    wp_jnz_ult (fun _ => hfail) fun hsp1 => ?_
  dsimp only [Arg.val] at hsp1; have hspLe := hspEq ▸ hwf0.2.2.2.2.2.2.1
  refine wp_hdr_load_slot 64 1 (by decide) (by decide) hsp1 hspLe hsh.1 hshR.1 fun abase habEq =>
    wp_hdr_load_slot 128 1 (by decide) (by decide) hsp1 hspLe hsh.1 hshR.1 fun alen halEq =>
    wp_hdr_load_imm 1 (hsh.1 ▸ by decide) hshR.1 fun ttop httEq =>
    wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail) fun hcFit => wp_ptrs ?_)
  dsimp only [Arg.val] at hcFit
  have hfitT := int_fit_sub_le (httEq ▸ hwf0.2.2.2.2.2.1) hcFit
  have hsp1Lt : sp.toNat - 1 < sp.toNat := Nat.sub_lt hsp1 Nat.zero_lt_one
  have hsp1m : sp.toNat - 1 < 64 := Nat.lt_of_lt_of_le hsp1Lt hspLe
  have habBnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
    rw [habEq, halEq, httEq]; exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 _ (hspEq ▸ hsp1Lt)).1
  refine wp_loop_vars1 (fun i => alen.toNat - i.toNat)
    (fun i ml => ∃ hdrL tmL tcL bnPoolL bnOutL, intCopyNegSt work unit 1#64 hdr0 pool tm0 tc0
      tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB R ttop.toNat abase.toNat alen.toNat i
      hdrL tmL tcL bnPoolL bnOutL ml)
    (fun J i ml ih hinv => ?_) (fun J hJ => hJ 0#64 mem (intCopyNegSt_init hm hwf0.2.2.2.2.1))
  dsimp only [Blocks.get_here]; refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
  · rcases hinv with ⟨hdrL, tmL, tcL, bnPoolL, bnOutL, h⟩; dsimp only [Arg.val] at hilt
    have hst := intWorkMem_split_tmc h.1; rcases hst.2.2.2.2 with ⟨Rtc, hstR⟩
    have habi_tt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habBnd
    have habiU := Nat.lt_of_lt_of_le habi_tt (le_of_add_le_left hfitT)
    have httiU := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) hfitT
    have habi64 := Nat.lt_trans habiU huLt64; have htti64 := Nat.lt_trans httiU huLt64
    have hcSrc := list_getD_prefix 0#64 h.2.2.2.2.2.2.1 habi_tt
      (hsh.2.2.2.1 ▸ le_of_add_le_left hfitT) (hst.2.1 ▸ le_of_add_le_left hfitT)
    have hmSrc := list_getD_prefix 0#64 h.2.2.2.2.2.1 habi_tt
      (hsh.2.2.1 ▸ le_of_add_le_left hfitT) (hst.1 ▸ le_of_add_le_left hfitT)
    have hcv0 := hwf0.2.2.2.2.2.2.2.2.2.1 _ (httEq ▸ habi_tt)
    have hcvP := coefValid_prefix h.2.2.2.2.1 h.2.2.1
      ((intWorkMem_split_hdr h.1).2.2.2.2.1 ▸ h.2.2.2.1) hcv0.2
    refine wp_load_add_eq habi64 (hst.2.1 ▸ habiU) hcSrc (sep2_2 hstR.1)
      (wp_call_int_neg hIntNeg h.1 (Nat.le_trans hwf0.2.2.2.1 h.2.2.1) h.2.2.2.1 hcvP.1
        (fun hdr1 bp1 bo1 m1 hm1 =>
          hQ 0#64 hdr1 tmL tcL bp1 bo1 m1 hm1 (fun h => absurd rfl h))
        fun nc hdr1 bp1 bo1 m1 Rtc1 hsep1 hre1 hbp1L h1O hb1_1 hb1_2 hb1P hncV hncVal => ?_)
    refine wp_copy_add habi64 htti64 (hst.1 ▸ habiU) (hst.1 ▸ httiU) hmSrc (sep2_1 hsep1)
      fun m2 hm2 => wp_add_mul_add ?_
    dsimp only [Arg.val]
    refine wp_store_array64 (addr_add_mul8 _ _ _ htti64) (hst.2.1 ▸ httiU)
      (sep2_2 (sep2_1_back hm2)) fun m3 hm3 => wp_step_add_i64 ?_
    have hi1 := Common.bv64_add1_toNat i (Nat.lt_of_le_of_lt
      (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) httiU)) huLt64)
    exact ih (i + 1) m3 (Nat.sub_lt_sub_left hilt (hi1 ▸ Nat.lt_succ_self _))
      (intCopyNegSt_step hsh.2.1 hwf0.2.1 hsh.2.2.1 hsh.2.2.2.1 hst.1 hst.2.1 hbp1L hilt habiU
        httiU hi1 (hre1 _ _ m3 (len_set hst.1) (len_set hst.2.1) (sep2_2_back hm3)) h h1O hb1_1
        hb1_2 hb1P hcv0.1 hncV (by rw [bv_ite_pos h1ne, ← hcvP.2]; exact hncVal))
  · dsimp only [Arg.val] at hige
    rcases hinv with ⟨hdrL, tmL, tcL, bnPoolL, bnOutL, h⟩
    replace h := BitVec.eq_of_toNat_eq (Nat.le_antisymm h.2.2.2.2.2.2.2.1 hige) ▸ h
    have hshL := intWorkMem_split_hdr h.1; rcases hshL.2.2.2.2.2.2.2 with ⟨RhdrL, hshLR⟩
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1)
      (hshL.1 ▸ by decide) hshLR.1 fun m1 hm1 =>
      wp_hdr_store_slot 64 1 (by decide) (by decide) hsp1 hspLe (len_set hshL.1) hm1
        fun m2 hm2 => wp_hdr_store_slot 128 1 (by decide) (by decide) hsp1 hspLe
          (len_set (len_set hshL.1)) hm2 fun mF hmF => ?_))
    have hwmF := hshLR.2 _ mF (len_set (len_set (len_set hshL.1))) hmF
    have hs := hdr_set3_neg_slots (hdr := hdr0) (hdrL := hdrL) (sp1 := sp.toNat - 1)
      (v1 := ttop + alen) (v2 := ttop) (v3 := alen) hshL.1 hsp1m h.2.1
    have h3_1 : ((((hdrL.set 1 (ttop + alen)).set (64 + (sp.toNat - 1)) ttop).set
        (128 + (sp.toNat - 1)) alen).getD 1 0#64).toNat = ttop.toNat + alen.toNat := by
      rw [hs.2.2.1, bv64_add_toNat _ _ (int_lt_2p64 hsh.2.2.2.2.2.2.1 hfitT)]
    have htopDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
        intStkDen ctx (((hdrL.set 1 (ttop + alen)).set (64 + (sp.toNat - 1)) ttop).set
          (128 + (sp.toNat - 1)) alen) pool tmL tcL bnPoolL (sp.toNat - 1) =
          - intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1) := by
      intro α _ ctx; dsimp only [intStkDen]
      have hc := h.2.2.2.2.2.2.2.2.2 ctx; rw [bv_ite_pos h1ne] at hc
      rw [hs.2.2.2.2.1, hs.2.2.2.2.2.1, hc, habEq, halEq]
    have hm' := int_wf_ext_ideal_top hsh.2.1 hsh.2.2.1 hshL.2.2.1 hsh.2.2.2.1 hshL.2.2.2.1
      hsh.2.2.2.2.1 hshL.2.2.2.2.1 hwf0 hideal0 httEq hfitT (Nat.sub_add_cancel hsp1)
      (Nat.le_of_eq (congrArg BitVec.toNat hspEq)) hs.1.1 hs.1.2.1 hs.1.2.2.1 hs.2.1 h3_1
      (congrArg BitVec.toNat (hs.2.2.2.1.trans hspEq.symm)) hs.1.2.2.2.1 hs.1.2.2.2.2
      hs.2.2.2.2.2.2.2 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.1 (by rw [hs.2.2.2.2.1, hs.2.2.2.2.2.1]; exact Nat.le_refl _)
      (hs.2.2.2.2.2.2.1 _ hsp1m ▸ (hwf0.2.2.2.2.2.2.2.2.2.2.1 _ (hspEq ▸ hsp1Lt)).2)
      (fun ctx hstk0 hid => by
        rw [htopDen ctx, hstk0 _ (hspEq ▸ hsp1Lt) (hs.2.2.2.2.2.2.1 _ hsp1m ▸ hid),
          AddCommGroup.neg_zero])
    exact hQ 1#64 _ tmL tcL bnPoolL bnOutL mF hwmF fun _ =>
      ⟨hspEq ▸ hsp1, hm'.1, hm'.2.1, hm'.2.2, hs.2.2.2.1, hs.1.2.2.1,
        hspEq ▸ hs.2.2.2.2.2.2.2, hspEq ▸ htopDen⟩

/-! ## 4. `crp_int_op_addsub_wp` -/

/-- `crp_int_op_addsub` satisfies `intOpAddSubSpec`. -/
public theorem crp_int_op_addsub_wp (Γ : Env)
    (hIntNeg : Γ.Has "crp_int_neg" intNegSpec)
    (hCombine : Γ.Has "crp_int_combine" intCombineSpec) :
    ∀ xs m Q X, intOpAddSubSpec xs m Q X → Func.wp Γ crp_int_op_addsub_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (neg_b : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr0, pool, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bnPool0, bnA0, bnB0, bnOut0,
      R, hm, hwf0, hideal0, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 mem hm
      (fun h => absurd rfl h)
  have hsh := intWorkMem_split_hdr hm; rcases hsh.2.2.2.2.2.2.2 with ⟨Rhdr, hshR⟩
  have hst0 := intWorkMem_split_tmc hm; rcases hst0.2.2.2.2 with ⟨Rtc0, hst0R⟩
  have huLt64 : unit.toNat < 2 ^ 64 := int_lt_2p64 hsh.2.2.2.2.2.2.1 (Nat.le_refl _)
  dsimp only [Func.wp, crp_int_op_addsub_body, op1, op2]
  refine wp_hdr_load_imm 2 (hsh.1 ▸ by decide) hshR.1 fun sp hspEq =>
    wp_jnz_ult (fun _ => hfail) fun hsp2 => ?_
  dsimp only [Arg.val] at hsp2
  have hsp1 : 1 ≤ sp.toNat := Nat.le_trans (by decide) hsp2
  have hspLe := hspEq ▸ hwf0.2.2.2.2.2.2.1
  have hspPos : 0 < sp.toNat := Nat.lt_of_lt_of_le (by decide) hsp2
  have hsp2Lt : sp.toNat - 2 < sp.toNat := Nat.sub_lt hspPos (by decide)
  have hsp1Lt : sp.toNat - 1 < sp.toNat := Nat.sub_lt hspPos Nat.zero_lt_one
  have hsp2Lt0 : sp.toNat - 2 < (hdr0.getD 2 0#64).toNat := by rw [← hspEq]; exact hsp2Lt
  have hsp1Lt0 : sp.toNat - 1 < (hdr0.getD 2 0#64).toNat := by rw [← hspEq]; exact hsp1Lt
  have hsp2m : sp.toNat - 2 < 64 := Nat.lt_of_lt_of_le hsp2Lt hspLe
  refine wp_hdr_load_slot 64 2 (by decide) (by decide) hsp2 hspLe hsh.1 hshR.1 fun abase habEq =>
    wp_hdr_load_slot 128 2 (by decide) (by decide) hsp2 hspLe hsh.1 hshR.1 fun alen halEq =>
    wp_hdr_load_slot 192 2 (by decide) (by decide) hsp2 hspLe hsh.1 hshR.1 fun aid haiEq =>
    wp_hdr_load_slot 64 1 (by decide) (by decide) hsp1 hspLe hsh.1 hshR.1 fun bbase hbbEq =>
    wp_hdr_load_slot 128 1 (by decide) (by decide) hsp1 hspLe hsh.1 hshR.1 fun blen hblEq =>
    wp_hdr_load_slot 192 1 (by decide) (by decide) hsp1 hspLe hsh.1 hshR.1 fun bid hbiEq =>
    wp_hdr_load_imm 1 (hsh.1 ▸ by decide) hshR.1 fun ttop httEq =>
    wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail) fun hcFitA =>
    wp_step_sub_i64 (wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail) fun hcFitB => wp_ptrs ?_)))
  dsimp only [Arg.val] at hcFitA hcFitB
  have hfitA := int_fit_sub_le (httEq ▸ hwf0.2.2.2.2.2.1) hcFitA
  have hfitAB := int_fit_sub2_le hfitA hcFitB
  have habBnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
    rw [habEq, halEq, httEq]; exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 _ hsp2Lt0).1
  have hbbBnd : bbase.toNat + blen.toNat ≤ ttop.toNat := by
    rw [hbbEq, hblEq, httEq]; exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 _ hsp1Lt0).1
  let invA (i : BitVec 64) (tm1 tc1 : List (BitVec 64)) (ml : Mem 64) : Prop :=
    tm1.length = unit.toNat ∧ tc1.length = unit.toNat ∧
    (array64 (intPtrTmon work unit) tm1 ⋆ array64 (intPtrTcoef work unit) tc1 ⋆ Rtc0) ml ∧
    i.toNat ≤ alen.toNat ∧ tm1.take ttop.toNat = tm0.take ttop.toNat ∧
    tc1.take ttop.toNat = tc0.take ttop.toNat ∧
    ∀ u < i.toNat, tm1.getD (ttop.toNat + u) 0#64 = tm0.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tc0.getD (abase.toNat + u) 0#64
  refine wp_loop_vars1 (fun i => alen.toNat - i.toNat) (fun i ml => ∃ tm1 tc1, invA i tm1 tc1 ml)
    (fun J i ml ih hinv => ?_) (fun J hJ => hJ 0#64 mem ⟨tm0, tc0, hsh.2.2.1, hsh.2.2.2.1, hst0R.1,
      Nat.zero_le _, rfl, rfl, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩)
  dsimp only [Blocks.get_here]; refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
  · rcases hinv with ⟨tm1, tc1, h⟩; dsimp only [Arg.val] at hilt
    have habi_tt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habBnd
    have habiU := Nat.lt_of_lt_of_le habi_tt (le_of_add_le_left hfitA)
    have httiU := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) hfitA
    have habi64 := Nat.lt_trans habiU huLt64; have htti64 := Nat.lt_trans httiU huLt64
    have hmSrc := list_getD_prefix 0#64 h.2.2.2.2.1 habi_tt
      (hsh.2.2.1 ▸ le_of_add_le_left hfitA) (h.1 ▸ le_of_add_le_left hfitA)
    have hcSrc := list_getD_prefix 0#64 h.2.2.2.2.2.1 habi_tt
      (hsh.2.2.2.1 ▸ le_of_add_le_left hfitA) (h.2.1 ▸ le_of_add_le_left hfitA)
    refine wp_copy_add habi64 htti64 (h.1 ▸ habiU) (h.1 ▸ httiU) hmSrc (sep2_1 h.2.2.1)
      fun m1 hm1 => wp_copy_add habi64 htti64 (h.2.1 ▸ habiU) (h.2.1 ▸ httiU) hcSrc
        (sep2_2 (sep2_1_back hm1)) fun m2 hm2 => wp_step_add_i64 ?_
    have hi1 := Common.bv64_add1_toNat i (Nat.lt_of_le_of_lt
      (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) httiU)) huLt64)
    refine ih (i + 1) m2 (Nat.sub_lt_sub_left hilt (hi1 ▸ Nat.lt_succ_self _))
      ⟨_, _, len_set h.1, len_set h.2.1, sep2_2_back hm2, hi1 ▸ hilt,
        by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact h.2.2.2.2.1,
        by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact h.2.2.2.2.2.1,
        fun u hu => ?_⟩
    rw [hi1] at hu
    by_cases hui : u < i.toNat
    · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left hui _)),
          bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left hui _))]
      exact h.2.2.2.2.2.2 u hui
    · rw [eq_of_lt_succ_not_lt hu hui, bv64_getD_set_self _ _ _ (h.1 ▸ httiU),
        bv64_getD_set_self _ _ _ (h.2.1 ▸ httiU)]; exact ⟨rfl, rfl⟩
  · dsimp only [Arg.val] at hige; rcases hinv with ⟨tm1, tc1, hA⟩
    replace hA := BitVec.eq_of_toNat_eq (Nat.le_antisymm hA.2.2.2.1 hige) ▸ hA
    have hwm1 := hst0R.2 tm1 tc1 ml hA.1 hA.2.1 hA.2.2.1
    have hpsA := polySlice_eq_of_getD (hA.1 ▸ hfitA) (hA.2.1 ▸ hfitA)
      (hsh.2.2.1 ▸ Nat.le_trans habBnd (le_of_add_le_left hfitA))
      (hsh.2.2.2.1 ▸ Nat.le_trans habBnd (le_of_add_le_left hfitA))
      (fun u hu => (hA.2.2.2.2.2.2 u hu).1) (fun u hu => (hA.2.2.2.2.2.2 u hu).2)
    let dst0 := ttop.toNat + alen.toNat
    refine wp_loop_vars1 (fun j => blen.toNat - j.toNat)
      (fun j ml2 => ∃ hdrL tm2 tc2 bnPoolL bnOutL, intCopyNegSt work unit neg_b hdr0 pool tm0 tc0
        tm1 tc1 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 R dst0 bbase.toNat blen.toNat j
        hdrL tm2 tc2 bnPoolL bnOutL ml2)
      (fun J j ml2 ih2 hinv2 => ?_)
      (fun J hJ2 => hJ2 0#64 ml (intCopyNegSt_init hwm1 hwf0.2.2.2.2.1))
    dsimp only [Blocks.get_here]; refine wp_jnz_ult (fun hjlt => ?_) fun hjge => ?_
    · rcases hinv2 with ⟨hdrL, tm2, tc2, bnPoolL, bnOutL, h⟩; dsimp only [Arg.val] at hjlt
      have hst2 := intWorkMem_split_tmc h.1; rcases hst2.2.2.2.2 with ⟨Rtc2, hst2R⟩
      have hbpLL := (intWorkMem_split_hdr h.1).2.2.2.2.1
      have hbbj_tt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hbbBnd
      have hbbjU := Nat.lt_of_lt_of_le hbbj_tt (le_of_add_le_left hfitA)
      have hdstU := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hfitAB
      have hbbj64 := Nat.lt_trans hbbjU huLt64; have hdst64 := Nat.lt_trans hdstU huLt64
      have hmSrc := list_getD_prefix 0#64
        (take_prefix_trans (Nat.le_add_right _ _) hA.2.2.2.2.1 h.2.2.2.2.2.1)
        hbbj_tt (hsh.2.2.1 ▸ le_of_add_le_left hfitA) (hst2.1 ▸ le_of_add_le_left hfitA)
      have hcSrc := list_getD_prefix 0#64
        (take_prefix_trans (Nat.le_add_right _ _) hA.2.2.2.2.2.1 h.2.2.2.2.2.2.1)
        hbbj_tt (hsh.2.2.2.1 ▸ le_of_add_le_left hfitA) (hst2.2.1 ▸ le_of_add_le_left hfitA)
      have hcv0 := hwf0.2.2.2.2.2.2.2.2.2.1 _ (httEq ▸ hbbj_tt)
      have hcvP := coefValid_prefix h.2.2.2.2.1 h.2.2.1 (hbpLL ▸ h.2.2.2.1) hcv0.2
      have hj1 := Common.bv64_add1_toNat j (Nat.lt_of_le_of_lt
        (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hdstU)) huLt64)
      refine wp_add2_mul_add (wp_add_mul_add ?_); dsimp only [Arg.val]
      refine wp_load_array64 (addr_add_mul8 _ _ _ hbbj64) (hst2.1 ▸ hbbjU) (sep2_1 hst2R.1) ?_
      refine wp_store_array64 (addr_add2_mul8 _ _ _ _ hdst64) (hst2.1 ▸ hdstU) (sep2_1 hst2R.1)
        fun mS1 hmS1 => ?_
      dsimp only [Arg.val] at hmS1
      rw [bv64_getElem_getD0 tm2 (hst2.1 ▸ hbbjU) rfl, hmSrc] at hmS1
      refine wp_load_add_eq hbbj64 (hst2.2.1 ▸ hbbjU) hcSrc (sep2_2 (sep2_1_back hmS1))
        (wp_jnz_ne (fun hnegNe => ?_) fun hneg0 => ?_)
      · dsimp only [Arg.val] at hnegNe
        refine wp_call_int_neg hIntNeg
          (hst2R.2 _ tc2 mS1 (len_set hst2.1) hst2.2.1 (sep2_1_back hmS1))
          (Nat.le_trans hwf0.2.2.2.1 h.2.2.1) h.2.2.2.1 hcvP.1
          (fun hdr1 bp1 bo1 m1 hm1 => hQ 0#64 hdr1 _ tc2 tmpM0 tmpC0 ix0 ix20 bp1 bnA0 bnB0 bo1
            m1 hm1 (fun h => absurd rfl h))
          fun nc hdr1 bp1 bo1 m1 Rtc3 hsep3 hre3 hbp1L h1O hb1_1 hb1_2 hb1P hncV hncVal =>
          wp_add2_mul_add ?_
        dsimp only [Arg.val]
        refine wp_store_array64 (addr_add2_mul8 _ _ _ _ hdst64) (hst2.2.1 ▸ hdstU) (sep2_2 hsep3)
          fun m2 hm2 => wp_step_add_i64 (ih2 (j + 1) m2
            (Nat.sub_lt_sub_left hjlt (hj1 ▸ Nat.lt_succ_self _))
            (intCopyNegSt_step hsh.2.1 hwf0.2.1 hsh.2.2.1 hsh.2.2.2.1 hst2.1 hst2.2.1 hbp1L hjlt
              hbbjU hdstU hj1 (hre3 _ _ m2 (len_set hst2.1) (len_set hst2.2.1) (sep2_2_back hm2))
              h h1O hb1_1 hb1_2 hb1P hcv0.1 hncV
              (by dsimp only [Arg.val]
                  rw [bv_ite_pos (show neg_b ≠ 0#64 from hnegNe), ← hcvP.2]; exact hncVal)))
      · dsimp only [Arg.val] at hneg0; refine wp_add2_mul_add ?_; dsimp only [Arg.val]
        exact wp_store_array64 (addr_add2_mul8 _ _ _ _ hdst64) (hst2.2.1 ▸ hdstU)
          (sep2_2 (sep2_1_back hmS1)) fun m2 hm2 => wp_step_add_i64 (ih2 (j + 1) m2
            (Nat.sub_lt_sub_left hjlt (hj1 ▸ Nat.lt_succ_self _))
            (intCopyNegSt_step hsh.2.1 hwf0.2.1 hsh.2.2.1 hsh.2.2.2.1 hst2.1 hst2.2.1 hbpLL hjlt
              hbbjU hdstU hj1 (hst2R.2 _ _ m2 (len_set hst2.1) (len_set hst2.2.1) (sep2_2_back hm2))
              h (fun _ _ => rfl) (Nat.le_refl _) h.2.2.2.1 rfl hcv0.1 hcvP.1
              (by dsimp only [Arg.val]
                  rw [bv_ite_neg (fun hn => hn (show neg_b = 0#64 from hneg0))]; exact hcvP.2)))
    · dsimp only [Arg.val] at hjge
      rcases hinv2 with ⟨hdrL, tm2, tc2, bnPoolL, bnOutL, hB⟩
      replace hB := BitVec.eq_of_toNat_eq (Nat.le_antisymm hB.2.2.2.2.2.2.2.1 hjge) ▸ hB
      have hshL := intWorkMem_split_hdr hB.1
      have habSum : (alen + blen).toNat = alen.toNat + blen.toNat :=
        bv64_add_toNat _ _ (int_lt_2p64 hsh.2.2.2.2.2.2.1 (Nat.le_trans (Nat.le_add_left _ _)
          (Nat.add_assoc _ _ _ ▸ hfitAB)))
      refine wp_step_add_i64 (call_step_vs hCombine (work, unit, ttop, alen + blen, ())
        ⟨hdrL, pool, tm2, tc2, tmpM0, tmpC0, ix0, ix20, bnPoolL, bnA0, bnB0, bnOutL,
          (hdr0.getD 0 0#64).toNat, R, hB.1, hsh.2.1 ▸ hwf0.2.1,
          Nat.le_trans hwf0.2.2.2.1 hB.2.2.1, hB.2.2.2.1,
          by rw [habSum, ← Nat.add_assoc]; exact hfitAB, fun u hu => by
            rw [habSum] at hu
            by_cases hua : u < alen.toNat
            · rw [list_getD_prefix 0#64 hB.2.2.2.2.2.1 (Nat.add_lt_add_left hua _)
                  (hA.1 ▸ hfitA) (hshL.2.2.1 ▸ hfitA),
                list_getD_prefix 0#64 hB.2.2.2.2.2.2.1 (Nat.add_lt_add_left hua _)
                  (hA.2.1 ▸ hfitA) (hshL.2.2.2.1 ▸ hfitA),
                (hA.2.2.2.2.2.2 u hua).1, (hA.2.2.2.2.2.2 u hua).2]
              have hv := hwf0.2.2.2.2.2.2.2.2.2.1 _
                (httEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hua _) habBnd)
              exact ⟨hv.1, (coefValid_prefix hB.2.2.2.2.1 hB.2.2.1
                (hshL.2.2.2.2.1 ▸ hB.2.2.2.1) hv.2).1⟩
            · have huaGe := Nat.not_lt.mp hua
              have hv := hB.2.2.2.2.2.2.2.2.1 (u - alen.toNat) (Nat.sub_lt_left_of_lt_add huaGe hu)
              rwa [Nat.add_assoc, Nat.add_sub_of_le huaGe] at hv,
          fun kp1 hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC mC hmC
            hhdrCOth hbC1 hbC2 hbCPref htmCPref htcCPref hcombP => ?_⟩)
      refine wp_jnz_eq (fun _ => hQ 0#64 hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC
        bnOutC mC hmC (fun h => absurd rfl h)) fun hkp1Nz => ?_
      dsimp only [Arg.val] at hkp1Nz; have hcp := hcombP hkp1Nz
      have hshC := intWorkMem_split_hdr hmC; rcases hshC.2.2.2.2.2.2.2 with ⟨RhdrC, hshCR⟩
      refine wp_step_sub_i64 (wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1)
        (hshC.1 ▸ by decide) hshCR.1 fun m1 hm1 =>
        wp_mul_add (wp_step_sub_i64 (wp_store_array64 (addr_mul8_imm work 2)
          (len_set hshC.1 ▸ by decide) hm1 fun m2 hm2 =>
          wp_hdr_store_slot 64 2 (by decide) (by decide) hsp2 hspLe (len_set (len_set hshC.1)) hm2
            fun m3 hm3 => wp_hdr_store_slot 128 2 (by decide) (by decide) hsp2 hspLe
              (len_set (len_set (len_set hshC.1))) hm3 fun m4 hm4 =>
              wp_add_sub_mul_add (wp_step_and_i64 (wp_store_array64
                (addr_slot_sub work 192 2 sp (by decide) (by decide) hsp2 hspLe)
                (set_lt (set_lt (set_lt (set_lt
                  (hshC.1 ▸ Nat.lt_trans (Nat.add_lt_add_left hsp2m 192) (by decide)))))) hm4
                fun mF hmF => ?_)))))))
      have hwmF := hshCR.2 _ mF (len_set (len_set (len_set (len_set (len_set hshC.1))))) hmF
      let k := kp1 - 1#64
      have hkEq : k.toNat = kp1.toNat - 1 := bv64_sub_ofNat_toNat kp1 1 hcp.1
      have hkLe : k.toNat ≤ alen.toNat + blen.toNat := by rw [hkEq, ← habSum]; exact hcp.2.1
      have hfitK : ttop.toNat + k.toNat ≤ unit.toNat :=
        Nat.le_trans (Nat.add_le_add_left hkLe _) (Nat.add_assoc _ _ _ ▸ hfitAB)
      have hband := bv64_band_ideal_eq1 (haiEq ▸ (hwf0.2.2.2.2.2.2.2.2.2.2.1 _ hsp2Lt0).2)
        (hbiEq ▸ (hwf0.2.2.2.2.2.2.2.2.2.2.1 _ hsp1Lt0).2)
      have hs := hdr_set5_addsub_slots (hdr := hdr0) (hdr' := hdrC) (sp2 := sp.toNat - 2)
        (v1 := ttop + k) (v2 := sp - 1#64) (v3 := ttop) (v4 := k) (v5 := aid &&& bid) hshC.1 hsp2m
        (fun u h7 h8 h9 h14 h15 => (hhdrCOth u h7 h8 h9 h14 h15).trans (hB.2.1 u h7))
      let h5 := ((((hdrC.set 1 (ttop + k)).set 2 (sp - 1#64)).set (64 + (sp.toNat - 2)) ttop).set
        (128 + (sp.toNat - 2)) k).set (192 + (sp.toNat - 2)) (aid &&& bid)
      have h5_1 : (h5.getD 1 0#64).toNat = ttop.toNat + k.toNat := by
        rw [hs.2.2.1, bv64_add_toNat _ _ (int_lt_2p64 hsh.2.2.2.2.2.2.1 hfitK)]
      have h5_2 : (h5.getD 2 0#64).toNat = sp.toNat - 1 := by
        rw [hs.2.2.2.1]; exact bv64_sub_ofNat_toNat sp 1 hsp1
      have htopDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
          intStkDen ctx h5 pool tmon' tcoef' bnPoolC (sp.toNat - 2) =
            if neg_b ≠ 0#64 then
              intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 2) -
                intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1)
            else
              intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 2) +
                intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1) := by
        intro α _ ctx; dsimp only [intStkDen]
        rw [hs.2.2.2.2.1, hs.2.2.2.2.2.1, hkEq, hcp.2.2.2 ctx, habSum,
          polySlice_split tm2 tc2 ttop.toNat alen.toNat blen.toNat
            (hshL.2.2.1 ▸ hfitAB) (hshL.2.2.2.1 ▸ hfitAB), polyDenB_append]
        have hpsA2 : polySlice tm2 tc2 ttop.toNat alen.toNat =
            polySlice tm0 tc0 abase.toNat alen.toNat := by
          rw [polySlice_prefix hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.1 (Nat.le_refl _)
            (hA.1 ▸ hfitA) (hshL.2.2.1 ▸ hfitA) (hA.2.1 ▸ hfitA) (hshL.2.2.2.1 ▸ hfitA), hpsA]
        have hvA := int_polySlice_termsValid
          (hsh.2.2.1 ▸ Nat.le_trans habBnd (le_of_add_le_left hfitA))
          (hsh.2.2.2.1 ▸ Nat.le_trans habBnd (le_of_add_le_left hfitA))
          (fun u hu => hwf0.2.2.2.2.2.2.2.2.2.1 _
            (httEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu _) habBnd))
        rw [hpsA2, (polyDenB_prefix ctx rfl (Nat.le_refl _) (hsh.2.1 ▸ hwf0.2.1) hB.2.2.2.2.1
          hB.2.2.1 (hshL.2.2.2.2.1 ▸ hB.2.2.2.1) hvA).2, hB.2.2.2.2.2.2.2.2.2 ctx,
          habEq, halEq, hbbEq, hblEq]
        by_cases hneg : neg_b ≠ 0#64
        · rw [bv_ite_pos hneg, bv_ite_pos hneg, AddCommGroup.sub_eq_add_neg]
        · rw [bv_ite_neg hneg, bv_ite_neg hneg]
      have hm' := int_wf_ext_ideal_top hsh.2.1 hsh.2.2.1 hshC.2.2.1 hsh.2.2.2.1 hshC.2.2.2.1
        hsh.2.2.2.2.1 hshC.2.2.2.2.1 hwf0 hideal0 httEq hfitK
        (by rw [show sp.toNat - 2 = sp.toNat - 1 - 1 from (Nat.sub_sub _ 1 1).symm,
          Nat.sub_add_cancel (Nat.le_sub_of_add_le hsp2)])
        (hspEq ▸ Nat.sub_le _ _) hs.1.1 hs.1.2.1 hs.1.2.2.1 hs.2.1 h5_1 h5_2
        hs.1.2.2.2.1 hs.1.2.2.2.2 hs.2.2.2.2.2.2.2 (Nat.le_trans hB.2.2.1 hbC1) hbC2
        (take_prefix_trans hB.2.2.1 hB.2.2.2.2.1 hbCPref)
        (htmCPref.trans (take_prefix_trans (Nat.le_add_right _ _) hA.2.2.2.2.1 hB.2.2.2.2.2.1))
        (htcCPref.trans (take_prefix_trans (Nat.le_add_right _ _) hA.2.2.2.2.2.1 hB.2.2.2.2.2.2.1))
        (fun u hu => hcp.2.2.1 u (hkEq ▸ hu))
        (by rw [hs.2.2.2.2.1, hs.2.2.2.2.2.1]; exact Nat.le_refl _)
        (by rw [hs.2.2.2.2.2.2.1]; exact hband.1)
        (fun ctx hstk0 hid => by
          rw [hs.2.2.2.2.2.2.1] at hid; have hab := hband.2.mp hid
          rw [htopDen ctx, hstk0 _ hsp2Lt0 (haiEq.symm ▸ hab.1),
            hstk0 _ hsp1Lt0 (hbiEq.symm ▸ hab.2)]
          by_cases hneg : neg_b ≠ 0#64
          · rw [bv_ite_pos hneg, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero,
              AddCommMonoid.add_zero]
          · rw [bv_ite_neg hneg, AddCommMonoid.add_zero])
      exact hQ 1#64 _ tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC mF hwmF fun _ =>
        ⟨hspEq ▸ hsp2, hm'.1, hm'.2.1, hm'.2.2, hspEq ▸ h5_2, hs.1.2.2.1,
          hspEq ▸ hs.2.2.2.2.2.2.2, hspEq ▸ htopDen⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
