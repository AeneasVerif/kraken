/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCombineProofs
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# `GrindCheckers.CommRing.IntOpsProofs`: Profile B Neg / AddSub WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_int_op_neg_wp`, `crp_int_op_addsub_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext

/-! ## 1. Arithmetic, Opaque Step, & Separation Helpers -/

private theorem int_idx_lt {x n u len i : Nat}
    (hx : x + n ≤ u) (hi : i < n) (hl : len = u) : x + i < len :=
  hl ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi x) hx

private theorem int_le_of_add_le {a b u : Nat} (h : a + b ≤ u) : a ≤ u :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem int_eq_len_le {a b u : Nat} (h : a ≤ u) (he : b = u) : a ≤ b := he ▸ h

private theorem int_lt_pow58 {u k : Nat}
    (hu : 2048 + 16 * u < 2 ^ 58) (hk : k ≤ u) : k < 2 ^ 59 := by omega

private theorem int_lt_2p64 {u k : Nat}
    (hu : 2048 + 16 * u < 2 ^ 58) (hk : k ≤ u) : k < 2 ^ 64 :=
  Nat.lt_trans (int_lt_pow58 hu hk) (by decide)

private theorem int_eq_of_lt_succ_not_lt {u i : Nat}
    (hu : u < i + 1) (hn : ¬u < i) : u = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp hu) (Nat.not_lt.mp hn)

private theorem int_len_set {l : List (BitVec 64)} {i n : Nat} {v : BitVec 64}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem int_set_lt {l : List (BitVec 64)} {i k : Nat} {v : BitVec 64}
    (h : k < l.length) : k < (l.set i v).length := by
  rw [List.length_set]; exact h

private theorem int_fit_sub_le {unit ttop len : BitVec 64}
    (htt : ttop.toNat ≤ unit.toNat) (hc : len.toNat ≤ (unit - ttop).toNat) :
    ttop.toNat + len.toNat ≤ unit.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr htt)] at hc; omega

private theorem int_fit_sub2_le {unit ttop alen blen : BitVec 64}
    (hfitA : ttop.toNat + alen.toNat ≤ unit.toNat)
    (hc : blen.toNat ≤ (unit - ttop - alen).toNat) :
    ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat := by
  have h1 : (unit - ttop).toNat = unit.toNat - ttop.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (int_le_of_add_le hfitA))
  have h2 : (unit - ttop - alen).toNat = unit.toNat - ttop.toNat - alen.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; omega)), h1]
  rw [h2] at hc; omega

private theorem wp_step_add_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := by
  rw [wp_let_add_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_sub_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (a, b, ())) k) m := by
  rw [wp_let_sub_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_mul_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := by
  rw [wp_let_mul_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_and_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c.val + a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.add i64) (c, .var p.1, ())) k) m :=
  wp_step_mul_i64 (wp_step_add_i64 hk)

private theorem wp_add_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (d.val + (a.val + b.val) * c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c, ())) fun q =>
      .let_ (Op.mk (.add i64) (d, .var q.1, ())) k) m :=
  wp_step_add_i64 (wp_mul_add hk)

private theorem wp_add2_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d e : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (e.val + (a.val + b.val + c.val) * d.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var p1.1, c, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, d, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (e, .var p3.1, ())) k) m :=
  wp_step_add_i64 (wp_add_mul_add hk)

private theorem wp_add_sub_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d e : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (e.val + (a.val + b.val - c.val) * d.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var p1.1, c, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, d, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (e, .var p3.1, ())) k) m :=
  wp_step_add_i64 (wp_step_sub_i64 (wp_mul_add hk))

private theorem wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X t m) (he : a.val ≠ b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_eq_beq]
  exact ⟨fun h => ht (beq_iff_eq.mp h), fun h => he (beq_eq_false_iff_ne.mp h)⟩

private theorem wp_jnz_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val ≠ b.val → wp Γ Q X t m) (he : a.val = b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ne_bne]
  exact ⟨fun h => ht (bne_iff_ne.mp h), fun h => he (bne_eq_false_iff_eq.mp h)⟩

private theorem wp_jnz_ult {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat ≤ a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ult_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_ugt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat ≤ b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ugt_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

private theorem call_step {Γ : Env} {as bs rs : List Ty} {f : Sym} {S : Spec as bs}
    (hHas : Γ.Has f S) {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {hint : InlineHint} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hS : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k hint) m :=
  ⟨_, X, hHas _ _ _ _ hS, fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem addr_mul8_imm (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * 8 = p + BitVec.ofNat 64 (8 * i) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

private theorem addr_add_mul8 (p a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    p + (a + b) * 8 = p + BitVec.ofNat 64 (8 * (a.toNat + b.toNat)) :=
  Common.addr_mul8 p (a + b) _ (Common.bv64_add_toNat a b h)

private theorem addr_add2_mul8 (p a b c : BitVec 64)
    (h : a.toNat + b.toNat + c.toNat < 2 ^ 64) :
    p + (a + b + c) * 8 = p + BitVec.ofNat 64 (8 * (a.toNat + b.toNat + c.toNat)) := by
  have hab : (a + b).toNat = a.toNat + b.toNat :=
    Common.bv64_add_toNat a b (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
  have habc : (a + b + c).toNat = a.toNat + b.toNat + c.toNat := by
    rw [Common.bv64_add_toNat (a + b) c (hab ▸ h), hab]
  exact Common.addr_mul8 p _ _ habc

private theorem addr_stk_slot (p : BitVec 64) (c d : Nat) (sp : BitVec 64)
    (hd : d ≤ 2) (hc1 : d ≤ c) (hc : c ≤ 256) (hlo : d ≤ sp.toNat) (h64 : sp.toNat ≤ 64) :
    p + (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 d) * 8 =
      p + BitVec.ofNat 64 (8 * (c + (sp.toNat - d))) := by
  have hadd : (BitVec.ofNat 64 c + sp).toNat = c + sp.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hc h64) (by decide))]
  have hdNat : (BitVec.ofNat 64 d).toNat = d :=
    Common.toNat_ofNat_lt64 (Nat.lt_of_le_of_lt hd (by decide))
  have hsub : (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 d).toNat = c + (sp.toNat - d) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hadd, hdNat]; omega)), hadd, hdNat]
    have _ := hc1; have _ := hlo; omega
  exact Common.addr_mul8 p _ _ hsub

private theorem sep2_1 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (A ⋆ (B ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep2_1_back {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (A ⋆ B ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep2_2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ (A ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep2_2_back {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ R)) m) : (A ⋆ B ⋆ R) m := sep_cast h (by ac_rfl)

/-! ## 2. Pure Postcondition Lemmas -/

private theorem int_op_neg_post {unit : Nat}
    {hdr0 hdrL pool tm0 tc0 bnPool0 tmL tcL bnPoolL : List (BitVec 64)}
    {abase alen ttop : BitVec 64}
    (hhLL : hdrL.length = 2048) (hpL : pool.length = 3 * unit)
    (htm0L : tm0.length = unit) (htmLL : tmL.length = unit)
    (htc0L : tc0.length = unit) (htcLL : tcL.length = unit)
    (hbp0L : bnPool0.length = 4 * unit) (hbpLL : bnPoolL.length = 4 * unit)
    (hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hwf0 : IntStateWf unit hdr0 pool tm0 tc0 bnPool0)
    (hideal0 : IntIdealSound hdr0 pool tm0 tc0 bnPool0)
    (hsp1 : 1 ≤ (hdr0.getD 2 0#64).toNat)
    (habEq : abase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64)
    (halEq : alen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64)
    (httEq : ttop = hdr0.getD 1 0#64)
    (hfitT : ttop.toNat + alen.toNat ≤ unit)
    (hhdrOth : ∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64)
    (hb1 : (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat)
    (hb2 : (hdrL.getD 7 0#64).toNat ≤ 4 * unit)
    (hbPref : bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat)
    (htmPref : tmL.take ttop.toNat = tm0.take ttop.toNat)
    (htcPref : tcL.take ttop.toNat = tc0.take ttop.toNat)
    (hvLoop : ∀ u < alen.toNat,
      MonValid pool (hdr0.getD 0 0#64).toNat (tmL.getD (ttop.toNat + u) 0#64).toNat ∧
      CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tcL.getD (ttop.toNat + u) 0#64))
    (hdenLoop : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tmL tcL ttop.toNat alen.toNat) =
        - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat alen.toNat)) :
    let sp := hdr0.getD 2 0#64
    let h3 := ((hdrL.set 1 (ttop + alen)).set (64 + (sp.toNat - 1)) ttop).set
      (128 + (sp.toNat - 1)) alen
    IntStateWf unit h3 pool tmL tcL bnPoolL ∧
    IntIdealSound h3 pool tmL tcL bnPoolL ∧
    IntExtends hdr0 pool tm0 tc0 bnPool0 h3 pool tmL tcL bnPoolL ∧
    h3.getD 2 0#64 = hdr0.getD 2 0#64 ∧
    h3.getD 4 0#64 = hdr0.getD 4 0#64 ∧
    (∀ s < (hdr0.getD 2 0#64).toNat - 1,
      h3.getD (64 + s) 0#64 = hdr0.getD (64 + s) 0#64 ∧
      h3.getD (128 + s) 0#64 = hdr0.getD (128 + s) 0#64 ∧
      h3.getD (192 + s) 0#64 = hdr0.getD (192 + s) 0#64) ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx h3 pool tmL tcL bnPoolL ((hdr0.getD 2 0#64).toNat - 1) =
        - intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1)) := by
  intro sp h3
  have hspLe64 : sp.toNat ≤ 64 := hwf0.2.2.2.2.2.2.1
  have hsp1m : sp.toNat - 1 < 64 := Nat.lt_of_lt_of_le (Nat.sub_lt hsp1 Nat.zero_lt_one) hspLe64
  have hsp1_s : (sp.toNat - 1) + 1 = sp.toNat := Nat.sub_add_cancel hsp1
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, h3_7, h3_1raw, hg2, h3_64, h3_128, hg192, hgStk⟩ :=
    hdr_set3_neg_slots (hdr := hdr0) (hdrL := hdrL) (sp1 := sp.toNat - 1)
      (v1 := ttop + alen) (v2 := ttop) (v3 := alen) hhLL hsp1m hhdrOth
  have h3_1 : (h3.getD 1 0#64).toNat = ttop.toNat + alen.toNat := by
    rw [h3_1raw, bv64_add_toNat _ _ (int_lt_2p64 hu58 hfitT)]
  have hwfF : IntStateWf unit h3 pool tmL tcL bnPoolL := by
    have hm1 := hwf0.1; have hmle := hwf0.2.1; have hp0 := hwf0.2.2.1
    have hbp1 := hwf0.2.2.2.1; have hsp := hwf0.2.2.2.2.2.2.1
    have hnh := hwf0.2.2.2.2.2.2.2.1; have hns := hwf0.2.2.2.2.2.2.2.2.1
    have hmV := hwf0.2.2.2.2.2.2.2.2.2.1; have hstk := hwf0.2.2.2.2.2.2.2.2.2.2.1
    have hhyp := hwf0.2.2.2.2.2.2.2.2.2.2.2.1; have hstp := hwf0.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmle, hp0,
      by rw [h3_7]; exact Nat.le_trans hbp1 hb1, by rw [h3_7]; exact hb2,
      by rw [h3_1]; exact hfitT, by rw [hg2]; exact hsp, by rw [hg3]; exact hnh,
      by rw [hg4]; exact hns, fun k hk => ?_, fun s hs => ?_, fun h hh => ?_, fun t ht => ?_⟩
    · rw [h3_1] at hk; rw [hg0, h3_7]
      have htt_u := int_le_of_add_le hfitT
      by_cases hkt : k < ttop.toNat
      · rw [list_getD_prefix 0#64 htmPref hkt
            (int_eq_len_le htt_u htm0L) (int_eq_len_le htt_u htmLL),
          list_getD_prefix 0#64 htcPref hkt
            (int_eq_len_le htt_u htc0L) (int_eq_len_le htt_u htcLL)]
        have h := hmV k (by rw [← httEq]; exact hkt)
        exact ⟨h.1, (coefValid_prefix hbPref hb1 (int_eq_len_le hb2 hbpLL) h.2).1⟩
      · have hkt_ge : ttop.toNat ≤ k := Nat.not_lt.mp hkt
        have h := hvLoop (k - ttop.toNat) (Nat.sub_lt_left_of_lt_add hkt_ge hk)
        rwa [Nat.add_sub_of_le hkt_ge] at h
    · rw [hg2] at hs; rw [h3_1]
      by_cases hst : s < sp.toNat - 1
      · obtain ⟨a, b, c⟩ := hgStk s hst; rw [a, b, c]
        have h := hstk s hs
        exact ⟨Nat.le_trans (by rw [httEq]; exact h.1) (Nat.le_add_right _ _), h.2⟩
      · have hse : s = sp.toNat - 1 := int_eq_of_lt_succ_not_lt (by rwa [hsp1_s]) hst
        subst hse; rw [h3_64, h3_128, hg192 _ hsp1m]
        exact ⟨Nat.le_refl _, (hstk (sp.toNat - 1) (Nat.sub_lt hsp1 Nat.zero_lt_one)).2⟩
    · rw [hg3] at hh; obtain ⟨a, b⟩ := hgHyp h; rw [h3_1, a, b]
      have h := hhyp h hh; rw [← httEq] at h; exact Nat.le_trans h (Nat.le_add_right _ _)
    · rw [hg4] at ht; obtain ⟨a, b⟩ := hgStp t; rw [h3_1, a, b]
      have h := hstp t ht; rw [← httEq] at h; exact Nat.le_trans h (Nat.le_add_right _ _)
  have hextF : IntExtends hdr0 pool tm0 tc0 bnPool0 h3 pool tmL tcL bnPoolL :=
    ⟨by rw [hg0]; exact Nat.le_refl _, by rw [h3_1, httEq]; exact Nat.le_add_right _ _,
      by rw [h3_7]; exact hb1, rfl,
      by rw [← httEq]; exact htmPref, by rw [← httEq]; exact htcPref, hbPref,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hidealF : IntIdealSound h3 pool tmL tcL bnPoolL := by
    intro α _ ctx hhypsF
    have hhyps0 : ∀ h < (hdr0.getD 3 0#64).toNat,
        intHypDen ctx hdr0 pool tm0 tc0 bnPool0 h = 0 := fun h hh => by
      rw [← intExtends_hypDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF hh ctx]
      exact hhypsF h (by rw [hg3]; exact hh)
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2] at hs; rw [hg192 s (Nat.lt_of_lt_of_le hs hspLe64)] at hid
      by_cases hst : s < sp.toNat - 1
      · obtain ⟨a, b, _⟩ := hgStk s hst
        rw [intExtends_stkDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF hs
          a b ctx]
        exact (hideal0 ctx hhyps0).1 s hs hid
      · have hse : s = sp.toNat - 1 := int_eq_of_lt_succ_not_lt (by rwa [hsp1_s]) hst
        subst hse
        have hz0 := (hideal0 ctx hhyps0).1 (sp.toNat - 1) (Nat.sub_lt hsp1 Nat.zero_lt_one) hid
        unfold intStkDen; rw [h3_64, h3_128, hdenLoop ctx, habEq, halEq]
        change - intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1) = 0
        rw [hz0, AddCommGroup.neg_zero]
    · rw [hg4] at ht
      rw [intExtends_stepDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF ht ctx]
      exact (hideal0 ctx hhyps0).2 t ht
  exact ⟨hwfF, hidealF, hextF, hg2, hg4, hgStk,
    fun ctx => by unfold intStkDen; rw [h3_64, h3_128, hdenLoop ctx, habEq, halEq]⟩

private theorem int_neg_step_den
    {pool tm0 tc0 bnPool0 tmL tcL bnPoolL bnPool1 : List (BitVec 64)}
    {mtop btopL btop1 ttop abase i : Nat} {nc : BitVec 64}
    (hmtop : mtop ≤ pool.length)
    (htm0L : abase + (i + 1) ≤ tm0.length) (htc0L : abase + (i + 1) ≤ tc0.length)
    (htmLL : ttop + (i + 1) ≤ tmL.length) (htcLL : ttop + (i + 1) ≤ tcL.length)
    (hb1Pref : bnPool1.take btopL = bnPoolL.take btopL) (hbLe : btopL ≤ btop1)
    (hbp1L : btop1 ≤ bnPool1.length)
    (hvL : ∀ u < i, MonValid pool mtop (tmL.getD (ttop + u) 0#64).toNat ∧
      CoefValid bnPoolL btopL (tcL.getD (ttop + u) 0#64))
    (hdenL : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tmL tcL ttop i) =
        - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase i))
    (hncVal : coefVal bnPool1 nc = - coefVal bnPool0 (tc0.getD (abase + i) 0#64)) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPool1
          (polySlice (tmL.set (ttop + i) (tm0.getD (abase + i) 0#64))
            (tcL.set (ttop + i) nc) ttop (i + 1)) =
        - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase (i + 1)) := by
  intro α _ ctx
  have hps1 : polySlice (tmL.set (ttop + i) (tm0.getD (abase + i) 0#64))
      (tcL.set (ttop + i) nc) ttop (i + 1) =
      polySlice tmL tcL ttop i ++ [(tm0.getD (abase + i) 0#64, nc)] := by
    have hs := polySlice_succ (tmL.set (ttop + i) (tm0.getD (abase + i) 0#64))
      (tcL.set (ttop + i) nc) ttop i
      (by rw [List.length_set]; omega) (by rw [List.length_set]; omega)
    rw [List.getElem_set_self (by rw [List.length_set]; omega),
      List.getElem_set_self (by rw [List.length_set]; omega)] at hs
    rw [hs, polySlice_prefix (bv64_take_set_ge tmL (ttop + i) _ _ (Nat.le_refl _))
      (bv64_take_set_ge tcL (ttop + i) _ _ (Nat.le_refl _)) (Nat.le_refl _)
      (by omega) (by rw [List.length_set]; omega) (by omega) (by rw [List.length_set]; omega)]
  have hps0 : polySlice tm0 tc0 abase (i + 1) =
      polySlice tm0 tc0 abase i ++
        [(tm0.getD (abase + i) 0#64, tc0.getD (abase + i) 0#64)] := by
    have hs := polySlice_succ tm0 tc0 abase i (by omega) (by omega)
    rwa [bv64_getElem_getD0 tm0 (by omega) rfl, bv64_getElem_getD0 tc0 (by omega) rfl] at hs
  have htvL : TermsValidB pool mtop bnPoolL btopL (polySlice tmL tcL ttop i) := by
    intro t ht; rw [List.mem_iff_getElem] at ht; rcases ht with ⟨u, hu, rfl⟩
    have hlen := polySlice_length tmL tcL ttop i (by omega) (by omega)
    rw [polySlice_getElem tmL tcL ttop i u (by omega) (by omega) (by omega),
      bv64_getElem_getD0 tmL (by omega) rfl, bv64_getElem_getD0 tcL (by omega) rfl]
    exact hvL u (by omega)
  rw [hps1, hps0, polyDenB_append, polyDenB_append,
    (polyDenB_prefix ctx rfl (Nat.le_refl _) hmtop hb1Pref hbLe hbp1L htvL).2, hdenL ctx]
  simp only [polyDenB, AddCommMonoid.add_zero]
  rw [hncVal, zsmul_neg_eq, AddCommGroup.neg_add]

/-! ## 3. `crp_int_op_neg_wp` -/

/-- `crp_int_op_neg` satisfies `intOpNegSpec`. -/
public theorem crp_int_op_neg_wp (Γ : Env) (hIntNeg : Γ.Has "crp_int_neg" intNegSpec) :
    ∀ xs m Q X, intOpNegSpec xs m Q X → Func.wp Γ crp_int_op_neg_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr0, pool, tm0, tc0, tmpM, tmpC, ix, ix2, bnPool0, bnA, bnB, bnOut0, R, hs⟩
  rcases hs with ⟨hm, hwf0, hideal0, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr0 tm0 tc0 bnPool0 bnOut0 mem hm (fun h => absurd rfl h)
  have hspH := intWorkMem_split_hdr hm
  have hh0L := hspH.1; have hpL := hspH.2.1; have htm0L := hspH.2.2.1
  have htc0L := hspH.2.2.2.1; have hbp0L := hspH.2.2.2.2.1; have hu58 := hspH.2.2.2.2.2.2.1
  rcases hspH.2.2.2.2.2.2.2 with ⟨Rhdr, hsepH, _⟩
  clear hspH
  have hh1 : 1 < hdr0.length := hh0L ▸ by decide
  have hh2 : 2 < hdr0.length := hh0L ▸ by decide
  have hspEq : hdr0[2]'hh2 = hdr0.getD 2 0#64 := bv64_getElem_getD0 hdr0 hh2 rfl
  have httEq : hdr0[1]'hh1 = hdr0.getD 1 0#64 := bv64_getElem_getD0 hdr0 hh1 rfl
  have hspLe : (hdr0[2]'hh2).toNat ≤ 64 := hspEq.symm ▸ hwf0.2.2.2.2.2.2.1
  have huLt64 : unit.toNat < 2 ^ 64 := int_lt_2p64 hu58 (Nat.le_refl _)
  unfold Func.wp crp_int_op_neg_body
  dsimp only [op1, op2]
  refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) hh2 hsepH ?_)
  refine wp_jnz_ult (fun _ => hfail) fun hsp1' => ?_
  dsimp only [Arg.val] at hsp1'
  have hsp1 : 1 ≤ (hdr0.getD 2 0#64).toNat := hspEq ▸ hsp1'
  have hsp1m : (hdr0[2]'hh2).toNat - 1 < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hsp1' Nat.zero_lt_one) hspLe
  have hhB : 64 + ((hdr0[2]'hh2).toNat - 1) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 64) (by decide)
  have hhLv : 128 + ((hdr0[2]'hh2).toNat - 1) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 128) (by decide)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_stk_slot work 64 1 _ (by decide) (by decide) (by decide) hsp1' hspLe) hhB hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_stk_slot work 128 1 _ (by decide) (by decide) (by decide) hsp1' hspLe) hhLv hsepH ?_)
  refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 hsepH ?_)
  refine wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail) fun hcFit => ?_)
  dsimp only [Arg.val] at hcFit
  clear hsepH
  have habEq : hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB =
      hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
    bv64_getElem_getD0 hdr0 hhB (by rw [hspEq])
  have halEq : hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhLv =
      hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
    bv64_getElem_getD0 hdr0 hhLv (by rw [hspEq])
  have hfitT : (hdr0[1]'hh1).toNat + (hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhLv).toNat ≤
      unit.toNat :=
    int_fit_sub_le (httEq.symm ▸ hwf0.2.2.2.2.2.1) hcFit
  have habBnd : (hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB).toNat +
      (hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhLv).toNat ≤ (hdr0[1]'hh1).toNat := by
    rw [habEq, halEq, httEq]
    exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 _ (Nat.sub_lt hsp1 Nat.zero_lt_one)).1
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_)))
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml =>
      ∃ (hdrL tmL tcL bnPoolL bnOutL : List (BitVec 64)),
        (IntWorkMem work unit.toNat hdrL pool tmL tcL tmpM tmpC ix ix2
          bnPoolL bnA bnB bnOutL ⋆ R) ml ∧
        (∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
        (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
        (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
        bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
        tmL.take (hdr0[1]'hh1).toNat = tm0.take (hdr0[1]'hh1).toNat ∧
        tcL.take (hdr0[1]'hh1).toNat = tc0.take (hdr0[1]'hh1).toNat ∧
        i.toNat ≤ (hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhLv).toNat ∧
        (∀ u < i.toNat,
          MonValid pool (hdr0.getD 0 0#64).toNat (tmL.getD ((hdr0[1]'hh1).toNat + u) 0#64).toNat ∧
          CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tcL.getD ((hdr0[1]'hh1).toNat + u) 0#64)) ∧
        (∀ {α : Type} [CommRing α] (ctx : Context α),
          polyDenB ctx pool bnPoolL (polySlice tmL tcL (hdr0[1]'hh1).toNat i.toNat) =
            - polyDenB ctx pool bnPool0
                (polySlice tm0 tc0 (hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB).toNat i.toNat)))
    (fun (i, ()) _ => (hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhLv).toNat - i.toNat)
    (fun J hJ => ?_) (fun J ((i : BitVec 64), ()) ml hinv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    refine hJ _ mem ⟨hdr0, tm0, tc0, bnPool0, bnOut0, hm, fun _ _ => rfl, Nat.le_refl _,
      hwf0.2.2.2.2.1, rfl, rfl, rfl, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _),
      fun ctx => by
        simp only [show (0 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polyDenB,
          AddCommGroup.neg_zero]⟩
  · rcases hinv with ⟨hdrL, tmL, tcL, bnPoolL, bnOutL, hwmL, hhdrOth, hb1, hb2, hbPref,
      htmPref, htcPref, hile, hvLoop, hdenLoop⟩
    clear hm
    dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
    · -- `i < alen`
      dsimp only [Arg.val] at hilt
      obtain ⟨htmLL, htcLL, _, _, Rtc, hsepTC, _⟩ := intWorkMem_split_tmc hwmL
      have hbpLL : bnPoolL.length = 4 * unit.toNat :=
        (intWorkMem_to_sep hwmL).2.2.2.2.2.2.2.2.1
      have habi_tt : (hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat <
          (hdr0[1]'hh1).toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habBnd
      have habiU : (hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat < unit.toNat :=
        Nat.lt_of_lt_of_le habi_tt (int_le_of_add_le hfitT)
      have habi64 : (hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat < 2 ^ 64 :=
        Nat.lt_trans habiU huLt64
      have hsrcLtC : (hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat < tcL.length :=
        htcLL ▸ habiU
      refine wp_add_mul_add ?_; dsimp only [Arg.val]
      refine wp_load_array64
        (addr_add_mul8 (intPtrTcoef work unit) _ i habi64) hsrcLtC (sep2_2 hsepTC) ?_
      clear hsepTC
      have hcSrc : tcL[(hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat]'hsrcLtC =
          tc0.getD ((hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat) 0#64 :=
        (bv64_getElem_getD0 tcL hsrcLtC rfl).trans
          (list_getD_prefix 0#64 htcPref habi_tt
            (htc0L ▸ int_le_of_add_le hfitT) (htcLL ▸ int_le_of_add_le hfitT))
      have hcv0 := (hwf0.2.2.2.2.2.2.2.2.2.1 _ (httEq ▸ habi_tt)).2
      have hcvP := coefValid_prefix hbPref hb1 (hbpLL ▸ hb2) hcv0
      refine call_step hIntNeg ⟨hdrL, pool, tmL, tcL, tmpM, tmpC, ix, ix2,
        bnPoolL, bnA, bnB, bnOutL, R, hwmL, Nat.le_trans hwf0.2.2.2.1 hb1, hb2,
        by dsimp only [Arg.val]; rw [hcSrc]; exact hcvP.1, ?_⟩
      intro nc hdr1 bnPool1 bnOut1 m1 hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP
      dsimp only [vals, Tup.map, Arg.val] at hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP ⊢
      refine wp_jnz_eq
        (fun _ => hQ 0#64 hdr1 tmL tcL bnPool1 bnOut1 m1 hm1 (fun h => absurd rfl h))
        fun hncNz => ?_
      dsimp only [Arg.val] at hncNz
      obtain ⟨hncV, hncVal⟩ := hnegP hncNz
      rw [hcSrc, hcvP.2] at hncVal
      obtain ⟨_, _, _, _, Rtc1, hsepTC1, hreTC1⟩ := intWorkMem_split_tmc hm1
      have hbp1L : bnPool1.length = 4 * unit.toNat :=
        (intWorkMem_to_sep hm1).2.2.2.2.2.2.2.2.1
      clear hm1 hwmL
      have httiU : (hdr0[1]'hh1).toNat + i.toNat < unit.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) hfitT
      have htti64 : (hdr0[1]'hh1).toNat + i.toNat < 2 ^ 64 := Nat.lt_trans httiU huLt64
      have hsrcLtM : (hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat < tmL.length :=
        htmLL ▸ habiU
      refine wp_add_mul_add (wp_add_mul_add ?_); dsimp only [Arg.val]
      refine wp_load_array64
        (addr_add_mul8 (intPtrTmon work unit) _ i habi64) hsrcLtM (sep2_1 hsepTC1) ?_
      refine wp_store_array64
        (addr_add_mul8 (intPtrTmon work unit) _ i htti64) (htmLL ▸ httiU)
        (sep2_1 hsepTC1) fun m2 hm2 => ?_
      refine wp_add_mul_add ?_; dsimp only [Arg.val]
      refine wp_store_array64
        (addr_add_mul8 (intPtrTcoef work unit) _ i htti64) (htcLL ▸ httiU)
        (sep2_2 (sep2_1_back hm2)) fun m3 hm3 => ?_
      refine wp_step_add_i64 ?_
      rw [wp_jump]; dsimp only [vals, Arg.val] at hm3 ⊢
      have hmSrc : tmL[(hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat]'hsrcLtM =
          tm0.getD ((hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat) 0#64 :=
        (bv64_getElem_getD0 tmL hsrcLtM rfl).trans
          (list_getD_prefix 0#64 htmPref habi_tt
            (htm0L ▸ int_le_of_add_le hfitT) (htmLL ▸ int_le_of_add_le hfitT))
      have hi1 : (i + 1).toNat = i.toNat + 1 :=
        Common.bv64_add1_toNat i (Nat.lt_of_le_of_lt
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) httiU)) huLt64)
      have hwm3 := hreTC1 _ _ m3 (int_len_set htmLL) (int_len_set htcLL) (sep2_2_back hm3)
      refine ih (i + 1, ()) m3 (by dsimp only; rw [hi1]; omega)
        ⟨hdr1, _, _, bnPool1, bnOut1, hwm3,
          fun u hu => (hhdr1Oth u hu).trans (hhdrOth u hu),
          Nat.le_trans hb1 hb1_1, hb1_2, take_prefix_trans hb1 hbPref hb1Pref,
          by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htmPref,
          by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htcPref,
          by rw [hi1]; exact hilt,
          fun u hu => ?_, fun ctx => ?_⟩
      · rw [hi1] at hu
        by_cases hui : u < i.toNat
        · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left hui _)),
              bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left hui _))]
          exact ⟨(hvLoop u hui).1,
            (coefValid_prefix hb1Pref hb1_1 (hbp1L ▸ hb1_2) (hvLoop u hui).2).1⟩
        · have hue : u = i.toNat := int_eq_of_lt_succ_not_lt hu hui
          subst hue
          rw [bv64_getD_set_self _ _ _ (htmLL ▸ httiU),
              bv64_getD_set_self _ _ _ (htcLL ▸ httiU), hmSrc]
          exact ⟨(hwf0.2.2.2.2.2.2.2.2.2.1 _ (httEq ▸ habi_tt)).1, hncV⟩
      · rw [hi1, hmSrc]
        exact int_neg_step_den (hpL ▸ hwf0.2.1)
          (by rw [htm0L]; omega) (by rw [htc0L]; omega)
          (by rw [htmLL]; omega) (by rw [htcLL]; omega)
          hb1Pref hb1_1 (hbp1L ▸ hb1_2) hvLoop hdenLoop hncVal ctx
    · -- `i == alen`
      dsimp only [Arg.val] at hige
      have hiEq : i.toNat = (hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhLv).toNat :=
        Nat.le_antisymm hile hige
      obtain ⟨hhLL, _, htmLL, htcLL, _, _, _, RhdrF, hsepHF, hreHF⟩ := intWorkMem_split_hdr hwmL
      have hbpLL : bnPoolL.length = 4 * unit.toNat :=
        (intWorkMem_to_sep hwmL).2.2.2.2.2.2.2.2.1
      clear hwmL
      refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1)
        (hhLL ▸ by decide) hsepHF fun m1 hm1 => ?_))
      refine wp_add_sub_mul_add (wp_store_array64
        (addr_stk_slot work 64 1 _ (by decide) (by decide) (by decide) hsp1' hspLe)
        (int_set_lt (hhLL ▸ hh0L ▸ hhB)) hm1 fun m2 hm2 => ?_)
      refine wp_add_sub_mul_add (wp_store_array64
        (addr_stk_slot work 128 1 _ (by decide) (by decide) (by decide) hsp1' hspLe)
        (int_set_lt (int_set_lt (hhLL ▸ hh0L ▸ hhLv))) hm2 fun mF hmF => ?_)
      dsimp only [Arg.val] at hmF
      have hwmF := hreHF _ mF (int_len_set (int_len_set (int_len_set hhLL))) hmF
      have hpost := int_op_neg_post hhLL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hu58 hwf0
        hideal0 hsp1 habEq halEq httEq hfitT hhdrOth hb1 hb2 hbPref htmPref htcPref
        (hiEq ▸ hvLoop) (fun ctx => hiEq ▸ hdenLoop ctx)
      dsimp only at hpost
      have h3Eq : (((hdrL.set 1 (hdr0[1]'hh1 + hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhLv)).set
          (64 + ((hdr0[2]'hh2).toNat - 1)) (hdr0[1]'hh1)).set
          (128 + ((hdr0[2]'hh2).toNat - 1)) (hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhLv)) =
          (((hdrL.set 1 (hdr0[1]'hh1 + hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhLv)).set
            (64 + ((hdr0.getD 2 0#64).toNat - 1)) (hdr0[1]'hh1)).set
            (128 + ((hdr0.getD 2 0#64).toNat - 1))
            (hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhLv)) := by
        rw [← hspEq]
      rw [← h3Eq] at hpost
      exact hQ 1#64 _ tmL tcL bnPoolL bnOutL mF hwmF fun _ => ⟨hsp1, hpost⟩

/-! ## 4. Pure Helpers for `crp_int_op_addsub` -/

private theorem int_op_addsub_post {unit : Nat}
    {hdr0 hdrC pool tm0 tc0 bnPool0 tm2 tc2 bnPool2 tmon' tcoef' bnPoolC : List (BitVec 64)}
    {abase alen aid bbase blen bid ttop k neg_b : BitVec 64}
    (hhCL : hdrC.length = 2048) (hpL : pool.length = 3 * unit)
    (htm0L : tm0.length = unit) (_htm2L : tm2.length = unit) (htm'L : tmon'.length = unit)
    (htc0L : tc0.length = unit) (_htc2L : tc2.length = unit) (htc'L : tcoef'.length = unit)
    (hbp0L : bnPool0.length = 4 * unit) (_hbp2L : bnPool2.length = 4 * unit)
    (hbpCL : bnPoolC.length = 4 * unit)
    (hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hwf0 : IntStateWf unit hdr0 pool tm0 tc0 bnPool0)
    (hideal0 : IntIdealSound hdr0 pool tm0 tc0 bnPool0)
    (hsp2 : 2 ≤ (hdr0.getD 2 0#64).toNat)
    (habEq : abase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64)
    (halEq : alen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64)
    (haiEq : aid = hdr0.getD (192 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64)
    (hbbEq : bbase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64)
    (hblEq : blen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64)
    (hbiEq : bid = hdr0.getD (192 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64)
    (httEq : ttop = hdr0.getD 1 0#64)
    (hfit : ttop.toNat + alen.toNat + blen.toNat ≤ unit)
    (hhdrCOth : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
      hdrC.getD u 0#64 = hdr0.getD u 0#64)
    (hb1 : (hdr0.getD 7 0#64).toNat ≤ (hdrC.getD 7 0#64).toNat)
    (hb2 : (hdrC.getD 7 0#64).toNat ≤ 4 * unit)
    (hbPref : bnPoolC.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat)
    (htmPref : tmon'.take ttop.toNat = tm0.take ttop.toNat)
    (htcPref : tcoef'.take ttop.toNat = tc0.take ttop.toNat)
    (hkLe : k.toNat ≤ alen.toNat + blen.toNat)
    (hvOut : ∀ j < k.toNat,
      MonValid pool (hdr0.getD 0 0#64).toNat (tmon'.getD (ttop.toNat + j) 0#64).toNat ∧
      CoefValid bnPoolC (hdrC.getD 7 0#64).toNat (tcoef'.getD (ttop.toNat + j) 0#64))
    (hcombDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolC (polySlice tmon' tcoef' ttop.toNat k.toNat) =
        polyDenB ctx pool bnPool2 (polySlice tm2 tc2 ttop.toNat (alen.toNat + blen.toNat)))
    (hpreDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPool2 (polySlice tm2 tc2 ttop.toNat (alen.toNat + blen.toNat)) =
        if neg_b ≠ 0#64 then
          polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat alen.toNat) -
            polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase.toNat blen.toNat)
        else
          polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat alen.toNat) +
            polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase.toNat blen.toNat)) :
    let sp := hdr0.getD 2 0#64
    let h5 := ((((hdrC.set 1 (ttop + k)).set 2 (sp - 1#64)).set
      (64 + (sp.toNat - 2)) ttop).set (128 + (sp.toNat - 2)) k).set
      (192 + (sp.toNat - 2)) (aid &&& bid)
    IntStateWf unit h5 pool tmon' tcoef' bnPoolC ∧
    IntIdealSound h5 pool tmon' tcoef' bnPoolC ∧
    IntExtends hdr0 pool tm0 tc0 bnPool0 h5 pool tmon' tcoef' bnPoolC ∧
    (h5.getD 2 0#64).toNat = (hdr0.getD 2 0#64).toNat - 1 ∧
    h5.getD 4 0#64 = hdr0.getD 4 0#64 ∧
    (∀ s < (hdr0.getD 2 0#64).toNat - 2,
      h5.getD (64 + s) 0#64 = hdr0.getD (64 + s) 0#64 ∧
      h5.getD (128 + s) 0#64 = hdr0.getD (128 + s) 0#64 ∧
      h5.getD (192 + s) 0#64 = hdr0.getD (192 + s) 0#64) ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx h5 pool tmon' tcoef' bnPoolC ((hdr0.getD 2 0#64).toNat - 2) =
        if neg_b ≠ 0#64 then
          intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 2) -
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1)
        else
          intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 2) +
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1)) := by
  intro sp h5
  have hspLe64 : sp.toNat ≤ 64 := hwf0.2.2.2.2.2.2.1
  have hsp2m : sp.toNat - 2 < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)) hspLe64
  have hsp2_s : (sp.toNat - 2) + 1 = sp.toNat - 1 := by dsimp only [sp]; omega
  have haInfo := hwf0.2.2.2.2.2.2.2.2.2.2.1 (sp.toNat - 2)
    (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))
  have hbInfo := hwf0.2.2.2.2.2.2.2.2.2.2.1 (sp.toNat - 1)
    (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) Nat.zero_lt_one)
  have hband := bv64_band_ideal_eq1 (haiEq ▸ haInfo.2) (hbiEq ▸ hbInfo.2)
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, h5_7, h5_1raw, h5_2raw, h5_64, h5_128, h5_192, hgStk⟩ :=
    hdr_set5_addsub_slots (hdr := hdr0) (hdr' := hdrC) (sp2 := sp.toNat - 2)
      (v1 := ttop + k) (v2 := sp - 1#64) (v3 := ttop) (v4 := k) (v5 := aid &&& bid)
      hhCL hsp2m hhdrCOth
  have hfitK : ttop.toNat + k.toNat ≤ unit :=
    Nat.le_trans (Nat.add_le_add_left hkLe _) (Nat.add_assoc _ _ _ ▸ hfit)
  have h5_1 : (h5.getD 1 0#64).toNat = ttop.toNat + k.toNat := by
    rw [h5_1raw, bv64_add_toNat _ _ (int_lt_2p64 hu58 hfitK)]
  have h5_2 : (h5.getD 2 0#64).toNat = sp.toNat - 1 := by
    rw [h5_2raw]; exact bv64_sub_ofNat_toNat sp 1 (Nat.le_trans (by decide) hsp2)
  have hwfF : IntStateWf unit h5 pool tmon' tcoef' bnPoolC := by
    have hm1 := hwf0.1; have hmle := hwf0.2.1; have hp0 := hwf0.2.2.1
    have hbp1 := hwf0.2.2.2.1; have hnh := hwf0.2.2.2.2.2.2.2.1
    have hns := hwf0.2.2.2.2.2.2.2.2.1; have hmV := hwf0.2.2.2.2.2.2.2.2.2.1
    have hstk := hwf0.2.2.2.2.2.2.2.2.2.2.1; have hhyp := hwf0.2.2.2.2.2.2.2.2.2.2.2.1
    have hstp := hwf0.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmle, hp0,
      by rw [h5_7]; exact Nat.le_trans hbp1 hb1, by rw [h5_7]; exact hb2,
      by rw [h5_1]; exact hfitK,
      by rw [h5_2]; exact Nat.le_trans (Nat.sub_le _ _) hspLe64,
      by rw [hg3]; exact hnh, by rw [hg4]; exact hns,
      fun u hu => ?_, fun s hs => ?_, fun h hh => ?_, fun t ht => ?_⟩
    · rw [h5_1] at hu; rw [hg0, h5_7]
      have htt_u := int_le_of_add_le hfitK
      by_cases hut : u < ttop.toNat
      · rw [list_getD_prefix 0#64 htmPref hut
            (int_eq_len_le htt_u htm0L) (int_eq_len_le htt_u htm'L),
          list_getD_prefix 0#64 htcPref hut
            (int_eq_len_le htt_u htc0L) (int_eq_len_le htt_u htc'L)]
        have h := hmV u (by rw [← httEq]; exact hut)
        exact ⟨h.1, (coefValid_prefix hbPref hb1 (int_eq_len_le hb2 hbpCL) h.2).1⟩
      · have hut_ge : ttop.toNat ≤ u := Nat.not_lt.mp hut
        have h := hvOut (u - ttop.toNat) (Nat.sub_lt_left_of_lt_add hut_ge hu)
        rwa [Nat.add_sub_of_le hut_ge] at h
    · rw [h5_2] at hs; rw [h5_1]
      by_cases hst : s < sp.toNat - 2
      · obtain ⟨a, b, c⟩ := hgStk s hst; rw [a, b, c]
        have h := hstk s
          (Nat.lt_trans hst (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)))
        exact ⟨Nat.le_trans (by rw [httEq]; exact h.1) (Nat.le_add_right _ _), h.2⟩
      · have hse : s = sp.toNat - 2 := int_eq_of_lt_succ_not_lt (hsp2_s ▸ hs) hst
        subst hse; rw [h5_64, h5_128, h5_192]; exact ⟨Nat.le_refl _, hband.1⟩
    · rw [hg3] at hh; obtain ⟨a, b⟩ := hgHyp h; rw [h5_1, a, b]
      have h := hhyp h hh; rw [← httEq] at h; exact Nat.le_trans h (Nat.le_add_right _ _)
    · rw [hg4] at ht; obtain ⟨a, b⟩ := hgStp t; rw [h5_1, a, b]
      have h := hstp t ht; rw [← httEq] at h; exact Nat.le_trans h (Nat.le_add_right _ _)
  have hextF : IntExtends hdr0 pool tm0 tc0 bnPool0 h5 pool tmon' tcoef' bnPoolC :=
    ⟨by rw [hg0]; exact Nat.le_refl _, by rw [h5_1, httEq]; exact Nat.le_add_right _ _,
      by rw [h5_7]; exact hb1, rfl,
      by rw [← httEq]; exact htmPref, by rw [← httEq]; exact htcPref, hbPref,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have htopDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx h5 pool tmon' tcoef' bnPoolC (sp.toNat - 2) =
        if neg_b ≠ 0#64 then
          intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 2) -
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1)
        else
          intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 2) +
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1) := by
    intro α _ ctx
    unfold intStkDen; rw [h5_64, h5_128, hcombDen ctx, hpreDen ctx, habEq, halEq, hbbEq, hblEq]
  have hidealF : IntIdealSound h5 pool tmon' tcoef' bnPoolC := by
    intro α _ ctx hhypsF
    have hhyps0 : ∀ h < (hdr0.getD 3 0#64).toNat,
        intHypDen ctx hdr0 pool tm0 tc0 bnPool0 h = 0 := fun h hh => by
      rw [← intExtends_hypDen hwf0 hpL hpL htm0L htm'L htc0L htc'L hbp0L hbpCL hextF hwfF hh ctx]
      exact hhypsF h (by rw [hg3]; exact hh)
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [h5_2] at hs
      by_cases hst : s < sp.toNat - 2
      · obtain ⟨a, b, c⟩ := hgStk s hst; rw [c] at hid
        have hs' : s < (hdr0.getD 2 0#64).toNat :=
          Nat.lt_trans hs (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) Nat.zero_lt_one)
        rw [intExtends_stkDen hwf0 hpL hpL htm0L htm'L htc0L htc'L hbp0L hbpCL hextF hwfF
          hs' a b ctx]
        exact (hideal0 ctx hhyps0).1 s hs' hid
      · have hse : s = sp.toNat - 2 := int_eq_of_lt_succ_not_lt (hsp2_s ▸ hs) hst
        subst hse; rw [h5_192] at hid
        obtain ⟨ha1, hb1'⟩ := hband.2.mp hid
        have hza := (hideal0 ctx hhyps0).1 (sp.toNat - 2)
          (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))
          (by rw [← haiEq]; exact ha1)
        have hzb := (hideal0 ctx hhyps0).1 (sp.toNat - 1)
          (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) Nat.zero_lt_one)
          (by rw [← hbiEq]; exact hb1')
        rw [htopDen ctx, hza, hzb]
        split
        · rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero]
        · rw [AddCommMonoid.add_zero]
    · rw [hg4] at ht
      rw [intExtends_stepDen hwf0 hpL hpL htm0L htm'L htc0L htc'L hbp0L hbpCL hextF hwfF ht ctx]
      exact (hideal0 ctx hhyps0).2 t ht
  exact ⟨hwfF, hidealF, hextF, h5_2, hg4, hgStk, htopDen⟩

private theorem int_addsub_step_den
    {pool tm0 tc0 bnPool0 tm2 tc2 bnPoolL bnPool1 : List (BitVec 64)}
    {mtop btopL btop1 dst bbase j : Nat} {cNew neg_b : BitVec 64}
    (hmtop : mtop ≤ pool.length)
    (htm0L : bbase + (j + 1) ≤ tm0.length) (htc0L : bbase + (j + 1) ≤ tc0.length)
    (htm2L : dst + (j + 1) ≤ tm2.length) (htc2L : dst + (j + 1) ≤ tc2.length)
    (hb1Pref : bnPool1.take btopL = bnPoolL.take btopL) (hbLe : btopL ≤ btop1)
    (hbp1L : btop1 ≤ bnPool1.length)
    (hv2 : ∀ u < j, MonValid pool mtop (tm2.getD (dst + u) 0#64).toNat ∧
      CoefValid bnPoolL btopL (tc2.getD (dst + u) 0#64))
    (hden2 : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tm2 tc2 dst j) =
        if neg_b ≠ 0#64 then - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase j)
        else polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase j))
    (hcNew : coefVal bnPool1 cNew =
      if neg_b ≠ 0#64 then - coefVal bnPool0 (tc0.getD (bbase + j) 0#64)
      else coefVal bnPool0 (tc0.getD (bbase + j) 0#64)) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPool1
          (polySlice (tm2.set (dst + j) (tm0.getD (bbase + j) 0#64))
            (tc2.set (dst + j) cNew) dst (j + 1)) =
        if neg_b ≠ 0#64 then - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase (j + 1))
        else polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase (j + 1)) := by
  intro α _ ctx
  have hps1 : polySlice (tm2.set (dst + j) (tm0.getD (bbase + j) 0#64))
      (tc2.set (dst + j) cNew) dst (j + 1) =
      polySlice tm2 tc2 dst j ++ [(tm0.getD (bbase + j) 0#64, cNew)] := by
    have hs := polySlice_succ (tm2.set (dst + j) (tm0.getD (bbase + j) 0#64))
      (tc2.set (dst + j) cNew) dst j
      (by rw [List.length_set]; omega) (by rw [List.length_set]; omega)
    rw [List.getElem_set_self (by rw [List.length_set]; omega),
      List.getElem_set_self (by rw [List.length_set]; omega)] at hs
    rw [hs, polySlice_prefix (bv64_take_set_ge tm2 (dst + j) _ _ (Nat.le_refl _))
      (bv64_take_set_ge tc2 (dst + j) _ _ (Nat.le_refl _)) (Nat.le_refl _)
      (by omega) (by rw [List.length_set]; omega) (by omega) (by rw [List.length_set]; omega)]
  have hps0 : polySlice tm0 tc0 bbase (j + 1) =
      polySlice tm0 tc0 bbase j ++
        [(tm0.getD (bbase + j) 0#64, tc0.getD (bbase + j) 0#64)] := by
    have hs := polySlice_succ tm0 tc0 bbase j (by omega) (by omega)
    rwa [bv64_getElem_getD0 tm0 (by omega) rfl, bv64_getElem_getD0 tc0 (by omega) rfl] at hs
  have htv2 : TermsValidB pool mtop bnPoolL btopL (polySlice tm2 tc2 dst j) := by
    intro t ht; rw [List.mem_iff_getElem] at ht; rcases ht with ⟨u, hu, rfl⟩
    have hlen := polySlice_length tm2 tc2 dst j (by omega) (by omega)
    rw [polySlice_getElem tm2 tc2 dst j u (by omega) (by omega) (by omega),
      bv64_getElem_getD0 tm2 (by omega) rfl, bv64_getElem_getD0 tc2 (by omega) rfl]
    exact hv2 u (by omega)
  rw [hps1, hps0, polyDenB_append, polyDenB_append,
    (polyDenB_prefix ctx rfl (Nat.le_refl _) hmtop hb1Pref hbLe hbp1L htv2).2, hden2 ctx]
  simp only [polyDenB, AddCommMonoid.add_zero]
  rw [hcNew]
  split
  · rw [zsmul_neg_eq, AddCommGroup.neg_add]
  · rfl

private theorem int_addsub_pre_den
    {pool tm0 tc0 bnPool0 tm1 tc1 tm2 tc2 bnPoolL : List (BitVec 64)}
    {mtop btop0 btopL abase alen bbase blen ttop : Nat} {neg_b : BitVec 64}
    (hmtop : mtop ≤ pool.length)
    (htm0L : abase + alen ≤ tm0.length) (htc0L : abase + alen ≤ tc0.length)
    (htm1L : ttop + alen ≤ tm1.length) (htc1L : ttop + alen ≤ tc1.length)
    (htm2L : ttop + (alen + blen) ≤ tm2.length) (htc2L : ttop + (alen + blen) ≤ tc2.length)
    (hbPref : bnPoolL.take btop0 = bnPool0.take btop0) (hb1 : btop0 ≤ btopL)
    (hbpLL : btopL ≤ bnPoolL.length)
    (htm2P : tm2.take (ttop + alen) = tm1.take (ttop + alen))
    (htc2P : tc2.take (ttop + alen) = tc1.take (ttop + alen))
    (hpsA : polySlice tm1 tc1 ttop alen = polySlice tm0 tc0 abase alen)
    (hvA : ∀ u < alen, MonValid pool mtop (tm0.getD (abase + u) 0#64).toNat ∧
      CoefValid bnPool0 btop0 (tc0.getD (abase + u) 0#64))
    (hden2 : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tm2 tc2 (ttop + alen) blen) =
        if neg_b ≠ 0#64 then - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase blen)
        else polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase blen)) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tm2 tc2 ttop (alen + blen)) =
        if neg_b ≠ 0#64 then
          polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase alen) -
            polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase blen)
        else
          polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase alen) +
            polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase blen) := by
  intro α _ ctx
  rw [polySlice_split tm2 tc2 ttop alen blen (by omega) (by omega), polyDenB_append]
  have hpsA2 : polySlice tm2 tc2 ttop alen = polySlice tm0 tc0 abase alen := by
    rw [polySlice_prefix htm2P htc2P (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega),
        hpsA]
  have htvA : TermsValidB pool mtop bnPool0 btop0 (polySlice tm0 tc0 abase alen) := by
    intro t ht; rw [List.mem_iff_getElem] at ht; rcases ht with ⟨u, hu, rfl⟩
    have hlen := polySlice_length tm0 tc0 abase alen (by omega) (by omega)
    rw [polySlice_getElem tm0 tc0 abase alen u (by omega) (by omega) (by omega),
      bv64_getElem_getD0 tm0 (by omega) rfl, bv64_getElem_getD0 tc0 (by omega) rfl]
    exact hvA u (by omega)
  rw [hpsA2, (polyDenB_prefix ctx rfl (Nat.le_refl _) hmtop hbPref hb1 hbpLL htvA).2, hden2 ctx]
  split
  · rw [AddCommGroup.sub_eq_add_neg]
  · rfl

/-! ## 5. `crp_int_op_addsub_wp` -/

/-- `crp_int_op_addsub` satisfies `intOpAddSubSpec`. -/
public theorem crp_int_op_addsub_wp (Γ : Env)
    (hIntNeg : Γ.Has "crp_int_neg" intNegSpec)
    (hCombine : Γ.Has "crp_int_combine" intCombineSpec) :
    ∀ xs m Q X, intOpAddSubSpec xs m Q X → Func.wp Γ crp_int_op_addsub_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (neg_b : BitVec 64), ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr0, pool, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bnPool0, bnA0, bnB0, bnOut0,
    R, hs⟩
  rcases hs with ⟨hm, hwf0, hideal0, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 mem hm
      (fun h => absurd rfl h)
  have hspH := intWorkMem_split_hdr hm
  have hh0L := hspH.1; have hpL := hspH.2.1; have htm0L := hspH.2.2.1
  have htc0L := hspH.2.2.2.1; have hbp0L := hspH.2.2.2.2.1; have hu58 := hspH.2.2.2.2.2.2.1
  rcases hspH.2.2.2.2.2.2.2 with ⟨Rhdr, hsepH, _⟩
  clear hspH
  have hh1 : 1 < hdr0.length := hh0L ▸ by decide
  have hh2 : 2 < hdr0.length := hh0L ▸ by decide
  have hspEq : hdr0[2]'hh2 = hdr0.getD 2 0#64 := bv64_getElem_getD0 hdr0 hh2 rfl
  have httEq : hdr0[1]'hh1 = hdr0.getD 1 0#64 := bv64_getElem_getD0 hdr0 hh1 rfl
  have hspLe : (hdr0[2]'hh2).toNat ≤ 64 := hspEq.symm ▸ hwf0.2.2.2.2.2.2.1
  have huLt64 : unit.toNat < 2 ^ 64 := int_lt_2p64 hu58 (Nat.le_refl _)
  unfold Func.wp crp_int_op_addsub_body; dsimp only [op1, op2]
  refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) hh2 hsepH ?_)
  refine wp_jnz_ult (fun _ => hfail) fun hsp2' => ?_
  dsimp only [Arg.val] at hsp2'
  have hsp2 : 2 ≤ (hdr0.getD 2 0#64).toNat := hspEq ▸ hsp2'
  have hsp1' : 1 ≤ (hdr0[2]'hh2).toNat := Nat.le_trans (by decide) hsp2'
  have hsp2m : (hdr0[2]'hh2).toNat - 2 < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2') (by decide)) hspLe
  have hsp1m : (hdr0[2]'hh2).toNat - 1 < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hsp1' Nat.zero_lt_one) hspLe
  have hhAB : 64 + ((hdr0[2]'hh2).toNat - 2) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp2m 64) (by decide)
  have hhAL : 128 + ((hdr0[2]'hh2).toNat - 2) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp2m 128) (by decide)
  have hhAI : 192 + ((hdr0[2]'hh2).toNat - 2) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp2m 192) (by decide)
  have hhBB : 64 + ((hdr0[2]'hh2).toNat - 1) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 64) (by decide)
  have hhBL : 128 + ((hdr0[2]'hh2).toNat - 1) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 128) (by decide)
  have hhBI : 192 + ((hdr0[2]'hh2).toNat - 1) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 192) (by decide)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_stk_slot work 64 2 _ (by decide) (by decide) (by decide) hsp2' hspLe) hhAB hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_stk_slot work 128 2 _ (by decide) (by decide) (by decide) hsp2' hspLe) hhAL hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_stk_slot work 192 2 _ (by decide) (by decide) (by decide) hsp2' hspLe) hhAI hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_stk_slot work 64 1 _ (by decide) (by decide) (by decide) hsp1' hspLe) hhBB hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_stk_slot work 128 1 _ (by decide) (by decide) (by decide) hsp1' hspLe) hhBL hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_stk_slot work 192 1 _ (by decide) (by decide) (by decide) hsp1' hspLe) hhBI hsepH ?_)
  refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 hsepH ?_)
  refine wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail) fun hcFitA => ?_)
  refine wp_step_sub_i64 (wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail) fun hcFitB => ?_))
  dsimp only [Arg.val] at hcFitA hcFitB; clear hsepH
  have habEq := bv64_getElem_getD0 hdr0 hhAB (by rw [hspEq])
  have halEq := bv64_getElem_getD0 hdr0 hhAL (by rw [hspEq])
  have haiEq := bv64_getElem_getD0 hdr0 hhAI (by rw [hspEq])
  have hbbEq := bv64_getElem_getD0 hdr0 hhBB (by rw [hspEq])
  have hblEq := bv64_getElem_getD0 hdr0 hhBL (by rw [hspEq])
  have hbiEq := bv64_getElem_getD0 hdr0 hhBI (by rw [hspEq])
  have hfitA := int_fit_sub_le (httEq.symm ▸ hwf0.2.2.2.2.2.1) hcFitA
  have hfitAB := int_fit_sub2_le hfitA hcFitB
  have habBnd : (hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat +
      (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat ≤ (hdr0[1]'hh1).toNat := by
    rw [habEq, halEq, httEq]
    exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 _
      (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))).1
  have hbbBnd : (hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhBB).toNat +
      (hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhBL).toNat ≤ (hdr0[1]'hh1).toNat := by
    rw [hbbEq, hblEq, httEq]
    exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 _
      (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) Nat.zero_lt_one)).1
  obtain ⟨_, _, _, _, Rtc0, hsepTC0, hreTC0⟩ := intWorkMem_split_tmc hm
  clear hm hcFitA hcFitB
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_))); dsimp only [Arg.val]
  -- Loop 1: copy `a` terms (`i < alen`)
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml =>
      ∃ (tm1 tc1 : List (BitVec 64)),
        tm1.length = unit.toNat ∧ tc1.length = unit.toNat ∧
        (array64 (intPtrTmon work unit) tm1 ⋆ array64 (intPtrTcoef work unit) tc1 ⋆ Rtc0) ml ∧
        i.toNat ≤ (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat ∧
        tm1.take (hdr0[1]'hh1).toNat = tm0.take (hdr0[1]'hh1).toNat ∧
        tc1.take (hdr0[1]'hh1).toNat = tc0.take (hdr0[1]'hh1).toNat ∧
        (∀ u < i.toNat,
          tm1.getD ((hdr0[1]'hh1).toNat + u) 0#64 =
            tm0.getD ((hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat + u) 0#64 ∧
          tc1.getD ((hdr0[1]'hh1).toNat + u) 0#64 =
            tc0.getD ((hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat + u) 0#64))
    (fun (i, ()) _ => (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat - i.toNat)
    (fun J1 hJ1 => ?_) (fun J1 ((i : BitVec 64), ()) ml hinv1 ih1 => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ1 _ mem ⟨tm0, tc0, htm0L, htc0L, hsepTC0, Nat.zero_le _, rfl, rfl,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  · rcases hinv1 with ⟨tm1, tc1, htm1L, htc1L, hsep1, hile, htm1P, htc1P, hcopyA⟩
    clear hsepTC0
    dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
    · -- `i < alen`
      dsimp only [Arg.val] at hilt
      have habi_tt : (hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat + i.toNat <
          (hdr0[1]'hh1).toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habBnd
      have habiU : (hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat + i.toNat < unit.toNat :=
        Nat.lt_of_lt_of_le habi_tt (int_le_of_add_le hfitA)
      have httiU : (hdr0[1]'hh1).toNat + i.toNat < unit.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) hfitA
      have habi64 : (hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat + i.toNat < 2 ^ 64 :=
        Nat.lt_trans habiU huLt64
      have htti64 : (hdr0[1]'hh1).toNat + i.toNat < 2 ^ 64 := Nat.lt_trans httiU huLt64
      refine wp_add_mul_add (wp_add_mul_add ?_); dsimp only [Arg.val]
      refine wp_load_array64
        (addr_add_mul8 (intPtrTmon work unit) _ i habi64) (htm1L ▸ habiU) (sep2_1 hsep1) ?_
      refine wp_store_array64
        (addr_add_mul8 (intPtrTmon work unit) _ i htti64) (htm1L ▸ httiU)
        (sep2_1 hsep1) fun m1 hm1 => ?_
      refine wp_add_mul_add (wp_add_mul_add ?_); dsimp only [Arg.val]
      refine wp_load_array64
        (addr_add_mul8 (intPtrTcoef work unit) _ i habi64) (htc1L ▸ habiU)
        (sep2_2 (sep2_1_back hm1)) ?_
      refine wp_store_array64
        (addr_add_mul8 (intPtrTcoef work unit) _ i htti64) (htc1L ▸ httiU)
        (sep2_2 (sep2_1_back hm1)) fun m2 hm2 => ?_
      refine wp_step_add_i64 ?_
      rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
      have hi1 : (i + 1).toNat = i.toNat + 1 :=
        Common.bv64_add1_toNat i (Nat.lt_of_le_of_lt
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) httiU)) huLt64)
      have hmSrc : ∀ h : (hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat + i.toNat < tm1.length,
          tm1[(hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat + i.toNat]'h =
            tm0.getD ((hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat + i.toNat) 0#64 :=
        fun h => (bv64_getElem_getD0 tm1 h rfl).trans
          (list_getD_prefix 0#64 htm1P habi_tt
            (htm0L ▸ int_le_of_add_le hfitA) (htm1L ▸ int_le_of_add_le hfitA))
      have hcSrc : ∀ h : (hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat + i.toNat < tc1.length,
          tc1[(hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat + i.toNat]'h =
            tc0.getD ((hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat + i.toNat) 0#64 :=
        fun h => (bv64_getElem_getD0 tc1 h rfl).trans
          (list_getD_prefix 0#64 htc1P habi_tt
            (htc0L ▸ int_le_of_add_le hfitA) (htc1L ▸ int_le_of_add_le hfitA))
      refine ih1 (i + 1, ()) m2 (by dsimp only; rw [hi1]; omega)
        ⟨_, _, int_len_set htm1L, int_len_set htc1L, sep2_2_back hm2, by rw [hi1]; exact hilt,
          by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htm1P,
          by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htc1P,
          fun u hu => ?_⟩
      rw [hi1] at hu
      by_cases hui : u < i.toNat
      · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left hui _)),
            bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left hui _))]
        exact hcopyA u hui
      · have hue : u = i.toNat := int_eq_of_lt_succ_not_lt hu hui
        subst hue
        rw [bv64_getD_set_self _ _ _ (htm1L ▸ httiU),
            bv64_getD_set_self _ _ _ (htc1L ▸ httiU), hmSrc _, hcSrc _]
        exact ⟨rfl, rfl⟩
    · -- `i == alen`: start Loop 2 (`j < blen`)
      dsimp only [Arg.val] at hige
      have hiEq : i.toNat = (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat :=
        Nat.le_antisymm hile hige
      rw [hiEq] at hcopyA
      have hwm1 := hreTC0 tm1 tc1 ml htm1L htc1L hsep1
      have hpsA : polySlice tm1 tc1 (hdr0[1]'hh1).toNat
          (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat =
          polySlice tm0 tc0 (hdr0[64 + ((hdr0[2]'hh2).toNat - 2)]'hhAB).toNat
            (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat :=
        polySlice_eq_of_getD (htm1L ▸ hfitA) (htc1L ▸ hfitA)
          (htm0L ▸ Nat.le_trans habBnd (int_le_of_add_le hfitA))
          (htc0L ▸ Nat.le_trans habBnd (int_le_of_add_le hfitA))
          (fun u hu => (hcopyA u hu).1) (fun u hu => (hcopyA u hu).2)
      clear hsep1 hreTC0 ih1 hile hiEq
      let dst0 := (hdr0[1]'hh1).toNat + (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat
      let bbase0 := (hdr0[64 + ((hdr0[2]'hh2).toNat - 1)]'hhBB).toNat
      let blen0 := (hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhBL).toNat
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml2 =>
          ∃ (hdrL tm2 tc2 bnPoolL bnOutL : List (BitVec 64)),
            (IntWorkMem work unit.toNat hdrL pool tm2 tc2 tmpM0 tmpC0 ix0 ix20
              bnPoolL bnA0 bnB0 bnOutL ⋆ R) ml2 ∧
            (∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
            (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
            (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
            bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
            tm2.take dst0 = tm1.take dst0 ∧ tc2.take dst0 = tc1.take dst0 ∧
            j.toNat ≤ blen0 ∧
            (∀ u < j.toNat,
              MonValid pool (hdr0.getD 0 0#64).toNat (tm2.getD (dst0 + u) 0#64).toNat ∧
              CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tc2.getD (dst0 + u) 0#64)) ∧
            (∀ {α : Type} [CommRing α] (ctx : Context α),
              polyDenB ctx pool bnPoolL (polySlice tm2 tc2 dst0 j.toNat) =
                if neg_b ≠ 0#64 then - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase0 j.toNat)
                else polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase0 j.toNat)))
        (fun (j, ()) _ => blen0 - j.toNat)
        (fun J2 hJ2 => ?_) (fun J2 ((j : BitVec 64), ()) ml2 hinv2 ih2 => ?_)
      · rw [wp_jump]; dsimp only [vals, Arg.val]
        refine hJ2 _ ml ⟨hdr0, tm1, tc1, bnPool0, bnOut0, hwm1, fun _ _ => rfl, Nat.le_refl _,
          hwf0.2.2.2.2.1, rfl, rfl, rfl, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _),
          fun ctx => by
            simp only [show (0 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polyDenB]
            split; exact AddCommGroup.neg_zero.symm; rfl⟩
      · rcases hinv2 with ⟨hdrL, tm2, tc2, bnPoolL, bnOutL, hwmL, hhdrOth, hb1, hb2,
          hbPref, htm2P, htc2P, hjle, hv2, hden2⟩
        clear hwm1; dsimp only [Blocks.get_here]
        refine wp_jnz_ult (fun hjlt => ?_) fun hjge => ?_
        · -- `j < blen`
          dsimp only [Arg.val] at hjlt
          obtain ⟨htm2L, htc2L, _, _, Rtc2, hsepTC2, hreTC2⟩ := intWorkMem_split_tmc hwmL
          have hbpLL := (intWorkMem_to_sep hwmL).2.2.2.2.2.2.2.2.1
          have hbbj_tt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hbbBnd
          have hbbjU := Nat.lt_of_lt_of_le hbbj_tt (int_le_of_add_le hfitA)
          have hdstU := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hfitAB
          have hbbj64 := Nat.lt_trans hbbjU huLt64
          have hdst64 := Nat.lt_trans hdstU huLt64
          have htm2P0 := take_prefix_trans (Nat.le_add_right _ _) htm1P htm2P
          have htc2P0 := take_prefix_trans (Nat.le_add_right _ _) htc1P htc2P
          have hmSrc : ∀ h : bbase0 + j.toNat < tm2.length,
              tm2[bbase0 + j.toNat]'h = tm0.getD (bbase0 + j.toNat) 0#64 :=
            fun h => (bv64_getElem_getD0 tm2 h rfl).trans
              (list_getD_prefix 0#64 htm2P0 hbbj_tt
                (htm0L ▸ int_le_of_add_le hfitA) (htm2L ▸ int_le_of_add_le hfitA))
          have hcSrc : ∀ h : bbase0 + j.toNat < tc2.length,
              tc2[bbase0 + j.toNat]'h = tc0.getD (bbase0 + j.toNat) 0#64 :=
            fun h => (bv64_getElem_getD0 tc2 h rfl).trans
              (list_getD_prefix 0#64 htc2P0 hbbj_tt
                (htc0L ▸ int_le_of_add_le hfitA) (htc2L ▸ int_le_of_add_le hfitA))
          have hcv0 := (hwf0.2.2.2.2.2.2.2.2.2.1 _ (httEq ▸ hbbj_tt))
          have hcvP := coefValid_prefix hbPref hb1 (hbpLL ▸ hb2) hcv0.2
          have hj1 : (j + 1).toNat = j.toNat + 1 :=
            Common.bv64_add1_toNat j (Nat.lt_of_le_of_lt
              (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hdstU)) huLt64)
          refine wp_add2_mul_add (wp_add_mul_add ?_); dsimp only [Arg.val]
          refine wp_load_array64
            (addr_add_mul8 (intPtrTmon work unit) _ j hbbj64) (htm2L ▸ hbbjU) (sep2_1 hsepTC2) ?_
          refine wp_store_array64
            (addr_add2_mul8 (intPtrTmon work unit) _ _ j hdst64) (htm2L ▸ hdstU)
            (sep2_1 hsepTC2) fun mS1 hmS1 => ?_
          refine wp_add_mul_add ?_; dsimp only [Arg.val]
          refine wp_load_array64
            (addr_add_mul8 (intPtrTcoef work unit) _ j hbbj64) (htc2L ▸ hbbjU)
            (sep2_2 (sep2_1_back hmS1)) ?_
          refine wp_jnz_ne (fun hnegNe => ?_) fun hneg0 => ?_
          · -- `neg_b != 0`
            dsimp only [Arg.val] at hnegNe hmS1
            have hwmCall := hreTC2 _ tc2 mS1 (int_len_set htm2L) htc2L (sep2_1_back hmS1)
            clear hwmL hsepTC2 hreTC2 hmS1
            refine call_step hIntNeg ⟨hdrL, pool, _, tc2, tmpM0, tmpC0, ix0, ix20,
              bnPoolL, bnA0, bnB0, bnOutL, R, hwmCall,
              Nat.le_trans hwf0.2.2.2.1 hb1, hb2,
              by dsimp only [vals, Tup.map, Arg.val]; rw [hcSrc _]; exact hcvP.1, ?_⟩
            intro nc hdr1 bnPool1 bnOut1 m1 hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP
            dsimp only [vals, Tup.map, Arg.val] at hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP ⊢
            refine wp_jnz_eq
              (fun _ => hQ 0#64 hdr1 _ tc2 tmpM0 tmpC0 ix0 ix20 bnPool1 bnA0 bnB0 bnOut1
                m1 hm1 (fun h => absurd rfl h))
              fun hncNz => ?_
            dsimp only [Arg.val] at hncNz
            obtain ⟨hncV, hncVal⟩ := hnegP hncNz
            rw [hcSrc _, hcvP.2] at hncVal
            obtain ⟨_, _, _, _, Rtc3, hsepTC3, hreTC3⟩ := intWorkMem_split_tmc hm1
            have hbp1L : bnPool1.length = 4 * unit.toNat :=
              (intWorkMem_to_sep hm1).2.2.2.2.2.2.2.2.1
            clear hm1 hwmCall
            refine wp_add2_mul_add ?_; dsimp only [Arg.val]
            refine wp_store_array64
              (addr_add2_mul8 (intPtrTcoef work unit) _ _ j hdst64) (htc2L ▸ hdstU)
              (sep2_2 hsepTC3) fun m2 hm2 => ?_
            refine wp_step_add_i64 ?_
            rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
            have hwm2 := hreTC3 _ _ m2 (int_len_set htm2L) (int_len_set htc2L) (sep2_2_back hm2)
            refine ih2 (j + 1, ()) m2 (by dsimp only; rw [hj1]; omega)
              ⟨hdr1, _, _, bnPool1, bnOut1, hwm2,
                fun u hu => (hhdr1Oth u hu).trans (hhdrOth u hu),
                Nat.le_trans hb1 hb1_1, hb1_2, take_prefix_trans hb1 hbPref hb1Pref,
                by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htm2P,
                by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htc2P,
                by rw [hj1]; exact hjlt, fun u hu => ?_, fun ctx => ?_⟩
            · rw [hj1] at hu
              by_cases huj : u < j.toNat
              · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left huj _)),
                    bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left huj _))]
                exact ⟨(hv2 u huj).1,
                  (coefValid_prefix hb1Pref hb1_1 (hbp1L ▸ hb1_2) (hv2 u huj).2).1⟩
              · have hue : u = j.toNat := int_eq_of_lt_succ_not_lt hu huj
                subst hue
                rw [bv64_getD_set_self _ _ _ (htm2L ▸ hdstU),
                    bv64_getD_set_self _ _ _ (htc2L ▸ hdstU), hmSrc _]
                exact ⟨hcv0.1, hncV⟩
            · rw [hj1, hmSrc _]
              exact int_addsub_step_den (hpL ▸ hwf0.2.1)
                (by rw [htm0L]; omega) (by rw [htc0L]; omega)
                (by rw [htm2L]; omega) (by rw [htc2L]; omega)
                hb1Pref hb1_1 (hbp1L ▸ hb1_2) hv2 hden2
                (by rw [hncVal]; split <;> first | rfl | contradiction) ctx
          · -- `neg_b == 0`
            dsimp only [Arg.val] at hneg0 hmS1
            refine wp_add2_mul_add ?_; dsimp only [Arg.val]
            refine wp_store_array64
              (addr_add2_mul8 (intPtrTcoef work unit) _ _ j hdst64) (htc2L ▸ hdstU)
              (sep2_2 (sep2_1_back hmS1)) fun m2 hm2 => ?_
            refine wp_step_add_i64 ?_
            rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
            have hwm2 := hreTC2 _ _ m2 (int_len_set htm2L) (int_len_set htc2L) (sep2_2_back hm2)
            refine ih2 (j + 1, ()) m2 (by dsimp only; rw [hj1]; omega)
              ⟨hdrL, _, _, bnPoolL, bnOutL, hwm2, hhdrOth, hb1, hb2, hbPref,
                by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htm2P,
                by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htc2P,
                by rw [hj1]; exact hjlt, fun u hu => ?_, fun ctx => ?_⟩
            · rw [hj1] at hu
              by_cases huj : u < j.toNat
              · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left huj _)),
                    bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left huj _))]
                exact hv2 u huj
              · have hue : u = j.toNat := int_eq_of_lt_succ_not_lt hu huj
                subst hue
                rw [bv64_getD_set_self _ _ _ (htm2L ▸ hdstU),
                    bv64_getD_set_self _ _ _ (htc2L ▸ hdstU), hmSrc _, hcSrc _]
                exact ⟨hcv0.1, hcvP.1⟩
            · rw [hj1, hmSrc _, hcSrc _]
              exact int_addsub_step_den (hpL ▸ hwf0.2.1)
                (by rw [htm0L]; omega) (by rw [htc0L]; omega)
                (by rw [htm2L]; omega) (by rw [htc2L]; omega)
                rfl (Nat.le_refl _) (hbpLL ▸ hb2) hv2 hden2
                (by rw [hcvP.2]; split <;> first | contradiction | rfl) ctx
        · -- `j == blen`: call `crp_int_combine(work, unit, ttop, alen + blen)`
          dsimp only [Arg.val] at hjge
          have hjEq : j.toNat = (hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhBL).toNat :=
            Nat.le_antisymm hjle hjge
          clear ih2
          have hbpLL : bnPoolL.length = 4 * unit.toNat :=
            (intWorkMem_to_sep hwmL).2.2.2.2.2.2.2.2.1
          have htm2L : tm2.length = unit.toNat := (intWorkMem_to_sep hwmL).2.2.1
          have htc2L : tc2.length = unit.toNat := (intWorkMem_to_sep hwmL).2.2.2.1
          have habSum : (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL +
              hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhBL).toNat =
              (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat +
                (hdr0[128 + ((hdr0[2]'hh2).toNat - 1)]'hhBL).toNat :=
            bv64_add_toNat _ _ (int_lt_2p64 hu58 (Nat.le_trans (Nat.le_add_left _ _)
              (Nat.add_assoc _ _ _ ▸ hfitAB)))
          refine wp_step_add_i64 ?_
          refine call_step hCombine ⟨hdrL, pool, tm2, tc2, tmpM0, tmpC0, ix0, ix20,
            bnPoolL, bnA0, bnB0, bnOutL, (hdr0.getD 0 0#64).toNat, R, hwmL, hpL ▸ hwf0.2.1,
            Nat.le_trans hwf0.2.2.2.1 hb1, hb2,
            by dsimp only [vals, Tup.map, Arg.val]; rw [habSum, ← Nat.add_assoc]; exact hfitAB,
            fun u hu => by
              dsimp only [vals, Tup.map, Arg.val] at hu ⊢
              rw [habSum] at hu
              by_cases hua : u < (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat
              · rw [list_getD_prefix 0#64 htm2P (Nat.add_lt_add_left hua _)
                    (htm1L ▸ hfitA) (htm2L ▸ hfitA),
                  list_getD_prefix 0#64 htc2P (Nat.add_lt_add_left hua _)
                    (htc1L ▸ hfitA) (htc2L ▸ hfitA),
                  (hcopyA u hua).1, (hcopyA u hua).2]
                have h := hwf0.2.2.2.2.2.2.2.2.2.1 _
                  (httEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hua _) habBnd)
                exact ⟨h.1, (coefValid_prefix hbPref hb1 (hbpLL ▸ hb2) h.2).1⟩
              · have h := hv2 (u - (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat) (by omega)
                rwa [show (hdr0[1]'hh1).toNat +
                  (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat +
                  (u - (hdr0[128 + ((hdr0[2]'hh2).toNat - 2)]'hhAL).toNat) =
                  (hdr0[1]'hh1).toNat + u by omega] at h, ?_⟩
          intro kp1 hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC mC
            hmC hhdrCOth hbC1 hbC2 hbCPref htmCPref htcCPref hcombP
          dsimp only [vals, Tup.map, Arg.val] at hmC ⊢
          refine wp_jnz_eq
            (fun _ => hQ 0#64 hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC
              mC hmC (fun h => absurd rfl h))
            fun hkp1Nz => ?_
          dsimp only [Arg.val] at hkp1Nz
          obtain ⟨hkp1Ge1, hkLe, hvOut, hcombDen⟩ := hcombP hkp1Nz
          obtain ⟨hhCL, _, htm'L, htc'L, hbpCL, _, _, RhdrC, hsepHC, hreHC⟩ :=
            intWorkMem_split_hdr hmC
          clear hmC hwmL hcombP
          refine wp_step_sub_i64 (wp_mul_add (wp_step_add_i64
            (wp_store_array64 (addr_mul8_imm work 1) (hhCL ▸ by decide) hsepHC fun m1 hm1 => ?_)))
          refine wp_mul_add (wp_step_sub_i64
            (wp_store_array64 (addr_mul8_imm work 2) (int_set_lt (hhCL ▸ by decide))
              hm1 fun m2 hm2 => ?_))
          refine wp_add_sub_mul_add (wp_store_array64
            (addr_stk_slot work 64 2 _ (by decide) (by decide) (by decide) hsp2' hspLe)
            (int_set_lt (int_set_lt (hhCL ▸ hh0L ▸ hhAB))) hm2 fun m3 hm3 => ?_)
          refine wp_add_sub_mul_add (wp_store_array64
            (addr_stk_slot work 128 2 _ (by decide) (by decide) (by decide) hsp2' hspLe)
            (int_set_lt (int_set_lt (int_set_lt (hhCL ▸ hh0L ▸ hhAL)))) hm3 fun m4 hm4 => ?_)
          refine wp_add_sub_mul_add (wp_step_and_i64 (wp_store_array64
            (addr_stk_slot work 192 2 _ (by decide) (by decide) (by decide) hsp2' hspLe)
            (int_set_lt (int_set_lt (int_set_lt (int_set_lt (hhCL ▸ hh0L ▸ hhAI)))))
            hm4 fun mF hmF => ?_))
          dsimp only [Arg.val] at hmF
          have hwmF := hreHC _ mF
            (int_len_set (int_len_set (int_len_set (int_len_set (int_len_set hhCL))))) hmF
          have hkEq : (kp1 - 1#64).toNat = kp1.toNat - 1 := bv64_sub_ofNat_toNat kp1 1 hkp1Ge1
          have hpreDen {α : Type} [CommRing α] (ctx : Context α) :=
            int_addsub_pre_den (hpL ▸ hwf0.2.1)
              (htm0L ▸ Nat.le_trans habBnd (int_le_of_add_le hfitA))
              (htc0L ▸ Nat.le_trans habBnd (int_le_of_add_le hfitA))
              (htm1L ▸ hfitA) (htc1L ▸ hfitA)
              (htm2L ▸ Nat.add_assoc _ _ _ ▸ hfitAB) (htc2L ▸ Nat.add_assoc _ _ _ ▸ hfitAB)
              hbPref hb1 (hbpLL ▸ hb2) htm2P htc2P hpsA
              (fun u hu => hwf0.2.2.2.2.2.2.2.2.2.1 _
                (httEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu _) habBnd))
              (fun ctx => hjEq ▸ hden2 ctx) ctx
          have hpost := int_op_addsub_post (k := kp1 - 1#64)
            hhCL hpL htm0L htm2L htm'L htc0L htc2L htc'L hbp0L hbpLL hbpCL hu58 hwf0 hideal0 hsp2
            habEq halEq haiEq hbbEq hblEq hbiEq httEq hfitAB
            (fun u h7 h8 h9 h14 h15 => (hhdrCOth u h7 h8 h9 h14 h15).trans (hhdrOth u h7))
            (Nat.le_trans hb1 hbC1) hbC2 (take_prefix_trans hb1 hbPref hbCPref)
            (htmCPref.trans (take_prefix_trans (Nat.le_add_right _ _) htm1P htm2P))
            (htcCPref.trans (take_prefix_trans (Nat.le_add_right _ _) htc1P htc2P))
            (by rw [hkEq, ← habSum]; exact hkLe)
            (fun u hu => by rw [hkEq] at hu; exact hvOut u hu)
            (fun ctx => by rw [hkEq, ← habSum]; exact hcombDen ctx) hpreDen
          dsimp only at hpost
          have h5Eq : (((((hdrC.set 1 (hdr0[1]'hh1 + (kp1 - 1))).set 2 (hdr0[2]'hh2 - 1)).set
              (64 + ((hdr0[2]'hh2).toNat - 2)) (hdr0[1]'hh1)).set
              (128 + ((hdr0[2]'hh2).toNat - 2)) (kp1 - 1)).set
              (192 + ((hdr0[2]'hh2).toNat - 2))
              (hdr0[192 + ((hdr0[2]'hh2).toNat - 2)]'hhAI &&&
                hdr0[192 + ((hdr0[2]'hh2).toNat - 1)]'hhBI)) =
              ((((hdrC.set 1 (hdr0[1]'hh1 + (kp1 - 1#64))).set 2 (hdr0.getD 2 0#64 - 1#64)).set
                (64 + ((hdr0.getD 2 0#64).toNat - 2)) (hdr0[1]'hh1)).set
                (128 + ((hdr0.getD 2 0#64).toNat - 2)) (kp1 - 1#64)).set
                (192 + ((hdr0.getD 2 0#64).toNat - 2))
                (hdr0[192 + ((hdr0[2]'hh2).toNat - 2)]'hhAI &&&
                  hdr0[192 + ((hdr0[2]'hh2).toNat - 1)]'hhBI) := by
            rw [← hspEq]; rfl
          rw [← h5Eq] at hpost
          exact hQ 1#64 _ tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC mF hwmF
            fun _ => ⟨hsp2, hpost⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
