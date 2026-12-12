/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCertProofs
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit

/-!
# `GrindCheckers.CommRing.IntCheckProofs`: Profile B Top-Level Checker WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_int_check_words_wp` (delegating Mode 0 / Mode 1 / Mode 2 to `intRpnKit` in `RpnEvalStepKit`)
* `crp_int_check_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Examples.GrindCheckers.Common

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

private theorem wp_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c.val + a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.add i64) (c, .var p.1, ())) k) m :=
  wp_step_mul_i64 (wp_step_add_i64 hk)

private theorem wp_step_and_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_lshr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, b, ())) k) m := by
  rw [wp_let_lshr_eq]; dsimp only [lift2, i64]; exact hk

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

private theorem int_has_loadHyps {Γ : Env} (h : Γ.Has "crp_int_load_hyps" intLoadHypsSpec) :
    Γ.Has "crp_int_load_hyps" intRpnKit.loadHypsSpec := by
  intro xs m Q X hs
  rcases hs with ⟨hdr, st, ps, R, hs⟩
  rcases hs with ⟨hm, h1, h2, h3, h4, h5, h6, h7, hwf, hideal, hQ⟩
  refine h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, ps, R, hm, h1, h2, h3, h4, h5, h6, h7, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun pos hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
      hQ pos hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
        fun hpos => ?_⟩
  obtain ⟨a, hwf', hideal', b, c, d, e⟩ := hp hpos
  exact ⟨a, hwf', (intRpnKit_ideal_iff _ _).mpr hideal', b, c, d,
    fun ⟨α, inst⟩ ctx => @e α inst ctx⟩

private theorem int_has_evalDiff {Γ : Env} (h : Γ.Has "crp_int_eval_diff" intEvalDiffSpec) :
    Γ.Has "crp_int_eval_diff" intRpnKit.evalDiffSpec := by
  intro xs m Q X hs
  rcases hs with ⟨hdr, st, ps, R, hs⟩
  rcases hs with ⟨hm, h1, h2, h3, hwf, hideal, hQ⟩
  refine h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, ps, R, hm, h1, h2, h3, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2', hden⟩ := hp hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2',
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

private theorem int_has_checkCertEq {Γ : Env}
    (h : Γ.Has "crp_int_check_cert_eq" intCheckCertEqSpec) :
    Γ.Has "crp_int_check_cert_eq" intRpnKit.checkCertEqSpec := by
  intro xs m Q X hs
  rcases hs with ⟨hdr, st, cs, R, hs⟩
  rcases hs with ⟨hm, h1, h2, h3, hwf, hideal, hQ⟩
  exact h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, cs, R, hm, h1, h2, h3, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
        fun hr ⟨α, inst⟩ ctx => @hp hr α inst ctx⟩

private theorem int_has_checkCertUnsat {Γ : Env}
    (h : Γ.Has "crp_int_check_cert_unsat" intCheckCertUnsatSpec) :
    Γ.Has "crp_int_check_cert_unsat"
      (intRpnKit.checkCertUnsatSpec fun hdr st =>
        ∀ {α : Type} [CommRing α] [IsCharP α 0] (ctx : Context α),
          (∀ j < (hdr.getD 3 0#64).toNat,
            intHypDen ctx hdr st.pool st.tmon st.tcoef st.bnPool j = 0) → False) := by
  intro xs m Q X hs
  rcases hs with ⟨hdr, st, cs, R, hs⟩
  rcases hs with ⟨hm, h1, h2, h3, hwf, hideal, hQ⟩
  exact h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, cs, R, hm, h1, h2, h3, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' hp⟩

private theorem addr_mul8_imm (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * 8 = p + BitVec.ofNat 64 (8 * i) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

private theorem sep_prob_front {P C W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ W ⋆ R) m) : (P ⋆ (C ⋆ W ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep_work_front {P C W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ W ⋆ R) m) : (W ⋆ (P ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep_work_back {P C W R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (P ⋆ C ⋆ R)) m) : (P ⋆ C ⋆ W ⋆ R) m := sep_cast h (by ac_rfl)

private theorem set_len {l : List (BitVec 64)} {i : Nat} {v : BitVec 64} {k : Nat}
    (h : k < l.length) : k < (l.set i v).length := by
  rw [List.length_set]; exact h

/-- `crp_int_check_words` satisfies `intCheckWordsSpec`. -/
public theorem crp_int_check_words_wp (Γ : Env)
    (hHyps : Γ.Has "crp_int_load_hyps" intLoadHypsSpec)
    (hDiff : Γ.Has "crp_int_eval_diff" intEvalDiffSpec)
    (hCertEq : Γ.Has "crp_int_check_cert_eq" intCheckCertEqSpec)
    (hCertUnsat : Γ.Has "crp_int_check_cert_unsat" intCheckCertUnsatSpec) :
    ∀ xs m Q X, intCheckWordsSpec xs m Q X → Func.wp Γ crp_int_check_words_body xs m Q X := by
  rintro ⟨(prob : BitVec 64), (pwords : BitVec 64), (cert : BitVec 64), (cwords : BitVec 64),
      (work : BitVec 64), (wwords : BitVec 64), ⟨⟩⟩ mem Q X hs
  rcases hs with ⟨ps, cs, ws, R, hm, hpsL, hcsL, hwsL, hps58, hcs58, hws58, hQ⟩
  have hfail0 : Q (0#64, ()) mem := hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
  unfold Func.wp crp_int_check_words_body
  dsimp only [op1, op2]
  refine wp_jnz_ult (fun _ => hfail0) fun hcP => ?_
  refine wp_jnz_ult (fun _ => hfail0) fun hcW => ?_
  have hp2 : 2 ≤ ps.length := hpsL.symm ▸ hcP
  have hw3072 : 3072 ≤ ws.length := hwsL.symm ▸ hcW
  obtain ⟨_, hu64, hfitW⟩ := int_unit_of_wwords hwsL hw3072 hws58
  have hp0lt : 0 < ps.length := Nat.lt_of_lt_of_le (by decide) hp2
  have hp1lt : 1 < ps.length := Nat.lt_of_lt_of_le (by decide) hp2
  refine wp_step_sub_i64 (wp_step_lshr_i64 (wp_mul_add
    (wp_load_array64 (i := 0) (addr_mul8_imm prob 0) hp0lt (sep_prob_front hm) ?_)))
  refine wp_step_and_i64 (wp_jnz_ne (fun _ => hfail0) fun _ => ?_)
  refine wp_step_lshr_i64 (wp_mul_add
    (wp_load_array64 (i := 1) (addr_mul8_imm prob 1) hp1lt (sep_prob_front hm) ?_))
  refine wp_step_and_i64 ?_
  have h2048lt : 2048 < ws.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
      (Nat.lt_of_lt_of_le (by decide : 0 < 16 * 64) (Nat.mul_le_mul_left 16 hu64))) hfitW
  have h9lt : 2048 + 9 * ((wwords - 2048#64) >>> (4 : Nat)).toNat < ws.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 9 ≤ 15))
        (Nat.mul_lt_mul_of_pos_right (by decide : 15 < 16)
          (Nat.lt_of_lt_of_le (by decide : 0 < 64) hu64))) 2048) hfitW
  have ha9 : work + (2048 + 9 * ((wwords - 2048) >>> 4)) * 8 =
      work + BitVec.ofNat 64
        (8 * (2048 + 9 * ((wwords - 2048#64) >>> (4 : Nat)).toNat)) := by
    have hlt64 : 2048 + 9 * ((wwords - 2048#64) >>> (4 : Nat)).toNat < 2 ^ 64 :=
      Nat.lt_trans h9lt (Nat.lt_trans hws58 (by decide))
    have hadd : ((2048 : BitVec 64) + 9 * ((wwords - 2048) >>> 4)).toNat =
        2048 + 9 * ((wwords - 2048#64) >>> (4 : Nat)).toNat := by
      change ((2048#64 : BitVec 64) + 9#64 * ((wwords - 2048#64) >>> (4 : Nat))).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_mul,
        show (2048#64 : BitVec 64).toNat = 2048 from rfl,
        show (9#64 : BitVec 64).toNat = 9 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ 2048) hlt64),
        Nat.mod_eq_of_lt hlt64]
    exact Common.addr_mul8 work _ _ hadd
  have hlt : ∀ {k}, k < 2048 → k < ws.length := fun hk => Nat.lt_trans hk h2048lt
  refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 0) (hlt (by decide))
    (sep_work_front hm) fun m1 hm1 => ?_)
  refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 1) (set_len (hlt (by decide)))
    hm1 fun m2 hm2 => ?_)
  refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 2) (set_len (set_len (hlt (by decide))))
    hm2 fun m3 hm3 => ?_)
  refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 3)
    (set_len (set_len (set_len (hlt (by decide))))) hm3 fun m4 hm4 => ?_)
  refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 4)
    (set_len (set_len (set_len (set_len (hlt (by decide)))))) hm4 fun m5 hm5 => ?_)
  refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 7)
    (set_len (set_len (set_len (set_len (set_len (hlt (by decide)))))))
    hm5 fun m6 hm6 => ?_)
  refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 2048)
    (set_len (set_len (set_len (set_len (set_len (set_len h2048lt))))))
    hm6 fun m7 hm7 => ?_)
  refine wp_step_mul_i64 (wp_step_add_i64 (wp_mul_add (wp_store_array64 ha9
    (set_len (set_len (set_len (set_len (set_len (set_len (set_len h9lt)))))))
    hm7 fun m8 hm8 => ?_)))
  dsimp only [Arg.val] at hm8
  have hpk8L : ((((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set
      4 0#64).set 7 1#64).set 2048 0#64).set
      (2048 + 9 * ((wwords - 2048#64) >>> (4 : Nat)).toNat) 0#64).length = ws.length := by
    repeat rw [List.length_set]
  have hfail1 : Q (0#64, ()) m8 :=
    hQ 0#64 _ m8 hpk8L (sep_work_back hm8) (fun h => absurd h (by decide))
  obtain ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0, tail,
    htailL, hwm0, hwf0, hideal0, hsp0, hnh0, hns0⟩ :=
    int_work_init_split hu64 hfitW hws58 rfl hm8
  have hwm0' : (intRpnKit.WorkMem work ((wwords - 2048#64) >>> (4 : Nat)).toNat hdr0
      ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩ ⋆ array64 prob ps ⋆
      (array64 (work + BitVec.ofNat 64
        (8 * (2048 + 16 * ((wwords - 2048#64) >>> (4 : Nat)).toNat)))
        tail ⋆ array64 cert cs ⋆ R)) m8 := sep_cast hwm0 (by ac_rfl)
  have hideal0' : intRpnKit.IdealSound hdr0
      ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩ :=
    (intRpnKit_ideal_iff _ _).mpr hideal0
  have hw0Eq : ps[0]'hp0lt = ps.getD 0 0#64 := bv64_getElem_getD0 ps hp0lt rfl
  have hw1Eq : ps[1]'hp1lt = ps.getD 1 0#64 := bv64_getElem_getD0 ps hp1lt rfl
  refine wp_jnz_eq (fun hcMode0 => ?_) fun _ => ?_
  · -- Mode 0 (`RING_EQ`)
    refine wp_jnz_ne (fun _ => hfail1) fun hcN2 => ?_
    dsimp only [Arg.val] at hcMode0 hcN2
    have hmode0 : (ps.getD 0 0#64 >>> 32).toNat = 0 := by
      rw [← hw0Eq]; change (ps[0]'hp0lt >>> (32 : Nat)).toNat = 0
      have hc' : ps[0]'hp0lt >>> (32 : Nat) = 0#64 := hcMode0
      rw [hc']; rfl
    have hn2 : (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = 2 := by
      have hc' : ps[1]'hp1lt &&& 0xFFFFFFFF#64 = 2#64 := hcN2
      rw [← hw1Eq, hc']; rfl
    exact intRpnKit.check_words_mode0_wp (IntProbValid ps) "crp_int_eval_diff" Γ
      (int_has_evalDiff hDiff) prob pwords cert work ((wwords - 2048#64) >>> (4 : Nat))
      ps cs ws.length hdr0 _ _ R m8 Q X hpsL hps58 hsp0 hwf0 hideal0' hwm0'
      (fun _ _ _ _ hm' => int_work_rejoin htailL hfitW hws58 hm')
      (fun h => ⟨hp2, Or.inl ⟨hmode0, hn2,
        fun {α : Type} [inst : CommRing α] ctx => h ⟨α, inst⟩ ctx⟩⟩) hQ
  · refine wp_jnz_eq (fun hcMode1 => ?_) fun _ => ?_
    · -- Mode 1 (`IDEAL_EQ`)
      refine wp_jnz_ult (fun _ => hfail1) fun hcGe2 => ?_
      refine wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail1) fun hcLe256 => ?_)
      dsimp only [Arg.val] at hcMode1 hcGe2 hcLe256
      have hmode1 : (ps.getD 0 0#64 >>> 32).toNat = 1 := by
        rw [← hw0Eq]; change (ps[0]'hp0lt >>> (32 : Nat)).toNat = 1
        have hc' : ps[0]'hp0lt >>> (32 : Nat) = 1#64 := hcMode1
        rw [hc']; rfl
      have hn2 : 2 ≤ (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat := by
        rw [← hw1Eq]; exact hcGe2
      have hmEq : ((ps[1]'hp1lt &&& 4294967295#64) - 2#64).toNat =
          (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [← hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl] at hn2
          exact hn2)), show (2#64 : BitVec 64).toNat = 2 from rfl, hw1Eq]
      exact intRpnKit.check_words_mode1_wp (IntProbValid ps)
        "crp_int_load_hyps" "crp_int_eval_diff" "crp_int_check_cert_eq" Γ
        (int_has_loadHyps hHyps) (int_has_evalDiff hDiff) (int_has_checkCertEq hCertEq)
        prob pwords cert cwords work ((wwords - 2048#64) >>> (4 : Nat))
        ((ps[1]'hp1lt &&& 4294967295#64) - 2#64) ps cs ws.length hdr0 _ _ R m8 Q X
        hpsL hps58 hp2 hcsL hcs58 hcLe256 hsp0 hnh0 hns0 hwf0 hideal0' hwm0'
        (fun _ _ _ _ hm' => int_work_rejoin htailL hfitW hws58 hm')
        (fun h => ⟨hp2, Or.inr (Or.inl ⟨hmode1, hn2,
          fun {α : Type} [inst : CommRing α] ctx hhyps => by
            simpa [denoteGoalLhsK, denoteGoalRhsK, hmEq] using
              h ⟨α, inst⟩ ctx (by simpa [hmEq] using hhyps)⟩)⟩) hQ
    · refine wp_jnz_eq (fun hcMode2 => ?_) (fun _ => hfail1)
      -- Mode 2 (`IDEAL_UNSAT`)
      refine wp_jnz_ugt (fun _ => hfail1) fun hcLe256 => ?_
      dsimp only [Arg.val] at hcMode2 hcLe256
      have hmode2 : (ps.getD 0 0#64 >>> 32).toNat = 2 := by
        rw [← hw0Eq]; change (ps[0]'hp0lt >>> (32 : Nat)).toNat = 2
        have hc' : ps[0]'hp0lt >>> (32 : Nat) = 2#64 := hcMode2
        rw [hc']; rfl
      exact intRpnKit.check_words_mode2_wp (IntProbValid ps) _
        "crp_int_load_hyps" "crp_int_check_cert_unsat" Γ
        (int_has_loadHyps hHyps) (int_has_checkCertUnsat hCertUnsat)
        prob pwords cert cwords work ((wwords - 2048#64) >>> (4 : Nat))
        (ps[1]'hp1lt &&& 4294967295#64) ps cs ws.length hdr0 _ _ R m8 Q X
        hpsL hps58 hp2 hcsL hcs58 hcLe256 hsp0 hnh0 hns0 hwf0 hideal0' hwm0'
        (fun _ _ _ _ hm' => int_work_rejoin htailL hfitW hws58 hm')
        (fun hdrH _ hnhH hhypsDen hunsat =>
          ⟨hp2, Or.inr (Or.inr ⟨hmode2,
            fun {α : Type} [inst : CommRing α] [IsCharP α 0] ctx hhypsIn =>
              hunsat ctx fun h hh => by
                rw [hnhH] at hh
                exact hhypsDen ⟨α, inst⟩ ctx (by
                  simpa [hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl]
                    using hhypsIn) h hh⟩)⟩) hQ

/-- `crp_int_check` satisfies `intCheckSpec`. -/
public theorem crp_int_check_wp (Γ : Env)
    (hWords : Γ.Has "crp_int_check_words" intCheckWordsSpec) :
    ∀ xs m Q X, intCheckSpec xs m Q X → Func.wp Γ crp_int_check_body xs m Q X :=
  fun xs m Q X hspec =>
    func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_check_body crp_int_check_body xs m Q X rfl
      (crp_check_kit_wp IntProbValid (fun s => Γ (bv64ToIntSym s)) hWords xs m Q X hspec)

end LeanQbe.T.Examples.GrindCheckers.CommRing
