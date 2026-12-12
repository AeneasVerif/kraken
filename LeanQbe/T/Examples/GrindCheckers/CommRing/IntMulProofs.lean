/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntMulRowProofs
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# `GrindCheckers.CommRing.IntMulProofs`: Profile B Slice Multiplication WP Proof

Proves `crp_int_mul_slices_wp` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext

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

private theorem wp_add_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (d.val + (a.val + b.val) * c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c, ())) fun q =>
      .let_ (Op.mk (.add i64) (d, .var q.1, ())) k) m :=
  wp_step_add_i64 (wp_mul_add hk)

private theorem wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X t m) (he : a.val ≠ b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_eq_beq]
  exact ⟨fun h => ht (beq_iff_eq.mp h), fun h => he (beq_eq_false_iff_ne.mp h)⟩

private theorem wp_jnz_ult {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat ≤ a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ult_eq]; unfold BitVec.ult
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

private theorem sep2_1 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (A ⋆ (B ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep2_2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ (A ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem ms_len_set {l : List (BitVec 64)} {i n : Nat} {v : BitVec 64}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

/-- `crp_int_mul_slices` satisfies `intMulSlicesSpec`. -/
public theorem crp_int_mul_slices_wp (Γ : Env)
    (hRow : Γ.Has "crp_int_mul_row" intMulRowSpec15)
    (hComb : Γ.Has "crp_int_combine" intCombineSpec) :
    ∀ xs m Q X, intMulSlicesSpec xs m Q X → Func.wp Γ crp_int_mul_slices_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (abase : BitVec 64), (alen : BitVec 64),
      (bbase : BitVec 64), (blen : BitVec 64), ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, habnd, hbbnd, hQ⟩
  have hspH := intWorkMem_split_hdr hm
  have hhL := hspH.1; have hpL := hspH.2.1; have htmL := hspH.2.2.1
  have htcL := hspH.2.2.2.1; have hbpL := hspH.2.2.2.2.1; have hu58 := hspH.2.2.2.2.2.2.1
  rcases hspH.2.2.2.2.2.2.2 with ⟨Rhdr, hsepH, hreH⟩
  clear hspH hm
  have hh1 : 1 < hdr.length := hhL ▸ by decide
  have httEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
  have huLt64 : unit.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
        (Nat.le_add_left _ 2048)) hu58) (by decide)
  unfold Func.wp crp_int_mul_slices_body
  dsimp only [op1, op2]
  refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 hsepH ?_)
  refine wp_join_group (ts := [])
    (fun () ml => ml = mem ∧ (alen = 0#64 ∨ blen = 0#64))
    (fun _ () ml ⟨hml, h0⟩ => ?_) (fun J0 hJ0 => ?_)
  · subst hml; dsimp only [Blocks.get_here]
    refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 5) (hhL ▸ by decide)
      hsepH fun m1 hm1 => ?_)
    refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 6)
      (by rw [List.length_set, hhL]; decide) hm1 fun m2 hm2 => ?_)
    dsimp only [Arg.val] at hm2
    have hpk2' : (hdr.set 5 (hdr[1]'hh1)).set 6 0 = (hdr.set 5 (hdr.getD 1 0#64)).set 6 0#64 := by
      rw [httEq]; rfl
    have hwm2 := hreH _ m2 (ms_len_set (ms_len_set hhL)) hm2
    exact hQ 1#64 _ pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut m2 hwm2
      fun _ => int_mul_slices_zero_post hhL hpL htmL htcL hbpL hwf hideal h0 hpk2'
  · refine wp_jnz_eq (fun ha0 => by rw [wp_jump]; exact hJ0 () mem ⟨rfl, Or.inl ha0⟩) fun _ => ?_
    refine wp_jnz_eq (fun hb0 => by rw [wp_jump]; exact hJ0 () mem ⟨rfl, Or.inr hb0⟩) fun _ => ?_
    clear hJ0
    refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_)))
    refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 14) (hhL ▸ by decide)
      hsepH fun m0 hm0 => ?_)
    dsimp only [Arg.val] at hm0
    have hwm0 := hreH _ m0 (ms_len_set hhL) hm0
    clear hsepH hreH hm0
    refine wp_loop_inv (ts := [i64])
      (fun (i, ()) ml =>
        ∃ (hdr1 pool1 tm1 tc1 bnPool1 bnA1 bnB1 bnOut1 : List (BitVec 64)),
          (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpMon tmpCoef ix ix2
            bnPool1 bnA1 bnB1 bnOut1 ⋆ R) ml ∧
          i.toNat ≤ alen.toNat ∧
          (∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
            hdr1.getD u 0#64 = hdr.getD u 0#64) ∧
          (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat ∧
          (hdr1.getD 0 0#64).toNat ≤ 3 * unit.toNat ∧
          pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat ∧
          (hdr.getD 7 0#64).toNat ≤ (hdr1.getD 7 0#64).toNat ∧
          (hdr1.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
          bnPool1.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat ∧
          (hdr.getD 1 0#64).toNat + (hdr1.getD 14 0#64).toNat ≤ unit.toNat ∧
          tm1.take (hdr.getD 1 0#64).toNat = tmon.take (hdr.getD 1 0#64).toNat ∧
          tc1.take (hdr.getD 1 0#64).toNat = tcoef.take (hdr.getD 1 0#64).toNat ∧
          (∀ k < (hdr.getD 1 0#64).toNat + (hdr1.getD 14 0#64).toNat,
            MonValid pool1 (hdr1.getD 0 0#64).toNat (tm1.getD k 0#64).toNat ∧
            CoefValid bnPool1 (hdr1.getD 7 0#64).toNat (tc1.getD k 0#64)) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool1 bnPool1
                (polySlice tm1 tc1 (hdr.getD 1 0#64).toNat (hdr1.getD 14 0#64).toNat) =
              polyDenB ctx pool bnPool (polySlice tmon tcoef abase.toNat i.toNat) *
                polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat)))
      (fun (i, ()) _ => alen.toNat - i.toNat)
      (fun J hJ => ?_) (fun J ((i : BitVec 64), ()) ml hinv ih => ?_)
    · rw [wp_jump]; dsimp only [vals, Arg.val]
      have hg0 : (hdr.set 14 0).getD 0 0#64 = hdr.getD 0 0#64 :=
        bv64_getD_set_ne _ 14 0 _ (by decide)
      have hg7 : (hdr.set 14 0).getD 7 0#64 = hdr.getD 7 0#64 :=
        bv64_getD_set_ne _ 14 7 _ (by decide)
      have hg14 : (hdr.set 14 0).getD 14 0#64 = 0#64 :=
        bv64_getD_set_self _ 14 _ (hhL ▸ by decide)
      refine hJ _ m0 ⟨_, pool, tmon, tcoef, bnPool, bnA, bnB, bnOut, hwm0, Nat.zero_le _,
        fun u _ _ _ _ h14 _ => bv64_getD_set_ne _ 14 u _ h14.symm,
        by rw [hg0]; exact Nat.le_refl _, by rw [hg0]; exact hwf.2.1, rfl,
        by rw [hg7]; exact Nat.le_refl _, by rw [hg7]; exact hwf.2.2.2.2.1, rfl,
        by rw [hg14, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
           exact hwf.2.2.2.2.2.1,
        rfl, rfl,
        fun k hk => by
          rw [hg0, hg7]; rw [hg14] at hk
          exact hwf.2.2.2.2.2.2.2.2.2.1 k hk,
        fun ctx => by
          rw [hg14]
          simp only [show (0#64 : BitVec 64).toNat = 0 from rfl,
            show (0 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polyDenB, Semiring.zero_mul]⟩
    · rcases hinv with ⟨hdr1, pool1, tm1, tc1, bnPool1, bnA1, bnB1, bnOut1,
        hwm1, hile, hh1Oth, hmLe, hmU, hp1Pref, hbLe1, hbU1, hbp1Pref, hfit, htm1Pref, htc1Pref,
        hv1, hden1⟩
      clear hwm0
      dsimp only [Blocks.get_here]
      refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
      · -- `i < alen`
        dsimp only [Arg.val] at hilt
        obtain ⟨htm1L, htc1L, _, _, Rtc, hsepTC, _⟩ := intWorkMem_split_tmc hwm1
        have haiLt : abase.toNat + i.toNat < (hdr.getD 1 0#64).toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habnd
        have haiU : abase.toNat + i.toNat < unit.toNat :=
          Nat.lt_of_lt_of_le haiLt hwf.2.2.2.2.2.1
        have hai64 : abase.toNat + i.toNat < 2 ^ 64 := Nat.lt_trans haiU huLt64
        have hsrcLtM : abase.toNat + i.toNat < tm1.length := htm1L ▸ haiU
        have hsrcLtC : abase.toNat + i.toNat < tc1.length := htc1L ▸ haiU
        refine wp_add_mul_add (wp_load_array64
          (addr_add_mul8 (intPtrTmon work unit) abase i hai64) hsrcLtM (sep2_1 hsepTC) ?_)
        refine wp_add_mul_add (wp_load_array64
          (addr_add_mul8 (intPtrTcoef work unit) abase i hai64) hsrcLtC (sep2_2 hsepTC) ?_)
        clear hsepTC
        have hp1L : pool1.length = 3 * unit.toNat := (intWorkMem_to_sep hwm1).2.1
        have hbp1L : bnPool1.length = 4 * unit.toNat :=
          (intWorkMem_to_sep hwm1).2.2.2.2.2.2.2.2.1
        have hsrcM : tm1[abase.toNat + i.toNat]'hsrcLtM =
            tmon.getD (abase.toNat + i.toNat) 0#64 :=
          (bv64_getElem_getD0 tm1 hsrcLtM rfl).trans
            (list_getD_prefix 0#64 htm1Pref haiLt
              (htmL ▸ hwf.2.2.2.2.2.1) (htm1L ▸ hwf.2.2.2.2.2.1))
        have hsrcC : tc1[abase.toNat + i.toNat]'hsrcLtC =
            tcoef.getD (abase.toNat + i.toNat) 0#64 :=
          (bv64_getElem_getD0 tc1 hsrcLtC rfl).trans
            (list_getD_prefix 0#64 htc1Pref haiLt
              (htcL ▸ hwf.2.2.2.2.2.1) (htc1L ▸ hwf.2.2.2.2.2.1))
        have hp1_0 : pool1.getD 0 0#64 = 0#64 := by
          rw [list_getD_prefix 0#64 hp1Pref hwf.1 (hpL ▸ hwf.2.1)
            (hp1L ▸ Nat.le_trans hmLe hmU)]
          exact hwf.2.2.1
        have hh1_1 : hdr1.getD 1 0#64 = hdr.getD 1 0#64 :=
          hh1Oth 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have haiV := hwf.2.2.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat) haiLt
        have hmaV1 : MonValid pool1 (hdr1.getD 0 0#64).toNat
            (tm1[abase.toNat + i.toNat]'hsrcLtM).toNat := by
          rw [hsrcM]; exact (monValid_prefix hp1Pref hmLe (hp1L ▸ hmU) haiV.1).1
        have hcaV1 : CoefValid bnPool1 (hdr1.getD 7 0#64).toNat
            (tc1[abase.toNat + i.toNat]'hsrcLtC) := by
          rw [hsrcC]; exact (coefValid_prefix hbp1Pref hbLe1 (hbp1L ▸ hbU1) haiV.2).1
        refine call_step hRow ⟨hdr1, pool1, tm1, tc1, tmpMon, tmpCoef, ix, ix2,
          bnPool1, bnA1, bnB1, bnOut1, R, hwm1,
          Nat.le_trans hwf.1 hmLe, hmU, hp1_0, Nat.le_trans hwf.2.2.2.1 hbLe1, hbU1,
          by rw [hh1_1]; exact hfit,
          by dsimp only [Arg.val]; rw [hh1_1]; exact hbbnd,
          hmaV1, hcaV1, by rw [hh1_1]; exact hv1, ?_⟩
        intro r hdr2 pool2 tm2 tc2 bnPool2 bnA2 bnB2 bnOut2 m2 hm2 hrowPost
        dsimp only [vals, Tup.map, Arg.val] at hm2 hrowPost ⊢
        refine wp_jnz_eq
          (fun _ => hQ 0#64 hdr2 pool2 tm2 tc2 tmpMon tmpCoef ix ix2
            bnPool2 bnA2 bnB2 bnOut2 m2 hm2 (fun h => absurd rfl h))
          fun hrnz => ?_
        dsimp only [Arg.val] at hrnz
        obtain ⟨hh2Oth, hm2Le, hm2U, hp2Pref, hb2Le, hb2U, hbp2Pref,
          _, hfit2, htm2Pref, htc2Pref, hv2, hrowDen⟩ := hrowPost hrnz
        rw [hh1_1] at hfit2 htm2Pref htc2Pref hv2
        have hi1 : (i + 1).toNat = i.toNat + 1 :=
          Common.bv64_add1_toNat i (Nat.lt_of_le_of_lt
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) haiU)) huLt64)
        refine wp_step_add_i64 ?_
        rw [wp_jump]; dsimp only [vals, Arg.val]
        refine ih (i + 1, ()) m2 (by dsimp only; rw [hi1]; omega)
          ⟨hdr2, pool2, tm2, tc2, bnPool2, bnA2, bnB2, bnOut2, hm2, by rw [hi1]; exact hilt,
            fun u h0 h7 h8 h9 h14 h15 =>
              (hh2Oth u h0 h7 h8 h9 h14 h15).trans (hh1Oth u h0 h7 h8 h9 h14 h15),
            Nat.le_trans hmLe hm2Le, hm2U, take_prefix_trans hmLe hp1Pref hp2Pref,
            Nat.le_trans hbLe1 hb2Le, hb2U, take_prefix_trans hbLe1 hbp1Pref hbp2Pref,
            hfit2,
            take_prefix_trans (Nat.le_add_right _ _) htm1Pref htm2Pref,
            take_prefix_trans (Nat.le_add_right _ _) htc1Pref htc2Pref,
            hv2, ?_⟩
        exact int_mul_slices_step_den hp1L htmL htcL htm1L htc1L hbp1L
          hwf rfl habnd hbbnd hilt hh1_1 hmLe hmU hbLe1 hbU1 hp1Pref hbp1Pref
          htm1Pref htc1Pref hu58 hden1
          (fun ctx => by have h := hrowDen ctx; rwa [hsrcM, hsrcC] at h)
      · -- `i == alen`
        dsimp only [Arg.val] at hige
        have hieq : i.toNat = alen.toNat := Nat.le_antisymm hile hige
        obtain ⟨hh1L, hp1L, htm1L, htc1L, hbp1L, _, _, Rhdr1, hsepH1, _⟩ :=
          intWorkMem_split_hdr hwm1
        have hh14 : 14 < hdr1.length := hh1L ▸ by decide
        have hcntEq : hdr1[14]'hh14 = hdr1.getD 14 0#64 := bv64_getElem_getD0 hdr1 hh14 rfl
        refine wp_mul_add (wp_load_array64 (i := 14) (addr_mul8_imm work 14) hh14 hsepH1 ?_)
        clear hsepH1
        refine call_step hComb ⟨hdr1, pool1, tm1, tc1, tmpMon, tmpCoef, ix, ix2,
          bnPool1, bnA1, bnB1, bnOut1, (hdr1.getD 0 0#64).toNat, R, hwm1,
          hp1L ▸ hmU, Nat.le_trans hwf.2.2.2.1 hbLe1, hbU1,
          by dsimp only [vals, Tup.map, Arg.val]; rw [httEq, hcntEq]; exact hfit,
          fun j hj => by
            dsimp only [vals, Tup.map, Arg.val] at hj ⊢
            rw [httEq]; rw [hcntEq] at hj
            exact hv1 ((hdr.getD 1 0#64).toNat + j) (Nat.add_lt_add_left hj _), ?_⟩
        intro kp1 hdr2 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2 bnPool2 bnA2 bnB2 bnOut2 m3
          hm3 hh2Oth hbLe2 hbU2 hbp2Pref htm2Pref htc2Pref hcombP
        dsimp only [vals, Tup.map, Arg.val] at hm3 ⊢
        refine wp_jnz_eq
          (fun _ => hQ 0#64 hdr2 pool1 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2
            bnPool2 bnA2 bnB2 bnOut2 m3 hm3 (fun h => absurd rfl h))
          fun hkp1Nz => ?_
        dsimp only [Arg.val] at hkp1Nz
        obtain ⟨hkp1Ge1, hkLe, hv2, hcombDen⟩ := hcombP hkp1Nz
        obtain ⟨hh2L, _, htm2L, htc2L, hbp2L, _, _, Rhdr2, hsepH2, hreH2⟩ :=
          intWorkMem_split_hdr hm3
        clear hm3 hwm1 hcombP
        refine wp_step_sub_i64 (wp_mul_add (wp_step_add_i64
          (wp_store_array64 (addr_mul8_imm work 1) (hh2L ▸ by decide) hsepH2 fun m4 hm4 => ?_)))
        refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 5)
          (by rw [List.length_set, hh2L]; decide) hm4 fun m5 hm5 => ?_)
        refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 6)
          (by rw [List.length_set, List.length_set, hh2L]; decide) hm5 fun mF hmF => ?_)
        dsimp only [Arg.val] at hmF
        have hwmF := hreH2 _ mF (ms_len_set (ms_len_set (ms_len_set hh2L))) hmF
        have hkp1Sub : (kp1 - 1#64).toNat = kp1.toNat - 1 :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hkp1Ge1)
        have h15lt : 15 < hdr1.length := hh1L ▸ by decide
        have hg1F0 : (hdr1.set 15 (hdr.getD 15 0#64)).getD 0 0#64 = hdr1.getD 0 0#64 :=
          bv64_getD_set_ne _ 15 0 _ (by decide)
        have hg1F7 : (hdr1.set 15 (hdr.getD 15 0#64)).getD 7 0#64 = hdr1.getD 7 0#64 :=
          bv64_getD_set_ne _ 15 7 _ (by decide)
        exact hQ 1#64 _ pool1 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2
          bnPool2 bnA2 bnB2 bnOut2 mF hwmF fun _ =>
          int_mul_slices_post (hdr1 := hdr1.set 15 (hdr.getD 15 0#64))
            (cnt := hdr1[14]'hh14) (k := kp1 - 1#64)
            hhL hpL hp1L htmL htcL htm1L htc1L htm2L htc2L hbpL hbp1L hbp2L hwf hideal httEq
            (by rw [hg1F0]; exact hmLe) (by rw [hg1F0]; exact hmU)
            (by rw [hg1F7]; exact hbLe1) (by rw [hg1F7]; exact hbLe2) hbU2
            hp1Pref hbp1Pref (by rw [hg1F7]; exact hbp2Pref)
            (by rw [httEq, hcntEq]; exact hfit) (by rw [hkp1Sub]; exact hkLe)
            (fun u h0 h7 h8 h9 h14 => by
              by_cases h15 : u = 15
              · subst h15; exact bv64_getD_set_self hdr1 15 _ h15lt
              · rw [bv64_getD_set_ne _ 15 u _ (Ne.symm h15)]
                exact hh1Oth u h0 h7 h8 h9 h14 h15)
            (fun u h7 h8 h9 h14 h15 => by
              rw [bv64_getD_set_ne _ 15 u _ (Ne.symm h15)]
              exact hh2Oth u h7 h8 h9 h14 h15)
            hh2L (httEq.symm ▸ htm1Pref) (httEq.symm ▸ htc1Pref) htm2Pref htc2Pref
            (by rw [httEq, hcntEq, hg1F0, hg1F7]; exact hv1)
            (by rw [hkp1Sub, hg1F0]; exact hv2)
            (fun ctx => by rw [httEq, hcntEq, ← hieq]; exact hden1 ctx)
            (fun ctx => by rw [hkp1Sub]; exact hcombDen ctx) rfl hu58

end LeanQbe.T.Examples.GrindCheckers.CommRing
