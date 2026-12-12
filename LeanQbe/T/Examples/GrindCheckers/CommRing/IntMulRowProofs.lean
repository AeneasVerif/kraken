/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntMulLemmas
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# `GrindCheckers.CommRing.IntMulRowProofs`: Profile B Row Multiplication WP Proof

Defines `intMulRowSpec15` (incorporating `crp_int_mul`'s scratch slot `15` allowance) and proves
`crp_int_mul_row_wp` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext

/-- Contract for `crp_int_mul_row(work, unit, ma, ca, bbase, blen)` allowing scratch slot `15`. -/
@[expose] public def intMulRowSpec15 : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, ma, ca, bbase, blen, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      let mtop := (hdr.getD 0 0#64).toNat
      let ttop := (hdr.getD 1 0#64).toNat
      let btop := (hdr.getD 7 0#64).toNat
      let cnt := (hdr.getD 14 0#64).toNat
      1 ≤ mtop ∧ mtop ≤ 3 * unit.toNat ∧ pool.getD 0 0#64 = 0#64 ∧
      1 ≤ btop ∧ btop ≤ 4 * unit.toNat ∧
      ttop + cnt ≤ unit.toNat ∧
      bbase.toNat + blen.toNat ≤ ttop ∧
      MonValid pool mtop ma.toNat ∧ CoefValid bnPool btop ca ∧
      (∀ k < ttop + cnt, MonValid pool mtop (tmon.getD k 0#64).toNat ∧
        CoefValid bnPool btop (tcoef.getD k 0#64)) ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon tmpCoef ix ix2 bnPool' bnA' bnB'
          bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          let mtop' := (hdr'.getD 0 0#64).toNat
          let btop' := (hdr'.getD 7 0#64).toNat
          let cnt' := (hdr'.getD 14 0#64).toNat
          (∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
            hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
          mtop ≤ mtop' ∧ mtop' ≤ 3 * unit.toNat ∧ pool'.take mtop = pool.take mtop ∧
          btop ≤ btop' ∧ btop' ≤ 4 * unit.toNat ∧ bnPool'.take btop = bnPool.take btop ∧
          cnt ≤ cnt' ∧ ttop + cnt' ≤ unit.toNat ∧
          tmon'.take (ttop + cnt) = tmon.take (ttop + cnt) ∧
          tcoef'.take (ttop + cnt) = tcoef.take (ttop + cnt) ∧
          (∀ k < ttop + cnt', MonValid pool' mtop' (tmon'.getD k 0#64).toNat ∧
            CoefValid bnPool' btop' (tcoef'.getD k 0#64)) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' ttop cnt') =
              polyDenB ctx pool bnPool (polySlice tmon tcoef ttop cnt) +
                (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
                  polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat))) →
        Q (r, ()) mem'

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

private theorem wp_jnz_uge {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat ≤ a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat < b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_uge_eq]; unfold BitVec.ule
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_le.mp (of_decide_eq_false h))⟩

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

private theorem sep2_2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ (A ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_2 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_2_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_3 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_3_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_4_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem mr_len_set {l : List (BitVec 64)} {i n : Nat} {v : BitVec 64}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

/-- `crp_int_mul_row` satisfies `intMulRowSpec15`. -/
public theorem crp_int_mul_row_wp (Γ : Env)
    (hIntMul : Γ.Has "crp_int_mul" intMulSpec)
    (hMonMul : Γ.Has "crp_mon_mul" monMulSpec) :
    ∀ xs m Q X, intMulRowSpec15 xs m Q X → Func.wp Γ crp_int_mul_row_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (ma : BitVec 64), (ca : BitVec 64),
      (bbase : BitVec 64), (blen : BitVec 64), ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hs⟩
  rcases hs with ⟨hm, hmtop1, hmtopLe, hp0, hb1, hbLe, hfit0, hbbnd, hmaV, hcaV, hv0, hQ⟩
  have hspH := intWorkMem_split_hdr hm
  have hhL := hspH.1; have hpL := hspH.2.1; have htmL := hspH.2.2.1
  have htcL := hspH.2.2.2.1; have hbpL := hspH.2.2.2.2.1; have hu58 := hspH.2.2.2.2.2.2.1
  rcases hspH.2.2.2.2.2.2.2 with ⟨Rhdr, hsepH, _⟩
  clear hspH
  have hh0 : 0 < hdr.length := hhL ▸ by decide
  have hh1 : 1 < hdr.length := hhL ▸ by decide
  have hh14 : 14 < hdr.length := hhL ▸ by decide
  have hmtopEq : hdr[0]'hh0 = hdr.getD 0 0#64 := bv64_getElem_getD0 hdr hh0 rfl
  have httopEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
  have hcntEq : hdr[14]'hh14 = hdr.getD 14 0#64 := bv64_getElem_getD0 hdr hh14 rfl
  have huLt64 : unit.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
        (Nat.le_add_left _ 2048)) hu58) (by decide)
  have hremEq : (unit - hdr[1]'hh1).toNat = unit.toNat - (hdr[1]'hh1).toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [httopEq]; exact Nat.le_trans (Nat.le_add_right _ _) hfit0))
  have hmcapEq : (3 * unit).toNat = 3 * unit.toNat := by
    rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 16))
          (Nat.le_add_left _ 2048)) hu58) (by decide))]
  unfold Func.wp crp_int_mul_row_body
  dsimp only [op1, op2]
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add (wp_step_mul_i64 ?_))))
  refine wp_mul_add (wp_load_array64 (i := 0) (addr_mul8_imm work 0) hh0 hsepH ?_)
  refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 hsepH ?_)
  refine wp_mul_add (wp_load_array64 (i := 14) (addr_mul8_imm work 14) hh14 hsepH ?_)
  refine wp_step_sub_i64 ?_
  clear hsepH
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (mtop, cnt, j, ()) ml =>
      ∃ (hdr1 pool1 tm1 tc1 bnPool1 bnA1 bnB1 bnOut1 : List (BitVec 64)),
        (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpMon tmpCoef ix ix2
          bnPool1 bnA1 bnB1 bnOut1 ⋆ R) ml ∧
        j.toNat ≤ blen.toNat ∧
        (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → hdr1.getD u 0#64 = hdr.getD u 0#64) ∧
        (hdr.getD 0 0#64).toNat ≤ mtop.toNat ∧ mtop.toNat ≤ 3 * unit.toNat ∧
        pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat ∧
        (hdr.getD 7 0#64).toNat ≤ (hdr1.getD 7 0#64).toNat ∧
        (hdr1.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
        bnPool1.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat ∧
        (hdr.getD 14 0#64).toNat ≤ cnt.toNat ∧
        (hdr.getD 1 0#64).toNat + cnt.toNat ≤ unit.toNat ∧
        tm1.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) =
          tmon.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) ∧
        tc1.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) =
          tcoef.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) ∧
        (∀ k < (hdr.getD 1 0#64).toNat + cnt.toNat,
          MonValid pool1 mtop.toNat (tm1.getD k 0#64).toNat ∧
          CoefValid bnPool1 (hdr1.getD 7 0#64).toNat (tc1.getD k 0#64)) ∧
        (∀ {α : Type} [CommRing α] (ctx : Context α),
          polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 (hdr.getD 1 0#64).toNat cnt.toNat) =
            polyDenB ctx pool bnPool
              (polySlice tmon tcoef (hdr.getD 1 0#64).toNat (hdr.getD 14 0#64).toNat) +
              (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
                polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat j.toNat)))
    (fun (_, _, j, ()) _ => blen.toNat - j.toNat)
    (fun J hJ => ?_)
    (fun J ((mtop : BitVec 64), (cnt : BitVec 64), (j : BitVec 64), ()) ml hinv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    refine hJ _ mem ⟨hdr, pool, tmon, tcoef, bnPool, bnA, bnB, bnOut, hm, Nat.zero_le _,
      fun _ _ _ _ _ _ => rfl,
      by rw [hmtopEq]; exact Nat.le_refl _, by rw [hmtopEq]; exact hmtopLe,
      rfl, Nat.le_refl _, hbLe, rfl,
      by rw [hcntEq]; exact Nat.le_refl _,
      by rw [hcntEq]; exact hfit0, rfl, rfl,
      by rw [hmtopEq, hcntEq]; exact hv0,
      fun ctx => by
        rw [hcntEq]
        simp only [show (0 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polyDenB,
          Semiring.mul_zero, AddCommMonoid.add_zero]⟩
  · rcases hinv with ⟨hdr1, pool1, tm1, tc1, bnPool1, bnA1, bnB1, bnOut1, hwm1, hjle,
      hh1Oth, hmLe, hmU, hp1Pref, hbLe1, hbU1, hbp1Pref, hcntLe, hfit, htm1Pref, htc1Pref,
      hv1, hden1⟩
    clear hm
    dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hjlt => ?_) fun hjge => ?_
    · -- `j < blen`
      dsimp only [Arg.val] at hjlt
      obtain ⟨htm1L, htc1L, _, _, Rtc, hsepTC, _⟩ := intWorkMem_split_tmc hwm1
      have hbjLt : bbase.toNat + j.toNat < (hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt bbase.toNat)
          (Nat.le_trans hbbnd (Nat.le_add_right _ _))
      have hbjU : bbase.toNat + j.toNat < unit.toNat := Nat.lt_of_lt_of_le hbjLt hfit0
      have hsrcLtC : bbase.toNat + j.toNat < tc1.length := htc1L ▸ hbjU
      have hbj64 : bbase.toNat + j.toNat < 2 ^ 64 := Nat.lt_trans hbjU huLt64
      refine wp_add_mul_add (wp_load_array64
        (addr_add_mul8 (intPtrTcoef work unit) bbase j hbj64) hsrcLtC (sep2_2 hsepTC) ?_)
      clear hsepTC
      have hbp1L : bnPool1.length = 4 * unit.toNat :=
        (intWorkMem_to_sep hwm1).2.2.2.2.2.2.2.2.1
      have hsrcC : tc1[bbase.toNat + j.toNat]'hsrcLtC = tcoef.getD (bbase.toNat + j.toNat) 0#64 :=
        (bv64_getElem_getD0 tc1 hsrcLtC rfl).trans
          (list_getD_prefix 0#64 htc1Pref hbjLt (htcL ▸ hfit0) (htc1L ▸ hfit0))
      have hcaV1 : CoefValid bnPool1 (hdr1.getD 7 0#64).toNat ca :=
        (coefValid_prefix hbp1Pref hbLe1 (hbp1L ▸ hbU1) hcaV).1
      have hcbV1 : CoefValid bnPool1 (hdr1.getD 7 0#64).toNat
          (tc1[bbase.toNat + j.toNat]'hsrcLtC) := by
        rw [hsrcC]
        exact (coefValid_prefix hbp1Pref hbLe1 (hbp1L ▸ hbU1)
          (hv0 (bbase.toNat + j.toNat) hbjLt).2).1
      refine call_step hIntMul ⟨hdr1, pool1, tm1, tc1, tmpMon, tmpCoef, ix, ix2,
        bnPool1, bnA1, bnB1, bnOut1, R, hwm1, Nat.le_trans hb1 hbLe1, hbU1, hcaV1, hcbV1, ?_⟩
      intro c hdr2 bnPool2 bnA2 bnB2 bnOut2 m2 hm2 hh2Oth hbLe2 hbU2 hbp2Pref hmulP
      dsimp only [vals, Tup.map, Arg.val] at hm2 hh2Oth hbLe2 hbU2 hbp2Pref hmulP ⊢
      refine wp_jnz_eq
        (fun _ => hQ 0#64 hdr2 pool1 tm1 tc1 bnPool2 bnA2 bnB2 bnOut2 m2 hm2
          (fun h => absurd rfl h))
        fun hcnz => ?_
      have hj1 : (j + 1).toNat = j.toNat + 1 :=
        Common.bv64_add1_toNat j (Nat.lt_of_le_of_lt
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbjU)) huLt64)
      have hbp2p0 := take_prefix_trans hbLe1 hbp1Pref hbp2Pref
      have hbp2L : bnPool2.length = 4 * unit.toNat :=
        (intWorkMem_to_sep hm2).2.2.2.2.2.2.2.2.1
      refine wp_jnz_eq (fun hc1 => ?_) fun hcn1 => ?_
      · -- `c == 1` (tagged zero)
        dsimp only [Arg.val] at hc1 hcnz
        obtain ⟨_, hcVal⟩ := hmulP hcnz
        rw [hsrcC] at hcVal
        have hz : coefVal bnPool ca *
            coefVal bnPool (tcoef.getD (bbase.toNat + j.toNat) 0#64) = 0 := by
          have hcaE := (coefValid_prefix hbp1Pref hbLe1 (hbp1L ▸ hbU1) hcaV).2
          have hcbE := (coefValid_prefix hbp1Pref hbLe1 (hbp1L ▸ hbU1)
            (hv0 (bbase.toNat + j.toNat) hbjLt).2).2
          rw [← hcaE, ← hcbE, ← hcVal, hc1]; rfl
        refine wp_step_add_i64 ?_
        rw [wp_jump]; dsimp only [vals, Arg.val]
        refine ih (mtop, cnt, j + 1, ()) m2 (by dsimp only; rw [hj1]; omega)
          ⟨hdr2, pool1, tm1, tc1, bnPool2, bnA2, bnB2, bnOut2, hm2, by rw [hj1]; exact hjlt,
            fun u h7 h8 h9 h14 h15 =>
              (hh2Oth u h7 h8 h9 h14 h15).trans (hh1Oth u h7 h8 h9 h14 h15),
            hmLe, hmU, hp1Pref, Nat.le_trans hbLe1 hbLe2, hbU2, hbp2p0,
            hcntLe, hfit, htm1Pref, htc1Pref,
            fun k hk => ⟨(hv1 k hk).1,
              (coefValid_prefix hbp2Pref hbLe2 (hbp2L ▸ hbU2) (hv1 k hk).2).1⟩,
            fun ctx => ?_⟩
        have hp1L : pool1.length = 3 * unit.toNat := (intWorkMem_to_sep hm2).2.1
        have htv : TermsValidB pool1 mtop.toNat bnPool1 (hdr1.getD 7 0#64).toNat
            (polySlice tm1 tc1 (hdr.getD 1 0#64).toNat cnt.toNat) := by
          intro t ht; rw [List.mem_iff_getElem] at ht; rcases ht with ⟨u, hu, rfl⟩
          have hlen := polySlice_length tm1 tc1 (hdr.getD 1 0#64).toNat cnt.toNat
            (htm1L ▸ hfit) (htc1L ▸ hfit)
          rw [polySlice_getElem _ _ _ _ u (hlen ▸ hu) (htm1L ▸ hfit) (htc1L ▸ hfit),
            bv64_getElem_getD0 tm1 (by rw [htm1L]; have := hlen ▸ hu; omega) rfl,
            bv64_getElem_getD0 tc1 (by rw [htc1L]; have := hlen ▸ hu; omega) rfl]
          exact hv1 ((hdr.getD 1 0#64).toNat + u) (by have := hlen ▸ hu; omega)
        rw [(polyDenB_prefix ctx rfl (Nat.le_refl _) (hp1L ▸ hmU)
            hbp2Pref hbLe2 (hbp2L ▸ hbU2) htv).2,
          hden1 ctx, hj1,
          int_mul_row_zero_den ctx pool tmon tcoef bnPool ma ca bbase.toNat j.toNat
            (by rw [htmL]; exact hbjU) (by rw [htcL]; exact hbjU) hz]
      · -- `c != 1` (nonzero product)
        refine wp_jnz_uge
          (fun _ => hQ 0#64 hdr2 pool1 tm1 tc1 bnPool2 bnA2 bnB2 bnOut2 m2 hm2
            (fun h => absurd rfl h))
          fun hcntLt => ?_
        dsimp only [Arg.val] at hcnz hcn1 hcntLt
        rw [hremEq, httopEq] at hcntLt
        obtain ⟨hcV, hcVal⟩ := hmulP hcnz
        rw [hsrcC] at hcVal
        have hsp2 := intWorkMem_split_hptc hm2
        have hh2L := hsp2.1; have hp1L := hsp2.2.1
        have htm1L' := hsp2.2.2.1; have htc1L' := hsp2.2.2.2.1
        rcases hsp2.2.2.2.2.2.2.2 with ⟨Rrest, hsep, hre⟩
        clear hsp2 hm2
        have hsrcLtM : bbase.toNat + j.toNat < tm1.length := htm1L' ▸ hbjU
        refine wp_add_mul_add (wp_load_array64
          (addr_add_mul8 (intPtrTmon work unit) bbase j hbj64) hsrcLtM (sep4_3 hsep) ?_)
        have hsrcM : tm1[bbase.toNat + j.toNat]'hsrcLtM =
            tmon.getD (bbase.toNat + j.toNat) 0#64 :=
          (bv64_getElem_getD0 tm1 hsrcLtM rfl).trans
            (list_getD_prefix 0#64 htm1Pref hbjLt (htmL ▸ hfit0) (htm1L' ▸ hfit0))
        have hmaV1 : MonValid pool1 mtop.toNat ma.toNat :=
          (monValid_prefix hp1Pref hmLe (hp1L ▸ hmU) hmaV).1
        have hmbV1 : MonValid pool1 mtop.toNat (tm1[bbase.toNat + j.toNat]'hsrcLtM).toNat := by
          rw [hsrcM]
          exact (monValid_prefix hp1Pref hmLe (hp1L ▸ hmU) (hv0 _ hbjLt).1).1
        have hp1Lt59 : pool1.length < 2 ^ 59 := by rw [hp1L]; omega
        refine call_step hMonMul ⟨pool1, _, sep4_2 hsep, hp1Lt59,
          by dsimp only [vals, Tup.map, Arg.val]; rw [hmcapEq]; exact hmU,
          by dsimp only [vals, Tup.map, Arg.val]; rw [hmcapEq, hp1L]; exact Nat.le_refl _,
          hmaV1, hmbV1, ?_⟩
        intro nm pool2 m3 hp2L hm3 hp2Pref hnmPost
        dsimp only [vals, Tup.map, Arg.val] at hp2L hm3 hp2Pref hnmPost ⊢
        have hp2L' : pool2.length = 3 * unit.toNat := hp2L.trans hp1L
        refine wp_jnz_eq
          (fun _ => hQ 0#64 hdr2 pool2 tm1 tc1 bnPool2 bnA2 bnB2 bnOut2 m3
            (hre hdr2 pool2 tm1 tc1 m3 hh2L hp2L' htm1L' htc1L' (sep4_2_back hm3))
            (fun h => absurd rfl h))
          fun hnmNz => ?_
        dsimp only [Arg.val] at hnmNz
        obtain ⟨hnmGt, hnmLe, hnmV, hmonMulDen⟩ := hnmPost hnmNz
        have hnmU : nm.toNat ≤ 3 * unit.toNat := hmcapEq ▸ hnmLe
        have htcLtU : (hdr[1]'hh1).toNat + cnt.toNat < unit.toNat := by
          rw [httopEq]; omega
        have htc64 : (hdr[1]'hh1).toNat + cnt.toNat < 2 ^ 64 := Nat.lt_trans htcLtU huLt64
        refine wp_add_mul_add (wp_store_array64
          (addr_add_mul8 (intPtrTmon work unit) (hdr[1]'hh1) cnt htc64)
          (htm1L' ▸ htcLtU) (sep4_3 (sep4_2_back hm3)) fun m4 hm4 => ?_)
        refine wp_add_mul_add (wp_store_array64
          (addr_add_mul8 (intPtrTcoef work unit) (hdr[1]'hh1) cnt htc64)
          (htc1L' ▸ htcLtU) (sep4_4 (sep4_3_back hm4)) fun m5 hm5 => ?_)
        refine wp_step_add_i64 (wp_step_add_i64 ?_)
        rw [wp_jump]; dsimp only [vals, Arg.val] at hm5 ⊢
        have hcnt1 : (cnt + 1).toNat = cnt.toNat + 1 :=
          Common.bv64_add1_toNat cnt (Nat.lt_of_le_of_lt
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) htcLtU)) huLt64)
        have hwm5 := hre hdr2 pool2 _ _ m5 hh2L hp2L'
          (mr_len_set htm1L') (mr_len_set htc1L') (sep4_4_back hm5)
        have hpk1Eq : tm1.set ((hdr[1]'hh1).toNat + cnt.toNat) mtop =
            tm1.set ((hdr.getD 1 0#64).toNat + cnt.toNat) (BitVec.ofNat 64 mtop.toNat) := by
          rw [httopEq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hpk2Eq : tc1.set ((hdr[1]'hh1).toNat + cnt.toNat) c =
            tc1.set ((hdr.getD 1 0#64).toNat + cnt.toNat) c := by
          rw [httopEq]
        refine ih (nm, cnt + 1, j + 1, ()) m5 (by dsimp only; rw [hj1]; omega)
          ⟨hdr2, pool2, _, _, bnPool2, bnA2, bnB2, bnOut2, hwm5, by rw [hj1]; exact hjlt,
            fun u h7 h8 h9 h14 h15 =>
              (hh2Oth u h7 h8 h9 h14 h15).trans (hh1Oth u h7 h8 h9 h14 h15),
            Nat.le_trans hmLe (Nat.le_of_lt hnmGt), hnmU,
            take_prefix_trans hmLe hp1Pref hp2Pref,
            Nat.le_trans hbLe1 hbLe2, hbU2, hbp2p0,
            by rw [hcnt1]; exact Nat.le_succ_of_le hcntLe,
            by rw [hcnt1]; rw [httopEq] at htcLtU; exact htcLtU,
            by rw [hpk1Eq, bv64_take_set_ge _ _ _ _ (Nat.add_le_add_left hcntLe _)]
               exact htm1Pref,
            by rw [hpk2Eq, bv64_take_set_ge _ _ _ _ (Nat.add_le_add_left hcntLe _)]
               exact htc1Pref,
            ?_, fun ctx => ?_⟩
        · intro k hk; rw [hcnt1] at hk
          rw [httopEq]
          by_cases hlt : k < (hdr.getD 1 0#64).toNat + cnt.toNat
          · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt hlt),
                bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt hlt)]
            exact ⟨(monValid_prefix hp2Pref (Nat.le_of_lt hnmGt) (hp2L' ▸ hnmU) (hv1 k hlt).1).1,
              (coefValid_prefix hbp2Pref hbLe2 (hbp2L ▸ hbU2) (hv1 k hlt).2).1⟩
          · have hke : k = (hdr.getD 1 0#64).toNat + cnt.toNat := by omega
            subst hke
            have hlt1 : (hdr.getD 1 0#64).toNat + cnt.toNat < unit.toNat := httopEq ▸ htcLtU
            rw [bv64_getD_set_self _ _ _ (htm1L' ▸ hlt1),
                bv64_getD_set_self _ _ _ (htc1L' ▸ hlt1)]
            exact ⟨hnmV, hcV⟩
        · rw [hcnt1, hj1]
          have hmonEq : monWordsDen ctx (monSlice pool2 mtop.toNat) =
              monWordsDen ctx (monSlice pool1 ma.toNat) *
                monWordsDen ctx (monSlice pool1
                  (tmon.getD (bbase.toNat + j.toNat) 0#64).toNat) := by
            have hmD := hmonMulDen ctx; rwa [hsrcM] at hmD
          have hbv0 := hv0 (bbase.toNat + j.toNat) hbjLt
          exact int_mul_row_nz_den ctx hpL hp1L hp2L' htmL htcL htm1L' htc1L'
            hbpL hbp1L hbp2L hu58 hmLe (Nat.le_of_lt hnmGt) hnmU hbLe1 hbLe2 hbU2
            hp1Pref hp2Pref hbp1Pref hbp2Pref
            (by rw [← httopEq]; exact htcLtU)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hbbnd)
            hmaV hbv0.1 hcaV hbv0.2 hv1 hpk1Eq hpk2Eq hcVal hmonEq (hden1 ctx)
    · -- `j == blen`: write `work[0] = mtop; work[14] = cnt; return 1;`
      dsimp only [Arg.val] at hjge
      have hjeq : j.toNat = blen.toNat := Nat.le_antisymm hjle hjge
      obtain ⟨hh1L, _, _, _, _, _, _, Rhdr1, hsepH1, hreH1⟩ := intWorkMem_split_hdr hwm1
      clear hwm1
      refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 0) (hh1L ▸ by decide)
        hsepH1 fun m2 hm2 => ?_)
      refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 14)
        (by rw [List.length_set, hh1L]; decide) hm2 fun m3 hm3 => ?_)
      dsimp only [Arg.val] at hm3
      have hwm3 := hreH1 _ m3 (mr_len_set (mr_len_set hh1L)) hm3
      refine hQ 1#64 _ pool1 tm1 tc1 bnPool1 bnA1 bnB1 bnOut1 m3 hwm3 fun _ => ?_
      have hg0 : ((hdr1.set 0 mtop).set 14 cnt).getD 0 0#64 = mtop := by
        rw [bv64_getD_set_ne _ 14 0 _ (by decide), bv64_getD_set_self _ 0 _ (hh1L ▸ by decide)]
      have hg7 : ((hdr1.set 0 mtop).set 14 cnt).getD 7 0#64 = hdr1.getD 7 0#64 := by
        rw [bv64_getD_set_ne _ 14 7 _ (by decide), bv64_getD_set_ne _ 0 7 _ (by decide)]
      have hg14 : ((hdr1.set 0 mtop).set 14 cnt).getD 14 0#64 = cnt :=
        bv64_getD_set_self _ 14 _ (by rw [List.length_set, hh1L]; decide)
      refine ⟨fun u h0 h7 h8 h9 h14 h15 => ?_,
        by rw [hg0]; exact hmLe, by rw [hg0]; exact hmU, hp1Pref,
        by rw [hg7]; exact hbLe1, by rw [hg7]; exact hbU1, hbp1Pref,
        by rw [hg14]; exact hcntLe, by rw [hg14]; exact hfit,
        htm1Pref, htc1Pref,
        by rw [hg0, hg7, hg14]; exact hv1,
        fun ctx => by rw [hg14, ← hjeq]; exact hden1 ctx⟩
      rw [bv64_getD_set_ne _ 14 u _ h14.symm, bv64_getD_set_ne _ 0 u _ h0.symm]
      exact hh1Oth u h7 h8 h9 h14 h15

end LeanQbe.T.Examples.GrindCheckers.CommRing
