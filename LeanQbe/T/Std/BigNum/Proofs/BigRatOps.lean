/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
public import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proofs for `BigRat` Operations (`Proofs/BigRatOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for all `9` `BigRat`
functions in `Src/BigRat.lean`:
`br_normalize`, `br_from_i64`, `br_from_i64_pair`, `br_add`, `br_sub`, `br_mul`, `br_div`,
`br_cmp`, `br_floor`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open scoped LeanQbe.T.FC

/-! ## 1. Helper Lemmas for `BigRat.Slot` / `BigRat.At` -/

private theorem sep_swap12 (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sep_2_3 {A B R : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ R) m ↔ (B ⋆ (A ⋆ R)) m := by
  rw [sep_assoc, sep_swap12 A B]

private theorem sep_2_5 {P S A B R : Mem 64 → Prop} {m : Mem 64} :
    (P ⋆ S ⋆ A ⋆ B ⋆ R) m ↔ (S ⋆ (P ⋆ A ⋆ B ⋆ R)) m := by
  simp only [sep_assoc]; rw [sep_swap12 P S]

private theorem sep_34_5 {P S A B R : Mem 64 → Prop} {m : Mem 64} :
    (P ⋆ S ⋆ A ⋆ B ⋆ R) m ↔ (A ⋆ (B ⋆ (P ⋆ S ⋆ R))) m := by
  simp only [sep_assoc]
  rw [sep_swap12 S A, sep_swap12 P A, sep_swap12 S B, sep_swap12 P B]

private theorem store_br_slot (m : Mem 64) {out hn hd : BitVec 64} {R : Mem 64 → Prop}
    (hm : (BigRat.Slot out ⋆ R) m) :
    storeOk m i64 out ∧
    storeOk (storeMem m i64 out hn) i64 (out + 8#64) ∧
    (cell64 out hn ⋆ cell64 (out + 8#64) hd ⋆ R)
      (storeMem (storeMem m i64 out hn) i64 (out + 8#64) hd) := by
  rcases sep_iff.mp hm with ⟨m1, m2, hunion, hdisj, ⟨w0, w1, hm1⟩, hm2⟩
  have hm0 : (cell64 out w0 ⋆ (cell64 (out + 8#64) w1 ⋆ R)) m := by
    have h12 : ((cell64 out w0 ⋆ cell64 (out + 8#64) w1) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hunion, hdisj, hm1, hm2⟩
    rwa [sep_assoc] at h12
  obtain ⟨hok1, hm1'⟩ := store_cell64 hn hm0
  have hm1'' : (cell64 (out + 8#64) w1 ⋆ (cell64 out hn ⋆ R)) (storeMem m i64 out hn) := by
    rwa [sep_swap12 (cell64 out hn) (cell64 (out + 8#64) w1)] at hm1'
  obtain ⟨hok2, hm2'⟩ := store_cell64 hd hm1''
  rw [sep_swap12 (cell64 (out + 8#64) hd) (cell64 out hn), ← sep_assoc] at hm2'
  exact ⟨hok1, hok2, hm2'⟩

private theorem br_at_of_cells {st : PoolState} {out hn hd : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdn : BigInt.Denotes st hn q.num) (hdd : BigInt.Denotes st hd (q.den : Int))
    (hm : (cell64 out hn ⋆ cell64 (out + 8#64) hd ⋆ R) m) :
    (BigRat.At st out q ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hunion, hdisj, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hunion, hdisj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩

private theorem br_at_unpack {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.At st p q ⋆ R) m) :
    ∃ hn hd,
      BigInt.Denotes st hn q.num ∧
      BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hunion, hdisj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩
  exact ⟨hn, hd, hdn, hdd, sep_iff.mpr ⟨m1, m2, hunion, hdisj, hm1, hm2⟩⟩

private theorem br_at_mono2 {st st' : PoolState} {a b : BitVec 64} {qa qb : BigRat}
    {P : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (BigRat.At st a qa ⋆ (BigRat.At st b qb ⋆ P)) m) :
    (BigRat.At st' a qa ⋆ (BigRat.At st' b qb ⋆ P)) m :=
  sep_mono (fun _ h => BigRat.At.mono hExt h)
    (sep_mono_r (fun _ => sep_mono (fun _ h => BigRat.At.mono hExt h)) hm)

private theorem br_load_ab {st : PoolState} {a b : BitVec 64} {qa qb : BigRat}
    {P : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.At st a qa ⋆ (BigRat.At st b qb ⋆ P)) m) :
    ∃ an ad bn bd : BitVec 64,
      BigInt.Denotes st an qa.num ∧ BigInt.Denotes st ad (qa.den : Int) ∧
      BigInt.Denotes st bn qb.num ∧ BigInt.Denotes st bd (qb.den : Int) ∧
      loadVal m i64 a = some an ∧ loadVal m i64 (a + 8#64) = some ad ∧
      loadVal m i64 b = some bn ∧ loadVal m i64 (b + 8#64) = some bd := by
  obtain ⟨an, ad, hdan, hdad, hma⟩ := br_at_unpack (m := m) (p := a)
    (R := BigRat.At st b qb ⋆ P) hm
  have hma' : (BigRat.At st b qb ⋆ (cell64 a an ⋆ cell64 (a + 8#64) ad ⋆ P)) m := by
    have h0 : (cell64 a an ⋆ (cell64 (a + 8#64) ad ⋆ (BigRat.At st b qb ⋆ P))) m := by
      simpa only [sep_assoc] using hma
    rw [sep_swap12 (cell64 (a + 8#64) ad) (BigRat.At st b qb),
      sep_swap12 (cell64 a an) (BigRat.At st b qb)] at h0
    simpa only [sep_assoc] using h0
  obtain ⟨bn, bd, hdbn, hdbd, hmab⟩ := br_at_unpack (m := m) (p := b)
    (R := cell64 a an ⋆ cell64 (a + 8#64) ad ⋆ P) hma'
  have h0 : (cell64 b bn ⋆ (cell64 (b + 8#64) bd ⋆
      (cell64 a an ⋆ (cell64 (a + 8#64) ad ⋆ P)))) m := by simpa only [sep_assoc] using hmab
  have h3 : (cell64 b bn ⋆ (cell64 (b + 8#64) bd ⋆ cell64 a an ⋆ cell64 (a + 8#64) ad ⋆ P)) m :=
    by simpa only [sep_assoc] using h0
  have h4 := h0; rw [sep_swap12 (cell64 b bn) (cell64 (b + 8#64) bd)] at h4
  have h1 := h0
  rw [sep_swap12 (cell64 (b + 8#64) bd) (cell64 a an), sep_swap12 (cell64 b bn) (cell64 a an),
    sep_swap12 (cell64 (b + 8#64) bd) (cell64 (a + 8#64) ad),
    sep_swap12 (cell64 b bn) (cell64 (a + 8#64) ad)] at h1
  have h2 := h1; rw [sep_swap12 (cell64 a an) (cell64 (a + 8#64) ad)] at h2
  exact ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd,
    loadVal_cell64 (by simpa only [sep_assoc] using h1),
    loadVal_cell64 (by simpa only [sep_assoc] using h2),
    loadVal_cell64 h3, loadVal_cell64 (by simpa only [sep_assoc] using h4)⟩

private theorem le_opLimit_of_size_mul {k s : Nat} (hs : s ≤ brSizeLimit) (hk : k ≤ 2 * s + 1) :
    k ≤ biOpLimbLimit := by
  unfold brSizeLimit at hs; unfold biOpLimbLimit; omega

private theorem le_opLimit_of_le_size {k s : Nat} (hs : s ≤ brSizeLimit) (hk : k ≤ s) :
    k ≤ biOpLimbLimit := by
  unfold brSizeLimit at hs; unfold biOpLimbLimit; omega

private theorem br_muldiv_bounds {s x1 y1 x2 y2 rn rd cap0 l0 scr0 : Nat}
    (hx1 : x1 ≤ s) (hy1 : y1 ≤ s) (hx2 : x2 ≤ s) (hy2 : y2 ≤ s)
    (hrn : rn ≤ 2 * s) (hrd : rd ≤ 2 * s)
    (hfree : 16 * s + 12 ≤ cap0 - l0) (hscr : 12 * s + 7 ≤ scr0) :
    l0 ≤ l0 + 16 * s + 12 ∧
    x1 + y1 + 1 ≤ cap0 - l0 ∧ 2 * (x1 + y1) ≤ scr0 ∧
    ∀ {l1}, l1 ≤ l0 + x1 + y1 + 1 →
      l1 ≤ l0 + 16 * s + 12 ∧
      x2 + y2 + 1 ≤ cap0 - l1 ∧ 2 * (x2 + y2) ≤ scr0 ∧
      ∀ {l2}, l2 ≤ l1 + x2 + y2 + 1 →
        6 * max rn rd + 6 ≤ cap0 - l2 ∧ 6 * max rn rd + 1 ≤ scr0 ∧
        ∀ {l3}, l3 ≤ l2 + 6 * max rn rd + 6 → l3 ≤ l0 + 16 * s + 12 := by
  have hm : max rn rd ≤ 2 * s := Nat.max_le.mpr ⟨hrn, hrd⟩
  generalize max rn rd = mr at hm ⊢
  exact ⟨by omega, by omega, by omega, fun _ =>
    ⟨by omega, by omega, by omega, fun _ =>
      ⟨by omega, by omega, fun _ => by omega⟩⟩⟩

/-! ## 2. `br_normalize_wp` -/

private theorem br_norm_reduce_wp {Γ : Env}
    (hGcd : Γ.Has "bi_gcd" biGcdSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModSpec)
    {pool out num1 den1 : Val i64} {st st1 : PoolState} {zn zd n' d' : Int}
    (hzd : zd ≠ 0)
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1)
    (hlen1 : st1.len ≤ st.len + 2 * max (biLimbs zn) (biLimbs zd) + 2)
    (hd'Pos : 0 < d') (hn'Lim : biLimbs n' = biLimbs zn) (hd'Lim : biLimbs d' = biLimbs zd)
    (hmkEq : BigRat.mkNorm n' d' (Int.ne_of_gt hd'Pos) = BigRat.mkNorm zn zd hzd)
    (hmLim : max (biLimbs zn) (biLimbs zd) ≤ biOpLimbLimit)
    (hfree : 6 * max (biLimbs zn) (biLimbs zd) + 6 ≤ st.limbs.length - st.len)
    (hscr : 6 * max (biLimbs zn) (biLimbs zd) + 1 ≤ st.scratch.length)
    (hdn1 : BigInt.Denotes st1 num1 n') (hdd1 : BigInt.Denotes st1 den1 d')
    (hm1 : (BiPool.At pool st1 ⋆ BigRat.Slot out ⋆ R) m1)
    (hOk : ∀ (hzd' : zd ≠ 0) st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 6 * max (biLimbs zn) (biLimbs zd) + 6 →
      (BiPool.At pool st' ⋆ BigRat.At st' out (BigRat.mkNorm zn zd hzd') ⋆ R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_gcd"
        (Arg.var pool, Arg.var num1, Arg.var den1, ()) fun p =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var p.fst, Arg.imm 0, ())) fun p_1 =>
      Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var p.fst, Arg.imm 3, ())) fun p_2 =>
        Expr.jnz (Arg.var p_2.fst)
          (Expr.store (t := i64) (Arg.var num1) (Arg.var out)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var out, Arg.imm 8, ())) fun p =>
            Expr.store (t := i64) (Arg.var den1) (Arg.var p.fst) (Expr.ret (Arg.imm 1, ()))))
          (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
            (Arg.var pool, Arg.var num1, Arg.var p.fst, Arg.imm 0, ()) fun p_3 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_3.fst, Arg.imm 0, ())) fun p_4 =>
          Expr.jnz (Arg.var p_4.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
              (Arg.var pool, Arg.var den1, Arg.var p.fst, Arg.imm 0, ()) fun p =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var p.fst, Arg.imm 0, ())) fun p_5 =>
            Expr.jnz (Arg.var p_5.fst) (Expr.ret (Arg.imm 0, ()))
              (Expr.store (Arg.var p_3.fst) (Arg.var out)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var out, Arg.imm 8, ())) fun p_6 =>
                Expr.store (Arg.var p.fst) (Arg.var p_6.fst)
                  (Expr.ret (Arg.imm 1, ())))))))) m1 := by
  obtain ⟨ml, hmlDef⟩ : ∃ m, m = max (biLimbs zn) (biLimbs zd) := ⟨_, rfl⟩
  rw [← hmlDef] at hmLim hfree hscr hlen1 hOk
  have hnn : biLimbs n' ≤ ml := by rw [hn'Lim, hmlDef]; exact Nat.le_max_left _ _
  have hdn : biLimbs d' ≤ ml := by rw [hd'Lim, hmlDef]; exact Nat.le_max_right _ _
  have hmaxEq : max (biLimbs n') (biLimbs d') = ml := by rw [hn'Lim, hd'Lim, hmlDef]
  have hgLim0 : biLimbs (Nat.gcd n'.natAbs d'.natAbs : Int) ≤ ml := by
    have := biLimbs_gcd_le n' d'; rwa [hmaxEq] at this
  refine wp_call_spec hGcd ?_
  dsimp only [vals, Arg.val]
  refine ⟨st1, n', d', BigRat.Slot out ⋆ R, hwf1, hdn1, hdd1,
    Nat.le_trans hnn hmLim, Nat.le_trans hdn hmLim,
    by unfold PoolState.freeLimbs; rw [hExt1.2.2.1, hmaxEq]; omega,
    by rw [hExt1.2.2.2.1, hmaxEq]; omega, by rwa [sep_assoc] at hm1, ?_⟩
  dsimp only
  intro g st2 m2 hwf2 hExt12 hlen2 hgNe hgDen hm2
  rw [hmaxEq] at hlen2
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have hdn2 := BigInt.Denotes.mono hExt12 hdn1
  have hdd2 := BigInt.Denotes.mono hExt12 hdd1
  let gNat := Nat.gcd n'.natAbs d'.natAbs
  have hgPos : 0 < gNat :=
    Nat.gcd_pos_of_pos_right n'.natAbs (Int.natAbs_pos.mpr (Int.ne_of_gt hd'Pos))
  have hgNe0 : (gNat : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hgPos)
  have hgLim : biLimbs (gNat : Int) ≤ ml := hgLim0
  wp_unfold
  refine ⟨fun hg0 => absurd hg0 hgNe, fun _ => ⟨fun hg1 => ?_, fun _ => ?_⟩⟩
  · have hgEq1 : gNat = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hgDen).mp hg1)
    obtain ⟨hok1, hok2, hm3⟩ := store_br_slot m2 (hn := num1) (hd := den1)
      (R := BiPool.At pool st2 ⋆ R) (by rw [← sep_assoc] at hm2; exact sep_2_3.mp hm2)
    refine ⟨hok1, hok2, ?_⟩
    have hd'AbsPos : 0 < d'.natAbs := Int.natAbs_pos.mpr (Int.ne_of_gt hd'Pos)
    have hmkG1 : BigRat.mkNorm zn zd hzd = ⟨n', d'.natAbs, hd'AbsPos, hgEq1⟩ := by
      rw [← hmkEq]; exact BigRat.mkNorm_pos_gcd_one hd'Pos hgEq1
    have hdd2' : BigInt.Denotes st2 den1 (d'.natAbs : Int) := by
      rwa [Int.natAbs_of_nonneg (Int.le_of_lt hd'Pos)]
    have hbr := br_at_of_cells (st := st2) (q := ⟨n', d'.natAbs, hd'AbsPos, hgEq1⟩)
      (R := BiPool.At pool st2 ⋆ R) hdn2 hdd2' hm3
    rw [← hmkG1] at hbr
    exact hOk hzd st2 _ hwf2 hExt02 (by omega) (sep_2_3.mpr hbr)
  · refine wp_call_spec hDiv ?_
    dsimp only [vals, Arg.val]
    refine ⟨st2, n', (gNat : Int), 0#64, BigRat.Slot out ⋆ R, hwf2, hdn2, hgDen,
      Nat.le_trans hnn hmLim, Nat.le_trans hgLim hmLim,
      by unfold PoolState.freeLimbs; rw [hExt02.2.2.1]; omega,
      by rw [hExt02.2.2.2.1]; omega,
      by unfold optCell64; rw [ite_eq_left (show (0 : BitVec 64) = 0#64 by decide), sep_emp]
         exact hm2,
      fun h0 => absurd h0 hgNe0, fun _ => ?_⟩
    dsimp only
    intro nq rh3 st3 m3 hwf3 hExt23 hlen3 hnqNe hnqDen _ hm3
    rw [ite_eq_left (show (0 : BitVec 64) = 0#64 by decide)] at hlen3
    have hm3' : (BiPool.At pool st3 ⋆ (BigRat.Slot out ⋆ R)) m3 := by
      unfold optCell64 at hm3
      rw [ite_eq_left (show (0 : BitVec 64) = 0#64 by decide), sep_emp] at hm3; exact hm3
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    have hdd3 := BigInt.Denotes.mono hExt23 hdd2
    have hgDen3 := BigInt.Denotes.mono hExt23 hgDen
    wp_unfold
    refine ⟨fun hnq0 => absurd hnq0 hnqNe, fun _ => ?_⟩
    refine wp_call_spec hDiv ?_
    dsimp only [vals, Arg.val]
    refine ⟨st3, d', (gNat : Int), 0#64, BigRat.Slot out ⋆ R, hwf3, hdd3, hgDen3,
      Nat.le_trans hdn hmLim, Nat.le_trans hgLim hmLim,
      by unfold PoolState.freeLimbs; rw [hExt03.2.2.1]; omega,
      by rw [hExt03.2.2.2.1]; omega,
      by unfold optCell64; rw [ite_eq_left (show (0 : BitVec 64) = 0#64 by decide), sep_emp]
         exact hm3',
      fun h0 => absurd h0 hgNe0, fun _ => ?_⟩
    dsimp only
    intro dq rh4 st4 m4 hwf4 hExt34 hlen4 hdqNe hdqDen _ hm4
    rw [ite_eq_left (show (0 : BitVec 64) = 0#64 by decide)] at hlen4
    have hm4' : (BiPool.At pool st4 ⋆ BigRat.Slot out ⋆ R) m4 := by
      unfold optCell64 at hm4
      rw [ite_eq_left (show (0 : BitVec 64) = 0#64 by decide), sep_emp, ← sep_assoc] at hm4
      exact hm4
    have hExt04 := PoolState.Extends.trans hExt03 hExt34
    have hnqDen4 := BigInt.Denotes.mono hExt34 hnqDen
    wp_unfold
    refine ⟨fun hdq0 => absurd hdq0 hdqNe, fun _ => ?_⟩
    obtain ⟨hok1, hok2, hm5⟩ := store_br_slot m4 (hn := nq) (hd := dq)
      (R := BiPool.At pool st4 ⋆ R) (sep_2_3.mp hm4')
    refine ⟨hok1, hok2, ?_⟩
    have ⟨hnumDiv, hdenDiv⟩ := BigRat.mkNorm_pos_div (n := n') hd'Pos
    rw [hmkEq] at hnumDiv hdenDiv
    have hnqDenQ : BigInt.Denotes st4 nq (BigRat.mkNorm zn zd hzd).num := by
      rw [hnumDiv]; exact hnqDen4
    have hdqDenQ : BigInt.Denotes st4 dq ((BigRat.mkNorm zn zd hzd).den : Int) := by
      rw [hdenDiv]; exact hdqDen
    have hbr := br_at_of_cells (st := st4) (q := BigRat.mkNorm zn zd hzd)
      (R := BiPool.At pool st4 ⋆ R) hnqDenQ hdqDenQ hm5
    exact hOk hzd st4 _ hwf4 hExt04 (by omega) (sep_2_3.mpr hbr)

public section

theorem br_normalize_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "bi_neg" biNegSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModSpec) :
    ∀ xs m Q X, brNormalizeSpec xs m Q X → Func.wp Γ br_normalize.body xs m Q X := by
  rintro ⟨pool, out, num, den, ⟨⟩⟩ m Q X
    ⟨st, zn, zd, R, hwf, hdn, hdd, hmLim, hfree, hscr, hm, hZero, hOk⟩
  let ml := max (biLimbs zn) (biLimbs zd)
  have hfree' : 6 * ml + 6 ≤ st.limbs.length - st.len := hfree
  dsimp only [Func.wp, br_normalize, br_normalize_body]
  wp_unfold
  refine ⟨fun hden0 => ?_, fun hdenNe0 => ?_⟩
  · exact hZero ((BigInt.Denotes.eq_one_iff hdd).mp hden0)
  · have hzd : zd ≠ 0 := fun h => hdenNe0 ((BigInt.Denotes.eq_one_iff hdd).mpr h)
    refine ⟨fun hnum0 => ?_, fun hnumNe0 => ?_⟩
    · have hzn0 : zn = 0 := (BigInt.Denotes.eq_one_iff hdn).mp hnum0
      obtain ⟨hok1, hok2, hm1⟩ := store_br_slot m (hn := 1#64) (hd := 3#64)
        (R := BiPool.At pool st ⋆ R) (sep_2_3.mp hm)
      refine ⟨hok1, hok2, ?_⟩
      have hmk0 : BigRat.mkNorm zn zd hzd = BigRat.zero := by
        rw [hzn0]; exact BigRat.mkNorm_zero hzd
      have hbr := br_at_of_cells (st := st) (q := BigRat.zero) (R := BiPool.At pool st ⋆ R)
        (BigInt.Denotes.zero st) (BigInt.Denotes.one st) hm1
      rw [← hmk0] at hbr
      exact hOk hzd st _ hwf (PoolState.Extends.refl st) (by omega) (sep_2_3.mpr hbr)
    · let n' : Int := if zd < 0 then -zn else zn
      let d' : Int := (zd.natAbs : Int)
      have hd'Pos : 0 < d' := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hzd)
      have hn'Lim : biLimbs n' = biLimbs zn := by
        dsimp only [n']; split
        · exact biLimbs_neg zn
        · rfl
      have hd'Lim : biLimbs d' = biLimbs zd := by simp only [d', biLimbs, Int.natAbs_natCast]
      have hmkEq : BigRat.mkNorm n' d' (by omega) = BigRat.mkNorm zn zd hzd := by
        dsimp only [n', d']
        by_cases hneg : zd < 0
        · simp only [hneg, ↓reduceIte, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)]
          exact BigRat.mkNorm_neg_eq (n := zn) (d := zd) hzd
        · simp only [hneg, ↓reduceIte, Int.ofNat_natAbs_of_nonneg (Int.not_lt.mp hneg)]
      refine wp_join_group (ts := [i64, i64]) (fun nd m1 =>
        ∃ st1, st1.Wf ∧ st.Extends st1 ∧ st1.len ≤ st.len + 2 * ml + 2 ∧
          BigInt.Denotes st1 nd.1 n' ∧ BigInt.Denotes st1 nd.2.1 d' ∧
          (BiPool.At pool st1 ⋆ BigRat.Slot out ⋆ R) m1) ?_ ?_
      · rintro _ ⟨num1, den1, ⟨⟩⟩ m1 ⟨st1, hwf1, hExt1, hlen1, hdn1, hdd1, hm1⟩
        dsimp only [Blocks.get_here]
        dsimp only at hdn1 hdd1
        wp_unfold
        refine ⟨fun hd1 => ?_, fun hdNe1 => ?_⟩
        · have hd'1 : d' = 1 := (BigInt.Denotes.eq_three_iff hdd1).mp hd1
          obtain ⟨hok1, hok2, hm2⟩ := store_br_slot m1 (hn := num1) (hd := 3#64)
            (R := BiPool.At pool st1 ⋆ R) (sep_2_3.mp hm1)
          refine ⟨hok1, hok2, ?_⟩
          have hmk1 : BigRat.mkNorm zn zd hzd = BigRat.ofInt n' := by
            rw [← hmkEq]
            have h1 : BigRat.mkNorm n' d' (by omega) = BigRat.mkNorm n' 1 (by omega) := by
              simp only [hd'1]
            rw [h1]; exact BigRat.mkNorm_den_one n'
          have hbr := br_at_of_cells (st := st1) (q := BigRat.ofInt n')
            (R := BiPool.At pool st1 ⋆ R) hdn1 (BigInt.Denotes.one st1) hm2
          rw [← hmk1] at hbr
          exact hOk hzd st1 _ hwf1 hExt1 (by omega) (sep_2_3.mpr hbr)
        · exact br_norm_reduce_wp hGcd hDiv hzd hwf1 hExt1 hlen1 hd'Pos hn'Lim hd'Lim hmkEq
            hmLim hfree' hscr hdn1 hdd1 hm1 hOk
      · intro J hJ
        refine wp_call_spec hIsNeg ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, zd, BigRat.Slot out ⋆ R, hwf, hdd, by rwa [sep_assoc] at hm, ?_⟩
        wp_unfold
        by_cases hneg : zd < 0
        · simp only [hneg, ↓reduceIte]
          refine ⟨fun _ => ?_, fun h1 => absurd h1 (by decide)⟩
          refine wp_call_spec hNeg ?_
          dsimp only [vals, Arg.val]
          refine ⟨st, zn, BigRat.Slot out ⋆ R, hwf, hdn,
            by unfold PoolState.freeLimbs; omega, by rwa [sep_assoc] at hm, ?_⟩
          dsimp only
          intro num1 st1 m1 hwf1 hExt1 hlen1 hnum1Ne hdn1 hm1
          have hwf1_l := hExt1.2.2.1
          have hdd1 := BigInt.Denotes.mono hExt1 hdd
          wp_unfold
          refine ⟨fun h0 => absurd h0 hnum1Ne, fun _ => ?_⟩
          refine wp_call_spec hNeg ?_
          dsimp only [vals, Arg.val]
          refine ⟨st1, zd, BigRat.Slot out ⋆ R, hwf1, hdd1,
            by unfold PoolState.freeLimbs; omega, hm1, ?_⟩
          dsimp only
          intro den1 st2 m2 hwf2 hExt12 hlen2 hden1Ne hdd2 hm2
          have hExt02 := PoolState.Extends.trans hExt1 hExt12
          have hdn2 := BigInt.Denotes.mono hExt12 hdn1
          wp_unfold
          refine ⟨fun h0 => absurd h0 hden1Ne, fun _ => ?_⟩
          refine hJ (num1, den1, ()) m2
            ⟨st2, hwf2, hExt02, by omega, ?_, ?_, by rwa [← sep_assoc] at hm2⟩
          · dsimp only [n']; simp only [hneg, ↓reduceIte]; exact hdn2
          · have : (zd.natAbs : Int) = -zd := by omega
            dsimp only [d']; rw [this]; exact hdd2
        · simp only [hneg, ↓reduceIte]
          refine ⟨fun h1 => absurd rfl h1, fun _ => ?_⟩
          refine hJ (num, den, ()) m ⟨st, hwf, PoolState.Extends.refl st, by omega, ?_, ?_, hm⟩
          · dsimp only [n']; simp only [hneg, ↓reduceIte]; exact hdn
          · have : (zd.natAbs : Int) = zd := by omega
            dsimp only [d']; rw [this]; exact hdd

/-! ## 3. `br_from_i64_wp` & `br_from_i64_pair_wp` -/

theorem br_from_i64_wp (Γ : Env) (hFrom : Γ.Has "bi_from_i64" biFromI64Spec) :
    ∀ xs m Q X, brFromI64Spec xs m Q X → Func.wp Γ br_from_i64.body xs m Q X := by
  rintro ⟨pool, out, x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hfree, hm, hQ⟩
  dsimp only [Func.wp, br_from_i64, br_from_i64_body]
  refine wp_call_spec hFrom ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, BigRat.Slot out ⋆ R, hwf, hfree, by rwa [sep_assoc] at hm, ?_⟩
  dsimp only
  intro h st1 m1 hwf1 hExt1 hlen1 hhNe hdh hm1
  wp_unfold
  refine ⟨fun h0 => absurd h0 hhNe, fun _ => ?_⟩
  obtain ⟨hok1, hok2, hm2⟩ := store_br_slot m1 (hn := h) (hd := 3#64)
    (R := BiPool.At pool st1 ⋆ R) (by rw [← sep_assoc] at hm1; exact sep_2_3.mp hm1)
  refine ⟨hok1, hok2, ?_⟩
  have hbr := br_at_of_cells (st := st1) (q := BigRat.ofInt x.toInt)
    (R := BiPool.At pool st1 ⋆ R) hdh (BigInt.Denotes.one st1) hm2
  exact hQ st1 _ hwf1 hExt1 hlen1 (sep_2_3.mpr hbr)

theorem br_from_i64_pair_wp (Γ : Env)
    (hFrom : Γ.Has "bi_from_i64" biFromI64Spec)
    (hNorm : Γ.Has "br_normalize" brNormalizeSpec) :
    ∀ xs m Q X, brFromI64PairSpec xs m Q X → Func.wp Γ br_from_i64_pair.body xs m Q X := by
  rintro ⟨pool, out, num, den, ⟨⟩⟩ m Q X ⟨st, R, hwf, hfree, hscr, hm, hZero, hOk⟩
  have hfree' : 16 ≤ st.limbs.length - st.len := hfree
  dsimp only [Func.wp, br_from_i64_pair, br_from_i64_pair_body]
  refine wp_call_spec hFrom ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, BigRat.Slot out ⋆ R, hwf, by unfold PoolState.freeLimbs; omega,
    by rwa [sep_assoc] at hm, ?_⟩
  dsimp only
  intro hn st1 m1 hwf1 hExt1 hlen1 hnNe hdn hm1
  have hwf1_l := hExt1.2.2.1
  wp_unfold
  refine ⟨fun h0 => absurd h0 hnNe, fun _ => ?_⟩
  refine wp_call_spec hFrom ?_
  dsimp only [vals, Arg.val]
  refine ⟨st1, BigRat.Slot out ⋆ R, hwf1, by unfold PoolState.freeLimbs; omega, hm1, ?_⟩
  dsimp only
  intro hd st2 m2 hwf2 hExt12 hlen2 hdNe hdd hm2
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have hwf2_l := hExt02.2.2.1; have hwf2_s := hExt02.2.2.2.1
  have hdn2 := BigInt.Denotes.mono hExt12 hdn
  have hln := biLimbs_of_toInt num
  have hld := biLimbs_of_toInt den
  wp_unfold
  refine ⟨fun h0 => absurd h0 hdNe, fun _ => ?_⟩
  have hm2' : (BiPool.At pool st2 ⋆ BigRat.Slot out ⋆ R) m2 := by rwa [← sep_assoc] at hm2
  refine wp_call_spec hNorm ?_
  dsimp only [vals, Arg.val]
  refine ⟨st2, num.toInt, den.toInt, R, hwf2, hdn2, hdd,
    by unfold biOpLimbLimit; omega,
    by unfold PoolState.freeLimbs; omega, by omega, hm2',
    fun hden0 => hZero hden0 st2 m2 hwf2 hExt02 (by omega) hm2',
    fun hdenNe st3 m3 hwf3 hExt23 hlen3 hm3 =>
      hOk hdenNe st3 m3 hwf3 (PoolState.Extends.trans hExt02 hExt23) (by omega) hm3⟩

/-! ## 4. `br_add_wp` & `br_sub_wp` -/

private noncomputable def brAddSubBody (opName : String) (xs : Tup Val [i64, i64, i64, i64]) :
    Expr Val Cont [i64] :=
  Expr.load i64 (Arg.var xs.snd.snd.fst) fun ld =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.snd.snd.fst, Arg.imm 8, ())) fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld_1 =>
  Expr.load i64 (Arg.var xs.snd.snd.snd.fst) fun ld_2 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.snd.snd.snd.fst, Arg.imm 8, ())) fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld_3 =>
  Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
      (Arg.var xs.fst, Arg.var ld, Arg.var ld_3, ()) fun p =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
      (Arg.var p.fst, Arg.imm 0, ())) fun p_1 =>
    Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, ()))
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
        (Arg.var xs.fst, Arg.var ld_2, Arg.var ld_1, ()) fun p_2 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var p_2.fst, Arg.imm 0, ())) fun p_3 =>
      Expr.jnz (Arg.var p_3.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) opName
          (Arg.var xs.fst, Arg.var p.fst, Arg.var p_2.fst, ()) fun p =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var p.fst, Arg.imm 0, ())) fun p_4 =>
        Expr.jnz (Arg.var p_4.fst) (Expr.ret (Arg.imm 0, ()))
          (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
            (Arg.var xs.fst, Arg.var ld_1, Arg.var ld_3, ()) fun p_5 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_5.fst, Arg.imm 0, ())) fun p_6 =>
          Expr.jnz (Arg.var p_6.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
              (Arg.var xs.fst, Arg.var xs.snd.fst, Arg.var p.fst, Arg.var p_5.fst, ()) fun p =>
            (Expr.ret (Arg.var p.fst, ())))))))
    Blocks.nil)
  fun Js =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var ld_1, Arg.imm 3, ())) fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var ld_3, Arg.imm 3, ())) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) opName
        (Arg.var xs.fst, Arg.var ld, Arg.var ld_2, ()) fun p =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var p.fst, Arg.imm 0, ())) fun p_1 =>
      Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.store (t := i64) (Arg.var p.fst) (Arg.var xs.snd.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.snd.fst, Arg.imm 8, ())) fun p =>
          Expr.store (t := i64) (Arg.imm 3) (Arg.var p.fst) (Expr.ret (Arg.imm 1, ())))))
      (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())

private theorem br_addsub_wp (Γ : Env) (opName : String)
    (opInt : Int → Int → Int) (opRat : BigRat → BigRat → BigRat)
    (hOp : Γ.Has (as := [i64, i64, i64]) (bs := [i64]) opName
      (fun (xs : Tup Val [i64, i64, i64]) m (Q : Post [i64]) _ =>
      let (pool, a, b, ()) := xs
      ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
        let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
        st.Wf ∧ BigInt.Denotes st a za ∧ BigInt.Denotes st b zb ∧
        na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
        maxn + 2 ≤ st.freeLimbs ∧ na + nb + maxn + 1 ≤ st.scratch.length ∧
        (BiPool.At pool st ⋆ R) m ∧
        ∀ (res : Val i64) st' m',
          st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 2 →
          res ≠ 0#64 → BigInt.Denotes st' res (opInt za zb) →
          (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m'))
    (hMul : Γ.Has "bi_mul" biMulSpec) (hNorm : Γ.Has "br_normalize" brNormalizeSpec)
    (hCross : ∀ qa qb : BigRat,
      biLimbs (opInt (qa.num * (qb.den : Int)) (qb.num * (qa.den : Int))) ≤
        2 * max qa.size qb.size + 1)
    (hNormEq : ∀ qa qb : BigRat, ∀ h : (qa.den : Int) * (qb.den : Int) ≠ 0,
      BigRat.mkNorm (opInt (qa.num * (qb.den : Int)) (qb.num * (qa.den : Int)))
        ((qa.den : Int) * (qb.den : Int)) h = opRat qa qb)
    (hDen1 : ∀ {qa qb : BigRat}, qa.den = 1 → qb.den = 1 →
      opRat qa qb = BigRat.ofInt (opInt qa.num qb.num)) :
    ∀ (xs : Tup Val [i64, i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      (let (pool, out, a, b, ()) := xs
      ∃ (st : PoolState) (qa qb : BigRat) (R : Mem 64 → Prop),
        let s := max qa.size qb.size
        st.Wf ∧ s ≤ brSizeLimit ∧
        20 * s + 18 ≤ st.freeLimbs ∧ 12 * s + 7 ≤ st.scratch.length ∧
        (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m ∧
        ∀ st' m',
          st'.Wf → st.Extends st' → st'.len ≤ st.len + 20 * s + 18 →
          (BiPool.At pool st' ⋆ BigRat.At st' out (opRat qa qb) ⋆
            BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' →
          Q (1#64, ()) m') →
      wp Γ Q X (brAddSubBody opName xs) m := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  obtain ⟨s, hsDef⟩ : ∃ k, k = max qa.size qb.size := ⟨_, rfl⟩
  rw [← hsDef] at hsLim hfree hscr hQ
  have hfree' : 20 * s + 18 ≤ st.limbs.length - st.len := hfree
  have hanL : biLimbs qa.num ≤ s :=
    hsDef ▸ Nat.le_trans (biLimbs_num_le_size qa) (Nat.le_max_left _ _)
  have hadL : biLimbs (qa.den : Int) ≤ s :=
    hsDef ▸ Nat.le_trans (biLimbs_den_le_size qa) (Nat.le_max_left _ _)
  have hbnL : biLimbs qb.num ≤ s :=
    hsDef ▸ Nat.le_trans (biLimbs_num_le_size qb) (Nat.le_max_right _ _)
  have hbdL : biLimbs (qb.den : Int) ≤ s :=
    hsDef ▸ Nat.le_trans (biLimbs_den_le_size qb) (Nat.le_max_right _ _)
  have hn1L : biLimbs (qa.num * (qb.den : Int)) ≤ 2 * s := hsDef ▸ biLimbs_cross_mul_le qa qb
  have hn2L : biLimbs (qb.num * (qa.den : Int)) ≤ 2 * s := by
    have := biLimbs_cross_mul_le qb qa; rwa [Nat.max_comm, ← hsDef] at this
  have hrnL : biLimbs (opInt (qa.num * (qb.den : Int)) (qb.num * (qa.den : Int))) ≤ 2 * s + 1 :=
    hsDef ▸ hCross qa qb
  have hrdL : biLimbs ((qa.den : Int) * (qb.den : Int)) ≤ 2 * s :=
    hsDef ▸ biLimbs_den_mul_le qa qb
  have hmAB : max (biLimbs qa.num) (biLimbs qb.num) ≤ s := Nat.max_le.mpr ⟨hanL, hbnL⟩
  have hmN12 :
      max (biLimbs (qa.num * (qb.den : Int))) (biLimbs (qb.num * (qa.den : Int))) ≤ 2 * s :=
    Nat.max_le.mpr ⟨hn1L, hn2L⟩
  have hmRND : max (biLimbs (opInt (qa.num * (qb.den : Int)) (qb.num * (qa.den : Int))))
      (biLimbs ((qa.den : Int) * (qb.den : Int))) ≤ 2 * s + 1 :=
    Nat.max_le.mpr ⟨hrnL, Nat.le_succ_of_le hrdL⟩
  obtain ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd, la1, la2, lb1, lb2⟩ :=
    br_load_ab (m := m) (a := a) (b := b) (qa := qa) (qb := qb)
      (P := BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) (sep_34_5.mp hm)
  dsimp only [brAddSubBody]; wp_unfold
  refine ⟨an, la1, ad, la2, bn, lb1, bd, lb2, wp_join_group (ts := []) (fun _ m' => m' = m) ?_ ?_⟩
  · rintro _ _ _ rfl; dsimp only [Blocks.get_here]
    let R0 := BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨st, qa.num, (qb.den : Int), R0, hwf, hdan, hdbd,
      le_opLimit_of_le_size hsLim hanL, le_opLimit_of_le_size hsLim hbdL,
      by unfold PoolState.freeLimbs; omega, by omega,
      by dsimp only [R0]; simpa only [sep_assoc] using hm, ?_⟩
    dsimp only; intro n1 st1 m1 hwf1 hExt1 hlen1 hn1Ne hdn1 hm1
    wp_unfold; refine ⟨fun h0 => absurd h0 hn1Ne, fun _ => ?_⟩
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, qb.num, (qa.den : Int), R0, hwf1, BigInt.Denotes.mono hExt1 hdbn,
      BigInt.Denotes.mono hExt1 hdad,
      le_opLimit_of_le_size hsLim hbnL, le_opLimit_of_le_size hsLim hadL,
      by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; omega,
      by rw [hExt1.2.2.2.1]; omega, hm1, ?_⟩
    dsimp only; intro n2 st2 m2 hwf2 hExt12 hlen2 hn2Ne hdn2 hm2
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    wp_unfold; refine ⟨fun h0 => absurd h0 hn2Ne, fun _ => ?_⟩
    refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, qa.num * (qb.den : Int), qb.num * (qa.den : Int), R0, hwf2,
      BigInt.Denotes.mono hExt12 hdn1, hdn2,
      le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hn1L),
      le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hn2L),
      by unfold PoolState.freeLimbs; rw [hExt02.2.2.1]
         generalize max (biLimbs (qa.num * ↑qb.den)) (biLimbs (qb.num * ↑qa.den)) = mn at hmN12 ⊢
         omega,
      by rw [hExt02.2.2.2.1]
         generalize max (biLimbs (qa.num * ↑qb.den)) (biLimbs (qb.num * ↑qa.den)) = mn at hmN12 ⊢
         omega, hm2, ?_⟩
    intro rn st3 m3 hwf3 hExt23 hlen3 hrnNe hdrn hm3
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    have hlen3' : st3.len ≤ st2.len + 2 * s + 2 := by
      generalize max (biLimbs (qa.num * ↑qb.den)) (biLimbs (qb.num * ↑qa.den)) = mn at hmN12 hlen3
      omega
    wp_unfold; refine ⟨fun h0 => absurd h0 hrnNe, fun _ => ?_⟩
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, (qa.den : Int), (qb.den : Int), R0, hwf3,
      BigInt.Denotes.mono hExt03 hdad, BigInt.Denotes.mono hExt03 hdbd,
      le_opLimit_of_le_size hsLim hadL, le_opLimit_of_le_size hsLim hbdL,
      by unfold PoolState.freeLimbs; rw [hExt03.2.2.1]; omega,
      by rw [hExt03.2.2.2.1]; omega, hm3, ?_⟩
    dsimp only; intro rd st4 m4 hwf4 hExt34 hlen4 hrdNe hdrd hm4
    have hExt04 := PoolState.Extends.trans hExt03 hExt34
    have hrdNe0 : (qa.den : Int) * (qb.den : Int) ≠ 0 := by
      rw [← Int.natCast_mul]
      exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos qa.den_pos qb.den_pos))
    wp_unfold; refine ⟨fun h0 => absurd h0 hrdNe, fun _ => ?_⟩
    refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, opInt (qa.num * (qb.den : Int)) (qb.num * (qa.den : Int)),
      (qa.den : Int) * (qb.den : Int), BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R,
      hwf4, BigInt.Denotes.mono hExt34 hdrn, hdrd,
      Nat.max_le.mpr ⟨le_opLimit_of_size_mul hsLim hrnL,
        le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hrdL)⟩,
      by unfold PoolState.freeLimbs; rw [hExt04.2.2.1]
         generalize max (biLimbs (opInt (qa.num * ↑qb.den) (qb.num * ↑qa.den)))
           (biLimbs (↑qa.den * ↑qb.den)) = mr at hmRND ⊢; omega,
      by rw [hExt04.2.2.2.1]
         generalize max (biLimbs (opInt (qa.num * ↑qb.den) (qb.num * ↑qa.den)))
           (biLimbs (↑qa.den * ↑qb.den)) = mr at hmRND ⊢; omega,
      by dsimp only [R0] at hm4; simpa only [sep_assoc] using hm4,
      fun h0 => absurd h0 hrdNe0, fun hdenNe st5 m5 hwf5 hExt45 hlen5 hm5 => ?_⟩
    have hExt05 := PoolState.Extends.trans hExt04 hExt45
    have hlen5' : st5.len ≤ st.len + 20 * s + 18 := by
      generalize max (biLimbs (opInt (qa.num * ↑qb.den) (qb.num * ↑qa.den)))
        (biLimbs (↑qa.den * ↑qb.den)) = mr at hmRND hlen5; omega
    rw [hNormEq qa qb hdenNe] at hm5
    have hmb5 := br_at_mono2 hExt05 (sep_34_5.mp (by simpa only [sep_assoc] using hm5))
    exact hQ st5 m5 hwf5 hExt05 hlen5' (sep_34_5.mpr hmb5)
  · intro J hJ; wp_unfold
    refine ⟨fun had1 => ⟨fun hbd1 => ?_, fun _ => hJ () m rfl⟩, fun _ => hJ () m rfl⟩
    have hqa1 : qa.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdad).mp had1)
    have hqb1 : qb.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdbd).mp hbd1)
    refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
    refine ⟨st, qa.num, qb.num, BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R,
      hwf, hdan, hdbn,
      le_opLimit_of_le_size hsLim hanL, le_opLimit_of_le_size hsLim hbnL,
      by unfold PoolState.freeLimbs
         generalize max (biLimbs qa.num) (biLimbs qb.num) = mab at hmAB ⊢; omega,
      by generalize max (biLimbs qa.num) (biLimbs qb.num) = mab at hmAB ⊢; omega,
      by simpa only [sep_assoc] using hm, ?_⟩
    intro res st1 m1 hwf1 hExt1 hlen1 hresNe hdres hm1
    have hlen1' : st1.len ≤ st.len + 20 * s + 18 := by
      generalize max (biLimbs qa.num) (biLimbs qb.num) = mab at hmAB hlen1; omega
    wp_unfold; refine ⟨fun h0 => absurd h0 hresNe, fun _ => ?_⟩
    obtain ⟨hok1, hok2, hm2⟩ := store_br_slot m1 (hn := res) (hd := 3#64)
      (R := BiPool.At pool st1 ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R)
      (sep_2_5.mp (by simpa only [sep_assoc] using hm1))
    refine ⟨hok1, hok2, ?_⟩
    let m2 := storeMem (storeMem m1 i64 out res) i64 (out + 8#64) 3#64
    have hbr := br_at_of_cells (m := m2) (st := st1) (q := BigRat.ofInt (opInt qa.num qb.num))
      (R := BiPool.At pool st1 ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R)
      hdres (BigInt.Denotes.one st1) hm2
    rw [← hDen1 hqa1 hqb1] at hbr
    have hmb1 := br_at_mono2 hExt1 (sep_34_5.mp (sep_2_5.mpr hbr))
    exact hQ st1 m2 hwf1 hExt1 hlen1' (sep_34_5.mpr hmb1)

theorem br_add_wp (Γ : Env)
    (hAdd : Γ.Has "bi_add" biAddSpec) (hMul : Γ.Has "bi_mul" biMulSpec)
    (hNorm : Γ.Has "br_normalize" brNormalizeSpec) :
    ∀ xs m Q X, brAddSpec xs m Q X → Func.wp Γ br_add.body xs m Q X :=
  fun xs m Q X h => by
    unfold brAddSpec at h
    dsimp only [Func.wp, br_add, br_add_body]
    exact br_addsub_wp Γ "bi_add" HAdd.hAdd BigRat.add (fun _ _ _ _ h1 => hAdd _ _ _ _ h1)
      hMul hNorm biLimbs_cross_add_le
      (fun qa qb _ => by unfold BigRat.add; simp only [Int.natCast_mul])
      (fun h1 h2 => BigRat.add_of_den_one h1 h2) xs m Q X h

theorem br_sub_wp (Γ : Env)
    (hSub : Γ.Has "bi_sub" biSubSpec) (hMul : Γ.Has "bi_mul" biMulSpec)
    (hNorm : Γ.Has "br_normalize" brNormalizeSpec) :
    ∀ xs m Q X, brSubSpec xs m Q X → Func.wp Γ br_sub.body xs m Q X :=
  fun xs m Q X h => by
    unfold brSubSpec at h
    dsimp only [Func.wp, br_sub, br_sub_body]
    exact br_addsub_wp Γ "bi_sub" HSub.hSub BigRat.sub (fun _ _ _ _ h1 => hSub _ _ _ _ h1)
      hMul hNorm biLimbs_cross_sub_le
      (fun qa qb _ => by unfold BigRat.sub; simp only [Int.natCast_mul])
      (fun h1 h2 => BigRat.sub_of_den_one h1 h2) xs m Q X h

/-! ## 5. `br_mul_wp` & `br_div_wp` -/

theorem br_mul_wp (Γ : Env)
    (hMul : Γ.Has "bi_mul" biMulSpec)
    (hNorm : Γ.Has "br_normalize" brNormalizeSpec) :
    ∀ xs m Q X, brMulSpec xs m Q X → Func.wp Γ br_mul.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  have hanL : biLimbs qa.num ≤ max qa.size qb.size :=
    Nat.le_trans (biLimbs_num_le_size qa) (Nat.le_max_left _ _)
  have hadL : biLimbs (qa.den : Int) ≤ max qa.size qb.size :=
    Nat.le_trans (biLimbs_den_le_size qa) (Nat.le_max_left _ _)
  have hbnL : biLimbs qb.num ≤ max qa.size qb.size :=
    Nat.le_trans (biLimbs_num_le_size qb) (Nat.le_max_right _ _)
  have hbdL : biLimbs (qb.den : Int) ≤ max qa.size qb.size :=
    Nat.le_trans (biLimbs_den_le_size qb) (Nat.le_max_right _ _)
  have hrnL : biLimbs (qa.num * qb.num) ≤ 2 * max qa.size qb.size := biLimbs_num_mul_le qa qb
  have hrdL : biLimbs ((qa.den : Int) * (qb.den : Int)) ≤ 2 * max qa.size qb.size :=
    biLimbs_den_mul_le qa qb
  have ⟨hFin0, hM1F, hM1S, hAfterM1⟩ :=
    br_muldiv_bounds hanL hbnL hadL hbdL hrnL hrdL hfree hscr
  obtain ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd, la1, la2, lb1, lb2⟩ :=
    br_load_ab (m := m) (a := a) (b := b) (qa := qa) (qb := qb)
      (P := BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) (sep_34_5.mp hm)
  dsimp only [Func.wp, br_mul, br_mul_body]; wp_unfold
  refine ⟨an, la1, ad, la2, bn, lb1, bd, lb2, ?_⟩
  refine wp_join_group (ts := []) (fun _ m' => m' = m ∧ (qa.num = 0 ∨ qb.num = 0)) ?_ ?_
  · rintro _ _ m0 ⟨hm0, hzero⟩
    subst hm0
    dsimp only [Blocks.get_here]
    wp_unfold
    obtain ⟨hok1, hok2, hm1⟩ := store_br_slot m0 (hn := 1#64) (hd := 3#64)
      (R := BiPool.At pool st ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) (sep_2_5.mp hm)
    refine ⟨hok1, hok2, ?_⟩
    have hmul0 : qa.mul qb = BigRat.zero := by
      rcases hzero with ha0 | hb0
      · exact BigRat.mul_zero_left ha0
      · exact BigRat.mul_zero_right hb0
    let m1 := storeMem (storeMem m0 i64 out 1#64) i64 (out + 8#64) 3#64
    have hbr := br_at_of_cells (m := m1) (st := st) (q := BigRat.zero)
      (R := BiPool.At pool st ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R)
      (BigInt.Denotes.zero st) (BigInt.Denotes.one st) hm1
    rw [← hmul0] at hbr
    exact hQ st m1 hwf (PoolState.Extends.refl st) hFin0 (sep_2_5.mpr hbr)
  · intro J0 hJ0
    wp_unfold
    refine ⟨fun han0 => hJ0 () m ⟨rfl, Or.inl ((BigInt.Denotes.eq_one_iff hdan).mp han0)⟩,
      fun _ => ⟨fun hbn0 => hJ0 () m ⟨rfl, Or.inr ((BigInt.Denotes.eq_one_iff hdbn).mp hbn0)⟩,
        fun _ => ?_⟩⟩
    refine wp_join_group (ts := []) (fun _ m' => m' = m) ?_ ?_
    · rintro _ _ _ rfl
      dsimp only [Blocks.get_here]
      let R0 := BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R
      refine wp_call_spec hMul ?_
      dsimp only [vals, Arg.val]
      refine ⟨st, qa.num, qb.num, R0, hwf, hdan, hdbn,
        le_opLimit_of_le_size hsLim hanL, le_opLimit_of_le_size hsLim hbnL,
        hM1F, hM1S, by dsimp only [R0]; simpa only [sep_assoc] using hm, ?_⟩
      dsimp only
      intro rn st1 m1 hwf1 hExt1 hlen1 hrnNe hdrn hm1
      have ⟨_, hM2F, hM2S, hAfterM2⟩ := hAfterM1 hlen1
      wp_unfold
      refine ⟨fun h0 => absurd h0 hrnNe, fun _ => ?_⟩
      refine wp_call_spec hMul ?_
      dsimp only [vals, Arg.val]
      refine ⟨st1, (qa.den : Int), (qb.den : Int), R0, hwf1,
        BigInt.Denotes.mono hExt1 hdad, BigInt.Denotes.mono hExt1 hdbd,
        le_opLimit_of_le_size hsLim hadL, le_opLimit_of_le_size hsLim hbdL,
        by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; exact hM2F,
        by rw [hExt1.2.2.2.1]; exact hM2S, hm1, ?_⟩
      dsimp only
      intro rd st2 m2 hwf2 hExt12 hlen2 hrdNe hdrd hm2
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have ⟨hNF, hNS, hFin3⟩ := hAfterM2 hlen2
      have hrdNe0 : (qa.den : Int) * (qb.den : Int) ≠ 0 := by
        rw [← Int.natCast_mul]
        exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos qa.den_pos qb.den_pos))
      wp_unfold
      refine ⟨fun h0 => absurd h0 hrdNe, fun _ => ?_⟩
      refine wp_call_spec hNorm ?_
      dsimp only [vals, Arg.val]
      refine ⟨st2, qa.num * qb.num, (qa.den : Int) * (qb.den : Int),
        BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R,
        hwf2, BigInt.Denotes.mono hExt12 hdrn, hdrd,
        Nat.max_le.mpr ⟨le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hrnL),
          le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hrdL)⟩,
        by unfold PoolState.freeLimbs; rw [hExt02.2.2.1]; exact hNF,
        by rw [hExt02.2.2.2.1]; exact hNS,
        by dsimp only [R0] at hm2; simpa only [sep_assoc] using hm2,
        fun h0 => absurd h0 hrdNe0, fun hdenNe st3 m3 hwf3 hExt23 hlen3 hm3 => ?_⟩
      have hExt03 := PoolState.Extends.trans hExt02 hExt23
      have hmk : BigRat.mkNorm (qa.num * qb.num) ((qa.den : Int) * (qb.den : Int)) hdenNe =
          qa.mul qb := by
        unfold BigRat.mul; simp only [Int.natCast_mul]
      rw [hmk] at hm3
      have hmb3 := br_at_mono2 hExt03 (sep_34_5.mp (by simpa only [sep_assoc] using hm3))
      exact hQ st3 m3 hwf3 hExt03 (hFin3 hlen3) (sep_34_5.mpr hmb3)
    · intro J1 hJ1
      wp_unfold
      refine ⟨fun had1 => ⟨fun hbd1 => ?_, fun _ => hJ1 () m rfl⟩, fun _ => hJ1 () m rfl⟩
      have hqa1 : qa.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdad).mp had1)
      have hqb1 : qb.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdbd).mp hbd1)
      refine wp_call_spec hMul ?_
      dsimp only [vals, Arg.val]
      refine ⟨st, qa.num, qb.num, BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R,
        hwf, hdan, hdbn,
        le_opLimit_of_le_size hsLim hanL, le_opLimit_of_le_size hsLim hbnL,
        hM1F, hM1S, by simpa only [sep_assoc] using hm, ?_⟩
      dsimp only
      intro res st1 m1 hwf1 hExt1 hlen1 hresNe hdres hm1
      have ⟨hFastFin, _⟩ := hAfterM1 hlen1
      wp_unfold
      refine ⟨fun h0 => absurd h0 hresNe, fun _ => ?_⟩
      obtain ⟨hok1, hok2, hm2⟩ := store_br_slot m1 (hn := res) (hd := 3#64)
        (R := BiPool.At pool st1 ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R)
        (sep_2_5.mp (by simpa only [sep_assoc] using hm1))
      refine ⟨hok1, hok2, ?_⟩
      let m2 := storeMem (storeMem m1 i64 out res) i64 (out + 8#64) 3#64
      have hbr := br_at_of_cells (m := m2) (st := st1) (q := BigRat.ofInt (qa.num * qb.num))
        (R := BiPool.At pool st1 ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R)
        hdres (BigInt.Denotes.one st1) hm2
      rw [← BigRat.mul_of_den_one hqa1 hqb1] at hbr
      have hmb1 := br_at_mono2 hExt1 (sep_34_5.mp (sep_2_5.mpr hbr))
      exact hQ st1 m2 hwf1 hExt1 hFastFin (sep_34_5.mpr hmb1)

theorem br_div_wp (Γ : Env)
    (hMul : Γ.Has "bi_mul" biMulSpec)
    (hNorm : Γ.Has "br_normalize" brNormalizeSpec) :
    ∀ xs m Q X, brDivSpec xs m Q X → Func.wp Γ br_div.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hZero, hOk⟩
  have hanL : biLimbs qa.num ≤ max qa.size qb.size :=
    Nat.le_trans (biLimbs_num_le_size qa) (Nat.le_max_left _ _)
  have hadL : biLimbs (qa.den : Int) ≤ max qa.size qb.size :=
    Nat.le_trans (biLimbs_den_le_size qa) (Nat.le_max_left _ _)
  have hbnL : biLimbs qb.num ≤ max qa.size qb.size :=
    Nat.le_trans (biLimbs_num_le_size qb) (Nat.le_max_right _ _)
  have hbdL : biLimbs (qb.den : Int) ≤ max qa.size qb.size :=
    Nat.le_trans (biLimbs_den_le_size qb) (Nat.le_max_right _ _)
  have hrnL : biLimbs (qa.num * (qb.den : Int)) ≤ 2 * max qa.size qb.size :=
    biLimbs_cross_mul_le qa qb
  have hrdL : biLimbs ((qa.den : Int) * qb.num) ≤ 2 * max qa.size qb.size :=
    biLimbs_den_num_mul_le qa qb
  have ⟨hFin0, hM1F, hM1S, hAfterM1⟩ :=
    br_muldiv_bounds hanL hbdL hadL hbnL hrnL hrdL hfree hscr
  obtain ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd, la1, la2, lb1, lb2⟩ :=
    br_load_ab (m := m) (a := a) (b := b) (qa := qa) (qb := qb)
      (P := BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) (sep_34_5.mp hm)
  dsimp only [Func.wp, br_div, br_div_body]; wp_unfold
  refine ⟨an, la1, ad, la2, bn, lb1, bd, lb2,
    fun hbn0 => hZero ((BigInt.Denotes.eq_one_iff hdbn).mp hbn0), fun hbnNe0 => ?_⟩
  have hqbNe0 : qb.num ≠ 0 := fun h => hbnNe0 ((BigInt.Denotes.eq_one_iff hdbn).mpr h)
  refine ⟨fun han0 => ?_, fun _ => ?_⟩
  · have hqa0 : qa.num = 0 := (BigInt.Denotes.eq_one_iff hdan).mp han0
    obtain ⟨hok1, hok2, hm1⟩ := store_br_slot m (hn := 1#64) (hd := 3#64)
      (R := BiPool.At pool st ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) (sep_2_5.mp hm)
    refine ⟨hok1, hok2, ?_⟩
    let m1 := storeMem (storeMem m i64 out 1#64) i64 (out + 8#64) 3#64
    have hbr := br_at_of_cells (m := m1) (st := st) (q := BigRat.zero)
      (R := BiPool.At pool st ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R)
      (BigInt.Denotes.zero st) (BigInt.Denotes.one st) hm1
    rw [← BigRat.div_zero_left hqa0 hqbNe0] at hbr
    exact hOk hqbNe0 st m1 hwf (PoolState.Extends.refl st) hFin0 (sep_2_5.mpr hbr)
  · let R0 := BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R
    refine wp_call_spec hMul ?_
    dsimp only [vals, Arg.val]
    refine ⟨st, qa.num, (qb.den : Int), R0, hwf, hdan, hdbd,
      le_opLimit_of_le_size hsLim hanL, le_opLimit_of_le_size hsLim hbdL,
      hM1F, hM1S, by dsimp only [R0]; simpa only [sep_assoc] using hm, ?_⟩
    dsimp only
    intro rn st1 m1 hwf1 hExt1 hlen1 hrnNe hdrn hm1
    have ⟨_, hM2F, hM2S, hAfterM2⟩ := hAfterM1 hlen1
    wp_unfold
    refine ⟨fun h0 => absurd h0 hrnNe, fun _ => ?_⟩
    refine wp_call_spec hMul ?_
    dsimp only [vals, Arg.val]
    refine ⟨st1, (qa.den : Int), qb.num, R0, hwf1,
      BigInt.Denotes.mono hExt1 hdad, BigInt.Denotes.mono hExt1 hdbn,
      le_opLimit_of_le_size hsLim hadL, le_opLimit_of_le_size hsLim hbnL,
      by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; exact hM2F,
      by rw [hExt1.2.2.2.1]; exact hM2S, hm1, ?_⟩
    dsimp only
    intro rd st2 m2 hwf2 hExt12 hlen2 hrdNe hdrd hm2
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    have ⟨hNF, hNS, hFin3⟩ := hAfterM2 hlen2
    have hrdNe0 : (qa.den : Int) * qb.num ≠ 0 :=
      Int.mul_ne_zero (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt qa.den_pos)) hqbNe0
    wp_unfold
    refine ⟨fun h0 => absurd h0 hrdNe, fun _ => ?_⟩
    refine wp_call_spec hNorm ?_
    dsimp only [vals, Arg.val]
    refine ⟨st2, qa.num * (qb.den : Int), (qa.den : Int) * qb.num,
      BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R,
      hwf2, BigInt.Denotes.mono hExt12 hdrn, hdrd,
      Nat.max_le.mpr ⟨le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hrnL),
        le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hrdL)⟩,
      by unfold PoolState.freeLimbs; rw [hExt02.2.2.1]; exact hNF,
      by rw [hExt02.2.2.2.1]; exact hNS,
      by dsimp only [R0] at hm2; simpa only [sep_assoc] using hm2,
      fun h0 => absurd h0 hrdNe0, fun hdenNe st3 m3 hwf3 hExt23 hlen3 hm3 => ?_⟩
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    have hmk : BigRat.mkNorm (qa.num * (qb.den : Int)) ((qa.den : Int) * qb.num) hdenNe =
        qa.div qb hqbNe0 := by
      unfold BigRat.div; rfl
    rw [hmk] at hm3
    have hm3_5 : (BiPool.At pool st3 ⋆ BigRat.At st3 out (qa.div qb hqbNe0) ⋆
        BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m3 := by
      rw [← sep_assoc (BiPool.At pool st3 ⋆ BigRat.At st3 out _) (BigRat.At st a qa ⋆ _) R,
        ← sep_assoc (BiPool.At pool st3 ⋆ BigRat.At st3 out _) (BigRat.At st a qa)
          (BigRat.At st b qb)] at hm3
      exact hm3
    have hmb3 := br_at_mono2 hExt03 (sep_34_5.mp hm3_5)
    exact hOk hqbNe0 st3 m3 hwf3 hExt03 (hFin3 hlen3) (sep_34_5.mpr hmb3)

/-! ## 6. `br_cmp_wp` & `br_floor_wp` -/

theorem br_cmp_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hMul : Γ.Has "bi_mul" biMulSpec) :
    ∀ xs m Q X, brCmpSpec xs m Q X → Func.wp Γ br_cmp.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  obtain ⟨s, hsDef⟩ : ∃ k, k = max qa.size qb.size := ⟨_, rfl⟩
  rw [← hsDef] at hsLim hfree hscr hQ
  have hfree' : 4 * s + 2 ≤ st.limbs.length - st.len := hfree
  have hanL : biLimbs qa.num ≤ s :=
    hsDef ▸ Nat.le_trans (biLimbs_num_le_size qa) (Nat.le_max_left _ _)
  have hadL : biLimbs (qa.den : Int) ≤ s :=
    hsDef ▸ Nat.le_trans (biLimbs_den_le_size qa) (Nat.le_max_left _ _)
  have hbnL : biLimbs qb.num ≤ s :=
    hsDef ▸ Nat.le_trans (biLimbs_num_le_size qb) (Nat.le_max_right _ _)
  have hbdL : biLimbs (qb.den : Int) ≤ s :=
    hsDef ▸ Nat.le_trans (biLimbs_den_le_size qb) (Nat.le_max_right _ _)
  have hm_ab : (BigRat.At st a qa ⋆ (BigRat.At st b qb ⋆ (BiPool.At pool st ⋆ R))) m := by
    have h0 : (BiPool.At pool st ⋆ (BigRat.At st a qa ⋆ (BigRat.At st b qb ⋆ R))) m := by
      rwa [sep_assoc, sep_assoc] at hm
    rw [sep_swap12 (BiPool.At pool st) (BigRat.At st a qa),
      sep_swap12 (BiPool.At pool st) (BigRat.At st b qb)] at h0
    exact h0
  obtain ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd, la1, la2, lb1, lb2⟩ :=
    br_load_ab (m := m) (a := a) (b := b) (qa := qa) (qb := qb) (P := BiPool.At pool st ⋆ R) hm_ab
  dsimp only [Func.wp, br_cmp, br_cmp_body]; wp_unfold
  refine ⟨an, la1, ad, la2, bn, lb1, bd, lb2, fun hdeq => ?_, fun _ => ?_⟩
  · have hdenEq : qa.den = qb.den := by
      rw [hdeq] at hdad
      exact Int.ofNat.inj (BigInt.Denotes.eq_unique hdad hdbd)
    refine wp_call_spec hCmp ?_
    dsimp only [vals, Arg.val]
    refine ⟨st, qa.num, qb.num, BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R,
      hwf, hdan, hdbn, by rwa [sep_assoc, sep_assoc, ← sep_assoc (BigRat.At st a qa)] at hm, ?_⟩
    rw [← BigRat.cmp64_of_den_eq hdenEq]
    exact hQ st m hwf (PoolState.Extends.refl st) (by omega) hm
  · let R0 := BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R
    refine wp_call_spec hMul ?_
    dsimp only [vals, Arg.val]
    refine ⟨st, qa.num, (qb.den : Int), R0, hwf, hdan, hdbd,
      le_opLimit_of_le_size hsLim hanL, le_opLimit_of_le_size hsLim hbdL,
      by unfold PoolState.freeLimbs; omega, by omega,
      by dsimp only [R0]; rwa [sep_assoc, sep_assoc, ← sep_assoc (BigRat.At st a qa)] at hm, ?_⟩
    dsimp only
    intro lhs st1 m1 hwf1 hExt1 hlen1 hlhsNe hdlhs hm1
    wp_unfold
    refine ⟨fun h0 => absurd h0 hlhsNe, fun _ => ?_⟩
    refine wp_call_spec hMul ?_
    dsimp only [vals, Arg.val]
    refine ⟨st1, qb.num, (qa.den : Int), R0, hwf1,
      BigInt.Denotes.mono hExt1 hdbn, BigInt.Denotes.mono hExt1 hdad,
      le_opLimit_of_le_size hsLim hbnL, le_opLimit_of_le_size hsLim hadL,
      by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; omega,
      by rw [hExt1.2.2.2.1]; omega, hm1, ?_⟩
    dsimp only
    intro rhs st2 m2 hwf2 hExt12 hlen2 hrhsNe hdrhs hm2
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    wp_unfold
    refine ⟨fun h0 => absurd h0 hrhsNe, fun _ => ?_⟩
    refine wp_call_spec hCmp ?_
    dsimp only [vals, Arg.val]
    refine ⟨st2, qa.num * (qb.den : Int), qb.num * (qa.den : Int), R0,
      hwf2, BigInt.Denotes.mono hExt12 hdlhs, hdrhs, hm2, ?_⟩
    have hm2_ab : (BigRat.At st a qa ⋆ (BigRat.At st b qb ⋆ (BiPool.At pool st2 ⋆ R))) m2 := by
      dsimp only [R0] at hm2
      rw [sep_assoc (BigRat.At st a qa) (BigRat.At st b qb) R,
        sep_swap12 (BiPool.At pool st2) (BigRat.At st a qa),
        sep_swap12 (BiPool.At pool st2) (BigRat.At st b qb)] at hm2
      exact hm2
    have hmb2 := br_at_mono2 hExt02 hm2_ab
    rw [sep_swap12 (BigRat.At st2 b qb) (BiPool.At pool st2),
      sep_swap12 (BigRat.At st2 a qa) (BiPool.At pool st2),
      ← sep_assoc, ← sep_assoc] at hmb2
    exact hQ st2 m2 hwf2 hExt02 (by omega) hmb2

theorem br_floor_wp (Γ : Env) (hDiv : Γ.Has "bi_divmod" biDivModSpec) :
    ∀ xs m Q X, brFloorSpec xs m Q X → Func.wp Γ br_floor.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, qa, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  let s := qa.size
  have hfree' : 2 * s + 2 ≤ st.limbs.length - st.len := hfree
  have hanL : biLimbs qa.num ≤ s := biLimbs_num_le_size qa
  have hadL : biLimbs (qa.den : Int) ≤ s := biLimbs_den_le_size qa
  obtain ⟨an, ad, hdan, hdad, hma⟩ := br_at_unpack (m := m) (p := a)
    (R := BiPool.At pool st ⋆ R) (sep_2_3.mp hm)
  have hma1 : (cell64 a an ⋆ (cell64 (a + 8#64) ad ⋆ BiPool.At pool st ⋆ R)) m := by
    simpa only [sep_assoc] using hma
  have hma2 : (cell64 (a + 8#64) ad ⋆ (cell64 a an ⋆ BiPool.At pool st ⋆ R)) m := by
    have h0 : (cell64 a an ⋆ (cell64 (a + 8#64) ad ⋆ (BiPool.At pool st ⋆ R))) m := by
      simpa only [sep_assoc] using hma
    rw [sep_swap12 (cell64 a an) (cell64 (a + 8#64) ad)] at h0
    simpa only [sep_assoc] using h0
  dsimp only [Func.wp, br_floor, br_floor_body]
  wp_unfold
  refine ⟨an, loadVal_cell64 hma1, ad, loadVal_cell64 hma2, fun had1 => ?_, fun _ => ?_⟩
  · have hqa1 : qa.den = 1 := by
      have := (BigInt.Denotes.eq_three_iff hdad).mp had1; omega
    have hfl := BigRat.floor_of_den_one hqa1
    rw [← hfl] at hdan
    exact hQ an st m hwf (PoolState.Extends.refl st) (by omega)
      (BigInt.Denotes.ne_zero hdan) hdan hm
  · have hdenNe0 : (qa.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt qa.den_pos)
    have h0opt : (BiPool.At pool st ⋆ optCell64 0#64 0#64 ⋆ (BigRat.At st a qa ⋆ R)) m := by
      unfold optCell64; rw [ite_eq_left rfl, sep_emp]
      rwa [sep_assoc] at hm
    refine wp_call_spec hDiv ?_
    dsimp only [vals, Arg.val]
    refine ⟨st, qa.num, (qa.den : Int), 0#64, BigRat.At st a qa ⋆ R, hwf, hdan, hdad,
      le_opLimit_of_le_size hsLim hanL, le_opLimit_of_le_size hsLim hadL,
      by unfold PoolState.freeLimbs; omega, by omega, h0opt,
      fun h0 => absurd h0 hdenNe0, fun _ qh _ st1 m1 hwf1 hExt1 hlen1 hqhNe hqDen _ hm1 => ?_⟩
    rw [ite_eq_left (show (0 : BitVec 64) = 0#64 by decide)] at hlen1
    have hm1' : (BiPool.At pool st1 ⋆ BigRat.At st a qa ⋆ R) m1 := by
      unfold optCell64 at hm1
      rw [ite_eq_left (show (0 : BitVec 64) = 0#64 by decide), sep_emp, ← sep_assoc] at hm1
      exact hm1
    have hma1' := sep_mono (P' := BigRat.At st1 a qa)
      (fun _ h => BigRat.At.mono hExt1 h) (sep_2_3.mp hm1')
    exact hQ qh st1 m1 hwf1 hExt1 (by omega) hqhNe hqDen (sep_2_3.mpr hma1')

end

end LeanQbe.T.Std.BigNum.Proofs
