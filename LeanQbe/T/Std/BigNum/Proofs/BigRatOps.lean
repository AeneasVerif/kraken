/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
public import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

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

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC

/-! ## 1. Shared FrameCalc V2.8 `BigRat` Combinators & Bounds -/

private theorem brMono {st st' : PoolState} (h : st.Extends st') {p : BitVec 64} {q : BigRat} :
    ∀ m, BigRat.At st p q m → BigRat.At st' p q m := fun _ => BigRat.At.mono h

private noncomputable abbrev callNz3 (fn : String) (a0 a1 a2 : Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64]) (bs := [i64]) fn (Arg.var a0, Arg.var a1, Arg.var a2, ()) fun p =>
  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var p.1, Arg.imm 0, ())⟩ fun c =>
  .jnz (Arg.var c.1) (.ret (Arg.imm 0, ())) (k p)

private noncomputable abbrev brStoreRet (out : Val i64) (hnArg hdArg : Arg Val i64) :
    Expr Val Cont [i64] :=
  .store (t := i64) hnArg (Arg.var out)
    (.let_ ⟨OpCode.add i64, (Arg.var out, Arg.imm 8, ())⟩ fun p =>
      .store (t := i64) hdArg (Arg.var p.1) (.ret (Arg.imm 1, ())))

private theorem wp_call_nz {Γ : Env} {fn : String} {as rs : List Ty}
    {S : Spec as [i64]} {args : Tup (Arg Val) as} {failRet : Tup (Arg Val) rs}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' => r.1 ≠ 0#64 ∧ wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := as) (bs := [i64]) fn args fun p =>
      .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var p.1, Arg.imm 0, ())⟩ fun p1 =>
        .jnz (Arg.var p1.1) (.ret failRet) (k p)) m := by
  refine ⟨_, X, hHas _ m _ X hPre, fun ⟨r, ⟨⟩⟩ m' ⟨hne, hk⟩ => ?_, fun _ _ _ _ h => h⟩
  sym => fsteps_nogrp; tactic => exact hk

private theorem br_at_of_cells {st : PoolState} {out hn hd : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdn : BigInt.Denotes st hn q.num) (hdd : BigInt.Denotes st hd (q.den : Int))
    (hm : (cell64 out hn ⋆ cell64 (out + 8#64) hd ⋆ R) m) : (BigRat.At st out q ⋆ R) m := by
  have hm' : ((cell64 out hn ⋆ cell64 (out + 8#64) hd) ⋆ R) m := by fperm hm
  rcases sep_iff.mp hm' with ⟨m1, m2, hunion, hdisj, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hunion, hdisj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩

private theorem br_at_unpack {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.At st p q ⋆ R) m) :
    ∃ hn hd, BigInt.Denotes st hn q.num ∧ BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hunion, hdisj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩
  have h12 := sep_iff.mpr ⟨m1, m2, hunion, hdisj, hm1, hm2⟩
  exact ⟨hn, hd, hdn, hdd, by fperm h12⟩

private theorem wp_store_br_ret {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {out : BitVec 64} {hnArg hdArg : Arg Val i64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdn : BigInt.Denotes st (Arg.val hnArg) q.num)
    (hdd : BigInt.Denotes st (Arg.val hdArg) (q.den : Int))
    (hm : (BigRat.Slot out ⋆ R) m)
    (hQ : ∀ m', (BigRat.At st out q ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (brStoreRet out hnArg hdArg) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hun, hdj, ⟨w0, w1, hm1⟩, hm2⟩
  have hm0 : (cell64 out w0 ⋆ cell64 (out + 8#64) w1 ⋆ R) m := by
    have h12 := sep_iff.mpr ⟨m1, m2, hun, hdj, hm1, hm2⟩; fperm h12
  clear hm hm1 hm2 hun hdj
  sym => fsteps; tactic => rename_i m' hm'; exact br_at_of_cells hdn hdd (by fperm hm')

private theorem br_unary_load_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {a : BitVec 64} {qa : BigRat} {P : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont rs} (hm : (BigRat.At st a qa ⋆ P) m)
    (hk : ∀ an ad, BigInt.Denotes st an qa.num → BigInt.Denotes st ad (qa.den : Int) →
      wp Γ Q X (k an ad) m) :
    wp Γ Q X (.load i64 (Arg.var a) fun an =>
      .let_ ⟨OpCode.add i64, (Arg.var a, Arg.imm 8, ())⟩ fun pa =>
      .load i64 (Arg.var pa.1) fun ad => k an ad) m := by
  obtain ⟨an, ad, hdan, hdad, hma⟩ := br_at_unpack hm
  have hGoal := hk an ad hdan hdad; clear hm hk
  sym => fsteps_nogrp; tactic => exact hGoal

private theorem br_binop_load_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {a b : BitVec 64} {qa qb : BigRat} {P : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont rs}
    (hm : (BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ P) m)
    (hk : ∀ an ad bn bd,
      BigInt.Denotes st an qa.num → BigInt.Denotes st ad (qa.den : Int) →
      BigInt.Denotes st bn qb.num → BigInt.Denotes st bd (qb.den : Int) →
      wp Γ Q X (k an ad bn bd) m) :
    wp Γ Q X (.load i64 (Arg.var a) fun an =>
      .let_ ⟨OpCode.add i64, (Arg.var a, Arg.imm 8, ())⟩ fun pa =>
      .load i64 (Arg.var pa.1) fun ad =>
      .load i64 (Arg.var b) fun bn =>
      .let_ ⟨OpCode.add i64, (Arg.var b, Arg.imm 8, ())⟩ fun pb =>
      .load i64 (Arg.var pb.1) fun bd => k an ad bn bd) m := by
  obtain ⟨an, ad, hdan, hdad, hma⟩ := br_at_unpack (R := BigRat.At st b qb ⋆ P) (by fperm hm)
  obtain ⟨bn, bd, hdbn, hdbd, hmab⟩ := br_at_unpack (p := b)
    (R := cell64 a an ⋆ cell64 (a + 8#64) ad ⋆ P) (by fperm hma)
  have hGoal := hk an ad bn bd hdan hdad hdbn hdbd; clear hm hma hk
  sym => fsteps_nogrp; tactic => exact hGoal

private theorem wp_bi_mul_nz {Γ : Env} (hMul : Γ.Has "bi_mul" biMulSpec)
    {pool a b : BitVec 64} {failRet : Tup (Arg Val) [i64]}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    {st : PoolState} {za zb : Int} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (haLim : biLimbs za ≤ biOpLimbLimit) (hbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zb + 1 ≤ st.freeLimbs)
    (hscr : 2 * (biLimbs za + biLimbs zb) ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hk : ∀ res st' m', st'.Wf → st.Extends st' →
      st'.len ≤ st.len + biLimbs za + biLimbs zb + 1 →
      BigInt.Denotes st' res (za * zb) → (BiPool.At pool st' ⋆ R) m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
        (Arg.var pool, Arg.var a, Arg.var b, ()) fun p =>
        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var p.1, Arg.imm 0, ())⟩ fun p1 =>
          .jnz (Arg.var p1.1) (.ret failRet) (k p)) m :=
  wp_call_nz hMul ⟨st, za, zb, R, hwf, hda, hdb, haLim, hbLim, hfree, hscr, hm,
    fun res st' m' hwf' hExt hlen' hne hden hm' =>
      ⟨hne, hk res st' m' hwf' hExt hlen' hden hm'⟩⟩

private theorem wp_bi_div_null_nz {Γ : Env} (hDiv : Γ.Has "bi_divmod" biDivModSpec)
    {pool a g : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    {st : PoolState} {za zg : Int} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hda : BigInt.Denotes st a za) (hdg : BigInt.Denotes st g zg)
    (hgNe0 : zg ≠ 0) (haLim : biLimbs za ≤ biOpLimbLimit) (hgLim : biLimbs zg ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zg + 2 ≤ st.freeLimbs)
    (hscr : 3 * biLimbs za + 3 * biLimbs zg + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hk : ∀ qh st' m', st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs za + 1 →
      BigInt.Denotes st' qh (za.ediv zg) → (BiPool.At pool st' ⋆ R) m' →
      wp Γ Q X (k (qh, ())) m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
        (Arg.var pool, Arg.var a, Arg.var g, Arg.imm 0, ()) fun p =>
        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var p.1, Arg.imm 0, ())⟩ fun p1 =>
          .jnz (Arg.var p1.1) (.ret (Arg.imm 0, ())) (k p)) m := by
  refine wp_call_nz hDiv ?_; dsimp only [vals, Arg.val]
  have h00 : ((0 : BitVec 64) = 0#64) = True := eq_true rfl
  refine ⟨st, za, zg, 0#64, R, hwf, hda, hdg, haLim, hgLim, hfree, hscr,
    by unfold optCell64; simp only [h00, ↓reduceIte, sep_emp]; exact hm,
    fun h0 => absurd h0 hgNe0,
    fun _ qh _ st' m' hwf' hExt hlen' hne hden _ hm' => ⟨hne, ?_⟩⟩
  simp only [h00, ↓reduceIte] at hlen'
  unfold optCell64 at hm'; simp only [h00, ↓reduceIte, sep_emp] at hm'
  exact hk qh st' m' hwf' hExt (by rwa [← Nat.add_assoc] at hlen') hden hm'

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem le_add_add_r (a b c : Nat) : a ≤ a + b + c :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right _ c)
private theorem step_free {l0 l1 cap a b : Nat} (h1 : l1 ≤ l0 + a) (hf : a + b ≤ cap - l0) :
    b ≤ cap - l1 :=
  Nat.le_trans (Nat.le_sub_of_add_le (Nat.add_comm a b ▸ hf))
    (Nat.sub_sub cap l0 a ▸ Nat.sub_le_sub_left h1 cap)
private theorem lin_le {a1 a2 c1 c2 s : Nat} (ha : a1 ≤ a2) (hc : c1 ≤ c2) :
    a1 * s + c1 ≤ a2 * s + c2 := Nat.add_le_add (Nat.mul_le_mul_right s ha) hc
private theorem lin1_le {a c1 c2 s : Nat} (ha : 1 ≤ a) (hc : c1 ≤ c2) : s + c1 ≤ a * s + c2 := by
  have h := lin_le (s := s) ha hc; rwa [Nat.one_mul] at h
private theorem x_add_le {x a c k s b : Nat} (hx : x ≤ s) (ha : 1 ≤ a) (hc : k ≤ c)
    (hb : a * s + c ≤ b) : x + k ≤ b :=
  Nat.le_trans (Nat.add_le_add_right hx k) (Nat.le_trans (lin1_le ha hc) hb)
private theorem xy_add_le {x y a c k s b : Nat} (hx : x ≤ s) (hy : y ≤ s) (ha : 2 ≤ a)
    (hc : k ≤ c) (hb : a * s + c ≤ b) : x + y + k ≤ b :=
  Nat.le_trans (Nat.add_le_add_right (Nat.two_mul s ▸ Nat.add_le_add hx hy) k)
    (Nat.le_trans (lin_le ha hc) hb)
private theorem scr_div_le {x y ml scr : Nat} (hx : x ≤ ml) (hy : y ≤ ml)
    (hs : 6 * ml + 1 ≤ scr) : 3 * x + 3 * y + 1 ≤ scr :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_mul 3 3 ml ▸
    Nat.add_le_add (Nat.mul_le_mul_left 3 hx) (Nat.mul_le_mul_left 3 hy)) 1) hs
private theorem lin_step_1 {l0 l1 x c s : Nat} (hx : x ≤ s) (h1 : l1 ≤ l0 + x + c) :
    l1 ≤ l0 + 1 * s + c := by
  rw [Nat.one_mul]; exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.add_le_add_left hx l0) c)
private theorem lin_add (a b c d s : Nat) :
    (a * s + c) + (b * s + d) = (a + b) * s + (c + d) := by
  rw [Nat.add_mul, Nat.add_assoc, ← Nat.add_assoc c, Nat.add_comm c (b * s),
    Nat.add_assoc (b * s), ← Nat.add_assoc]
private theorem lin_chain {l0 l1 l2 a1 c1 a2 c2 s : Nat}
    (h1 : l1 ≤ l0 + a1 * s + c1) (h2 : l2 ≤ l1 + a2 * s + c2) :
    l2 ≤ l0 + (a1 + a2) * s + (c1 + c2) := by
  have h := Nat.le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_right h1 (a2 * s)) c2)
  rwa [Nat.add_assoc l0 (a1 * s) c1, Nat.add_assoc (l0 + (a1 * s + c1)),
    Nat.add_assoc l0, lin_add, ← Nat.add_assoc] at h
private theorem lin_free {l0 l1 cap a c b d s : Nat}
    (h1 : l1 ≤ l0 + a * s + c) (hf : (a + b) * s + (c + d) ≤ cap - l0) :
    b * s + d ≤ cap - l1 := step_free (by rwa [← Nat.add_assoc]) (by rwa [lin_add])
private theorem lin_bound_up {l0 l1 a1 c1 a2 c2 s : Nat}
    (h1 : l1 ≤ l0 + a1 * s + c1) (ha : a1 ≤ a2) (hc : c1 ≤ c2) : l1 ≤ l0 + a2 * s + c2 :=
  Nat.le_trans h1 (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right s ha) l0) hc)
private theorem lin_step_xy {l0 l1 x y s : Nat} (hx : x ≤ s) (hy : y ≤ s)
    (h1 : l1 ≤ l0 + x + y + 1) : l1 ≤ l0 + 2 * s + 1 := by
  rw [Nat.add_assoc l0 x y] at h1
  exact Nat.le_trans h1 (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.two_mul s ▸ Nat.add_le_add hx hy) l0) 1)
private theorem lin_step_k {l0 l1 x c s k : Nat} (hx : x ≤ k * s)
    (h1 : l1 ≤ l0 + x + c) : l1 ≤ l0 + k * s + c :=
  Nat.le_trans h1 (Nat.add_le_add_right (Nat.add_le_add_left hx l0) c)
private theorem mul2_xy_le {x y a c s scr : Nat} (hx : x ≤ s) (hy : y ≤ s)
    (ha : 4 ≤ a) (hscr : a * s + c ≤ scr) : 2 * (x + y) ≤ scr := by
  have h1 : 2 * (x + y) ≤ 4 * s := by
    rw [show (4 : Nat) * s = 2 * (s + s) by rw [Nat.mul_add, ← Nat.add_mul]]
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add hx hy)
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ c)
    (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right s ha) c) hscr))
private theorem le_opLimit_of_size_mul {k s : Nat} (hs : s ≤ brSizeLimit) (hk : k ≤ 2 * s + 1) :
    k ≤ biOpLimbLimit :=
  Nat.le_trans hk (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hs)) (d_true rfl))
private theorem le_opLimit_of_le_size {k s : Nat} (hs : s ≤ brSizeLimit) (hk : k ≤ s) :
    k ≤ biOpLimbLimit := Nat.le_trans hk (Nat.le_trans hs (d_true rfl))
private theorem br_size_bounds (qa qb : BigRat) :
    let s := max qa.size qb.size
    biLimbs qa.num ≤ s ∧ biLimbs (qa.den : Int) ≤ s ∧
    biLimbs qb.num ≤ s ∧ biLimbs (qb.den : Int) ≤ s :=
  ⟨Nat.le_trans (biLimbs_num_le_size qa) (Nat.le_max_left _ _),
   Nat.le_trans (biLimbs_den_le_size qa) (Nat.le_max_left _ _),
   Nat.le_trans (biLimbs_num_le_size qb) (Nat.le_max_right _ _),
   Nat.le_trans (biLimbs_den_le_size qb) (Nat.le_max_right _ _)⟩
private theorem br_muldiv_bounds {s x1 y1 x2 y2 rn rd cap0 l0 scr0 : Nat}
    (hx1 : x1 ≤ s) (hy1 : y1 ≤ s) (hx2 : x2 ≤ s) (hy2 : y2 ≤ s)
    (hrn : rn ≤ 2 * s) (hrd : rd ≤ 2 * s)
    (hfree : 16 * s + 12 ≤ cap0 - l0) (hscr : 12 * s + 7 ≤ scr0) :
    l0 ≤ l0 + 16 * s + 12 ∧ x1 + y1 + 1 ≤ cap0 - l0 ∧ 2 * (x1 + y1) ≤ scr0 ∧
    ∀ {l1}, l1 ≤ l0 + x1 + y1 + 1 →
      l1 ≤ l0 + 16 * s + 12 ∧ x2 + y2 + 1 ≤ cap0 - l1 ∧ 2 * (x2 + y2) ≤ scr0 ∧
      ∀ {l2}, l2 ≤ l1 + x2 + y2 + 1 →
        6 * max rn rd + 6 ≤ cap0 - l2 ∧ 6 * max rn rd + 1 ≤ scr0 ∧
        ∀ {l3}, l3 ≤ l2 + 6 * max rn rd + 6 → l3 ≤ l0 + 16 * s + 12 := by
  have h6m : 6 * max rn rd ≤ 12 * s := by
    have := Nat.mul_le_mul_left 6 (Nat.max_le.mpr ⟨hrn, hrd⟩); rwa [← Nat.mul_assoc] at this
  refine ⟨le_add_add_r _ _ _, xy_add_le hx1 hy1 (d_true rfl) (d_true rfl) hfree,
    mul2_xy_le hx1 hy1 (d_true rfl) hscr, fun {l1} hl1 => ?_⟩
  have hl1s := lin_step_xy hx1 hy1 hl1
  have hf1 : 14 * s + 11 ≤ cap0 - l1 := lin_free (a := 2) (c := 1) (b := 14) (d := 11) hl1s hfree
  refine ⟨lin_bound_up hl1s (d_true rfl) (d_true rfl),
    xy_add_le hx2 hy2 (d_true rfl) (d_true rfl) hf1,
    mul2_xy_le hx2 hy2 (d_true rfl) hscr, fun {l2} hl2 => ?_⟩
  have hl2s := lin_chain hl1s (lin_step_xy hx2 hy2 hl2)
  have hf2 : 12 * s + 10 ≤ cap0 - l2 := lin_free (a := 4) (c := 2) (b := 12) (d := 10) hl2s hfree
  refine ⟨Nat.le_trans (Nat.add_le_add_right h6m 6) (Nat.le_trans (lin_le (Nat.le_refl 12)
    (d_true rfl)) hf2),
    Nat.le_trans (Nat.add_le_add_right h6m 1) (Nat.le_trans (lin_le (Nat.le_refl 12)
      (d_true rfl)) hscr),
    fun {l3} hl3 =>
      lin_bound_up (lin_chain hl2s (lin_step_k h6m hl3)) (Nat.le_refl 16) (d_true rfl)⟩

private theorem br_mul2_norm_wp {Γ : Env}
    (hMul : Γ.Has "bi_mul" biMulSpec) (hNorm : Γ.Has "br_normalize" brNormalizeSpec)
    {pool out a b x1 y1 x2 y2 : BitVec 64}
    {st : PoolState} {qa qb qRes : BigRat} {zx1 zy1 zx2 zy2 : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hsLim : max qa.size qb.size ≤ brSizeLimit)
    (hx1L : biLimbs zx1 ≤ max qa.size qb.size) (hy1L : biLimbs zy1 ≤ max qa.size qb.size)
    (hx2L : biLimbs zx2 ≤ max qa.size qb.size) (hy2L : biLimbs zy2 ≤ max qa.size qb.size)
    (hrnL : biLimbs (zx1 * zy1) ≤ 2 * max qa.size qb.size)
    (hrdL : biLimbs (zx2 * zy2) ≤ 2 * max qa.size qb.size)
    (hfree : 16 * max qa.size qb.size + 12 ≤ st.freeLimbs)
    (hscr : 12 * max qa.size qb.size + 7 ≤ st.scratch.length)
    (hdx1 : BigInt.Denotes st x1 zx1) (hdy1 : BigInt.Denotes st y1 zy1)
    (hdx2 : BigInt.Denotes st x2 zx2) (hdy2 : BigInt.Denotes st y2 zy2)
    (hrdNe0 : zx2 * zy2 ≠ 0)
    (hmk : ∀ h : zx2 * zy2 ≠ 0, BigRat.mkNorm (zx1 * zy1) (zx2 * zy2) h = qRes)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m)
    (hQ : ∀ st' m', st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 16 * max qa.size qb.size + 12 →
      (BiPool.At pool st' ⋆ BigRat.At st' out qRes ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (callNz3 "bi_mul" pool x1 y1 fun p =>
       callNz3 "bi_mul" pool x2 y2 fun p2 =>
       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
         (Arg.var pool, Arg.var out, Arg.var p.1, Arg.var p2.1, ()) fun r =>
         .ret (Arg.var r.1, ())) m := by
  have ⟨_, hM1F, hM1S, hAfterM1⟩ := br_muldiv_bounds hx1L hy1L hx2L hy2L hrnL hrdL hfree hscr
  let R0 := BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R
  refine wp_bi_mul_nz hMul hwf hdx1 hdy1
    (le_opLimit_of_le_size hsLim hx1L) (le_opLimit_of_le_size hsLim hy1L)
    hM1F hM1S (R := R0) (by dsimp only [R0]; fperm hm)
    fun rn st1 m1 hwf1 hExt1 hlen1 hdrn hm1 => ?_
  have ⟨_, hM2F, hM2S, hAfterM2⟩ := hAfterM1 hlen1
  refine wp_bi_mul_nz hMul hwf1
    (BigInt.Denotes.mono hExt1 hdx2) (BigInt.Denotes.mono hExt1 hdy2)
    (le_opLimit_of_le_size hsLim hx2L) (le_opLimit_of_le_size hsLim hy2L)
    (by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; exact hM2F)
    (by rw [hExt1.2.2.2.1]; exact hM2S) hm1
    fun rd st2 m2 hwf2 hExt12 hlen2 hdrd hm2 => ?_
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have ⟨hNF, hNS, hFin3⟩ := hAfterM2 hlen2
  refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, zx1 * zy1, zx2 * zy2, BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R,
    hwf2, BigInt.Denotes.mono hExt12 hdrn, hdrd,
    Nat.max_le.mpr ⟨le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hrnL),
      le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hrdL)⟩,
    by unfold PoolState.freeLimbs; rw [hExt02.2.2.1]; exact hNF,
    by rw [hExt02.2.2.2.1]; exact hNS,
    by dsimp only [R0] at hm2; fperm hm2,
    fun h0 => absurd h0 hrdNe0,
    fun hdenNe st3 m3 hwf3 hExt23 hlen3 hm3 => ?_⟩
  have hExt03 := PoolState.Extends.trans hExt02 hExt23
  rw [hmk hdenNe] at hm3
  sym =>
    fsteps
    tactic =>
      exact hQ st3 m3 hwf3 hExt03 (hFin3 hlen3)
        (by sep_frame hm3 using [brMono hExt03, brMono hExt03])

private theorem br_den1_fast_wp {Γ : Env} {opName : String} {opSp : Spec [i64, i64, i64] [i64]}
    (hOp : Γ.Has opName opSp)
    {pool out a b an ad bn bd : BitVec 64} {st : PoolState} {qa qb qRes : BigRat}
    {zRes : Int} {lenBound : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {J : Cont []}
    (hdad : BigInt.Denotes st ad (qa.den : Int)) (hdbd : BigInt.Denotes st bd (qb.den : Int))
    (hDen1 : qa.den = 1 → qb.den = 1 → qRes = BigRat.ofInt zRes)
    (hCall : qa.den = 1 → qb.den = 1 →
      opSp (pool, an, bn, ()) m
        (fun r m1 => r.1 ≠ 0#64 ∧ ∃ st1, st1.Wf ∧ st.Extends st1 ∧
          st1.len ≤ st.len + lenBound ∧ BigInt.Denotes st1 r.1 zRes ∧
          (BiPool.At pool st1 ⋆ BigRat.Slot out ⋆
           BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m1) X)
    (hJ : J () m)
    (hQ : ∀ st' m', st'.Wf → st.Extends st' → st'.len ≤ st.len + lenBound →
      (BiPool.At pool st' ⋆ BigRat.At st' out qRes ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var ad, Arg.imm 3, ())⟩ fun p1 =>
       .jnz (Arg.var p1.1)
         (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var bd, Arg.imm 3, ())⟩ fun p2 =>
          .jnz (Arg.var p2.1)
            (callNz3 opName pool an bn fun s => brStoreRet out (Arg.var s.1) (Arg.imm 3))
            (.jump J ()))
         (.jump J ())) m := by
  have hJp : ∀ xs m', m' = m → J xs m' := fun ⟨⟩ _ h => h ▸ hJ
  sym =>
    fsteps_nogrp
    · tactic =>
        have hqa1 : qa.den = 1 :=
          Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdad).mp (by assumption))
        have hqb1 : qb.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdbd).mp hc)
        refine ⟨_, X, hOp _ m _ X (hCall hqa1 hqb1), ?_, fun _ _ _ _ h => h⟩
        rintro ⟨res, ⟨⟩⟩ m1 ⟨hresNe, st1, hwf1, hExt1, hlen1, hdres, hm1⟩
        sym =>
          fsteps_nogrp
          tactic =>
            refine wp_store_br_ret (q := BigRat.ofInt zRes) hdres (BigInt.Denotes.one st1)
              (by fperm hm1) fun m2 hm2 => ?_
            rw [← hDen1 hqa1 hqb1] at hm2
            exact hQ st1 m2 hwf1 hExt1 hlen1
              (by sep_frame hm2 using [brMono hExt1, brMono hExt1])
    · tactic => exact hJ
    · tactic => exact hJ

/-! ## 2. `br_normalize_wp` -/

private c0_subexpr! br_norm_reduce_sub from br_normalize_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]

private theorem br_norm_reduce_wp {Γ : Env}
    (hGcd : Γ.Has "bi_gcd" biGcdSpec) (hDiv : Γ.Has "bi_divmod" biDivModSpec)
    {pool out num1 den1 : Val i64} {st st1 : PoolState} {zn zd n' d' : Int} (hzd : zd ≠ 0)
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
    (hOk : ∀ (hzd' : zd ≠ 0) st' m', st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 6 * max (biLimbs zn) (biLimbs zd) + 6 →
      (BiPool.At pool st' ⋆ BigRat.At st' out (BigRat.mkNorm zn zd hzd') ⋆ R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X (br_norm_reduce_sub pool out num1 den1) m1 := by
  dsimp only [br_norm_reduce_sub]
  obtain ⟨ml, hmlDef⟩ : ∃ m, m = max (biLimbs zn) (biLimbs zd) := ⟨_, rfl⟩
  rw [← hmlDef] at hmLim hfree hscr hlen1 hOk
  have hnn : biLimbs n' ≤ ml := by rw [hn'Lim, hmlDef]; exact Nat.le_max_left _ _
  have hdn : biLimbs d' ≤ ml := by rw [hd'Lim, hmlDef]; exact Nat.le_max_right _ _
  have hmaxEq : max (biLimbs n') (biLimbs d') = ml := by rw [hn'Lim, hd'Lim, hmlDef]
  have hgLim : biLimbs (Nat.gcd n'.natAbs d'.natAbs : Int) ≤ ml := by
    have := biLimbs_gcd_le n' d'; rwa [hmaxEq] at this
  have hf1 : 4 * ml + 4 ≤ st.limbs.length - st1.len :=
    lin_free (a := 2) (c := 2) (b := 4) (d := 4) hlen1 hfree
  refine wp_call_nz hGcd ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, n', d', BigRat.Slot out ⋆ R, hwf1, hdn1, hdd1,
    Nat.le_trans hnn hmLim, Nat.le_trans hdn hmLim,
    by unfold PoolState.freeLimbs; rw [hExt1.2.2.1, hmaxEq]
       exact Nat.le_trans (lin1_le (d_true rfl) (d_true rfl)) hf1,
    by rw [hExt1.2.2.2.1, hmaxEq]
       exact Nat.le_trans (Nat.le_add_right _ 1)
         (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right ml (d_true rfl)) 1) hscr),
    by fperm hm1,
    fun g st2 m2 hwf2 hExt12 hlen2 hgNe hgDen hm2 => ⟨hgNe, ?_⟩⟩
  rw [hmaxEq] at hlen2
  have hlen02 : st2.len ≤ st.len + 3 * ml + 3 :=
    lin_chain hlen1 (Nat.one_mul ml ▸ hlen2)
  have hf2 : 3 * ml + 3 ≤ st.limbs.length - st2.len :=
    lin_free (a := 3) (c := 3) (b := 3) (d := 3) hlen02 hfree
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have hdn2 := BigInt.Denotes.mono hExt12 hdn1
  have hdd2 := BigInt.Denotes.mono hExt12 hdd1
  let gNat := Nat.gcd n'.natAbs d'.natAbs
  have hgNe0 : (gNat : Int) ≠ 0 := Int.ofNat_ne_zero.mpr <| Nat.ne_of_gt <|
    Nat.gcd_pos_of_pos_right n'.natAbs (Int.natAbs_pos.mpr (Int.ne_of_gt hd'Pos))
  sym =>
    fsteps_nogrp
    · tactic =>
        have hgEq1 : gNat = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hgDen).mp hc)
        have hd'AbsPos : 0 < d'.natAbs := Int.natAbs_pos.mpr (Int.ne_of_gt hd'Pos)
        have hmkG1 : BigRat.mkNorm zn zd hzd = ⟨n', d'.natAbs, hd'AbsPos, hgEq1⟩ := by
          rw [← hmkEq]; exact BigRat.mkNorm_pos_gcd_one hd'Pos hgEq1
        have hdd2' : BigInt.Denotes st2 den1 (d'.natAbs : Int) := by
          rwa [Int.natAbs_of_nonneg (Int.le_of_lt hd'Pos)]
        refine wp_store_br_ret (q := ⟨n', d'.natAbs, hd'AbsPos, hgEq1⟩) hdn2 hdd2'
          (by fperm hm2) fun m3 hm3 => ?_
        rw [← hmkG1] at hm3
        exact hOk hzd st2 m3 hwf2 hExt02 (lin_bound_up hlen02 (d_true rfl) (d_true rfl))
          (by fperm hm3)
    · tactic =>
        refine wp_bi_div_null_nz hDiv hwf2 hdn2 hgDen hgNe0
          (Nat.le_trans hnn hmLim) (Nat.le_trans hgLim hmLim)
          (by
            unfold PoolState.freeLimbs; rw [hExt02.2.2.1]
            exact xy_add_le hnn hgLim (d_true rfl) (d_true rfl) hf2)
          (by rw [hExt02.2.2.2.1]; exact scr_div_le hnn hgLim hscr) hm2
          fun nq st3 m3 hwf3 hExt23 hlen3 hnqDen hm3 => ?_
        have hlen03 : st3.len ≤ st.len + 4 * ml + 4 := lin_chain hlen02 (lin_step_1 hnn hlen3)
        have hf3 : 2 * ml + 2 ≤ st.limbs.length - st3.len :=
          lin_free (a := 4) (c := 4) (b := 2) (d := 2) hlen03 hfree
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        refine wp_bi_div_null_nz hDiv hwf3
          (BigInt.Denotes.mono hExt23 hdd2) (BigInt.Denotes.mono hExt23 hgDen) hgNe0
          (Nat.le_trans hdn hmLim) (Nat.le_trans hgLim hmLim)
          (by
            unfold PoolState.freeLimbs; rw [hExt03.2.2.1]
            exact xy_add_le hdn hgLim (Nat.le_refl 2) (Nat.le_refl 2) hf3)
          (by rw [hExt03.2.2.2.1]; exact scr_div_le hdn hgLim hscr) hm3
          fun dq st4 m4 hwf4 hExt34 hlen4 hdqDen hm4 => ?_
        have hlen04 : st4.len ≤ st.len + 5 * ml + 5 := lin_chain hlen03 (lin_step_1 hdn hlen4)
        have ⟨hnumDiv, hdenDiv⟩ := BigRat.mkNorm_pos_div (n := n') hd'Pos
        rw [hmkEq] at hnumDiv hdenDiv
        refine wp_store_br_ret (q := BigRat.mkNorm zn zd hzd)
          (hnumDiv ▸ BigInt.Denotes.mono hExt34 hnqDen) (hdenDiv ▸ hdqDen) (by
            fperm hm4) fun m5 hm5 =>
          hOk hzd st4 m5 hwf4 (PoolState.Extends.trans hExt03 hExt34)
            (lin_bound_up hlen04 (d_true rfl) (d_true rfl)) (by fperm hm5)

public section

theorem br_normalize_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec) (hNeg : Γ.Has "bi_neg" biNegSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdSpec) (hDiv : Γ.Has "bi_divmod" biDivModSpec) :
    ∀ xs m Q X, brNormalizeSpec xs m Q X → Func.wp Γ br_normalize.body xs m Q X := by
  rintro ⟨pool, out, num, den, ⟨⟩⟩ m Q X
    ⟨st, zn, zd, R, hwf, hdn, hdd, hmLim, hfree, hscr, hm, hZero, hOk⟩
  let ml := max (biLimbs zn) (biLimbs zd)
  have hfree' : 6 * ml + 6 ≤ st.limbs.length - st.len := hfree
  dsimp only [Func.wp, br_normalize, br_normalize_body]
  sym =>
    fsteps_nogrp
    · tactic => exact hZero ((BigInt.Denotes.eq_one_iff hdd).mp hc)
    · tactic =>
        have hzd : zd ≠ 0 := fun h =>
          (by assumption : den ≠ 1#64) ((BigInt.Denotes.eq_one_iff hdd).mpr h)
        have hmk0 : BigRat.mkNorm zn zd hzd = BigRat.zero := by
          rw [(BigInt.Denotes.eq_one_iff hdn).mp hc]; exact BigRat.mkNorm_zero hzd
        refine wp_store_br_ret (q := BigRat.zero) (BigInt.Denotes.zero st) (BigInt.Denotes.one st)
          (by fperm hm) fun m1 hm1 => ?_
        rw [← hmk0] at hm1
        exact hOk hzd st m1 hwf (PoolState.Extends.refl st) (le_add_add_r _ _ _) (by fperm hm1)
    · tactic =>
        have hzd : zd ≠ 0 := fun h =>
          (by assumption : den ≠ 1#64) ((BigInt.Denotes.eq_one_iff hdd).mpr h)
        let n' : Int := if zd < 0 then -zn else zn
        let d' : Int := (zd.natAbs : Int)
        have hd'Pos : 0 < d' := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hzd)
        have hn'Lim : biLimbs n' = biLimbs zn := by
          by_cases h : zd < 0 <;> simp only [n', h, ↓reduceIte]
          exact biLimbs_neg zn
        have hd'Lim : biLimbs d' = biLimbs zd := by simp only [d', biLimbs, Int.natAbs_natCast]
        have hmkEq : BigRat.mkNorm n' d' (Int.ne_of_gt hd'Pos) = BigRat.mkNorm zn zd hzd := by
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
          dsimp only [Blocks.get_here] at hdn1 hdd1 ⊢
          sym =>
            fsteps_nogrp
            · tactic =>
                have hd'1 : d' = 1 := (BigInt.Denotes.eq_three_iff hdd1).mp hc
                have hmk1 : BigRat.mkNorm zn zd hzd = BigRat.ofInt n' := by
                  rw [← hmkEq]
                  have h1 : BigRat.mkNorm n' d' (Int.ne_of_gt hd'Pos) =
                      BigRat.mkNorm n' 1 Int.one_ne_zero := by simp only [hd'1]
                  rw [h1]; exact BigRat.mkNorm_den_one n'
                refine wp_store_br_ret (q := BigRat.ofInt n') hdn1 (BigInt.Denotes.one st1)
                  (by fperm hm1) fun m2 hm2 => ?_
                rw [← hmk1] at hm2
                exact hOk hzd st1 m2 hwf1 hExt1
                  (lin_bound_up hlen1 (d_true rfl) (d_true rfl)) (by fperm hm2)
            · tactic =>
                exact br_norm_reduce_wp hGcd hDiv hzd hwf1 hExt1 hlen1 hd'Pos hn'Lim hd'Lim
                  hmkEq hmLim hfree' hscr hdn1 hdd1 hm1 hOk
        · intro J hJ
          refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨st, zd, BigRat.Slot out ⋆ R, hwf, hdd, by fperm hm, ?_⟩
          by_cases hneg : zd < 0
          · simp only [hneg, ↓reduceIte]
            sym =>
              fsteps_nogrp
              tactic =>
                have hznL : biLimbs zn ≤ ml := Nat.le_max_left _ _
                have hzdL : biLimbs zd ≤ ml := Nat.le_max_right _ _
                refine wp_call_nz hNeg ?_; dsimp only [vals, Arg.val]
                refine ⟨st, zn, BigRat.Slot out ⋆ R, hwf, hdn,
                  x_add_le hznL (d_true rfl) (d_true rfl) hfree', by fperm hm,
                  fun num1 st1 m1 hwf1 hExt1 hlen1 hnum1Ne hdn1 hm1 => ⟨hnum1Ne, ?_⟩⟩
                have hlen1' : st1.len ≤ st.len + 1 * ml + 1 := lin_step_1 hznL hlen1
                have hf1 : 5 * ml + 5 ≤ st.limbs.length - st1.len :=
                  lin_free (a := 1) (c := 1) (b := 5) (d := 5) hlen1' hfree'
                refine wp_call_nz hNeg ?_; dsimp only [vals, Arg.val]
                refine ⟨st1, zd, BigRat.Slot out ⋆ R, hwf1, BigInt.Denotes.mono hExt1 hdd,
                  by
                    unfold PoolState.freeLimbs; rw [hExt1.2.2.1]
                    exact x_add_le hzdL (d_true rfl) (d_true rfl) hf1,
                  hm1, fun den1 st2 m2 hwf2 hExt12 hlen2 hden1Ne hdd2 hm2 => ⟨hden1Ne, ?_⟩⟩
                have hExt02 := PoolState.Extends.trans hExt1 hExt12
                sym =>
                  fsteps
                  tactic =>
                    refine ⟨st2, hwf2, hExt02, lin_chain hlen1' (lin_step_1 hzdL hlen2),
                      ?_, ?_, by fperm hm2⟩
                    · dsimp only [n']; simp only [hneg, ↓reduceIte]
                      exact BigInt.Denotes.mono hExt12 hdn1
                    · change BigInt.Denotes st2 den1 (zd.natAbs : Int)
                      rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)]; exact hdd2
          · simp only [hneg, ↓reduceIte]
            sym =>
              fsteps
              tactic =>
                refine ⟨st, hwf, PoolState.Extends.refl st, le_add_add_r _ _ _, ?_, ?_, hm⟩
                · dsimp only [n']; simp only [hneg, ↓reduceIte]; exact hdn
                · change BigInt.Denotes st den (zd.natAbs : Int)
                  rw [Int.natAbs_of_nonneg (Int.not_lt.mp hneg)]; exact hdd

/-! ## 3. `br_from_i64_wp` & `br_from_i64_pair_wp` -/

theorem br_from_i64_wp (Γ : Env) (hFrom : Γ.Has "bi_from_i64" biFromI64Spec) :
    ∀ xs m Q X, brFromI64Spec xs m Q X → Func.wp Γ br_from_i64.body xs m Q X := by
  rintro ⟨pool, out, x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hfree, hm, hQ⟩
  dsimp only [Func.wp, br_from_i64, br_from_i64_body]
  refine wp_call_nz hFrom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, BigRat.Slot out ⋆ R, hwf, hfree, by fperm hm,
    fun h st1 m1 hwf1 hExt1 hlen1 hhNe hdh hm1 => ⟨hhNe, ?_⟩⟩
  exact wp_store_br_ret (q := BigRat.ofInt x.toInt) hdh (BigInt.Denotes.one st1) (by fperm hm1)
    fun m2 hm2 => hQ st1 m2 hwf1 hExt1 hlen1 (by fperm hm2)

theorem br_from_i64_pair_wp (Γ : Env)
    (hFrom : Γ.Has "bi_from_i64" biFromI64Spec) (hNorm : Γ.Has "br_normalize" brNormalizeSpec) :
    ∀ xs m Q X, brFromI64PairSpec xs m Q X → Func.wp Γ br_from_i64_pair.body xs m Q X := by
  rintro ⟨pool, out, num, den, ⟨⟩⟩ m Q X ⟨st, R, hwf, hfree, hscr, hm, hZero, hOk⟩
  have hfree' : 16 ≤ st.limbs.length - st.len := hfree
  dsimp only [Func.wp, br_from_i64_pair, br_from_i64_pair_body]
  refine wp_call_nz hFrom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, BigRat.Slot out ⋆ R, hwf, Nat.le_trans (d_true (p := 2 ≤ 16) rfl) hfree',
    by fperm hm, fun hn st1 m1 hwf1 hExt1 hlen1 hnNe hdn hm1 => ⟨hnNe, ?_⟩⟩
  have hf1 : 14 ≤ st.limbs.length - st1.len := step_free (a := 2) (b := 14) hlen1 hfree'
  refine wp_call_nz hFrom ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, BigRat.Slot out ⋆ R, hwf1,
    by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; exact Nat.le_trans (d_true rfl) hf1, hm1,
    fun hd st2 m2 hwf2 hExt12 hlen2 hdNe hdd hm2 => ⟨hdNe, ?_⟩⟩
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have hlen02 : st2.len ≤ st.len + 4 :=
    Nat.le_trans hlen2 (Nat.add_assoc st.len 2 2 ▸ Nat.add_le_add_right hlen1 2)
  have hf2 : 12 ≤ st.limbs.length - st2.len := step_free (a := 4) (b := 12) hlen02 hfree'
  have hm1 : max (biLimbs num.toInt) (biLimbs den.toInt) ≤ 1 :=
    Nat.max_le.mpr ⟨biLimbs_of_toInt num, biLimbs_of_toInt den⟩
  have hm2' : (BiPool.At pool st2 ⋆ BigRat.Slot out ⋆ R) m2 := by fperm hm2
  refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, num.toInt, den.toInt, R, hwf2, BigInt.Denotes.mono hExt12 hdn, hdd,
    Nat.le_trans hm1 (d_true rfl),
    by unfold PoolState.freeLimbs; rw [hExt02.2.2.1]
       exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hm1) 6) hf2,
    by rw [hExt02.2.2.2.1]
       exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hm1) 1) hscr, hm2',
    fun hden0 => ?_, fun hdenNe st3 m3 hwf3 hExt23 hlen3 hm3 => ?_⟩
  · sym => fsteps; tactic =>
      exact hZero hden0 st2 m2 hwf2 hExt02
        (Nat.le_trans hlen02 (Nat.add_le_add_left (d_true rfl) st.len)) hm2'
  · sym => fsteps; tactic =>
      have hlen3' : st3.len ≤ st2.len + 12 := by
        rw [Nat.add_assoc] at hlen3
        exact Nat.le_trans hlen3 (Nat.add_le_add_left
          (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hm1) 6) st2.len)
      exact hOk hdenNe st3 m3 hwf3 (PoolState.Extends.trans hExt02 hExt23)
        (Nat.le_trans hlen3' (Nat.add_assoc st.len 4 12 ▸ Nat.add_le_add_right hlen02 12)) hm3

/-! ## 4. `br_add_wp` & `br_sub_wp` -/

private noncomputable def brAddSubBody (opName : String) (xs : Tup Val [i64, i64, i64, i64]) :
    Expr Val Cont [i64] :=
  .load i64 (Arg.var xs.2.2.1) fun an =>
  .let_ ⟨OpCode.add i64, (Arg.var xs.2.2.1, Arg.imm 8, ())⟩ fun pa =>
  .load i64 (Arg.var pa.1) fun ad =>
  .load i64 (Arg.var xs.2.2.2.1) fun bn =>
  .let_ ⟨OpCode.add i64, (Arg.var xs.2.2.2.1, Arg.imm 8, ())⟩ fun pb =>
  .load i64 (Arg.var pb.1) fun bd =>
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    callNz3 "bi_mul" xs.1 an bd fun p1 =>
    callNz3 "bi_mul" xs.1 bn ad fun p2 =>
    callNz3 opName xs.1 p1.1 p2.1 fun p3 =>
    callNz3 "bi_mul" xs.1 ad bd fun p4 =>
    .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
      (Arg.var xs.1, Arg.var xs.2.1, Arg.var p3.1, Arg.var p4.1, ()) fun r =>
      .ret (Arg.var r.1, ()))
    Blocks.nil) fun Js =>
  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var ad, Arg.imm 3, ())⟩ fun c5 =>
  .jnz (Arg.var c5.1)
    (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var bd, Arg.imm 3, ())⟩ fun c6 =>
      .jnz (Arg.var c6.1)
        (callNz3 opName xs.1 an bn fun s => brStoreRet xs.2.1 (Arg.var s.1) (Arg.imm 3))
        (.jump Js.1 ()))
    (.jump Js.1 ())

private theorem br_addsub_wp (Γ : Env) (opName : String)
    (opInt : Int → Int → Int) (opRat : BigRat → BigRat → BigRat)
    (hOp : Γ.Has (as := [i64, i64, i64]) (bs := [i64]) opName
      (fun (pool, a, b, ()) m (Q : Post [i64]) _ =>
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
      opRat qa qb = BigRat.ofInt (opInt qa.num qb.num))
    (xs : Tup Val [i64, i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hSpec : let (pool, out, a, b, ()) := xs
      ∃ (st : PoolState) (qa qb : BigRat) (R : Mem 64 → Prop),
        let s := max qa.size qb.size
        st.Wf ∧ s ≤ brSizeLimit ∧ 20 * s + 18 ≤ st.freeLimbs ∧ 12 * s + 7 ≤ st.scratch.length ∧
        (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m ∧
        ∀ st' m', st'.Wf → st.Extends st' → st'.len ≤ st.len + 20 * s + 18 →
          (BiPool.At pool st' ⋆ BigRat.At st' out (opRat qa qb) ⋆
            BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (brAddSubBody opName xs) m := by
  rcases xs with ⟨pool, out, a, b, ⟨⟩⟩
  rcases hSpec with ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  obtain ⟨s, hsDef⟩ : ∃ k, k = max qa.size qb.size := ⟨_, rfl⟩
  rw [← hsDef] at hsLim hfree hscr hQ
  have hfree' : 20 * s + 18 ≤ st.limbs.length - st.len := hfree
  obtain ⟨hanL, hadL, hbnL, hbdL⟩ := hsDef ▸ br_size_bounds qa qb
  have hn1L : biLimbs (qa.num * (qb.den : Int)) ≤ 2 * s := hsDef ▸ biLimbs_cross_mul_le qa qb
  have hn2L : biLimbs (qb.num * (qa.den : Int)) ≤ 2 * s := by
    have := biLimbs_cross_mul_le qb qa; rwa [Nat.max_comm, ← hsDef] at this
  have hrnL : biLimbs (opInt (qa.num * (qb.den : Int)) (qb.num * (qa.den : Int))) ≤ 2 * s + 1 :=
    hsDef ▸ hCross qa qb
  have hrdL : biLimbs ((qa.den : Int) * (qb.den : Int)) ≤ 2 * s := hsDef ▸ biLimbs_den_mul_le qa qb
  have hmAB : max (biLimbs qa.num) (biLimbs qb.num) ≤ s := Nat.max_le.mpr ⟨hanL, hbnL⟩
  have hmN12 := Nat.max_le.mpr ⟨hn1L, hn2L⟩
  have hmRND := Nat.max_le.mpr ⟨hrnL, Nat.le_succ_of_le hrdL⟩
  dsimp only [brAddSubBody]
  refine br_binop_load_wp (st := st) (a := a) (b := b) (qa := qa) (qb := qb)
    (P := BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) (by fperm hm)
    fun an ad bn bd hdan hdad hdbn hdbd => ?_
  refine wp_join_group (ts := []) (fun _ m' => m' = m) ?_ ?_
  · rintro _ _ _ rfl; dsimp only [Blocks.get_here]
    let R0 := BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R
    refine wp_bi_mul_nz hMul hwf hdan hdbd
      (le_opLimit_of_le_size hsLim hanL) (le_opLimit_of_le_size hsLim hbdL)
      (xy_add_le hanL hbdL (d_true rfl) (d_true rfl) hfree')
      (mul2_xy_le hanL hbdL (d_true rfl) hscr) (R := R0) (by dsimp only [R0]; fperm hm)
      fun n1 st1 m1 hwf1 hExt1 hlen1 hdn1 hm1 => ?_
    have hl1 := lin_step_xy hanL hbdL hlen1
    have hf1 : 18 * s + 17 ≤ st.limbs.length - st1.len :=
      lin_free (a := 2) (c := 1) (b := 18) (d := 17) hl1 hfree'
    refine wp_bi_mul_nz hMul hwf1
      (BigInt.Denotes.mono hExt1 hdbn) (BigInt.Denotes.mono hExt1 hdad)
      (le_opLimit_of_le_size hsLim hbnL) (le_opLimit_of_le_size hsLim hadL)
      (by
        unfold PoolState.freeLimbs; rw [hExt1.2.2.1]
        exact xy_add_le hbnL hadL (d_true rfl) (d_true rfl) hf1)
      (by rw [hExt1.2.2.2.1]; exact mul2_xy_le hbnL hadL (d_true rfl) hscr) hm1
      fun n2 st2 m2 hwf2 hExt12 hlen2 hdn2 hm2 => ?_
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    have hl2 := lin_chain hl1 (lin_step_xy hbnL hadL hlen2)
    have hf2 : 16 * s + 16 ≤ st.limbs.length - st2.len :=
      lin_free (a := 4) (c := 2) (b := 16) (d := 16) hl2 hfree'
    refine wp_call_nz hOp ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, qa.num * (qb.den : Int), qb.num * (qa.den : Int), R0, hwf2,
      BigInt.Denotes.mono hExt12 hdn1, hdn2,
      le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hn1L),
      le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hn2L),
      by unfold PoolState.freeLimbs; rw [hExt02.2.2.1]
         exact Nat.le_trans (Nat.add_le_add_right hmN12 2) (Nat.le_trans (lin_le (d_true rfl)
           (d_true rfl)) hf2),
      by rw [hExt02.2.2.2.1]
         have h6s : biLimbs (qa.num * ↑qb.den) + biLimbs (qb.num * ↑qa.den) +
             max (biLimbs (qa.num * ↑qb.den)) (biLimbs (qb.num * ↑qa.den)) + 1 ≤ 6 * s + 1 := by
           rw [show (6 : Nat) * s = 2 * s + 2 * s + 2 * s by rw [← Nat.add_mul, ← Nat.add_mul]]
           exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hn1L hn2L) hmN12) 1
         exact Nat.le_trans h6s (Nat.le_trans (lin_le (d_true rfl) (d_true rfl)) hscr),
      hm2, fun rn st3 m3 hwf3 hExt23 hlen3 hrnNe hdrn hm3 => ⟨hrnNe, ?_⟩⟩
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    have hl3 := lin_chain hl2 (lin_step_k hmN12 hlen3)
    have hf3 : 14 * s + 14 ≤ st.limbs.length - st3.len :=
      lin_free (a := 6) (c := 4) (b := 14) (d := 14) hl3 hfree'
    refine wp_bi_mul_nz hMul hwf3
      (BigInt.Denotes.mono hExt03 hdad) (BigInt.Denotes.mono hExt03 hdbd)
      (le_opLimit_of_le_size hsLim hadL) (le_opLimit_of_le_size hsLim hbdL)
      (by
        unfold PoolState.freeLimbs; rw [hExt03.2.2.1]
        exact xy_add_le hadL hbdL (d_true rfl) (d_true rfl) hf3)
      (by rw [hExt03.2.2.2.1]; exact mul2_xy_le hadL hbdL (d_true rfl) hscr) hm3
      fun rd st4 m4 hwf4 hExt34 hlen4 hdrd hm4 => ?_
    have hExt04 := PoolState.Extends.trans hExt03 hExt34
    have hl4 := lin_chain hl3 (lin_step_xy hadL hbdL hlen4)
    have hf4 : 12 * s + 13 ≤ st.limbs.length - st4.len :=
      lin_free (a := 8) (c := 5) (b := 12) (d := 13) hl4 hfree'
    have h6mr : 6 * max (biLimbs (opInt (qa.num * ↑qb.den) (qb.num * ↑qa.den)))
        (biLimbs (↑qa.den * ↑qb.den)) ≤ 12 * s + 6 := by
      have := Nat.mul_le_mul_left 6 hmRND; rwa [Nat.mul_add, ← Nat.mul_assoc] at this
    have hrdNe0 : (qa.den : Int) * (qb.den : Int) ≠ 0 := by
      rw [← Int.natCast_mul];
      exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos qa.den_pos qb.den_pos))
    refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, opInt (qa.num * (qb.den : Int)) (qb.num * (qa.den : Int)),
      (qa.den : Int) * (qb.den : Int), BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R,
      hwf4, BigInt.Denotes.mono hExt34 hdrn, hdrd,
      Nat.max_le.mpr ⟨le_opLimit_of_size_mul hsLim hrnL,
        le_opLimit_of_size_mul hsLim (Nat.le_succ_of_le hrdL)⟩,
      by unfold PoolState.freeLimbs; rw [hExt04.2.2.1]
         have h12 := Nat.add_le_add_right h6mr 6; rw [Nat.add_assoc] at h12
         exact Nat.le_trans h12 (Nat.le_trans (lin_le (Nat.le_refl 12) (d_true rfl)) hf4),
      by
        rw [hExt04.2.2.2.1]; have h7 := Nat.add_le_add_right h6mr 1
        rw [Nat.add_assoc] at h7; exact Nat.le_trans h7 hscr,
      by dsimp only [R0] at hm4; fperm hm4,
      fun h0 => absurd h0 hrdNe0, fun hdenNe st5 m5 hwf5 hExt45 hlen5 hm5 => ?_⟩
    have hExt05 := PoolState.Extends.trans hExt04 hExt45
    have hlen5a : st5.len ≤ st4.len + 12 * s + 12 := by
      have h := Nat.le_trans hlen5 (Nat.add_le_add_right (Nat.add_le_add_left h6mr st4.len) 6)
      rwa [← Nat.add_assoc st4.len (12 * s) 6, Nat.add_assoc (st4.len + 12 * s) 6 6] at h
    rw [hNormEq qa qb hdenNe] at hm5
    sym =>
      fsteps
      tactic =>
        exact hQ st5 m5 hwf5 hExt05 (lin_bound_up (lin_chain hl4 hlen5a) (Nat.le_refl 20)
          (d_true rfl))
          (by sep_frame hm5 using [brMono hExt05, brMono hExt05])
  · intro J hJ
    refine br_den1_fast_wp (lenBound := 20 * s + 18) hOp hdad hdbd (fun h1 h2 => hDen1 h1 h2)
      (fun _ _ => ⟨st, qa.num, qb.num, BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R,
        hwf, hdan, hdbn, le_opLimit_of_le_size hsLim hanL, le_opLimit_of_le_size hsLim hbnL,
        x_add_le hmAB (d_true rfl) (d_true rfl) hfree',
        by have h3s : biLimbs qa.num + biLimbs qb.num +
               max (biLimbs qa.num) (biLimbs qb.num) + 1 ≤ 3 * s + 1 := by
             rw [Nat.succ_mul 2, Nat.two_mul]
             exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hanL hbnL) hmAB) 1
           exact Nat.le_trans h3s (Nat.le_trans (lin_le (d_true rfl) (d_true rfl)) hscr),
        by fperm hm, fun res st1 m1 hwf1 hExt1 hlen1 hresNe hdres hm1 =>
          ⟨hresNe, st1, hwf1, hExt1,
           by
             rw [← Nat.add_assoc]
             exact lin_bound_up (lin_step_1 hmAB hlen1) (d_true rfl) (d_true rfl),
           hdres, by fperm hm1⟩⟩) (hJ () m rfl) hQ

theorem br_add_wp (Γ : Env)
    (hAdd : Γ.Has "bi_add" biAddSpec) (hMul : Γ.Has "bi_mul" biMulSpec)
    (hNorm : Γ.Has "br_normalize" brNormalizeSpec) :
    ∀ xs m Q X, brAddSpec xs m Q X → Func.wp Γ br_add.body xs m Q X :=
  fun xs m Q X h => by
    unfold brAddSpec at h; dsimp only [Func.wp, br_add, br_add_body]
    exact br_addsub_wp Γ "bi_add" HAdd.hAdd BigRat.add (fun _ _ _ _ h1 => hAdd _ _ _ _ h1)
      hMul hNorm biLimbs_cross_add_le
      (fun _ _ _ => by unfold BigRat.add; simp only [Int.natCast_mul])
      (fun h1 h2 => BigRat.add_of_den_one h1 h2) xs m Q X h

theorem br_sub_wp (Γ : Env)
    (hSub : Γ.Has "bi_sub" biSubSpec) (hMul : Γ.Has "bi_mul" biMulSpec)
    (hNorm : Γ.Has "br_normalize" brNormalizeSpec) :
    ∀ xs m Q X, brSubSpec xs m Q X → Func.wp Γ br_sub.body xs m Q X :=
  fun xs m Q X h => by
    unfold brSubSpec at h; dsimp only [Func.wp, br_sub, br_sub_body]
    exact br_addsub_wp Γ "bi_sub" HSub.hSub BigRat.sub (fun _ _ _ _ h1 => hSub _ _ _ _ h1)
      hMul hNorm biLimbs_cross_sub_le
      (fun _ _ _ => by unfold BigRat.sub; simp only [Int.natCast_mul])
      (fun h1 h2 => BigRat.sub_of_den_one h1 h2) xs m Q X h

/-! ## 5. `br_mul_wp` & `br_div_wp` -/

theorem br_mul_wp (Γ : Env)
    (hMul : Γ.Has "bi_mul" biMulSpec) (hNorm : Γ.Has "br_normalize" brNormalizeSpec) :
    ∀ xs m Q X, brMulSpec xs m Q X → Func.wp Γ br_mul.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  obtain ⟨hanL, hadL, hbnL, hbdL⟩ := br_size_bounds qa qb
  have hrnL := biLimbs_num_mul_le qa qb
  have hrdL := biLimbs_den_mul_le qa qb
  have ⟨hFin0, hM1F, hM1S, hAfterM1⟩ := br_muldiv_bounds hanL hbnL hadL hbdL hrnL hrdL hfree hscr
  dsimp only [Func.wp, br_mul, br_mul_body]
  refine br_binop_load_wp (st := st) (a := a) (b := b) (qa := qa) (qb := qb)
    (P := BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) (by fperm hm)
    fun an ad bn bd hdan hdad hdbn hdbd => ?_
  refine wp_join_group (ts := []) (fun _ m' => m' = m ∧ (qa.num = 0 ∨ qb.num = 0)) ?_ ?_
  · rintro _ _ _ ⟨rfl, hzero⟩; dsimp only [Blocks.get_here]
    have hmul0 : qa.mul qb = BigRat.zero :=
      hzero.elim BigRat.mul_zero_left BigRat.mul_zero_right
    refine wp_store_br_ret (q := BigRat.zero) (BigInt.Denotes.zero st) (BigInt.Denotes.one st)
      (by fperm hm) fun m1 hm1 => ?_
    rw [← hmul0] at hm1
    exact hQ st m1 hwf (PoolState.Extends.refl st) hFin0 (by fperm hm1)
  · intro J0 hJ0
    sym =>
      fsteps_nogrp
      · tactic => exact ⟨rfl, Or.inl ((BigInt.Denotes.eq_one_iff hdan).mp hc)⟩
      · tactic => exact ⟨rfl, Or.inr ((BigInt.Denotes.eq_one_iff hdbn).mp hc)⟩
      · tactic =>
          refine wp_join_group (ts := []) (fun _ m' => m' = m) ?_ ?_
          · rintro _ _ _ rfl; dsimp only [Blocks.get_here]
            have hrdNe0 : (qa.den : Int) * (qb.den : Int) ≠ 0 := by
              rw [← Int.natCast_mul]
              exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos qa.den_pos qb.den_pos))
            exact br_mul2_norm_wp hMul hNorm hwf hsLim hanL hbnL hadL hbdL hrnL hrdL hfree hscr
              hdan hdbn hdad hdbd hrdNe0
              (fun _ => by unfold BigRat.mul; simp only [Int.natCast_mul]) hm hQ
          · intro J1 hJ1
            exact br_den1_fast_wp (lenBound := 16 * max qa.size qb.size + 12)
              hMul hdad hdbd BigRat.mul_of_den_one
              (fun _ _ => ⟨st, qa.num, qb.num,
                BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R,
                hwf, hdan, hdbn, le_opLimit_of_le_size hsLim hanL, le_opLimit_of_le_size hsLim hbnL,
                hM1F, hM1S, by fperm hm, fun res st1 m1 hwf1 hExt1 hlen1 hresNe hdres hm1 =>
                  ⟨hresNe, st1, hwf1, hExt1, (hAfterM1 hlen1).1, hdres, by fperm hm1⟩⟩)
              (hJ1 () m rfl) hQ

theorem br_div_wp (Γ : Env)
    (hMul : Γ.Has "bi_mul" biMulSpec) (hNorm : Γ.Has "br_normalize" brNormalizeSpec) :
    ∀ xs m Q X, brDivSpec xs m Q X → Func.wp Γ br_div.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hZero, hOk⟩
  obtain ⟨hanL, hadL, hbnL, hbdL⟩ := br_size_bounds qa qb
  have hrnL := biLimbs_cross_mul_le qa qb
  have hrdL := biLimbs_den_num_mul_le qa qb
  have ⟨hFin0, _⟩ := br_muldiv_bounds hanL hbdL hadL hbnL hrnL hrdL hfree hscr
  dsimp only [Func.wp, br_div, br_div_body]
  refine br_binop_load_wp (st := st) (a := a) (b := b) (qa := qa) (qb := qb)
    (P := BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) (by fperm hm)
    fun an ad bn bd hdan hdad hdbn hdbd => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact hZero ((BigInt.Denotes.eq_one_iff hdbn).mp hc)
    · tactic =>
        have hqbNe0 : qb.num ≠ 0 := fun h =>
          (by assumption : bn ≠ 1#64) ((BigInt.Denotes.eq_one_iff hdbn).mpr h)
        have hqa0 : qa.num = 0 := (BigInt.Denotes.eq_one_iff hdan).mp hc
        refine wp_store_br_ret (q := BigRat.zero) (BigInt.Denotes.zero st) (BigInt.Denotes.one st)
          (by fperm hm) fun m1 hm1 => ?_
        rw [← BigRat.div_zero_left hqa0 hqbNe0] at hm1
        exact hOk hqbNe0 st m1 hwf (PoolState.Extends.refl st) hFin0 (by fperm hm1)
    · tactic =>
        have hqbNe0 : qb.num ≠ 0 := fun h =>
          (by assumption : bn ≠ 1#64) ((BigInt.Denotes.eq_one_iff hdbn).mpr h)
        have hrdNe0 : (qa.den : Int) * qb.num ≠ 0 :=
          Int.mul_ne_zero (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt qa.den_pos)) hqbNe0
        exact br_mul2_norm_wp hMul hNorm hwf hsLim hanL hbdL hadL hbnL hrnL hrdL hfree hscr
          hdan hdbd hdad hdbn hrdNe0 (fun _ => rfl) hm (hOk hqbNe0)

/-! ## 6. `br_cmp_wp` & `br_floor_wp` -/

theorem br_cmp_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) (hMul : Γ.Has "bi_mul" biMulSpec) :
    ∀ xs m Q X, brCmpSpec xs m Q X → Func.wp Γ br_cmp.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  obtain ⟨s, hsDef⟩ : ∃ k, k = max qa.size qb.size := ⟨_, rfl⟩
  rw [← hsDef] at hsLim hfree hscr hQ
  have hfree' : 4 * s + 2 ≤ st.limbs.length - st.len := hfree
  obtain ⟨hanL, hadL, hbnL, hbdL⟩ := hsDef ▸ br_size_bounds qa qb
  dsimp only [Func.wp, br_cmp, br_cmp_body]
  refine br_binop_load_wp (st := st) (a := a) (b := b) (qa := qa) (qb := qb)
    (P := BiPool.At pool st ⋆ R) (by fperm hm)
    fun an ad bn bd hdan hdad hdbn hdbd => ?_
  sym =>
    fsteps_nogrp
    · tactic =>
        have hdenEq : qa.den = qb.den :=
          Int.ofNat.inj (BigInt.Denotes.eq_unique (hc ▸ hdad) hdbd)
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨st, qa.num, qb.num, BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R,
          hwf, hdan, hdbn, by fperm hm, ?_⟩
        sym =>
          fsteps
          tactic =>
            rw [← BigRat.cmp64_of_den_eq hdenEq]
            exact hQ st m hwf (PoolState.Extends.refl st) (le_add_add_r _ _ _) hm
    · tactic =>
        let R0 := BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R
        refine wp_bi_mul_nz hMul hwf hdan hdbd
          (le_opLimit_of_le_size hsLim hanL) (le_opLimit_of_le_size hsLim hbdL)
          (xy_add_le hanL hbdL (d_true rfl) (d_true rfl) hfree')
          (mul2_xy_le (c := 0) hanL hbdL (Nat.le_refl 4) hscr) (R :=
            R0) (by dsimp only [R0]; fperm hm)
          fun lhs st1 m1 hwf1 hExt1 hlen1 hdlhs hm1 => ?_
        have hl1 := lin_step_xy hanL hbdL hlen1
        have hf1 : 2 * s + 1 ≤ st.limbs.length - st1.len :=
          lin_free (a := 2) (c := 1) (b := 2) (d := 1) hl1 hfree'
        refine wp_bi_mul_nz hMul hwf1
          (BigInt.Denotes.mono hExt1 hdbn) (BigInt.Denotes.mono hExt1 hdad)
          (le_opLimit_of_le_size hsLim hbnL) (le_opLimit_of_le_size hsLim hadL)
          (by
            unfold PoolState.freeLimbs; rw [hExt1.2.2.1]
            exact xy_add_le hbnL hadL (Nat.le_refl 2) (Nat.le_refl 1) hf1)
          (by rw [hExt1.2.2.2.1]; exact mul2_xy_le (c := 0) hbnL hadL (Nat.le_refl 4) hscr) hm1
          fun rhs st2 m2 hwf2 hExt12 hlen2 hdrhs hm2 => ?_
        have hExt02 := PoolState.Extends.trans hExt1 hExt12
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, qa.num * (qb.den : Int), qb.num * (qa.den : Int), R0,
          hwf2, BigInt.Denotes.mono hExt12 hdlhs, hdrhs, hm2, ?_⟩
        sym =>
          fsteps
          tactic =>
            dsimp only [R0] at hm2
            exact hQ st2 m2 hwf2 hExt02 (lin_chain hl1 (lin_step_xy hbnL hadL hlen2))
              (by sep_frame hm2 using [brMono hExt02, brMono hExt02])

theorem br_floor_wp (Γ : Env) (hDiv : Γ.Has "bi_divmod" biDivModSpec) :
    ∀ xs m Q X, brFloorSpec xs m Q X → Func.wp Γ br_floor.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, qa, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  have hanL := biLimbs_num_le_size qa; have hadL := biLimbs_den_le_size qa
  dsimp only [Func.wp, br_floor, br_floor_body]
  refine br_unary_load_wp (st := st) (a := a) (qa := qa)
    (P := BiPool.At pool st ⋆ R) (by fperm hm) fun an ad hdan hdad => ?_
  sym =>
    fsteps_nogrp
    · tactic =>
        have hqa1 : qa.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdad).mp hc)
        rw [← BigRat.floor_of_den_one hqa1] at hdan
        exact hQ an st m hwf (PoolState.Extends.refl st) (le_add_add_r _ _ _)
          (BigInt.Denotes.ne_zero hdan) hdan hm
    · tactic =>
        have hdenNe0 : (qa.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt qa.den_pos)
        have h00 : ((0 : BitVec 64) = 0#64) = True := eq_true rfl
        refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨st, qa.num, (qa.den : Int), 0#64, BigRat.At st a qa ⋆ R, hwf, hdan, hdad,
          le_opLimit_of_le_size hsLim hanL, le_opLimit_of_le_size hsLim hadL,
          xy_add_le hanL hadL (Nat.le_refl 2) (Nat.le_refl 2) hfree,
          scr_div_le hanL hadL hscr,
          by unfold optCell64; simp only [h00, ↓reduceIte, sep_emp]; fperm hm,
          fun h0 => absurd h0 hdenNe0,
          fun _ qh _ st1 m1 hwf1 hExt1 hlen1 hqhNe hqDen _ hm1 => ?_⟩
        simp only [h00, ↓reduceIte] at hlen1
        unfold optCell64 at hm1; simp only [h00, ↓reduceIte, sep_emp] at hm1
        sym =>
          fsteps
          tactic =>
            rw [← Nat.add_assoc] at hlen1
            exact hQ qh st1 m1 hwf1 hExt1
              (lin_bound_up (lin_step_1 hanL hlen1) (d_true rfl) (d_true rfl))
              hqhNe hqDen (by sep_frame hm1 using [brMono hExt1])

end

end LeanQbe.T.Std.BigNum.Proofs
