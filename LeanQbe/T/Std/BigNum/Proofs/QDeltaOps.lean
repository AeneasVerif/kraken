/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
public import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proofs for `QDelta` Infinitesimal Simplex Operations (`Proofs/QDeltaOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for all `5` `QDelta`
functions in `Src/BigRat.lean`:
`qd_add`, `qd_sub`, `qd_cmp`, `qd_mul_rat`, `qd_floor`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open scoped LeanQbe.T.FC

private theorem brMono {st st' : PoolState} (h : st.Extends st') {p : BitVec 64} {q : BigRat} :
    ∀ m, BigRat.At st p q m → BigRat.At st' p q m :=
  fun _ => BigRat.At.mono h

private theorem qdMono {st st' : PoolState} (h : st.Extends st') {p : BitVec 64} {q : QDelta} :
    ∀ m, QDelta.At st p q m → QDelta.At st' p q m :=
  fun _ => QDelta.At.mono h

private theorem br_at_unpack_qd {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.At st p q ⋆ R) m) :
    ∃ hn hd, BigInt.Denotes st hn q.num ∧ BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hunion, hdisj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩
  have h12 := sep_iff.mpr ⟨m1, m2, hunion, hdisj, hm1, hm2⟩
  exact ⟨hn, hd, hdn, hdd, by fperm h12⟩

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem step_free {l0 l1 cap a b : Nat} (h1 : l1 ≤ l0 + a) (hf : a + b ≤ cap - l0) :
    b ≤ cap - l1 :=
  Nat.le_trans (Nat.le_sub_of_add_le (Nat.add_comm a b ▸ hf))
    (Nat.sub_sub cap l0 a ▸ Nat.sub_le_sub_left h1 cap)

private theorem qd_two_call_bounds {k c s sr si cap0 len0 : Nat}
    (hsLim : s ≤ brSizeLimit) (hsr : sr ≤ s) (hsi : si ≤ s)
    (hfree : (2 * k) * s + 2 * c ≤ cap0 - len0) :
    sr ≤ brSizeLimit ∧ k * sr + c ≤ cap0 - len0 ∧
    (∀ {len1}, len1 ≤ len0 + k * sr + c →
      len1 ≤ len0 + (2 * k) * s + 2 * c ∧
      si ≤ brSizeLimit ∧ k * si + c ≤ cap0 - len1 ∧
      ∀ {len2}, len2 ≤ len1 + k * si + c → len2 ≤ len0 + (2 * k) * s + 2 * c) := by
  have hk1 : k * sr ≤ k * s := Nat.mul_le_mul_left k hsr
  have hk2 : k * si ≤ k * s := Nat.mul_le_mul_left k hsi
  have h2k : (2 * k) * s = k * s + k * s := by rw [Nat.two_mul, Nat.add_mul]
  have hsplit : (k * s + c) + (k * s + c) = (k * s + k * s) + 2 * c := by
    rw [Nat.two_mul c, Nat.add_assoc (k * s), ← Nat.add_assoc c, Nat.add_comm c (k * s),
      Nat.add_assoc (k * s), ← Nat.add_assoc]
  rw [h2k] at hfree ⊢
  refine ⟨Nat.le_trans hsr hsLim,
    Nat.le_trans (Nat.add_le_add_right hk1 c) (Nat.le_trans (hsplit ▸ Nat.le_add_right _ _) hfree),
    fun {len1} h1 => ?_⟩
  have h1s : len1 ≤ len0 + (k * s + c) := by
    rw [← Nat.add_assoc]; exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.add_le_add_left hk1 _) c)
  have h1f : len1 ≤ len0 + (k * s + k * s) + 2 * c := by
    rw [Nat.add_assoc];
    exact Nat.le_trans h1s (Nat.add_le_add_left (hsplit ▸ Nat.le_add_right _ _) _)
  refine ⟨h1f, Nat.le_trans hsi hsLim,
    Nat.le_trans (Nat.add_le_add_right hk2 c) (step_free h1s (hsplit.symm ▸ hfree)),
    fun {len2} h2 => ?_⟩
  have h2s : len2 ≤ len1 + (k * s + c) := by
    rw [← Nat.add_assoc]; exact Nat.le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_left hk2 _) c)
  rw [Nat.add_assoc, ← hsplit, ← Nat.add_assoc]
  exact Nat.le_trans h2s (Nat.add_le_add_right h1s _)

private theorem qd_scr_bound {m b sr s scr : Nat} (hsr : sr ≤ s) (h : m * s + b ≤ scr) :
    m * sr + b ≤ scr :=
  Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left m hsr) b) h

private theorem qd_max_rat_inf (qa qb : QDelta) :
    max qa.rat.size qb.rat.size ≤ max qa.size qb.size ∧
    max qa.inf.size qb.inf.size ≤ max qa.size qb.size :=
  ⟨Nat.max_le.mpr ⟨Nat.le_trans (BigRat.size_le_qd_rat qa) (Nat.le_max_left _ _),
    Nat.le_trans (BigRat.size_le_qd_rat qb) (Nat.le_max_right _ _)⟩,
   Nat.max_le.mpr ⟨Nat.le_trans (BigRat.size_le_qd_inf qa) (Nat.le_max_left _ _),
    Nat.le_trans (BigRat.size_le_qd_inf qb) (Nat.le_max_right _ _)⟩⟩

private noncomputable def qdAddSubBody (brFn : String) : Func [i64, i64, i64, i64] [i64] :=
  fun _ _ p =>
    .call brFn (as := [i64, i64, i64, i64]) (bs := [i64])
      (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1, ()) fun p1 =>
    .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var p1.1, Arg.imm 0, ())⟩ fun p2 =>
    .jnz (Arg.var p2.1) (.ret (Arg.imm 0, ()))
      (.let_ ⟨OpCode.add i64, (Arg.var p.2.1, Arg.imm 16, ())⟩ fun p3 =>
       .let_ ⟨OpCode.add i64, (Arg.var p.2.2.1, Arg.imm 16, ())⟩ fun p4 =>
       .let_ ⟨OpCode.add i64, (Arg.var p.2.2.2.1, Arg.imm 16, ())⟩ fun p5 =>
       .call brFn (as := [i64, i64, i64, i64]) (bs := [i64])
         (Arg.var p.1, Arg.var p3.1, Arg.var p4.1, Arg.var p5.1, ()) fun p6 =>
       .ret (Arg.var p6.1, ()))

private theorem qd_addsub_wp (Γ : Env) (brFn : String)
    (opRat : BigRat → BigRat → BigRat) (opQd : QDelta → QDelta → QDelta)
    (hop : ∀ qa qb : QDelta, opQd qa qb = ⟨opRat qa.rat qb.rat, opRat qa.inf qb.inf⟩)
    (brSp : Spec [i64, i64, i64, i64] [i64]) (hBr : Γ.Has brFn brSp)
    (hBrIntro : ∀ {pool out a b : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
      (st : PoolState) (qa qb : BigRat) (R : Mem 64 → Prop),
      let s := max qa.size qb.size
      st.Wf → s ≤ brSizeLimit → 20 * s + 18 ≤ st.freeLimbs → 12 * s + 7 ≤ st.scratch.length →
      (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m →
      (∀ st' m', st'.Wf → st.Extends st' → st'.len ≤ st.len + 20 * s + 18 →
        (BiPool.At pool st' ⋆ BigRat.At st' out (opRat qa qb) ⋆
         BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (1#64, ()) m') →
      brSp (pool, out, a, b, ()) m Q X)
    {pool out a b : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {qa qb : QDelta} {R : Mem 64 → Prop}
    (hwf : st.Wf) (hsLim : max qa.size qb.size ≤ brSizeLimit)
    (hfree : 40 * max qa.size qb.size + 36 ≤ st.freeLimbs)
    (hscr : 12 * max qa.size qb.size + 7 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ QDelta.Slot out ⋆ QDelta.At st a qa ⋆ QDelta.At st b qb ⋆ R) m)
    (hQ : ∀ st' m', st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 40 * max qa.size qb.size + 36 →
      (BiPool.At pool st' ⋆ QDelta.At st' out (opQd qa qb) ⋆
       QDelta.At st' a qa ⋆ QDelta.At st' b qb ⋆ R) m' → Q (1#64, ()) m') :
    Func.wp Γ (qdAddSubBody brFn) (pool, out, a, b, ()) m Q X := by
  have ⟨hsr, hsi⟩ := qd_max_rat_inf qa qb
  have ⟨hb1, hb2, hbRest⟩ := qd_two_call_bounds (k := 20) (c := 18) hsLim hsr hsi hfree
  dsimp only [Func.wp, qdAddSubBody]
  refine wp_call_spec hBr ?_; dsimp only [vals, Arg.val]
  refine hBrIntro st qa.rat qb.rat
    (BigRat.Slot (out + 16#64) ⋆ BigRat.At st (a + 16#64) qa.inf ⋆
     BigRat.At st (b + 16#64) qb.inf ⋆ R)
    hwf hb1 hb2 (qd_scr_bound hsr hscr) (by fperm [QDelta.Slot, QDelta.At] hm) ?_
  intro st1 m1 hwf1 hExt1 hlen1 hm1
  have ⟨_, hi1, hi2, hFin⟩ := hbRest hlen1
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_call_spec hBr ?_; dsimp only [vals, Arg.val]
      rw [show (16 : BitVec 64) = 16#64 from rfl]
      refine hBrIntro st1 qa.inf qb.inf
        (BigRat.At st1 out (opRat qa.rat qb.rat) ⋆ BigRat.At st1 a qa.rat ⋆
         BigRat.At st1 b qb.rat ⋆ R)
        hwf1 hi1 (by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; exact hi2)
        (by rw [hExt1.2.2.2.1]; exact qd_scr_bound hsi hscr)
        (by sep_frame hm1 using [brMono hExt1, brMono hExt1]) ?_
      intro st2 m2 hwf2 hExt12 hlen2 hm2
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      sym =>
        fsteps
        tactic =>
          refine hQ st2 m2 hwf2 hExt02 (hFin hlen2) ?_
          rw [hop]; unfold QDelta.At; dsimp only
          sep_frame hm2 using [brMono hExt12, brMono hExt12, brMono hExt12]

public section

/-! ## 1. `qd_add_wp` & `qd_sub_wp` -/

theorem qd_add_wp (Γ : Env) (hBrAdd : Γ.Has "br_add" brAddSpec) :
    ∀ xs m Q X, qdAddSpec xs m Q X → Func.wp Γ qd_add.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  exact qd_addsub_wp Γ "br_add" BigRat.add QDelta.add (fun _ _ => rfl) brAddSpec hBrAdd
    (fun st' qa' qb' R' h1 h2 h3 h4 h5 h6 => ⟨st', qa', qb', R', h1, h2, h3, h4, h5, h6⟩)
    hwf hsLim hfree hscr hm hQ

theorem qd_sub_wp (Γ : Env) (hBrSub : Γ.Has "br_sub" brSubSpec) :
    ∀ xs m Q X, qdSubSpec xs m Q X → Func.wp Γ qd_sub.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  exact qd_addsub_wp Γ "br_sub" BigRat.sub QDelta.sub (fun _ _ => rfl) brSubSpec hBrSub
    (fun st' qa' qb' R' h1 h2 h3 h4 h5 h6 => ⟨st', qa', qb', R', h1, h2, h3, h4, h5, h6⟩)
    hwf hsLim hfree hscr hm hQ

/-! ## 3. `qd_cmp_wp` -/

theorem qd_cmp_wp (Γ : Env) (hBrCmp : Γ.Has "br_cmp" brCmpSpec) :
    ∀ xs m Q X, qdCmpSpec xs m Q X → Func.wp Γ qd_cmp.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  have ⟨hsr, hsi⟩ := qd_max_rat_inf qa qb
  have ⟨hb1, hb2, hbRest⟩ := qd_two_call_bounds (k := 4) (c := 2) hsLim hsr hsi hfree
  dsimp only [Func.wp, qd_cmp, qd_cmp_body]
  refine wp_call_spec hBrCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qa.rat, qb.rat,
    BigRat.At st (a + 16#64) qa.inf ⋆ BigRat.At st (b + 16#64) qb.inf ⋆ R,
    hwf, hb1, hb2, qd_scr_bound (b := 0) hsr hscr, by fperm [QDelta.At] hm, ?_⟩
  intro st1 m1 hwf1 hExt1 hlen1 hm1
  have ⟨hlen1', hi1, hi2, hFin⟩ := hbRest hlen1
  sym =>
    fsteps_nogrp
    · tactic =>
        rw [← show qa.cmp64 qb = qa.rat.cmp64 qb.rat from ite_eq_left hc]
        refine hQ st1 m1 hwf1 hExt1 hlen1' ?_
        unfold QDelta.At
        sep_frame hm1 using [brMono hExt1, brMono hExt1]
    · tactic =>
        refine wp_call_spec hBrCmp ?_; dsimp only [vals, Arg.val]
        rw [show (16 : BitVec 64) = 16#64 from rfl]
        refine ⟨st1, qa.inf, qb.inf, BigRat.At st1 a qa.rat ⋆ BigRat.At st1 b qb.rat ⋆ R,
          hwf1, hi1, by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; exact hi2,
          by rw [hExt1.2.2.2.1]; exact qd_scr_bound (b := 0) hsi hscr,
          by sep_frame hm1 using [brMono hExt1, brMono hExt1], ?_⟩
        intro st2 m2 hwf2 hExt12 hlen2 hm2
        have hExt02 := PoolState.Extends.trans hExt1 hExt12
        sym =>
          fsteps
          tactic =>
            rw [← show qa.cmp64 qb = qa.inf.cmp64 qb.inf from ite_eq_right fun h => h hc]
            refine hQ st2 m2 hwf2 hExt02 (hFin hlen2) ?_
            unfold QDelta.At
            sep_frame hm2 using [brMono hExt12, brMono hExt12]

/-! ## 4. `qd_mul_rat_wp` -/

theorem qd_mul_rat_wp (Γ : Env) (hBrMul : Γ.Has "br_mul" brMulSpec) :
    ∀ xs m Q X, qdMulRatSpec xs m Q X → Func.wp Γ qd_mul_rat.body xs m Q X := by
  rintro ⟨pool, out, a, k, ⟨⟩⟩ m Q X ⟨st, qa, qk, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  have hsr : max qa.rat.size qk.size ≤ max qa.size qk.size :=
    Nat.max_le.mpr ⟨Nat.le_trans (BigRat.size_le_qd_rat qa) (Nat.le_max_left _ _),
      Nat.le_max_right _ _⟩
  have hsi : max qa.inf.size qk.size ≤ max qa.size qk.size :=
    Nat.max_le.mpr ⟨Nat.le_trans (BigRat.size_le_qd_inf qa) (Nat.le_max_left _ _),
      Nat.le_max_right _ _⟩
  have ⟨hb1, hb2, hbRest⟩ := qd_two_call_bounds (k := 16) (c := 12) hsLim hsr hsi hfree
  dsimp only [Func.wp, qd_mul_rat, qd_mul_rat_body]
  refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qa.rat, qk, BigRat.Slot (out + 16#64) ⋆ BigRat.At st (a + 16#64) qa.inf ⋆ R,
    hwf, hb1, hb2, qd_scr_bound hsr hscr, by fperm [QDelta.Slot, QDelta.At] hm, ?_⟩
  intro st1 m1 hwf1 hExt1 hlen1 hm1
  have ⟨_, hi1, hi2, hFin⟩ := hbRest hlen1
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
      rw [show (16 : BitVec 64) = 16#64 from rfl]
      refine ⟨st1, qa.inf, qk,
        BigRat.At st1 out (qa.rat.mul qk) ⋆ BigRat.At st1 a qa.rat ⋆ R,
        hwf1, hi1, by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; exact hi2,
        by rw [hExt1.2.2.2.1]; exact qd_scr_bound hsi hscr,
        by sep_frame hm1 using [brMono hExt1], ?_⟩
      intro st2 m2 hwf2 hExt12 hlen2 hm2
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      sym =>
        fsteps
        tactic =>
          refine hQ st2 m2 hwf2 hExt02 (hFin hlen2) ?_
          unfold QDelta.At QDelta.mulRat; dsimp only
          sep_frame hm2 using [brMono hExt12, brMono hExt12]

/-! ## 5. `qd_floor_wp` -/

theorem qd_floor_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hSub : Γ.Has "bi_sub" biSubSpec)
    (hBrFloor : Γ.Has "br_floor" brFloorSpec) :
    ∀ xs m Q X, qdFloorSpec xs m Q X → Func.wp Γ qd_floor.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, qa, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  have hsLim' : qa.size ≤ brSizeLimit := hsLim
  have hfree' : 2 * qa.size + 2 ≤ st.limbs.length - st.len := hfree
  have hscr' : 6 * qa.size + 1 ≤ st.scratch.length := hscr
  have hsPos : 1 ≤ qa.size := qa.size_pos
  have hsr : qa.rat.size ≤ qa.size := BigRat.size_le_qd_rat qa
  obtain ⟨an, ad, hdan, hdad, hma⟩ := br_at_unpack_qd
    (R := BiPool.At pool st ⋆ BigRat.At st (a + 16#64) qa.inf ⋆ R) (by fperm [QDelta.At] hm)
  obtain ⟨in_, _, hdin, _, hmai⟩ := br_at_unpack_qd (p := a + 16#64) (q := qa.inf)
    (R := cell64 a an ⋆ cell64 (a + 8#64) ad ⋆ BiPool.At pool st ⋆ R) (by fperm hma)
  have hmSave : Unit → (BiPool.At pool st ⋆ QDelta.At st a qa ⋆ R) m := fun _ => hm
  clear hm hma
  dsimp only [Func.wp, qd_floor, qd_floor_body]
  sym =>
    fsteps_nogrp
    · tactic =>
        have hm := hmSave (); clear hmSave
        have hqa1 : qa.rat.den = 1 :=
          Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdad).mp hc)
        refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st, qa.inf.num, QDelta.At st a qa ⋆ R, hwf, hdin, by fperm hm, ?_⟩
        have hmSave : Unit → (BiPool.At pool st ⋆ QDelta.At st a qa ⋆ R) m := fun _ => hm
        clear hm
        sym =>
          fsteps_nogrp
          · tactic =>
              have hm := hmSave (); clear hmSave
              have hneg : qa.inf.num < 0 := by
                by_cases h : qa.inf.num < 0
                · exact h
                · simp only [h, ↓reduceIte] at hc; exact absurd rfl hc
              have hanL : biLimbs qa.rat.num ≤ qa.size :=
                Nat.le_trans (biLimbs_num_le_size qa.rat) hsr
              have hmaxL : max (biLimbs qa.rat.num) 1 ≤ qa.size := Nat.max_le.mpr ⟨hanL, hsPos⟩
              have hle2s : qa.size ≤ 2 * qa.size :=
                Nat.two_mul qa.size ▸ Nat.le_add_right qa.size qa.size
              refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
              refine ⟨st, qa.rat.num, 1, QDelta.At st a qa ⋆ R, hwf, hdan, BigInt.Denotes.one st,
                Nat.le_trans hanL (Nat.le_trans hsLim' (d_true rfl)),
                by rw [biLimbs_one]; exact d_true rfl,
                by unfold PoolState.freeLimbs; rw [biLimbs_one]
                   exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hmaxL hle2s) 2) hfree',
                by rw [biLimbs_one]
                   have h3s : biLimbs qa.rat.num + 1 + max (biLimbs qa.rat.num) 1 + 1 ≤
                       3 * qa.size + 1 := by
                     rw [Nat.succ_mul 2, Nat.two_mul]
                     exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add hanL hsPos) hmaxL)
                   exact Nat.le_trans h3s (Nat.le_trans (Nat.succ_le_succ
                     (Nat.mul_le_mul_right qa.size (d_true (p := 3 ≤ 6) rfl))) hscr'),
                by fperm hm,
                fun res st1 m1 hwf1 hExt1 hlen1 hresNe hdres hm1 => ?_⟩
              have hfl : qa.floor = qa.rat.num - 1 := by
                unfold QDelta.floor; simp only [hqa1, hneg, ↓reduceIte]
              rw [← hfl] at hdres
              sym =>
                fsteps
                tactic =>
                  exact hQ res st1 m1 hwf1 hExt1
                    (by rw [biLimbs_one] at hlen1
                        exact Nat.le_trans hlen1
                          (Nat.add_le_add_right (Nat.add_le_add_left
                            (Nat.le_trans hmaxL hle2s) _) 2))
                    hresNe hdres (by sep_frame hm1 using [qdMono hExt1])
          · tactic =>
              have hm := hmSave (); clear hmSave
              have hnn : ¬ qa.inf.num < 0 := fun h => by
                simp only [h, ↓reduceIte] at hc; exact absurd hc (d_true rfl)
              have hfl : qa.floor = qa.rat.num := by
                unfold QDelta.floor; simp only [hqa1, hnn, ↓reduceIte]
              rw [← hfl] at hdan
              exact hQ an st m hwf (PoolState.Extends.refl st)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
                (BigInt.Denotes.ne_zero hdan) hdan hm
    · tactic =>
        have hm := hmSave (); clear hmSave
        have hqaNe1 : qa.rat.den ≠ 1 := fun h =>
          hc ((BigInt.Denotes.eq_three_iff hdad).mpr (congrArg Nat.cast h))
        refine wp_call_spec hBrFloor ?_; dsimp only [vals, Arg.val]
        refine ⟨st, qa.rat, BigRat.At st (a + 16#64) qa.inf ⋆ R, hwf,
          Nat.le_trans hsr hsLim',
          Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsr) 2) hfree,
          qd_scr_bound hsr hscr', by fperm [QDelta.At] hm,
          fun res st1 m1 hwf1 hExt1 hlen1 hresNe hdres hm1 => ?_⟩
        have hfl : qa.floor = qa.rat.floor := by
          unfold QDelta.floor; simp only [hqaNe1, ↓reduceIte]
        rw [← hfl] at hdres
        sym =>
          fsteps
          tactic =>
            refine hQ res st1 m1 hwf1 hExt1
              (Nat.le_trans hlen1
                (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsr) _) 2))
              hresNe hdres ?_
            unfold QDelta.At
            sep_frame hm1 using [brMono hExt1]

end

end LeanQbe.T.Std.BigNum.Proofs
