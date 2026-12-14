/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.ConstraintsSolve
public import LeanQbe.T.Examples.BRep.Query.Spec.ConstraintsSolve
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
import LeanQbe.T.Examples.BRep.Query.Proofs.ConstraintsSolveHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.BitVec.Lemmas
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega

/-!
# FrameCalc V2.8 WP Proofs — Exact 2D Geometric Constraint Kernels (Functions 1–5)
  (`BRep/Query/Proofs/ConstraintsSolveGeomWp.lean`)

`Γ`-parametric FrameCalc V2.8 (`set_option framecalc.check true`,
`set_option framecalc.foldPk true`, O(1) `c0_hstraight`, `fperm`, zero `bv_omega`, zero `sep_ac`,
`<= std3`, `0` `sorry`, `100%` `#assert_std3`, `[M4]`-clean) WP proofs for functions `1`–`5` of
`BRep/Query/Src/ConstraintsSolve.lean` against `BRep/Query/Spec/ConstraintsSolve.lean`:
1. `bq_quad_sgn_rat_wp`
2. `bq_solve_line_line_rat_wp`
3. `bq_solve_line_circle_rat_wp`
4. `bq_solve_circle_circle_rat_wp`
5. `bq_eval_line_sgn_quad_rat_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Query.Src.ConstraintsSolve
open LeanQbe.T.Examples.BRep.Query.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Offset, Monotonicity, Slot-Scrubbing, & O(1) Branch Combinators -/

private theorem bv_mul16_1 : (1#64 : BitVec 64) * (16 : BitVec 64) = 16#64 := rfl
private theorem bv_mul16_2 : (2#64 : BitVec 64) * (16 : BitVec 64) = 32#64 := rfl
private theorem bv_mul16_3 : (3#64 : BitVec 64) * (16 : BitVec 64) = 48#64 := rfl
private theorem bv_mul16_4 : (4#64 : BitVec 64) * (16 : BitVec 64) = 64#64 := rfl
private theorem bv_mul16_5 : (5#64 : BitVec 64) * (16 : BitVec 64) = 80#64 := rfl
private theorem bv_mul16_6 : (6#64 : BitVec 64) * (16 : BitVec 64) = 96#64 := rfl
private theorem bv_mul16_7 : (7#64 : BitVec 64) * (16 : BitVec 64) = 112#64 := rfl
private theorem bv_mul16_8 : (8#64 : BitVec 64) * (16 : BitVec 64) = 128#64 := rfl
private theorem bv_mul16_9 : (9#64 : BitVec 64) * (16 : BitVec 64) = 144#64 := rfl
private theorem bv_mul16_10 : (10#64 : BitVec 64) * (16 : BitVec 64) = 160#64 := rfl
private theorem bv_mul16_11 : (11#64 : BitVec 64) * (16 : BitVec 64) = 176#64 := rfl
private theorem bv_mul16_12 : (12#64 : BitVec 64) * (16 : BitVec 64) = 192#64 := rfl
private theorem bv_mul16_13 : (13#64 : BitVec 64) * (16 : BitVec 64) = 208#64 := rfl

private theorem bv_add_ofnat_8 (p : BitVec 64) : p + (8 : BitVec 64) = p + 8#64 := rfl
private theorem bv_add_ofnat_16 (p : BitVec 64) : p + (16 : BitVec 64) = p + 16#64 := rfl
private theorem bv_add_ofnat_24 (p : BitVec 64) : p + (24 : BitVec 64) = p + 24#64 := rfl
private theorem bv_add_ofnat_32 (p : BitVec 64) : p + (32 : BitVec 64) = p + 32#64 := rfl
private theorem bv_add_ofnat_40 (p : BitVec 64) : p + (40 : BitVec 64) = p + 40#64 := rfl
private theorem bv_add_ofnat_48 (p : BitVec 64) : p + (48 : BitVec 64) = p + 48#64 := rfl
private theorem bv_add_ofnat_56 (p : BitVec 64) : p + (56 : BitVec 64) = p + 56#64 := rfl
private theorem bv_add_ofnat_64 (p : BitVec 64) : p + (64 : BitVec 64) = p + 64#64 := rfl
private theorem bv_add_ofnat_72 (p : BitVec 64) : p + (72 : BitVec 64) = p + 72#64 := rfl
private theorem bv_add_ofnat_80 (p : BitVec 64) : p + (80 : BitVec 64) = p + 80#64 := rfl
private theorem bv_add_ofnat_88 (p : BitVec 64) : p + (88 : BitVec 64) = p + 88#64 := rfl
private theorem bv_add_ofnat_104 (p : BitVec 64) : p + (104 : BitVec 64) = p + 104#64 := rfl

private theorem bv_pair_fst (x : BitVec 64) : (x, ()).1 = x := rfl

private theorem bv_add_assoc_const (p a b c : BitVec 64) (h : a + b = c) :
    p + a + b = p + c := by
  rw [BitVec.add_assoc, h]

/-- O(1) head stepper normalizing `c0_hstraight` head `scr + k * 16` and `p + off` addresses. -/
local macro "cs_step" : tactic =>
  `(tactic| (
    c0_hstraight
    repeat (first
      | rw [bv_pair_fst]
      | rw [bv_mul16_1] | rw [bv_mul16_2] | rw [bv_mul16_3] | rw [bv_mul16_4]
      | rw [bv_mul16_5] | rw [bv_mul16_6] | rw [bv_mul16_7] | rw [bv_mul16_8]
      | rw [bv_mul16_9] | rw [bv_mul16_10] | rw [bv_mul16_11] | rw [bv_mul16_12]
      | rw [bv_mul16_13]
      | rw [bv_add_ofnat_8] | rw [bv_add_ofnat_16] | rw [bv_add_ofnat_24] | rw [bv_add_ofnat_32]
      | rw [bv_add_ofnat_40] | rw [bv_add_ofnat_48] | rw [bv_add_ofnat_56] | rw [bv_add_ofnat_64]
      | rw [bv_add_ofnat_72] | rw [bv_add_ofnat_80] | rw [bv_add_ofnat_88]
      | rw [bv_add_ofnat_104])))

/-- O(1) `wp_store` step reducing `Arg.val` cleanly. -/
local macro "cs_store " h:term : tactic =>
  `(tactic| (rw [wp_store]; dsimp only [Arg.val]; refine ⟨$h, ?_⟩))

/-- O(1) `wp_load` step reducing `Arg.val` cleanly. -/
local macro "cs_load " v:term ", " h:term : tactic =>
  `(tactic| (rw [wp_load]; dsimp only [Arg.val]; refine ⟨$v, $h, ?_⟩))

private theorem lineRatAt_mono (p : BitVec 64) (a b c : Rat) :
    CsPoolMono (fun st => LineRatAt st p a b c) := by
  unfold LineRatAt; infer_instance

private theorem circleRatAt_mono (p : BitVec 64) (cx cy r2 : Rat) :
    CsPoolMono (fun st => CircleRatAt st p cx cy r2) := by
  unfold CircleRatAt; infer_instance

private theorem quadPt2RatAt_mono (p : BitVec 64) (pt : QuadPt2Rat) :
    CsPoolMono (fun st => QuadPt2RatAt st p pt) := by
  unfold QuadPt2RatAt; infer_instance

attribute [local instance] lineRatAt_mono circleRatAt_mono quadPt2RatAt_mono

private theorem lineRatAt_to_slots3 {st : PoolState} {p : BitVec 64} {a b c : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (LineRatAt st p a b c ⋆ R) m) :
    (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆ R) m := by
  unfold LineRatAt at hm
  have h1 := CsScrubAt.scrub (p := p) hm
  have h2 := CsScrubAt.scrub (p := p + 16#64) h1
  have h3 := CsScrubAt.scrub (p := p + 32#64) h2
  fperm h3

private theorem bigRat_atRat_copy_seq {st : PoolState} {dst src : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot dst ⋆ BigRat.AtRat st src q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      loadVal m i64 src = some hn ∧
      storeOk m i64 dst ∧
      loadVal (storeMem m i64 dst hn) i64 (src + 8#64) = some hd ∧
      storeOk (storeMem m i64 dst hn) i64 (dst + 8#64) ∧
      (BigRat.AtRat st dst q ⋆ BigRat.AtRat st src q ⋆ R)
        (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd) := by
  obtain ⟨hn, hd, hdn, hdd, hcellsSrc⟩ := bigRat_atRat_unpack
    (by fperm hm : (BigRat.AtRat st src q ⋆ (BigRat.Slot dst ⋆ R)) m)
  obtain ⟨w0, w1, hdst⟩ : ∃ w0 w1,
      (cell64 dst w0 ⋆ cell64 (dst + 8#64) w1 ⋆
       cell64 src hn ⋆ cell64 (src + 8#64) hd ⋆ R) m := by
    have h0 : (BigRat.Slot dst ⋆ (cell64 src hn ⋆ cell64 (src + 8#64) hd ⋆ R)) m := by
      fperm hcellsSrc
    rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd0, ⟨w0, w1, hw⟩, hm2⟩
    exact ⟨w0, w1, by have h := sep_iff.mpr ⟨m1, m2, hu, hd0, hw, hm2⟩; fperm h⟩
  have hld1 : loadVal m i64 src = some hn :=
    loadVal_cell64 (by fperm hdst : (cell64 src hn ⋆ _) m)
  obtain ⟨hst1, hm1⟩ := store_cell64 hn (by fperm hdst : (cell64 dst w0 ⋆ _) m)
  have hld2 : loadVal (storeMem m i64 dst hn) i64 (src + 8#64) = some hd :=
    loadVal_cell64 (by fperm hm1 : (cell64 (src + 8#64) hd ⋆ _) _)
  obtain ⟨hst2, hm2⟩ := store_cell64 hd (by fperm hm1 : (cell64 (dst + 8#64) w1 ⋆ _) _)
  have hpack1 := bigRat_atRat_pack (st := st) (q := q) hdn hdd
    (by fperm hm2 : ((cell64 dst hn ⋆ cell64 (dst + 8#64) hd) ⋆ _) _)
  have hpack2 := bigRat_atRat_pack (st := st) (q := q) hdn hdd
    (by fperm hpack1 : ((cell64 src hn ⋆ cell64 (src + 8#64) hd) ⋆ _) _)
  exact ⟨hn, hd, hld1, hst1, hld2, hst2, by fperm hpack2⟩

private theorem ratSgn_of_eq_zero {q : Rat} (h : q = 0) : ratSgn q = 0 := by
  subst h; decide

private theorem ratSgn_of_lt_zero {q : Rat} (h : q < 0) : ratSgn q = -1 := by
  unfold ratSgn; simp [h]

private theorem ratSgn_of_pos {q : Rat} (h : 0 < q) : ratSgn q = 1 := by
  have hnl : ¬ q < 0 := by grind
  unfold ratSgn; simp [hnl, h]

private theorem bv64_ofInt_ratSgn_cases (q : Rat) :
    (q = 0 → BitVec.ofInt 64 (ratSgn q) = 0#64) ∧
    (q < 0 → BitVec.ofInt 64 (ratSgn q) = BitVec.signExtend 64 (-1#32)) ∧
    (0 < q → BitVec.ofInt 64 (ratSgn q) = BitVec.signExtend 64 1#32) := by
  refine ⟨fun h => by rw [ratSgn_of_eq_zero h]; rfl,
          fun h => by rw [ratSgn_of_lt_zero h]; decide,
          fun h => by rw [ratSgn_of_pos h]; decide⟩

private theorem bv64_ofInt_eq_iff_ratSgn (a b : Rat) :
    (BitVec.ofInt 64 (ratSgn a) = BitVec.ofInt 64 (ratSgn b)) ↔ ratSgn a = ratSgn b := by
  have hcases : ∀ x : Rat, ratSgn x = -1 ∨ ratSgn x = 0 ∨ ratSgn x = 1 := fun x => by
    unfold ratSgn; split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  rcases hcases a with ha | ha | ha <;> rcases hcases b with hb | hb | hb <;>
    rw [ha, hb] <;> decide

private theorem bv64_ofInt_ratSgn_eq_zero_iff (a : Rat) :
    (BitVec.ofInt 64 (ratSgn a) = 0#64) ↔ ratSgn a = 0 := by
  have h := bv64_ofInt_eq_iff_ratSgn a 0
  have h0 : ratSgn 0 = 0 := by decide
  rw [h0] at h; exact h

/-- O(1) combinator: load `p->num`, call `bi_is_neg(pool, ld)`, test `!= 0`, branch on `q < 0`. -/
private theorem wp_load_is_neg_rat_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool p : BitVec 64} {st : PoolState} {q : Rat} {R : Mem 64 → Prop}
    {tExpr fExpr : Expr Val Cont rs} {m : Mem 64}
    (hNeg : Γ.Has "bi_is_neg" biIsNegSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st p q ⋆ R) m)
    (hLt : q < 0 → wp Γ Q X tExpr m)
    (hGe : 0 ≤ q → wp Γ Q X fExpr m) :
    wp Γ Q X
      (.load i64 (Arg.var p) fun ld =>
        .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg" (Arg.var pool, Arg.var ld, ()) fun p1 =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var p1.1, Arg.imm 0#64, ()) } fun p2 =>
            .jnz (Arg.var p2.1) tExpr fExpr) m := by
  refine wp_load_bi_is_neg_rat hNeg hWf hm ?_
  intro _ r _ _ hr hr1 hr0
  wp_unfold
  constructor
  · intro hne
    exact hLt (hr1.mp (by by_cases hlt : q < 0 <;> simp [hr, hlt] at hne ⊢))
  · intro hze
    exact hGe (hr0.mp (by by_cases hlt : q < 0 <;> simp [hr, hlt] at hze ⊢))

/-- O(1) combinator: load `p->num`, test `== BI_ZERO` (`1#64`), branch on `q = 0`. -/
private theorem wp_load_eq_zero_rat_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {st : PoolState} {q : Rat} {R : Mem 64 → Prop}
    {tExpr fExpr : Expr Val Cont rs} {m : Mem 64}
    (hm : (BigRat.AtRat st p q ⋆ R) m)
    (hEq : q = 0 → wp Γ Q X tExpr m)
    (hNe : q ≠ 0 → wp Γ Q X fExpr m) :
    wp Γ Q X
      (.load i64 (Arg.var p) fun ld =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var ld, Arg.imm 1#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) tExpr fExpr) m := by
  obtain ⟨hn, _, hdn, _, hload, _⟩ := bigRat_atRat_load_words hm
  wp_unfold; refine ⟨hn, hload, ?_⟩
  constructor
  · intro h1; exact hEq ((bigRat_atRat_num_zero_iff hdn).mp h1)
  · intro hne; exact hNe (fun h0 => hne ((bigRat_atRat_num_zero_iff hdn).mpr h0))

/-- O(1) combinator: load `p->num`, test `!= BI_ZERO` (`1#64`), branch on `q ≠ 0`. -/
private theorem wp_load_ne_zero_rat_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {st : PoolState} {q : Rat} {R : Mem 64 → Prop}
    {tExpr fExpr : Expr Val Cont rs} {m : Mem 64}
    (hm : (BigRat.AtRat st p q ⋆ R) m)
    (hNe : q ≠ 0 → wp Γ Q X tExpr m)
    (hEq : q = 0 → wp Γ Q X fExpr m) :
    wp Γ Q X
      (.load i64 (Arg.var p) fun ld =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                args := (Arg.var ld, Arg.imm 1#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) tExpr fExpr) m := by
  obtain ⟨hn, _, hdn, _, hload, _⟩ := bigRat_atRat_load_words hm
  wp_unfold; refine ⟨hn, hload, ?_⟩
  constructor
  · intro hne; exact hNe (fun h0 => hne ((bigRat_atRat_num_zero_iff hdn).mpr h0))
  · intro h1; exact hEq ((bigRat_atRat_num_zero_iff hdn).mp h1)

/-- O(1) combinator: test `a == b` on `i64` values and branch cleanly. -/
private theorem wp_cmp_eq_i64_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a b : BitVec 64} {tExpr fExpr : Expr Val Cont rs} {m : Mem 64}
    (hEq : a = b → wp Γ Q X tExpr m)
    (hNe : a ≠ b → wp Γ Q X fExpr m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var a, Arg.var b, ()) } fun p1 =>
        .jnz (Arg.var p1.1) tExpr fExpr) m := by
  wp_unfold
  exact ⟨hEq, hNe⟩

/-! ## 2. Function 1: `bq_quad_sgn_rat_wp` -/

/-- `Γ`-parametric FrameCalc V2.8 WP proof for `bq_quad_sgn_rat`. -/
public theorem bq_quad_sgn_rat_wp (Γ : Env)
    (hNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec) :
    ∀ xs m Q X, bqQuadSgnRatSpec xs m Q X →
      Func.wp Γ bq_quad_sgn_rat.body xs m Q X := by
  dsimp [bq_quad_sgn_rat]
  rintro ⟨poolPtr, sgnPtr, aPtr, bPtr, dPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, oldSgn, a, b, d, R, hStWf, hm, hQ⟩
  unfold Func.wp bq_quad_sgn_rat_body
  refine wp_load_is_neg_rat_jnz hNeg hStWf
    (by fperm hm : (BiPool.At poolPtr st ⋆ BigRat.AtRat st dPtr d ⋆ _) m) ?_ ?_
  · intro hdNeg
    rw [wp_ret]
    exact (hQ 3#64 oldSgn st m (Or.inr (Or.inr rfl)) hStWf (PoolState.Extends.refl st)
      ⟨fun _ => hdNeg, fun _ => rfl⟩).2 (by decide) hm
  intro hdNN
  have hNotDNeg : ¬ d < 0 := by grind
  cs_step
  refine wp_join_state_pure (α := Unit) (fun _ => (BitVec.ofInt 64 (ratSgn a), ()))
    (fun _ => True) ?_ ?_
  · intro _ _ _
    let saBv : BitVec 64 := BitVec.ofInt 64 (ratSgn a)
    refine wp_join_state0 (α := Unit) (fun _ m' => m = m' ∧ (d = 0 ∨ b = 0)) ?_ ?_
    · intro _ _ m' ⟨hmEq, hdb⟩
      subst hmEq
      rw [Blocks.get_here]
      obtain ⟨hok, hmS⟩ := store_cell64 saBv (by fperm hm : (cell64 sgnPtr oldSgn ⋆ _) m)
      cs_store hok; rw [wp_ret]
      have hqs : quadSgnRat a b d = ratSgn a := by
        unfold quadSgnRat
        have hcond : d ≤ 0 ∨ b = 0 := by
          rcases hdb with rfl | rfl
          · exact Or.inl Rat.le_refl
          · exact Or.inr rfl
        simp [hcond]
      exact (hQ 1#64 saBv st _ (Or.inr (Or.inl rfl)) hStWf (PoolState.Extends.refl st)
        ⟨fun h => absurd h (by decide), fun h => absurd h hNotDNeg⟩).1 rfl
        (by rw [hqs]) (by fperm hmS)
    intro JretSa hJretSa
    refine wp_load_eq_zero_rat_jnz (by fperm hm : (BigRat.AtRat st dPtr d ⋆ _) m)
      (fun hd0 => by rw [wp_jump]; exact hJretSa () m ⟨rfl, Or.inl hd0⟩) ?_
    intro hdNe0
    refine wp_load_eq_zero_rat_jnz (by fperm hm : (BigRat.AtRat st bPtr b ⋆ _) m)
      (fun hb0 => by rw [wp_jump]; exact hJretSa () m ⟨rfl, Or.inr hb0⟩) ?_
    intro hbNe0
    let sb32 : BitVec 32 := if b < 0 then -1#32 else 1#32
    have hsbSext : BitVec.signExtend 64 sb32 = BitVec.ofInt 64 (ratSgn b) := by
      dsimp only [sb32]
      by_cases hblt : b < 0
      · simp only [hblt, ite_true]; exact ((bv64_ofInt_ratSgn_cases b).2.1 hblt).symm
      · simp only [hblt, ite_false]; exact ((bv64_ofInt_ratSgn_cases b).2.2 (by grind)).symm
    refine wp_join_state_pure (α := Unit) (fun _ => (sb32, ())) (fun _ => True) ?_ ?_
    · intro _ _ _
      dsimp only [Blocks.get, vals, Arg.val]
      cs_step
      rw [hsbSext]
      let sbBv : BitVec 64 := BitVec.ofInt 64 (ratSgn b)
      refine wp_join_state0 (α := Unit)
        (fun _ m' => m = m' ∧ (ratSgn a = 0 ∨ ratSgn a = ratSgn b)) ?_ ?_
      · intro _ _ m' ⟨hmEq, hsame⟩
        subst hmEq
        rw [Blocks.get_here]
        obtain ⟨hok, hmS⟩ := store_cell64 sbBv (by fperm hm : (cell64 sgnPtr oldSgn ⋆ _) m)
        cs_store hok; rw [wp_ret]
        have hqs : quadSgnRat a b d = ratSgn b := by
          unfold quadSgnRat
          have hndb : ¬ (d ≤ 0 ∨ b = 0) := by grind
          simp [hndb, hsame]
        exact (hQ 1#64 sbBv st _ (Or.inr (Or.inl rfl)) hStWf (PoolState.Extends.refl st)
          ⟨fun h => absurd h (by decide), fun h => absurd h hNotDNeg⟩).1 rfl
          (by rw [hqs]) (by fperm hmS)
      intro JretSb hJretSb
      cs_step
      rw [wp_jnz]; dsimp only [Arg.val]
      constructor
      · intro hsa0
        rw [wp_jump]
        exact hJretSb () m ⟨rfl, Or.inl ((bv64_ofInt_ratSgn_eq_zero_iff a).mp (beq_iff_eq.mp hsa0))⟩
      intro hsaNe0
      have hraNe0 : ratSgn a ≠ 0 := fun h =>
        (beq_eq_false_iff_ne.mp hsaNe0) ((bv64_ofInt_ratSgn_eq_zero_iff a).mpr h)
      apply wp_cmp_eq_i64_jnz
      · intro hsab
        rw [wp_jump]
        exact hJretSb () m ⟨rfl, Or.inr ((bv64_ofInt_eq_iff_ratSgn a b).mp hsab)⟩
      intro hsaNeb
      have hrab : ratSgn a ≠ ratSgn b := fun h => hsaNeb ((bv64_ofInt_eq_iff_ratSgn a b).mpr h)
      have hOom : ∀ {st' : PoolState} {m' : Mem 64}, st'.Wf → st.Extends st' →
          (BiPool.At poolPtr st' ⋆ cell64 sgnPtr oldSgn ⋆
           BigRat.AtRat st' aPtr a ⋆ BigRat.AtRat st' bPtr b ⋆ BigRat.AtRat st' dPtr d ⋆
           BigRatSlotsAt scrPtr 4 ⋆ R) m' → Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' =>
        (hQ 0#64 oldSgn st' m' (Or.inl rfl) hWf' hExt'
          ⟨fun h => absurd h (by decide), fun h => absurd h hNotDNeg⟩).2 (by decide) hm'
      rw [bigRatSlotsAt_4 scrPtr] at hm
      apply wp_br_mul_atRat_dup a
        (R := fun s => cell64 sgnPtr oldSgn ⋆ BigRat.AtRat s bPtr b ⋆ BigRat.AtRat s dPtr d ⋆
          BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
          BigRat.Slot (scrPtr + 48#64) ⋆ R) hMul hStWf (by fperm hm)
        (fun st1 m1 hWf1 hExt01 hm1 => by
          rw [wp_ret]; exact hOom hWf1 hExt01
            (by rw [bigRatSlotsAt_4 scrPtr]; have hs := csScrub4 scrPtr hm1; fperm hs))
      intro st1 m1 hWf1 hExt01 hm1; cs_step
      apply wp_br_mul_atRat_dup b
        (R := fun s => cell64 sgnPtr oldSgn ⋆ BigRat.AtRat s aPtr a ⋆ BigRat.AtRat s dPtr d ⋆
          BigRat.AtRat s scrPtr (a * a) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
          BigRat.Slot (scrPtr + 48#64) ⋆ R) hMul hWf1 (by fperm hm1)
        (fun st2 m2 hWf2 hExt12 hm2 => by
          rw [wp_ret]; exact hOom hWf2 (PoolState.Extends.trans hExt01 hExt12)
            (by rw [bigRatSlotsAt_4 scrPtr]; have hs := csScrub4 scrPtr hm2; fperm hs))
      intro st2 m2 hWf2 hExt12 hm2
      have hExt02 := PoolState.Extends.trans hExt01 hExt12; cs_step
      apply wp_br_mul_atRat (b * b) d
        (R := fun s => cell64 sgnPtr oldSgn ⋆ BigRat.AtRat s aPtr a ⋆ BigRat.AtRat s bPtr b ⋆
          BigRat.AtRat s scrPtr (a * a) ⋆ BigRat.Slot (scrPtr + 48#64) ⋆ R) hMul hWf2 (by fperm hm2)
        (fun st3 m3 hWf3 hExt23 hm3 => by
          rw [wp_ret]; exact hOom hWf3 (PoolState.Extends.trans hExt02 hExt23)
            (by rw [bigRatSlotsAt_4 scrPtr]; have hs := csScrub4 scrPtr hm3; fperm hs))
      intro st3 m3 hWf3 hExt23 hm3
      have hExt03 := PoolState.Extends.trans hExt02 hExt23; cs_step
      let diff : Rat := a * a - b * b * d
      apply wp_br_sub_atRat (a * a) (b * b * d)
        (R := fun s => cell64 sgnPtr oldSgn ⋆ BigRat.AtRat s aPtr a ⋆ BigRat.AtRat s bPtr b ⋆
          BigRat.AtRat s dPtr d ⋆ BigRat.AtRat s (scrPtr + 16#64) (b * b) ⋆ R)
        hSub hWf3 (by fperm hm3)
        (fun st4 m4 hWf4 hExt34 hm4 => by
          rw [wp_ret]; exact hOom hWf4 (PoolState.Extends.trans hExt03 hExt34)
            (by rw [bigRatSlotsAt_4 scrPtr]; have hs := csScrub4 scrPtr hm4; fperm hs))
      intro st4 m4 hWf4 hExt34 hm4
      have hExt04 := PoolState.Extends.trans hExt03 hExt34
      have hqs_opp : quadSgnRat a b d =
          if diff = 0 then 0 else if diff < 0 then ratSgn b else ratSgn a := by
        unfold quadSgnRat
        have hndb : ¬ (d ≤ 0 ∨ b = 0) := by grind
        have hns : ¬ (ratSgn a = 0 ∨ ratSgn a = ratSgn b) := fun h => h.elim hraNe0 hrab
        simp [hndb, hns, diff]
      refine wp_join_state0 (α := Unit)
        (fun _ m' =>
          (BiPool.At poolPtr st4 ⋆ cell64 sgnPtr (BitVec.ofInt 64 (quadSgnRat a b d)) ⋆
           BigRat.AtRat st4 aPtr a ⋆ BigRat.AtRat st4 bPtr b ⋆ BigRat.AtRat st4 dPtr d ⋆
           BigRatSlotsAt scrPtr 4 ⋆ R) m') ?_ ?_
      · intro _ _ m' hm'
        rw [Blocks.get_here, wp_ret]
        exact (hQ 1#64 (BitVec.ofInt 64 (quadSgnRat a b d)) st4 m' (Or.inr (Or.inl rfl))
          hWf4 hExt04 ⟨fun h => absurd h (by decide), fun h => absurd h hNotDNeg⟩).1 rfl rfl hm'
      intro Jfin hJfin
      cs_step
      refine wp_load_eq_zero_rat_jnz
        (by fperm hm4 : (BigRat.AtRat st4 (scrPtr + 48#64) diff ⋆ _) m4) ?_ ?_
      · intro hd0
        cs_step
        obtain ⟨hok, hmS⟩ := store_cell64 0#64 (by fperm hm4 : (cell64 sgnPtr oldSgn ⋆ _) m4)
        cs_store hok; rw [wp_jump]; apply hJfin ()
        rw [hqs_opp]; simp only [hd0, ite_true]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl]
        rw [bigRatSlotsAt_4 scrPtr]; have hs := csScrub4 scrPtr hmS; fperm hs
      intro hdNe0
      refine wp_join_state0 (α := Unit) (fun _ m' => Jfin () m')
        (fun _ _ m' h => by rw [Blocks.get_here, wp_jump]; exact h) ?_
      intro Jfin2 hJfin2
      cs_step
      refine wp_load_is_neg_rat_jnz hNeg hWf4
        (by fperm hm4 : (BiPool.At poolPtr st4 ⋆ BigRat.AtRat st4 (scrPtr + 48#64) diff ⋆ _) m4)
        ?_ ?_
      · intro hdNeg
        obtain ⟨hok, hmS⟩ := store_cell64 sbBv (by fperm hm4 : (cell64 sgnPtr oldSgn ⋆ _) m4)
        cs_store hok; rw [wp_jump]; apply hJfin2 (); apply hJfin ()
        rw [hqs_opp]; simp only [hdNe0, hdNeg, ite_false, ite_true]
        rw [bigRatSlotsAt_4 scrPtr]; have hs := csScrub4 scrPtr hmS; fperm hs
      intro hdNN'
      have hdNotNeg : ¬ diff < 0 := by grind
      obtain ⟨hok, hmS⟩ := store_cell64 saBv (by fperm hm4 : (cell64 sgnPtr oldSgn ⋆ _) m4)
      cs_store hok; rw [wp_jump]; apply hJfin2 (); apply hJfin ()
      rw [hqs_opp]; simp only [hdNe0, hdNotNeg, ite_false]
      rw [bigRatSlotsAt_4 scrPtr]; have hs := csScrub4 scrPtr hmS; fperm hs
    · intro Jsb hJsb
      refine wp_load_is_neg_rat_jnz hNeg hStWf
        (by fperm hm : (BiPool.At poolPtr st ⋆ BigRat.AtRat st bPtr b ⋆ _) m) ?_ ?_
      · intro hbNeg
        cs_step
        change Jsb (-1#32, ()) m
        have hEq : (-1#32 : BitVec 32) = sb32 := by dsimp only [sb32]; simp [hbNeg]
        rw [hEq]; exact hJsb () trivial
      intro hbNN
      have hbNotNeg : ¬ b < 0 := by grind
      rw [wp_jump]
      change Jsb (1#32, ()) m
      have hEq : (1#32 : BitVec 32) = sb32 := by dsimp only [sb32]; simp [hbNotNeg]
      rw [hEq]; exact hJsb () trivial
  · intro Jsa hJsa
    refine wp_load_ne_zero_rat_jnz (by fperm hm : (BigRat.AtRat st aPtr a ⋆ _) m) ?_ ?_
    · intro haNe0
      let sa32 : BitVec 32 := if a < 0 then -1#32 else 1#32
      have hsaSext : BitVec.signExtend 64 sa32 = BitVec.ofInt 64 (ratSgn a) := by
        dsimp only [sa32]
        by_cases halt : a < 0
        · simp only [halt, ite_true]; exact ((bv64_ofInt_ratSgn_cases a).2.1 halt).symm
        · simp only [halt, ite_false]; exact ((bv64_ofInt_ratSgn_cases a).2.2 (by grind)).symm
      refine wp_join_state_pure (α := Unit) (fun _ => (sa32, ())) (fun _ => True) ?_ ?_
      · intro _ _ _
        dsimp only [Blocks.get, vals, Arg.val]
        cs_step; rw [hsaSext]; exact hJsa () trivial
      intro Jsa32 hJsa32
      refine wp_load_is_neg_rat_jnz hNeg hStWf
        (by fperm hm : (BiPool.At poolPtr st ⋆ BigRat.AtRat st aPtr a ⋆ _) m) ?_ ?_
      · intro haNeg
        cs_step
        change Jsa32 (-1#32, ()) m
        have hEq : (-1#32 : BitVec 32) = sa32 := by dsimp only [sa32]; simp [haNeg]
        rw [hEq]; exact hJsa32 () trivial
      intro haNN
      have haNotNeg : ¬ a < 0 := by grind
      rw [wp_jump]
      change Jsa32 (1#32, ()) m
      have hEq : (1#32 : BitVec 32) = sa32 := by dsimp only [sa32]; simp [haNotNeg]
      rw [hEq]; exact hJsa32 () trivial
    intro ha0
    rw [wp_jump]
    change Jsa (0#64, ()) m
    have hEq : (0#64 : BitVec 64) = BitVec.ofInt 64 (ratSgn a) := by
      rw [(bv64_ofInt_ratSgn_cases a).1 ha0]
    rw [hEq]; exact hJsa () trivial

/-! ## 3. Function 2: `bq_solve_line_line_rat_wp` -/

/-- `Γ`-parametric FrameCalc V2.8 WP proof for `bq_solve_line_line_rat`. -/
public theorem bq_solve_line_line_rat_wp (Γ : Env)
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec) :
    ∀ xs m Q X, bqSolveLineLineRatSpec xs m Q X →
      Func.wp Γ bq_solve_line_line_rat.body xs m Q X := by
  dsimp [bq_solve_line_line_rat]
  rintro ⟨poolPtr, outPtr, l1Ptr, l2Ptr, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, a1, b1, c1, a2, b2, c2, R, hStWf, hm, hQ⟩
  let det : Rat := a1 * b2 - a2 * b1
  have hOom : ∀ {st' : PoolState} {m' : Mem 64}, st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆ Pt2RatSlot outPtr ⋆
       LineRatAt st' l1Ptr a1 b1 c1 ⋆ LineRatAt st' l2Ptr a2 b2 c2 ⋆
       BigRatSlotsAt scrPtr 4 ⋆ R) m' → Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' =>
    (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt' (fun h => absurd rfl h)).2 (by decide) hm'
  rw [bigRatSlotsAt_4 scrPtr] at hm
  unfold LineRatAt Pt2RatSlot at hm
  unfold Func.wp bq_solve_line_line_rat_body
  cs_step
  apply wp_br_mul_atRat a1 b2
    (R := fun s => BigRat.Slot outPtr ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.AtRat s (l1Ptr + 16#64) b1 ⋆ BigRat.AtRat s (l1Ptr + 32#64) c1 ⋆
      BigRat.AtRat s l2Ptr a2 ⋆ BigRat.AtRat s (l2Ptr + 32#64) c2 ⋆
      BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
      BigRat.Slot (scrPtr + 48#64) ⋆ R) hMul hStWf (by fperm hm)
    (fun st1 m1 hWf1 hExt01 hm1 => by
      rw [wp_ret]; exact hOom hWf1 hExt01 (by
        rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
        have hs := csScrub4 scrPtr hm1; fperm hs))
  intro st1 m1 hWf1 hExt01 hm1; cs_step
  apply wp_br_mul_atRat a2 b1
    (R := fun s => BigRat.Slot outPtr ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.AtRat s l1Ptr a1 ⋆ BigRat.AtRat s (l1Ptr + 32#64) c1 ⋆
      BigRat.AtRat s (l2Ptr + 16#64) b2 ⋆ BigRat.AtRat s (l2Ptr + 32#64) c2 ⋆
      BigRat.AtRat s scrPtr (a1 * b2) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
      BigRat.Slot (scrPtr + 48#64) ⋆ R) hMul hWf1 (by fperm hm1)
    (fun st2 m2 hWf2 hExt12 hm2 => by
      rw [wp_ret]; exact hOom hWf2 (PoolState.Extends.trans hExt01 hExt12) (by
        rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
        have hs := csScrub4 scrPtr hm2; fperm hs))
  intro st2 m2 hWf2 hExt12 hm2
  have hExt02 := PoolState.Extends.trans hExt01 hExt12; cs_step
  apply wp_br_sub_atRat (a1 * b2) (a2 * b1)
    (R := fun s => BigRat.Slot outPtr ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.AtRat s l1Ptr a1 ⋆ BigRat.AtRat s (l1Ptr + 16#64) b1 ⋆
      BigRat.AtRat s (l1Ptr + 32#64) c1 ⋆ BigRat.AtRat s l2Ptr a2 ⋆
      BigRat.AtRat s (l2Ptr + 16#64) b2 ⋆ BigRat.AtRat s (l2Ptr + 32#64) c2 ⋆
      BigRat.Slot (scrPtr + 48#64) ⋆ R) hSub hWf2 (by fperm hm2)
    (fun st3 m3 hWf3 hExt23 hm3 => by
      rw [wp_ret]; exact hOom hWf3 (PoolState.Extends.trans hExt02 hExt23) (by
        rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
        have hs := csScrub4 scrPtr hm3; fperm hs))
  intro st3 m3 hWf3 hExt23 hm3
  have hExt03 := PoolState.Extends.trans hExt02 hExt23; cs_step
  refine wp_load_eq_zero_rat_jnz
    (by fperm hm3 : (BigRat.AtRat st3 (scrPtr + 32#64) det ⋆ _) m3) ?_ ?_
  · intro hdet0
    rw [wp_ret]
    have hnone : lineLineSolRat a1 b1 c1 a2 b2 c2 = none := by
      unfold lineLineSolRat; simp only [show a1 * b2 - a2 * b1 = 0 from hdet0, ite_true]
    exact (hQ 3#64 st3 m3 (Or.inr (Or.inr rfl)) hWf3 hExt03
      (fun _ => ⟨fun _ => hnone, fun _ => rfl⟩)).2 (by decide) (by
      rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
      have hs := csScrub4 scrPtr hm3; fperm hs)
  intro hdetNe0
  have hm3s := csScrub2 scrPtr hm3; cs_step
  apply wp_br_mul_atRat b1 c2
    (R := fun s => BigRat.Slot outPtr ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.AtRat s l1Ptr a1 ⋆ BigRat.AtRat s (l1Ptr + 32#64) c1 ⋆
      BigRat.AtRat s l2Ptr a2 ⋆ BigRat.AtRat s (l2Ptr + 16#64) b2 ⋆
      BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.AtRat s (scrPtr + 32#64) det ⋆
      BigRat.Slot (scrPtr + 48#64) ⋆ R) hMul hWf3 (by fperm hm3s)
    (fun st4 m4 hWf4 hExt34 hm4 => by
      rw [wp_ret]; exact hOom hWf4 (PoolState.Extends.trans hExt03 hExt34) (by
        rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
        have hs := csScrub4 scrPtr hm4; fperm hs))
  intro st4 m4 hWf4 hExt34 hm4
  have hExt04 := PoolState.Extends.trans hExt03 hExt34; cs_step
  apply wp_br_mul_atRat b2 c1
    (R := fun s => BigRat.Slot outPtr ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.AtRat s l1Ptr a1 ⋆ BigRat.AtRat s (l1Ptr + 16#64) b1 ⋆
      BigRat.AtRat s l2Ptr a2 ⋆ BigRat.AtRat s (l2Ptr + 32#64) c2 ⋆
      BigRat.AtRat s scrPtr (b1 * c2) ⋆ BigRat.AtRat s (scrPtr + 32#64) det ⋆
      BigRat.Slot (scrPtr + 48#64) ⋆ R) hMul hWf4 (by fperm hm4)
    (fun st5 m5 hWf5 hExt45 hm5 => by
      rw [wp_ret]; exact hOom hWf5 (PoolState.Extends.trans hExt04 hExt45) (by
        rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
        have hs := csScrub4 scrPtr hm5; fperm hs))
  intro st5 m5 hWf5 hExt45 hm5
  have hExt05 := PoolState.Extends.trans hExt04 hExt45; cs_step
  apply wp_br_sub_atRat (b1 * c2) (b2 * c1)
    (R := fun s => BigRat.Slot outPtr ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.AtRat s l1Ptr a1 ⋆ BigRat.AtRat s (l1Ptr + 16#64) b1 ⋆
      BigRat.AtRat s (l1Ptr + 32#64) c1 ⋆ BigRat.AtRat s l2Ptr a2 ⋆
      BigRat.AtRat s (l2Ptr + 16#64) b2 ⋆ BigRat.AtRat s (l2Ptr + 32#64) c2 ⋆
      BigRat.AtRat s (scrPtr + 32#64) det ⋆ R) hSub hWf5 (by fperm hm5)
    (fun st6 m6 hWf6 hExt56 hm6 => by
      rw [wp_ret]; exact hOom hWf6 (PoolState.Extends.trans hExt05 hExt56) (by
        rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
        have hs := csScrub4 scrPtr hm6; fperm hs))
  intro st6 m6 hWf6 hExt56 hm6
  have hExt06 := PoolState.Extends.trans hExt05 hExt56; cs_step
  let xVal : Rat := (b1 * c2 - b2 * c1) / det
  apply wp_br_div_atRat (b1 * c2 - b2 * c1) det
    (R := fun s => BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.AtRat s l1Ptr a1 ⋆ BigRat.AtRat s (l1Ptr + 16#64) b1 ⋆
      BigRat.AtRat s (l1Ptr + 32#64) c1 ⋆ BigRat.AtRat s l2Ptr a2 ⋆
      BigRat.AtRat s (l2Ptr + 16#64) b2 ⋆ BigRat.AtRat s (l2Ptr + 32#64) c2 ⋆
      BigRat.AtRat s scrPtr (b1 * c2) ⋆ BigRat.AtRat s (scrPtr + 16#64) (b2 * c1) ⋆ R)
    hDiv hWf6 (by fperm hm6)
    (fun st7 m7 hWf7 hExt67 hm7 => by
      rw [wp_ret]; exact hOom hWf7 (PoolState.Extends.trans hExt06 hExt67) (by
        rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
        have hs := csScrub4 scrPtr hm7; fperm hs))
  intro st7 m7 hWf7 hExt67 _ hm7
  have hExt07 := PoolState.Extends.trans hExt06 hExt67
  have hm7s := CsScrubAt.scrub (p := scrPtr + 48#64) (csScrub2 scrPtr hm7); cs_step
  apply wp_br_mul_atRat c1 a2
    (R := fun s => BigRat.AtRat s outPtr xVal ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.AtRat s l1Ptr a1 ⋆ BigRat.AtRat s (l1Ptr + 16#64) b1 ⋆
      BigRat.AtRat s (l2Ptr + 16#64) b2 ⋆ BigRat.AtRat s (l2Ptr + 32#64) c2 ⋆
      BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.AtRat s (scrPtr + 32#64) det ⋆
      BigRat.Slot (scrPtr + 48#64) ⋆ R) hMul hWf7 (by fperm hm7s)
    (fun st8 m8 hWf8 hExt78 hm8 => by
      rw [wp_ret]; exact hOom hWf8 (PoolState.Extends.trans hExt07 hExt78) (by
        rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
        have hs := csScrub4 scrPtr (CsScrubAt.scrub (p := outPtr) hm8); fperm hs))
  intro st8 m8 hWf8 hExt78 hm8
  have hExt08 := PoolState.Extends.trans hExt07 hExt78; cs_step
  apply wp_br_mul_atRat c2 a1
    (R := fun s => BigRat.AtRat s outPtr xVal ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.AtRat s (l1Ptr + 16#64) b1 ⋆ BigRat.AtRat s (l1Ptr + 32#64) c1 ⋆
      BigRat.AtRat s l2Ptr a2 ⋆ BigRat.AtRat s (l2Ptr + 16#64) b2 ⋆
      BigRat.AtRat s scrPtr (c1 * a2) ⋆ BigRat.AtRat s (scrPtr + 32#64) det ⋆
      BigRat.Slot (scrPtr + 48#64) ⋆ R) hMul hWf8 (by fperm hm8)
    (fun st9 m9 hWf9 hExt89 hm9 => by
      rw [wp_ret]; exact hOom hWf9 (PoolState.Extends.trans hExt08 hExt89) (by
        rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
        have hs := csScrub4 scrPtr (CsScrubAt.scrub (p := outPtr) hm9); fperm hs))
  intro st9 m9 hWf9 hExt89 hm9
  have hExt09 := PoolState.Extends.trans hExt08 hExt89; cs_step
  apply wp_br_sub_atRat (c1 * a2) (c2 * a1)
    (R := fun s => BigRat.AtRat s outPtr xVal ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.AtRat s l1Ptr a1 ⋆ BigRat.AtRat s (l1Ptr + 16#64) b1 ⋆
      BigRat.AtRat s (l1Ptr + 32#64) c1 ⋆ BigRat.AtRat s l2Ptr a2 ⋆
      BigRat.AtRat s (l2Ptr + 16#64) b2 ⋆ BigRat.AtRat s (l2Ptr + 32#64) c2 ⋆
      BigRat.AtRat s (scrPtr + 32#64) det ⋆ R) hSub hWf9 (by fperm hm9)
    (fun st10 m10 hWf10 hExt910 hm10 => by
      rw [wp_ret]; exact hOom hWf10 (PoolState.Extends.trans hExt09 hExt910) (by
        rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
        have hs := csScrub4 scrPtr (CsScrubAt.scrub (p := outPtr) hm10); fperm hs))
  intro st10 m10 hWf10 hExt910 hm10
  have hExt010 := PoolState.Extends.trans hExt09 hExt910; cs_step
  let yVal : Rat := (c1 * a2 - c2 * a1) / det
  apply wp_br_div_atRat (c1 * a2 - c2 * a1) det
    (R := fun s => BigRat.AtRat s outPtr xVal ⋆
      BigRat.AtRat s l1Ptr a1 ⋆ BigRat.AtRat s (l1Ptr + 16#64) b1 ⋆
      BigRat.AtRat s (l1Ptr + 32#64) c1 ⋆ BigRat.AtRat s l2Ptr a2 ⋆
      BigRat.AtRat s (l2Ptr + 16#64) b2 ⋆ BigRat.AtRat s (l2Ptr + 32#64) c2 ⋆
      BigRat.AtRat s scrPtr (c1 * a2) ⋆ BigRat.AtRat s (scrPtr + 16#64) (c2 * a1) ⋆ R)
    hDiv hWf10 (by fperm hm10)
    (fun st11 m11 hWf11 hExt1011 hm11 => by
      rw [wp_ret]; exact hOom hWf11 (PoolState.Extends.trans hExt010 hExt1011) (by
        rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatSlot
        have hs := csScrub4 scrPtr (CsScrubAt.scrub (p := outPtr) hm11); fperm hs))
  intro st11 m11 hWf11 hExt1011 _ hm11
  have hExt011 := PoolState.Extends.trans hExt010 hExt1011; rw [wp_ret]
  have hsol : lineLineSolRat a1 b1 c1 a2 b2 c2 = some (xVal, yVal) := by
    unfold lineLineSolRat; simp only [show a1 * b2 - a2 * b1 ≠ 0 from hdetNe0, ite_false]; rfl
  exact (hQ 1#64 st11 m11 (Or.inr (Or.inl rfl)) hWf11 hExt011
    (fun _ => ⟨fun h => absurd h (by decide), fun h => by rw [hsol] at h; cases h⟩)).1
    rfl xVal yVal hsol (by
      rw [bigRatSlotsAt_4 scrPtr]; unfold LineRatAt Pt2RatAt
      have hs := csScrub4 scrPtr hm11; fperm hs)

/-! ## 4. Function 3: `bq_solve_line_circle_rat_wp` -/

private theorem lineCircleSolRat_ne_none {a b c cx cy r2 : Rat} (h : ¬ (a = 0 ∧ b = 0)) :
    lineCircleSolRat a b c cx cy r2 ≠ none := by
  unfold lineCircleSolRat; simp only [h, ite_false]
  split
  · simp
  · split
    · simp
    · split <;> simp

private theorem lineCircleSolRat_empty_of_r2_neg {a b c cx cy r2 : Rat}
    (h : ¬ (a = 0 ∧ b = 0)) (hr2 : r2 < 0) :
    lineCircleSolRat a b c cx cy r2 = some .empty := by
  unfold lineCircleSolRat; simp [h, hr2]

private theorem lineCircleSolRat_empty_of_delta_neg {a b c cx cy r2 : Rat}
    (h : ¬ (a = 0 ∧ b = 0)) (hr2 : ¬ r2 < 0)
    (hdel : (a * a + b * b) * r2 - (a * cx + b * cy + c) * (a * cx + b * cy + c) < 0) :
    lineCircleSolRat a b c cx cy r2 = some .empty := by
  unfold lineCircleSolRat; simp only [h, hr2, ite_false]; simp only [hdel, ite_true]

private theorem lineCircleSolRat_one_of_delta_zero {a b c cx cy r2 : Rat}
    (h : ¬ (a = 0 ∧ b = 0)) (hr2 : ¬ r2 < 0)
    (hdelN : ¬ (a * a + b * b) * r2 - (a * cx + b * cy + c) * (a * cx + b * cy + c) < 0)
    (hdel0 : (a * a + b * b) * r2 - (a * cx + b * cy + c) * (a * cx + b * cy + c) = 0) :
    lineCircleSolRat a b c cx cy r2 =
      some (.one (cx - a * (a * cx + b * cy + c) / (a * a + b * b))
                 (cy - b * (a * cx + b * cy + c) / (a * a + b * b))) := by
  unfold lineCircleSolRat
  simp only [h, hr2, ite_false]
  simp only [hdelN, ite_false]
  simp only [hdel0, ite_true]

private theorem lineCircleSolRat_two_of_delta_pos {a b c cx cy r2 : Rat}
    (h : ¬ (a = 0 ∧ b = 0)) (hr2 : ¬ r2 < 0)
    (hdelN : ¬ (a * a + b * b) * r2 - (a * cx + b * cy + c) * (a * cx + b * cy + c) < 0)
    (hdelNe : (a * a + b * b) * r2 - (a * cx + b * cy + c) * (a * cx + b * cy + c) ≠ 0) :
    let n := a * a + b * b
    let cv := a * cx + b * cy + c
    lineCircleSolRat a b c cx cy r2 =
      some (.two ⟨cx - a * cv / n, -b / n, cy - b * cv / n, a / n, n * r2 - cv * cv⟩) := by
  unfold lineCircleSolRat
  simp only [h, hr2, ite_false]
  simp only [hdelN, ite_false]
  simp only [hdelNe, ite_false]

private theorem quadPairOutSlot_unpack_count {outPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (QuadPairOutSlot outPtr ⋆ P) m) :
    ∃ w0 : BitVec 64, (cell64 outPtr w0 ⋆ QuadPt2RatSlot (outPtr + 8#64) ⋆ P) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨w0, hw0⟩, hm2⟩
  exact ⟨w0, by have h := sep_iff.mpr ⟨m1, m2, hu, hd, hw0, hm2⟩; fperm h⟩

private theorem quadPairOutSlot_unpack_fields {outPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (QuadPairOutSlot outPtr ⋆ P) m) :
    ∃ w0 : BitVec 64,
      (cell64 outPtr w0 ⋆ BigRat.Slot (outPtr + 8#64) ⋆ BigRat.Slot (outPtr + 24#64) ⋆
       BigRat.Slot (outPtr + 40#64) ⋆ BigRat.Slot (outPtr + 56#64) ⋆
       BigRat.Slot (outPtr + 72#64) ⋆ P) m := by
  obtain ⟨w0, h⟩ := quadPairOutSlot_unpack_count hm
  unfold QuadPt2RatSlot at h
  rw [bv_add_assoc_const outPtr 8#64 16#64 24#64 rfl,
      bv_add_assoc_const outPtr 8#64 32#64 40#64 rfl,
      bv_add_assoc_const outPtr 8#64 48#64 56#64 rfl,
      bv_add_assoc_const outPtr 8#64 64#64 72#64 rfl] at h
  exact ⟨w0, by fperm h⟩

private theorem quadPairOutSlot_pack_fields {outPtr w0 : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (cell64 outPtr w0 ⋆ BigRat.Slot (outPtr + 8#64) ⋆ BigRat.Slot (outPtr + 24#64) ⋆
           BigRat.Slot (outPtr + 40#64) ⋆ BigRat.Slot (outPtr + 56#64) ⋆
           BigRat.Slot (outPtr + 72#64) ⋆ P) m) :
    (QuadPairOutSlot outPtr ⋆ P) m := by
  have h1 : ((cell64 outPtr w0 ⋆ QuadPt2RatSlot (outPtr + 8#64)) ⋆ P) m := by
    unfold QuadPt2RatSlot
    rw [bv_add_assoc_const outPtr 8#64 16#64 24#64 rfl,
        bv_add_assoc_const outPtr 8#64 32#64 40#64 rfl,
        bv_add_assoc_const outPtr 8#64 48#64 56#64 rfl,
        bv_add_assoc_const outPtr 8#64 64#64 72#64 rfl]
    fperm hm
  rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, (⟨w0, hm1⟩ : QuadPairOutSlot outPtr m1), hm2⟩

/-- `Γ`-parametric FrameCalc V2.8 WP proof for `bq_solve_line_circle_rat`. -/
public theorem bq_solve_line_circle_rat_wp (Γ : Env)
    (hNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec) :
    ∀ xs m Q X, bqSolveLineCircleRatSpec xs m Q X →
      Func.wp Γ bq_solve_line_circle_rat.body xs m Q X := by
  dsimp [bq_solve_line_circle_rat]
  rintro ⟨poolPtr, outPtr, linePtr, circPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, a, b, c, cx, cy, r2, R, hStWf, hm, hQ⟩
  unfold Func.wp bq_solve_line_circle_rat_body
  refine wp_join_state0 (α := Unit) (fun _ m' => m = m' ∧ ¬ (a = 0 ∧ b = 0)) ?_ ?_
  · intro _ _ m' ⟨hmEq, hneAB⟩
    subst hmEq
    dsimp only [Blocks.get, vals, Arg.val]
    have hNotNone : lineCircleSolRat a b c cx cy r2 ≠ none := lineCircleSolRat_ne_none hneAB
    have hOom : ∀ {st' : PoolState} {m' : Mem 64}, st'.Wf → st.Extends st' →
        (BiPool.At poolPtr st' ⋆ QuadPairOutSlot outPtr ⋆
         LineRatAt st' linePtr a b c ⋆ CircleRatAt st' circPtr cx cy r2 ⋆
         BigRatSlotsAt scrPtr 8 ⋆ R) m' → Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' =>
      (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt'
        ⟨fun h => absurd h (by decide), fun h => absurd h hNotNone⟩).2 (by decide) hm'
    have hmU : (BiPool.At poolPtr st ⋆ QuadPairOutSlot outPtr ⋆
        BigRat.AtRat st linePtr a ⋆ BigRat.AtRat st (linePtr + 16#64) b ⋆
        BigRat.AtRat st (linePtr + 32#64) c ⋆
        BigRat.AtRat st circPtr cx ⋆ BigRat.AtRat st (circPtr + 16#64) cy ⋆
        BigRat.AtRat st (circPtr + 32#64) r2 ⋆ BigRatSlotsAt scrPtr 8 ⋆ R) m := by
      unfold LineRatAt CircleRatAt at hm; fperm hm
    cs_step
    refine wp_load_is_neg_rat_jnz hNeg hStWf
      (by fperm hmU : (BiPool.At poolPtr st ⋆ BigRat.AtRat st (circPtr + 32#64) r2 ⋆ _) m) ?_ ?_
    · intro hr2Neg
      obtain ⟨w0, hmOut⟩ := quadPairOutSlot_unpack_count
        (by fperm hm : (QuadPairOutSlot outPtr ⋆ _) m)
      obtain ⟨hok, hmS⟩ := store_cell64 0#64 (by fperm hmOut : (cell64 outPtr w0 ⋆ _) m)
      cs_store hok; rw [wp_ret]
      exact (hQ 1#64 st _ (Or.inr (Or.inl rfl)) hStWf (PoolState.Extends.refl st)
        ⟨fun h => absurd h (by decide), fun h => absurd h hNotNone⟩).1 rfl .empty
        (lineCircleSolRat_empty_of_r2_neg hneAB hr2Neg) (by unfold QuadPairOutAt; fperm hmS)
    intro hr2NN
    have hr2NotNeg : ¬ r2 < 0 := by grind
    rw [bigRatSlotsAt_8 scrPtr] at hmU
    let C : PoolState → Mem 64 → Prop := fun s => CircleRatAt s circPtr cx cy r2
    let L : PoolState → Mem 64 → Prop := fun s => LineRatAt s linePtr a b c
    let S37 : Mem 64 → Prop :=
      BigRat.Slot (scrPtr + 48#64) ⋆ BigRat.Slot (scrPtr + 64#64) ⋆
      BigRat.Slot (scrPtr + 80#64) ⋆ BigRat.Slot (scrPtr + 96#64) ⋆ BigRat.Slot (scrPtr + 112#64)
    have hFail8 : ∀ {st' : PoolState} {m' : Mem 64}, st'.Wf → st.Extends st' →
        (BiPool.At poolPtr st' ⋆ QuadPairOutSlot outPtr ⋆
         BigRat.AtRat st' linePtr a ⋆ BigRat.AtRat st' (linePtr + 16#64) b ⋆
         BigRat.AtRat st' (linePtr + 32#64) c ⋆ C st' ⋆
         BigRat.Slot scrPtr ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
         S37 ⋆ R) m' → Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' => hOom hWf' hExt' (by
      dsimp only [C, S37] at hm'; rw [bigRatSlotsAt_8 scrPtr]; unfold LineRatAt; fperm hm')
    apply wp_br_mul_atRat_dup a
      (R := fun s => QuadPairOutSlot outPtr ⋆ BigRat.AtRat s (linePtr + 16#64) b ⋆
        BigRat.AtRat s (linePtr + 32#64) c ⋆ C s ⋆ BigRat.Slot (scrPtr + 16#64) ⋆
        BigRat.Slot (scrPtr + 32#64) ⋆ S37 ⋆ R) hMul hStWf
      (by dsimp only [C, S37]; unfold CircleRatAt; fperm hmU)
      (fun st1 m1 hWf1 hExt01 hm1 => by rw [wp_ret]; exact hFail8 hWf1 hExt01 (by fperm hm1))
    intro st1 m1 hWf1 hExt01 hm1; cs_step
    apply wp_br_mul_atRat_dup b
      (R := fun s => QuadPairOutSlot outPtr ⋆ BigRat.AtRat s linePtr a ⋆
        BigRat.AtRat s (linePtr + 32#64) c ⋆ C s ⋆ BigRat.AtRat s scrPtr (a * a) ⋆
        BigRat.Slot (scrPtr + 32#64) ⋆ S37 ⋆ R) hMul hWf1 (by fperm hm1)
      (fun st2 m2 hWf2 hExt12 hm2 => by
        rw [wp_ret]; exact hFail8 hWf2 (PoolState.Extends.trans hExt01 hExt12)
          (by have hs := CsScrubAt.scrub (p := scrPtr) hm2; fperm hs))
    intro st2 m2 hWf2 hExt12 hm2
    have hExt02 := PoolState.Extends.trans hExt01 hExt12; cs_step
    let n : Rat := a * a + b * b
    apply wp_br_add_atRat (a * a) (b * b)
      (R := fun s => QuadPairOutSlot outPtr ⋆ L s ⋆ C s ⋆ S37 ⋆ R)
      hAdd hWf2 (by dsimp only [L]; unfold LineRatAt; fperm hm2)
      (fun st3 m3 hWf3 hExt23 hm3 => by
        rw [wp_ret]; exact hOom hWf3 (PoolState.Extends.trans hExt02 hExt23) (by
          dsimp only [L, C, S37] at hm3; rw [bigRatSlotsAt_8 scrPtr]
          have hs := csScrub2 scrPtr hm3; fperm hs))
    intro st3 m3 hWf3 hExt23 hm3
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    have hm3s := csScrub2 scrPtr hm3; cs_step
    apply wp_br_mul_atRat a cx
      (R := fun s => QuadPairOutSlot outPtr ⋆ BigRat.AtRat s (linePtr + 16#64) b ⋆
        BigRat.AtRat s (linePtr + 32#64) c ⋆ BigRat.AtRat s (circPtr + 16#64) cy ⋆
        BigRat.AtRat s (circPtr + 32#64) r2 ⋆ BigRat.Slot (scrPtr + 16#64) ⋆
        BigRat.AtRat s (scrPtr + 32#64) n ⋆ S37 ⋆ R) hMul hWf3
      (by dsimp only [L, C] at hm3s; unfold LineRatAt CircleRatAt at hm3s; fperm hm3s)
      (fun st4 m4 hWf4 hExt34 hm4 => by
        rw [wp_ret]; exact hOom hWf4 (PoolState.Extends.trans hExt03 hExt34) (by
          dsimp only [S37] at hm4; rw [bigRatSlotsAt_8 scrPtr]; unfold LineRatAt CircleRatAt
          have hs := CsScrubAt.scrub (p := scrPtr + 32#64) hm4; fperm hs))
    intro st4 m4 hWf4 hExt34 hm4
    have hExt04 := PoolState.Extends.trans hExt03 hExt34; cs_step
    apply wp_br_mul_atRat b cy
      (R := fun s => QuadPairOutSlot outPtr ⋆ BigRat.AtRat s linePtr a ⋆
        BigRat.AtRat s (linePtr + 32#64) c ⋆ BigRat.AtRat s circPtr cx ⋆
        BigRat.AtRat s (circPtr + 32#64) r2 ⋆ BigRat.AtRat s scrPtr (a * cx) ⋆
        BigRat.AtRat s (scrPtr + 32#64) n ⋆ S37 ⋆ R) hMul hWf4 (by fperm hm4)
      (fun st5 m5 hWf5 hExt45 hm5 => by
        rw [wp_ret]; exact hOom hWf5 (PoolState.Extends.trans hExt04 hExt45) (by
          dsimp only [S37] at hm5; rw [bigRatSlotsAt_8 scrPtr]; unfold LineRatAt CircleRatAt
          have hs := csScrub8 scrPtr hm5; fperm hs))
    intro st5 m5 hWf5 hExt45 hm5
    have hExt05 := PoolState.Extends.trans hExt04 hExt45; cs_step
    apply wp_br_add_atRat (a * cx) (b * cy)
      (R := fun s => QuadPairOutSlot outPtr ⋆ L s ⋆ C s ⋆ BigRat.AtRat s (scrPtr + 32#64) n ⋆
        BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
        BigRat.Slot (scrPtr + 96#64) ⋆ BigRat.Slot (scrPtr + 112#64) ⋆ R)
      hAdd hWf5 (by dsimp only [L, C, S37] at hm5 ⊢; unfold LineRatAt CircleRatAt; fperm hm5)
      (fun st6 m6 hWf6 hExt56 hm6 => by
        rw [wp_ret]; exact hOom hWf6 (PoolState.Extends.trans hExt05 hExt56) (by
          dsimp only [L, C] at hm6; rw [bigRatSlotsAt_8 scrPtr]
          have hs := csScrub8 scrPtr hm6; fperm hs))
    intro st6 m6 hWf6 hExt56 hm6
    have hExt06 := PoolState.Extends.trans hExt05 hExt56; cs_step
    let cv : Rat := a * cx + b * cy + c
    apply wp_br_add_atRat (a * cx + b * cy) c
      (R := fun s => QuadPairOutSlot outPtr ⋆ BigRat.AtRat s linePtr a ⋆
        BigRat.AtRat s (linePtr + 16#64) b ⋆ C s ⋆ BigRat.AtRat s scrPtr (a * cx) ⋆
        BigRat.AtRat s (scrPtr + 16#64) (b * cy) ⋆ BigRat.AtRat s (scrPtr + 32#64) n ⋆
        BigRat.Slot (scrPtr + 80#64) ⋆ BigRat.Slot (scrPtr + 96#64) ⋆
        BigRat.Slot (scrPtr + 112#64) ⋆ R)
      hAdd hWf6 (by dsimp only [L] at hm6; unfold LineRatAt at hm6; fperm hm6)
      (fun st7 m7 hWf7 hExt67 hm7 => by
        rw [wp_ret]; exact hOom hWf7 (PoolState.Extends.trans hExt06 hExt67) (by
          dsimp only [C] at hm7; rw [bigRatSlotsAt_8 scrPtr]; unfold LineRatAt
          have hs := csScrub8 scrPtr hm7; fperm hs))
    intro st7 m7 hWf7 hExt67 hm7
    have hExt07 := PoolState.Extends.trans hExt06 hExt67
    have hm7s := csScrub2 scrPtr hm7; cs_step
    apply wp_br_mul_atRat n r2
      (R := fun s => QuadPairOutSlot outPtr ⋆ L s ⋆ BigRat.AtRat s circPtr cx ⋆
        BigRat.AtRat s (circPtr + 16#64) cy ⋆ BigRat.Slot (scrPtr + 16#64) ⋆
        BigRat.AtRat s (scrPtr + 48#64) (a * cx + b * cy) ⋆ BigRat.AtRat s (scrPtr + 64#64) cv ⋆
        BigRat.Slot (scrPtr + 80#64) ⋆ BigRat.Slot (scrPtr + 96#64) ⋆
        BigRat.Slot (scrPtr + 112#64) ⋆ R)
      hMul hWf7
      (by dsimp only [L, C] at hm7s ⊢; unfold CircleRatAt at hm7s; unfold LineRatAt; fperm hm7s)
      (fun st8 m8 hWf8 hExt78 hm8 => by
        rw [wp_ret]; exact hOom hWf8 (PoolState.Extends.trans hExt07 hExt78) (by
          dsimp only [L] at hm8; rw [bigRatSlotsAt_8 scrPtr]; unfold CircleRatAt
          have hs := csScrub8 scrPtr hm8; fperm hs))
    intro st8 m8 hWf8 hExt78 hm8
    have hExt08 := PoolState.Extends.trans hExt07 hExt78; cs_step
    apply wp_br_mul_atRat_dup cv
      (R := fun s => QuadPairOutSlot outPtr ⋆ L s ⋆ C s ⋆ BigRat.AtRat s scrPtr (n * r2) ⋆
        BigRat.AtRat s (scrPtr + 32#64) n ⋆ BigRat.AtRat s (scrPtr + 48#64) (a * cx + b * cy) ⋆
        BigRat.Slot (scrPtr + 80#64) ⋆ BigRat.Slot (scrPtr + 96#64) ⋆
        BigRat.Slot (scrPtr + 112#64) ⋆ R)
      hMul hWf8 (by dsimp only [C]; unfold CircleRatAt; fperm hm8)
      (fun st9 m9 hWf9 hExt89 hm9 => by
        rw [wp_ret]; exact hOom hWf9 (PoolState.Extends.trans hExt08 hExt89) (by
          dsimp only [L, C] at hm9; rw [bigRatSlotsAt_8 scrPtr]
          have hs := csScrub8 scrPtr hm9; fperm hs))
    intro st9 m9 hWf9 hExt89 hm9
    have hExt09 := PoolState.Extends.trans hExt08 hExt89; cs_step
    let delta : Rat := n * r2 - cv * cv
    apply wp_br_sub_atRat (n * r2) (cv * cv)
      (R := fun s => QuadPairOutSlot outPtr ⋆ L s ⋆ C s ⋆ BigRat.AtRat s (scrPtr + 32#64) n ⋆
        BigRat.AtRat s (scrPtr + 48#64) (a * cx + b * cy) ⋆ BigRat.AtRat s (scrPtr + 64#64) cv ⋆
        BigRat.Slot (scrPtr + 96#64) ⋆ BigRat.Slot (scrPtr + 112#64) ⋆ R)
      hSub hWf9 (by fperm hm9)
      (fun st10 m10 hWf10 hExt910 hm10 => by
        rw [wp_ret]; exact hOom hWf10 (PoolState.Extends.trans hExt09 hExt910) (by
          dsimp only [L, C] at hm10; rw [bigRatSlotsAt_8 scrPtr]
          have hs := csScrub8 scrPtr hm10; fperm hs))
    intro st10 m10 hWf10 hExt910 hm10
    have hExt010 := PoolState.Extends.trans hExt09 hExt910; cs_step
    refine wp_load_is_neg_rat_jnz hNeg hWf10
      (by fperm hm10 : (BiPool.At poolPtr st10 ⋆ BigRat.AtRat st10 (scrPtr + 80#64) delta ⋆ _) m10)
      ?_ ?_
    · intro hDelNeg
      obtain ⟨w0, hmOut⟩ := quadPairOutSlot_unpack_count (by
        rw [bigRatSlotsAt_8 scrPtr]; have hs := csScrub8 scrPtr hm10
        fperm hs : (QuadPairOutSlot outPtr ⋆ (BiPool.At poolPtr st10 ⋆ L st10 ⋆ C st10 ⋆
          BigRatSlotsAt scrPtr 8 ⋆ R)) m10)
      obtain ⟨hok, hmS⟩ := store_cell64 0#64 (by fperm hmOut : (cell64 outPtr w0 ⋆ _) m10)
      cs_store hok; rw [wp_ret]
      exact (hQ 1#64 st10 _ (Or.inr (Or.inl rfl)) hWf10 hExt010
        ⟨fun h => absurd h (by decide), fun h => absurd h hNotNone⟩).1 rfl .empty
        (lineCircleSolRat_empty_of_delta_neg hneAB hr2NotNeg hDelNeg)
        (by unfold QuadPairOutAt; fperm hmS)
    intro hDelNN
    have hDelNotNeg : ¬ delta < 0 := by grind
    have ho1 : outPtr + 8#64 + 16#64 = outPtr + 24#64 :=
      bv_add_assoc_const outPtr 8#64 16#64 24#64 rfl
    have ho2 : outPtr + 8#64 + 32#64 = outPtr + 40#64 :=
      bv_add_assoc_const outPtr 8#64 32#64 40#64 rfl
    have ho3 : outPtr + 8#64 + 48#64 = outPtr + 56#64 :=
      bv_add_assoc_const outPtr 8#64 48#64 56#64 rfl
    have ho4 : outPtr + 8#64 + 64#64 = outPtr + 72#64 :=
      bv_add_assoc_const outPtr 8#64 64#64 72#64 rfl
    obtain ⟨wOut, hm10u⟩ := quadPairOutSlot_unpack_fields
      (by have h0 := csScrub2 scrPtr hm10; fperm h0 : (QuadPairOutSlot outPtr ⋆ _) m10)
    have hPackOut : ∀ {st' : PoolState} {m' : Mem 64}, st'.Wf → st.Extends st' →
        (BiPool.At poolPtr st' ⋆ cell64 outPtr wOut ⋆
         BigRat.Slot (outPtr + 8#64) ⋆ BigRat.Slot (outPtr + 24#64) ⋆
         BigRat.Slot (outPtr + 40#64) ⋆ BigRat.Slot (outPtr + 56#64) ⋆
         BigRat.Slot (outPtr + 72#64) ⋆ L st' ⋆ C st' ⋆
         BigRatSlotsAt scrPtr 8 ⋆ R) m' → Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' =>
      hOom hWf' hExt' (by
        have hp := quadPairOutSlot_pack_fields (by fperm hm' :
          (cell64 outPtr wOut ⋆ BigRat.Slot (outPtr + 8#64) ⋆ BigRat.Slot (outPtr + 24#64) ⋆
           BigRat.Slot (outPtr + 40#64) ⋆ BigRat.Slot (outPtr + 56#64) ⋆
           BigRat.Slot (outPtr + 72#64) ⋆ (BiPool.At poolPtr st' ⋆ L st' ⋆ C st' ⋆
             BigRatSlotsAt scrPtr 8 ⋆ R)) m')
        dsimp only [L, C] at hp; fperm hp)
    let M36 : PoolState → Mem 64 → Prop := fun s =>
      BigRat.AtRat s (scrPtr + 48#64) (a * cx + b * cy) ⋆ BigRat.AtRat s (scrPtr + 80#64) delta ⋆
      BigRat.Slot (scrPtr + 96#64) ⋆ BigRat.Slot (scrPtr + 112#64)
    let O14 : Mem 64 → Prop :=
      BigRat.Slot (outPtr + 24#64) ⋆ BigRat.Slot (outPtr + 40#64) ⋆
      BigRat.Slot (outPtr + 56#64) ⋆ BigRat.Slot (outPtr + 72#64)
    cs_step
    apply wp_br_mul_atRat a cv
      (R := fun s => cell64 outPtr wOut ⋆ BigRat.Slot (outPtr + 8#64) ⋆ O14 ⋆
        BigRat.AtRat s (linePtr + 16#64) b ⋆ BigRat.AtRat s (linePtr + 32#64) c ⋆ C s ⋆
        BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.AtRat s (scrPtr + 32#64) n ⋆ M36 s ⋆ R)
      hMul hWf10 (by dsimp only [L, M36, O14] at hm10u ⊢; unfold LineRatAt at hm10u; fperm hm10u)
      (fun st11 m11 hWf11 hExt1011 hm11 => by
        rw [wp_ret]; exact hPackOut hWf11 (PoolState.Extends.trans hExt010 hExt1011) (by
          dsimp only [L, M36, O14] at hm11 ⊢; rw [bigRatSlotsAt_8 scrPtr]; unfold LineRatAt
          have hs := csScrub8 scrPtr hm11; fperm hs))
    intro st11 m11 hWf11 hExt1011 hm11
    have hExt011 := PoolState.Extends.trans hExt010 hExt1011; cs_step
    apply wp_br_div_atRat (a * cv) n
      (R := fun s => cell64 outPtr wOut ⋆ BigRat.Slot (outPtr + 8#64) ⋆ O14 ⋆
        L s ⋆ C s ⋆ BigRat.AtRat s (scrPtr + 64#64) cv ⋆ M36 s ⋆ R)
      hDiv hWf11 (by dsimp only [L]; unfold LineRatAt; fperm hm11)
      (fun st12 m12 hWf12 hExt1112 hm12 => by
        rw [wp_ret]; exact hPackOut hWf12 (PoolState.Extends.trans hExt011 hExt1112) (by
          dsimp only [M36, O14] at hm12; rw [bigRatSlotsAt_8 scrPtr]
          have hs := csScrub8 scrPtr hm12; fperm hs))
    intro st12 m12 hWf12 hExt1112 _ hm12
    have hExt012 := PoolState.Extends.trans hExt011 hExt1112; cs_step
    let xf : Rat := cx - a * cv / n
    apply wp_br_sub_atRat cx (a * cv / n)
      (R := fun s => cell64 outPtr wOut ⋆ O14 ⋆ L s ⋆
        BigRat.AtRat s (circPtr + 16#64) cy ⋆ BigRat.AtRat s (circPtr + 32#64) r2 ⋆
        BigRat.AtRat s scrPtr (a * cv) ⋆ BigRat.AtRat s (scrPtr + 32#64) n ⋆
        BigRat.AtRat s (scrPtr + 64#64) cv ⋆ M36 s ⋆ R)
      hSub hWf12 (by dsimp only [C] at hm12; unfold CircleRatAt at hm12; fperm hm12)
      (fun st13 m13 hWf13 hExt1213 hm13 => by
        rw [wp_ret]; exact hPackOut hWf13 (PoolState.Extends.trans hExt012 hExt1213) (by
          dsimp only [C, M36, O14] at hm13 ⊢; rw [bigRatSlotsAt_8 scrPtr]; unfold CircleRatAt
          have hs := csScrub8 scrPtr hm13; fperm hs))
    intro st13 m13 hWf13 hExt1213 hm13
    have hExt013 := PoolState.Extends.trans hExt012 hExt1213
    have hm13s := csScrub2 scrPtr hm13; cs_step
    apply wp_br_mul_atRat b cv
      (R := fun s => cell64 outPtr wOut ⋆ BigRat.AtRat s (outPtr + 8#64) xf ⋆ O14 ⋆
        BigRat.AtRat s linePtr a ⋆ BigRat.AtRat s (linePtr + 32#64) c ⋆ C s ⋆
        BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.AtRat s (scrPtr + 32#64) n ⋆ M36 s ⋆ R)
      hMul hWf13
      (by dsimp only [L, C] at hm13s ⊢; unfold LineRatAt at hm13s; unfold CircleRatAt; fperm hm13s)
      (fun st14 m14 hWf14 hExt1314 hm14 => by
        rw [wp_ret]; exact hPackOut hWf14 (PoolState.Extends.trans hExt013 hExt1314) (by
          dsimp only [L, M36, O14] at hm14 ⊢; rw [bigRatSlotsAt_8 scrPtr]; unfold LineRatAt
          have hs := csScrub8 scrPtr (CsScrubAt.scrub (p := outPtr + 8#64) hm14); fperm hs))
    intro st14 m14 hWf14 hExt1314 hm14
    have hExt014 := PoolState.Extends.trans hExt013 hExt1314; cs_step
    apply wp_br_div_atRat (b * cv) n
      (R := fun s => cell64 outPtr wOut ⋆ BigRat.AtRat s (outPtr + 8#64) xf ⋆ O14 ⋆
        L s ⋆ C s ⋆ BigRat.AtRat s (scrPtr + 64#64) cv ⋆ M36 s ⋆ R)
      hDiv hWf14 (by dsimp only [L]; unfold LineRatAt; fperm hm14)
      (fun st15 m15 hWf15 hExt1415 hm15 => by
        rw [wp_ret]; exact hPackOut hWf15 (PoolState.Extends.trans hExt014 hExt1415) (by
          dsimp only [M36, O14] at hm15; rw [bigRatSlotsAt_8 scrPtr]
          have hs := csScrub8 scrPtr (CsScrubAt.scrub (p := outPtr + 8#64) hm15); fperm hs))
    intro st15 m15 hWf15 hExt1415 _ hm15
    have hExt015 := PoolState.Extends.trans hExt014 hExt1415; cs_step
    let yf : Rat := cy - b * cv / n
    apply wp_br_sub_atRat cy (b * cv / n)
      (R := fun s => cell64 outPtr wOut ⋆ BigRat.AtRat s (outPtr + 8#64) xf ⋆
        BigRat.Slot (outPtr + 24#64) ⋆ BigRat.Slot (outPtr + 56#64) ⋆
        BigRat.Slot (outPtr + 72#64) ⋆ L s ⋆
        BigRat.AtRat s circPtr cx ⋆ BigRat.AtRat s (circPtr + 32#64) r2 ⋆
        BigRat.AtRat s scrPtr (b * cv) ⋆ BigRat.AtRat s (scrPtr + 32#64) n ⋆
        BigRat.AtRat s (scrPtr + 64#64) cv ⋆ M36 s ⋆ R)
      hSub hWf15 (by dsimp only [C, O14] at hm15; unfold CircleRatAt at hm15; fperm hm15)
      (fun st16 m16 hWf16 hExt1516 hm16 => by
        rw [wp_ret]; exact hPackOut hWf16 (PoolState.Extends.trans hExt015 hExt1516) (by
          dsimp only [C, M36] at hm16 ⊢; rw [bigRatSlotsAt_8 scrPtr]; unfold CircleRatAt
          have hs := csScrub8 scrPtr (CsScrubAt.scrub (p := outPtr + 8#64) hm16); fperm hs))
    intro st16 m16 hWf16 hExt1516 hm16
    have hExt016 := PoolState.Extends.trans hExt015 hExt1516; cs_step
    refine wp_load_eq_zero_rat_jnz
      (by dsimp only [M36] at hm16; fperm hm16 : (BigRat.AtRat st16 (scrPtr + 80#64) delta ⋆ _) m16)
      ?_ ?_
    · intro hDel0
      obtain ⟨hx1a, hx1b, hmA⟩ := bigRat_slot_write_zero (st := st16)
        (by fperm hm16 : (BigRat.Slot (outPtr + 24#64) ⋆ _) m16)
      obtain ⟨hy1a, hy1b, hmB⟩ := bigRat_slot_write_zero (st := st16)
        (by fperm hmA : (BigRat.Slot (outPtr + 56#64) ⋆ _) _)
      obtain ⟨hrda, hrdb, hmC⟩ := bigRat_slot_write_zero (st := st16)
        (by fperm hmB : (BigRat.Slot (outPtr + 72#64) ⋆ _) _)
      obtain ⟨hcnt, hmD⟩ := store_cell64 1#64 (by fperm hmC : (cell64 outPtr wOut ⋆ _) _)
      have hd1 : outPtr + 24#64 + 8#64 = outPtr + 32#64 :=
        bv_add_assoc_const outPtr 24#64 8#64 32#64 rfl
      have hd2 : outPtr + 56#64 + 8#64 = outPtr + 64#64 :=
        bv_add_assoc_const outPtr 56#64 8#64 64#64 rfl
      have hd3 : outPtr + 72#64 + 8#64 = outPtr + 80#64 :=
        bv_add_assoc_const outPtr 72#64 8#64 80#64 rfl
      rw [hd1] at hx1b hy1a hy1b hrda hrdb hcnt hmD
      rw [hd2] at hy1b hrda hrdb hcnt hmD
      rw [hd3] at hrdb hcnt hmD
      cs_step; cs_store hx1a; cs_step; cs_store hx1b
      cs_step; cs_store hy1a; cs_step; cs_store hy1b
      cs_step; cs_store hrda; cs_step; cs_store hrdb
      cs_store hcnt; rw [wp_ret]
      exact (hQ 1#64 st16 _ (Or.inr (Or.inl rfl)) hWf16 hExt016
        ⟨fun h => absurd h (by decide), fun h => absurd h hNotNone⟩).1 rfl (.one xf yf)
        (lineCircleSolRat_one_of_delta_zero hneAB hr2NotNeg hDelNotNeg hDel0) (by
          dsimp only [L, M36] at hmD; rw [bigRatSlotsAt_8 scrPtr]
          unfold QuadPairOutAt QuadPt2RatAt CircleRatAt; rw [ho1, ho2, ho3, ho4]
          have hs := csScrub8 scrPtr hmD; fperm hs)
    intro hDelNe0
    obtain ⟨hs6a, hs6b, hm16z⟩ := bigRat_slot_write_zero (st := st16)
      (by dsimp only [M36] at hm16; fperm hm16 : (BigRat.Slot (scrPtr + 96#64) ⋆ _) m16)
    cs_step; cs_store hs6a; cs_step; cs_store hs6b; cs_step
    let ScrTail : PoolState → Mem 64 → Prop := fun s =>
      BigRat.AtRat s scrPtr (b * cv) ⋆ BigRat.AtRat s (scrPtr + 16#64) (b * cv / n) ⋆
      BigRat.AtRat s (scrPtr + 48#64) (a * cx + b * cy) ⋆ BigRat.AtRat s (scrPtr + 64#64) cv ⋆
      BigRat.AtRat s (scrPtr + 80#64) delta
    haveI : CsPoolMono ScrTail := by dsimp only [ScrTail]; infer_instance
    apply wp_br_sub_atRat 0 b
      (R := fun s => cell64 outPtr wOut ⋆ BigRat.AtRat s (outPtr + 8#64) xf ⋆
        BigRat.Slot (outPtr + 24#64) ⋆ BigRat.AtRat s (outPtr + 40#64) yf ⋆
        BigRat.Slot (outPtr + 56#64) ⋆ BigRat.Slot (outPtr + 72#64) ⋆
        BigRat.AtRat s linePtr a ⋆ BigRat.AtRat s (linePtr + 32#64) c ⋆ C s ⋆
        BigRat.AtRat s (scrPtr + 32#64) n ⋆ ScrTail s ⋆ R)
      hSub hWf16 (by
        dsimp only [L, C, ScrTail] at hm16z ⊢
        unfold LineRatAt at hm16z; unfold CircleRatAt; fperm hm16z)
      (fun st17 m17 hWf17 hExt1617 hm17 => by
        rw [wp_ret]; exact hPackOut hWf17 (PoolState.Extends.trans hExt016 hExt1617) (by
          dsimp only [L, ScrTail] at hm17 ⊢; rw [bigRatSlotsAt_8 scrPtr]; unfold LineRatAt
          have hs := csScrub8 scrPtr (CsScrubAt.scrub (p := outPtr + 40#64)
            (CsScrubAt.scrub (p := outPtr + 8#64) hm17)); fperm hs))
    intro st17 m17 hWf17 hExt1617 hm17
    have hExt017 := PoolState.Extends.trans hExt016 hExt1617; cs_step
    apply wp_br_div_atRat (0 - b) n
      (R := fun s => cell64 outPtr wOut ⋆ BigRat.AtRat s (outPtr + 8#64) xf ⋆
        BigRat.AtRat s (outPtr + 40#64) yf ⋆ BigRat.Slot (outPtr + 56#64) ⋆
        BigRat.Slot (outPtr + 72#64) ⋆ L s ⋆ C s ⋆
        ScrTail s ⋆ BigRat.AtRat s (scrPtr + 96#64) 0 ⋆ R)
      hDiv hWf17 (by dsimp only [L]; unfold LineRatAt; fperm hm17)
      (fun st18 m18 hWf18 hExt1718 hm18 => by
        rw [wp_ret]; exact hPackOut hWf18 (PoolState.Extends.trans hExt017 hExt1718) (by
          dsimp only [ScrTail] at hm18; rw [bigRatSlotsAt_8 scrPtr]
          have hs := csScrub8 scrPtr (CsScrubAt.scrub (p := outPtr + 40#64)
            (CsScrubAt.scrub (p := outPtr + 8#64) hm18)); fperm hs))
    intro st18 m18 hWf18 hExt1718 _ hm18
    have hExt018 := PoolState.Extends.trans hExt017 hExt1718; cs_step
    let R18 : PoolState → Mem 64 → Prop := fun s =>
      cell64 outPtr wOut ⋆ BigRat.AtRat s (outPtr + 8#64) xf ⋆
      BigRat.AtRat s (outPtr + 24#64) ((0 - b) / n) ⋆
      BigRat.AtRat s (outPtr + 40#64) yf ⋆ BigRat.Slot (outPtr + 72#64) ⋆
      BigRat.AtRat s (linePtr + 16#64) b ⋆ BigRat.AtRat s (linePtr + 32#64) c ⋆ C s ⋆
      ScrTail s ⋆ BigRat.AtRat s (scrPtr + 96#64) 0 ⋆
      BigRat.AtRat s (scrPtr + 112#64) (0 - b) ⋆ R
    haveI : CsPoolMono R18 := by
      let P1 : PoolState → Mem 64 → Prop := fun s =>
        cell64 outPtr wOut ⋆ BigRat.AtRat s (outPtr + 8#64) xf ⋆
        BigRat.AtRat s (outPtr + 24#64) ((0 - b) / n) ⋆
        BigRat.AtRat s (outPtr + 40#64) yf ⋆ BigRat.Slot (outPtr + 72#64)
      let P2 : PoolState → Mem 64 → Prop := fun s =>
        BigRat.AtRat s (linePtr + 16#64) b ⋆ BigRat.AtRat s (linePtr + 32#64) c ⋆ C s ⋆
        ScrTail s ⋆ BigRat.AtRat s (scrPtr + 96#64) 0 ⋆ BigRat.AtRat s (scrPtr + 112#64) (0 - b) ⋆ R
      haveI : CsPoolMono P1 := by dsimp only [P1]; infer_instance
      haveI : CsPoolMono P2 := by dsimp only [P2]; infer_instance
      exact ⟨fun s1 s2 m0 hExt h => by
        have h1 : (P1 s1 ⋆ P2 s1) m0 := by dsimp only [P1, P2, R18] at h ⊢; fperm h
        have h2 := CsPoolMono.mono (P := fun s => P1 s ⋆ P2 s) hExt h1
        dsimp only [P1, P2, R18] at h2 ⊢; fperm h2⟩
    apply wp_br_div_atRat a n (R := R18)
      hDiv hWf18 (by dsimp only [R18, L] at hm18 ⊢; unfold LineRatAt at hm18; fperm hm18)
    · intro st19 m19 hWf19 hExt1819 hm19
      rw [wp_ret]; exact hPackOut hWf19 (PoolState.Extends.trans hExt018 hExt1819) (by
        dsimp only [R18, L, ScrTail] at hm19 ⊢; rw [bigRatSlotsAt_8 scrPtr]; unfold LineRatAt
        have hs := csScrub8 scrPtr (CsScrubAt.scrub (p := outPtr + 40#64)
          (CsScrubAt.scrub (p := outPtr + 24#64)
            (CsScrubAt.scrub (p := outPtr + 8#64) hm19))); fperm hs)
    intro st19 m19 hWf19 hExt1819 _ hm19
    have hExt019 := PoolState.Extends.trans hExt018 hExt1819
    obtain ⟨hnD, hdD, hld1, hst1, hld2, hst2, hmCpy⟩ := bigRat_atRat_copy_seq
      (by dsimp only [R18, ScrTail] at hm19; fperm hm19 : (BigRat.Slot (outPtr + 72#64) ⋆
        BigRat.AtRat st19 (scrPtr + 80#64) delta ⋆ _) m19)
    obtain ⟨hcnt, hmFin⟩ := store_cell64 2#64 (by fperm hmCpy : (cell64 outPtr wOut ⋆ _) _)
    have hd3 : outPtr + 72#64 + 8#64 = outPtr + 80#64 :=
      bv_add_assoc_const outPtr 72#64 8#64 80#64 rfl
    rw [hd3] at hst2 hcnt hmFin
    cs_step; cs_load hnD, hld1; cs_step; cs_store hst1
    cs_step; cs_load hdD, hld2; cs_step; cs_store hst2
    cs_store hcnt; rw [wp_ret]
    have hNegB : (0 - b) / n = -b / n := by grind
    let base : QuadPt2Rat := ⟨xf, -b / n, yf, a / n, delta⟩
    exact (hQ 1#64 st19 _ (Or.inr (Or.inl rfl)) hWf19 hExt019
      ⟨fun h => absurd h (by decide), fun h => absurd h hNotNone⟩).1 rfl (.two base)
      (lineCircleSolRat_two_of_delta_pos hneAB hr2NotNeg hDelNotNeg hDelNe0) (by
        dsimp only [C] at hmFin; rw [bigRatSlotsAt_8 scrPtr]
        unfold QuadPairOutAt QuadPt2RatAt LineRatAt; rw [ho1, ho2, ho3, ho4]
        dsimp only [base]; rw [← hNegB]
        have hs := csScrub8 scrPtr hmFin; fperm hs)
  · intro Jcont hJcont
    have hmL : (BigRat.AtRat st linePtr a ⋆ BigRat.AtRat st (linePtr + 16#64) b ⋆
        (BigRat.AtRat st (linePtr + 32#64) c ⋆ BiPool.At poolPtr st ⋆ QuadPairOutSlot outPtr ⋆
         CircleRatAt st circPtr cx cy r2 ⋆ BigRatSlotsAt scrPtr 8 ⋆ R)) m := by
      unfold LineRatAt at hm; fperm hm
    refine wp_load_eq_zero_rat_jnz (by fperm hmL : (BigRat.AtRat st linePtr a ⋆ _) m) ?_
      (fun haNe0 => by rw [wp_jump]; exact hJcont () m ⟨rfl, fun ⟨ha, _⟩ => haNe0 ha⟩)
    intro ha0; cs_step
    refine wp_load_eq_zero_rat_jnz
      (by fperm hmL : (BigRat.AtRat st (linePtr + 16#64) b ⋆ _) m) ?_
      (fun hbNe0 => by rw [wp_jump]; exact hJcont () m ⟨rfl, fun ⟨_, hb⟩ => hbNe0 hb⟩)
    intro hb0; rw [wp_ret]
    have hnone : lineCircleSolRat a b c cx cy r2 = none := by
      unfold lineCircleSolRat; simp [ha0, hb0]
    exact (hQ 3#64 st m (Or.inr (Or.inr rfl)) hStWf (PoolState.Extends.refl st)
      ⟨fun _ => hnone, fun _ => rfl⟩).2 (by decide) hm

/-! ## 5. Function 4: `bq_solve_circle_circle_rat_wp` -/

/-- `Γ`-parametric FrameCalc V2.8 WP proof for `bq_solve_circle_circle_rat`. -/
public theorem bq_solve_circle_circle_rat_wp (Γ : Env)
    (hNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hLC : Γ.Has "bq_solve_line_circle_rat" bqSolveLineCircleRatSpec) :
    ∀ xs m Q X, bqSolveCircleCircleRatSpec xs m Q X →
      Func.wp Γ bq_solve_circle_circle_rat.body xs m Q X := by
  dsimp [bq_solve_circle_circle_rat]
  rintro ⟨poolPtr, outPtr, c1Ptr, c2Ptr, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, cx1, cy1, r21, cx2, cy2, r22, R, hStWf, hm, hQ⟩
  let ra : Rat := (2 : Rat) * (cx2 - cx1)
  let rb : Rat := (2 : Rat) * (cy2 - cy1)
  let C1 : PoolState → Mem 64 → Prop := fun s => CircleRatAt s c1Ptr cx1 cy1 r21
  let C2 : PoolState → Mem 64 → Prop := fun s => CircleRatAt s c2Ptr cx2 cy2 r22
  let S07 : Mem 64 → Prop := BigRatSlotsAt scrPtr 8
  have hOom : ∀ {st' : PoolState} {m' : Mem 64}, st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆ QuadPairOutSlot outPtr ⋆ C1 st' ⋆ C2 st' ⋆
       BigRatSlotsAt scrPtr 14 ⋆ R) m' → Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' =>
    (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt' (fun h => absurd rfl h)).2 (by decide) hm'
  have hScrSplit : BigRatSlotsAt scrPtr 14 =
      (S07 ⋆ BigRat.Slot (scrPtr + 128#64) ⋆ BigRat.Slot (scrPtr + 144#64) ⋆
       BigRat.Slot (scrPtr + 160#64) ⋆ BigRat.Slot (scrPtr + 176#64) ⋆
       BigRat.Slot (scrPtr + 192#64) ⋆ BigRat.Slot (scrPtr + 208#64)) := by
    funext m'; dsimp only [S07]; rw [bigRatSlotsAt_14 scrPtr, bigRatSlotsAt_8 scrPtr]
  rw [hScrSplit] at hm
  obtain ⟨hs11a, hs11b, hmS0⟩ := bigRat_slot_write_two (st := st)
    (by fperm hm : (BigRat.Slot (scrPtr + 176#64) ⋆ _) m)
  unfold Func.wp bq_solve_circle_circle_rat_body
  cs_step; cs_store hs11a
  cs_step; cs_store hs11b; cs_step
  apply wp_br_sub_atRat cx2 cx1
    (R := fun s => QuadPairOutSlot outPtr ⋆ BigRat.AtRat s (c1Ptr + 16#64) cy1 ⋆
      BigRat.AtRat s (c1Ptr + 32#64) r21 ⋆ BigRat.AtRat s (c2Ptr + 16#64) cy2 ⋆
      BigRat.AtRat s (c2Ptr + 32#64) r22 ⋆ S07 ⋆ BigRat.Slot (scrPtr + 128#64) ⋆
      BigRat.Slot (scrPtr + 144#64) ⋆ BigRat.Slot (scrPtr + 160#64) ⋆
      BigRat.AtRat s (scrPtr + 176#64) 2 ⋆ BigRat.Slot (scrPtr + 208#64) ⋆ R)
    hSub hStWf (by unfold CircleRatAt at hmS0; fperm hmS0)
    (fun st1 m1 hWf1 hExt01 hm1 => by
      rw [wp_ret]; exact hOom hWf1 hExt01 (by
        rw [hScrSplit]; dsimp only [C1, C2]; unfold CircleRatAt
        have hs := CsScrubAt.scrub (p := scrPtr + 176#64) hm1; fperm hs))
  intro st1 m1 hWf1 hExt01 hm1; cs_step
  apply wp_br_mul_atRat 2 (cx2 - cx1)
    (R := fun s => QuadPairOutSlot outPtr ⋆ C1 s ⋆ C2 s ⋆ S07 ⋆
      BigRat.Slot (scrPtr + 144#64) ⋆ BigRat.Slot (scrPtr + 160#64) ⋆
      BigRat.Slot (scrPtr + 208#64) ⋆ R)
    hMul hWf1 (by dsimp only [C1, C2]; unfold CircleRatAt; fperm hm1)
    (fun st2 m2 hWf2 hExt12 hm2 => by
      rw [wp_ret]; exact hOom hWf2 (PoolState.Extends.trans hExt01 hExt12) (by
        rw [hScrSplit]; have hs := CsScrubAt.scrub (p := scrPtr + 192#64)
          (CsScrubAt.scrub (p := scrPtr + 176#64) hm2); fperm hs))
  intro st2 m2 hWf2 hExt12 hm2
  have hExt02 := PoolState.Extends.trans hExt01 hExt12
  have hm2s := CsScrubAt.scrub (p := scrPtr + 192#64) hm2; cs_step
  apply wp_br_sub_atRat cy2 cy1
    (R := fun s => QuadPairOutSlot outPtr ⋆ BigRat.AtRat s c1Ptr cx1 ⋆
      BigRat.AtRat s (c1Ptr + 32#64) r21 ⋆ BigRat.AtRat s c2Ptr cx2 ⋆
      BigRat.AtRat s (c2Ptr + 32#64) r22 ⋆ S07 ⋆ BigRat.AtRat s (scrPtr + 128#64) ra ⋆
      BigRat.Slot (scrPtr + 144#64) ⋆ BigRat.Slot (scrPtr + 160#64) ⋆
      BigRat.AtRat s (scrPtr + 176#64) 2 ⋆ BigRat.Slot (scrPtr + 208#64) ⋆ R)
    hSub hWf2 (by dsimp only [C1, C2] at hm2s; unfold CircleRatAt at hm2s; fperm hm2s)
    (fun st3 m3 hWf3 hExt23 hm3 => by
      rw [wp_ret]; exact hOom hWf3 (PoolState.Extends.trans hExt02 hExt23) (by
        rw [hScrSplit]; dsimp only [C1, C2]; unfold CircleRatAt
        have hs := CsScrubAt.scrub (p := scrPtr + 176#64)
          (CsScrubAt.scrub (p := scrPtr + 128#64) hm3); fperm hs))
  intro st3 m3 hWf3 hExt23 hm3
  have hExt03 := PoolState.Extends.trans hExt02 hExt23; cs_step
  apply wp_br_mul_atRat 2 (cy2 - cy1)
    (R := fun s => QuadPairOutSlot outPtr ⋆ C1 s ⋆ C2 s ⋆ S07 ⋆
      BigRat.AtRat s (scrPtr + 128#64) ra ⋆ BigRat.Slot (scrPtr + 160#64) ⋆
      BigRat.Slot (scrPtr + 208#64) ⋆ R)
    hMul hWf3 (by dsimp only [C1, C2]; unfold CircleRatAt; fperm hm3)
    (fun st4 m4 hWf4 hExt34 hm4 => by
      rw [wp_ret]; exact hOom hWf4 (PoolState.Extends.trans hExt03 hExt34) (by
        rw [hScrSplit]; have hs := CsScrubAt.scrub (p := scrPtr + 192#64)
          (CsScrubAt.scrub (p := scrPtr + 176#64)
            (CsScrubAt.scrub (p := scrPtr + 128#64) hm4)); fperm hs))
  intro st4 m4 hWf4 hExt34 hm4
  have hExt04 := PoolState.Extends.trans hExt03 hExt34
  refine wp_join_state0 (α := Unit) (fun _ m' => m4 = m' ∧ ¬ (ra = 0 ∧ rb = 0)) ?_ ?_
  · intro _ _ m' ⟨hmEq, hneR⟩
    subst hmEq
    have hNotNone : circleCircleSolRat cx1 cy1 r21 cx2 cy2 r22 ≠ none := by
      unfold circleCircleSolRat
      simp only [show ¬ ((2 : Rat) * (cx2 - cx1) = 0 ∧ (2 : Rat) * (cy2 - cy1) = 0) from hneR,
        ite_false]
      split
      · simp
      · unfold lineCircleSolRat
        simp only [show ¬ ((2 : Rat) * (cx2 - cx1) = 0 ∧ (2 : Rat) * (cy2 - cy1) = 0) from hneR,
          ite_false]
        split
        · simp
        · split
          · simp
          · split <;> simp
    refine wp_join_state0 (α := Unit) (fun _ m' => m4 = m' ∧ (r21 < 0 ∨ r22 < 0)) ?_ ?_
    · intro _ _ m' ⟨hmEq2, hnegR2⟩
      subst hmEq2
      rw [Blocks.get_here]
      obtain ⟨w0, hmOut⟩ : ∃ w0 : BitVec 64,
          (cell64 outPtr w0 ⋆ QuadPt2RatSlot (outPtr + 8#64) ⋆
           BiPool.At poolPtr st4 ⋆ C1 st4 ⋆ C2 st4 ⋆ BigRatSlotsAt scrPtr 14 ⋆ R) m4 := by
        have hm0 : (QuadPairOutSlot outPtr ⋆ (BiPool.At poolPtr st4 ⋆ C1 st4 ⋆ C2 st4 ⋆
            BigRatSlotsAt scrPtr 14 ⋆ R)) m4 := by
          rw [hScrSplit]
          have hs := CsScrubAt.scrub (p := scrPtr + 192#64) (CsScrubAt.scrub (p := scrPtr + 176#64)
            (CsScrubAt.scrub (p := scrPtr + 144#64) (CsScrubAt.scrub (p := scrPtr + 128#64) hm4)))
          fperm hs
        rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, ⟨w0, hw0⟩, hm2⟩
        exact ⟨w0, by have h := sep_iff.mpr ⟨m1, m2, hu, hd, hw0, hm2⟩; fperm h⟩
      obtain ⟨hok, hmS⟩ := store_cell64 0#64 (by fperm hmOut : (cell64 outPtr w0 ⋆ _) m4)
      cs_store hok; rw [wp_ret]
      have hsol : circleCircleSolRat cx1 cy1 r21 cx2 cy2 r22 = some .empty := by
        unfold circleCircleSolRat
        simp only [show ¬ ((2 : Rat) * (cx2 - cx1) = 0 ∧ (2 : Rat) * (cy2 - cy1) = 0) from hneR,
          ite_false, hnegR2, ite_true]
      exact (hQ 1#64 st4 _ (Or.inr (Or.inl rfl)) hWf4 hExt04
        (fun _ => ⟨fun h => absurd h (by decide), fun h => absurd h hNotNone⟩)).1
        rfl .empty hsol (by unfold QuadPairOutAt; fperm hmS)
    intro Jempty hJempty
    cs_step
    refine wp_load_is_neg_rat_jnz hNeg hWf4
      (by dsimp only [C1] at hm4; unfold CircleRatAt at hm4
          fperm hm4 : (BiPool.At poolPtr st4 ⋆ BigRat.AtRat st4 (c1Ptr + 32#64) r21 ⋆ _) m4)
      (fun h1 => by rw [wp_jump]; exact hJempty () m4 ⟨rfl, Or.inl h1⟩) ?_
    intro hr21NN; cs_step
    refine wp_load_is_neg_rat_jnz hNeg hWf4
      (by dsimp only [C2] at hm4; unfold CircleRatAt at hm4
          fperm hm4 : (BiPool.At poolPtr st4 ⋆ BigRat.AtRat st4 (c2Ptr + 32#64) r22 ⋆ _) m4)
      (fun h2 => by rw [wp_jump]; exact hJempty () m4 ⟨rfl, Or.inr h2⟩) ?_
    intro hr22NN
    have hNotR2Neg : ¬ (r21 < 0 ∨ r22 < 0) := by grind
    have hm4s := CsScrubAt.scrub (p := scrPtr + 192#64)
      (CsScrubAt.scrub (p := scrPtr + 176#64) hm4)
    let S27 : Mem 64 → Prop :=
      BigRat.Slot (scrPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 48#64) ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
      BigRat.Slot (scrPtr + 96#64) ⋆ BigRat.Slot (scrPtr + 112#64)
    have hS07 : S07 = (BigRat.Slot scrPtr ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ S27) := by
      funext m'; dsimp only [S07, S27]; rw [bigRatSlotsAt_8 scrPtr]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    rw [hS07] at hm4s; cs_step
    apply wp_br_mul_atRat_dup cx1
      (R := fun s => QuadPairOutSlot outPtr ⋆ BigRat.AtRat s (c1Ptr + 16#64) cy1 ⋆
        BigRat.AtRat s (c1Ptr + 32#64) r21 ⋆ C2 s ⋆ BigRat.Slot scrPtr ⋆
        BigRat.Slot (scrPtr + 16#64) ⋆ S27 ⋆ BigRat.AtRat s (scrPtr + 128#64) ra ⋆
        BigRat.AtRat s (scrPtr + 144#64) rb ⋆ BigRat.Slot (scrPtr + 160#64) ⋆
        BigRat.Slot (scrPtr + 176#64) ⋆ BigRat.Slot (scrPtr + 208#64) ⋆ R)
      hMul hWf4 (by dsimp only [C1] at hm4s; unfold CircleRatAt at hm4s; fperm hm4s)
      (fun st5 m5 hWf5 hExt45 hm5 => by
        rw [wp_ret]; exact hOom hWf5 (PoolState.Extends.trans hExt04 hExt45) (by
          rw [hScrSplit, hS07]; dsimp only [C1]; unfold CircleRatAt
          have hs := CsScrubAt.scrub (p := scrPtr + 144#64)
            (CsScrubAt.scrub (p := scrPtr + 128#64) hm5); fperm hs))
    intro st5 m5 hWf5 hExt45 hm5
    have hExt05 := PoolState.Extends.trans hExt04 hExt45; cs_step
    apply wp_br_mul_atRat_dup cy1
      (R := fun s => QuadPairOutSlot outPtr ⋆ BigRat.AtRat s c1Ptr cx1 ⋆
        BigRat.AtRat s (c1Ptr + 32#64) r21 ⋆ C2 s ⋆ BigRat.Slot scrPtr ⋆
        BigRat.Slot (scrPtr + 16#64) ⋆ S27 ⋆ BigRat.AtRat s (scrPtr + 128#64) ra ⋆
        BigRat.AtRat s (scrPtr + 144#64) rb ⋆ BigRat.Slot (scrPtr + 160#64) ⋆
        BigRat.Slot (scrPtr + 176#64) ⋆ BigRat.AtRat s (scrPtr + 192#64) (cx1 * cx1) ⋆ R)
      hMul hWf5 (by fperm hm5)
      (fun st6 m6 hWf6 hExt56 hm6 => by
        rw [wp_ret]; exact hOom hWf6 (PoolState.Extends.trans hExt05 hExt56) (by
          rw [hScrSplit, hS07]; dsimp only [C1]; unfold CircleRatAt
          have hs := CsScrubAt.scrub (p := scrPtr + 192#64) (CsScrubAt.scrub (p := scrPtr + 144#64)
            (CsScrubAt.scrub (p := scrPtr + 128#64) hm6)); fperm hs))
    intro st6 m6 hWf6 hExt56 hm6
    have hExt06 := PoolState.Extends.trans hExt05 hExt56; cs_step
    apply wp_br_add_atRat (cx1 * cx1) (cy1 * cy1)
      (R := fun s => QuadPairOutSlot outPtr ⋆ C1 s ⋆ C2 s ⋆ BigRat.Slot (scrPtr + 16#64) ⋆
        S27 ⋆ BigRat.AtRat s (scrPtr + 128#64) ra ⋆ BigRat.AtRat s (scrPtr + 144#64) rb ⋆
        BigRat.Slot (scrPtr + 160#64) ⋆ BigRat.Slot (scrPtr + 176#64) ⋆ R)
      hAdd hWf6 (by dsimp only [C1]; unfold CircleRatAt; fperm hm6)
      (fun st7 m7 hWf7 hExt67 hm7 => by
        rw [wp_ret]; exact hOom hWf7 (PoolState.Extends.trans hExt06 hExt67) (by
          rw [hScrSplit, hS07]; have hs := csScrub14 scrPtr hm7; fperm hs))
    intro st7 m7 hWf7 hExt67 hm7
    have hExt07 := PoolState.Extends.trans hExt06 hExt67; cs_step
    let k1 : Rat := cx1 * cx1 + cy1 * cy1 - r21
    apply wp_br_sub_atRat (cx1 * cx1 + cy1 * cy1) r21
      (R := fun s => QuadPairOutSlot outPtr ⋆ BigRat.AtRat s c1Ptr cx1 ⋆
        BigRat.AtRat s (c1Ptr + 16#64) cy1 ⋆ C2 s ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ S27 ⋆
        BigRat.AtRat s (scrPtr + 128#64) ra ⋆ BigRat.AtRat s (scrPtr + 144#64) rb ⋆
        BigRat.Slot (scrPtr + 160#64) ⋆ BigRat.AtRat s (scrPtr + 192#64) (cx1 * cx1) ⋆
        BigRat.AtRat s (scrPtr + 208#64) (cy1 * cy1) ⋆ R)
      hSub hWf7 (by dsimp only [C1] at hm7; unfold CircleRatAt at hm7; fperm hm7)
      (fun st8 m8 hWf8 hExt78 hm8 => by
        rw [wp_ret]; exact hOom hWf8 (PoolState.Extends.trans hExt07 hExt78) (by
          rw [hScrSplit, hS07]; dsimp only [C1]; unfold CircleRatAt
          have hs := csScrub14 scrPtr hm8; fperm hs))
    intro st8 m8 hWf8 hExt78 hm8
    have hExt08 := PoolState.Extends.trans hExt07 hExt78
    have hm8s := CsScrubAt.scrub (p := scrPtr + 208#64)
      (CsScrubAt.scrub (p := scrPtr + 192#64) (CsScrubAt.scrub (p := scrPtr) hm8)); cs_step
    apply wp_br_mul_atRat_dup cx2
      (R := fun s => QuadPairOutSlot outPtr ⋆ C1 s ⋆ BigRat.AtRat s (c2Ptr + 16#64) cy2 ⋆
        BigRat.AtRat s (c2Ptr + 32#64) r22 ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ S27 ⋆
        BigRat.AtRat s (scrPtr + 128#64) ra ⋆ BigRat.AtRat s (scrPtr + 144#64) rb ⋆
        BigRat.Slot (scrPtr + 160#64) ⋆ BigRat.AtRat s (scrPtr + 176#64) k1 ⋆
        BigRat.Slot (scrPtr + 192#64) ⋆ BigRat.Slot (scrPtr + 208#64) ⋆ R)
      hMul hWf8 (by dsimp only [C1, C2] at hm8s ⊢; unfold CircleRatAt at hm8s ⊢; fperm hm8s)
      (fun st9 m9 hWf9 hExt89 hm9 => by
        rw [wp_ret]; exact hOom hWf9 (PoolState.Extends.trans hExt08 hExt89) (by
          rw [hScrSplit, hS07]; dsimp only [C2]; unfold CircleRatAt
          have hs := csScrub14 scrPtr hm9; fperm hs))
    intro st9 m9 hWf9 hExt89 hm9
    have hExt09 := PoolState.Extends.trans hExt08 hExt89; cs_step
    apply wp_br_mul_atRat_dup cy2
      (R := fun s => QuadPairOutSlot outPtr ⋆ C1 s ⋆ BigRat.AtRat s c2Ptr cx2 ⋆
        BigRat.AtRat s (c2Ptr + 32#64) r22 ⋆ BigRat.AtRat s scrPtr (cx2 * cx2) ⋆
        BigRat.Slot (scrPtr + 16#64) ⋆ S27 ⋆ BigRat.AtRat s (scrPtr + 128#64) ra ⋆
        BigRat.AtRat s (scrPtr + 144#64) rb ⋆ BigRat.Slot (scrPtr + 160#64) ⋆
        BigRat.AtRat s (scrPtr + 176#64) k1 ⋆ BigRat.Slot (scrPtr + 192#64) ⋆ R)
      hMul hWf9 (by fperm hm9)
      (fun st10 m10 hWf10 hExt910 hm10 => by
        rw [wp_ret]; exact hOom hWf10 (PoolState.Extends.trans hExt09 hExt910) (by
          rw [hScrSplit, hS07]; dsimp only [C2]; unfold CircleRatAt
          have hs := csScrub14 scrPtr hm10; fperm hs))
    intro st10 m10 hWf10 hExt910 hm10
    have hExt010 := PoolState.Extends.trans hExt09 hExt910; cs_step
    apply wp_br_add_atRat (cx2 * cx2) (cy2 * cy2)
      (R := fun s => QuadPairOutSlot outPtr ⋆ C1 s ⋆ C2 s ⋆ S27 ⋆
        BigRat.AtRat s (scrPtr + 128#64) ra ⋆ BigRat.AtRat s (scrPtr + 144#64) rb ⋆
        BigRat.Slot (scrPtr + 160#64) ⋆ BigRat.AtRat s (scrPtr + 176#64) k1 ⋆
        BigRat.Slot (scrPtr + 192#64) ⋆ R)
      hAdd hWf10 (by dsimp only [C2]; unfold CircleRatAt; fperm hm10)
      (fun st11 m11 hWf11 hExt1011 hm11 => by
        rw [wp_ret]; exact hOom hWf11 (PoolState.Extends.trans hExt010 hExt1011) (by
          rw [hScrSplit, hS07]; have hs := csScrub14 scrPtr hm11; fperm hs))
    intro st11 m11 hWf11 hExt1011 hm11
    have hExt011 := PoolState.Extends.trans hExt010 hExt1011; cs_step
    let k2 : Rat := cx2 * cx2 + cy2 * cy2 - r22
    apply wp_br_sub_atRat (cx2 * cx2 + cy2 * cy2) r22
      (R := fun s => QuadPairOutSlot outPtr ⋆ C1 s ⋆ BigRat.AtRat s c2Ptr cx2 ⋆
        BigRat.AtRat s (c2Ptr + 16#64) cy2 ⋆ BigRat.AtRat s scrPtr (cx2 * cx2) ⋆ S27 ⋆
        BigRat.AtRat s (scrPtr + 128#64) ra ⋆ BigRat.AtRat s (scrPtr + 144#64) rb ⋆
        BigRat.Slot (scrPtr + 160#64) ⋆ BigRat.AtRat s (scrPtr + 176#64) k1 ⋆
        BigRat.AtRat s (scrPtr + 208#64) (cy2 * cy2) ⋆ R)
      hSub hWf11 (by dsimp only [C2] at hm11; unfold CircleRatAt at hm11; fperm hm11)
      (fun st12 m12 hWf12 hExt1112 hm12 => by
        rw [wp_ret]; exact hOom hWf12 (PoolState.Extends.trans hExt011 hExt1112) (by
          rw [hScrSplit, hS07]; dsimp only [C2]; unfold CircleRatAt
          have hs := csScrub14 scrPtr hm12; fperm hs))
    intro st12 m12 hWf12 hExt1112 hm12
    have hExt012 := PoolState.Extends.trans hExt011 hExt1112; cs_step
    let rcRat : Rat := k1 - k2
    apply wp_br_sub_atRat k1 k2
      (R := fun s => QuadPairOutSlot outPtr ⋆ C1 s ⋆ C2 s ⋆ BigRat.AtRat s scrPtr (cx2 * cx2) ⋆
        BigRat.AtRat s (scrPtr + 16#64) (cx2 * cx2 + cy2 * cy2) ⋆ S27 ⋆
        BigRat.AtRat s (scrPtr + 128#64) ra ⋆ BigRat.AtRat s (scrPtr + 144#64) rb ⋆
        BigRat.AtRat s (scrPtr + 208#64) (cy2 * cy2) ⋆ R)
      hSub hWf12 (by dsimp only [C2]; unfold CircleRatAt; fperm hm12)
      (fun st13 m13 hWf13 hExt1213 hm13 => by
        rw [wp_ret]; exact hOom hWf13 (PoolState.Extends.trans hExt012 hExt1213) (by
          rw [hScrSplit, hS07]; have hs := csScrub14 scrPtr hm13; fperm hs))
    intro st13 m13 hWf13 hExt1213 hm13
    have hExt013 := PoolState.Extends.trans hExt012 hExt1213; cs_step
    have h128_16 : scrPtr + 128#64 + 16#64 = scrPtr + 144#64 :=
      bv_add_assoc_const scrPtr 128#64 16#64 144#64 rfl
    have h128_32 : scrPtr + 128#64 + 32#64 = scrPtr + 160#64 :=
      bv_add_assoc_const scrPtr 128#64 32#64 160#64 rfl
    refine ⟨fun r m' => Q r m', X, hLC _ m13 _ X ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
    dsimp only [vals, Arg.val, bqSolveLineCircleRatSpec]
    let Rframe : PoolState → Mem 64 → Prop := fun s =>
      C2 s ⋆ BigRat.Slot (scrPtr + 176#64) ⋆ BigRat.Slot (scrPtr + 192#64) ⋆
      BigRat.Slot (scrPtr + 208#64) ⋆ R
    refine ⟨st13, ra, rb, rcRat, cx1, cy1, r21, Rframe st13, hWf13, ?_, ?_⟩
    · have hs0 := csScrub2 scrPtr (CsScrubAt.scrub (p := scrPtr + 208#64)
        (CsScrubAt.scrub (p := scrPtr + 192#64) (CsScrubAt.scrub (p := scrPtr + 176#64) hm13)))
      dsimp only [Rframe, C1, S27] at hs0 ⊢
      rw [bigRatSlotsAt_8 scrPtr]
      unfold LineRatAt; rw [h128_16, h128_32]; fperm hs0
    intro rc st14 m14 hrc hWf14 hExt1314 hrc3
    have hExt014 := PoolState.Extends.trans hExt013 hExt1314
    have hEqSol : circleCircleSolRat cx1 cy1 r21 cx2 cy2 r22 =
        lineCircleSolRat ra rb rcRat cx1 cy1 r21 := by
      unfold circleCircleSolRat
      simp only [show ¬ ((2 : Rat) * (cx2 - cx1) = 0 ∧ (2 : Rat) * (cy2 - cy1) = 0) from hneR,
        ite_false, hNotR2Neg]
      rfl
    have hNot3 : rc ≠ 3#64 := fun h3 => by
      have hnone := hrc3.mp h3; rw [← hEqSol] at hnone; exact hNotNone hnone
    constructor
    · intro hrc1 res hsol hm14; subst hrc1
      have hm14m := csPoolMono_sep hExt1314 (by fperm hm14 : (Rframe st13 ⋆ _) m14)
      have hm14f : (BiPool.At poolPtr st14 ⋆ QuadPairOutAt st14 outPtr res ⋆
          CircleRatAt st14 c1Ptr cx1 cy1 r21 ⋆ CircleRatAt st14 c2Ptr cx2 cy2 r22 ⋆
          BigRatSlotsAt scrPtr 14 ⋆ R) m14 := by
        have hlin := lineRatAt_to_slots3
          (by fperm hm14m : (LineRatAt st14 (scrPtr + 128#64) ra rb rcRat ⋆ _) m14)
        rw [h128_16, h128_32] at hlin; dsimp only [Rframe, C2] at hlin
        rw [hScrSplit]; dsimp only [S07]; fperm hlin
      exact (hQ 1#64 st14 m14 (Or.inr (Or.inl rfl)) hWf14 hExt014
        (fun _ => ⟨fun h => absurd h (by decide), fun h => absurd h hNotNone⟩)).1
        rfl res (by rw [hEqSol]; exact hsol) hm14f
    · intro hrcNe1 hm14
      have hrc0 : rc = 0#64 := by
        rcases hrc with rfl | rfl | rfl
        · rfl
        · exact absurd rfl hrcNe1
        · exact absurd rfl hNot3
      subst hrc0
      have hm14m := csPoolMono_sep hExt1314 (by fperm hm14 : (Rframe st13 ⋆ _) m14)
      have hm14f : (BiPool.At poolPtr st14 ⋆ QuadPairOutSlot outPtr ⋆ C1 st14 ⋆ C2 st14 ⋆
          BigRatSlotsAt scrPtr 14 ⋆ R) m14 := by
        have hlin := lineRatAt_to_slots3
          (by fperm hm14m : (LineRatAt st14 (scrPtr + 128#64) ra rb rcRat ⋆ _) m14)
        rw [h128_16, h128_32] at hlin; dsimp only [Rframe, C1] at hlin ⊢
        rw [hScrSplit]; dsimp only [S07]; fperm hlin
      exact hOom hWf14 hExt014 hm14f
  · intro Jnc hJnc
    cs_step
    refine wp_load_eq_zero_rat_jnz
      (by fperm hm4 : (BigRat.AtRat st4 (scrPtr + 128#64) ra ⋆ _) m4) ?_
      (fun hraNe0 => by rw [wp_jump]; exact hJnc () m4 ⟨rfl, fun ⟨h, _⟩ => hraNe0 h⟩)
    intro hra0; cs_step
    refine wp_load_eq_zero_rat_jnz
      (by fperm hm4 : (BigRat.AtRat st4 (scrPtr + 144#64) rb ⋆ _) m4) ?_
      (fun hrbNe0 => by rw [wp_jump]; exact hJnc () m4 ⟨rfl, fun ⟨_, h⟩ => hrbNe0 h⟩)
    intro hrb0; rw [wp_ret]
    have hnone : circleCircleSolRat cx1 cy1 r21 cx2 cy2 r22 = none := by
      unfold circleCircleSolRat
      have hra' : (2 : Rat) * (cx2 - cx1) = 0 := hra0
      have hrb' : (2 : Rat) * (cy2 - cy1) = 0 := hrb0
      simp [hra', hrb']
    exact (hQ 3#64 st4 m4 (Or.inr (Or.inr rfl)) hWf4 hExt04
      (fun _ => ⟨fun _ => hnone, fun _ => rfl⟩)).2 (by decide) (by
        rw [hScrSplit]; dsimp only [C1, C2] at hm4
        have hs := CsScrubAt.scrub (p := scrPtr + 192#64) (CsScrubAt.scrub (p := scrPtr + 176#64)
          (CsScrubAt.scrub (p := scrPtr + 144#64) (CsScrubAt.scrub (p := scrPtr + 128#64) hm4)))
        fperm hs)

/-! ## 6. Function 5: `bq_eval_line_sgn_quad_rat_wp` -/

/-- `Γ`-parametric FrameCalc V2.8 WP proof for `bq_eval_line_sgn_quad_rat`. -/
public theorem bq_eval_line_sgn_quad_rat_wp (Γ : Env)
    (hNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hQS : Γ.Has "bq_quad_sgn_rat" bqQuadSgnRatSpec) :
    ∀ xs m Q X, bqEvalLineSgnQuadRatSpec xs m Q X →
      Func.wp Γ bq_eval_line_sgn_quad_rat.body xs m Q X := by
  dsimp [bq_eval_line_sgn_quad_rat]
  rintro ⟨poolPtr, sgnPtr, ptPtr, linePtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, oldSgn, pt, a, b, c, R, hStWf, hm, hQ⟩
  unfold Func.wp bq_eval_line_sgn_quad_rat_body
  have hmU : (BiPool.At poolPtr st ⋆ cell64 sgnPtr oldSgn ⋆
      BigRat.AtRat st ptPtr pt.x0 ⋆ BigRat.AtRat st (ptPtr + 16#64) pt.x1 ⋆
      BigRat.AtRat st (ptPtr + 32#64) pt.y0 ⋆ BigRat.AtRat st (ptPtr + 48#64) pt.y1 ⋆
      BigRat.AtRat st (ptPtr + 64#64) pt.rad ⋆ LineRatAt st linePtr a b c ⋆
      BigRatSlotsAt scrPtr 8 ⋆ R) m := by
    unfold QuadPt2RatAt at hm; fperm hm
  cs_step
  refine wp_load_is_neg_rat_jnz hNeg hStWf
    (by fperm hmU : (BiPool.At poolPtr st ⋆ BigRat.AtRat st (ptPtr + 64#64) pt.rad ⋆ _) m) ?_ ?_
  · intro hRadNeg
    rw [wp_ret]
    exact (hQ 3#64 oldSgn st m (Or.inr (Or.inr rfl)) hStWf (PoolState.Extends.refl st)
      ⟨fun _ => hRadNeg, fun _ => rfl⟩).2 (by decide) hm
  intro hRadNN
  have hNotRadNeg : ¬ pt.rad < 0 := by grind
  have hOom : ∀ {st' : PoolState} {m' : Mem 64}, st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆ cell64 sgnPtr oldSgn ⋆
       QuadPt2RatAt st' ptPtr pt ⋆ LineRatAt st' linePtr a b c ⋆
       BigRatSlotsAt scrPtr 8 ⋆ R) m' → Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' =>
    (hQ 0#64 oldSgn st' m' (Or.inl rfl) hWf' hExt'
      ⟨fun h => absurd h (by decide), fun h => absurd h hNotRadNeg⟩).2 (by decide) hm'
  let S13 : Mem 64 → Prop :=
    BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 48#64)
  let L : PoolState → Mem 64 → Prop := fun s => LineRatAt s linePtr a b c
  let P : PoolState → Mem 64 → Prop := fun s => QuadPt2RatAt s ptPtr pt
  rw [bigRatSlotsAt_8 scrPtr] at hmU; cs_step
  apply wp_br_mul_atRat a pt.x0
    (R := fun s => cell64 sgnPtr oldSgn ⋆ BigRat.AtRat s (ptPtr + 16#64) pt.x1 ⋆
      BigRat.AtRat s (ptPtr + 32#64) pt.y0 ⋆ BigRat.AtRat s (ptPtr + 48#64) pt.y1 ⋆
      BigRat.AtRat s (ptPtr + 64#64) pt.rad ⋆ BigRat.AtRat s (linePtr + 16#64) b ⋆
      BigRat.AtRat s (linePtr + 32#64) c ⋆ BigRat.Slot scrPtr ⋆ S13 ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
      BigRat.Slot (scrPtr + 112#64) ⋆ R)
    hMul hStWf (by dsimp only [S13]; unfold LineRatAt at hmU; fperm hmU)
    (fun st1 m1 hWf1 hExt01 hm1 => by
      rw [wp_ret]; exact hOom hWf1 hExt01 (by
        dsimp only [S13] at hm1; rw [bigRatSlotsAt_8 scrPtr]; unfold QuadPt2RatAt LineRatAt
        have hs := csScrub8 scrPtr hm1; fperm hs))
  intro st1 m1 hWf1 hExt01 hm1; cs_step
  apply wp_br_mul_atRat b pt.y0
    (R := fun s => cell64 sgnPtr oldSgn ⋆ BigRat.AtRat s ptPtr pt.x0 ⋆
      BigRat.AtRat s (ptPtr + 16#64) pt.x1 ⋆ BigRat.AtRat s (ptPtr + 48#64) pt.y1 ⋆
      BigRat.AtRat s (ptPtr + 64#64) pt.rad ⋆ BigRat.AtRat s linePtr a ⋆
      BigRat.AtRat s (linePtr + 32#64) c ⋆ BigRat.Slot scrPtr ⋆ S13 ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
      BigRat.AtRat s (scrPtr + 96#64) (a * pt.x0) ⋆ R) hMul hWf1 (by fperm hm1)
    (fun st2 m2 hWf2 hExt12 hm2 => by
      rw [wp_ret]; exact hOom hWf2 (PoolState.Extends.trans hExt01 hExt12) (by
        dsimp only [S13] at hm2; rw [bigRatSlotsAt_8 scrPtr]; unfold QuadPt2RatAt LineRatAt
        have hs := csScrub8 scrPtr hm2; fperm hs))
  intro st2 m2 hWf2 hExt12 hm2
  have hExt02 := PoolState.Extends.trans hExt01 hExt12; cs_step
  apply wp_br_add_atRat (a * pt.x0) (b * pt.y0)
    (R := fun s => cell64 sgnPtr oldSgn ⋆ P s ⋆ L s ⋆ S13 ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hAdd hWf2 (by dsimp only [P, L]; unfold QuadPt2RatAt LineRatAt; fperm hm2)
    (fun st3 m3 hWf3 hExt23 hm3 => by
      rw [wp_ret]; exact hOom hWf3 (PoolState.Extends.trans hExt02 hExt23) (by
        dsimp only [P, L, S13] at hm3; rw [bigRatSlotsAt_8 scrPtr]
        have hs := csScrub8 scrPtr hm3; fperm hs))
  intro st3 m3 hWf3 hExt23 hm3
  have hExt03 := PoolState.Extends.trans hExt02 hExt23; cs_step
  let c0 : Rat := a * pt.x0 + b * pt.y0 + c
  apply wp_br_add_atRat (a * pt.x0 + b * pt.y0) c
    (R := fun s => cell64 sgnPtr oldSgn ⋆ P s ⋆ BigRat.AtRat s linePtr a ⋆
      BigRat.AtRat s (linePtr + 16#64) b ⋆ S13 ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
      BigRat.AtRat s (scrPtr + 96#64) (a * pt.x0) ⋆
      BigRat.AtRat s (scrPtr + 112#64) (b * pt.y0) ⋆ R)
    hAdd hWf3 (by dsimp only [L] at hm3; unfold LineRatAt at hm3; fperm hm3)
    (fun st4 m4 hWf4 hExt34 hm4 => by
      rw [wp_ret]; exact hOom hWf4 (PoolState.Extends.trans hExt03 hExt34) (by
        dsimp only [P, S13] at hm4; rw [bigRatSlotsAt_8 scrPtr]; unfold LineRatAt
        have hs := csScrub8 scrPtr hm4; fperm hs))
  intro st4 m4 hWf4 hExt34 hm4
  have hExt04 := PoolState.Extends.trans hExt03 hExt34
  have hm4s := CsScrubAt.scrub (p := scrPtr + 112#64) (CsScrubAt.scrub (p := scrPtr + 96#64) hm4)
  cs_step
  apply wp_br_mul_atRat a pt.x1
    (R := fun s => cell64 sgnPtr oldSgn ⋆ BigRat.AtRat s ptPtr pt.x0 ⋆
      BigRat.AtRat s (ptPtr + 32#64) pt.y0 ⋆ BigRat.AtRat s (ptPtr + 48#64) pt.y1 ⋆
      BigRat.AtRat s (ptPtr + 64#64) pt.rad ⋆ BigRat.AtRat s (linePtr + 16#64) b ⋆
      BigRat.AtRat s (linePtr + 32#64) c ⋆ BigRat.AtRat s scrPtr (a * pt.x0 + b * pt.y0) ⋆
      S13 ⋆ BigRat.AtRat s (scrPtr + 64#64) c0 ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
      BigRat.Slot (scrPtr + 112#64) ⋆ R)
    hMul hWf4 (by dsimp only [P] at hm4s; unfold QuadPt2RatAt at hm4s; fperm hm4s)
    (fun st5 m5 hWf5 hExt45 hm5 => by
      rw [wp_ret]; exact hOom hWf5 (PoolState.Extends.trans hExt04 hExt45) (by
        dsimp only [S13] at hm5; rw [bigRatSlotsAt_8 scrPtr]; unfold QuadPt2RatAt LineRatAt
        have hs := csScrub8 scrPtr hm5; fperm hs))
  intro st5 m5 hWf5 hExt45 hm5
  have hExt05 := PoolState.Extends.trans hExt04 hExt45; cs_step
  apply wp_br_mul_atRat b pt.y1
    (R := fun s => cell64 sgnPtr oldSgn ⋆ BigRat.AtRat s ptPtr pt.x0 ⋆
      BigRat.AtRat s (ptPtr + 16#64) pt.x1 ⋆ BigRat.AtRat s (ptPtr + 32#64) pt.y0 ⋆
      BigRat.AtRat s (ptPtr + 64#64) pt.rad ⋆ BigRat.AtRat s linePtr a ⋆
      BigRat.AtRat s (linePtr + 32#64) c ⋆ BigRat.AtRat s scrPtr (a * pt.x0 + b * pt.y0) ⋆
      S13 ⋆ BigRat.AtRat s (scrPtr + 64#64) c0 ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
      BigRat.AtRat s (scrPtr + 96#64) (a * pt.x1) ⋆ R) hMul hWf5 (by fperm hm5)
    (fun st6 m6 hWf6 hExt56 hm6 => by
      rw [wp_ret]; exact hOom hWf6 (PoolState.Extends.trans hExt05 hExt56) (by
        dsimp only [S13] at hm6; rw [bigRatSlotsAt_8 scrPtr]; unfold QuadPt2RatAt LineRatAt
        have hs := csScrub8 scrPtr hm6; fperm hs))
  intro st6 m6 hWf6 hExt56 hm6
  have hExt06 := PoolState.Extends.trans hExt05 hExt56; cs_step
  let c1 : Rat := a * pt.x1 + b * pt.y1
  apply wp_br_add_atRat (a * pt.x1) (b * pt.y1)
    (R := fun s => cell64 sgnPtr oldSgn ⋆ P s ⋆ L s ⋆
      BigRat.AtRat s scrPtr (a * pt.x0 + b * pt.y0) ⋆ S13 ⋆ BigRat.AtRat s (scrPtr + 64#64) c0 ⋆ R)
    hAdd hWf6 (by dsimp only [P, L]; unfold QuadPt2RatAt LineRatAt; fperm hm6)
    (fun st7 m7 hWf7 hExt67 hm7 => by
      rw [wp_ret]; exact hOom hWf7 (PoolState.Extends.trans hExt06 hExt67) (by
        dsimp only [P, L, S13] at hm7; rw [bigRatSlotsAt_8 scrPtr]
        have hs := csScrub8 scrPtr hm7; fperm hs))
  intro st7 m7 hWf7 hExt67 hm7
  have hExt07 := PoolState.Extends.trans hExt06 hExt67; cs_step
  refine ⟨fun r m' => Q r m', X, hQS _ m7 _ X ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  dsimp only [vals, Arg.val, bqQuadSgnRatSpec]
  let Rframe : PoolState → Mem 64 → Prop := fun s =>
    BigRat.AtRat s ptPtr pt.x0 ⋆ BigRat.AtRat s (ptPtr + 16#64) pt.x1 ⋆
    BigRat.AtRat s (ptPtr + 32#64) pt.y0 ⋆ BigRat.AtRat s (ptPtr + 48#64) pt.y1 ⋆
    L s ⋆ BigRat.Slot (scrPtr + 96#64) ⋆ BigRat.Slot (scrPtr + 112#64) ⋆ R
  refine ⟨st7, oldSgn, c0, c1, pt.rad, Rframe st7, hWf7, ?_, ?_⟩
  · have hs0 := CsScrubAt.scrub (p := scrPtr)
      (CsScrubAt.scrub (p := scrPtr + 112#64) (CsScrubAt.scrub (p := scrPtr + 96#64) hm7))
    dsimp only [Rframe, P, S13] at hs0 ⊢; rw [bigRatSlotsAt_4 scrPtr]
    unfold QuadPt2RatAt at hs0; fperm hs0
  intro rc sgnOut st8 m8 hrc hWf8 hExt78 hrc3
  have hExt08 := PoolState.Extends.trans hExt07 hExt78
  have hNot3 : rc ≠ 3#64 := fun h3 => hNotRadNeg (hrc3.mp h3)
  constructor
  · intro hrc1 hsgn hm8; subst hrc1
    have hm8m := csPoolMono_sep hExt78 (by fperm hm8 : (Rframe st7 ⋆ _) m8)
    have hm8f : (BiPool.At poolPtr st8 ⋆ cell64 sgnPtr sgnOut ⋆
        QuadPt2RatAt st8 ptPtr pt ⋆ LineRatAt st8 linePtr a b c ⋆
        BigRatSlotsAt scrPtr 8 ⋆ R) m8 := by
      dsimp only [Rframe, L] at hm8m
      rw [bigRatSlotsAt_4 scrPtr] at hm8m; rw [bigRatSlotsAt_8 scrPtr]; unfold QuadPt2RatAt
      have hs := CsScrubAt.scrub (p := scrPtr + 80#64)
        (CsScrubAt.scrub (p := scrPtr + 64#64) hm8m)
      fperm hs
    exact (hQ 1#64 sgnOut st8 m8 (Or.inr (Or.inl rfl)) hWf8 hExt08
      ⟨fun h => absurd h (by decide), fun h => absurd h hNotRadNeg⟩).1
      rfl (by unfold evalLineSgnQuadRat; exact hsgn) hm8f
  · intro hrcNe1 hm8
    have hrc0 : rc = 0#64 := by
      rcases hrc with rfl | rfl | rfl
      · rfl
      · exact absurd rfl hrcNe1
      · exact absurd rfl hNot3
    subst hrc0
    have hm8m := csPoolMono_sep hExt78 (by fperm hm8 : (Rframe st7 ⋆ _) m8)
    have hm8f : (BiPool.At poolPtr st8 ⋆ cell64 sgnPtr oldSgn ⋆
        QuadPt2RatAt st8 ptPtr pt ⋆ LineRatAt st8 linePtr a b c ⋆
        BigRatSlotsAt scrPtr 8 ⋆ R) m8 := by
      dsimp only [Rframe, L] at hm8m
      rw [bigRatSlotsAt_4 scrPtr] at hm8m; rw [bigRatSlotsAt_8 scrPtr]; unfold QuadPt2RatAt
      have hs := CsScrubAt.scrub (p := scrPtr + 80#64)
        (CsScrubAt.scrub (p := scrPtr + 64#64) hm8m)
      fperm hs
    exact hOom hWf8 hExt08 hm8f

/-! ## 7. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 bq_quad_sgn_rat_wp
#assert_std3 bq_solve_line_line_rat_wp
#assert_std3 bq_solve_line_circle_rat_wp
#assert_std3 bq_solve_circle_circle_rat_wp
#assert_std3 bq_eval_line_sgn_quad_rat_wp

end LeanQbe.T.Examples.BRep.Query.Proofs
