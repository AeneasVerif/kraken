/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.ConstraintsSolve
public import LeanQbe.T.Examples.BRep.Query.Spec.ConstraintsSolve
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
import LeanQbe.T.Examples.BRep.Query.Proofs.ConstraintsSolveHelpers
import LeanQbe.T.Examples.BRep.Query.Proofs.ConstraintsSolveMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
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
# FrameCalc V2.10b WP Proofs — Exact `Q[x]` Horner, Negated Remainder, Sturm, & Bisection
  (`BRep/Query/Proofs/ConstraintsSolveSturmWp.lean`)

`Γ`-parametric `FrameCalc` V2.10b (`set_option framecalc.check true`,
`set_option framecalc.foldPk true`, `<= std3`, `0` `sorry`, `100%` `#assert_std3`, `[M4]`-clean,
zero `bv_omega`, zero `sep_ac`, `fsteps_straight`/`fguard`) WP proofs for Part B (fns `6`–`9`) of
`BRep/Query/Src/ConstraintsSolve.lean` against `BRep/Query/Spec/ConstraintsSolve.lean`:
6. `bq_poly_eval_rat_wp`: exact Horner polynomial evaluation against `evalQPoly`.
7. `bq_poly_neg_rem_rat_wp`: in-place exact negated Euclidean remainder against `qPolyNegRem`.
8. `bq_sturm_variations_rat_wp`: dual-mode Sturm sign-variation count (`qSturmVarList` valid mode
   + `BREP_ERR_CERT_FAIL = 6` malformed-view rejection via `Spec.impl_or`).
9. `bq_iso_bisect_step_rat_wp`: exact midpoint bisection step + `BQ_ISO_EXACT_ROOT = 2` snap +
   `BREP_ERR_DEGENERATE = 3` against `isoBisectStepRat`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Query.Src.ConstraintsSolve
open LeanQbe.T.Examples.BRep.Query.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private FrameCalc V2.10b Word-Copy, Offset, & Pure Polynomial/Sturm Helpers -/

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st2_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v1 v2 : BitVec 64} {k : Expr Val Cont rs}
    (h1 : storeOk m i64 p) (h2 : storeOk (storeMem m i64 p v1) i64 (p + 8#64))
    (hk : wp Γ Q X k (storeMem (storeMem m i64 p v1) i64 (p + 8#64) v2)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v1) (Arg.var p)
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8, ()) }
        fun p1 => .store (t := i64) (Arg.imm v2) (Arg.var p1.1) k)) m := by
  exact ⟨h1, by fsteps_straight; exact ⟨h2, hk⟩⟩

private theorem wp_copy_br {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {dst src hn hd : BitVec 64} {k : Expr Val Cont rs}
    (hl1 : loadVal m i64 src = some hn) (hs1 : storeOk m i64 dst)
    (hl2 : loadVal (storeMem m i64 dst hn) i64 (src + 8#64) = some hd)
    (hs2 : storeOk (storeMem m i64 dst hn) i64 (dst + 8#64))
    (hk : wp Γ Q X k (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd)) :
    wp Γ Q X (.load i64 (Arg.var src) fun v1 =>
      .store (t := i64) (Arg.var v1) (Arg.var dst)
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var src, Arg.imm 8, ()) }
          fun p1 => .load i64 (Arg.var p1.1) fun v2 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var dst, Arg.imm 8, ()) }
            fun p2 => .store (t := i64) (Arg.var v2) (Arg.var p2.1) k)) m := by
  exact ⟨hn, hl1, hs1, by fsteps_straight; exact ⟨hd, hl2, by fsteps_straight; exact ⟨hs2, hk⟩⟩⟩

private theorem scr_off0 (p : BitVec 64) : p + 0#64 * (16 : BitVec 64) = p := by simp
private theorem scr_off1 (p : BitVec 64) : p + 1#64 * (16 : BitVec 64) = p + 16#64 := rfl
private theorem scr_off2 (p : BitVec 64) : p + 2#64 * (16 : BitVec 64) = p + 32#64 := rfl
private theorem scr_off3 (p : BitVec 64) : p + 3#64 * (16 : BitVec 64) = p + 48#64 := rfl

/-- Interleaved 2-word copy (`dst.num = src.num; dst.den = src.den;`) from `BigRat.AtRat st src q`
into `BigRat.Slot dst`, matching C0's exact load1/store1/load2/store2 evaluation order. -/
private theorem bigRat_copy_interleaved {st : PoolState} {dst src : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot dst ⋆ BigRat.AtRat st src q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      loadVal m i64 src = some hn ∧
      storeOk m i64 dst ∧
      loadVal (storeMem m i64 dst hn) i64 (src + 8#64) = some hd ∧
      storeOk (storeMem m i64 dst hn) i64 (dst + 8#64) ∧
      (BigRat.AtRat st dst q ⋆ BigRat.AtRat st src q ⋆ R)
        (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd) := by
  obtain ⟨hn, hd, hdn, hdd, hsrcCells⟩ := bigRat_atRat_unpack
    (by fperm hm : (BigRat.AtRat st src q ⋆ (BigRat.Slot dst ⋆ R)) m)
  have hdstSep : (BigRat.Slot dst ⋆ (cell64 src hn ⋆ cell64 (src + 8#64) hd ⋆ R)) m := by
    fperm hsrcCells
  rcases sep_iff.mp hdstSep with ⟨md, mr, hu, hdisj, ⟨w0, w1, hdw⟩, hmr⟩
  have hflat : (cell64 dst w0 ⋆ cell64 (dst + 8#64) w1 ⋆
      cell64 src hn ⋆ cell64 (src + 8#64) hd ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨md, mr, hu, hdisj, hdw, hmr⟩
    fperm h0
  have hld1 : loadVal m i64 src = some hn :=
    loadVal_cell64 (by fperm hflat : (cell64 src hn ⋆ _) m)
  obtain ⟨hok1, hm1⟩ := store_cell64 hn (by fperm hflat : (cell64 dst w0 ⋆ _) m)
  let m1 := storeMem m i64 dst hn
  have hld2 : loadVal m1 i64 (src + 8#64) = some hd :=
    loadVal_cell64 (by fperm hm1 : (cell64 (src + 8#64) hd ⋆ _) m1)
  obtain ⟨hok2, hm2⟩ := store_cell64 hd (by fperm hm1 : (cell64 (dst + 8#64) w1 ⋆ _) m1)
  let m2 := storeMem m1 i64 (dst + 8#64) hd
  have hpackSrc := bigRat_atRat_pack (st := st) (q := q) hdn hdd
    (by fperm hm2 : (cell64 src hn ⋆ cell64 (src + 8#64) hd ⋆ _) m2)
  have hpackDst := bigRat_atRat_pack (st := st) (q := q) hdn hdd
    (by fperm hpackSrc : (cell64 dst hn ⋆ cell64 (dst + 8#64) hd ⋆ _) m2)
  exact ⟨hn, hd, hld1, hok1, hld2, hok2, by fperm hpackDst⟩

/-- Interleaved 2-word copy overwriting an existing `BigRat.AtRat st dst qOld`. -/
private theorem bigRat_overwrite_copy_interleaved {st : PoolState} {dst src : BitVec 64}
    {qOld q : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.AtRat st dst qOld ⋆ BigRat.AtRat st src q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      loadVal m i64 src = some hn ∧
      storeOk m i64 dst ∧
      loadVal (storeMem m i64 dst hn) i64 (src + 8#64) = some hd ∧
      storeOk (storeMem m i64 dst hn) i64 (dst + 8#64) ∧
      (BigRat.AtRat st dst q ⋆ BigRat.AtRat st src q ⋆ R)
        (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd) := by
  have hslot := bigRat_atRat_to_slot_sep
    (by fperm hm : (BigRat.AtRat st dst qOld ⋆ (BigRat.AtRat st src q ⋆ R)) m)
  exact bigRat_copy_interleaved (by fperm hslot)

/-- Load only `.num` from `BigRat.AtRat st p q`, obtaining its `BigInt.Denotes` and zero test. -/
private theorem bigRat_atRat_load_num {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p q ⋆ R) m) :
    ∃ hn : BitVec 64,
      BigInt.Denotes st hn (BigRat.ofRat q).num ∧
      (hn = 1#64 ↔ q = 0) ∧
      loadVal m i64 p = some hn := by
  obtain ⟨hn, _, hdn, _, hld, _⟩ := bigRat_atRat_load_words hm
  exact ⟨hn, hdn, bigRat_atRat_num_zero_iff hdn, hld⟩

/-- Flat CPS combinator calling `bq_poly_eval_rat` with early-OOM exit. -/
private theorem wp_bq_poly_eval_rat {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {poolPtr outPtr coeffsPtr len xPtr scrPtr : BitVec 64}
    {st : PoolState} (coeffs : FmpqPoly) (x : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hEval : Γ.Has "bq_poly_eval_rat" bqPolyEvalRatSpec)
    (hWf : st.Wf) (hLen : coeffs.length = len.toNat) (hFit : coeffs.length < 2 ^ 56)
    (hm : (BiPool.At poolPtr st ⋆ BigRat.Slot outPtr ⋆
           BigRatArrayAt st coeffsPtr coeffs ⋆ BigRat.AtRat st xPtr x ⋆
           BigRatSlotsAt scrPtr 2 ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆ BigRat.Slot outPtr ⋆
       BigRatArrayAt st' coeffsPtr coeffs ⋆ BigRat.AtRat st' xPtr x ⋆
       BigRatSlotsAt scrPtr 2 ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' outPtr (evalQPoly coeffs x) ⋆
       BigRatArrayAt st' coeffsPtr coeffs ⋆ BigRat.AtRat st' xPtr x ⋆
       BigRatSlotsAt scrPtr 2 ⋆ R st') m' → wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bq_poly_eval_rat"
        (Arg.var poolPtr, Arg.var outPtr, Arg.var coeffsPtr, Arg.var len,
         Arg.var xPtr, Arg.var scrPtr, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  refine wp_call_nz_expr (k := fun _ => k) hEval ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, coeffs, x, R st, hWf, hLen, hFit, by fperm hm, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hOk st' m' hWf' hExt (by fperm hm1)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hFail st' m' hWf' hExt (by fperm hm1)

private theorem ptr_add_mul16 (p i : BitVec 64) :
    p + i * (16 : BitVec 64) = p + BitVec.ofNat 64 (16 * i.toNat) :=
  cs_ptr_add_mul16 p i

private theorem ptr_add_mul8 (p i : BitVec 64) :
    p + i * (8 : BitVec 64) = p + BitVec.ofNat 64 (8 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]

private theorem bv_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp

private theorem load_array64_getElem {p : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (hm : (array64 p xs ⋆ R) m) :
    loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (xs[i]'hi) := by
  have hsp : xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := by
    rw [List.append_assoc, show [xs[i]'hi] ++ xs.drop (i + 1) = xs.drop i from
      (List.drop_eq_getElem_cons hi).symm, List.take_append_drop]
  have htLen : (xs.take i).length = i := List.length_take_of_le (by omega)
  rw [hsp, array64_append, array64_append, List.length_append, htLen,
    List.length_singleton] at hm
  simp only [array64, sep_emp] at hm
  exact loadVal_cell64 (by fperm hm : (cell64 (p + BitVec.ofNat 64 (8 * i)) (xs[i]'hi) ⋆ _) m)

/-! ## 2. Function 6: `bq_poly_eval_rat_wp` -/

/-- `Γ`-parametric FrameCalc V2.8 WP proof for `bq_poly_eval_rat` (exact Horner evaluation in
`Q[x]` against `evalQPoly`). -/
public theorem bq_poly_eval_rat_wp (Γ : Env)
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec) :
    ∀ xs m Q X, bqPolyEvalRatSpec xs m Q X →
      Func.wp Γ bq_poly_eval_rat.body xs m Q X := by
  dsimp [bq_poly_eval_rat]
  rintro ⟨poolPtr, outPtr, coeffsPtr, len, xPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, coeffs, x, R, hStWf, hLen, hFit, hm, hQ⟩
  dsimp only [Func.wp, bq_poly_eval_rat_body]
  fguard => hLen0 hLenNe0
  · fsteps_straight
    have hNil : coeffs = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [hLen, hLen0]; rfl
    obtain ⟨hst1, hst2, hmZ⟩ := bigRat_slot_write_zero (st := st)
      (fperm% hm : (BigRat.Slot outPtr ⋆ _) m)
    refine wp_st2_imm hst1 hst2 ?_; fsteps_straight
    have hEv0 : evalQPoly coeffs x = 0 := by rw [hNil]; rfl
    rw [← hEv0] at hmZ
    exact (hQ 1#64 st _ (Or.inr rfl) hStWf (PoolState.Extends.refl st)).1 rfl (fperm% hmZ)
  · fsteps_straight
    have hLenPos : 0 < coeffs.length := by
      have h0 : len.toNat ≠ 0 := fun h => hLenNe0 (BitVec.eq_of_toNat_eq h)
      omega
    have hI0 : (len - 1#64).toNat = coeffs.length - 1 := by
      rw [bv_sub1_toNat (by omega), hLen]
    have hI0Lt : (len - 1#64).toNat < coeffs.length := by omega
    rw [bigRatSlotsAt_2 scrPtr] at hm
    have hFoc0 := cs_bigRatArrayAt_focus hI0Lt
      (fperm% hm : (BigRatArrayAt st coeffsPtr coeffs ⋆ _) m)
    obtain ⟨hn0, hd0, hld0, hst0, hld1, hst1, hmInit⟩ := bigRat_copy_interleaved
      (fperm% hFoc0 : (BigRat.Slot scrPtr ⋆
        BigRat.AtRat st (coeffsPtr + BitVec.ofNat 64 (16 * (len - 1#64).toNat))
          (coeffs[(len - 1#64).toNat]'hI0Lt) ⋆ _) m)
    have hRe0 := cs_bigRatArrayAt_unfocus (p := coeffsPtr) hI0Lt
      (fperm% hmInit : (BigRat.AtRat st (coeffsPtr + BitVec.ofNat 64 (16 * (len - 1#64).toNat))
          (coeffs[(len - 1#64).toNat]'hI0Lt) ⋆
        (BigRatArrayAt st coeffsPtr (coeffs.take (len - 1#64).toNat) ⋆
         BigRatArrayAt st _ (coeffs.drop ((len - 1#64).toNat + 1)) ⋆ _)) _)
    rw [List.set_getElem_self] at hRe0
    have hDrop0 : coeffs[(len - 1#64).toNat]'hI0Lt =
        evalQPoly (coeffs.drop (len - 1#64).toNat) x := by
      have hLast := evalQPoly_drop_last coeffs x hLenPos
      have hEqIdx : (len - 1#64).toNat = coeffs.length - 1 := hI0
      simpa [hEqIdx] using hLast.symm
    rw [hDrop0] at hRe0
    dsimp only; rw [ptr_add_mul16]
    refine wp_ld hld0 ?_; fsteps_straight; rw [scr_off0]; refine wp_st hst0 ?_
    fsteps_straight; dsimp only; rw [ptr_add_mul16]; refine wp_ld hld1 ?_
    fsteps_straight; dsimp only; rw [scr_off0]; refine wp_st hst1 ?_; fsteps_straight
    let m0 := storeMem (storeMem m i64 scrPtr hn0) i64 (scrPtr + 8#64) hd0
    apply wp_loop_vars1 (t1 := i64) (μ := fun i : BitVec 64 => i.toNat)
      (Inv := fun (i : BitVec 64) ml =>
        i.toNat < coeffs.length ∧
        ∃ stCur : PoolState, stCur.Wf ∧ st.Extends stCur ∧
          (BiPool.At poolPtr stCur ⋆ BigRat.Slot outPtr ⋆
           BigRatArrayAt stCur coeffsPtr coeffs ⋆ BigRat.AtRat stCur xPtr x ⋆
           BigRat.AtRat stCur scrPtr (evalQPoly (coeffs.drop i.toNat) x) ⋆
           BigRat.Slot (scrPtr + 16#64) ⋆ R) ml)
    · intro _ i ml ih ⟨hiLt, stCur, hStCurWf, hStCurExt, hmL⟩
      fguard => hPos hNotPos
      · fsteps_straight
        have hiPos : 0 < i.toNat := by c0_grind
        have hiSub : (i - 1#64).toNat = i.toNat - 1 := bv_sub1_toNat hiPos
        have hiSubLt : (i - 1#64).toNat < coeffs.length := by omega
        have hiEq : (i - 1#64).toNat + 1 = i.toNat := by omega
        dsimp only; rw [scr_off1]
        have hOomMul : ∀ st' m', st'.Wf → stCur.Extends st' →
            (BiPool.At poolPtr st' ⋆ BigRat.Slot (scrPtr + 16#64) ⋆
             BigRat.AtRat st' scrPtr (evalQPoly (coeffs.drop i.toNat) x) ⋆
             BigRat.AtRat st' xPtr x ⋆
             (BigRat.Slot outPtr ⋆ BigRatArrayAt st' coeffsPtr coeffs ⋆ R)) m' →
            Q (0#64, ()) m' := by
          intro st' m' hWf' hExt' hm'
          have hSc := csScrub2 scrPtr hm'
          exact (hQ 0#64 st' m' (Or.inl rfl) hWf' (PoolState.Extends.trans hStCurExt hExt')).2
            rfl (by rw [bigRatSlotsAt_2 scrPtr]; fperm hSc)
        refine wp_br_mul_atRat (R := fun st' => BigRat.Slot outPtr ⋆
            BigRatArrayAt st' coeffsPtr coeffs ⋆ R)
          (evalQPoly (coeffs.drop i.toNat) x) x hMul hStCurWf
          (fperm% hmL) (fun st' m' hWf' hExt' hm' => hOomMul st' m' hWf' hExt' hm') ?_
        intro st1 m1 hWf1 hExt1 hm1
        have hExt01 := PoolState.Extends.trans hStCurExt hExt1
        have hFoc1 := cs_bigRatArrayAt_focus hiSubLt
          (fperm% hm1 : (BigRatArrayAt st1 coeffsPtr coeffs ⋆ _) m1)
        have hSlot0 := bigRat_atRat_to_slot_sep
          (fperm% hFoc1 : (BigRat.AtRat st1 scrPtr _ ⋆ _) m1)
        fsteps_straight; dsimp only; rw [scr_off1, ptr_add_mul16]
        let Radd : PoolState → Mem 64 → Prop := fun st' =>
          BigRat.Slot outPtr ⋆ BigRat.AtRat st' xPtr x ⋆
          BigRatArrayAt st' coeffsPtr (coeffs.take (i - 1#64).toNat) ⋆
          BigRatArrayAt st' (coeffsPtr + BitVec.ofNat 64 (16 * ((i - 1#64).toNat + 1)))
            (coeffs.drop ((i - 1#64).toNat + 1)) ⋆ R
        haveI : CsPoolMono Radd := ⟨fun _ _ _ hExt h => by
          fsep_apply! [BigRat.AtRat.mono hExt, bigRatArrayAt_mono hExt] at h; fperm h⟩
        refine wp_br_add_atRat (R := Radd)
          (evalQPoly (coeffs.drop i.toNat) x * x) (coeffs[(i - 1#64).toNat]'hiSubLt)
          hAdd hWf1 (fperm% hSlot0) ?_ ?_
        · intro st2 m2 hWf2 hExt2 hm2
          have hRe2 := cs_bigRatArrayAt_unfocus hiSubLt
            (fperm% hm2 : (BigRat.AtRat st2 _ (coeffs[(i - 1#64).toNat]'hiSubLt) ⋆
              (BigRatArrayAt st2 coeffsPtr (coeffs.take (i - 1#64).toNat) ⋆
               BigRatArrayAt st2 _ (coeffs.drop ((i - 1#64).toNat + 1)) ⋆ _)) m2)
          rw [List.set_getElem_self] at hRe2
          have hSc := csScrub2 scrPtr hRe2
          exact (hQ 0#64 st2 m2 (Or.inl rfl) hWf2 (PoolState.Extends.trans hExt01 hExt2)).2
            rfl (by rw [bigRatSlotsAt_2 scrPtr]; fperm hSc)
        · intro st2 m2 hWf2 hExt2 hm2
          have hRe2 := cs_bigRatArrayAt_unfocus hiSubLt
            (fperm% hm2 : (BigRat.AtRat st2 _ (coeffs[(i - 1#64).toNat]'hiSubLt) ⋆
              (BigRatArrayAt st2 coeffsPtr (coeffs.take (i - 1#64).toNat) ⋆
               BigRatArrayAt st2 _ (coeffs.drop ((i - 1#64).toNat + 1)) ⋆ _)) m2)
          rw [List.set_getElem_self] at hRe2
          have hSc1 := bigRat_atRat_to_slot_sep
            (fperm% hRe2 : (BigRat.AtRat st2 (scrPtr + 16#64) _ ⋆ _) m2)
          have hHorn : evalQPoly (coeffs.drop i.toNat) x * x + coeffs[(i - 1#64).toNat]'hiSubLt =
              evalQPoly (coeffs.drop (i - 1#64).toNat) x := by
            rw [← hiEq]; exact evalQPoly_drop_step coeffs x hiSubLt
          rw [hHorn] at hSc1
          fsteps_straight
          exact ih (i - 1#64) m2 (by omega)
            ⟨hiSubLt, st2, hWf2, PoolState.Extends.trans hExt01 hExt2, fperm% hSc1⟩
      · fsteps_straight
        have hi0 : i.toNat = 0 := by c0_grind
        rw [hi0, evalQPoly_drop_zero] at hmL
        obtain ⟨hnF, hdF, hldF0, hstF0, hldF1, hstF1, hmF⟩ := bigRat_copy_interleaved
          (fperm% hmL : (BigRat.Slot outPtr ⋆ BigRat.AtRat stCur scrPtr (evalQPoly coeffs x) ⋆
            _) ml)
        dsimp only; rw [scr_off0]; refine wp_ld hldF0 ?_; fsteps_straight
        refine wp_st hstF0 ?_; fsteps_straight; dsimp only; rw [scr_off0]
        refine wp_ld hldF1 ?_; fsteps_straight; refine wp_st hstF1 ?_; fsteps_straight
        have hSc := csScrub2 scrPtr hmF
        exact (hQ 1#64 stCur _ (Or.inr rfl) hStCurWf hStCurExt).1 rfl
          (by rw [bigRatSlotsAt_2 scrPtr]; fperm hSc)
    · intro J hJ
      fsteps_straight
      exact hJ (len - 1#64) m0 ⟨hI0Lt, st, hStWf, PoolState.Extends.refl st, fperm% hRe0⟩

/-! ## 3. Function 9: `bq_iso_bisect_step_rat_wp` -/

private theorem ratSgn_eq_iff_neg_flag {u v : Rat} (hu : u ≠ 0) (hv : v ≠ 0) :
    (if u < 0 then (1#64 : BitVec 64) else 0#64) = (if v < 0 then 1#64 else 0#64) ↔
      ratSgn u = ratSgn v := by
  by_cases h1 : u < 0 <;> by_cases h2 : v < 0
  · simp only [h1, h2, ↓reduceIte]
    rw [(ratSgn_eq_neg_one_iff u).mpr h1, (ratSgn_eq_neg_one_iff v).mpr h2]; simp
  · simp only [h1, h2, ↓reduceIte]
    have hvpos : 0 < v := by grind
    rw [(ratSgn_eq_neg_one_iff u).mpr h1, (ratSgn_eq_one_iff v).mpr hvpos]
    constructor <;> intro h <;> first | exact absurd h (by decide) | omega
  · simp only [h1, h2, ↓reduceIte]
    have hupos : 0 < u := by grind
    rw [(ratSgn_eq_one_iff u).mpr hupos, (ratSgn_eq_neg_one_iff v).mpr h2]
    constructor <;> intro h <;> first | exact absurd h (by decide) | omega
  · simp only [h1, h2, ↓reduceIte]
    have hupos : 0 < u := by grind
    have hvpos : 0 < v := by grind
    rw [(ratSgn_eq_one_iff u).mpr hupos, (ratSgn_eq_one_iff v).mpr hvpos]; simp

/-- `Γ`-parametric FrameCalc V2.8 WP proof for `bq_iso_bisect_step_rat` (exact midpoint bisection
step + `BQ_ISO_EXACT_ROOT = 2` snap + `BREP_ERR_DEGENERATE = 3` against `isoBisectStepRat`). -/
public theorem bq_iso_bisect_step_rat_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec)
    (hEval : Γ.Has "bq_poly_eval_rat" bqPolyEvalRatSpec) :
    ∀ xs m Q X, bqIsoBisectStepRatSpec xs m Q X →
      Func.wp Γ bq_iso_bisect_step_rat.body xs m Q X := by
  dsimp [bq_iso_bisect_step_rat]
  rintro ⟨poolPtr, loPtr, hiPtr, coeffsPtr, len, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, lo, hi, coeffs, R, hStWf, hLen, hFit, hm, hQ⟩
  have hOom : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' loPtr lo ⋆ BigRat.AtRat st' hiPtr hi ⋆
       BigRatArrayAt st' coeffsPtr coeffs ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m' →
      Q (0#64, ()) m' := fun st' m' hWf' hExt' hm' =>
    (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt' (fun h => absurd rfl h)).2.2 (Or.inl rfl) hm'
  have hDeg : ∀ st' m', st'.Wf → st.Extends st' → isoBisectStepRat coeffs lo hi = .degenerate →
      (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' loPtr lo ⋆ BigRat.AtRat st' hiPtr hi ⋆
       BigRatArrayAt st' coeffsPtr coeffs ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m' →
      Q (3#64, ()) m' := fun st' m' hWf' hExt' hStep hm' =>
    (hQ 3#64 st' m' (Or.inr (Or.inr (Or.inr rfl))) hWf' hExt'
      (fun _ => by rw [hStep])).2.2 (Or.inr rfl) hm'
  have hExact : ∀ (r : Rat) st' m', st'.Wf → st.Extends st' →
      isoBisectStepRat coeffs lo hi = .exactRoot r →
      (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' loPtr r ⋆ BigRat.AtRat st' hiPtr r ⋆
       BigRatArrayAt st' coeffsPtr coeffs ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m' →
      Q (2#64, ()) m' := fun r st' m' hWf' hExt' hStep hm' =>
    (hQ 2#64 st' m' (Or.inr (Or.inr (Or.inl rfl))) hWf' hExt'
      (fun _ => by rw [hStep])).2.1 rfl r hStep hm'
  have hNarrow : ∀ (lo' hi' : Rat) st' m', st'.Wf → st.Extends st' →
      isoBisectStepRat coeffs lo hi = .narrowed lo' hi' →
      (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' loPtr lo' ⋆ BigRat.AtRat st' hiPtr hi' ⋆
       BigRatArrayAt st' coeffsPtr coeffs ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m' →
      Q (1#64, ()) m' := fun lo' hi' st' m' hWf' hExt' hStep hm' =>
    (hQ 1#64 st' m' (Or.inr (Or.inl rfl)) hWf' hExt'
      (fun _ => by rw [hStep])).1 rfl lo' hi' hStep hm'
  have h48_16 : scrPtr + 48#64 + 16#64 = scrPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  rw [bigRatSlotsAt_6 scrPtr] at hm
  dsimp only [Func.wp, bq_iso_bisect_step_rat_body]
  -- Step 1: scr[0] = hi - lo
  refine wp_br_sub_atRat (R := fun st' => BigRatArrayAt st' coeffsPtr coeffs ⋆
      BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
      BigRat.Slot (scrPtr + 48#64) ⋆ BigRat.Slot (scrPtr + 64#64) ⋆
      BigRat.Slot (scrPtr + 80#64) ⋆ R) hi lo hSub hStWf (fperm% hm)
    (fun st1 m1 hWf1 hExt1 hm1 => hOom st1 m1 hWf1 hExt1
      (by rw [bigRatSlotsAt_6 scrPtr]; fperm hm1)) ?_
  intro st1 m1 hWf1 hExt1 hm1
  obtain ⟨hnD, hdnD, hD0Iff, hldD⟩ := bigRat_atRat_load_num
    (fperm% hm1 : (BigRat.AtRat st1 scrPtr (hi - lo) ⋆ _) m1)
  fsteps_straight; dsimp only; rw [scr_off0]; refine wp_ld hldD ?_
  fguard => hD0 hDNe
  · fsteps_straight
    have hLe : hi ≤ lo := by have := hD0Iff.mp hD0; grind
    have hStep : isoBisectStepRat coeffs lo hi = .degenerate := by
      unfold isoBisectStepRat; simp [hLe]
    have hSc := csScrub6 scrPtr hm1
    exact hDeg st1 m1 hWf1 hExt1 hStep (by rw [bigRatSlotsAt_6 scrPtr]; fperm hSc)
  · have hDiffNe : hi - lo ≠ 0 := fun h => hDNe (hD0Iff.mpr h)
    fsteps_straight; dsimp only; rw [scr_off0]; refine wp_ld hldD ?_
    refine wp_bi_is_neg_rat hIsNeg hWf1 hdnD (fperm% hm1) ?_
    intro rD hrDEq hrD1 _
    fguard => hNegNe hNeg0
    · fsteps_straight
      have hNeg1 : rD = 1#64 := by rw [hrDEq] at hNegNe ⊢; split at hNegNe <;> simp_all
      have hLe : hi ≤ lo := by have := hrD1.mp hNeg1; grind
      have hStep : isoBisectStepRat coeffs lo hi = .degenerate := by
        unfold isoBisectStepRat; simp [hLe]
      have hSc := csScrub6 scrPtr hm1
      exact hDeg st1 m1 hWf1 hExt1 hStep (by rw [bigRatSlotsAt_6 scrPtr]; fperm hSc)
    · have hNotLe : ¬ hi ≤ lo := by
        have hNn : 0 ≤ hi - lo := by
          rw [hrDEq] at hNeg0; split at hNeg0
          · exact absurd hNeg0 (by decide)
          · grind
        grind
      -- Step 2: scr[0] = evalQPoly coeffs lo (using scr + 3 as 2-slot scratch)
      have hScr0Slot := bigRat_atRat_to_slot_sep
        (fperm% hm1 : (BigRat.AtRat st1 scrPtr _ ⋆ _) m1)
      have hEvalScr : (BigRatSlotsAt (scrPtr + 48#64) 2 ⋆
          (BiPool.At poolPtr st1 ⋆ BigRat.Slot scrPtr ⋆ BigRatArrayAt st1 coeffsPtr coeffs ⋆
           BigRat.AtRat st1 loPtr lo ⋆ BigRat.AtRat st1 hiPtr hi ⋆
           BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
           BigRat.Slot (scrPtr + 80#64) ⋆ R)) m1 := by
        rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16]; fperm hScr0Slot
      fsteps_straight; dsimp only; rw [scr_off3]
      refine wp_bq_poly_eval_rat
        (R := fun st' => BigRat.AtRat st' hiPtr hi ⋆ BigRat.Slot (scrPtr + 16#64) ⋆
          BigRat.Slot (scrPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
        coeffs lo hEval hWf1 hLen hFit (fperm% hEvalScr) ?_ ?_
      · intro st2 m2 hWf2 hExt2 hm2
        rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16] at hm2
        exact hOom st2 m2 hWf2 (PoolState.Extends.trans hExt1 hExt2)
          (by rw [bigRatSlotsAt_6 scrPtr]; fperm hm2)
      · intro st2 m2 hWf2 hExt2 hm2
        have hExt02 := PoolState.Extends.trans hExt1 hExt2
        obtain ⟨hnLo, hdnLo, hLo0Iff, hldLo⟩ := bigRat_atRat_load_num
          (fperm% hm2 : (BigRat.AtRat st2 scrPtr (evalQPoly coeffs lo) ⋆ _) m2)
        fsteps_straight; dsimp only; rw [scr_off0]; refine wp_ld hldLo ?_
        fguard => hLo0 hLoNe
        · fsteps_straight
          have hvlo0 : evalQPoly coeffs lo = 0 := hLo0Iff.mp hLo0
          have hStep : isoBisectStepRat coeffs lo hi = .exactRoot lo := by
            unfold isoBisectStepRat; simp [hNotLe, hvlo0]
          obtain ⟨hcn, hcd, hl1, hs1, hl2, hs2, hmCp⟩ := bigRat_overwrite_copy_interleaved
            (fperm% hm2 : (BigRat.AtRat st2 hiPtr hi ⋆ BigRat.AtRat st2 loPtr lo ⋆ _) m2)
          refine wp_copy_br hl1 hs1 hl2 hs2 ?_; fsteps_straight
          rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16] at hmCp
          have hSc := csScrub6 scrPtr hmCp
          exact hExact lo st2 _ hWf2 hExt02 hStep (by rw [bigRatSlotsAt_6 scrPtr]; fperm hSc)
        · have hvloNe : evalQPoly coeffs lo ≠ 0 := fun h => hLoNe (hLo0Iff.mpr h)
          fsteps_straight; dsimp only; rw [scr_off0]; refine wp_ld hldLo ?_
          refine wp_bi_is_neg_rat hIsNeg hWf2 hdnLo (fperm% hm2) ?_
          intro sloNeg hSloEq _ _
          -- Step 3: scr[1] = evalQPoly coeffs hi
          fsteps_straight; dsimp only; rw [scr_off1, scr_off3]
          refine wp_bq_poly_eval_rat
            (R := fun st' => BigRat.AtRat st' loPtr lo ⋆
              BigRat.AtRat st' scrPtr (evalQPoly coeffs lo) ⋆
              BigRat.Slot (scrPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
            coeffs hi hEval hWf2 hLen hFit (fperm% hm2) ?_ ?_
          · intro st3 m3 hWf3 hExt3 hm3
            rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16] at hm3
            have hSc := csScrub6 scrPtr hm3
            exact hOom st3 m3 hWf3 (PoolState.Extends.trans hExt02 hExt3)
              (by rw [bigRatSlotsAt_6 scrPtr]; fperm hSc)
          · intro st3 m3 hWf3 hExt3 hm3
            have hExt03 := PoolState.Extends.trans hExt02 hExt3
            obtain ⟨hnHi, hdnHi, hHi0Iff, hldHi⟩ := bigRat_atRat_load_num
              (fperm% hm3 : (BigRat.AtRat st3 (scrPtr + 16#64) (evalQPoly coeffs hi) ⋆ _) m3)
            fsteps_straight; dsimp only; rw [scr_off1]; refine wp_ld hldHi ?_
            fguard => hHi0 hHiNe
            · fsteps_straight
              have hvhi0 : evalQPoly coeffs hi = 0 := hHi0Iff.mp hHi0
              have hStep : isoBisectStepRat coeffs lo hi = .exactRoot hi := by
                unfold isoBisectStepRat; simp [hNotLe, hvloNe, hvhi0]
              obtain ⟨hcn, hcd, hl1, hs1, hl2, hs2, hmCp⟩ := bigRat_overwrite_copy_interleaved
                (fperm% hm3 : (BigRat.AtRat st3 loPtr lo ⋆ BigRat.AtRat st3 hiPtr hi ⋆ _) m3)
              refine wp_copy_br hl1 hs1 hl2 hs2 ?_; fsteps_straight
              rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16] at hmCp
              have hSc := csScrub6 scrPtr hmCp
              exact hExact hi st3 _ hWf3 hExt03 hStep (by rw [bigRatSlotsAt_6 scrPtr]; fperm hSc)
            · have hvhiNe : evalQPoly coeffs hi ≠ 0 := fun h => hHiNe (hHi0Iff.mpr h)
              fsteps_straight; dsimp only; rw [scr_off1]; refine wp_ld hldHi ?_
              refine wp_bi_is_neg_rat hIsNeg hWf3 hdnHi (fperm% hm3) ?_
              intro shiNeg hShiEq _ _
              fguard => hSameSgn hOppSgn
              · fsteps_straight
                have hRatSame : ratSgn (evalQPoly coeffs lo) = ratSgn (evalQPoly coeffs hi) :=
                  (ratSgn_eq_iff_neg_flag hvloNe hvhiNe).mp (by rw [← hSloEq, ← hShiEq, hSameSgn])
                have hStep : isoBisectStepRat coeffs lo hi = .degenerate := by
                  unfold isoBisectStepRat; simp [hNotLe, hvloNe, hvhiNe, hRatSame]
                rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16] at hm3
                have hSc := csScrub6 scrPtr hm3
                exact hDeg st3 m3 hWf3 hExt03 hStep (by rw [bigRatSlotsAt_6 scrPtr]; fperm hSc)
              · fsteps_straight
                have hRatOpp : ratSgn (evalQPoly coeffs lo) ≠ ratSgn (evalQPoly coeffs hi) :=
                  fun h => hOppSgn (by
                    rw [hSloEq, hShiEq]
                    exact (ratSgn_eq_iff_neg_flag hvloNe hvhiNe).mpr h)
                -- Step 4: scr[0] = lo + hi, scr[1] = 2, scr[2] = (lo + hi) / 2
                have hm3S := csScrub2 scrPtr hm3
                refine wp_br_add_atRat
                  (R := fun st' => BigRatArrayAt st' coeffsPtr coeffs ⋆
                    BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
                    BigRatSlotsAt (scrPtr + 48#64) 2 ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
                  lo hi hAdd hWf3 (fperm% hm3S) ?_ ?_
                · intro st4 m4 hWf4 hExt4 hm4
                  rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16] at hm4
                  exact hOom st4 m4 hWf4 (PoolState.Extends.trans hExt03 hExt4)
                    (by rw [bigRatSlotsAt_6 scrPtr]; fperm hm4)
                · intro st4 m4 hWf4 hExt4 hm4
                  have hExt04 := PoolState.Extends.trans hExt03 hExt4
                  obtain ⟨hst2a, hst2b, hmTwo⟩ := bigRat_slot_write_two (st := st4)
                    (fperm% hm4 : (BigRat.Slot (scrPtr + 16#64) ⋆ _) m4)
                  fsteps_straight; dsimp only; rw [scr_off1]; refine wp_st_imm hst2a ?_
                  fsteps_straight; dsimp only; rw [scr_off1]; refine wp_st_imm hst2b ?_
                  fsteps_straight; dsimp only; rw [scr_off2, scr_off1]
                  refine wp_br_div_atRat
                    (R := fun st' => BigRat.AtRat st' loPtr lo ⋆ BigRat.AtRat st' hiPtr hi ⋆
                      BigRatArrayAt st' coeffsPtr coeffs ⋆
                      BigRatSlotsAt (scrPtr + 48#64) 2 ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
                    (lo + hi) 2 hDiv hWf4 (fperm% hmTwo) ?_ ?_
                  · intro st5 m5 hWf5 hExt5 hm5
                    rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16] at hm5
                    have hSc := csScrub6 scrPtr hm5
                    exact hOom st5 m5 hWf5 (PoolState.Extends.trans hExt04 hExt5)
                      (by rw [bigRatSlotsAt_6 scrPtr]; fperm hSc)
                  · intro st5 m5 hWf5 hExt5 _ hm5
                    have hExt05 := PoolState.Extends.trans hExt04 hExt5
                    let mid : Rat := (lo + hi) / (2 : Rat)
                    have hm5S := csScrub2 scrPtr hm5
                    fsteps_straight; dsimp only; rw [scr_off2, scr_off3]
                    -- Step 5: scr[0] = evalQPoly coeffs mid
                    refine wp_bq_poly_eval_rat
                      (R := fun st' => BigRat.AtRat st' loPtr lo ⋆ BigRat.AtRat st' hiPtr hi ⋆
                        BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
                      coeffs mid hEval hWf5 hLen hFit (fperm% hm5S) ?_ ?_
                    · intro st6 m6 hWf6 hExt6 hm6
                      rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16] at hm6
                      have hSc := csScrub6 scrPtr hm6
                      exact hOom st6 m6 hWf6 (PoolState.Extends.trans hExt05 hExt6)
                        (by rw [bigRatSlotsAt_6 scrPtr]; fperm hSc)
                    · intro st6 m6 hWf6 hExt6 hm6
                      have hExt06 := PoolState.Extends.trans hExt05 hExt6
                      obtain ⟨hnMid, hdnMid, hMid0Iff, hldMid⟩ := bigRat_atRat_load_num
                        (fperm% hm6 : (BigRat.AtRat st6 scrPtr (evalQPoly coeffs mid) ⋆ _) m6)
                      fsteps_straight; dsimp only; rw [scr_off0]; refine wp_ld hldMid ?_
                      fguard => hMid0 hMidNe
                      · fsteps_straight
                        have hvm0 : evalQPoly coeffs mid = 0 := hMid0Iff.mp hMid0
                        have hStep : isoBisectStepRat coeffs lo hi = .exactRoot mid := by
                          unfold isoBisectStepRat; simp [hNotLe, hvloNe, hvhiNe, hRatOpp, mid, hvm0]
                        obtain ⟨cn1, cd1, l1, s1, l2, s2, hmC1⟩ :=
                          bigRat_overwrite_copy_interleaved
                            (fperm% hm6 : (BigRat.AtRat st6 loPtr lo ⋆
                              BigRat.AtRat st6 (scrPtr + 32#64) mid ⋆ _) m6)
                        obtain ⟨cn2, cd2, l3, s3, l4, s4, hmC2⟩ :=
                          bigRat_overwrite_copy_interleaved
                            (fperm% hmC1 : (BigRat.AtRat st6 hiPtr hi ⋆
                              BigRat.AtRat st6 (scrPtr + 32#64) mid ⋆ _) _)
                        dsimp only; rw [scr_off2]; refine wp_ld l1 ?_; fsteps_straight
                        refine wp_st s1 ?_; fsteps_straight; dsimp only; rw [scr_off2]
                        refine wp_ld l2 ?_; fsteps_straight; refine wp_st s2 ?_; fsteps_straight
                        dsimp only; rw [scr_off2]; refine wp_ld l3 ?_; fsteps_straight
                        refine wp_st s3 ?_; fsteps_straight; dsimp only; rw [scr_off2]
                        refine wp_ld l4 ?_; fsteps_straight; refine wp_st s4 ?_; fsteps_straight
                        rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16] at hmC2
                        have hSc := csScrub6 scrPtr hmC2
                        exact hExact mid st6 _ hWf6 hExt06 hStep
                          (by rw [bigRatSlotsAt_6 scrPtr]; fperm hSc)
                      · have hvmNe : evalQPoly coeffs mid ≠ 0 := fun h => hMidNe (hMid0Iff.mpr h)
                        fsteps_straight; dsimp only; rw [scr_off0]; refine wp_ld hldMid ?_
                        refine wp_bi_is_neg_rat hIsNeg hWf6 hdnMid (fperm% hm6) ?_
                        intro smidNeg hSmidEq _ _
                        fsteps_straight
                        let lo' := if ratSgn (evalQPoly coeffs mid) = ratSgn (evalQPoly coeffs lo)
                          then mid else lo
                        let hi' := if ratSgn (evalQPoly coeffs mid) = ratSgn (evalQPoly coeffs lo)
                          then hi else mid
                        have hStep : isoBisectStepRat coeffs lo hi = .narrowed lo' hi' := by
                          unfold isoBisectStepRat
                          dsimp only [lo', hi', mid] at hvmNe ⊢
                          simp only [hNotLe, hvloNe, hvhiNe, hRatOpp, hvmNe, ↓reduceIte]
                          split <;> rfl
                        apply wp_join0
                          (P := fun mJ =>
                            (BiPool.At poolPtr st6 ⋆ BigRat.AtRat st6 loPtr lo' ⋆
                             BigRat.AtRat st6 hiPtr hi' ⋆ BigRatArrayAt st6 coeffsPtr coeffs ⋆
                             BigRatSlotsAt scrPtr 6 ⋆ R) mJ)
                        · intro _ mJ hmJ
                          fsteps_straight
                          exact hNarrow lo' hi' st6 mJ hWf6 hExt06 hStep hmJ
                        · intro _ hJoin
                          fguard => hSameLo hDiffLo
                          · fsteps_straight
                            have hEqSgn : ratSgn (evalQPoly coeffs mid) =
                                ratSgn (evalQPoly coeffs lo) :=
                              (ratSgn_eq_iff_neg_flag hvmNe hvloNe).mp
                                (by rw [← hSmidEq, ← hSloEq, hSameLo])
                            obtain ⟨cn1, cd1, l1, s1, l2, s2, hmC1⟩ :=
                              bigRat_overwrite_copy_interleaved
                                (fperm% hm6 : (BigRat.AtRat st6 loPtr lo ⋆
                                  BigRat.AtRat st6 (scrPtr + 32#64) mid ⋆ _) m6)
                            dsimp only; rw [scr_off2]; refine wp_ld l1 ?_; fsteps_straight
                            refine wp_st s1 ?_; fsteps_straight; dsimp only; rw [scr_off2]
                            refine wp_ld l2 ?_; fsteps_straight; refine wp_st s2 ?_; fsteps_straight
                            rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16] at hmC1
                            have hSc := csScrub6 scrPtr hmC1
                            have hlo' : lo' = mid := by dsimp only [lo']; simp [hEqSgn]
                            have hhi' : hi' = hi := by dsimp only [hi']; simp [hEqSgn]
                            rw [← hlo', ← hhi'] at hSc
                            exact hJoin _ (by rw [bigRatSlotsAt_6 scrPtr]; fperm hSc)
                          · fsteps_straight
                            have hNeSgn : ratSgn (evalQPoly coeffs mid) ≠
                                ratSgn (evalQPoly coeffs lo) :=
                              fun h => hDiffLo (by
                                rw [hSmidEq, hSloEq]
                                exact (ratSgn_eq_iff_neg_flag hvmNe hvloNe).mpr h)
                            obtain ⟨cn1, cd1, l1, s1, l2, s2, hmC1⟩ :=
                              bigRat_overwrite_copy_interleaved
                                (fperm% hm6 : (BigRat.AtRat st6 hiPtr hi ⋆
                                  BigRat.AtRat st6 (scrPtr + 32#64) mid ⋆ _) m6)
                            dsimp only; rw [scr_off2]; refine wp_ld l1 ?_; fsteps_straight
                            refine wp_st s1 ?_; fsteps_straight; dsimp only; rw [scr_off2]
                            refine wp_ld l2 ?_; fsteps_straight; refine wp_st s2 ?_; fsteps_straight
                            rw [bigRatSlotsAt_2 (scrPtr + 48#64), h48_16] at hmC1
                            have hSc := csScrub6 scrPtr hmC1
                            have hlo' : lo' = lo := by dsimp only [lo']; simp [hNeSgn]
                            have hhi' : hi' = mid := by dsimp only [hi']; simp [hNeSgn]
                            rw [← hlo', ← hhi'] at hSc
                            exact hJoin _ (by rw [bigRatSlotsAt_6 scrPtr]; fperm hSc)

/-! ## 4. Function 8: `bq_sturm_variations_rat_wp` -/

private theorem sturmChainRowsAt_mono {st st' : PoolState} (hExt : st.Extends st')
    {stride : Nat} :
    ∀ {p : BitVec 64} {polys : List FmpqPoly} {m : Mem 64},
      SturmChainRowsAt st stride p polys m → SturmChainRowsAt st' stride p polys m
  | _, [], _, hm => hm
  | _, _ :: _, _, ⟨hle, hsep⟩ => by
    refine ⟨hle, ?_⟩
    rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
    rcases sep_iff.mp h1 with ⟨m11, m12, hu1, hd1, h11, h12⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨m11, m12, hu1, hd1, bigRatArrayAt_mono hExt h11, h12⟩,
      sturmChainRowsAt_mono hExt h2⟩

private instance csPoolMonoSturmRows (stride : Nat) (p : BitVec 64) (polys : List FmpqPoly) :
    CsPoolMono (fun st => SturmChainRowsAt st stride p polys) :=
  ⟨fun _ _ _ hExt h => sturmChainRowsAt_mono hExt h⟩

private theorem sturmChainRowsAt_len_le {st : PoolState} {stride : Nat} :
    ∀ {p : BitVec 64} {polys : List FmpqPoly} {m : Mem 64},
      SturmChainRowsAt st stride p polys m →
      ∀ (i : Nat) (hi : i < polys.length), (polys[i]'hi).length ≤ stride
  | _, [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, _ :: _, _, ⟨hle, _⟩, 0, _ => hle
  | _, _ :: _, _, ⟨_, hsep⟩, k + 1, hk => by
    rcases sep_iff.mp hsep with ⟨_, _, _, _, _, h2⟩
    exact sturmChainRowsAt_len_le h2 k (Nat.lt_of_succ_lt_succ hk)

private theorem sturmChainRowsAt_append {st : PoolState} {stride : Nat} (p : BitVec 64)
    (xs ys : List FmpqPoly) :
    SturmChainRowsAt st stride p (xs ++ ys) =
      (SturmChainRowsAt st stride p xs ⋆
       SturmChainRowsAt st stride (p + BitVec.ofNat 64 (16 * (xs.length * stride))) ys) := by
  induction xs generalizing p with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.zero_mul, Nat.mul_zero, BitVec.add_zero,
      SturmChainRowsAt, emp_sep]
  | cons poly rest ih =>
    funext m; apply propext
    simp only [List.cons_append, List.length_cons, SturmChainRowsAt,
      ih (p + BitVec.ofNat 64 (16 * stride))]
    have hp : p + BitVec.ofNat 64 (16 * stride) +
        BitVec.ofNat 64 (16 * (rest.length * stride)) =
        p + BitVec.ofNat 64 (16 * ((rest.length + 1) * stride)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_comm]
    rw [hp]
    constructor
    · rintro ⟨hle, hsep⟩
      have h1 : ((BigRatArrayAt st p poly ⋆
          BigRatSlotsAt (p + BitVec.ofNat 64 (16 * poly.length)) (stride - poly.length) ⋆
          SturmChainRowsAt st stride (p + BitVec.ofNat 64 (16 * stride)) rest) ⋆
          SturmChainRowsAt st stride
            (p + BitVec.ofNat 64 (16 * ((rest.length + 1) * stride))) ys) m := by
        fperm hsep
      rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, h11, h12⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hle, h11⟩, h12⟩
    · intro h
      rcases sep_iff.mp h with ⟨m1, m2, hu, hd, ⟨hle, h11⟩, h12⟩
      refine ⟨hle, ?_⟩
      have h0 : ((BigRatArrayAt st p poly ⋆
          BigRatSlotsAt (p + BitVec.ofNat 64 (16 * poly.length)) (stride - poly.length) ⋆
          SturmChainRowsAt st stride (p + BitVec.ofNat 64 (16 * stride)) rest) ⋆
          SturmChainRowsAt st stride
            (p + BitVec.ofNat 64 (16 * ((rest.length + 1) * stride))) ys) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, h11, h12⟩
      fperm h0

private theorem sturmChainRowsAt_focus {st : PoolState} {stride : Nat} {p : BitVec 64}
    {polys : List FmpqPoly} {k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k < polys.length) (hm : (SturmChainRowsAt st stride p polys ⋆ R) m) :
    (polys[k]'hk).length ≤ stride ∧
    (BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (k * stride))) (polys[k]'hk) ⋆
     (SturmChainRowsAt st stride p (polys.take k) ⋆
      BigRatSlotsAt (p + BitVec.ofNat 64 (16 * (k * stride)) +
        BitVec.ofNat 64 (16 * (polys[k]'hk).length)) (stride - (polys[k]'hk).length) ⋆
      SturmChainRowsAt st stride (p + BitVec.ofNat 64 (16 * ((k + 1) * stride)))
        (polys.drop (k + 1)) ⋆ R)) m := by
  have hsp : polys = polys.take k ++ ((polys[k]'hk) :: polys.drop (k + 1)) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have htLen : (polys.take k).length = k := List.length_take_of_le (by omega)
  rw [hsp, sturmChainRowsAt_append, htLen] at hm
  have h1 : (SturmChainRowsAt st stride (p + BitVec.ofNat 64 (16 * (k * stride)))
      ((polys[k]'hk) :: polys.drop (k + 1)) ⋆
      (SturmChainRowsAt st stride p (polys.take k) ⋆ R)) m := by fperm hm
  rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, ⟨hle, hrow⟩, hm2⟩
  refine ⟨hle, ?_⟩
  have hptr : p + BitVec.ofNat 64 (16 * (k * stride)) + BitVec.ofNat 64 (16 * stride) =
      p + BitVec.ofNat 64 (16 * ((k + 1) * stride)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  rw [hptr] at hrow
  have hfull := sep_iff.mpr ⟨m1, m2, hu, hd, hrow, hm2⟩
  fperm hfull

private theorem sturmChainRowsAt_unfocus {st : PoolState} {stride : Nat} {p : BitVec 64}
    {polys : List FmpqPoly} {k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k < polys.length) (hle : (polys[k]'hk).length ≤ stride)
    (hm : (BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (k * stride))) (polys[k]'hk) ⋆
     (SturmChainRowsAt st stride p (polys.take k) ⋆
      BigRatSlotsAt (p + BitVec.ofNat 64 (16 * (k * stride)) +
        BitVec.ofNat 64 (16 * (polys[k]'hk).length)) (stride - (polys[k]'hk).length) ⋆
      SturmChainRowsAt st stride (p + BitVec.ofNat 64 (16 * ((k + 1) * stride)))
        (polys.drop (k + 1)) ⋆ R)) m) :
    (SturmChainRowsAt st stride p polys ⋆ R) m := by
  have hsp : polys = polys.take k ++ ((polys[k]'hk) :: polys.drop (k + 1)) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have htLen : (polys.take k).length = k := List.length_take_of_le (by omega)
  have hptr : p + BitVec.ofNat 64 (16 * ((k + 1) * stride)) =
      p + BitVec.ofNat 64 (16 * (k * stride)) + BitVec.ofNat 64 (16 * stride) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  rw [hptr] at hm
  have h1 : ((BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (k * stride))) (polys[k]'hk) ⋆
      BigRatSlotsAt (p + BitVec.ofNat 64 (16 * (k * stride)) +
        BitVec.ofNat 64 (16 * (polys[k]'hk).length)) (stride - (polys[k]'hk).length) ⋆
      SturmChainRowsAt st stride
        (p + BitVec.ofNat 64 (16 * (k * stride)) + BitVec.ofNat 64 (16 * stride))
        (polys.drop (k + 1))) ⋆
      (SturmChainRowsAt st stride p (polys.take k) ⋆ R)) m := by fperm hm
  rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, hrow, hm2⟩
  have htail : (SturmChainRowsAt st stride (p + BitVec.ofNat 64 (16 * (k * stride)))
      ((polys[k]'hk) :: polys.drop (k + 1)) ⋆
      (SturmChainRowsAt st stride p (polys.take k) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hle, hrow⟩, hm2⟩
  rw [hsp, sturmChainRowsAt_append, htLen]
  fperm htail

private theorem ptr_add_mul_stride (p k : BitVec 64) {stride : Nat}
    (hStr : stride < 2 ^ 64) (hFit : k.toNat * stride < 2 ^ 64) :
    p + k * BitVec.ofNat 64 stride * (16 : BitVec 64) =
      p + BitVec.ofNat 64 (16 * (k.toNat * stride)) := by
  have hks : (k * BitVec.ofNat 64 stride).toNat = k.toNat * stride := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStr, Nat.mod_eq_of_lt hFit]
  rw [ptr_add_mul16, hks]

private theorem sturmLastSgn_cases (last : Int) (xs : List Int)
    (hl : last = -1 ∨ last = 0 ∨ last = 1)
    (hxs : ∀ s ∈ xs, s = -1 ∨ s = 0 ∨ s = 1) :
    sturmLastSgn last xs = -1 ∨ sturmLastSgn last xs = 0 ∨ sturmLastSgn last xs = 1 := by
  induction xs generalizing last with
  | nil => exact hl
  | cons s rest ih =>
    simp only [sturmLastSgn]
    have hs := hxs s (by simp)
    have hrest : ∀ t ∈ rest, t = -1 ∨ t = 0 ∨ t = 1 := fun t ht => hxs t (by simp [ht])
    split
    · exact ih last hl hrest
    · exact ih s hs hrest

private theorem sturm_ofInt_inj {a b : Int}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

private theorem sturm_take_succ_map (polys : List FmpqPoly) (x : Rat) {k : Nat}
    (hk : k < polys.length) :
    (polys.take (k + 1)).map (fun P => qPolySgnRat P x) =
      (polys.take k).map (fun P => qPolySgnRat P x) ++ [qPolySgnRat (polys[k]'hk) x] := by
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton]

private theorem wp_join1_pure_sturm {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem wp_join2_pure_sturm {Γ : Env} {rs : List Ty} {t1 t2 : Ty} {Q : Post rs}
    {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[t1, t2]] → Blocks Val Cont rs [[t1, t2]]}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs} (v1 : Val t1) (v2 : Val t2)
    (hbody : ∀ J : Cont [t1, t2], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v1, v2, ())) m)
    (hentry : ∀ J : Cont [t1, t2], J (v1, v2, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t1, t2]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v1, v2, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem bq_sturm_variations_rat_invalid_wp (Γ : Env) :
    ∀ xs m Q X, bqSturmVariationsRatInvalidSpec xs m Q X →
      Func.wp Γ bq_sturm_variations_rat.body xs m Q X := by
  dsimp [bq_sturm_variations_rat]
  rintro ⟨poolPtr, varPtr, chainPtr, xPtr, scrPtr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd,
    ⟨cPtr, lPtr, lens, stride, hLen56, hStr56, ⟨wBad, hwMem, hwGt⟩, hView⟩, hm2⟩
  have hFlat : (cell64 chainPtr cPtr ⋆ cell64 (chainPtr + 8#64) lPtr ⋆
      cell64 (chainPtr + 16#64) (BitVec.ofNat 64 lens.length) ⋆
      cell64 (chainPtr + 24#64) (BitVec.ofNat 64 stride) ⋆
      array64 lPtr lens ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hView, hm2⟩; fperm h0
  obtain ⟨badIdx, hBadLt, hBadEq⟩ := List.mem_iff_getElem.mp hwMem
  have hBadGt : stride < (lens[badIdx]'hBadLt).toNat := by rwa [hBadEq]
  dsimp only [Func.wp, bq_sturm_variations_rat_body]; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hFlat)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hFlat)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hFlat)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hFlat)) ?_; fsteps_straight
  apply wp_loop_vars1 (t1 := i64) (μ := fun j : BitVec 64 => lens.length - j.toNat)
    (Inv := fun (j : BitVec 64) ml =>
      ml = m ∧ j.toNat ≤ lens.length ∧ j.toNat ≤ badIdx)
  · intro _ j ml ih ⟨rfl, hjLe, hjBad⟩
    fguard => hLt hNotLt
    · have hjLt : j.toNat < lens.length := by c0_grind
      fsteps_straight; rw [ptr_add_mul8]
      refine wp_ld (load_array64_getElem hjLt (fperm% hFlat)) ?_
      fguard => _ hNotGt
      · fsteps_straight; exact hQ
      · fsteps_straight
        have hLeStr : (lens[j.toNat]'hjLt).toNat ≤ stride := by c0_grind
        have hNeBad : j.toNat ≠ badIdx := fun heq => by subst heq; omega
        have hj1 : (j + 1#64).toNat = j.toNat + 1 := by c0_grind
        exact ih (j + 1#64) ml (by rw [hj1]; omega) ⟨rfl, by rw [hj1]; omega, by rw [hj1]; omega⟩
    · have hjGe : lens.length ≤ j.toNat := by c0_grind
      omega
  · intro J hJ
    fsteps_straight
    exact hJ 0#64 m ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩

private theorem bq_sturm_variations_rat_valid_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hEval : Γ.Has "bq_poly_eval_rat" bqPolyEvalRatSpec) :
    ∀ xs m Q X, bqSturmVariationsRatValidSpec xs m Q X →
      Func.wp Γ bq_sturm_variations_rat.body xs m Q X := by
  dsimp [bq_sturm_variations_rat]
  rintro ⟨poolPtr, varPtr, chainPtr, xPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, oldVar, polys, stride, x, R, hStWf, hm, hQ⟩
  have hUnp0 : (SturmChainViewAt st chainPtr polys stride ⋆
      (BiPool.At poolPtr st ⋆ cell64 varPtr oldVar ⋆ BigRat.AtRat st xPtr x ⋆
       BigRatSlotsAt scrPtr 4 ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hUnp0 with ⟨mV, mRest, huV, hdV,
    ⟨cPtr, lPtr, hLen56, hStr56, hProd56, hView⟩, hmRest⟩
  have hFlat : (BiPool.At poolPtr st ⋆ cell64 varPtr oldVar ⋆
      cell64 chainPtr cPtr ⋆ cell64 (chainPtr + 8#64) lPtr ⋆
      cell64 (chainPtr + 16#64) (BitVec.ofNat 64 polys.length) ⋆
      cell64 (chainPtr + 24#64) (BitVec.ofNat 64 stride) ⋆
      array64 lPtr (polys.map fun poly => BitVec.ofNat 64 poly.length) ⋆
      SturmChainRowsAt st stride cPtr polys ⋆
      BigRat.AtRat st xPtr x ⋆ BigRatSlotsAt scrPtr 4 ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mV, mRest, huV, hdV, hView, hmRest⟩; fperm h0
  have hAllLe : ∀ (i : Nat) (hi : i < polys.length), (polys[i]'hi).length ≤ stride := by
    rcases sep_iff.mp hView with ⟨_, _, _, _, _, hRows⟩
    exact sturmChainRowsAt_len_le hRows
  have hRepackView : ∀ {st' : PoolState} {P : Mem 64 → Prop} {m' : Mem 64},
      (cell64 chainPtr cPtr ⋆ cell64 (chainPtr + 8#64) lPtr ⋆
       cell64 (chainPtr + 16#64) (BitVec.ofNat 64 polys.length) ⋆
       cell64 (chainPtr + 24#64) (BitVec.ofNat 64 stride) ⋆
       array64 lPtr (polys.map fun poly => BitVec.ofNat 64 poly.length) ⋆
       SturmChainRowsAt st' stride cPtr polys ⋆ P) m' →
      (SturmChainViewAt st' chainPtr polys stride ⋆ P) m' := by
    intro st' P m' hm'
    have h0 : ((cell64 chainPtr cPtr ⋆ cell64 (chainPtr + 8#64) lPtr ⋆
        cell64 (chainPtr + 16#64) (BitVec.ofNat 64 polys.length) ⋆
        cell64 (chainPtr + 24#64) (BitVec.ofNat 64 stride) ⋆
        array64 lPtr (polys.map fun poly => BitVec.ofNat 64 poly.length) ⋆
        SturmChainRowsAt st' stride cPtr polys) ⋆ P) m' := by fperm hm'
    rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨cPtr, lPtr, hLen56, hStr56, hProd56, h1⟩, h2⟩
  have h16_16 : scrPtr + 16#64 + 16#64 = scrPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [Func.wp, bq_sturm_variations_rat_body]; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hFlat)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hFlat)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hFlat)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hFlat)) ?_; fsteps_straight
  -- Loop 1: validate lens[j] <= stride (always succeeds on valid view)
  apply wp_loop_vars1 (t1 := i64) (μ := fun j : BitVec 64 => polys.length - j.toNat)
    (Inv := fun (j : BitVec 64) ml => m = ml ∧ j.toNat ≤ polys.length)
  · intro _ j ml ih ⟨rfl, hjLe⟩
    fguard => hLt hNotLt
    · have hjLt : j.toNat < polys.length := by c0_grind
      have hjMap : j.toNat < (polys.map fun poly => BitVec.ofNat 64 poly.length).length := by
        simpa using hjLt
      fsteps_straight; rw [ptr_add_mul8]
      refine wp_ld (load_array64_getElem hjMap (fperm% hFlat)) ?_
      fguard => hGt _
      · exfalso
        simp only [List.getElem_map] at hGt
        have hLe := hAllLe j.toNat hjLt
        have hToNat : (BitVec.ofNat 64 (polys[j.toNat]'hjLt).length).toNat =
            (polys[j.toNat]'hjLt).length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        c0_grind
      · fsteps_straight
        have hj1 : (j + 1#64).toNat = j.toNat + 1 := by c0_grind
        exact ih (j + 1#64) m (by rw [hj1]; omega) ⟨rfl, by rw [hj1]; omega⟩
    · fsteps_straight
      -- Loop 2: accumulate (vars, last_sgn, k)
      apply wp_loop_vars3 (t1 := i64) (t2 := i64) (t3 := i64)
        (μ := fun _ _ k : BitVec 64 => polys.length - k.toNat)
        (Inv := fun (vars lastSgn k : BitVec 64) ml2 =>
          k.toNat ≤ polys.length ∧
          let pref := (polys.take k.toNat).map fun P => qPolySgnRat P x
          vars = BitVec.ofNat 64 (sturmVarAux 0 pref) ∧
          lastSgn = BitVec.ofInt 64 (sturmLastSgn 0 pref) ∧
          ∃ stCur : PoolState, stCur.Wf ∧ st.Extends stCur ∧
            (BiPool.At poolPtr stCur ⋆ cell64 varPtr oldVar ⋆
             cell64 chainPtr cPtr ⋆ cell64 (chainPtr + 8#64) lPtr ⋆
             cell64 (chainPtr + 16#64) (BitVec.ofNat 64 polys.length) ⋆
             cell64 (chainPtr + 24#64) (BitVec.ofNat 64 stride) ⋆
             array64 lPtr (polys.map fun poly => BitVec.ofNat 64 poly.length) ⋆
             SturmChainRowsAt stCur stride cPtr polys ⋆
             BigRat.AtRat stCur xPtr x ⋆ BigRatSlotsAt scrPtr 4 ⋆ R) ml2)
      · intro _ vars lastSgn k ml2 ih2 ⟨hkLe, hVarsEq, hLastEq, stCur, hStCurWf, hStCurExt, hmL2⟩
        fguard => hKLt hNotKLt
        · have hkLt : k.toNat < polys.length := by c0_grind
          have hkMap : k.toNat < (polys.map fun poly => BitVec.ofNat 64 poly.length).length := by
            simpa using hkLt
          let pk := polys[k.toNat]'hkLt
          have hpkLe : pk.length ≤ stride := hAllLe k.toNat hkLt
          have hpk56 : pk.length < 2 ^ 56 := by omega
          have hlkToNat : (BitVec.ofNat 64 pk.length).toNat = pk.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hkStrideFit : k.toNat * stride < 2 ^ 64 := by
            have h1 := Nat.mul_le_mul_right stride (Nat.le_of_lt hkLt)
            omega
          fsteps_straight; rw [ptr_add_mul8]
          refine wp_ld (by simpa [pk] using load_array64_getElem hkMap (fperm% hmL2)) ?_
          let Rrow : Mem 64 → Prop :=
            BiPool.At poolPtr stCur ⋆ cell64 varPtr oldVar ⋆
            cell64 chainPtr cPtr ⋆ cell64 (chainPtr + 8#64) lPtr ⋆
            cell64 (chainPtr + 16#64) (BitVec.ofNat 64 polys.length) ⋆
            cell64 (chainPtr + 24#64) (BitVec.ofNat 64 stride) ⋆
            array64 lPtr (polys.map fun poly => BitVec.ofNat 64 poly.length) ⋆
            BigRat.AtRat stCur xPtr x ⋆ BigRatSlotsAt scrPtr 4 ⋆ R
          obtain ⟨hRowLe, hRowFoc⟩ := sturmChainRowsAt_focus hkLt
            (fperm% hmL2 : (SturmChainRowsAt stCur stride cPtr polys ⋆ Rrow) ml2)
          dsimp only [Rrow] at hRowFoc
          rw [bigRatSlotsAt_4 scrPtr] at hRowFoc
          fsteps_straight; dsimp only
          rw [ptr_add_mul_stride cPtr k (by omega) hkStrideFit, scr_off1]
          refine wp_bq_poly_eval_rat
            (R := fun st' => cell64 varPtr oldVar ⋆
              cell64 chainPtr cPtr ⋆ cell64 (chainPtr + 8#64) lPtr ⋆
              cell64 (chainPtr + 16#64) (BitVec.ofNat 64 polys.length) ⋆
              cell64 (chainPtr + 24#64) (BitVec.ofNat 64 stride) ⋆
              array64 lPtr (polys.map fun poly => BitVec.ofNat 64 poly.length) ⋆
              SturmChainRowsAt st' stride cPtr (polys.take k.toNat) ⋆
              BigRatSlotsAt (cPtr + BitVec.ofNat 64 (16 * (k.toNat * stride)) +
                BitVec.ofNat 64 (16 * pk.length)) (stride - pk.length) ⋆
              SturmChainRowsAt st' stride (cPtr + BitVec.ofNat 64 (16 * ((k.toNat + 1) * stride)))
                (polys.drop (k.toNat + 1)) ⋆
              BigRat.Slot (scrPtr + 48#64) ⋆ R)
            pk x hEval hStCurWf hlkToNat.symm hpk56
            (by rw [bigRatSlotsAt_2 (scrPtr + 16#64), h16_16]; fperm hRowFoc) ?_ ?_
          · intro st1 m1 hWf1 hExt1 hm1
            have hUnf := sturmChainRowsAt_unfocus hkLt hRowLe
              (by fperm hm1 : (BigRatArrayAt st1 _ pk ⋆ _) m1)
            rw [bigRatSlotsAt_2 (scrPtr + 16#64), h16_16] at hUnf
            have hView1 := hRepackView (by
              rw [bigRatSlotsAt_4 scrPtr]; fperm hUnf :
              (cell64 chainPtr cPtr ⋆ cell64 (chainPtr + 8#64) lPtr ⋆
               cell64 (chainPtr + 16#64) (BitVec.ofNat 64 polys.length) ⋆
               cell64 (chainPtr + 24#64) (BitVec.ofNat 64 stride) ⋆
               array64 lPtr (polys.map fun poly => BitVec.ofNat 64 poly.length) ⋆
               SturmChainRowsAt st1 stride cPtr polys ⋆
               (BiPool.At poolPtr st1 ⋆ cell64 varPtr oldVar ⋆
                BigRat.AtRat st1 xPtr x ⋆ BigRatSlotsAt scrPtr 4 ⋆ R)) m1)
            exact (hQ 0#64 st1 m1 (Or.inl rfl) hWf1 (PoolState.Extends.trans hStCurExt hExt1)).2
              rfl (fperm% hView1)
          · intro st1 m1 hWf1 hExt1 hm1
            have hExt01 := PoolState.Extends.trans hStCurExt hExt1
            have hUnf := sturmChainRowsAt_unfocus hkLt hRowLe
              (by fperm hm1 : (BigRatArrayAt st1 _ pk ⋆ _) m1)
            let pref := (polys.take k.toNat).map fun P => qPolySgnRat P x
            let pref' := (polys.take (k.toNat + 1)).map fun P => qPolySgnRat P x
            let vars' := BitVec.ofNat 64 (sturmVarAux 0 pref')
            let last' := BitVec.ofInt 64 (sturmLastSgn 0 pref')
            have hPrefStep : pref' = pref ++ [qPolySgnRat pk x] :=
              sturm_take_succ_map polys x hkLt
            have hLastCases : sturmLastSgn 0 pref = -1 ∨ sturmLastSgn 0 pref = 0 ∨
                sturmLastSgn 0 pref = 1 :=
              sturmLastSgn_cases 0 pref (Or.inr (Or.inl rfl)) (fun s hs => by
                obtain ⟨P, _, rfl⟩ := List.mem_map.mp hs; exact ratSgn_cases _)
            -- Outer join after `if (scr[0].num != BI_ZERO)`
            refine wp_join2_pure_sturm vars' last' ?_ ?_
            · intro _
              fsteps_straight
              have hk1 : (k + 1#64).toNat = k.toNat + 1 := by c0_grind
              have hm1Slot := bigRat_atRat_to_slot_sep
                (fperm% hUnf : (BigRat.AtRat st1 scrPtr _ ⋆ _) m1)
              rw [bigRatSlotsAt_2 (scrPtr + 16#64), h16_16] at hm1Slot
              exact ih2 vars' last' (k + 1#64) m1 (by rw [hk1]; omega)
                ⟨by rw [hk1]; omega, by rw [hk1], by rw [hk1],
                 st1, hWf1, hExt01, by rw [bigRatSlotsAt_4 scrPtr]; fperm hm1Slot⟩
            · intro Jout hJout
              obtain ⟨hnV, hdnV, hV0Iff, hldV⟩ := bigRat_atRat_load_num
                (fperm% hUnf : (BigRat.AtRat st1 scrPtr (evalQPoly pk x) ⋆ _) m1)
              fsteps_straight; dsimp only; rw [scr_off0]; refine wp_ld hldV ?_
              fguard => hVNe1 hVEq1
              · fsteps_straight
                have hvNe0 : evalQPoly pk x ≠ 0 := fun h => hVNe1 (hV0Iff.mpr h)
                let sVal : Int := qPolySgnRat pk x
                have hsCases : sVal = -1 ∨ sVal = 1 := by
                  rcases ratSgn_cases (evalQPoly pk x) with h | h | h
                  · exact Or.inl h
                  · exact absurd ((ratSgn_eq_zero_iff _).mp h) hvNe0
                  · exact Or.inr h
                let s32 : BitVec 32 := if evalQPoly pk x < 0 then -1#32 else 1#32
                have hs64 : BitVec.signExtend 64 s32 = BitVec.ofInt 64 sVal := by
                  dsimp only [s32, sVal, qPolySgnRat]
                  by_cases hneg : evalQPoly pk x < 0
                  · simp only [hneg, ↓reduceIte, (ratSgn_eq_neg_one_iff _).mpr hneg]; decide
                  · have hpos : 0 < evalQPoly pk x := by grind
                    simp only [hneg, ↓reduceIte, (ratSgn_eq_one_iff _).mpr hpos]; decide
                have hLastNext : last' = BitVec.ofInt 64 sVal := by
                  dsimp only [last']; rw [hPrefStep, sturmLastSgn_append]
                  have hsNe0 : sVal ≠ 0 := by rcases hsCases with h | h <;> omega
                  simp [sturmLastSgn, sVal, hsNe0]
                have hVarsNext : vars' =
                    if sturmLastSgn 0 pref ≠ 0 ∧ sVal ≠ sturmLastSgn 0 pref
                    then vars + (1 : BitVec 64) else vars := by
                  dsimp only [vars']; rw [hPrefStep, sturmVarAux_append, hVarsEq]
                  have hsNe0 : sVal ≠ 0 := by rcases hsCases with h | h <;> omega
                  change BitVec.ofNat 64 (sturmVarAux 0 pref +
                      sturmVarAux (sturmLastSgn 0 pref) [sVal]) = _
                  simp only [sturmVarAux, hsNe0, ↓reduceIte, Nat.add_zero]
                  by_cases hchg : sturmLastSgn 0 pref ≠ 0 ∧ sVal ≠ sturmLastSgn 0 pref
                  · rw [ite_eq_left hchg, ite_eq_left hchg, BitVec.ofNat_add]; rfl
                  · rw [ite_eq_right hchg, ite_eq_right hchg, Nat.add_zero]
                -- Inner join 1: `s32 = (bi_is_neg != 0) ? -1 : 1`
                refine wp_join1_pure_sturm s32 ?_ ?_
                · intro _
                  fsteps_straight
                  -- Inner join 2: `if (last_sgn != 0 && s != last_sgn) vars = vars + 1`
                  refine wp_join1_pure_sturm vars' ?_ ?_
                  · intro _
                    fsteps_straight; rw [hs64, ← hLastNext]; exact hJout
                  · intro Jv hJv
                    fguard => hLastNe0 hLast0
                    · have hLNe : sturmLastSgn 0 pref ≠ 0 := fun h0 =>
                        hLastNe0 (by rw [hLastEq, h0]; rfl)
                      fguard => hDiff hEqSL
                      · fsteps_straight
                        have hSNeL : sVal ≠ sturmLastSgn 0 pref := fun hEq =>
                          hDiff (by rw [hs64, hLastEq, hEq])
                        have hEqV : vars + (1 : BitVec 64) = vars' := by
                          rw [hVarsNext]; simp [hLNe, hSNeL]
                        rw [hEqV]; exact hJv
                      · fsteps_straight
                        have hSEqL : sVal = sturmLastSgn 0 pref :=
                          (sturm_ofInt_inj (by rcases hsCases with h | h <;> simp [h])
                            hLastCases).mp (by rw [← hLastEq, ← hs64]; exact hEqSL)
                        have hEqV : vars = vars' := by rw [hVarsNext]; simp [hSEqL]
                        rw [hEqV]; exact hJv
                    · fsteps_straight
                      have hLEq0 : sturmLastSgn 0 pref = 0 :=
                        (sturm_ofInt_inj hLastCases (Or.inr (Or.inl rfl))).mp
                          (by rw [← hLastEq]; exact hLast0)
                      have hEqV : vars = vars' := by rw [hVarsNext]; simp [hLEq0]
                      rw [hEqV]; exact hJv
                · intro Js32 hJs32
                  fsteps_straight; dsimp only; rw [scr_off0]; refine wp_ld hldV ?_
                  refine wp_bi_is_neg_rat hIsNeg hWf1 hdnV (fperm% hUnf) ?_
                  intro rNeg hrEq hr1 hr0
                  fguard => hNegNe hNeg0
                  · fsteps_straight
                    have hNeg1 : rNeg = 1#64 := by
                      rw [hrEq] at hNegNe ⊢; split at hNegNe <;> simp_all
                    have hvNeg : evalQPoly pk x < 0 := hr1.mp hNeg1
                    have hsEq : -(1 : BitVec 32) = s32 := by dsimp only [s32]; simp [hvNeg]
                    rw [hsEq]; exact hJs32
                  · fsteps_straight
                    have hvNn : 0 ≤ evalQPoly pk x := hr0.mp hNeg0
                    have hNotNeg : ¬ evalQPoly pk x < 0 := by grind
                    have hsEq : (1 : BitVec 32) = s32 := by dsimp only [s32]; simp [hNotNeg]
                    rw [hsEq]; exact hJs32
              · fsteps_straight
                have hv0 : evalQPoly pk x = 0 := hV0Iff.mp hVEq1
                have hs0 : qPolySgnRat pk x = 0 := (ratSgn_eq_zero_iff _).mpr hv0
                have hVStay : vars = vars' := by
                  dsimp only [vars']; rw [hPrefStep, sturmVarAux_append, hVarsEq, hs0]
                  simp [sturmVarAux, pref]
                have hLStay : lastSgn = last' := by
                  dsimp only [last']; rw [hPrefStep, sturmLastSgn_append, hLastEq, hs0]
                  simp [sturmLastSgn, pref]
                rw [hVStay, hLStay]
                exact hJout
        · fsteps_straight
          have hkEq : k.toNat = polys.length := by c0_grind
          have hVarsFinal : vars = BitVec.ofNat 64 (qSturmVarList polys x) := by
            rw [hVarsEq, hkEq, List.take_length]; rfl
          obtain ⟨hStOk, hmStore⟩ := store_cell64 vars
            (fperm% hmL2 : (cell64 varPtr oldVar ⋆ _) ml2)
          refine wp_st hStOk ?_; fsteps_straight
          rw [hVarsFinal] at hmStore ⊢
          have hViewF := hRepackView (fperm% hmStore)
          exact (hQ 1#64 stCur _ (Or.inr rfl) hStCurWf hStCurExt).1 rfl (fperm% hViewF)
      · intro J2 hJ2
        fsteps_straight
        exact hJ2 0#64 0#64 0#64 m
          ⟨Nat.zero_le _, rfl, rfl, st, hStWf, PoolState.Extends.refl st, hFlat⟩
  · intro J1 hJ1
    fsteps_straight
    exact hJ1 0#64 m ⟨rfl, Nat.zero_le _⟩

/-- `Γ`-parametric FrameCalc V2.8 dual-mode WP proof for `bq_sturm_variations_rat` (valid-view
exact `qSturmVarList` mode + malformed-view `BREP_ERR_CERT_FAIL = 6` mode via `Spec.impl_or`). -/
public theorem bq_sturm_variations_rat_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hEval : Γ.Has "bq_poly_eval_rat" bqPolyEvalRatSpec) :
    ∀ xs m Q X, bqSturmVariationsRatSpec xs m Q X →
      Func.wp Γ bq_sturm_variations_rat.body xs m Q X :=
  Spec.impl_or
    (bq_sturm_variations_rat_valid_wp Γ hIsNeg hEval)
    (bq_sturm_variations_rat_invalid_wp Γ)

/-! ## 5. Function 7: `bq_poly_neg_rem_rat_wp` -/

private theorem polyLastD_eq_getElem {p : FmpqPoly} (hne : 0 < p.length) :
    polyLastD p 0 = p[p.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) := by
  induction p with
  | nil => simp at hne
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have hpos : 0 < (b :: bs).length := by simp
      simpa [polyLastD] using ih hpos

private theorem qPolyNormalise_append_zero (p : FmpqPoly) :
    qPolyNormalise (p ++ [0]) = qPolyNormalise p := by
  induction p with
  | nil => simp [qPolyNormalise]
  | cons a as ih => simp [qPolyNormalise, ih]

private theorem qPolyNormalise_take_last_zero {p : FmpqPoly} (hne : 0 < p.length)
    (h0 : p[p.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) = 0) :
    qPolyNormalise (p.take (p.length - 1)) = qPolyNormalise p := by
  have hsp : p = p.take (p.length - 1) ++ [0] := by
    have hdrop : p.drop (p.length - 1) = [0] := by
      rw [List.drop_eq_getElem_cons (Nat.sub_lt hne Nat.zero_lt_one), h0,
        List.drop_eq_nil_of_le (by omega)]
    rw [← hdrop, List.take_append_drop]
  conv => rhs; rw [hsp]
  exact (qPolyNormalise_append_zero _).symm

private theorem qPolyNormalise_idemp_st (p : FmpqPoly) :
    qPolyNormalise (qPolyNormalise p) = qPolyNormalise p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [qPolyNormalise]
    cases hcs : qPolyNormalise as with
    | nil =>
      by_cases ha : a = 0 <;> simp [ha, qPolyNormalise]
    | cons d ds =>
      rw [hcs] at ih
      change (match qPolyNormalise (d :: ds) with
        | [] => if a = 0 then [] else [a]
        | cs' => a :: cs') = a :: d :: ds
      rw [ih]

private theorem qPolyNormalise_getD_st (p : FmpqPoly) (i : Nat) :
    (qPolyNormalise p).getD i 0 = p.getD i 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons a as ih =>
    simp only [qPolyNormalise]
    cases hcs : qPolyNormalise as with
    | nil =>
      have has0 : ∀ k, as.getD k 0 = 0 := fun k => by
        have := ih k; rw [hcs] at this; simpa using this.symm
      by_cases ha : a = 0
      · subst ha
        simp only [ite_true]
        cases i with
        | zero => simp
        | succ k => simpa using (has0 k).symm
      · simp only [ha, ite_false]
        cases i with
        | zero => simp
        | succ k => simpa using (has0 k).symm
    | cons d ds =>
      cases i with
      | zero => simp
      | succ k => have := ih k; rw [hcs] at this; simpa using this

private theorem qPolyNormalise_eq_self_of_last_ne {p : FmpqPoly} (hne : 0 < p.length)
    (hnz : p[p.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) ≠ 0) :
    qPolyNormalise p = p := by
  have hpne : p ≠ [] := fun h => by subst h; simp at hne
  have hlast : polyLastD p 0 ≠ 0 := by rw [polyLastD_eq_getElem hne]; exact hnz
  exact ((qPolyIsNormal_iff_last_ne_zero hpne).mpr hlast).symm

private theorem qPoly_eq_of_normal_getD_st {a b : FmpqPoly}
    (ha : qPolyIsNormal a) (hb : qPolyIsNormal b)
    (hget : ∀ i, a.getD i 0 = b.getD i 0) : a = b := by
  have hlen : a.length = b.length := by
    apply Nat.le_antisymm
    · apply Classical.byContradiction; intro hgt
      have hapos : 0 < a.length := by omega
      have hane : a ≠ [] := fun h => by subst h; simp at hapos
      have hnz : polyLastD a 0 ≠ 0 := (qPolyIsNormal_iff_last_ne_zero hane).mp ha
      rw [polyLastD_eq_getElem hapos] at hnz
      have heq := hget (a.length - 1)
      have hga : a.getD (a.length - 1) 0 = a[a.length - 1]'(Nat.sub_lt hapos Nat.zero_lt_one) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (Nat.sub_lt hapos Nat.zero_lt_one), Option.getD_some]
      have hgb : b.getD (a.length - 1) 0 = 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show b.length ≤ a.length - 1 by omega)]
      rw [hga, hgb] at heq; exact hnz heq
    · apply Classical.byContradiction; intro hgt
      have hbpos : 0 < b.length := by omega
      have hbne : b ≠ [] := fun h => by subst h; simp at hbpos
      have hnz : polyLastD b 0 ≠ 0 := (qPolyIsNormal_iff_last_ne_zero hbne).mp hb
      rw [polyLastD_eq_getElem hbpos] at hnz
      have heq := (hget (b.length - 1)).symm
      have hgb : b.getD (b.length - 1) 0 = b[b.length - 1]'(Nat.sub_lt hbpos Nat.zero_lt_one) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (Nat.sub_lt hbpos Nat.zero_lt_one), Option.getD_some]
      have hga : a.getD (b.length - 1) 0 = 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show a.length ≤ b.length - 1 by omega)]
      rw [hgb, hga] at heq; exact hnz heq
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have := hget i
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2] using this

private theorem qPolySub_getD_st (a b : FmpqPoly) (i : Nat) :
    (qPolySub a b).getD i 0 = a.getD i 0 - b.getD i 0 := by
  have haddRaw : ∀ x y k, (qPolyAddRaw x y).getD k 0 = x.getD k 0 + y.getD k 0 := by
    intro x
    induction x with
    | nil => intro y k; simp [qPolyAddRaw]; grind
    | cons u us ih =>
      intro y k
      cases y with
      | nil => simp [qPolyAddRaw]; grind
      | cons v vs =>
        cases k with
        | zero => simp [qPolyAddRaw]
        | succ m => simpa [qPolyAddRaw] using ih vs m
  unfold qPolySub qPolyAdd qPolyNeg
  rw [qPolyNormalise_getD_st, haddRaw, qPolyNormalise_getD_st]
  by_cases hi : i < b.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; grind
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show b.length ≤ i by omega)]; grind

private theorem qPolyRemStep_eq_subShift_norm {r b : FmpqPoly}
    (hn_r : qPolyIsNormal r) (hn_b : qPolyIsNormal b)
    (hbPos : 0 < b.length) (hle : b.length ≤ r.length) :
    let shift := r.length - b.length
    let qTerm := (r[r.length - 1]'(by omega)) / (b[b.length - 1]'(by omega))
    qPolyRemStep r b =
      qPolyNormalise
        ((qPolySubShiftPrefix r b qTerm shift (b.length - 1)).take (r.length - 1)) := by
  intro shift qTerm
  have hrPos : 0 < r.length := by omega
  have hrNe : r ≠ [] := fun h => by subst h; simp at hrPos
  have hbNe : b ≠ [] := fun h => by subst h; simp at hbPos
  have hlbNe : b[b.length - 1]'(by omega) ≠ 0 := by
    have h := (qPolyIsNormal_iff_last_ne_zero hbNe).mp hn_b
    rwa [polyLastD_eq_getElem hbPos] at h
  have hlr : qPolyLead r = r[r.length - 1]'(by omega) := by
    unfold qPolyLead; rw [← hn_r, polyLastD_eq_getElem hrPos]
  have hlb : qPolyLead b = b[b.length - 1]'(by omega) := by
    unfold qPolyLead; rw [← hn_b, polyLastD_eq_getElem hbPos]
  have hnLhs : qPolyIsNormal (qPolyRemStep r b) := by
    unfold qPolyRemStep; simp only [show ¬ r.length < b.length by omega, ite_false]
    unfold qPolySub qPolyAdd qPolyIsNormal; exact (qPolyNormalise_idemp_st _).symm
  have hnRhs : qPolyIsNormal
      (qPolyNormalise ((qPolySubShiftPrefix r b qTerm shift (b.length - 1)).take (r.length - 1))) :=
    (qPolyNormalise_idemp_st _).symm
  apply qPoly_eq_of_normal_getD_st hnLhs hnRhs
  intro i
  unfold qPolyRemStep
  simp only [show ¬ r.length < b.length by omega, ite_false]
  rw [qPolySub_getD_st, qPolyNormalise_getD_st, hlr, hlb]
  change r.getD i 0 - (List.replicate shift 0 ++ b.map (fun c => qTerm * c)).getD i 0 =
    ((qPolySubShiftPrefix r b qTerm shift (b.length - 1)).take (r.length - 1)).getD i 0
  have htakeLen :
      ((qPolySubShiftPrefix r b qTerm shift (b.length - 1)).take (r.length - 1)).length =
      r.length - 1 := by
    rw [List.length_take, qPolySubShiftPrefix_length]; omega
  by_cases hi : i < r.length - 1
  · have hgi : ((qPolySubShiftPrefix r b qTerm shift (b.length - 1)).take (r.length - 1)).getD i 0 =
        (qPolySubShiftPrefix r b qTerm shift (b.length - 1))[i]'(by
          rw [qPolySubShiftPrefix_length]; omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [htakeLen]; exact hi),
        Option.getD_some, List.getElem_take]
    rw [hgi, qPolySubShiftPrefix_getElem r b qTerm shift (b.length - 1) i (by omega)]
    have hri : r.getD i 0 = r[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hri]
    by_cases hsh : shift ≤ i
    · have hcond : shift ≤ i ∧ i < shift + (b.length - 1) := by dsimp only [shift]; omega
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      have hsubi : (List.replicate shift (0 : Rat) ++ b.map (fun c => qTerm * c)).getD i 0 =
          qTerm * b.getD (i - shift) 0 := by
        have hlenS : (List.replicate shift (0 : Rat) ++ b.map (fun c => qTerm * c)).length =
            r.length := by simp [shift]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenS]; omega),
          Option.getD_some, List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_map]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by dsimp only [shift]; omega),
          Option.getD_some]
      rw [hsubi]
    · have hnot : ¬ (shift ≤ i ∧ i < shift + (b.length - 1)) := by omega
      simp only [hnot, ↓reduceIte]
      have hsubi : (List.replicate shift (0 : Rat) ++ b.map (fun c => qTerm * c)).getD i 0 = 0 := by
        have hlenS : (List.replicate shift (0 : Rat) ++ b.map (fun c => qTerm * c)).length =
            r.length := by simp [shift]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenS]; omega),
          Option.getD_some, List.getElem_append_left (by simp; omega), List.getElem_replicate]
      rw [hsubi]; grind
  · have hrhs0 :
        ((qPolySubShiftPrefix r b qTerm shift (b.length - 1)).take (r.length - 1)).getD i 0 =
        0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show _ ≤ i by rw [htakeLen]; omega)]
    rw [hrhs0]
    by_cases htop : i = r.length - 1
    · subst htop
      have hri : r.getD (r.length - 1) 0 = r[r.length - 1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hlenS : (List.replicate shift (0 : Rat) ++ b.map (fun c => qTerm * c)).length =
          r.length := by simp [shift]; omega
      have hsubi : (List.replicate shift (0 : Rat) ++ b.map (fun c => qTerm * c)).getD
          (r.length - 1) 0 = qTerm * b[b.length - 1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenS]; omega),
          Option.getD_some, List.getElem_append_right (by simp [shift]; omega)]
        simp only [List.length_replicate, List.getElem_map]
        congr 2; dsimp only [shift]; omega
      rw [hri, hsubi]
      dsimp only [qTerm]
      rw [Rat.div_mul_cancel hlbNe, Rat.sub_self]
    · have hgt : r.length ≤ i := by omega
      have hr0 : r.getD i 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt]
      have hlenS : (List.replicate shift (0 : Rat) ++ b.map (fun c => qTerm * c)).length ≤ i := by
        simp only [List.length_append, List.length_replicate, List.length_map, shift]; omega
      have hsub0 : (List.replicate shift (0 : Rat) ++ b.map (fun c => qTerm * c)).getD i 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlenS]
      rw [hr0, hsub0, Rat.sub_self]

private theorem qPolyNormalise_length_le_st (p : FmpqPoly) :
    (qPolyNormalise p).length ≤ p.length := by
  induction p with
  | nil => simp [qPolyNormalise]
  | cons a as ih =>
    simp only [qPolyNormalise]
    cases hcs : qPolyNormalise as with
    | nil => by_cases ha : a = 0 <;> simp [ha]
    | cons d ds => rw [hcs] at ih; simp only [List.length_cons] at ih ⊢; omega

private theorem qPolyRemStep_length_lt_st {r b : FmpqPoly}
    (hn_r : qPolyIsNormal r) (hn_b : qPolyIsNormal b)
    (hbPos : 0 < b.length) (hle : b.length ≤ r.length) :
    (qPolyRemStep r b).length < r.length := by
  rw [qPolyRemStep_eq_subShift_norm hn_r hn_b hbPos hle]
  let qTerm := (r[r.length - 1]'(by omega)) / (b[b.length - 1]'(by omega))
  let s := r.length - b.length
  have h1 := qPolyNormalise_length_le_st
    ((qPolySubShiftPrefix r b qTerm s (b.length - 1)).take (r.length - 1))
  have h2 : ((qPolySubShiftPrefix r b qTerm s (b.length - 1)).take (r.length - 1)).length =
      r.length - 1 := by
    rw [List.length_take, qPolySubShiftPrefix_length]; omega
  dsimp only [qTerm, s] at h1 h2
  omega

private theorem qPolyRemAux_fuel_irrel {b : FmpqPoly} (hn_b : qPolyIsNormal b)
    (hbPos : 0 < b.length) :
    ∀ (n : Nat) (r : FmpqPoly), r.length = n → qPolyIsNormal r →
      ∀ f1 f2 : Nat, r.length ≤ f1 → r.length ≤ f2 →
        qPolyRemAux b f1 r = qPolyRemAux b f2 r := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro r hrLen hn_r f1 f2 hf1 hf2
    by_cases hlt : r.length < b.length
    · cases f1 with
      | zero =>
        cases f2 with
        | zero => rfl
        | succ k2 => simp [qPolyRemAux, hlt]
      | succ k1 =>
        cases f2 with
        | zero => simp [qPolyRemAux, hlt]
        | succ k2 => simp [qPolyRemAux, hlt]
    · have hge : b.length ≤ r.length := by omega
      cases f1 with
      | zero => omega
      | succ k1 =>
        cases f2 with
        | zero => omega
        | succ k2 =>
          simp only [qPolyRemAux, hlt, ite_false]
          have hstepLt := qPolyRemStep_length_lt_st hn_r hn_b hbPos hge
          have hnStep : qPolyIsNormal (qPolyRemStep r b) := by
            rw [qPolyRemStep_eq_subShift_norm hn_r hn_b hbPos hge]
            exact (qPolyNormalise_idemp_st _).symm
          exact ih (qPolyRemStep r b).length (by omega) (qPolyRemStep r b) rfl hnStep k1 k2
            (by omega) (by omega)

private theorem qPolyRem_step_eq {r b : FmpqPoly}
    (hn_r : qPolyIsNormal r) (hn_b : qPolyIsNormal b) (hbPos : 0 < b.length)
    (hle : b.length ≤ r.length) :
    qPolyRem (qPolyRemStep r b) b = qPolyRem r b := by
  have hbNe : b ≠ [] := fun h => by subst h; simp at hbPos
  have hnStep : qPolyIsNormal (qPolyRemStep r b) := by
    rw [qPolyRemStep_eq_subShift_norm hn_r hn_b hbPos hle]
    exact (qPolyNormalise_idemp_st _).symm
  have hstepLt := qPolyRemStep_length_lt_st hn_r hn_b hbPos hge
  unfold qPolyRem
  rw [← hn_b, ← hn_r, ← hnStep]
  simp only [hbNe, ite_false]
  cases hr : r.length with
  | zero => omega
  | succ k =>
    have hltF : ¬ r.length < b.length := by omega
    simp only [qPolyRemAux, hltF, ite_false]
    exact qPolyRemAux_fuel_irrel hn_b hbPos (qPolyRemStep r b).length (qPolyRemStep r b) rfl hnStep
      (qPolyRemStep r b).length k (Nat.le_refl _) (by omega)
where
  hge : b.length ≤ r.length := hle

private theorem qPolyRem_of_lt_st {r b : FmpqPoly}
    (hn_r : qPolyIsNormal r) (hn_b : qPolyIsNormal b) (hbPos : 0 < b.length)
    (hlt : r.length < b.length) :
    qPolyRem r b = r := by
  have hbNe : b ≠ [] := fun h => by subst h; simp at hbPos
  unfold qPolyRem
  rw [← hn_b, ← hn_r]
  simp only [hbNe, ite_false]
  cases r.length with
  | zero => rfl
  | succ _ => simp [qPolyRemAux, hlt]

private theorem qPolyNeg_of_normal {p : FmpqPoly} (hn : qPolyIsNormal p) :
    qPolyNeg p = p.map (fun c => -c) := by
  unfold qPolyNeg
  cases p with
  | nil => rfl
  | cons a as =>
    have hpos : 0 < (a :: as).length := by simp
    have hnz : polyLastD (a :: as) 0 ≠ 0 := (qPolyIsNormal_iff_last_ne_zero (by simp)).mp hn
    rw [polyLastD_eq_getElem hpos] at hnz
    have hposM : 0 < ((a :: as).map (fun c => -c)).length := by simp
    have hnzM : ((a :: as).map (fun c => -c))[((a :: as).map (fun c => -c)).length - 1]'(
        Nat.sub_lt hposM Nat.zero_lt_one) ≠ 0 := by
      simp only [List.length_map, List.getElem_map]
      intro h0; exact hnz (by grind)
    exact qPolyNormalise_eq_self_of_last_ne hposM hnzM

/-- Pure spatial helper: scrub the trailing zero slot of `BigRatArrayAt` into `BigRatSlotsAt`. -/
private theorem bigRatArrayAt_pop_last {st : PoolState} {p : BitVec 64} {cur : FmpqPoly}
    {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < cur.length) (hle : cur.length ≤ cap)
    (hm : (BigRatArrayAt st p cur ⋆
           BigRatSlotsAt (p + BitVec.ofNat 64 (16 * cur.length)) (cap - cur.length) ⋆ R) m) :
    (BigRatArrayAt st p (cur.take (cur.length - 1)) ⋆
     BigRatSlotsAt (p + BitVec.ofNat 64 (16 * (cur.length - 1))) (cap - (cur.length - 1)) ⋆
     R) m := by
  have hFoc := cs_bigRatArrayAt_focus (Nat.sub_lt hpos Nat.zero_lt_one)
    (by fperm hm : (BigRatArrayAt st p cur ⋆
      (BigRatSlotsAt (p + BitVec.ofNat 64 (16 * cur.length)) (cap - cur.length) ⋆ R)) m)
  have hDropNil : cur.drop (cur.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
  rw [hDropNil] at hFoc
  simp only [BigRatArrayAt, sep_emp] at hFoc
  have hSlot := bigRat_atRat_to_slot_sep hFoc
  have hCapEq : cap - (cur.length - 1) = 1 + (cap - cur.length) := by omega
  rw [hCapEq, cs_bigRatSlotsAt_add]
  simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
  have hPtr : p + BitVec.ofNat 64 (16 * (cur.length - 1)) + BitVec.ofNat 64 16 =
      p + BitVec.ofNat 64 (16 * cur.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  rw [hPtr]
  fperm hSlot

/-- Pure spatial helper: scrub `BigRatArrayAt` + trailing `BigRatSlotsAt` back into
`BigRatSlotsAt p cap` on OOM. -/
private theorem bigRatArrayAt_slots_merge {st : PoolState} {p : BitVec 64} {cur : FmpqPoly}
    {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hle : cur.length ≤ cap)
    (hm : (BigRatArrayAt st p cur ⋆
           BigRatSlotsAt (p + BitVec.ofNat 64 (16 * cur.length)) (cap - cur.length) ⋆ R) m) :
    (BigRatSlotsAt p cap ⋆ R) m := by
  have h1 := cs_bigRatArrayAt_to_slotsAt_sep
    (by fperm hm : (BigRatArrayAt st p cur ⋆
      (BigRatSlotsAt (p + BitVec.ofNat 64 (16 * cur.length)) (cap - cur.length) ⋆ R)) m)
  have hCap : cap = cur.length + (cap - cur.length) := by omega
  rw [hCap, cs_bigRatSlotsAt_add]
  fperm h1

/-- Pure helper for the negation loop `for (j = 0; j < r_len; j++) r[j] = 0 - r[j]`. -/
private def negPrefixList (p : FmpqPoly) (j : Nat) : FmpqPoly :=
  (p.take j).map (fun c => -c) ++ p.drop j

private theorem negPrefixList_length (p : FmpqPoly) (j : Nat) :
    (negPrefixList p j).length = p.length := by
  unfold negPrefixList; simp; omega

private theorem negPrefixList_zero (p : FmpqPoly) : negPrefixList p 0 = p := by
  simp [negPrefixList]

private theorem negPrefixList_full (p : FmpqPoly) :
    negPrefixList p p.length = p.map (fun c => -c) := by
  simp [negPrefixList]

private theorem negPrefixList_getElem_self (p : FmpqPoly) {j : Nat} (hj : j < p.length) :
    (negPrefixList p j)[j]'(by rw [negPrefixList_length]; exact hj) = p[j]'hj := by
  unfold negPrefixList
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_map, List.length_take_of_le (Nat.le_of_lt hj), Nat.sub_self,
    List.getElem_drop, Nat.add_zero]

private theorem negPrefixList_step (p : FmpqPoly) {j : Nat} (hj : j < p.length) :
    (negPrefixList p j).set j (-(p[j]'hj)) = negPrefixList p (j + 1) := by
  apply List.ext_getElem
  · rw [List.length_set, negPrefixList_length, negPrefixList_length]
  · intro k hk1 hk2
    rw [List.length_set, negPrefixList_length] at hk1
    by_cases hkj : k < j
    · rw [List.getElem_set_ne (by omega)]
      simp only [negPrefixList]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp [List.getElem_take]
    · by_cases heq : k = j
      · subst heq
        rw [List.getElem_set_self]
        simp only [negPrefixList]
        rw [List.getElem_append_left (by simp; omega)]
        simp [List.getElem_take]
      · rw [List.getElem_set_ne (by omega)]
        simp only [negPrefixList]
        rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_take_of_le (Nat.le_of_lt hj),
          List.length_take_of_le (show j + 1 ≤ p.length by omega), List.getElem_drop]
        congr 1; omega

/-- Reusable WP combinator for the trailing-zero trim loop
`while (r_len > 0 && r_buf[r_len - 1].num == 1) r_len--;` (shared by Loop 1 and Loop 2b). -/
private theorem wp_trim_loop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rBufPtr : BitVec 64} {st : PoolState} {cur0 : FmpqPoly} {cap : Nat}
    {R : Mem 64 → Prop} {afterBody : Tup Val [i64] → Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (hFit : cap < 2 ^ 56) (hLe0 : cur0.length ≤ cap)
    (hm0 : (BigRatArrayAt st rBufPtr cur0 ⋆
      BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur0.length)) (cap - cur0.length) ⋆ R) m)
    (hAfter : ∀ (rLenN : Val i64) (curN : FmpqPoly) (m' : Mem 64),
      curN.length = rLenN.toNat →
      curN = qPolyNormalise cur0 →
      qPolyIsNormal curN →
      curN.length ≤ cur0.length →
      (BigRatArrayAt st rBufPtr curN ⋆
       BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * curN.length)) (cap - curN.length) ⋆ R) m' →
      wp Γ Q X (afterBody (rLenN, ()) ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p6 =>
          .group (sig := [[]])
            (fun _Js1 => Blocks.cons (fun p7 => afterBody p6 p7) Blocks.nil)
            fun Js1 =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                    args := (Arg.var p6.fst, Arg.imm 0, ()) } fun p7 =>
            .jnz (Arg.var p7.fst)
              (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var p6.fst, Arg.imm 1, ()) } fun p8 =>
               .let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p8.fst, Arg.imm 16, ()) } fun p9 =>
               .let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var rBufPtr, Arg.var p9.fst, ()) } fun pa =>
               .load i64 (Arg.var pa.fst) fun ld =>
               .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var ld, Arg.imm 1, ()) } fun pb =>
               .jnz (Arg.var pb.fst)
                 (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var p6.fst, Arg.imm 1, ()) } fun pc =>
                  .jump Js.fst (Arg.var pc.fst, ()))
                 (.jump Js1.fst ()))
              (.jump Js1.fst ())) Blocks.nil)
        fun Js => .jump Js.fst (Arg.var (BitVec.ofNat 64 cur0.length), ())) m := by
  apply wp_loop_vars1 (t1 := i64) (μ := fun rLen : BitVec 64 => rLen.toNat)
    (Inv := fun (rLen : BitVec 64) ml =>
      ∃ cur : FmpqPoly,
        cur.length = rLen.toNat ∧ cur.length ≤ cur0.length ∧
        qPolyNormalise cur = qPolyNormalise cur0 ∧
        (BigRatArrayAt st rBufPtr cur ⋆
         BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length)) (cap - cur.length) ⋆ R) ml)
  · intro _ rLen ml ih ⟨cur, hLen, hLeCur, hNormEq, hmL⟩
    apply wp_join0
      (P := fun mJ =>
        cur = qPolyNormalise cur0 ∧ qPolyIsNormal cur ∧ cur.length ≤ cur0.length ∧
        (BigRatArrayAt st rBufPtr cur ⋆
         BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length)) (cap - cur.length) ⋆ R) mJ)
    · intro _ mJ ⟨hEq, hNorm, hLe, hmJ⟩
      exact hAfter rLen cur mJ hLen hEq hNorm hLe hmJ
    · intro _ hExit
      fguard => hPos hNotPos
      · have hrPos : 0 < rLen.toNat := by c0_grind
        have hcurPos : 0 < cur.length := by omega
        have hSub : (rLen - (1 : BitVec 64)).toNat = cur.length - 1 := by c0_grind
        have hLastLt : cur.length - 1 < cur.length := Nat.sub_lt hcurPos Nat.zero_lt_one
        obtain ⟨hn, _, hdn, _, hld, _⟩ := cs_bigRatArrayAt_load_words hLastLt
          (fperm% hmL : (BigRatArrayAt st rBufPtr cur ⋆
            (BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length)) (cap - cur.length) ⋆ R))
            ml)
        fsteps_straight; rw [ptr_add_mul16, hSub]; refine wp_ld hld ?_
        fguard => hn1 hnNe1
        · fsteps_straight
          have hLast0 : cur[cur.length - 1]'hLastLt = 0 := (bigRat_atRat_num_zero_iff hdn).mp hn1
          have hPop := bigRatArrayAt_pop_last hcurPos (by omega) hmL
          have hTakeLen : (cur.take (cur.length - 1)).length = cur.length - 1 :=
            List.length_take_of_le (by omega)
          have hTakeNorm : qPolyNormalise (cur.take (cur.length - 1)) = qPolyNormalise cur0 := by
            rw [qPolyNormalise_take_last_zero hcurPos hLast0, hNormEq]
          exact ih (rLen - (1 : BitVec 64)) ml (by rw [hSub]; omega)
            ⟨cur.take (cur.length - 1), by rw [hTakeLen, hSub], by omega, hTakeNorm,
             by rw [hTakeLen]; exact hPop⟩
        · fsteps_straight
          have hLastNe : cur[cur.length - 1]'hLastLt ≠ 0 :=
            fun h0 => hnNe1 ((bigRat_atRat_num_zero_iff hdn).mpr h0)
          have hNormSelf : qPolyNormalise cur = cur :=
            qPolyNormalise_eq_self_of_last_ne hcurPos hLastNe
          exact hExit ml ⟨hNormSelf.symm.trans hNormEq, hNormSelf.symm, hLeCur, hmL⟩
      · fsteps_straight
        have hr0 : rLen.toNat = 0 := by c0_grind
        have hNil : cur = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hNil
        exact hExit ml ⟨hNormEq, rfl, hLeCur, hmL⟩
  · intro J hJ
    fsteps_straight
    have hToNat : (BitVec.ofNat 64 cur0.length).toNat = cur0.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hJ (BitVec.ofNat 64 cur0.length) m ⟨cur0, hToNat.symm, Nat.le_refl _, rfl, hm0⟩

/-- Reusable WP combinator for the inner trailing-zero trim loop that jumps directly to an outer
continuation `Jout : Cont [i64]` on loop exit (used by Loop 2b of `bq_poly_neg_rem_rat`). -/
private theorem wp_trim_loop_jump {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rBufPtr initLen : BitVec 64} {st : PoolState} {cur0 : FmpqPoly} {cap : Nat}
    {R : Mem 64 → Prop} {Jout : Cont [i64]} {m : Mem 64}
    (hInitLen : cur0.length = initLen.toNat) (hLe0 : cur0.length ≤ cap)
    (hm0 : (BigRatArrayAt st rBufPtr cur0 ⋆
      BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur0.length)) (cap - cur0.length) ⋆ R) m)
    (hDone : ∀ (rLenN : Val i64) (curN : FmpqPoly) (m' : Mem 64),
      curN.length = rLenN.toNat →
      curN = qPolyNormalise cur0 →
      qPolyIsNormal curN →
      curN.length ≤ cur0.length →
      (BigRatArrayAt st rBufPtr curN ⋆
       BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * curN.length)) (cap - curN.length) ⋆ R) m' →
      Jout (rLenN, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p6 =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                  args := (Arg.var p6.fst, Arg.imm 0, ()) } fun p7 =>
          .jnz (Arg.var p7.fst)
            (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                     args := (Arg.var p6.fst, Arg.imm 1, ()) } fun p8 =>
             .let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p8.fst, Arg.imm 16, ()) } fun p9 =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var rBufPtr, Arg.var p9.fst, ()) } fun pa =>
             .load i64 (Arg.var pa.fst) fun ld =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var ld, Arg.imm 1, ()) } fun pb =>
             .jnz (Arg.var pb.fst)
               (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                        args := (Arg.var p6.fst, Arg.imm 1, ()) } fun pc =>
                .jump Js.fst (Arg.var pc.fst, ()))
               (.jump Jout (Arg.var p6.fst, ())))
            (.jump Jout (Arg.var p6.fst, ()))) Blocks.nil)
        fun Js => .jump Js.fst (Arg.var initLen, ())) m := by
  apply wp_loop_vars1 (t1 := i64) (μ := fun tLen : BitVec 64 => tLen.toNat)
    (Inv := fun (tLen : BitVec 64) mt =>
      ∃ curT : FmpqPoly,
        curT.length = tLen.toNat ∧ curT.length ≤ cur0.length ∧
        qPolyNormalise curT = qPolyNormalise cur0 ∧
        (BigRatArrayAt st rBufPtr curT ⋆
         BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * curT.length)) (cap - curT.length) ⋆ R) mt)
  · intro _ tLen mt ihT ⟨curT, hTLen, hTLe, hTNorm, hmT⟩
    fguard => hTPos hTNotPos
    · have htPos : 0 < tLen.toNat := by c0_grind
      have hcurTPos : 0 < curT.length := by omega
      have hTSub : (tLen - (1 : BitVec 64)).toNat = curT.length - 1 := by c0_grind
      have hTLastLt : curT.length - 1 < curT.length := Nat.sub_lt hcurTPos Nat.zero_lt_one
      obtain ⟨hnT, _, hdnT, _, hldT, _⟩ := cs_bigRatArrayAt_load_words hTLastLt
        (fperm% hmT : (BigRatArrayAt st rBufPtr curT ⋆
          (BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * curT.length)) (cap - curT.length) ⋆ R))
          mt)
      fsteps_straight; rw [ptr_add_mul16, hTSub]; refine wp_ld hldT ?_
      fguard => hnT1 hnTNe1
      · fsteps_straight
        have hTLast0 : curT[curT.length - 1]'hTLastLt = 0 :=
          (bigRat_atRat_num_zero_iff hdnT).mp hnT1
        have hTPop := bigRatArrayAt_pop_last hcurTPos (by omega) hmT
        have hTakeLen : (curT.take (curT.length - 1)).length = curT.length - 1 :=
          List.length_take_of_le (by omega)
        have hTakeNorm : qPolyNormalise (curT.take (curT.length - 1)) = qPolyNormalise cur0 := by
          rw [qPolyNormalise_take_last_zero hcurTPos hTLast0, hTNorm]
        exact ihT (tLen - (1 : BitVec 64)) mt (by rw [hTSub]; omega)
          ⟨curT.take (curT.length - 1), by rw [hTakeLen, hTSub], by omega,
           hTakeNorm, by rw [hTakeLen]; exact hTPop⟩
      · fsteps_straight
        have hTLastNe : curT[curT.length - 1]'hTLastLt ≠ 0 :=
          fun h0 => hnTNe1 ((bigRat_atRat_num_zero_iff hdnT).mpr h0)
        have hTNormSelf : qPolyNormalise curT = curT :=
          qPolyNormalise_eq_self_of_last_ne hcurTPos hTLastNe
        exact hDone tLen curT mt hTLen (hTNormSelf.symm.trans hTNorm) hTNormSelf.symm hTLe hmT
    · fsteps_straight
      have ht0 : tLen.toNat = 0 := by c0_grind
      have hTNil : curT = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hTNil
      exact hDone tLen [] mt hTLen hTNorm rfl hTLe hmT
  · intro Jt hJt
    fsteps_straight
    exact hJt initLen m ⟨cur0, hInitLen, Nat.le_refl _, rfl, hm0⟩

/-- One-line repack of an unmodified focused element back into `BigRatArrayAt st p xs`. -/
private theorem bigRatArrayAt_repack_same {st : PoolState} {p : BitVec 64} {xs : List Rat}
    {i : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (BigRat.AtRat st (p + BitVec.ofNat 64 (16 * i)) (xs[i]'hi) ⋆
     (BigRatArrayAt st p (xs.take i) ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) (xs.drop (i + 1)) ⋆ R)) m) :
    (BigRatArrayAt st p xs ⋆ R) m := by
  have h := cs_bigRatArrayAt_unfocus hi hm
  rwa [List.set_getElem_self] at h

/-- Private `CsPoolMono` helper for four `BigRatArrayAt`s + constant frame. -/
private theorem csPoolMono_4arr {p1 p2 p3 p4 : BitVec 64} {xs1 xs2 xs3 xs4 : List Rat}
    {C : Mem 64 → Prop} :
    CsPoolMono (fun st => BigRatArrayAt st p1 xs1 ⋆ BigRatArrayAt st p2 xs2 ⋆
      BigRatArrayAt st p3 xs3 ⋆ BigRatArrayAt st p4 xs4 ⋆ C) :=
  ⟨fun _ _ _ hExt h => by fsep_apply! [bigRatArrayAt_mono hExt] at h; fperm h⟩

private theorem csPoolMono_3arr {p1 p2 p3 : BitVec 64} {xs1 xs2 xs3 : List Rat}
    {C : Mem 64 → Prop} :
    CsPoolMono (fun st => BigRatArrayAt st p1 xs1 ⋆ BigRatArrayAt st p2 xs2 ⋆
      BigRatArrayAt st p3 xs3 ⋆ C) :=
  ⟨fun _ _ _ hExt h => by fsep_apply! [bigRatArrayAt_mono hExt] at h; fperm h⟩

private theorem csPoolMono_rat_3arr {pr p1 p2 p3 : BitVec 64} {qr : Rat}
    {xs1 xs2 xs3 : List Rat} {C : Mem 64 → Prop} :
    CsPoolMono (fun st => BigRat.AtRat st pr qr ⋆ BigRatArrayAt st p1 xs1 ⋆
      BigRatArrayAt st p2 xs2 ⋆ BigRatArrayAt st p3 xs3 ⋆ C) :=
  ⟨fun _ _ _ hExt h => by
    fsep_apply! [BigRat.AtRat.mono hExt, bigRatArrayAt_mono hExt] at h; fperm h⟩

/-- `Γ`-parametric FrameCalc V2.10b WP proof for `bq_poly_neg_rem_rat` (in-place exact negated
Euclidean remainder `-rem(A, B)` in `Q[x]` against `qPolyNegRem`). -/
public theorem bq_poly_neg_rem_rat_wp (Γ : Env)
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec) :
    ∀ xs m Q X, bqPolyNegRemRatSpec xs m Q X →
      Func.wp Γ bq_poly_neg_rem_rat.body xs m Q X := by
  dsimp [bq_poly_neg_rem_rat]
  rintro ⟨poolPtr, rBufPtr, rLenPtr, bBufPtr, bLen, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, A, B, R, hStWf, hAFit, hBLen, hBFit, hm, hQ⟩
  dsimp only [Func.wp, bq_poly_neg_rem_rat_body]
  -- 1. Check `b_len == 0`
  fguard => hb0 hbNe0
  · fsteps_straight
    have hBNil : B = [] := List.eq_nil_of_length_eq_zero (by rw [hBLen, hb0]; rfl)
    exact (hQ 3#64 st m (Or.inr (Or.inr rfl)) hStWf (PoolState.Extends.refl st)
      ⟨fun _ => Or.inl hBNil, fun _ => rfl⟩).2.1 rfl hm
  · have hBPos : 0 < B.length := by
      have h0 : bLen.toNat ≠ 0 := fun h => hbNe0 (BitVec.eq_of_toNat_eq h)
      omega
    have hBNe : B ≠ [] := fun h => by subst h; simp at hBPos
    have hBTop : (bLen - (1 : BitVec 64)).toNat = B.length - 1 := by c0_grind
    have hBTopLt : B.length - 1 < B.length := Nat.sub_lt hBPos Nat.zero_lt_one
    obtain ⟨hnB, _, hdnB, _, hldB, _⟩ := cs_bigRatArrayAt_load_words hBTopLt
      (fperm% hm : (BigRatArrayAt st bBufPtr B ⋆ _) m)
    fsteps_straight; rw [ptr_add_mul16, hBTop]; refine wp_ld hldB ?_
    fguard => hnB1 hnBNe1
    · fsteps_straight
      have hBLast0 : polyLastD B 0 = 0 := by
        rw [polyLastD_eq_getElem hBPos]; exact (bigRat_atRat_num_zero_iff hdnB).mp hnB1
      exact (hQ 3#64 st m (Or.inr (Or.inr rfl)) hStWf (PoolState.Extends.refl st)
        ⟨fun _ => Or.inr hBLast0, fun _ => rfl⟩).2.1 rfl hm
    · have hBLastNe : B[B.length - 1]'hBTopLt ≠ 0 :=
        fun h0 => hnBNe1 ((bigRat_atRat_num_zero_iff hdnB).mpr h0)
      have hBNotDeg : ¬ (B = [] ∨ polyLastD B 0 = 0) := by
        rintro (h | h)
        · exact hBNe h
        · rw [polyLastD_eq_getElem hBPos] at h; exact hBLastNe h
      have hBNorm : qPolyIsNormal B := (qPolyNormalise_eq_self_of_last_ne hBPos hBLastNe).symm
      have hOom : ∀ {cur : FmpqPoly} {st' : PoolState} {m' : Mem 64},
          st'.Wf → st.Extends st' → cur.length ≤ A.length →
          (BiPool.At poolPtr st' ⋆ BigRatArrayAt st' rBufPtr cur ⋆
           BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length)) (A.length - cur.length) ⋆
           cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
           BigRatArrayAt st' bBufPtr B ⋆ BigRatSlotsAt scrPtr 4 ⋆ R) m' →
          Q (0#64, ()) m' := by
        intro cur st' m' hWf' hExt' hLe hm'
        have hMrg := bigRatArrayAt_slots_merge hLe
          (fperm% hm' : (BigRatArrayAt st' rBufPtr cur ⋆
            BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length))
              (A.length - cur.length) ⋆ _) m')
        exact (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt'
          ⟨fun h => absurd h (by decide), fun h => absurd h hBNotDeg⟩).2.2 rfl (fperm% hMrg)
      -- 2. Load `*r_len_io = A.length`, then run initial trim loop
      fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hm)) ?_; fsteps_straight
      have hmTrim0 : (BigRatArrayAt st rBufPtr A ⋆
          BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * A.length)) (A.length - A.length) ⋆
          (BiPool.At poolPtr st ⋆ cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
           BigRatArrayAt st bBufPtr B ⋆ BigRatSlotsAt scrPtr 4 ⋆ R)) m := by
        rw [Nat.sub_self, show BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * A.length)) 0 = emp
          from rfl, sep_emp]
        fperm hm
      refine wp_trim_loop hAFit (Nat.le_refl _) hmTrim0 ?_
      intro rLenInit curInit mInit hRLenInit hCurInitEq hCurInitNorm hCurInitLe hmInit
      -- 3. Outer Euclidean reduction loop `while (r_len >= b_len)`
      fsteps_straight
      apply wp_loop_vars1 (t1 := i64) (μ := fun rLen : BitVec 64 => rLen.toNat)
        (Inv := fun (rLen : BitVec 64) ml =>
          ∃ (cur : FmpqPoly) (stCur : PoolState),
            cur.length = rLen.toNat ∧ cur.length ≤ A.length ∧
            qPolyIsNormal cur ∧ qPolyRem cur B = qPolyRem A B ∧
            stCur.Wf ∧ st.Extends stCur ∧
            (BiPool.At poolPtr stCur ⋆ BigRatArrayAt stCur rBufPtr cur ⋆
             BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length)) (A.length - cur.length) ⋆
             cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
             BigRatArrayAt stCur bBufPtr B ⋆ BigRatSlotsAt scrPtr 4 ⋆ R) ml)
      · intro Jout rLen ml ihOut ⟨cur, stCur, hCurLen, hCurLe, hCurNorm, hRemEq,
          hStCurWf, hStCurExt, hmL⟩
        fguard => hUge hNotUge
        · -- `r_len >= b_len`: one Euclidean elimination step + inner trim
          have hGe : B.length ≤ cur.length := by c0_grind
          have hCurPos : 0 < cur.length := by omega
          have hShiftNat : (rLen - bLen).toNat = cur.length - B.length := by c0_grind
          have hCurTopNat : (rLen - (1 : BitVec 64)).toNat = cur.length - 1 := by c0_grind
          have hCurTopLt : cur.length - 1 < cur.length := Nat.sub_lt hCurPos Nat.zero_lt_one
          let shift : Nat := cur.length - B.length
          let qTerm : Rat := (cur[cur.length - 1]'hCurTopLt) / (B[B.length - 1]'hBTopLt)
          rw [bigRatSlotsAt_4 scrPtr] at hmL
          have hFocR := cs_bigRatArrayAt_focus hCurTopLt
            (fperm% hmL : (BigRatArrayAt stCur rBufPtr cur ⋆ _) ml)
          have hFocB := cs_bigRatArrayAt_focus hBTopLt
            (fperm% hFocR : (BigRatArrayAt stCur bBufPtr B ⋆ _) ml)
          fsteps_straight; dsimp only; rw [ptr_add_mul16, hCurTopNat, ptr_add_mul16, hBTop]
          let Rdiv : PoolState → Mem 64 → Prop := fun st' =>
            BigRatArrayAt st' rBufPtr (cur.take (cur.length - 1)) ⋆
            BigRatArrayAt st' (rBufPtr + BitVec.ofNat 64 (16 * (cur.length - 1 + 1)))
              (cur.drop (cur.length - 1 + 1)) ⋆
            BigRatArrayAt st' bBufPtr (B.take (B.length - 1)) ⋆
            BigRatArrayAt st' (bBufPtr + BitVec.ofNat 64 (16 * (B.length - 1 + 1)))
              (B.drop (B.length - 1 + 1)) ⋆
            (BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length)) (A.length - cur.length) ⋆
             cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
             BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
             BigRat.Slot (scrPtr + 48#64) ⋆ R)
          haveI : CsPoolMono Rdiv := csPoolMono_4arr
          refine wp_br_div_atRat (R := Rdiv)
            (cur[cur.length - 1]'hCurTopLt) (B[B.length - 1]'hBTopLt)
            hDiv hStCurWf (fperm% hFocB) ?_ ?_
          · intro st1 m1 hWf1 hExt1 hm1
            have hReB := bigRatArrayAt_repack_same hBTopLt
              (by fperm hm1 : (BigRat.AtRat st1 _ (B[B.length - 1]'hBTopLt) ⋆
                (BigRatArrayAt st1 bBufPtr _ ⋆ BigRatArrayAt st1 _ _ ⋆ _)) m1)
            have hReR := bigRatArrayAt_repack_same hCurTopLt
              (by fperm hReB : (BigRat.AtRat st1 _ (cur[cur.length - 1]'hCurTopLt) ⋆
                (BigRatArrayAt st1 rBufPtr _ ⋆ BigRatArrayAt st1 _ _ ⋆ _)) m1)
            exact hOom hWf1 (PoolState.Extends.trans hStCurExt hExt1) hCurLe
              (by rw [bigRatSlotsAt_4 scrPtr]; fperm hReR)
          · intro st1 m1 hWf1 hExt1 _ hm1
            have hExt01 := PoolState.Extends.trans hStCurExt hExt1
            have hReB := bigRatArrayAt_repack_same hBTopLt
              (by fperm hm1 : (BigRat.AtRat st1 _ (B[B.length - 1]'hBTopLt) ⋆
                (BigRatArrayAt st1 bBufPtr _ ⋆ BigRatArrayAt st1 _ _ ⋆ _)) m1)
            have hReR := bigRatArrayAt_repack_same hCurTopLt
              (by fperm hReB : (BigRat.AtRat st1 _ (cur[cur.length - 1]'hCurTopLt) ⋆
                (BigRatArrayAt st1 rBufPtr _ ⋆ BigRatArrayAt st1 _ _ ⋆ _)) m1)
            -- Inner elimination loop `while (k < b_top)`
            fsteps_straight
            apply wp_loop_vars1 (t1 := i64) (μ := fun k : BitVec 64 => (B.length - 1) - k.toNat)
              (Inv := fun (k : BitVec 64) mk =>
                k.toNat ≤ B.length - 1 ∧
                ∃ stK : PoolState, stK.Wf ∧ st.Extends stK ∧
                  (BiPool.At poolPtr stK ⋆
                   BigRatArrayAt stK rBufPtr (qPolySubShiftPrefix cur B qTerm shift k.toNat) ⋆
                   BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length))
                     (A.length - cur.length) ⋆
                   cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
                   BigRatArrayAt stK bBufPtr B ⋆
                   BigRat.AtRat stK scrPtr qTerm ⋆
                   BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
                   BigRat.Slot (scrPtr + 48#64) ⋆ R) mk)
            · intro _ k mk ihK ⟨hkLe, stK, hStKWf, hStKExt, hmK⟩
              fguard => hKLtBv hKNotLt
              · have hkLt : k.toNat < B.length - 1 := by c0_grind
                have hkBLt : k.toNat < B.length := by omega
                have hShKNat : ((rLen - bLen) + k).toNat = shift + k.toNat := by c0_grind
                have hShKLt : shift + k.toNat <
                    (qPolySubShiftPrefix cur B qTerm shift k.toNat).length := by
                  rw [qPolySubShiftPrefix_length]; dsimp only [shift]; omega
                have hFocBK := cs_bigRatArrayAt_focus hkBLt
                  (fperm% hmK : (BigRatArrayAt stK bBufPtr B ⋆ _) mk)
                fsteps_straight; dsimp only; rw [scr_off1, ptr_add_mul16]
                let Rmul : PoolState → Mem 64 → Prop := fun st' =>
                  BigRatArrayAt st' rBufPtr (qPolySubShiftPrefix cur B qTerm shift k.toNat) ⋆
                  BigRatArrayAt st' bBufPtr (B.take k.toNat) ⋆
                  BigRatArrayAt st' (bBufPtr + BitVec.ofNat 64 (16 * (k.toNat + 1)))
                    (B.drop (k.toNat + 1)) ⋆
                  (BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length))
                     (A.length - cur.length) ⋆
                   cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
                   BigRat.Slot (scrPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 48#64) ⋆ R)
                haveI : CsPoolMono Rmul := csPoolMono_3arr
                refine wp_br_mul_atRat (R := Rmul) qTerm (B[k.toNat]'hkBLt) hMul hStKWf
                  (fperm% hFocBK) ?_ ?_
                · intro st2 m2 hWf2 hExt2 hm2
                  have hReB2 := bigRatArrayAt_repack_same hkBLt
                    (by fperm hm2 : (BigRat.AtRat st2 _ (B[k.toNat]'hkBLt) ⋆
                      (BigRatArrayAt st2 bBufPtr _ ⋆ BigRatArrayAt st2 _ _ ⋆ _)) m2)
                  have hSc := csScrub4 scrPtr hReB2
                  have hLenEq : (qPolySubShiftPrefix cur B qTerm shift k.toNat).length =
                      cur.length := qPolySubShiftPrefix_length cur B qTerm shift k.toNat
                  exact hOom (cur := qPolySubShiftPrefix cur B qTerm shift k.toNat) hWf2
                    (PoolState.Extends.trans hStKExt hExt2) (by omega)
                    (by rw [hLenEq, bigRatSlotsAt_4 scrPtr]; fperm hSc)
                · intro st2 m2 hWf2 hExt2 hm2
                  have hExt02 := PoolState.Extends.trans hStKExt hExt2
                  have hReB2 := bigRatArrayAt_repack_same hkBLt
                    (by fperm hm2 : (BigRat.AtRat st2 _ (B[k.toNat]'hkBLt) ⋆
                      (BigRatArrayAt st2 bBufPtr _ ⋆ BigRatArrayAt st2 _ _ ⋆ _)) m2)
                  let curK := qPolySubShiftPrefix cur B qTerm shift k.toNat
                  have hFocRK := cs_bigRatArrayAt_focus hShKLt
                    (fperm% hReB2 : (BigRatArrayAt st2 rBufPtr curK ⋆ _) m2)
                  fsteps_straight; dsimp only; rw [scr_off2, scr_off1, ptr_add_mul16, hShKNat]
                  let Rsub : PoolState → Mem 64 → Prop := fun st' =>
                    BigRat.AtRat st' scrPtr qTerm ⋆
                    BigRatArrayAt st' bBufPtr B ⋆
                    BigRatArrayAt st' rBufPtr (curK.take (shift + k.toNat)) ⋆
                    BigRatArrayAt st' (rBufPtr + BitVec.ofNat 64 (16 * (shift + k.toNat + 1)))
                      (curK.drop (shift + k.toNat + 1)) ⋆
                    (BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length))
                       (A.length - cur.length) ⋆
                     cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
                     BigRat.Slot (scrPtr + 48#64) ⋆ R)
                  haveI : CsPoolMono Rsub := csPoolMono_rat_3arr
                  refine wp_br_sub_atRat (R := Rsub)
                    (curK[shift + k.toNat]'hShKLt) (qTerm * B[k.toNat]'hkBLt)
                    hSub hWf2 (fperm% hFocRK) ?_ ?_
                  · intro st3 m3 hWf3 hExt3 hm3
                    have hReR3 := bigRatArrayAt_repack_same hShKLt
                      (by fperm hm3 : (BigRat.AtRat st3 _ (curK[shift + k.toNat]'hShKLt) ⋆
                        (BigRatArrayAt st3 rBufPtr _ ⋆ BigRatArrayAt st3 _ _ ⋆ _)) m3)
                    have hSc := csScrub4 scrPtr hReR3
                    have hLenEq : curK.length = cur.length :=
                      qPolySubShiftPrefix_length cur B qTerm shift k.toNat
                    exact hOom (cur := curK) hWf3 (PoolState.Extends.trans hExt02 hExt3) (by omega)
                      (by rw [hLenEq, bigRatSlotsAt_4 scrPtr]; fperm hSc)
                  · intro st3 m3 hWf3 hExt3 hm3
                    have hExt03 := PoolState.Extends.trans hExt02 hExt3
                    obtain ⟨hnC, hdC, hl1, hs1, hl2, hs2, hmCp⟩ := bigRat_overwrite_copy_interleaved
                      (fperm% hm3 : (BigRat.AtRat st3
                        (rBufPtr + BitVec.ofNat 64 (16 * (shift + k.toNat)))
                        (curK[shift + k.toNat]'hShKLt) ⋆
                        BigRat.AtRat st3 (scrPtr + 32#64)
                          (curK[shift + k.toNat]'hShKLt - qTerm * B[k.toNat]'hkBLt) ⋆ _) m3)
                    fsteps_straight; dsimp only; rw [scr_off2]; refine wp_ld hl1 ?_
                    fsteps_straight; rw [ptr_add_mul16, hShKNat]; refine wp_st hs1 ?_
                    fsteps_straight; dsimp only; rw [scr_off2]; refine wp_ld hl2 ?_
                    fsteps_straight; dsimp only; rw [ptr_add_mul16, hShKNat]; refine wp_st hs2 ?_
                    fsteps_straight
                    have hReR3 := cs_bigRatArrayAt_unfocus hShKLt
                      (by fperm hmCp : (BigRat.AtRat st3 _
                        (curK[shift + k.toNat]'hShKLt - qTerm * B[k.toNat]'hkBLt) ⋆
                        (BigRatArrayAt st3 rBufPtr (curK.take (shift + k.toNat)) ⋆
                         BigRatArrayAt st3 _ (curK.drop (shift + k.toNat + 1)) ⋆ _)) _)
                    have hStepEq : curK.set (shift + k.toNat)
                        (curK[shift + k.toNat]'hShKLt - qTerm * B[k.toNat]'hkBLt) =
                        qPolySubShiftPrefix cur B qTerm shift (k.toNat + 1) :=
                      qPolySubShiftPrefix_step cur B qTerm shift k.toNat hkBLt
                        (by dsimp only [shift]; omega)
                    rw [hStepEq] at hReR3
                    have hSc1 := bigRat_atRat_to_slot_sep
                      (fperm% hReR3 : (BigRat.AtRat st3 (scrPtr + 16#64) _ ⋆ _) _)
                    have hSc2 := bigRat_atRat_to_slot_sep
                      (fperm% hSc1 : (BigRat.AtRat st3 (scrPtr + 32#64) _ ⋆ _) _)
                    have hk1 : (k + 1#64).toNat = k.toNat + 1 := by c0_grind
                    exact ihK (k + 1#64) _ (by rw [hk1]; omega)
                      ⟨by rw [hk1]; omega, st3, hWf3, hExt03, by rw [hk1]; fperm hSc2⟩
              · -- Exit of inner elimination loop: zero top slot, decrement `r_len`, run inner trim
                have hkEq : k.toNat = B.length - 1 := by c0_grind
                rw [hkEq] at hmK
                let curMid := qPolySubShiftPrefix cur B qTerm shift (B.length - 1)
                have hMidLen : curMid.length = cur.length :=
                  qPolySubShiftPrefix_length cur B qTerm shift (B.length - 1)
                have hMidTopLt : cur.length - 1 < curMid.length := by omega
                have hFocTop := cs_bigRatArrayAt_focus hMidTopLt
                  (fperm% hmK : (BigRatArrayAt stK rBufPtr curMid ⋆ _) mk)
                have hDropNil : curMid.drop (cur.length - 1 + 1) = [] :=
                  List.drop_eq_nil_of_le (by omega)
                rw [hDropNil] at hFocTop
                simp only [BigRatArrayAt, sep_emp] at hFocTop
                have hTopSlot := bigRat_atRat_to_slot_sep hFocTop
                obtain ⟨hstZ1, hstZ2, hmZ⟩ := bigRat_slot_write_zero (st := stK) hTopSlot
                fsteps_straight; dsimp only; rw [ptr_add_mul16, hCurTopNat]
                refine wp_st_imm hstZ1 ?_; fsteps_straight; dsimp only
                rw [ptr_add_mul16, hCurTopNat]; refine wp_st_imm hstZ2 ?_; fsteps_straight
                -- Scrub top slot (now holding 0) into `BigRatSlotsAt` and scrub `scr[0]`
                have hTopSlot' := bigRat_atRat_to_slot_sep hmZ
                have hSc4 := csScrub4 scrPtr hTopSlot'
                let curNextRaw := curMid.take (cur.length - 1)
                have hRawLen : curNextRaw.length = cur.length - 1 := by
                  rw [List.length_take, hMidLen]; omega
                have hCapSplit : A.length - curNextRaw.length = 1 + (A.length - cur.length) := by
                  omega
                let mZ0 := storeMem
                  (storeMem mk i64 (rBufPtr + BitVec.ofNat 64 (16 * (cur.length - 1))) 1#64) i64
                  (rBufPtr + BitVec.ofNat 64 (16 * (cur.length - 1)) + 8#64) 3#64
                have hmRaw : (BigRatArrayAt stK rBufPtr curNextRaw ⋆
                    BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * curNextRaw.length))
                      (A.length - curNextRaw.length) ⋆
                    (BiPool.At poolPtr stK ⋆ cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
                     BigRatArrayAt stK bBufPtr B ⋆ BigRatSlotsAt scrPtr 4 ⋆ R)) mZ0 := by
                  rw [hCapSplit, cs_bigRatSlotsAt_add, Nat.mul_one]
                  have hOne : BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * curNextRaw.length)) 1 =
                      BigRat.Slot (rBufPtr + BitVec.ofNat 64 (16 * curNextRaw.length)) := by
                    simp [BigRatSlotsAt, sep_emp]
                  have hPtr : rBufPtr + BitVec.ofNat 64 (16 * curNextRaw.length) +
                      BitVec.ofNat 64 16 = rBufPtr + BitVec.ofNat 64 (16 * cur.length) := by
                    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
                  rw [hOne, hPtr, hRawLen, bigRatSlotsAt_4 scrPtr]
                  fperm hSc4
                refine wp_trim_loop_jump (by rw [hRawLen, hCurTopNat]) (by omega) hmRaw ?_
                intro rLenN curN mN hRLenN hNextEq hNextNorm hNextLe hmN
                have hStepEq : curN = qPolyRemStep cur B := by
                  rw [hNextEq, qPolyRemStep_eq_subShift_norm hCurNorm hBNorm hBPos hGe]
                have hRemNext : qPolyRem curN B = qPolyRem A B := by
                  rw [hStepEq, qPolyRem_step_eq hCurNorm hBNorm hBPos hGe, hRemEq]
                exact ihOut rLenN mN (by omega)
                  ⟨curN, stK, hRLenN, by omega, hNextNorm, hRemNext,
                   hStKWf, hStKExt, fperm% hmN⟩
            · intro Jk hJk
              fsteps_straight
              exact hJk 0#64 m1 ⟨Nat.zero_le _, st1, hWf1, hExt01, by
                simp only [BitVec.toNat_zero, qPolySubShiftPrefix]; fperm hReR⟩
        · -- `r_len < b_len`: `cur = qPolyRem A B`, run negation loop, store `*r_len_io`, return 1
          have hLt : cur.length < B.length := by c0_grind
          have hCurIsRem : cur = qPolyRem A B := by
            rw [← hRemEq, qPolyRem_of_lt_st hCurNorm hBNorm hBPos hLt]
          rw [bigRatSlotsAt_4 scrPtr] at hmL
          obtain ⟨hstZ1, hstZ2, hmZ3⟩ := bigRat_slot_write_zero (st := stCur)
            (fperm% hmL : (BigRat.Slot (scrPtr + 48#64) ⋆ _) ml)
          fsteps_straight; dsimp only; rw [scr_off3]; refine wp_st_imm hstZ1 ?_
          fsteps_straight; dsimp only; rw [scr_off3]; refine wp_st_imm hstZ2 ?_
          fsteps_straight
          let mZ := storeMem (storeMem ml i64 (scrPtr + 48#64) 1#64) i64
            (scrPtr + 48#64 + 8#64) 3#64
          apply wp_loop_vars1 (t1 := i64) (μ := fun j : BitVec 64 => cur.length - j.toNat)
            (Inv := fun (j : BitVec 64) mj =>
              j.toNat ≤ cur.length ∧
              ∃ stJ : PoolState, stJ.Wf ∧ st.Extends stJ ∧
                (BiPool.At poolPtr stJ ⋆
                 BigRatArrayAt stJ rBufPtr (negPrefixList cur j.toNat) ⋆
                 BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length))
                   (A.length - cur.length) ⋆
                 cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
                 BigRatArrayAt stJ bBufPtr B ⋆
                 BigRat.Slot scrPtr ⋆ BigRat.Slot (scrPtr + 16#64) ⋆
                 BigRat.Slot (scrPtr + 32#64) ⋆ BigRat.AtRat stJ (scrPtr + 48#64) 0 ⋆ R) mj)
          · intro _ j mj ihJ ⟨hjLe, stJ, hStJWf, hStJExt, hmJ⟩
            fguard => hJLtBv hJNotLt
            · have hjLt : j.toNat < cur.length := by c0_grind
              let curJ := negPrefixList cur j.toNat
              have hjLen : j.toNat < curJ.length := by rw [negPrefixList_length]; exact hjLt
              have hFocJ := cs_bigRatArrayAt_focus hjLen
                (fperm% hmJ : (BigRatArrayAt stJ rBufPtr curJ ⋆ _) mj)
              fsteps_straight; dsimp only; rw [scr_off2, scr_off3, ptr_add_mul16]
              let Rneg : PoolState → Mem 64 → Prop := fun st' =>
                BigRatArrayAt st' bBufPtr B ⋆
                BigRatArrayAt st' rBufPtr (curJ.take j.toNat) ⋆
                BigRatArrayAt st' (rBufPtr + BitVec.ofNat 64 (16 * (j.toNat + 1)))
                  (curJ.drop (j.toNat + 1)) ⋆
                (BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * cur.length))
                   (A.length - cur.length) ⋆
                 cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
                 BigRat.Slot scrPtr ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ R)
              haveI : CsPoolMono Rneg := csPoolMono_3arr
              refine wp_br_sub_atRat (R := Rneg) 0 (curJ[j.toNat]'hjLen) hSub hStJWf
                (fperm% hFocJ) ?_ ?_
              · intro st2 m2 hWf2 hExt2 hm2
                have hReJ := bigRatArrayAt_repack_same hjLen
                  (by fperm hm2 : (BigRat.AtRat st2 _ (curJ[j.toNat]'hjLen) ⋆
                    (BigRatArrayAt st2 rBufPtr _ ⋆ BigRatArrayAt st2 _ _ ⋆ _)) m2)
                have hSc := csScrub4 scrPtr hReJ
                have hLenEq : curJ.length = cur.length := negPrefixList_length cur j.toNat
                exact hOom (cur := curJ) hWf2 (PoolState.Extends.trans hStJExt hExt2) (by omega)
                  (by rw [hLenEq, bigRatSlotsAt_4 scrPtr]; fperm hSc)
              · intro st2 m2 hWf2 hExt2 hm2
                have hExt02 := PoolState.Extends.trans hStJExt hExt2
                obtain ⟨hnN, hdN, hl1, hs1, hl2, hs2, hmCp⟩ := bigRat_overwrite_copy_interleaved
                  (fperm% hm2 : (BigRat.AtRat st2 (rBufPtr + BitVec.ofNat 64 (16 * j.toNat))
                    (curJ[j.toNat]'hjLen) ⋆
                    BigRat.AtRat st2 (scrPtr + 32#64) (0 - curJ[j.toNat]'hjLen) ⋆ _) m2)
                fsteps_straight; dsimp only; rw [scr_off2]; refine wp_ld hl1 ?_
                fsteps_straight; rw [ptr_add_mul16]; refine wp_st hs1 ?_
                fsteps_straight; dsimp only; rw [scr_off2]; refine wp_ld hl2 ?_
                fsteps_straight; dsimp only; rw [ptr_add_mul16]; refine wp_st hs2 ?_
                fsteps_straight
                have hReJ := cs_bigRatArrayAt_unfocus hjLen
                  (by fperm hmCp : (BigRat.AtRat st2 _ (0 - curJ[j.toNat]'hjLen) ⋆
                    (BigRatArrayAt st2 rBufPtr (curJ.take j.toNat) ⋆
                     BigRatArrayAt st2 _ (curJ.drop (j.toNat + 1)) ⋆ _)) _)
                have hZeroSub : (0 : Rat) - curJ[j.toNat]'hjLen = -(cur[j.toNat]'hjLt) := by
                  rw [negPrefixList_getElem_self cur hjLt]; grind
                rw [hZeroSub, negPrefixList_step cur hjLt] at hReJ
                have hSc2 := bigRat_atRat_to_slot_sep
                  (fperm% hReJ : (BigRat.AtRat st2 (scrPtr + 32#64) _ ⋆ _) _)
                have hj1 : (j + 1#64).toNat = j.toNat + 1 := by c0_grind
                exact ihJ (j + 1#64) _ (by rw [hj1]; omega)
                  ⟨by rw [hj1]; omega, st2, hWf2, hExt02, by rw [hj1]; fperm hSc2⟩
            · fsteps_straight
              have hjEq : j.toNat = cur.length := by c0_grind
              rw [hjEq, negPrefixList_full] at hmJ
              have hNegEq : cur.map (fun c => -c) = qPolyNegRem A B := by
                unfold qPolyNegRem
                rw [← hCurIsRem, qPolyNeg_of_normal hCurNorm]
              have hNegLen : (qPolyNegRem A B).length = cur.length := by
                rw [← hNegEq, List.length_map]
              have hRLenBv : rLen = BitVec.ofNat 64 (qPolyNegRem A B).length := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hNegLen, hCurLen]
              obtain ⟨hStOk, hmStore⟩ := store_cell64 rLen
                (fperm% hmJ : (cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆ _) mj)
              refine wp_st hStOk ?_; fsteps_straight
              have hSc := csScrub4 scrPtr hmStore
              rw [hNegEq, ← hNegLen] at hSc
              rw [hRLenBv] at hSc ⊢
              exact (hQ 1#64 stJ _ (Or.inr (Or.inl rfl)) hStJWf hStJExt
                ⟨fun h => absurd h (by decide), fun h => absurd h hBNotDeg⟩).1 rfl
                (by omega) (by rw [bigRatSlotsAt_4 scrPtr]; fperm hSc)
          · intro Jj hJj
            fsteps_straight
            exact hJj 0#64 mZ ⟨Nat.zero_le _, stCur, hStCurWf, hStCurExt, by
              simp only [BitVec.toNat_zero, negPrefixList_zero]; fperm hmZ3⟩
      · intro J0 hJ0
        fsteps_straight
        have hInitRem : qPolyRem curInit B = qPolyRem A B := by
          unfold qPolyRem; rw [hCurInitEq, qPolyNormalise_idemp_st]
        exact hJ0 rLenInit mInit
          ⟨curInit, st, hRLenInit, hCurInitLe, hCurInitNorm, hInitRem,
           hStWf, PoolState.Extends.refl st, fperm% hmInit⟩

/-! ## 6. `<= std3` Compile-Time Axiom Guards (`100%` of Public Theorems) -/

#assert_std3 bq_poly_eval_rat_wp
#assert_std3 bq_poly_neg_rem_rat_wp
#assert_std3 bq_sturm_variations_rat_wp
#assert_std3 bq_iso_bisect_step_rat_wp

end LeanQbe.T.Examples.BRep.Query.Proofs
