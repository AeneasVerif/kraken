/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalLoop
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Top-Level FrameCalc WP Proofs for `lk_level_is_geq` & `lk_level_is_equivalent`
(`Core/ProofsLevelCanonicalMain.lean`)

Completes the `Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry`, `framecalc.check true`
WP soundness proofs of Lean `4.38.0` `Core/Level.lean:lk_level_is_geq` (with `Level.Canonical`
fallback) and `Core/Level.lean:lk_level_is_equivalent` (via `geq u v && geq v u` fallback).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalMain

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalDom
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonical
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalStep
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalLoop
open scoped LeanQbe.T.FC

local fc_simp_set! wpM := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_select_eq,
  wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge, vals_nil, vals_cons,
  Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there, evalBits_eq_beq, evalBits_ne_bne,
  evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq, evalBits_uge_eq, lift1, lift2, liftCmp,
  shl_three, cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true,
  beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true, BitVec.reduceToNat, Nat.reduceMod,
  Nat.reduceLeDiff]

private abbrev nBin32 (op : OpCode [i32, i32] [i32]) (a b : Arg Val i32)
    {rs : List Ty} (k : BitVec 32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := op, args := (a, b, ()) } fun p => k p.1

private theorem wp_blocks_get_here {Γ : Env} {rs ts : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {bs : Blocks Val Cont rs sig} {xs : Tup Val ts}
    (h : wp Γ Q X (b xs) m) :
    wp Γ Q X (Blocks.get (Blocks.cons b bs) .here xs) m := h

private abbrev lkCanOuterTs : List Ty :=
  [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i32, i32]

private theorem lkCanOuterPass_wp {Γ : Env} {rt pool : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} (ops : LkLevelWorldOps W) (cops : LkLevelCanonOps W)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    {s : σ} {ext : AllocMap} {F : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    {Lout : Cont lkCanOuterTs} {b : LkCanBufSt} {al nl mid root : BitVec 64} {pass : BitVec 32}
    {baseAtoms : List LkCanAtomRec} {rootL : LkLevel} {m : Mem 64}
    (hpass01 : pass = 0#32 ∨ pass = 1#32)
    (hRaw : b.RawInv ext) (hNWf : LkCanBufSt.NamesWf W s b)
    (hstkNil : b.stkWords = []) (hal : al.toNat = b.atomRecs.length)
    (hnl : nl.toNat = b.nameRecs.length) (hrootR : W.RealL s rootL root)
    (hrootD : rootL.structDepth < 2 ^ 63) (hbaseEq : b.atomRecs = baseAtoms)
    (hm : b.Mem W s ext F m)
    (hCont : ∀ (b3 : LkCanBufSt) al3 nl3 (oom3 : BitVec 32) m3,
      b3.RawInv ext → LkCanBufSt.NamesWf W s b3 → al3.toNat = b3.atomRecs.length →
      nl3.toNat = b3.nameRecs.length → (oom3 = 0#32 ∨ oom3 = 1#32) →
      (oom3 = 0#32 →
        b3.stkWords = [] ∧ b3.atomRecs.take baseAtoms.length = baseAtoms ∧
        b3.atomRecs.map LkCanAtomRec.atom =
          baseAtoms.map LkCanAtomRec.atom ++ lkCanonExpand rootL [] 0 []) →
      b3.Mem W s ext F m3 →
      Lout (b3.stkCap, b3.pathCap, b3.atomCap, b3.nameCap, b3.stkPtr, b3.pathPtr,
        b3.atomPtr, b3.namePtr, al3, nl3, if pass = 0#32 then al3 else mid, oom3,
        pass + 1#32, ()) m3) :
    wp Γ Q X
      (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 0) (Arg.imm 0)
        (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 1) (Arg.var root)
          (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 2) (Arg.imm 0)
            (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 3) (Arg.imm 0)
              (eCanInnerLoop rt pool
                (Arg.var b.stkCap, Arg.var b.pathCap, Arg.var b.atomCap, Arg.var b.nameCap,
                 Arg.var b.stkPtr, Arg.var b.pathPtr, Arg.var b.atomPtr, Arg.var b.namePtr,
                 Arg.var al, Arg.var nl, Arg.var 0#32, Arg.imm 0, Arg.imm 1, ())
                (fun p =>
                  Expr.group (sig := [[i64]]) (fun _Jm =>
                    Blocks.cons (fun pm =>
                      nBin32 (OpCode.add i32) (Arg.var pass) (Arg.imm 1) fun pn =>
                      Expr.jump Lout (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
                        Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1,
                        Arg.var p.2.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.2.1,
                        Arg.var p.2.2.2.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.2.2.2.1,
                        Arg.var pm.1, Arg.var p.2.2.2.2.2.2.2.2.2.2.1, Arg.var pn, ()))
                    Blocks.nil) fun Jm =>
                  nCmp32 CmpOp.eq (Arg.var pass) (Arg.imm 0) fun cp =>
                  Expr.jnz (Arg.var cp)
                    (Expr.jump Jm.1 (Arg.var p.2.2.2.2.2.2.2.2.1, ()))
                    (Expr.jump Jm.1 (Arg.var mid, ())))))))) m := by
  refine lkCanBuf_resetPass_wp (root := root) (rootL := rootL) hRaw hNWf hstkNil hm
    fun m2 hR2 hN2 hm2 => ?_
  let b2 : LkCanBufSt :=
    { b with
      stkWords := lkCanonFramesWords [.lvl rootL root 0#64]
      stkTail := b.stkTail.drop 32
      pathRecs := []
      pathTail := bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail }
  refine lkCanInnerLoop_wp (st0 := ⟨b2, [.lvl rootL root 0#64], al, nl, 0#64, 1#64, 0#32⟩)
    (baseAtoms := baseAtoms) (rootL := rootL) ops cops hRealloc hTag hGet hNEq rfl
    ⟨hR2, hN2, hal, hnl, rfl, rfl, rfl, Or.inl rfl, fun _ =>
      ⟨fun f hf => by simp at hf; subst hf; exact ⟨hrootR, by simpa using hrootD⟩,
       by simp [b2, hbaseEq], by
         simp only [b2, hbaseEq, List.map_nil, lkCanonEvalFrames, BitVec.toNat_ofNat,
           Nat.zero_mod]
         simpa using lkCanonExpand_append rootL [] 0 (baseAtoms.map LkCanAtomRec.atom) []⟩⟩
    hm2 fun st m3 hinv3 hdone3 hm3 => ?_
  rcases st with ⟨b3, frs3, al3, nl3, pl3, top3, oom3⟩
  rcases hinv3 with ⟨hR3, hN3, hal3, hnl3, _, _, hws3, hoom3, hS3⟩
  refine wp_join_state1 (t := i64) (α := Unit) (fun _ => if pass = 0#32 then al3 else mid)
    (fun _ m4 => m4 = m3)
    (fun _ _ m4 hm4 => by
      subst hm4; refine wp_blocks_get_here ?_
      apply FC.Head.head_wp_op2_add rfl rfl
      apply FC.Head.head_wp_jump rfl rfl
      exact hCont b3 al3 nl3 oom3 m4 hR3 hN3 hal3 hnl3 hoom3 (fun h0 => by
        obtain ⟨_, htk3, hev3⟩ := hS3 h0
        have hfrsNil : frs3 = [] := by
          rcases hdone3 with hne | ⟨_, hnil⟩; exact absurd h0 hne; exact hnil
        subst hfrsNil
        exact ⟨by simpa [lkCanonFramesWords] using hws3, htk3,
          by simpa [lkCanonEvalFrames] using hev3⟩) hm3)
    fun Jm hJm => by
      apply FC.Head.head_wp_cmp_eq rfl rfl
      rcases hpass01 with rfl | rfl
      · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
        apply FC.Head.head_wp_jump rfl rfl
        simpa [LkCanLoopSt.proj] using hJm () m3 rfl
      · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
        apply FC.Head.head_wp_jump rfl rfl
        simpa [LkCanLoopSt.proj] using hJm () m3 rfl

public section

/-- FrameCalc WP specification of `Core/Level.lean:lk_level_is_geq` (Lean `4.38.0` with
`Level.Canonical` fallback). -/
@[expose] def lkLevelIsGeqSpec438 : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, u, v, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W) (_ : LkLevelNormLtOk W)
      (_ : LkLevelCanonOps W) (s : σ) (ext : AllocMap) (lu lv : LkLevel) (F : Mem 64 → Prop),
      (∀ s' p u1 u2, W.RealL s' u1 p → W.RealL s' u2 p → u1 = u2) ∧
      lkLevelSize lu < 2 ^ 60 ∧ lkLevelSize lv < 2 ^ 60 ∧
      (W.Inv s ext ⋆ F) m ∧ W.RealL s lu u ∧ W.RealL s lv v ∧
      ∀ res s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (res = (if lkLevelIsGeqBool lu lv then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m'

/-- FrameCalc WP specification of `Core/Level.lean:lk_level_is_equivalent` (Lean `4.38.0` with
`Level.Canonical` fallback via `geq u v && geq v u`). -/
@[expose] def lkLevelIsEquivalentSpec438 : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, u, v, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W) (_ : LkLevelNormLtOk W)
      (_ : LkLevelCanonOps W) (s : σ) (ext : AllocMap) (lu lv : LkLevel) (F : Mem 64 → Prop),
      (∀ s' p u1 u2, W.RealL s' u1 p → W.RealL s' u2 p → u1 = u2) ∧
      lkLevelSize lu < 2 ^ 60 ∧ lkLevelSize lv < 2 ^ 60 ∧
      (W.Inv s ext ⋆ F) m ∧ W.RealL s lu u ∧ W.RealL s lv v ∧
      ∀ res s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (res = (if (lu == lv) || (lkLevelNormalizeLex lu == lkLevelNormalizeLex lv) ||
                   (lkLevelIsGeqBool lu lv && lkLevelIsGeqBool lv lu) then 1#32 else 0#32) ∨
          res = 2#32) → Q (res, ()) m'

/-- Shared `lkLevelNormalizeSpec` alias matching `ProofsCoreAlgLevel6.lkLevelNormalizeSpec`. -/
@[expose] def lkLevelNormSpec438 : Spec [i64, i64, i64] [i64] :=
  fun (rt, pool, u, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W) (_ : LkLevelNormLtOk W)
      (s : σ) (ext : AllocMap) (lu : LkLevel) (F : Mem 64 → Prop),
      lkLevelSize lu < 2 ^ 60 ∧ (W.Inv s ext ⋆ F) m ∧ W.RealL s lu u ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (lkLevelNormalizeLex lu) r)) → Q (r, ()) m'

/-- FrameCalc WP soundness proof of `Core/Level.lean:lk_level_is_equivalent` (`4.38.0`). -/
theorem lk_level_is_equivalent_438_wp (Γ : Env)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hNorm : Γ.Has "lk_level_normalize" lkLevelNormSpec438)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGeq : Γ.Has "lk_level_is_geq" lkLevelIsGeqSpec438) :
    ∀ xs m Q X, lkLevelIsEquivalentSpec438 xs m Q X →
      Func.wp Γ lk_level_is_equivalent.body xs m Q X := by
  dsimp [lk_level_is_equivalent]; rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨σ, W, ops, hNlt, cops, s0, ext, lu, lv, F, hDet, hsu, hsv, hm0, hu, hv, hQ0⟩
  unfold Func.wp lk_level_is_equivalent_body
  refine wpCall hEq <| ops.level_eq_ok hu hv hm0 fun eq0 m1 hm1 heq0 => ?_
  rcases heq0 with rfl | rfl
  · cases huv : (lu == lv) with
    | true =>
      fsimp [wpM]
      exact jnz_ne_t (by decide) (hQ0 1#32 s0 m1 (W.step_refl s0) hm1 (Or.inl (by simp [huv])))
    | false =>
      fsimp [wpM]; refine jnz_ne_f rfl <| wpCall hNorm ⟨σ, W, ops, hNlt, s0, ext, lu, F, hsu,
        hm1, hu, fun nu s1 m2 hst1 hm2 hnu => ?_⟩
      rcases hnu with rfl | ⟨hnu0, hnuReal⟩
      · fsimp [wpM]; exact jnz_p rfl (hQ0 2#32 s1 m2 hst1 hm2 (Or.inr rfl))
      · fsimp [wpM]; refine jnz_np hnu0 <| wpCall hNorm ⟨σ, W, ops, hNlt, s1, ext, lv, F, hsv,
          hm2, W.realL_mono hst1 hv, fun nv s2 m3 hst2 hm3 hnv => ?_⟩
        have hst02 := W.step_trans hst1 hst2
        rcases hnv with rfl | ⟨hnv0, hnvReal⟩
        · fsimp [wpM]; exact jnz_p rfl <| wpCall hDec <| W.dec_ok
            (W.valid_mono hst2 (W.valid_of_realL hnuReal)) hm3 fun _ s3 m4 hst3 hm4 =>
            hQ0 2#32 s3 m4 (W.step_trans hst02 hst3) hm4 (Or.inr rfl)
        · fsimp [wpM]; refine jnz_np hnv0 (wpCall hEq <| ops.level_eq_ok
            (W.realL_mono hst2 hnuReal) hnvReal hm3 fun r m4 hm4 hr =>
            wpCall hDec <| W.dec_ok (W.valid_mono hst2 (W.valid_of_realL hnuReal)) hm4
              fun _ s3 m5 hst3 hm5 => wpCall hDec <| W.dec_ok
              (W.valid_mono hst3 (W.valid_of_realL hnvReal)) hm5 fun _ s4 m6 hst4 hm6 => ?_)
          have hst04 := W.step_trans hst02 (W.step_trans hst3 hst4)
          rcases hr with rfl | rfl
          · cases hneq : (lkLevelNormalizeLex lu == lkLevelNormalizeLex lv) with
            | true =>
              fsimp [wpM]
              exact jnz_ne_t (by decide)
                (hQ0 1#32 s4 m6 hst04 hm6 (Or.inl (by simp [huv, hneq])))
            | false =>
              fsimp [wpM]; refine jnz_ne_f rfl ?_
              refine wpCall hGeq ⟨σ, W, ops, hNlt, cops, s4, ext, lu, lv, F, hDet, hsu, hsv, hm6,
                W.realL_mono hst04 hu, W.realL_mono hst04 hv, fun g1 s5 m7 hst5 hm7 hg1 => ?_⟩
              have hst05 := W.step_trans hst04 hst5
              rcases hg1 with rfl | rfl
              · cases hg1b : lkLevelIsGeqBool lu lv with
                | false =>
                  fsimp [wpM]
                  exact jnz_ne_t (by decide)
                    (hQ0 0#32 s5 m7 hst05 hm7 (Or.inl (by simp [huv, hneq, hg1b])))
                | true =>
                  fsimp [wpM]; refine jnz_ne_f rfl ?_
                  refine wpCall hGeq ⟨σ, W, ops, hNlt, cops, s5, ext, lv, lu, F, hDet, hsv, hsu,
                    hm7, W.realL_mono hst05 hv, W.realL_mono hst05 hu,
                    fun g2 s6 m8 hst6 hm8 hg2 => ?_⟩
                  exact hQ0 g2 s6 m8 (W.step_trans hst05 hst6) hm8
                    (by simpa [huv, hneq, hg1b] using hg2)
              · fsimp [wpM]
                exact jnz_ne_t (by decide) (hQ0 2#32 s5 m7 hst05 hm7 (Or.inr rfl))
          · fsimp [wpM]
            exact jnz_ne_t (by decide) (hQ0 2#32 s4 m6 hst04 hm6 (Or.inr rfl))
  · fsimp [wpM]; exact jnz_ne_t (by decide) (hQ0 2#32 s0 m1 (W.step_refl s0) hm1 (Or.inr rfl))

theorem lk_level_is_geq_438_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hNorm : Γ.Has "lk_level_normalize" lkLevelNormSpec438)
    (hGeqCore : Γ.Has "lk_level_is_geq_core" lkLevelIsGeqCoreSpec) :
    ∀ xs m Q X, lkLevelIsGeqSpec438 xs m Q X → Func.wp Γ lk_level_is_geq.body xs m Q X := by
  dsimp [lk_level_is_geq]; rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨σ, W, ops, hNlt, cops, s0, ext, lu, lv, F, hDet, hsu, hsv, hm0, hu, hv, hQ0⟩
  unfold Func.wp lk_level_is_geq_body
  refine wpCall hEq <| ops.level_eq_ok hu hv hm0 fun eq0 m1 hm1 heq0 => ?_
  rcases heq0 with rfl | rfl
  · cases huv : (lu == lv) with
    | true =>
      apply FC.Head.head_wp_cmp_ne rfl rfl
      refine jnz_t (by decide) ?_
      apply FC.Head.head_wp_ret rfl
      exact hQ0 1#32 s0 m1 (W.step_refl s0) hm1 (Or.inl (by simp [lkLevelIsGeqBool, huv]))
    | false =>
      apply FC.Head.head_wp_cmp_ne rfl rfl
      refine jnz_f (by decide) <| wpCall hNorm ⟨σ, W, ops, hNlt, s0, ext, lu, F, hsu,
        hm1, hu, fun nu s1 m2 hst1 hm2 hnu => ?_⟩
      rcases hnu with rfl | ⟨hnu0, hnuReal⟩
      · apply FC.Head.head_wp_cmp_eq rfl rfl
        refine jnz_t (by decide) ?_; apply FC.Head.head_wp_ret rfl
        exact hQ0 2#32 s1 m2 hst1 hm2 (Or.inr rfl)
      · apply FC.Head.head_wp_cmp_eq rfl rfl
        refine jnz_f (beq_false_of_ne hnu0) <| wpCall hNorm ⟨σ, W, ops, hNlt, s1, ext, lv, F, hsv,
          hm2, W.realL_mono hst1 hv, fun nv s2 m3 hst2 hm3 hnv => ?_⟩
        have hst02 := W.step_trans hst1 hst2
        rcases hnv with rfl | ⟨hnv0, hnvReal⟩
        · apply FC.Head.head_wp_cmp_eq rfl rfl
          refine jnz_t (by decide) <| wpCall hDec <| W.dec_ok
            (W.valid_mono hst2 (W.valid_of_realL hnuReal)) hm3 fun _ s3 m4 hst3 hm4 => by
            apply FC.Head.head_wp_ret rfl
            exact hQ0 2#32 s3 m4 (W.step_trans hst02 hst3) hm4 (Or.inr rfl)
        · have hnuReal2 := W.realL_mono hst2 hnuReal
          apply FC.Head.head_wp_cmp_eq rfl rfl
          refine jnz_f (beq_false_of_ne hnv0) (wpCall hGeqCore ⟨σ, W, ops, s2, ext,
            lkLevelNormalizeLex lu, lkLevelNormalizeLex lv, F,
            Nat.lt_trans (lkLevelNormalizeLex_structDepth_lt lu) (by omega),
            Nat.lt_trans (lkLevelNormalizeLex_structDepth_lt lv) (by omega),
            fun heq => hDet s2 nu _ _ hnuReal2
              (by dsimp only [Arg.val] at heq; rw [heq]; exact hnvReal),
            hm3, hnuReal2, hnvReal, fun r m4 hm4 hr => ?_⟩)
          rcases hr with rfl | rfl
          · cases hgc : (lkLevelNormalizeLex lu).geqCore (lkLevelNormalizeLex lv) with
            | true =>
              apply FC.Head.head_wp_cmp_ne rfl rfl
              refine jnz_t (by decide) (wpCall hDec <| W.dec_ok (W.valid_of_realL hnuReal2) hm4
                fun _ s3 m5 hst3 hm5 => wpCall hDec <| W.dec_ok
                (W.valid_mono hst3 (W.valid_of_realL hnvReal)) hm5 fun _ s4 m6 hst4 hm6 => by
                apply FC.Head.head_wp_ret rfl
                exact hQ0 1#32 s4 m6 (W.step_trans hst02 (W.step_trans hst3 hst4)) hm6
                  (Or.inl (by simp [lkLevelIsGeqBool, huv, hgc])))
            | false =>
              apply FC.Head.head_wp_cmp_ne rfl rfl
              refine jnz_f (by decide) ?_
              apply FC.Head.head_wp_op2_shl rfl rfl
              refine wpCall hMalloc <| W.malloc_ok hm4 fun stkRaw m5 hres1 => ?_
              rcases hres1 with ⟨rfl, hm5⟩ | ⟨stkCap0, hs0, hsLe, hsLt, _, hsNone, hm5⟩
              · apply FC.Head.head_wp_cmp_eq rfl rfl
                refine jnz_t (by decide) (wpCall hDec <| W.dec_ok (W.valid_of_realL hnuReal2)
                  hm5 fun _ s3 m6 hst3 hm6 => wpCall hDec <| W.dec_ok
                  (W.valid_mono hst3 (W.valid_of_realL hnvReal)) hm6 fun _ s4 m7 hst4 hm7 => by
                  apply FC.Head.head_wp_ret rfl
                  exact hQ0 2#32 s4 m7 (W.step_trans hst02 (W.step_trans hst3 hst4)) hm7
                    (Or.inr rfl))
              · apply FC.Head.head_wp_cmp_eq rfl rfl
                refine jnz_f (beq_false_of_ne hs0) ?_
                apply FC.Head.head_wp_op2_shl rfl rfl
                refine wpCall hMalloc <| W.malloc_ok (F := region stkRaw stkCap0 ⋆ F)
                  (by fperm hm5) fun pathRaw m6 hres2 => ?_
                rcases hres2 with ⟨rfl, hm6⟩ | ⟨pathCap0, hp0, hpLe, hpLt, _, hpNone, hm6⟩
                · apply FC.Head.head_wp_cmp_eq rfl rfl
                  refine jnz_t (by decide) (wpCall hFree <| W.free_ok
                    (ext := ext.insert stkRaw stkCap0) (cap := stkCap0) hs0
                    (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                    (by dsimp only [Arg.val]; fperm hm6) fun m7 hm7 => by
                    dsimp only [Arg.val] at hm7; rw [allocMap_erase_insert6 hsNone] at hm7
                    exact wpCall hDec <| W.dec_ok (W.valid_of_realL hnuReal2) hm7
                      fun _ s3 m8 hst3 hm8 => wpCall hDec <| W.dec_ok
                      (W.valid_mono hst3 (W.valid_of_realL hnvReal)) hm8
                      fun _ s4 m9 hst4 hm9 => by
                      apply FC.Head.head_wp_ret rfl
                      exact hQ0 2#32 s4 m9 (W.step_trans hst02 (W.step_trans hst3 hst4)) hm9
                        (Or.inr rfl))
                · apply FC.Head.head_wp_cmp_eq rfl rfl
                  refine jnz_f (beq_false_of_ne hp0) ?_
                  apply FC.Head.head_wp_op2_shl rfl rfl
                  refine wpCall hMalloc <| W.malloc_ok
                    (F := region pathRaw pathCap0 ⋆ region stkRaw stkCap0 ⋆ F)
                    (by fperm hm6) fun atomRaw m7 hres3 => ?_
                  rcases hres3 with ⟨rfl, hm7⟩ | ⟨atomCap0, ha0, haLe, haLt, _, haNone, hm7⟩
                  · apply FC.Head.head_wp_cmp_eq rfl rfl
                    refine jnz_t (by decide) (wpCall hFree <| W.free_ok
                      (ext := (ext.insert stkRaw stkCap0).insert pathRaw pathCap0)
                      (cap := pathCap0) hp0
                      (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                      (by dsimp only [Arg.val]; fperm hm7) fun m8 hm8 => by
                      dsimp only [Arg.val] at hm8; rw [allocMap_erase_insert6 hpNone] at hm8
                      exact wpCall hFree <| W.free_ok
                        (ext := ext.insert stkRaw stkCap0) (cap := stkCap0) hs0
                        (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                        (by dsimp only [Arg.val]; fperm hm8) fun m9 hm9 => by
                        dsimp only [Arg.val] at hm9; rw [allocMap_erase_insert6 hsNone] at hm9
                        exact wpCall hDec <| W.dec_ok (W.valid_of_realL hnuReal2) hm9
                          fun _ s3 m10 hst3 hm10 => wpCall hDec <| W.dec_ok
                          (W.valid_mono hst3 (W.valid_of_realL hnvReal)) hm10
                          fun _ s4 m11 hst4 hm11 => by
                          apply FC.Head.head_wp_ret rfl
                          exact hQ0 2#32 s4 m11 (W.step_trans hst02 (W.step_trans hst3 hst4)) hm11
                            (Or.inr rfl))
                  · apply FC.Head.head_wp_cmp_eq rfl rfl
                    refine jnz_f (beq_false_of_ne ha0) ?_
                    apply FC.Head.head_wp_op2_shl rfl rfl
                    refine wpCall hMalloc <| W.malloc_ok
                      (F := region atomRaw atomCap0 ⋆ region pathRaw pathCap0 ⋆
                        region stkRaw stkCap0 ⋆ F)
                      (by fperm hm7) fun nameRaw m8 hres4 => ?_
                    rcases hres4 with ⟨rfl, hm8⟩ | ⟨nameCap0, hn0, hnLe, hnLt, _, hnNone, hm8⟩
                    · apply FC.Head.head_wp_cmp_eq rfl rfl
                      refine jnz_t (by decide) (wpCall hFree <| W.free_ok
                        (ext := ((ext.insert stkRaw stkCap0).insert pathRaw pathCap0).insert
                          atomRaw atomCap0)
                        (cap := atomCap0) ha0
                        (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                        (by dsimp only [Arg.val]; fperm hm8) fun m9 hm9 => by
                        dsimp only [Arg.val] at hm9; rw [allocMap_erase_insert6 haNone] at hm9
                        exact wpCall hFree <| W.free_ok
                          (ext := (ext.insert stkRaw stkCap0).insert pathRaw pathCap0)
                          (cap := pathCap0) hp0
                          (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                          (by dsimp only [Arg.val]; fperm hm9) fun m10 hm10 => by
                          dsimp only [Arg.val] at hm10; rw [allocMap_erase_insert6 hpNone] at hm10
                          exact wpCall hFree <| W.free_ok
                            (ext := ext.insert stkRaw stkCap0) (cap := stkCap0) hs0
                            (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                            (by dsimp only [Arg.val]; fperm hm10) fun m11 hm11 => by
                            dsimp only [Arg.val] at hm11; rw [allocMap_erase_insert6 hsNone] at hm11
                            exact wpCall hDec <| W.dec_ok (W.valid_of_realL hnuReal2) hm11
                              fun _ s3 m12 hst3 hm12 => wpCall hDec <| W.dec_ok
                              (W.valid_mono hst3 (W.valid_of_realL hnvReal)) hm12
                              fun _ s4 m13 hst4 hm13 => by
                              apply FC.Head.head_wp_ret rfl
                              exact hQ0 2#32 s4 m13 (W.step_trans hst02 (W.step_trans hst3 hst4))
                                hm13 (Or.inr rfl))
                    · apply FC.Head.head_wp_cmp_eq rfl rfl
                      refine jnz_f (beq_false_of_ne hn0) ?_
                      -- Extract initial 4-buffer `LkCanBufSt` from `hm8`
                      have hf4Init : Alloc4Fresh ext stkRaw pathRaw atomRaw nameRaw := by
                        have hsp : stkRaw ≠ pathRaw := fun h => by
                          subst h; simp [AllocMap.insert] at hpNone
                        have hsa : stkRaw ≠ atomRaw := fun h => by
                          subst h; rw [AllocMap.insert_ne _ hsp, AllocMap.insert_self] at haNone
                          cases haNone
                        have hpa : pathRaw ≠ atomRaw := fun h => by
                          subst h; simp [AllocMap.insert] at haNone
                        have hsn : stkRaw ≠ nameRaw := fun h => by
                          subst h; rw [AllocMap.insert_ne _ hsa, AllocMap.insert_ne _ hsp,
                            AllocMap.insert_self] at hnNone; cases hnNone
                        have hpn : pathRaw ≠ nameRaw := fun h => by
                          subst h; rw [AllocMap.insert_ne _ hpa, AllocMap.insert_self] at hnNone
                          cases hnNone
                        have han : atomRaw ≠ nameRaw := fun h => by
                          subst h; simp [AllocMap.insert] at hnNone
                        have heP : ext pathRaw = none := by
                          rwa [AllocMap.insert_ne _ hsp.symm] at hpNone
                        have heA : ext atomRaw = none := by
                          rwa [AllocMap.insert_ne _ hpa.symm,
                            AllocMap.insert_ne _ hsa.symm] at haNone
                        have heN : ext nameRaw = none := by
                          rwa [AllocMap.insert_ne _ han.symm, AllocMap.insert_ne _ hpn.symm,
                            AllocMap.insert_ne _ hsn.symm] at hnNone
                        exact ⟨hs0, hp0, ha0, hn0, hsNone, heP, heA, heN,
                          hsp, hsa, hsn, hpa, hpn, han⟩
                      obtain ⟨bsS, hbsS, hm8a⟩ := region_sep_unpack
                        (by fperm hm8 : (region stkRaw stkCap0 ⋆ _) m8)
                      obtain ⟨bsP, hbsP, hm8b⟩ := region_sep_unpack
                        (by fperm hm8a : (region pathRaw pathCap0 ⋆ _) m8)
                      obtain ⟨bsA, hbsA, hm8c⟩ := region_sep_unpack
                        (by fperm hm8b : (region atomRaw atomCap0 ⋆ _) m8)
                      obtain ⟨bsN, hbsN, hm8d⟩ := region_sep_unpack
                        (by fperm hm8c : (region nameRaw nameCap0 ⋆ _) m8)
                      let b0 : LkCanBufSt :=
                        { stkCap := 16#64, stkPtr := stkRaw, stkRaw := stkCap0
                          stkWords := [], stkTail := bsS
                          pathCap := 16#64, pathPtr := pathRaw, pathRaw := pathCap0
                          pathRecs := [], pathTail := bsP
                          atomCap := 16#64, atomPtr := atomRaw, atomRaw := atomCap0
                          atomRecs := [], atomTail := bsA
                          nameCap := 32#64, namePtr := nameRaw, nameRaw := nameCap0
                          nameRecs := [], nameTail := bsN }
                      have hsLe512 : 512 ≤ stkCap0 := by
                        simpa [Arg.val] using hsLe
                      have hpLe128 : 128 ≤ pathCap0 := by
                        simpa [Arg.val] using hpLe
                      have haLe512 : 512 ≤ atomCap0 := by
                        simpa [Arg.val] using haLe
                      have hnLe256 : 256 ≤ nameCap0 := by
                        simpa [Arg.val] using hnLe
                      have hb0Raw : b0.RawInv ext :=
                        ⟨hf4Init, rfl, by simp [b0], by dsimp [b0]; decide, by dsimp [b0]; decide,
                         by dsimp [b0]; omega, hsLt, by simp [b0, hbsS],
                         by simp [b0], by dsimp [b0]; decide, by dsimp [b0]; decide,
                         by dsimp [b0]; omega, hpLt, by simp [b0, hbsP],
                         by simp [b0], by dsimp [b0]; decide, by dsimp [b0]; decide,
                         by dsimp [b0]; omega, haLt, by simp [b0, hbsA],
                         by simp [b0], by dsimp [b0]; decide, by dsimp [b0]; decide,
                         by dsimp [b0]; omega, hnLt, by simp [b0, hbsN]⟩
                      have hb0Mem : b0.Mem W s2 ext F m8 := by
                        unfold LkCanBufSt.Mem LkCanBufSt.ext4 allocMap4Can
                        dsimp only [b0, List.map_nil, lkCanAtomWords, List.flatMap_nil,
                          bytes64, List.nil_append]
                        fperm hm8d
                      let OuterTs : List Ty :=
                        [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i32, i32]
                      let outerProj : LkCanBufSt × BitVec 64 × BitVec 64 × BitVec 64 ×
                          BitVec 32 × BitVec 32 → Tup Val OuterTs :=
                        fun ⟨b, al, nl, mid, oom, pass⟩ =>
                          (b.stkCap, b.pathCap, b.atomCap, b.nameCap, b.stkPtr, b.pathPtr,
                           b.atomPtr, b.namePtr, al, nl, mid, oom, pass, ())
                      let outerInv : LkCanBufSt × BitVec 64 × BitVec 64 × BitVec 64 ×
                          BitVec 32 × BitVec 32 → Prop :=
                        fun ⟨b, al, nl, mid, oom, pass⟩ =>
                          b.RawInv ext ∧ LkCanBufSt.NamesWf W s2 b ∧
                          al.toNat = b.atomRecs.length ∧ nl.toNat = b.nameRecs.length ∧
                          (oom = 0#32 ∨ oom = 1#32) ∧
                          (pass = 0#32 ∨ pass = 1#32 ∨ pass = 2#32) ∧
                          (oom = 0#32 →
                            b.stkWords = [] ∧
                            (pass = 0#32 → b.atomRecs = [] ∧ mid = 0#64) ∧
                            (pass = 1#32 →
                              mid.toNat = b.atomRecs.length ∧
                              b.atomRecs.map LkCanAtomRec.atom =
                                lkCanonExpand (lkLevelNormalizeLex lv) [] 0 []) ∧
                            (pass = 2#32 →
                              mid.toNat ≤ b.atomRecs.length ∧
                              (b.atomRecs.take mid.toNat).map LkCanAtomRec.atom =
                                lkCanonExpand (lkLevelNormalizeLex lv) [] 0 [] ∧
                              (b.atomRecs.drop mid.toNat).map LkCanAtomRec.atom =
                                lkCanonExpand (lkLevelNormalizeLex lu) [] 0 []))
                      refine wp_while_record_break (brkTs := OuterTs) (lpTs := OuterTs)
                        outerProj
                          (fun st => outerInv st ∧ (st.2.2.2.2.1 ≠ 0#32 ∨ st.2.2.2.2.2 = 2#32))
                        (fun st => st.1.Mem W s2 ext F)
                        outerProj (fun st => (if st.2.2.2.2.1 = 0#32 then 1 else 0) +
                          (2 - st.2.2.2.2.2.toNat))
                        outerInv (fun st => st.1.Mem W s2 ext F) emp
                        (fun _B ⟨b, al, nl, mid, oom, pass⟩ ml ⟨hinv, hdone⟩ hml => by
                          rw [sep_emp] at hml; refine wp_blocks_get_here ?_
                          dsimp only [outerProj, Prod.fst, Prod.snd]
                          rcases hinv with ⟨hRaw, hNWf, halEq, hnlEq, hoomC, hpassC, hSem⟩
                          have hResPost : ∀ res : BitVec 32,
                              (oom = 0#32 → res = if (lkLevelNormalizeLex lv).canonLe
                                (lkLevelNormalizeLex lu) then 1#32 else 0#32) →
                              (oom ≠ 0#32 → res = 2#32) →
                              wp Γ Q X
                                (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                                  (Arg.var rt, Arg.var b.namePtr, ()) fun _ =>
                                Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                                  (Arg.var rt, Arg.var b.atomPtr, ()) fun _ =>
                                Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                                  (Arg.var rt, Arg.var b.pathPtr, ()) fun _ =>
                                Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                                  (Arg.var rt, Arg.var b.stkPtr, ()) fun _ =>
                                Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                                  (Arg.var rt, Arg.var nu, ()) fun _ =>
                                Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                                  (Arg.var rt, Arg.var nv, ()) fun _ =>
                                Expr.ret (Arg.var res, ())) ml := fun res h0 h1 =>
                            lkCanFreeAll_wp hFree hDec hRaw (W.valid_of_realL hnuReal2)
                              (W.valid_of_realL hnvReal) hml fun s' m' hst' hm' =>
                              hQ0 res s' m' (W.step_trans hst02 hst') hm' (by
                                rcases hoomC with rfl | rfl
                                · left; rw [h0 rfl]; simp [lkLevelIsGeqBool, huv, hgc]
                                · right; exact h1 (by decide))
                          refine wp_join_state1 (t := i32) (α := BitVec 32) id
                            (fun res m' => m' = ml ∧
                              (oom = 0#32 → res = if (lkLevelNormalizeLex lv).canonLe
                                (lkLevelNormalizeLex lu) then 1#32 else 0#32) ∧
                              (oom ≠ 0#32 → res = 2#32))
                            (fun _ res m' ⟨hmEq, h0, h1⟩ => by
                              subst hmEq; dsimp only [id, Blocks.get]
                              exact hResPost res h0 h1)
                            fun Jres hJres => ?_
                          apply FC.Head.head_wp_cmp_ne rfl rfl
                          rcases hoomC with rfl | rfl
                          · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                            have hp2 : pass = 2#32 := by
                              rcases hdone with hne | h2; exact absurd rfl hne; exact h2
                            obtain ⟨hmidLe, ha1Eq, ha2Eq⟩ := (hSem rfl).2.2.2 hp2
                            refine lkCanLoopAi_wp (midAtoms := mid) (atomLen := al)
                              (onDone := fun res _ => Expr.jump Jres (Arg.var res, ()))
                              cops hNEq hRaw hNWf (by rw [halEq]; exact hmidLe) halEq hml
                              fun _ => ?_
                            apply FC.Head.head_wp_jump rfl rfl
                            exact hJres _ ml ⟨rfl,
                              fun _ => by unfold LkLevel.canonLe; rw [← ha1Eq, ← ha2Eq],
                              fun h => absurd rfl h⟩
                          · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                            apply FC.Head.head_wp_jump rfl rfl
                            exact hJres 2#32 ml
                              ⟨rfl, fun h => absurd h (by decide), fun _ => rfl⟩)
                        (fun _B _L ⟨b, al, nl, mid, oom, pass⟩ ml hB ih hinv hml => by
                          rw [sep_emp] at hml; refine wp_blocks_get_here ?_
                          dsimp only [outerProj, Prod.fst, Prod.snd]
                          have hinvFull := hinv
                          rcases hinv with ⟨hRaw, hNWf, halEq, hnlEq, hoomC, hpassC, hSem⟩
                          apply FC.Head.head_wp_cmp_ult rfl rfl
                          rcases hpassC with rfl | rfl | rfl
                          · -- Pass 0 (`nv`)
                            refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                            apply FC.Head.head_wp_cmp_ne rfl rfl
                            rcases hoomC with rfl | rfl
                            · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                              obtain ⟨hstkNil, h0Sem, _, _⟩ := hSem rfl
                              obtain ⟨hAtNil, _⟩ := h0Sem rfl
                              refine wp_join_state1 (t := i64) (α := Unit) (fun _ => nv)
                                (fun _ m1 => m1 = ml)
                                (fun _ _ m1 hm1 => by
                                  subst hm1; refine wp_blocks_get_here ?_
                                  dsimp only [Prod.fst, Prod.snd]
                                  exact lkCanOuterPass_wp ops cops hRealloc hTag hGet hNEq
                                    (Or.inl rfl) hRaw hNWf hstkNil halEq hnlEq hnvReal
                                    (Nat.lt_trans
                                      (lkLevelNormalizeLex_structDepth_lt lv) (by omega))
                                    hAtNil hml fun b3 al3 nl3 oom3 m3 hR3 hN3 hal3 hnl3 hoom3 hS3
                                      hm3 =>
                                    ih (b3, al3, nl3, al3, oom3, 1#32) m3
                                      (by rcases hoom3 with rfl | rfl <;> simp)
                                      ⟨hR3, hN3, hal3, hnl3, hoom3, Or.inr (Or.inl rfl),
                                       fun h0 => by
                                         obtain ⟨hsw3, _, hev3⟩ := hS3 h0
                                         exact ⟨hsw3, fun h => absurd h (by decide),
                                           fun _ => ⟨hal3, by simpa using hev3⟩,
                                           fun h => absurd h (by decide)⟩⟩
                                      (by rw [sep_emp]; exact hm3))
                                fun Jr hJr => by
                                  apply FC.Head.head_wp_cmp_eq rfl rfl
                                  refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                                  apply FC.Head.head_wp_jump rfl rfl; exact hJr () ml rfl
                            · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                              apply FC.Head.head_wp_jump rfl rfl
                              exact hB (b, al, nl, mid, 1#32, 0#32) ml
                                ⟨hinvFull, Or.inl (by dsimp only; decide)⟩
                                (by rw [sep_emp]; exact hml)
                          · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                            apply FC.Head.head_wp_cmp_ne rfl rfl
                            rcases hoomC with rfl | rfl
                            · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                              obtain ⟨hstkNil, _, h1Sem, _⟩ := hSem rfl
                              obtain ⟨hmidEq, ha1Eq⟩ := h1Sem rfl
                              refine wp_join_state1 (t := i64) (α := Unit) (fun _ => nu)
                                (fun _ m1 => m1 = ml)
                                (fun _ _ m1 hm1 => by
                                  subst hm1; refine wp_blocks_get_here ?_
                                  dsimp only [Prod.fst, Prod.snd]
                                  exact lkCanOuterPass_wp ops cops hRealloc hTag hGet hNEq
                                    (Or.inr rfl) hRaw hNWf hstkNil halEq hnlEq hnuReal2
                                    (Nat.lt_trans
                                      (lkLevelNormalizeLex_structDepth_lt lu) (by omega))
                                    rfl hml fun b3 al3 nl3 oom3 m3 hR3 hN3 hal3 hnl3 hoom3 hS3
                                      hm3 =>
                                    ih (b3, al3, nl3, mid, oom3, 2#32) m3
                                      (by rcases hoom3 with rfl | rfl <;> simp)
                                      ⟨hR3, hN3, hal3, hnl3, hoom3, Or.inr (Or.inr rfl),
                                       fun h0 => by
                                         obtain ⟨hsw3, htk3, hev3⟩ := hS3 h0
                                         have hmidLe3 : mid.toNat ≤ b3.atomRecs.length := by
                                           have := congrArg List.length htk3
                                           simp [List.length_take] at this; omega
                                         refine ⟨hsw3, fun h => absurd h (by decide),
                                           fun h => absurd h (by decide),
                                           fun _ => ⟨hmidLe3, by rw [hmidEq, htk3, ha1Eq], ?_⟩⟩
                                         have hdp := congrArg (List.drop mid.toNat) hev3
                                         rw [← List.map_drop, hmidEq,
                                           ← List.length_map (f := LkCanAtomRec.atom),
                                           List.drop_left] at hdp
                                         rwa [List.length_map, ← hmidEq] at hdp⟩
                                      (by rw [sep_emp]; exact hm3))
                                fun Jr hJr => by
                                  apply FC.Head.head_wp_cmp_eq rfl rfl
                                  refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                                  apply FC.Head.head_wp_jump rfl rfl; exact hJr () ml rfl
                            · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                              apply FC.Head.head_wp_jump rfl rfl
                              exact hB (b, al, nl, mid, 1#32, 1#32) ml
                                ⟨hinvFull, Or.inl (by dsimp only; decide)⟩
                                (by rw [sep_emp]; exact hml)
                          · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                            apply FC.Head.head_wp_jump rfl rfl
                            exact hB (b, al, nl, mid, oom, 2#32) ml
                              ⟨hinvFull, Or.inr rfl⟩ (by rw [sep_emp]; exact hml))
                        (fun _ _ _ hL => hL (b0, 0#64, 0#64, 0#64, 0#32, 0#32) m8
                          (by
                            dsimp only [outerInv]
                            refine ⟨hb0Raw, ⟨fun _ h => by simp [b0] at h,
                              fun _ h => by simp [b0] at h, fun _ h => by simp [b0] at h⟩,
                              rfl, rfl, Or.inl rfl, Or.inl rfl,
                              fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩,
                                fun h => absurd h (by decide),
                                fun h => absurd h (by decide)⟩⟩)
                          (by rw [sep_emp]; exact hb0Mem))
          · apply FC.Head.head_wp_cmp_ne rfl rfl
            refine jnz_t (by decide) (wpCall hDec <| W.dec_ok (W.valid_of_realL hnuReal2) hm4
              fun _ s3 m5 hst3 hm5 => wpCall hDec <| W.dec_ok
              (W.valid_mono hst3 (W.valid_of_realL hnvReal)) hm5 fun _ s4 m6 hst4 hm6 => by
              apply FC.Head.head_wp_ret rfl
              exact hQ0 2#32 s4 m6 (W.step_trans hst02 (W.step_trans hst3 hst4)) hm6 (Or.inr rfl))
  · apply FC.Head.head_wp_cmp_ne rfl rfl
    refine jnz_t (by decide) ?_; apply FC.Head.head_wp_ret rfl
    exact hQ0 2#32 s0 m1 (W.step_refl s0) hm1 (Or.inr rfl)

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalMain
