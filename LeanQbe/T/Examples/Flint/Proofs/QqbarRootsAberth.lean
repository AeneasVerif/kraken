/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmCore
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsAberthBody
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# FrameCalc WP Proofs for `qqbar_swap_elem` (Fn 14) & `qqbar_roots_fmpq_poly` (Fn 15)

Verified FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 14: `qqbar_swap_elem` (`qqbarSwapElemSpec`)
- Fn 15: `qqbar_roots_fmpq_poly` (`qqbarRootsFmpqPolyFullSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## Private `WithDom`, Swap, & Math Certification Helpers -/



theorem qqbar_swap_elem_wp (Γ : Env)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec) :
    ∀ xs m Q X, qqbarSwapElemSpec xs m Q X →
      Func.wp Γ qqbar_swap_elem.body xs m Q X := by
  rintro ⟨acPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, scrCap, st, Pa, Pb, za, zb, dPair, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_swap_elem, qqbar_swap_elem_body]
  obtain ⟨hcap, hpos, hfit, hAcb0⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ _) m)
  unfold AcbCtxPtrs at hAcb0
  have hldS0 : loadVal m i64 (acPtr + 8#64) = some scrPtr :=
    loadVal_cell64 (by framecalc using hAcb0)
  have hldC0 : loadVal m i64 (acPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
    loadVal_cell64 (by framecalc using hAcb0)
  have hal80 : (((if (80#64 : BitVec 64).toNat =
    0 then 8 else (80#64 : BitVec 64).toNat) + 7) / 8) * 8 = 80 := by
    decide
  wp_unfold; refine ⟨scrPtr, hldS0, BitVec.ofNat 64 scrCap, hldC0, ?_⟩
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, _, hcap, hpos, hfit, by
    framecalc using hAcb0, fun tz m1 htzRes => ?_⟩
  dsimp only; rw [show (80 : BitVec 64) = 80#64 from rfl, hal80] at htzRes
  fbranch htz0 htzNz
  · rcases htzRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
    · have hctx1 := acbCtxPtrs_to_arbCtx hcap hpos hfit
        (by
          unfold AcbCtxPtrs; framecalc using hm1 : (AcbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆
          _) m1)
      exact (hQ 0#64 m1 (Or.inl rfl)).2 rfl (by framecalc using hctx1)
    · exact absurd htz0 hne
  · rcases htzRes with ⟨h0, _⟩ | ⟨htzEq, _, h80le, hm1⟩
    · exact absurd h0 htzNz
    · have hsub := arbCtxPtrs_sub_bounds hcap hpos hfit h80le
      have hctx1 := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2
        (by
          unfold AcbCtxPtrs; framecalc using hm1 : (AcbCtxPtrs acPtr poolPtr st (scrPtr +
          80#64) (scrCap - 80) ⋆ _) m1)
      -- Unpack `WithDom (QqbarIsoAt st aPtr Pa za ⋆ QqbarIsoAt st bPtr Pb zb) dPair`
      obtain ⟨mP, mRest, huP, hdP, ⟨hPair, hdomPair⟩, hRest⟩ := sep_iff.mp
        (by framecalc using hctx1 :
          (WithDom (QqbarIsoAt st aPtr Pa za ⋆ QqbarIsoAt st bPtr Pb zb) dPair ⋆ _) m1)
      obtain ⟨mA, mB, huAB, hdAB, ⟨encA, hPaNe, hPaZ, hEncA, hUniA, hIsoA⟩,
        ⟨encB, hPbNe, hPbZ, hEncB, hUniB, hIsoB⟩⟩ := sep_iff.mp hPair
      obtain ⟨mAp, mAe, huA, hdA, ⟨hPaN, cA, hsA, tailA, hAlen, hAlt, hAden, hApFlat⟩, hAeAt⟩ :=
        sep_iff.mp hIsoA
      obtain ⟨mBp, mBe, huB, hdB, ⟨hPbN, cB, hsB, tailB, hBlen, hBlt, hBden, hBpFlat⟩, hBeAt⟩ :=
        sep_iff.mp hIsoB
      have hDomA : MemDom (fun k => inRange aPtr 24 k ∨
        inRange cA (8 * (hsA.length + tailA.length)) k) mAp :=
        qa_fmpzPolyAt_memDom hAlt hApFlat
      have hDomB : MemDom (fun k => inRange bPtr 24 k ∨
        inRange cB (8 * (hsB.length + tailB.length)) k) mBp :=
        qa_fmpzPolyAt_memDom hBlt hBpFlat
      have hDomAe : MemDom (inRange (aPtr + 24#64) 80) mAe := qa_acbAt_memDom hAeAt
      have hDomBe : MemDom (inRange (bPtr + 24#64) 80) mBe := qa_acbAt_memDom hBeAt
      have hdPairEq : ∀ k, dPair k ↔
          (inRange aPtr 24 k ∨ inRange cB (8 * (hsB.length + tailB.length)) k ∨
           inRange (aPtr + 24#64) 80 k) ∨
          (inRange bPtr 24 k ∨ inRange cA (8 * (hsA.length + tailA.length)) k ∨
           inRange (bPtr + 24#64) 80 k) := fun k => by
        rw [← hdomPair k, ← huAB, union_eq, mem_union_iff, ← huA, ← huB, union_eq, union_eq,
          mem_union_iff, mem_union_iff, hDomA k, hDomAe k, hDomB k, hDomBe k]
        grind
      have hflat1 : (((cell64 aPtr cA ⋆ cell64 (aPtr + 8#64) (BitVec.ofNat 64 Pa.length) ⋆
          cell64 (aPtr + 16#64) (BitVec.ofNat 64 (hsA.length + tailA.length)) ⋆
          array64 cA (hsA ++ tailA)) ⋆ AcbAt st (aPtr + 24#64) encA) ⋆
          ((cell64 bPtr cB ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 Pb.length) ⋆
          cell64 (bPtr + 16#64) (BitVec.ofNat 64 (hsB.length + tailB.length)) ⋆
          array64 cB (hsB ++ tailB)) ⋆ AcbAt st (bPtr + 24#64) encB) ⋆
          (ArbCtxPtrs acPtr poolPtr st (scrPtr + 80#64) (scrCap - 80) ⋆ region tz 80 ⋆ R)) m1 := by
        have h1 : (((cell64 aPtr cA ⋆ cell64 (aPtr + 8#64) (BitVec.ofNat 64 Pa.length) ⋆
            cell64 (aPtr + 16#64) (BitVec.ofNat 64 (hsA.length + tailA.length)) ⋆
            array64 cA (hsA ++ tailA)) ⋆ AcbAt st (aPtr + 24#64) encA) ⋆
            ((cell64 bPtr cB ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 Pb.length) ⋆
            cell64 (bPtr + 16#64) (BitVec.ofNat 64 (hsB.length + tailB.length)) ⋆
            array64 cB (hsB ++ tailB)) ⋆ AcbAt st (bPtr + 24#64) encB)) mP :=
          sep_iff.mpr ⟨mA, mB, huAB, hdAB,
            sep_iff.mpr ⟨mAp, mAe, huA, hdA, hApFlat, hAeAt⟩,
            sep_iff.mpr ⟨mBp, mBe, huB, hdB, hBpFlat, hBeAt⟩⟩
        have h2 := sep_iff.mpr ⟨mP, mRest, huP, hdP, h1, hRest⟩
        framecalc using h2
      have htzSl := sep_mono (P := region tz 80) (P' := AcbSlot tz)
        (fun _ h => q_region80_to_acbSlot h) (by framecalc using hflat1 : (region tz 80 ⋆ _) m1)
      -- 6 header loads + 6 header stores
      have hlA0 : loadVal m1 i64 aPtr = some cA := loadVal_cell64 (by framecalc using htzSl)
      have hlA1 : loadVal m1 i64 (aPtr + 8#64) = some (BitVec.ofNat 64 Pa.length) :=
        loadVal_cell64 (by framecalc using htzSl)
      have hlA2 : loadVal m1 i64 (aPtr + 16#64) =
        some (BitVec.ofNat 64 (hsA.length + tailA.length)) :=
        loadVal_cell64 (by framecalc using htzSl)
      have hlB0 : loadVal m1 i64 bPtr = some cB := loadVal_cell64 (by framecalc using htzSl)
      obtain ⟨hs0, m2a⟩ := store_cell64 cB (by framecalc using htzSl : (cell64 aPtr cA ⋆ _) m1)
      wp_unfold
      refine ⟨cA, hlA0, BitVec.ofNat 64 Pa.length, hlA1,
        BitVec.ofNat 64 (hsA.length + tailA.length), hlA2, cB, hlB0, hs0, ?_⟩
      generalize storeMem m1 i64 aPtr cB = mem2a at m2a ⊢
      have hlB1 : loadVal mem2a i64 (bPtr + 8#64) = some (BitVec.ofNat 64 Pb.length) :=
        loadVal_cell64 (by framecalc using m2a)
      obtain ⟨hs1, m2b⟩ := store_cell64 (BitVec.ofNat 64 Pb.length)
        (by framecalc using m2a : (cell64 (aPtr + 8#64) (BitVec.ofNat 64 Pa.length) ⋆ _) mem2a)
      refine ⟨BitVec.ofNat 64 Pb.length, hlB1, hs1, ?_⟩
      generalize storeMem mem2a i64 (aPtr + 8#64) (BitVec.ofNat 64 Pb.length) = mem2b at m2b ⊢
      have hlB2 : loadVal mem2b i64 (bPtr + 16#64) =
        some (BitVec.ofNat 64 (hsB.length + tailB.length)) :=
        loadVal_cell64 (by framecalc using m2b)
      obtain ⟨hs2, m2c⟩ := store_cell64 (BitVec.ofNat 64 (hsB.length + tailB.length))
        (by
          framecalc using m2b : (cell64 (aPtr +
          16#64) (BitVec.ofNat 64 (hsA.length + tailA.length)) ⋆ _) mem2b)
      refine ⟨BitVec.ofNat 64 (hsB.length + tailB.length), hlB2, hs2, ?_⟩
      generalize storeMem mem2b i64 (aPtr + 16#64) (BitVec.ofNat 64 (hsB.length + tailB.length)) =
        mem2c at m2c ⊢
      obtain ⟨hs3, m2d⟩ := store_cell64 cA (by framecalc using m2c : (cell64 bPtr cB ⋆ _) mem2c)
      refine ⟨hs3, ?_⟩
      generalize storeMem mem2c i64 bPtr cA = mem2d at m2d ⊢
      obtain ⟨hs4, m2e⟩ := store_cell64 (BitVec.ofNat 64 Pa.length)
        (by framecalc using m2d : (cell64 (bPtr + 8#64) (BitVec.ofNat 64 Pb.length) ⋆ _) mem2d)
      refine ⟨hs4, ?_⟩
      generalize storeMem mem2d i64 (bPtr + 8#64) (BitVec.ofNat 64 Pa.length) = mem2e at m2e ⊢
      obtain ⟨hs5, m2f⟩ := store_cell64 (BitVec.ofNat 64 (hsA.length + tailA.length))
        (by
          framecalc using m2e : (cell64 (bPtr +
          16#64) (BitVec.ofNat 64 (hsB.length + tailB.length)) ⋆ _) mem2e)
      refine ⟨hs5, ?_⟩
      generalize storeMem mem2e i64 (bPtr + 16#64) (BitVec.ofNat 64 (hsA.length + tailA.length)) =
        mem2f at m2f ⊢
      -- 3 `acb_set` calls: `tz := a->enc`, `a->enc := b->enc`, `b->enc := tz`
      refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
      refine ⟨st, encA, _, hwf, by framecalc using m2f, fun m3 hm3 => ?_⟩
      have haSl :=
        q_acbAt_to_slot_sep (by framecalc using hm3 : (AcbAt st (aPtr + 24#64) encA ⋆ _) m3)
      wp_unfold
      refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
      refine ⟨st, encB, _, hwf, by framecalc using haSl, fun m4 hm4 => ?_⟩
      have hbSl :=
        q_acbAt_to_slot_sep (by framecalc using hm4 : (AcbAt st (bPtr + 24#64) encB ⋆ _) m4)
      wp_unfold
      refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
      refine ⟨st, encA, _, hwf, by framecalc using hbSl, fun m5 hm5 => ?_⟩
      -- Collapse `tz` -> `region scrPtr 80`, restore scratch, repack `WithDom (QqbarIsoAt a Pb ⋆
      -- QqbarIsoAt b Pa) dPair`!
      have htzReg := sep_mono (P := AcbAt st tz encA) (P' := region scrPtr 80)
        (fun _ h => by rw [← htzEq]; exact q_acbSlot_to_region80 (q_acbAt_to_slot h))
        (by framecalc using hm5 : (AcbAt st tz encA ⋆ _) m5)
      obtain ⟨hr1, hr2, hmRest⟩ := arbCtxPtrs_restore_region hcap hpos hfit h80le
        (by framecalc using htzReg :
          (ArbCtxPtrs acPtr poolPtr st (scrPtr + BitVec.ofNat 64 80) (scrCap - 80) ⋆
           region scrPtr 80 ⋆ _) m5)
      wp_unfold; refine ⟨hr1, hr2, ?_⟩
      generalize storeMem (storeMem m5 i64 (acPtr + 8#64) scrPtr) i64 (acPtr + 16#64)
        (BitVec.ofNat 64 scrCap) = mFin at hmRest ⊢
      have hPack : (WithDom (QqbarIsoAt st aPtr Pb zb ⋆ QqbarIsoAt st bPtr Pa za) dPair ⋆
          ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ R) mFin := by
        have h0 : ((((cell64 aPtr cB ⋆ cell64 (aPtr + 8#64) (BitVec.ofNat 64 Pb.length) ⋆
            cell64 (aPtr + 16#64) (BitVec.ofNat 64 (hsB.length + tailB.length)) ⋆
            array64 cB (hsB ++ tailB)) ⋆ AcbAt st (aPtr + 24#64) encB) ⋆
            ((cell64 bPtr cA ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 Pa.length) ⋆
            cell64 (bPtr + 16#64) (BitVec.ofNat 64 (hsA.length + tailA.length)) ⋆
            array64 cA (hsA ++ tailA)) ⋆ AcbAt st (bPtr + 24#64) encA)) ⋆
            (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ R)) mFin := by framecalc using hmRest
        obtain ⟨mQ, mR', huQ, hdQ, hQsep, hR'⟩ := sep_iff.mp h0
        obtain ⟨mQa, mQb, huQa, hdQa, hQa, hQb⟩ := sep_iff.mp hQsep
        obtain ⟨mQap, mQae, huQap, hdQap, hQap, hQae⟩ := sep_iff.mp hQa
        obtain ⟨mQbp, mQbe, huQbp, hdQbp, hQbp, hQbe⟩ := sep_iff.mp hQb
        have hIsoA' : QqbarIsoAt st aPtr Pb zb mQa :=
          ⟨encB, hPbNe, hPbZ, hEncB, hUniB,
            sep_iff.mpr ⟨mQap, mQae, huQap, hdQap,
              ⟨hPbN, cB, hsB, tailB, hBlen, hBlt, hBden, hQap⟩, hQae⟩⟩
        have hIsoB' : QqbarIsoAt st bPtr Pa za mQb :=
          ⟨encA, hPaNe, hPaZ, hEncA, hUniA,
            sep_iff.mpr ⟨mQbp, mQbe, huQbp, hdQbp,
              ⟨hPaN, cA, hsA, tailA, hAlen, hAlt, hAden, hQbp⟩, hQbe⟩⟩
        have hDomQ : MemDom dPair mQ := fun k => by
          rw [hdPairEq k, ← huQa, union_eq, mem_union_iff, ← huQap, ← huQbp, union_eq, union_eq,
            mem_union_iff, mem_union_iff, qa_fmpzPolyAt_memDom hBlt hQap k, qa_acbAt_memDom hQae k,
            qa_fmpzPolyAt_memDom hAlt hQbp k, qa_acbAt_memDom hQbe k]
          grind
        have hP0 : (WithDom (QqbarIsoAt st aPtr Pb zb ⋆ QqbarIsoAt st bPtr Pa za) dPair ⋆
            (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ R)) mFin :=
          sep_iff.mpr ⟨mQ, mR', huQ, hdQ,
            ⟨sep_iff.mpr ⟨mQa, mQb, huQa, hdQa, hIsoA', hIsoB'⟩, hDomQ⟩, hR'⟩
        framecalc using hP0
      exact (hQ 1#64 mFin (Or.inr rfl)).1 rfl (by framecalc using hPack)



private def qaPostRealCertExpr (ctxPtr arbPtr arenaPtr rootsPtr pbuf boxes i nr scrPtr
    scrCapBv plenBv dBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
    Expr.group (sig := [[i64, i64]]) (fun _Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 8,
      ()) } fun p_1 => Expr.store (t := i64) (Arg.var scrPtr) (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 16,
      ()) } fun p_2 => Expr.store (t := i64) (Arg.var (scrCapBv)) (Arg.var p_2.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p.snd.fst, Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
    (Expr.ret (Arg.imm 18446744073709551615,
    ())) (qaSortRootsExpr ctxPtr arbPtr rootsPtr dBv)))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var nr,
      Arg.var (dBv), ()) } fun p_2 => Expr.jnz (Arg.var p_2.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_alloc_zp" (Arg.var arenaPtr,
    Arg.var (plenBv), ()) fun p => Expr.group (sig := [[i64, i64, i64]]) (fun _Js_1 =>
    Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p_3 =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p_3.fst)
    (Expr.group (sig := [[i64]]) (fun _Js_2 => Blocks.cons (fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var (dBv), Arg.var nr,
      ()) } fun p_5 =>
    qaInitComplexLoopExpr ctxPtr arenaPtr pbuf boxes rootsPtr nr p.fst p_4.fst plenBv p_5.fst
    Js.fst) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p.snd.fst, Arg.imm 0, ()) } fun p_4 =>
    Expr.jnz (Arg.var p_4.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p.snd.snd.fst, Arg.var (dBv), ()) } fun p_5 =>
    Expr.jnz (Arg.var p_5.fst) (Expr.jump Js.fst (Arg.imm 0, ()))
    (Expr.jump Js.fst (Arg.var p.snd.fst, ())))
    (Expr.jump Js.fst (Arg.var p.snd.fst, ())))) Blocks.nil) fun Js =>
    qaRunAberthBranchExpr arbPtr pbuf boxes p.fst i nr plenBv dBv Js.fst)
    (Expr.jump Js.fst (Arg.var i, Arg.var p.fst, ())))
    (Expr.jump Js.fst (Arg.var i, Arg.var p.fst, ()))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var nr,
      Arg.imm 18446744073709551615, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl, args := (Arg.var nr,
      Arg.var (dBv), ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.imm 0, ()))

private theorem qa_post_real_cert_wp {Γ : Env}
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpSpec)
    (hAberth : Γ.Has "qqbar_aberth_isolate_all" qqbarAberthIsolateAllSpec)
    (hCertReal : Γ.Has "qqbar_poly_cert_real" qqbarPolyCertRealSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    (hCmpOrd : Γ.Has "qqbar_cmp_root_order" qqbarCmpRootOrderSpec)
    (hSwap : Γ.Has "qqbar_swap_elem" qqbarSwapElemSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr pPtr pbuf boxes
      i nr : BitVec 64}
    {scrCap cap plen d : Nat} {st st3 : PoolState} {ar ar3 : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly} {wsPb : List (BitVec 64)}
    {realRoots : List (FmpzPoly × CComplex)} {ivals : List (Rat × Rat)}
    {dRoots dRoots3 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m6 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hu12Le : 8 * plen + 80 * d ≤ scrCap)
    (hpbufEq : pbuf = scrPtr) (hboxEq : boxes = scrPtr + BitVec.ofNat 64 (8 * plen))
    (hPne : P ≠ []) (hd1 : 1 ≤ d) (hdCap : d ≤ cap) (hcapLt : cap < 2 ^ 54)
    (hPlenLt : P.length < 2 ^ 54) (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ [])
    (hPsfLeP : Psf.length ≤ P.length) (hplenEq : plen = Psf.length) (hdEq : d = plen - 1)
    (hplenBv : (BitVec.ofNat 64 plen).toNat = plen)
    (hdBv : (BitVec.ofNat 64 d).toNat = d)
    (hEquivPsf : ∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    (hwsL : wsPb.length = plen) (hrrLen : realRoots.length = nr.toNat)
    (hnrCap : nr.toNat ≤ cap) (hnrNe : nr ≠ qqbarErrCount)
    (hRealCertRes : RealRootCert P ivals realRoots)
    (hdenPb3 : BigIntListDenotes st3 wsPb Psf)
    (hwf3 : st3.Wf) (hExt03 : st.Extends st3)
    (har3 : ar3.Wf) (hExtAr03 : ar.Extends ar3)
    (hCons03 : ar.Conserves ar3 dRoots dRoots3)
    (hm6 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar3
      (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
      (scrCap - (8 * plen + 80 * d)) ⋆
      array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
      WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
        QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
          (cap - realRoots.length)) dRoots3 ⋆
      FmpqPolyAt st3 pPtr P ⋆ R) m6)
    (hQ : QaRootsPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr pPtr
      scrCap cap st ar P dRoots R Q) :
    wp Γ Q X (qaPostRealCertExpr ctxPtr arbPtr arenaPtr rootsPtr pbuf boxes i nr scrPtr
      (BitVec.ofNat 64 scrCap) (BitVec.ofNat 64 plen) (BitVec.ofNat 64 d)) m6 := by
  unfold qaPostRealCertExpr
  refine wp_join_vars1 (fun ok8 m8 =>
    (ok8 = 0#64 ∨ ok8 = 1#64) ∧ (ok8 = 1#64 → nr.toNat ≤ d) ∧ m6 = m8) ?_ ?_
  · rintro _ ok8 _ ⟨hok801, hnrLeD, rfl⟩
    -- `J12(2)`: `(i, ok)` after `if (ok != 0 && nr < d)` -> restore scratch, check ok, insertion
    -- sort!
    refine wp_join_vars2 (fun _ ok12 m12 =>
      ∃ (st12 : PoolState) (ar12 : ArenaState) (dRoots12 : BitVec 64 → Prop),
        (ok12 = 0#64 ∨ ok12 = 1#64) ∧ st12.Wf ∧ st.Extends st12 ∧
        ar12.Wf ∧ ar.Extends ar12 ∧ ar.Conserves ar12 dRoots dRoots12 ∧
        (ok12 = 1#64 → ∃ allRoots : List (FmpzPoly × CComplex),
          allRoots.length = d ∧ ComplexRootsCert P allRoots ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st12 ar12
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
           WithDom (QqbarIsoArrayAt st12 rootsPtr allRoots ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d))
             dRoots12 ⋆
           FmpqPolyAt st12 pPtr P ⋆ R) m12) ∧
        (ok12 = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st12 ar12
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots12 ⋆
           FmpqPolyAt st12 pPtr P ⋆ R) m12)) ?_ ?_
    · -- Inside `J12(2)`: restore scratch; if `ok == 0` return ERR, else sort & return `d`!
      rintro _ _ ok12 m12 ⟨st12, ar12, dRoots12, hok12, hwf12, hExt012, har12,
        hExtAr012, hCons012, hOk12, hFl12⟩
      have hRestoreScr : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st12 ar12
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆ PX) mX →
          storeOk mX i64 (arbPtr + 8#64) ∧
          storeOk (storeMem mX i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64) ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st12 ar12
            scrPtr scrCap ⋆ PX)
            (storeMem (storeMem mX i64 (arbPtr + 8#64) scrPtr) i64
              (arbPtr + 16#64) (BitVec.ofNat 64 scrCap)) := fun {PX mX} hmX => by
        have hpbR := qa_array64_to_region_sep (by omega : wsPb.length < 2 ^ 58)
          (by framecalc using hmX : (array64 pbuf wsPb ⋆ _) mX)
        rw [hwsL, hpbufEq] at hpbR
        have hbxR := acbSlotsAt_to_region d boxes (by omega)
          (by framecalc using hpbR : (AcbSlotsAt boxes d ⋆ _) mX)
        rw [hboxEq] at hbxR
        have hMg := region_merge_step (a := 8 * plen) (b := 80 * d) (by omega)
          (by framecalc using hbxR : (region scrPtr (8 * plen) ⋆
            region (scrPtr + BitVec.ofNat 64 (8 * plen)) (80 * d) ⋆ _) mX)
        have hArb := qqbarCtxPtrs_to_arbCtx (by framecalc using hMg :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st12 ar12
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆ _) mX)
        obtain ⟨hs1, hs2, hmR⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
          (by framecalc using hArb :
            (ArbCtxPtrs arbPtr poolPtr st12 (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
              (scrCap - (8 * plen + 80 * d)) ⋆ region scrPtr (8 * plen + 80 * d) ⋆ _) mX)
        exact ⟨hs1, hs2, qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
          (ArbCtxPtrs arbPtr poolPtr st12 scrPtr scrCap ⋆ _) _)⟩
      rcases hok12 with rfl | rfl
      · have hFl12' := hFl12 rfl
        obtain ⟨hs1, hs2, hmR⟩ := hRestoreScr (by framecalc using hFl12' :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st12 ar12
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
           (WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots12 ⋆
            FmpqPolyAt st12 pPtr P ⋆ R)) m12)
        wp_unfold; refine ⟨hs1, hs2, ?_⟩
        fbranch h0z h0nz
        · exact (hQ qqbarErrCount st12 ar12 dRoots12 _ hwf12 hExt012 har12
            hExtAr012 hCons012).2 rfl (by framecalc using hmR)
        · exact absurd rfl h0nz
      · obtain ⟨allRoots0, hallLen0, hCert0, hmOk12⟩ := hOk12 rfl
        obtain ⟨hs1, hs2, hmR⟩ := hRestoreScr (by framecalc using hmOk12 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st12 ar12
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
           (WithDom (QqbarIsoArrayAt st12 rootsPtr allRoots0 ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d)) dRoots12 ⋆
            FmpqPolyAt st12 pPtr P ⋆ R)) m12)
        wp_unfold; refine ⟨hs1, hs2, ?_⟩
        generalize storeMem (storeMem m12 i64 (arbPtr + 8#64) scrPtr) i64
          (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) = mS0 at hmR ⊢
        fbranch h1z h1nz
        · exact absurd h1z (by decide)
        · -- Insertion sort `J16(1)` (`idx = 1..d`), `J20(1)` (`j = idx..0`)!
          exact qa_sort_roots_wp hCmpOrd hSwap hPne hd1 hdCap hcapLt hdBv
            hallLen0 hCert0 hwf12 hExt012 har12 hExtAr012 hCons012
            (by framecalc using hmR) hQ
    · -- Body of `if (ok != 0 && nr < d)`: run Aberth + filter + init complex roots!
      intro _ hJ12
      fbranch hok8Nz hok8Z
      · fbranch hnrLtD hnrGeD
        · have hok8_1 : ok8 = 1#64 := by
            rcases hok801 with h0 | h1; exact absurd h0 hok8Nz; exact h1
          have hnrLt : nr.toNat < d := by rw [hdBv] at hnrLtD; exact hnrLtD
          -- Enter inner arena frame `t2 = arena->top`, `ps = qqbar_alloc_zp(arena, plen)`
          have hldTop2 : loadVal m6 i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar3.top) :=
            qqbarCtxPtrs_load_arena_top (by framecalc using hm6 :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar3 _ _ ⋆ _) m6)
          have hEnt2 := qa_qqbarCtx_enter_frame (by framecalc using hm6 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar3
              (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
              (scrCap - (8 * plen + 80 * d)) ⋆
             (array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
              WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
                QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
                  (cap - realRoots.length)) dRoots3 ⋆
              FmpqPolyAt st3 pPtr P ⋆ R)) m6)
          obtain ⟨h1_6, h2_6, h3_6, huEnt2⟩ := qqbarCtxPtrs_unpack (by framecalc using hEnt2 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar3.clearRetired
              (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
              (scrCap - (8 * plen + 80 * d)) ⋆
             (MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
              WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
                QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
                  (cap - realRoots.length)) dRoots3 ⋆
              FmpqPolyAt st3 pPtr P ⋆ R)) m6)
          wp_unfold; refine ⟨BitVec.ofNat 64 ar3.top, hldTop2, ?_⟩
          refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
          refine ⟨ar3.clearRetired, _, har3, by omega, by framecalc using huEnt2,
            fun ps ar4 m7 har4 hExtAr34 hpsRes => ?_⟩
          -- Join `J14(3)`: `(i, ok, out_cnt)` after `if (ps == 0) ok = 0 else { copy + aberth +
          -- filter }`
          refine wp_join_vars3 (fun _ ok14 outCnt m14 =>
            ∃ (st14 : PoolState) (ar14 : ArenaState) (dDead2 : BitVec 64 → Prop),
              (ok14 = 0#64 ∨ ok14 = 1#64) ∧ st14.Wf ∧ st.Extends st14 ∧
              ar14.Wf ∧ ar3.clearRetired.Extends ar14 ∧
              ar3.clearRetired.Conserves ar14 (fun _ => False) dDead2 ∧
              (ok14 = 1#64 → ∃ (keptBoxes : List AcbVal) (keptZs droppedZs allZs : List CComplex)
                (_ : nr.toNat ≤ outCnt.toNat) (_ : outCnt.toNat ≤ d)
                (_ : keptBoxes.length = outCnt.toNat - nr.toNat)
                (_ : keptZs.length = outCnt.toNat - nr.toNat),
                allZs.Nodup ∧ allZs.length = d ∧
                (∀ z ∈ allZs, evalZPolyC Psf z = (0, 0)) ∧
                List.Perm allZs (droppedZs ++ keptZs) ∧
                (∀ z ∈ droppedZs, z.2 = 0) ∧
                (∀ (idx : Nat) (hidx : idx < keptBoxes.length),
                  let b := keptBoxes[idx]'hidx
                  let z := keptZs[idx]'(by omega)
                  b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
                  ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
                BigIntListDenotes st14 wsPb Psf ∧
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar14
                  (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                  (scrCap - (8 * plen + 80 * d)) ⋆
                 MemDom dDead2 ⋆ MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
                 AcbArrayAt st14 boxes keptBoxes ⋆
                 AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (outCnt.toNat - nr.toNat)))
                   (d - (outCnt.toNat - nr.toNat)) ⋆
                 WithDom (QqbarIsoArrayAt st14 rootsPtr realRoots ⋆
                   QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat))
                     (cap - nr.toNat)) dRoots3 ⋆
                 FmpqPolyAt st14 pPtr P ⋆ R) m14) ∧
              (ok14 = 0#64 →
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar14
                  (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                  (scrCap - (8 * plen + 80 * d)) ⋆
                 MemDom dDead2 ⋆ MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
                 AcbSlotsAt boxes d ⋆
                 WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots3 ⋆
                 FmpqPolyAt st14 pPtr P ⋆ R) m14)) ?_ ?_
          · -- Inside `J14(3)`: release `ar3` frame, check `out_cnt == d`, init `roots_out[nr+k]`!
            rintro _ i14 ok14 outCnt m14 ⟨st14, ar14, dDead2, hok14, hwf14, hExt014,
              har14, hExtAr314, hCons314, hOk14, hFl14⟩
            -- Split `ok14 = 0` vs `ok14 = 1` for the release store (avoiding duplicating the body
            -- via `wp_join_vars1`!)
            have hRelStep : storeOk m14 i64 (arenaPtr + 8#64) ∧
                (ok14 = 1#64 → ∃ (keptBoxes : List AcbVal) (keptZs droppedZs allZs : List CComplex)
                  (_ : nr.toNat ≤ outCnt.toNat) (_ : outCnt.toNat ≤ d)
                  (_ : keptBoxes.length = outCnt.toNat - nr.toNat)
                  (_ : keptZs.length = outCnt.toNat - nr.toNat),
                  allZs.Nodup ∧ allZs.length = d ∧
                  (∀ z ∈ allZs, evalZPolyC Psf z = (0, 0)) ∧
                  List.Perm allZs (droppedZs ++ keptZs) ∧
                  (∀ z ∈ droppedZs, z.2 = 0) ∧
                  (∀ (idx : Nat) (hidx : idx < keptBoxes.length),
                    let b := keptBoxes[idx]'hidx
                    let z := keptZs[idx]'(by omega)
                    b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
                    ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
                  BigIntListDenotes st14 wsPb Psf ∧
                  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar3
                    (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                    (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
                   AcbArrayAt st14 boxes keptBoxes ⋆
                   AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (outCnt.toNat - nr.toNat)))
                     (d - (outCnt.toNat - nr.toNat)) ⋆
                   WithDom (QqbarIsoArrayAt st14 rootsPtr realRoots ⋆
                     QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat))
                       (cap - nr.toNat)) dRoots3 ⋆
                   FmpqPolyAt st14 pPtr P ⋆ R)
                    (storeMem m14 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar3.top))) ∧
                (ok14 = 0#64 →
                  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar3
                    (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                    (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
                   AcbSlotsAt boxes d ⋆
                   WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots3 ⋆
                   FmpqPolyAt st14 pPtr P ⋆ R)
                    (storeMem m14 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar3.top))) := by
              rcases hok14 with rfl | rfl
              · have hmF := hFl14 rfl
                obtain ⟨hs, hmR⟩ := qa_qqbarCtx_release_frame har14 hExtAr314 hCons314
                  (by framecalc using hmF :
                    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar14
                      (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                      (scrCap - (8 * plen + 80 * d)) ⋆
                     MemDom dDead2 ⋆ MemDom ar3.retired ⋆
                     (array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
                      WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots3 ⋆
                      FmpqPolyAt st14 pPtr P ⋆ R)) m14)
                exact ⟨hs, fun h => absurd h (by decide), fun _ => by framecalc using hmR⟩
              · obtain ⟨kb, kz, dz, az, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hm14⟩ :=
                  hOk14 rfl
                obtain ⟨hs, hmR⟩ := qa_qqbarCtx_release_frame har14 hExtAr314 hCons314
                  (by framecalc using hm14 :
                    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar14
                      (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                      (scrCap - (8 * plen + 80 * d)) ⋆
                     MemDom dDead2 ⋆ MemDom ar3.retired ⋆
                     (array64 pbuf wsPb ⋆ AcbArrayAt st14 boxes kb ⋆
                      AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (outCnt.toNat - nr.toNat)))
                        (d - (outCnt.toNat - nr.toNat)) ⋆
                      WithDom (QqbarIsoArrayAt st14 rootsPtr realRoots ⋆
                        QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat))
                          (cap - nr.toNat)) dRoots3 ⋆
                      FmpqPolyAt st14 pPtr P ⋆ R)) m14)
                exact ⟨hs, fun _ => ⟨kb, kz, dz, az, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
                    by framecalc using hmR⟩,
                  fun h => absurd h (by decide)⟩
            obtain ⟨hsRel2, hOk14R, hFl14R⟩ := hRelStep
            wp_unfold; refine ⟨hsRel2, ?_⟩
            generalize storeMem m14 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar3.top) =
              m15 at hOk14R hFl14R ⊢
            refine wp_join_vars1 (fun ok18 m18 =>
              (ok18 = 0#64 ∨ ok18 = 1#64) ∧ m15 = m18 ∧
              (ok18 = 1#64 → ∃ (keptBoxes : List AcbVal) (keptZs : List CComplex)
                (_ : keptBoxes.length = d - nr.toNat) (_ : keptZs.length = d - nr.toNat),
                (realRoots.map Prod.snd ++ keptZs).Nodup ∧
                (realRoots.map Prod.snd ++ keptZs).length = d ∧
                (∀ z ∈ realRoots.map Prod.snd ++ keptZs, evalQPolyC P z = (0, 0)) ∧
                (∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots.map Prod.snd ++ keptZs) ∧
                (∀ (idx : Nat) (hidx : idx < keptBoxes.length),
                  let b := keptBoxes[idx]'hidx
                  let z := keptZs[idx]'(by omega)
                  b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
                  ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
                BigIntListDenotes st14 wsPb Psf ∧
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar3
                  (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                  (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
                 AcbArrayAt st14 boxes keptBoxes ⋆
                 AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (d - nr.toNat)))
                   (d - (d - nr.toNat)) ⋆
                 WithDom (QqbarIsoArrayAt st14 rootsPtr realRoots ⋆
                   QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat))
                     (cap - nr.toNat)) dRoots3 ⋆
                 FmpqPolyAt st14 pPtr P ⋆ R) m18) ∧
              (ok18 = 0#64 →
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar3
                  (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                  (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
                 AcbSlotsAt boxes d ⋆
                 WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots3 ⋆
                 FmpqPolyAt st14 pPtr P ⋆ R) m18)) ?_ ?_
            · -- Loop `J22(3)`: `(i, ok, k)` for `k = 0..nc` initializing `roots_out[nr + k]`!
              rintro _ ok18 _ ⟨hok18, rfl, hOk18, hFl18⟩
              have hncEq : BitVec.ofNat 64 d - nr = BitVec.ofNat 64 (d - nr.toNat) := by
                apply BitVec.eq_of_toNat_eq
                have hle : nr ≤ BitVec.ofNat 64 d := by rw [BitVec.le_def, hdBv]; omega
                rw [BitVec.toNat_sub_of_le hle, hdBv, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega)]
              have hncBv : (BitVec.ofNat 64 (d - nr.toNat)).toNat = d - nr.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              wp_unfold; rw [hncEq]
              exact qa_init_complex_loop_wp hAcbSet hQqbarInit hFitLen hSimplify
                hd1 hdCap hcapLt hPlenLt hPsfNorm hPsfNe hPsfLeP hplenEq hdEq
                hplenBv hwsL hrrLen hnrLt hncBv hok18 hwf14 hExt014 har3 hExtAr03
                hCons03 hOk18 hFl18 hJ12
            · -- Body of `if (ok != 0 && out_cnt != d) ok = 0`
              intro _ hJ18
              fbranch hok14Nz hok14Z
              · have hok14_1 : ok14 = 1#64 := by
                  rcases hok14 with h0 | h1; exact absurd h0 hok14Nz; exact h1
                obtain ⟨kb, kz, dz, az, hnrOc, hocD, hkbL, hkzL, hazNd, hazL,
                  hazM, hPerm, hdzR, hkbC, hden14, hm15⟩ := hOk14R hok14_1
                fbranch hocNeD hocEqD
                · have hBxSl := sep_mono (P := AcbArrayAt st14 boxes kb)
                    (P' := AcbSlotsAt boxes (outCnt.toNat - nr.toNat))
                    (fun _ ha => hkbL ▸ acbArrayAt_to_slots ha)
                    (by framecalc using hm15 : (AcbArrayAt st14 boxes kb ⋆ _) m15)
                  have hBxAll := (acbSlotsAt_append (p := boxes)
                    (n1 := outCnt.toNat - nr.toNat) (n2 := d - (outCnt.toNat - nr.toNat))
                    (m := m15)).mp (by framecalc using hBxSl)
                  rw [show outCnt.toNat - nr.toNat + (d - (outCnt.toNat - nr.toNat)) = d by
                    omega] at hBxAll
                  have hAny := qa_qqbarIsoTail_to_anySlots (by omega)
                    (by rw [← hrrLen] at hBxAll; framecalc using hBxAll :
                      (WithDom (QqbarIsoArrayAt st14 rootsPtr realRoots ⋆
                        QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
                          (cap - realRoots.length)) dRoots3 ⋆ _) m15)
                  exact hJ18 0#64 m15 ⟨Or.inl rfl, rfl, fun h => absurd h (by decide),
                    fun _ => by framecalc using hAny⟩
                · have hocNat : outCnt.toNat = d := by
                    have := congrArg BitVec.toNat hocEqD; rwa [hdBv] at this
                  rw [hocNat] at hkbL hkzL hm15
                  obtain ⟨hRNd, hRMem, hRComp⟩ := qa_realRootCert_to_merge_hyps hRealCertRes
                  obtain ⟨hAllNd, hAllLen, hAllMem, hAllComp⟩ :=
                    qqbar_roots_merge_cert hPsfNorm hPsfNe hEquivPsf
                      hRNd hRMem hRComp hazNd (by omega) hazM ⟨dz, hPerm, hdzR⟩
                      (by simp [hrrLen, hkzL]; omega)
                  wp_unfold; rw [hok14_1]
                  exact hJ18 1#64 m15 ⟨Or.inr rfl, rfl,
                    fun _ => ⟨kb, kz, hkbL, hkzL, hAllNd, by omega, hAllMem, hAllComp,
                      hkbC, hden14, hm15⟩,
                    fun h => absurd h (by decide)⟩
              · exact hJ18 ok14 m15 ⟨hok14, rfl,
                  fun h1 => absurd (h1.symm.trans hok14Z) (by decide),
                  fun _ => hFl14R hok14Z⟩
          · intro _ hJ14
            exact qa_run_aberth_branch_wp hAberth hCertReal hAcbSet hdCap hcapLt
              hPlenLt hPsfNorm hPsfNe hPsfLeP hplenEq hdEq hplenBv hdBv hwsL
              hrrLen hnrLt hnrCap hdenPb3 hwf3 hExt03 har4 hExtAr34 h1_6 h2_6
              h3_6
              (by
                rcases hpsRes with ⟨h1, h2, hm⟩ | ⟨h1, h2, h3, ws, h4, hm⟩
                · exact Or.inl ⟨h1, h2, by framecalc using hm⟩
                · exact Or.inr ⟨h1, h2, h3, ws, h4, by framecalc using hm⟩)
              hJ14
        · -- `ok8 = 1` and `nr >= d` -> `nr == d`! All roots are ALREADY real!
          have hok8_1 : ok8 = 1#64 := by
            rcases hok801 with h0 | h1; exact absurd h0 hok8Nz; exact h1
          have hnrEqD : nr.toNat = d := by
            have h1 := hnrLeD hok8_1; rw [hdBv] at hnrGeD; omega
          obtain ⟨hRNd, hRMem, hRComp⟩ := qa_realRootCert_to_merge_hyps hRealCertRes
          have hCompAll : ∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots.map Prod.snd :=
            fun z hz => evalZPolyC_roots_complete_of_deg hPsfNorm hPsfNe hRNd
              (by simp [hrrLen, hnrEqD, hdEq, hplenEq])
              (fun w hw => (hEquivPsf w).mpr (hRMem w hw).1)
              z ((hEquivPsf z).mpr hz)
          have hCertRealOnly : ComplexRootsCert P realRoots :=
            complexRootsCert_of_nodup (by omega)
              (fun r hr => (hRMem r.2 (List.mem_map_of_mem hr)).1) hRNd hCompAll
          wp_unfold; rw [hok8_1]
          exact hJ12 i 1#64 m6 ⟨st3, ar3, dRoots3, Or.inr rfl, hwf3, hExt03,
            har3, hExtAr03, hCons03,
            fun _ => ⟨realRoots, by omega, hCertRealOnly,
              by rw [hrrLen, hnrEqD] at hm6; framecalc using hm6⟩,
            fun h => absurd h (by decide)⟩
      · -- `ok8 = 0` (`nr > d`): fail cleanly!
        have hAny := qa_qqbarIsoTail_to_anySlots (by rw [hrrLen]; exact hnrCap)
          (by framecalc using hm6 :
            (WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
              QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
                (cap - realRoots.length)) dRoots3 ⋆ _) m6)
        wp_unfold; rw [hok8Z]
        exact hJ12 i 0#64 m6 ⟨st3, ar3, dRoots3, Or.inl rfl, hwf3, hExt03,
          har3, hExtAr03, hCons03, fun h => absurd h (by decide),
          fun _ => by framecalc using hAny⟩
  · intro _ hJ8
    fbranch hneErr heqErr
    · fbranch hleD hgtD
      · exact hJ8 1#64 m6 ⟨Or.inr rfl, fun _ => by rw [hdBv] at hleD; exact hleD, rfl⟩
      · exact hJ8 0#64 m6 ⟨Or.inl rfl, fun h => absurd h (by decide), rfl⟩
    · exact absurd heqErr hnrNe

private def qaCopyAndRealCertExpr (ctxPtr arbPtr arenaPtr rootsPtr pPtr pSf pbuf boxes
    scrPtr scrCapBv arTopBv plenBv dBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var (plenBv), ()) } fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pbuf, Arg.var p_2.fst,
      ()) } fun p_3 => Expr.load i64 (Arg.var pSf) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_4.fst,
      ()) } fun p_5 => Expr.load i64 (Arg.var p_5.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p_3.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p => Expr.jump Js.fst (Arg.var p.fst, ()))) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p_2 =>
    Expr.store (t := i64) (Arg.var (arTopBv)) (Arg.var p_2.fst)
    (Expr.call (as := [i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_roots_fmpq_poly_real_cert" (Arg.var ctxPtr, Arg.var rootsPtr,
    Arg.imm 0, Arg.var pPtr, ()) fun p_3 =>
    qaPostRealCertExpr ctxPtr arbPtr arenaPtr rootsPtr pbuf boxes p.fst p_3.fst scrPtr scrCapBv
    plenBv dBv))) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem qa_copy_and_real_cert_wp {Γ : Env}
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpSpec)
    (hRealCert : Γ.Has "qqbar_roots_fmpq_poly_real_cert" qqbarRootsFmpqPolyRealCertFullSpec)
    (hAberth : Γ.Has "qqbar_aberth_isolate_all" qqbarAberthIsolateAllSpec)
    (hCertReal : Γ.Has "qqbar_poly_cert_real" qqbarPolyCertRealSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    (hCmpOrd : Γ.Has "qqbar_cmp_root_order" qqbarCmpRootOrderSpec)
    (hSwap : Γ.Has "qqbar_swap_elem" qqbarSwapElemSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr pPtr pSf pbuf boxes : BitVec 64}
    {scrCap cap plen d : Nat} {st st2 : PoolState} {ar ar1 : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly} {wsPb0 : List (BitVec 64)}
    {dRoots : BitVec 64 → Prop} {R : Mem 64 → Prop} {m4 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hu12Le : 8 * plen + 80 * d ≤ scrCap)
    (hpbufEq : pbuf = scrPtr) (hboxEq : boxes = scrPtr + BitVec.ofNat 64 (8 * plen))
    (hrootsNe0 : rootsPtr ≠ 0#64) (hPne : P ≠ []) (hd1 : 1 ≤ d)
    (hdegCap : P.length - 1 ≤ cap) (hdCap : d ≤ cap) (hcapLt : cap < 2 ^ 54)
    (hPlenLt : P.length < 2 ^ 54) (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ [])
    (hPsfLeP : Psf.length ≤ P.length) (hplenEq : plen = Psf.length) (hdEq : d = plen - 1)
    (hplenBv : (BitVec.ofNat 64 plen).toNat = plen)
    (hdBv : (BitVec.ofNat 64 d).toNat = d)
    (hEquivPsf : ∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    (hwsPbLen : wsPb0.length = plen)
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2)
    (har : ar.Wf) (har1 : ar1.Wf) (hExtAr1 : ar.clearRetired.Extends ar1)
    (hCons1 : ar.clearRetired.Conserves ar1 (fun _ => False) (inRange pSf (24 + 8 * P.length)))
    (hBoxSl : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1
      (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) (scrCap - (8 * plen + 80 * d)) ⋆
      array64 pbuf wsPb0 ⋆ AcbSlotsAt boxes d ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ FmpqPolyAt st2 pPtr P ⋆ R) m4)
    (hQ : QaRootsPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr pPtr
      scrCap cap st ar P dRoots R Q) :
    wp Γ Q X (qaCopyAndRealCertExpr ctxPtr arbPtr arenaPtr rootsPtr pPtr pSf pbuf boxes
      scrPtr (BitVec.ofNat 64 scrCap) (BitVec.ofNat 64 ar.top)
      (BitVec.ofNat 64 plen) (BitVec.ofNat 64 d)) m4 := by
  unfold qaCopyAndRealCertExpr
  refine wp_loop_vars1 (fun i => plen - i.toNat) (fun i mI =>
    ∃ wsPb : List (BitVec 64), i.toNat ≤ plen ∧ wsPb.length = plen ∧
      BigIntListDenotes st2 (wsPb.take i.toNat) (Psf.take i.toNat) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1
        (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) (scrCap - (8 * plen + 80 * d)) ⋆
       array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
       WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ FmpqPolyAt st2 pPtr P ⋆ R) mI) ?_ ?_
  · rintro _ i mI hBackI ⟨wsPb, hiLe, hwsL, hdenPb, hmI⟩
    fbranch hilt hige
    · have hiNat : i.toNat < plen := by rw [hplenBv] at hilt; exact hilt
      have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨cP', hsP', tailP', _, hhsP', _, _, hdenP', hFlatI⟩ :=
        fmpzPolyAtCap_unpack (withDom_elim (by framecalc using hmI :
          (WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆ _) mI))
      have hldCP' : loadVal mI i64 pSf = some cP' := loadVal_cell64 (by framecalc using hFlatI)
      have hiLt' : i.toNat < (hsP' ++ tailP').length := by simp [hhsP']; omega
      have hldEl : loadVal mI i64 (cP' + BitVec.ofNat 64 (8 * i.toNat)) =
          some (hsP'[i.toNat]'(by omega)) := by
        have heq : (hsP' ++ tailP')[i.toNat]'hiLt' = hsP'[i.toNat]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [← heq]; exact loadVal_array64 hiLt' (by framecalc using hFlatI)
      obtain ⟨hsSt, hmSt⟩ := store_array64 (hsP'[i.toNat]'(by omega))
        (by omega : i.toNat < wsPb.length) (by framecalc using hmI : (array64 pbuf wsPb ⋆ _) mI)
      wp_unfold; rw [hi8]
      refine ⟨cP', hldCP', hsP'[i.toNat]'(by omega), hldEl, hsSt, ?_⟩
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := q_bv64_add1_toNat (by omega)
      have hcurD := BigIntListDenotes.getElem hdenP' i.toNat (by omega) (by omega)
      have hden' := qa_bigIntListDenotes_take_set (by omega) (by omega) hdenPb hcurD
      exact hBackI (i + 1#64) _ (by rw [hi1]; omega)
        ⟨wsPb.set i.toNat (hsP'[i.toNat]'(by omega)),
          by rw [hi1]; omega, by simp [hwsL], by rw [hi1]; exact hden',
          by framecalc using hmSt⟩
    · -- Exit copy loop! Release arena frame (`p_sf`), run `qqbar_roots_fmpq_poly_real_cert`!
      have hiEq : i.toNat = plen := by rw [hplenBv] at hige; omega
      rw [hiEq, List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)] at hdenPb
      have hDead1 := withDom_toMemDom (by framecalc using hmI :
        (WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆ _) mI)
      obtain ⟨hsRel1, hmRel1⟩ := qa_qqbarCtx_release_frame har1 hExtAr1 hCons1
        (by framecalc using hDead1 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) (scrCap - (8 * plen + 80 * d)) ⋆
           MemDom (inRange pSf (24 + 8 * P.length)) ⋆ MemDom ar.retired ⋆
           (array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
            WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ FmpqPolyAt st2 pPtr P ⋆ R)) mI)
      wp_unfold; refine ⟨hsRel1, ?_⟩
      generalize storeMem mI i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = m5 at hmRel1 ⊢
      -- Call `nr = qqbar_roots_fmpq_poly_real_cert(ctx, roots_out, NULL, p)`
      refine wp_call_spec hRealCert ?_; dsimp only [vals, Arg.val]
      refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr,
        scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d), scrCap - (8 * plen + 80 * d),
        st2, ar, P, cap, dRoots, _, hwf2, har, hPlenLt, hdegCap, hcapLt,
        by unfold OptQqbarHdrSlotsAt OptQqbarIsoIntervalSlotsAt
           simp only [hrootsNe0, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte]
           framecalc using hmRel1,
        fun nr st3 ar3 dRoots3 m6 hwf3 hExt23 har3 hExtAr03 hCons03 => ⟨?_, ?_⟩⟩
      · intro hnrNe realRoots ivals _ hrrLen hivLen hnrCap hRealCertRes hm6
        unfold OptQqbarIsoTailAt OptQqbarIsoIntervalTailAt at hm6
        simp only [hrootsNe0, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm6
        have hCons03 : ar.Conserves ar3 dRoots dRoots3 := by
          intro k; have hc := hCons03 k; unfold optDom at hc; grind
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        have hdenPb3 : BigIntListDenotes st3 wsPb Psf := BigIntListDenotes.mono hExt23 hdenPb
        -- `J8(1)`: `ok = (nr != QQBAR_ERR_COUNT && nr <= d) ? 1 : 0`
        exact qa_post_real_cert_wp hAllocZp hAberth hCertReal hAcbSet hQqbarInit
          hFitLen hSimplify hCmpOrd hSwap hcap58 hscrPos hscrFit hu12Le hpbufEq
          hboxEq hPne hd1 hdCap hcapLt hPlenLt hPsfNorm hPsfNe hPsfLeP hplenEq
          hdEq hplenBv hdBv hEquivPsf hwsL hrrLen hnrCap hnrNe hRealCertRes
          hdenPb3 hwf3 hExt03 har3 hExtAr03 hCons03 (by framecalc using hm6) hQ
      · -- Real-cert failed: `ok = 0` skips Aberth & sort, restores scratch & returns ERR!
        rintro rfl hm6
        unfold OptQqbarAnySlotsAt OptQqbarIsoIntervalSlotsAt at hm6
        simp only [hrootsNe0, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm6
        have hCons03 : ar.Conserves ar3 dRoots dRoots3 := by
          intro k; have hc := hCons03 k; unfold optDom at hc; grind
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        refine wp_join_vars1 (fun ok8 m8 => ok8 = 0#64 ∧ m6 = m8) ?_ ?_
        · rintro _ ok8 _ ⟨rfl, rfl⟩
          refine wp_join_vars2 (fun _ ok12 m12 => ok12 = 0#64 ∧ m6 = m12) ?_ ?_
          · rintro _ _ ok12 _ ⟨rfl, rfl⟩
            have hpbR := qa_array64_to_region_sep (by omega : wsPb.length < 2 ^ 58)
              (by framecalc using hm6 : (array64 pbuf wsPb ⋆ _) m6)
            rw [hwsL, hpbufEq] at hpbR
            have hbxR := acbSlotsAt_to_region d boxes (by omega)
              (by framecalc using hpbR : (AcbSlotsAt boxes d ⋆ _) m6)
            rw [hboxEq] at hbxR
            have hMg := region_merge_step (a := 8 * plen) (b := 80 * d) (by omega)
              (by framecalc using hbxR : (region scrPtr (8 * plen) ⋆
                region (scrPtr + BitVec.ofNat 64 (8 * plen)) (80 * d) ⋆ _) m6)
            have hArb := qqbarCtxPtrs_to_arbCtx (by framecalc using hMg :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar3 _ _ ⋆ _) m6)
            obtain ⟨hs1, hs2, hmR⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
              (by framecalc using hArb :
                (ArbCtxPtrs arbPtr poolPtr st3 (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                  (scrCap - (8 * plen + 80 * d)) ⋆ region scrPtr (8 * plen + 80 * d) ⋆ _) m6)
            wp_unfold; refine ⟨hs1, hs2, ?_⟩
            have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
              (ArbCtxPtrs arbPtr poolPtr st3 scrPtr scrCap ⋆ _)
                (storeMem (storeMem m6 i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
                  (BitVec.ofNat 64 scrCap)))
            fbranch h0z h0nz
            · exact (hQ qqbarErrCount st3 ar3 dRoots3 _ hwf3 hExt03 har3 hExtAr03 hCons03).2
                rfl (by framecalc using hctxR)
            · exact absurd rfl h0nz
          · intro _ hJ12
            fbranch h0Nz h0Z
            · exact absurd rfl h0Nz
            · exact hJ12 i 0#64 m6 ⟨rfl, rfl⟩
        · intro _ hJ8
          fbranch hneErr heqErr
          · exact absurd rfl hneErr
          · exact hJ8 0#64 m6 ⟨rfl, rfl⟩
  · intro _ hJ; wp_unfold
    exact hJ 0#64 m4 ⟨wsPb0, Nat.zero_le _, hwsPbLen, trivial, by framecalc using hBoxSl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
theorem qqbar_roots_fmpq_poly_wp (Γ : Env)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpSpec)
    (hToSqfree : Γ.Has "qqbar_fmpq_poly_to_sqfree_z" qqbarFmpqPolyToSqfreeZSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hRealCert : Γ.Has "qqbar_roots_fmpq_poly_real_cert" qqbarRootsFmpqPolyRealCertFullSpec)
    (hAberth : Γ.Has "qqbar_aberth_isolate_all" qqbarAberthIsolateAllSpec)
    (hCertReal : Γ.Has "qqbar_poly_cert_real" qqbarPolyCertRealSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    (hCmpOrd : Γ.Has "qqbar_cmp_root_order" qqbarCmpRootOrderSpec)
    (hSwap : Γ.Has "qqbar_swap_elem" qqbarSwapElemSpec) :
    ∀ xs m Q X, qqbarRootsFmpqPolyFullSpec xs m Q X →
      Func.wp Γ qqbar_roots_fmpq_poly.body xs m Q X := by
  rintro ⟨ctxPtr, rootsPtr, pPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, cap, dRoots, R,
      hwf, har, hrootsNe0, hPlenLt, hdegCap, hcapLt, hm, hQ⟩
  dsimp only [Func.wp, qqbar_roots_fmpq_poly, qqbar_roots_fmpq_poly_body]
  obtain ⟨csP, denP, cP, hdP, hsP, tailP, hdenPpos, hcsPnorm, _, _, hPeq, _, _, _, _, hPflat⟩ :=
    fmpqPolyAt_unpackR (by framecalc using hm : (FmpqPolyAt st pPtr P ⋆ _) m)
  have hPlenEq : P.length = csP.length := by rw [hPeq, qPolyOfZPoly_length hcsPnorm hdenPpos]
  have hPnorm : qPolyIsNormal P := by rw [hPeq]; exact qPolyOfZPoly_isNormal csP denP
  have hldPlen : loadVal m i64 (pPtr + 16#64) = some (BitVec.ofNat 64 P.length) := by
    rw [hPlenEq]; exact loadVal_cell64 (by framecalc using hPflat)
  have hPlenBv : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldPlen, ?_⟩
  fbranch hpLen0 hpLenNz
  · -- `p->length == 0` -> return `QQBAR_ERR_COUNT`
    have hAny := sep_mono (P := WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots)
      (P' := WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots)
      (fun _ ⟨h1, h2⟩ => ⟨qqbarHdrSlotsAt_to_anySlots h1, h2⟩)
      (by framecalc using hm : (WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ _) m)
    exact (hQ qqbarErrCount st ar dRoots m hwf (PoolState.Extends.refl st) har
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRoots)).2 rfl
      (by framecalc using hAny)
  · refine ⟨BitVec.ofNat 64 P.length, hldPlen, ?_⟩
    fbranch hpLen1 hpLenNe1
    · -- `p->length == 1` -> nonzero constant polynomial, 0 roots!
      have hP1 : P.length = 1 := by
        have := congrArg BitVec.toNat hpLen1
        rw [hPlenBv, show (1 : BitVec 64).toNat = 1 from rfl] at this; exact this
      have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hCert0 : ComplexRootsCert P [] :=
        ⟨by simp, fun _ h => absurd h (by simp), fun _ _ hi => absurd hi (by simp),
         fun z hz => absurd hz (qa_evalQPolyC_const_ne_zero hPnorm hP1 z)⟩
      exact (hQ 0#64 st ar dRoots m hwf (PoolState.Extends.refl st) har
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRoots)).1
        (by decide) [] hPne rfl (Nat.zero_le _) hCert0 (by
          simp only [QqbarIsoArrayAt, Nat.mul_zero, Nat.sub_zero,
            show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.add_zero]
          have hEmp := sep_mono (P := WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots)
            (P' := WithDom (emp ⋆ QqbarHdrSlotsAt rootsPtr cap) dRoots)
            (fun _ ⟨h1, h2⟩ => ⟨by framecalc using h1, h2⟩)
            (by framecalc using hm : (WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
               FmpqPolyAt st pPtr P ⋆ R)) m)
          framecalc using hEmp)
    · -- `2 ≤ P.length`: enter arena frame, `p_sf = qqbar_alloc_zp(arena, p->length)`
      have hPge2 : 2 ≤ P.length := by
        apply Classical.byContradiction; intro h
        rcases (by omega : P.length = 0 ∨ P.length = 1) with h0 | h1
        · rw [h0] at hpLenNz; exact hpLenNz rfl
        · rw [h1] at hpLenNe1; exact hpLenNe1 rfl
      have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hldPoly : loadVal m i64 ctxPtr = some polyPtr :=
        qqbarCtxPtrs_load_poly (by framecalc using hm)
      have hldAr : loadVal m i64 (polyPtr + 8#64) = some arenaPtr :=
        qqbarCtxPtrs_load_arena (by framecalc using hm)
      have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
        qqbarCtxPtrs_load_arb (by framecalc using hm)
      have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) :=
        qqbarCtxPtrs_load_arena_top (by framecalc using hm)
      have hEnt := qa_qqbarCtx_enter_frame (by framecalc using hm :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
         (WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ FmpqPolyAt st pPtr P ⋆ R)) m)
      obtain ⟨hcap58, hscrPos, hscrFit, huEnt⟩ := qqbarCtxPtrs_unpack (by framecalc using hEnt :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
         (MemDom ar.retired ⋆ WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
          FmpqPolyAt st pPtr P ⋆ R)) m)
      refine ⟨polyPtr, hldPoly, arenaPtr, hldAr, arbPtr, hldArb, BitVec.ofNat 64 ar.top, hldTop,
        BitVec.ofNat 64 P.length, hldPlen, ?_⟩
      refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, _, har, by omega, by framecalc using huEnt,
        fun pSf ar1 m1 har1 hExtAr1 hpSfRes => ?_⟩
      -- Join `J0(0)`: arena release + return `QQBAR_ERR_COUNT`
      refine wp_join0 (fun mF =>
        ∃ (stF : PoolState) (arF : ArenaState) (dDead : BitVec 64 → Prop),
          stF.Wf ∧ st.Extends stF ∧ arF.Wf ∧ ar.clearRetired.Extends arF ∧
          ar.clearRetired.Conserves arF (fun _ => False) dDead ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
           MemDom dDead ⋆ MemDom ar.retired ⋆
           WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ FmpqPolyAt stF pPtr P ⋆ R) mF) ?_ ?_
      · rintro _ mF ⟨stF, arF, dDead, hwfF, hExtF, harF, hExtArF, hConsF, hmF⟩
        obtain ⟨hsRel, hmRel⟩ :=
          qa_qqbarCtx_release_frame harF hExtArF hConsF (by framecalc using hmF :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
           MemDom dDead ⋆ MemDom ar.retired ⋆
           (WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ FmpqPolyAt stF pPtr P ⋆ R)) mF)
        wp_unfold; refine ⟨hsRel, ?_⟩
        have hAny := sep_mono (P := WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots)
          (P' := WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots)
          (fun _ ⟨h1, h2⟩ => ⟨qqbarHdrSlotsAt_to_anySlots h1, h2⟩)
          (by framecalc using hmRel : (WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ _)
            (storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
        exact (hQ qqbarErrCount stF ar dRoots _ hwfF hExtF har
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRoots)).2 rfl
          (by framecalc using hAny)
      · intro _ hJ0
        fbranch hpSf0 hpSfNz
        · rcases hpSfRes with ⟨_, hcons, hm1⟩ | ⟨_, hne, _⟩
          · have hctx1 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm1 :
              (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
               cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                 cell64 (arbPtr + 8#64) scrPtr ⋆
               cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
               FlintArenaAt arenaPtr ar1 ⋆ region scrPtr scrCap ⋆ _) m1)
            exact hJ0 m1 ⟨st, ar1, fun _ => False, hwf, PoolState.Extends.refl st,
              har1, hExtAr1, hcons, by rw [memDom_empty]; framecalc using hctx1⟩
          · exact absurd hpSf0 hne
        · rcases hpSfRes with ⟨h0, _⟩ | ⟨hpSfEq, _, har1Eq, wsPsf, hwsLen, hm1⟩
          · exact absurd h0 hpSfNz
          · have hPnz : P.length ≠ 0 := by omega
            rw [hPlenBv] at har1Eq hwsLen hm1
            simp only [hPnz, ↓reduceIte] at har1Eq hwsLen hm1
            have hCons1 : ar.clearRetired.Conserves ar1 (fun _ => False)
                (inRange pSf (24 + 8 * P.length)) := by
              rw [har1Eq]; exact qa_conserves_bump (fun k => by rw [hpSfEq])
            have hSlot :=
              sep_mono (P := WithDom (FmpzPolyBufAt pSf 0 wsPsf) (inRange pSf (24 + 8 * P.length)))
              (P' := WithDom (FmpzPolySlotCap pSf P.length) (inRange pSf (24 + 8 * P.length)))
              (fun _ ⟨h1, h2⟩ => ⟨⟨0, wsPsf, hwsLen, h1⟩, h2⟩)
              (by framecalc using hm1 :
                (WithDom (FmpzPolyBufAt pSf 0 wsPsf) (inRange pSf (24 + 8 * P.length)) ⋆ _) m1)
            -- `qqbar_fmpq_poly_to_sqfree_z(ctx->poly, p_sf, p)`
            have hldPoly1 : loadVal m1 i64 ctxPtr = some polyPtr :=
              loadVal_cell64 (by framecalc using hSlot)
            wp_unfold; refine ⟨polyPtr, hldPoly1, ?_⟩
            refine wp_call_spec hToSqfree ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, arenaPtr, st, ar1, P, P.length, inRange pSf (24 + 8 * P.length), _,
              hwf, har1, hPlenLt, by unfold FlintPolyCtxPtrs; framecalc using hSlot,
              fun rcSq st2 ar2 alloc2 d2 m2 _ hwf2 hExt02 har2 hExtAr12 hCons12 hNo2 => ⟨?_, ?_⟩⟩
            · rintro rfl Psf _ hPsfNe hPsfLeP _ hGe2Sq hSimpPsf hEquivPsf hm2
              obtain ⟨har2Eq, hd2Eq, ha2Eq⟩ := hNo2 (Nat.le_refl _)
              rw [har2Eq, hd2Eq, ha2Eq] at hm2
              obtain ⟨hPsfGe2, _, hPsfLead⟩ := hGe2Sq hPge2
              have hctx2 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit
                (by unfold FlintPolyCtxPtrs at hm2
                    framecalc using hm2 :
                      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                        cell64 polyPtr poolPtr ⋆
                       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                         cell64 (arbPtr + 8#64) scrPtr ⋆
                       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st2 ⋆
                       FlintArenaAt arenaPtr ar1 ⋆ region scrPtr scrCap ⋆ _) m2)
              fbranch hsqZ hsqNz
              · exact absurd hsqZ (by decide)
              · -- `Psf` squarefree (`2 ≤ Psf.length ≤ P.length`): allocate `pbuf` + `boxes`!
                obtain ⟨cPsf, hsPsf, tailPsf, hPsfNorm, hhsPsfLen, _, _, hdenPsf, hPsfFlat⟩ :=
                  fmpzPolyAtCap_unpack (withDom_elim (by framecalc using hctx2 :
                    (WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 +
                      8 * P.length)) ⋆ _) m2))
                let plen : Nat := Psf.length
                let d : Nat := plen - 1
                have hd1 : 1 ≤ d := by omega
                have hdCap : d ≤ cap := by omega
                have hldPlen2 : loadVal m2 i64 (pSf + 8#64) = some (BitVec.ofNat 64 plen) :=
                  loadVal_cell64 (by framecalc using hPsfFlat)
                have hldS0 : loadVal m2 i64 (arbPtr + 8#64) = some scrPtr := by
                  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hctx2
                  exact loadVal_cell64 (by framecalc using hu)
                have hldC0 : loadVal m2 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) := by
                  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hctx2
                  exact loadVal_cell64 (by framecalc using hu)
                have hplenBv : (BitVec.ofNat 64 plen).toNat = plen := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hdBv : (BitVec.ofNat 64 d).toNat = d := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hdSub : BitVec.ofNat 64 plen - 1 = BitVec.ofNat 64 d := by
                  apply BitVec.eq_of_toNat_eq
                  have h1le : (1 : BitVec 64) ≤ BitVec.ofNat 64 plen := by
                    rw [BitVec.le_def, hplenBv]; show 1 ≤ plen; omega
                  rw [BitVec.toNat_sub_of_le h1le, hplenBv, hdBv]; rfl
                have hplen8 : BitVec.ofNat 64 plen * 8 = BitVec.ofNat 64 (8 * plen) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, hplenBv, BitVec.toNat_ofNat,
                    show (8 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have hd80 : BitVec.ofNat 64 d * 80 = BitVec.ofNat 64 (80 * d) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, hdBv, BitVec.toNat_ofNat,
                    show (80 : BitVec 64).toNat = 80 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have halPlen8 : (((if (BitVec.ofNat 64 plen * 8).toNat = 0 then 8
                    else (BitVec.ofNat 64 plen * 8).toNat) + 7) / 8) * 8 = 8 * plen := by
                  rw [hplen8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hnz : 8 * plen ≠ 0 := by omega
                  simp only [hnz, ↓reduceIte]; omega
                have halD80 : (((if (BitVec.ofNat 64 d * 80).toNat = 0 then 8
                    else (BitVec.ofNat 64 d * 80).toNat) + 7) / 8) * 8 = 80 * d := by
                  rw [hd80, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hnz : 80 * d ≠ 0 := by omega
                  simp only [hnz, ↓reduceIte]; omega
                wp_unfold
                refine ⟨BitVec.ofNat 64 plen, hldPlen2, BitVec.ofNat 64 plen, hldPlen2,
                  scrPtr, hldS0, BitVec.ofNat 64 scrCap, hldC0, ?_⟩
                rw [hdSub]
                obtain ⟨_, _, _, hu2⟩ := qqbarCtxPtrs_unpack hctx2
                refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
                refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit,
                  by framecalc using hu2, fun pbuf m3 hpbufRes => ?_⟩
                dsimp only; rw [halPlen8] at hpbufRes
                have hPbU : ∃ u1 : Nat, u1 ≤ scrCap ∧
                  (pbuf ≠ 0#64 → u1 = 8 * plen ∧ pbuf = scrPtr) ∧
                    (ArbCtxPtrs arbPtr poolPtr st2 (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆
                     region scrPtr u1 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                     cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                     FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
                     WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 +
                       8 * P.length)) ⋆
                     WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ FmpqPolyAt st2 pPtr P ⋆
                       R) m3 := by
                  rcases hpbufRes with ⟨h0, hm3⟩ | ⟨hEq, _, hle, hm3⟩
                  · refine ⟨0, Nat.zero_le _, fun h => absurd h0 h, ?_⟩
                    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
                      region_zero]
                    have hA := acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit
                      (by unfold AcbCtxPtrs; framecalc using hm3 :
                        (AcbCtxPtrs arbPtr poolPtr st2 scrPtr scrCap ⋆ _) m3)
                    framecalc using hA
                  · refine ⟨8 * plen, hle, fun _ => ⟨rfl, hEq⟩, ?_⟩
                    have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
                    have hA := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2
                      (by unfold AcbCtxPtrs; framecalc using hm3 :
                        (AcbCtxPtrs arbPtr poolPtr st2 (scrPtr +
                          BitVec.ofNat 64 (8 * plen)) (scrCap - 8 * plen) ⋆ _) m3)
                    rw [← hEq]; framecalc using hA
                obtain ⟨u1, hu1Le, hPbT, hm3⟩ := hPbU
                obtain ⟨h1_3, h2_3, h3_3, hAcb3⟩ := arbCtxPtrs_to_acbCtx
                  (by framecalc using hm3 :
                    (ArbCtxPtrs arbPtr poolPtr st2 (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆
                     (region scrPtr u1 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                      FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
                      WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 +
                        8 * P.length)) ⋆
                      WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ FmpqPolyAt st2 pPtr P ⋆
                        R)) m3)
                unfold AcbCtxPtrs at hAcb3
                wp_unfold
                refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
                refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 u1, scrCap - u1, _, h1_3, h2_3, h3_3,
                  by framecalc using hAcb3, fun boxes m4 hboxRes => ?_⟩
                dsimp only; rw [halD80] at hboxRes
                have hBxU : ∃ u2 : Nat, u1 + u2 ≤ scrCap ∧
                    (boxes ≠ 0#64 → u2 = 80 * d ∧ boxes = scrPtr + BitVec.ofNat 64 u1) ∧
                    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1
                      (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆
                     region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
                     MemDom ar.retired ⋆
                     WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 +
                       8 * P.length)) ⋆
                     WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ FmpqPolyAt st2 pPtr P ⋆
                       R) m4 := by
                  rcases hboxRes with ⟨h0, hm4⟩ | ⟨hEq, _, hle, hm4⟩
                  · refine ⟨0, by omega, fun h => absurd h0 h, ?_⟩
                    simp only [Nat.add_zero, region_zero]
                    have hctx := qqbarCtxPtrs_pack h1_3 h2_3 h3_3 (by framecalc using hm4 :
                      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                        cell64 polyPtr poolPtr ⋆
                       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                       cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 u1) ⋆
                       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - u1)) ⋆
                         BiPool.At poolPtr st2 ⋆
                       FlintArenaAt arenaPtr ar1 ⋆
                         region (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ _) m4)
                    framecalc using hctx
                  · refine ⟨80 * d, by omega, fun _ => ⟨rfl, hEq⟩, ?_⟩
                    have hsub :=
                      arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit (by omega : u1 + 80 * d ≤ scrCap)
                    have hadd : scrPtr + BitVec.ofNat 64 u1 + BitVec.ofNat 64 (80 * d) =
                        scrPtr + BitVec.ofNat 64 (u1 + 80 * d) := by
                          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                    rw [hadd, show scrCap - u1 - 80 * d = scrCap - (u1 + 80 * d) by omega] at hm4
                    have hctx :=
                      qqbarCtxPtrs_pack hsub.1 hsub.2.1 hsub.2.2 (by framecalc using hm4 :
                      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                        cell64 polyPtr poolPtr ⋆
                       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                       cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (u1 + 80 * d)) ⋆
                       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (u1 + 80 * d))) ⋆
                         BiPool.At poolPtr st2 ⋆
                       FlintArenaAt arenaPtr ar1 ⋆
                       region (scrPtr + BitVec.ofNat 64 (u1 + 80 * d)) (scrCap - (u1 + 80 * d)) ⋆
                         _) m4)
                    rw [← hEq]; framecalc using hctx
                obtain ⟨u2, hu12Le, hBxT, hm4⟩ := hBxU
                -- Join `J2(0)`: restore scratch + release arena + return `QQBAR_ERR_COUNT`
                refine wp_join0 (fun mF =>
                  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1
                    (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆
                   region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
                   MemDom ar.retired ⋆
                   WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
                   WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ FmpqPolyAt st2 pPtr P ⋆
                     R) mF) ?_ ?_
                · intro _ mF hmF
                  have hM := region_merge_step (a := u1) (b := u2) (by omega)
                    (by
                      framecalc using hmF : (region scrPtr u1 ⋆
                      region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆ _) mF)
                  have hArb := qqbarCtxPtrs_to_arbCtx (by framecalc using hM :
                    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1
                      (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆ _) mF)
                  obtain ⟨hs1, hs2, hmR1⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
                    (by framecalc using hArb :
                      (ArbCtxPtrs arbPtr poolPtr st2 (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap -
                        (u1 + u2)) ⋆
                       region scrPtr (u1 + u2) ⋆ _) mF)
                  wp_unfold; refine ⟨hs1, hs2, ?_⟩
                  generalize storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
                    (BitVec.ofNat 64 scrCap) = mR1 at hmR1 ⊢
                  have hctxR1 := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR1 :
                    (ArbCtxPtrs arbPtr poolPtr st2 scrPtr scrCap ⋆ _) mR1)
                  have hDead := withDom_toMemDom (by framecalc using hctxR1 :
                    (WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 +
                      8 * P.length)) ⋆ _) mR1)
                  obtain ⟨hsRel, hmRel⟩ := qa_qqbarCtx_release_frame har1 hExtAr1 hCons1
                    (by framecalc using hDead :
                      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1 scrPtr scrCap ⋆
                       MemDom (inRange pSf (24 + 8 * P.length)) ⋆ MemDom ar.retired ⋆
                       (WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ FmpqPolyAt st2 pPtr P ⋆
                         R)) mR1)
                  refine ⟨hsRel, ?_⟩
                  have hAny := sep_mono (P := WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots)
                    (P' := WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots)
                    (fun _ ⟨h1, h2⟩ => ⟨qqbarHdrSlotsAt_to_anySlots h1, h2⟩)
                    (by framecalc using hmRel : (WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ _)
                      (storeMem mR1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
                  exact (hQ qqbarErrCount st2 ar dRoots _ hwf2 hExt02 har
                    (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRoots)).2 rfl
                    (by framecalc using hAny)
                · intro _ hJ2
                  fbranch hpb0 hpbNz
                  · exact hJ2 m4 hm4
                  · fbranch hbx0 hbxNz
                    · exact hJ2 m4 hm4
                    · obtain ⟨rfl, hpbufEq⟩ := hPbT hpbNz
                      obtain ⟨rfl, hboxEq⟩ := hBxT hbxNz
                      obtain ⟨wsPb0, hwsPbLen, hmPb⟩ :=
                        qa_region_to_array64_sep plen pbuf (by omega)
                        (by rw [hpbufEq]; framecalc using hm4 : (region pbuf (8 * plen) ⋆ _) m4)
                      have hBoxSl := region_to_acbSlotsAt d boxes (by omega)
                        (by rw [hboxEq]; framecalc using hmPb : (region boxes (80 * d) ⋆ _) m4)
                      -- Copy loop `J4(1)`: `pbuf[0..plen) := p_sf->coeffs[0..plen)`
                      exact qa_copy_and_real_cert_wp hAllocZp hRealCert hAberth hCertReal
                        hAcbSet hQqbarInit hFitLen hSimplify hCmpOrd hSwap hcap58 hscrPos
                        hscrFit hu12Le hpbufEq hboxEq hrootsNe0 hPne hd1 hdegCap hdCap
                        hcapLt hPlenLt hPsfNorm hPsfNe hPsfLeP rfl rfl hplenBv hdBv
                        hEquivPsf hwsPbLen hwf2 hExt02 har har1 hExtAr1 hCons1
                        (by framecalc using hBoxSl) hQ
            · rintro rfl hm2
              obtain ⟨har2Eq, hd2Eq, ha2Eq⟩ := hNo2 (Nat.le_refl _)
              rw [har2Eq, hd2Eq, ha2Eq] at hm2
              have hctx2 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit
                (by unfold FlintPolyCtxPtrs at hm2
                    framecalc using hm2 :
                      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                        cell64 polyPtr poolPtr ⋆
                       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                         cell64 (arbPtr + 8#64) scrPtr ⋆
                       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st2 ⋆
                       FlintArenaAt arenaPtr ar1 ⋆ region scrPtr scrCap ⋆ _) m2)
              have hDead := withDom_toMemDom (by framecalc using hctx2 :
                (WithDom (FmpzPolySlotCap pSf P.length) (inRange pSf (24 + 8 * P.length)) ⋆ _) m2)
              fbranch hsqZ hsqNz
              · exact hJ0 m2 ⟨st2, ar1, inRange pSf (24 + 8 * P.length), hwf2, hExt02, har1,
                  hExtAr1, hCons1, by framecalc using hDead⟩
              · exact absurd rfl hsqNz

end

end LeanQbe.T.Examples.Flint.Proofs
