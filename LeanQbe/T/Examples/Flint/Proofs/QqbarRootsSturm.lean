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
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmBody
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
# FrameCalc WP Proof for `qqbar_roots_fmpq_poly_real_cert` (Fn 12) (`Proofs/QqbarRootsSturm.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 12: `qqbar_roots_fmpq_poly_real_cert` (`qqbarRootsFmpqPolyRealCertFullSpec`)

Proves full optional-NULL (`roots_out` / `ivals_out`) safety, full `RealRootCert` mathematical
soundness (strictly ascending disjoint IVT intervals + certified `QqbarIsoAt` unique real roots
exhausting all real roots of `P`), and complete arena/scratch frame reclamation.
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
open LeanQbe.T.Examples.Flint.Spec.QqbarRootsDeps
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section



private def rcLinearOptOutExpr {rs : List Ty}
    (ctxPtr rootsPtr ivalsPtr rw : BitVec 64)
    (J2 : Cont [i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[]]) (fun _Js_1 => Blocks.cons (fun _p_33 =>
    Expr.group (sig := [[i64]]) (fun _Js_2 => Blocks.cons (fun p =>
    Expr.jump J2 (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var rootsPtr, Arg.imm 0, ()) } fun p_34 =>
    Expr.jnz (Arg.var p_34.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 104,
      ()) } fun p_35 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p_35.fst,
      ()) } fun p_36 =>
    Expr.call (as := [i64]) (bs := []) "qqbar_init" (Arg.var p_36.fst, ()) fun _p_37 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 104,
      ()) } fun p_38 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p_38.fst,
      ()) } fun p_39 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_set_fmpq" (Arg.var ctxPtr,
    Arg.var p_39.fst, Arg.var rw, ()) fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ()))
    (Expr.jump Js.fst (Arg.imm 1, ()))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var ivalsPtr, Arg.imm 0, ()) } fun p_33 =>
    Expr.jnz (Arg.var p_33.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p_34 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_34.fst,
      ()) } fun p_35 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.imm 16,
      ()) } fun p_36 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_36.fst,
      ()) } fun p_37 => Expr.load i64 (Arg.var p_37.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p_35.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p_38 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_38.fst,
      ()) } fun p_39 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.imm 16,
      ()) } fun p_40 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_40.fst,
      ()) } fun p_41 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_41.fst, Arg.imm 8,
      ()) } fun p_42 => Expr.load i64 (Arg.var p_42.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_39.fst, Arg.imm 8,
      ()) } fun p_43 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_43.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p_44 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_44.fst,
      ()) } fun p_45 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 16,
      ()) } fun p_46 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_46.fst,
      ()) } fun p_47 => Expr.load i64 (Arg.var p_47.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_45.fst, Arg.imm 16,
      ()) } fun p_48 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_48.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p_49 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_49.fst,
      ()) } fun p_50 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 16,
      ()) } fun p_51 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_51.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_50.fst, Arg.imm 24,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p.fst) (Expr.jump Js.fst ())))))
    (Expr.jump Js.fst ())

private theorem rc_linear_opt_out_wp {rs : List Ty} {Γ : Env}
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hSetFmpq : Γ.Has "qqbar_set_fmpq" qqbarSetFmpqFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr rw : BitVec 64}
    {scrCap cap : Nat} {st stAdd : PoolState} {ar : ArenaState}
    {P : FmpqPoly} {rVal : Rat}
    {dRoots : BitVec 64 → Prop} {R : Mem 64 → Prop} {mAdd : Mem 64}
    {Q : Post rs} {X : XPost} {J2 : Cont [i64]}
    (hPge2 : 2 ≤ P.length) (hdegCap : P.length - 1 ≤ cap) (hcapLt : cap < 2 ^ 54)
    (hwfAdd : stAdd.Wf) (hExt0Add : st.Extends stAdd) (har : ar.Wf)
    (hCollapseR4 : ∀ {mX : Mem 64} {PX : Mem 64 → Prop},
      (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
       BigRat.Slot (rw + 48#64) ⋆ PX) mX → (region scrPtr 64 ⋆ PX) mX)
    (hAdd2 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stAdd ar
      (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆
      BigRat.AtRat stAdd rw rVal ⋆ BigRat.AtRat stAdd (rw + 16#64) 1 ⋆
      BigRat.AtRat stAdd (rw + 32#64) (rVal - 1) ⋆ BigRat.AtRat stAdd (rw + 48#64) (rVal + 1) ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
      FmpqPolyAt stAdd pPtr P ⋆ R) mAdd)
    (hJ2 : ∀ ok mF,
      (∃ (stF : PoolState) (arF : ArenaState) (dRootsF : BitVec 64 → Prop),
        (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
        arF.Wf ∧ ar.Extends arF ∧
        ar.Conserves arF (optDom rootsPtr dRoots) (optDom rootsPtr dRootsF) ∧
        (ok = 1#64 → ∃ Pr : FmpzPoly,
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
            (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆ region scrPtr 64 ⋆
           OptQqbarIsoTailAt stF rootsPtr [(Pr, (CReal.ofRat rVal, 0))] cap dRootsF ⋆
           OptQqbarIsoIntervalTailAt stF ivalsPtr [(rVal - 1, rVal + 1)] cap ⋆
           FmpqPolyAt stF pPtr P ⋆ R) mF) ∧
        (ok = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
            (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆ region scrPtr 64 ⋆
           OptQqbarAnySlotsAt rootsPtr cap dRootsF ⋆
           OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt stF pPtr P ⋆ R) mF)) → J2 (ok, ()) mF) :
    wp Γ Q X (rcLinearOptOutExpr ctxPtr rootsPtr ivalsPtr rw J2) mAdd := by
  unfold rcLinearOptOutExpr
  refine wp_join0 (fun mIv =>
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stAdd ar
      (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆
     BigRat.AtRat stAdd rw rVal ⋆ BigRat.Slot (rw + 16#64) ⋆
     BigRat.Slot (rw + 32#64) ⋆ BigRat.Slot (rw + 48#64) ⋆
     OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
     OptQqbarIsoIntervalTailAt stAdd ivalsPtr [(rVal - 1, rVal + 1)] cap ⋆
     FmpqPolyAt stAdd pPtr P ⋆ R) mIv) ?_ ?_
  · -- `J8(1)`: optional `roots_out` init + `qqbar_set_fmpq`!
    intro _ mIv hmIv
    refine wp_join_vars1 (fun ok mR =>
      ∃ (stR : PoolState) (arR : ArenaState) (dRootsR : BitVec 64 → Prop),
        (ok = 0#64 ∨ ok = 1#64) ∧ stR.Wf ∧ st.Extends stR ∧
        arR.Wf ∧ ar.Extends arR ∧
        ar.Conserves arR (optDom rootsPtr dRoots) (optDom rootsPtr dRootsR) ∧
        (ok = 1#64 → ∃ Pr : FmpzPoly,
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stR arR
            (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆ region scrPtr 64 ⋆
           OptQqbarIsoTailAt stR rootsPtr [(Pr, (CReal.ofRat rVal, 0))] cap dRootsR ⋆
           OptQqbarIsoIntervalTailAt stR ivalsPtr [(rVal - 1, rVal + 1)] cap ⋆
           FmpqPolyAt stR pPtr P ⋆ R) mR) ∧
        (ok = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stR arR
            (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆ region scrPtr 64 ⋆
           OptQqbarAnySlotsAt rootsPtr cap dRootsR ⋆
           OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt stR pPtr P ⋆ R) mR)) ?_ ?_
    · rintro _ ok mR hInv; exact hJ2 ok mR hInv
    · intro _ hJ8
      fbranch hrtNz hrtZ
      · -- `roots_out != 0`: `qqbar_init` + `qqbar_set_fmpq(ctx, &roots_out[0], rw)`!
        unfold OptQqbarHdrSlotsAt at hmIv
        simp only [show rootsPtr ≠ 0#64 from hrtNz, ↓reduceIte] at hmIv
        obtain ⟨dH0, dTail0, hdRt0, hmSp⟩ := rc_qqbarHdrSlotsAt_split_one (by omega)
          (by framecalc using hmIv : (WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ _) mIv)
        obtain ⟨mS, mRestS, huS, hdS, ⟨hHdr0, hdom0⟩, hRestS⟩ := sep_iff.mp
          (by framecalc using hmSp : (WithDom (QqbarHdrSlot rootsPtr) dH0 ⋆ _) mIv)
        wp_unfold; rw [show rootsPtr + (0 : BitVec 64) * 104 = rootsPtr from by simp]
        refine wp_call_spec hQqbarInit ?_; dsimp only [vals, Arg.val]
        refine ⟨_, sep_iff.mpr ⟨mS, mRestS, huS, hdS, hHdr0, hRestS⟩, fun mIn hmIn => ?_⟩
        -- Convert `QqbarEmptySlot rootsPtr` -> `WithDom (QqbarSlot rootsPtr) dH0`
        have hSlot0 := sep_mono (P := QqbarEmptySlot rootsPtr)
          (P' := WithDom (QqbarSlot rootsPtr) dH0)
          (fun mE hE => ⟨by
            unfold QqbarEmptySlot at hE
            obtain ⟨mP, mA, huPA, hdPA, ⟨c0', hcP⟩, hAcb⟩ := sep_iff.mp hE
            exact sep_iff.mpr ⟨mP, mA, huPA, hdPA,
              ⟨0, 0, [], rfl, c0', Nat.zero_le _, by decide, by
                simp only [array64]; framecalc using hcP⟩, hAcb⟩,
            fun k0 => by
              obtain ⟨ma, mb, hua, _, ⟨w0, w1, w2, hH⟩, hAcb0⟩ := sep_iff.mp hHdr0
              have hHr0 : region rootsPtr 24 ma := by
                have ha : array64 rootsPtr [w0, w1, w2] ma := by
                  simp only [array64]
                  rw [show rootsPtr + 8 + 8 = rootsPtr + 16#64 from by rw [BitVec.add_assoc]; rfl]
                  framecalc using hH
                simpa using array64_to_region (by simp) ha
              have hAr0 : region (rootsPtr + 24#64) 80 mb := q_acbSlot_to_region80 hAcb0
              unfold QqbarEmptySlot at hE
              obtain ⟨mP, mA, huPA, _, ⟨c0', hcP⟩, hAcb1⟩ := sep_iff.mp hE
              have hHr1 : region rootsPtr 24 mP := by
                have ha : array64 rootsPtr [c0', 0#64, 0#64] mP := by
                  simp only [array64]
                  rw [show rootsPtr + 8 + 8 = rootsPtr + 16#64 from by rw [BitVec.add_assoc]; rfl]
                  framecalc using hcP
                simpa using array64_to_region (by simp) ha
              have hAr1 : region (rootsPtr + 24#64) 80 mA := q_acbSlot_to_region80 hAcb1
              rw [← hdom0 k0, ← hua, ← huPA, union_eq, union_eq, mem_union_iff, mem_union_iff,
                region_to_memDom (by decide) hHr0 k0, region_to_memDom (by decide) hHr1 k0,
                region_to_memDom (by decide) hAr0 k0, region_to_memDom (by decide) hAr1 k0]⟩) hmIn
        wp_unfold; rw [show rootsPtr + (0 : BitVec 64) * 104 = rootsPtr from by simp]
        refine wp_call_spec hSetFmpq ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr,
          scrPtr + BitVec.ofNat 64 64, scrCap - 64, stAdd, ar,
          rVal, dH0, _, hwfAdd, har, by framecalc using hSlot0,
          fun rcSf stSf arSf dH0' mSf hrcSf hwfSf hExtAddSf harSf hExtArSf hConsSf => ⟨?_, ?_⟩⟩
        · rintro rfl Pr hmSf
          have hExt0Sf := PoolState.Extends.trans hExt0Add hExtAddSf
          have hSfa :=
            sep_mono (P' := OptQqbarIsoIntervalTailAt stSf ivalsPtr [(rVal - 1, rVal + 1)] cap)
            (fun _ h => OptQqbarIsoIntervalTailAt.mono hExtAddSf h)
            (by
              framecalc using hmSf : (OptQqbarIsoIntervalTailAt stAdd ivalsPtr [(rVal - 1,
              rVal + 1)] cap ⋆ _) mSf)
          have hSfb := sep_mono (P' := FmpqPolyAt stSf pPtr P)
            (fun _ h => FmpqPolyAt.mono hExtAddSf h)
            (by framecalc using hSfa : (FmpqPolyAt stAdd pPtr P ⋆ _) mSf)
          have hrw0S := sep_mono (P := BigRat.AtRat stSf rw rVal) (P' := BigRat.Slot rw)
            (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hSfb : (BigRat.AtRat stSf rw rVal ⋆ _) mSf)
          have hReg64 := hCollapseR4 (mX := mSf) (by framecalc using hrw0S)
          have hRtPack := rc_withDom_sep_pack (by framecalc using hReg64 :
            (WithDom (QqbarIsoAt stSf rootsPtr Pr (CReal.ofRat rVal, 0)) dH0' ⋆
             WithDom (QqbarHdrSlotsAt (rootsPtr + 104#64) (cap - 1)) dTail0 ⋆ _) mSf)
          have hOptTail := sep_mono (P := WithDom _ (fun k0 => dH0' k0 ∨ dTail0 k0))
            (P' := OptQqbarIsoTailAt stSf rootsPtr [(Pr, (CReal.ofRat rVal, 0))] cap
              (fun k0 => dH0' k0 ∨ dTail0 k0))
            (fun _ ⟨h1, h2⟩ => by
              unfold OptQqbarIsoTailAt; simp only [show rootsPtr ≠ 0#64 from hrtNz, ↓reduceIte]
              exact ⟨by simp only [QqbarIsoArrayAt, List.length_singleton,
                Nat.mul_one]; framecalc using h1, h2⟩) hRtPack
          have hConsFinal : ar.Conserves arSf (optDom rootsPtr dRoots)
              (optDom rootsPtr (fun k0 => dH0' k0 ∨ dTail0 k0)) := by
            intro k0; unfold optDom
            have h1 := hConsSf k0; have h2 := hdRt0 k0; grind
          exact hJ8 1#64 mSf ⟨stSf, arSf, fun k0 => dH0' k0 ∨ dTail0 k0,
            Or.inr rfl, hwfSf, hExt0Sf, harSf, hExtArSf, hConsFinal,
            fun _ => ⟨Pr, by framecalc using hOptTail⟩, fun h => absurd h (by decide)⟩
        · rintro rfl hmSf
          have hExt0Sf := PoolState.Extends.trans hExt0Add hExtAddSf
          have hSfb := sep_mono (P' := FmpqPolyAt stSf pPtr P)
            (fun _ h => FmpqPolyAt.mono hExtAddSf h)
            (by framecalc using hmSf : (FmpqPolyAt stAdd pPtr P ⋆ _) mSf)
          have hrw0S := sep_mono (P := BigRat.AtRat stSf rw rVal) (P' := BigRat.Slot rw)
            (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hSfb : (BigRat.AtRat stSf rw rVal ⋆ _) mSf)
          have hReg64 := hCollapseR4 (mX := mSf) (by framecalc using hrw0S)
          have hIvSl := rc_optIvTail_to_slots (by simp; omega)
            (by
              framecalc using hReg64 : (OptQqbarIsoIntervalTailAt stAdd ivalsPtr [(rVal - 1,
              rVal + 1)] cap ⋆ _) mSf)
          have hAnyPack := rc_withDom_sep_pack (by framecalc using hIvSl :
            (WithDom (QqbarSlot rootsPtr) dH0' ⋆
             WithDom (QqbarHdrSlotsAt (rootsPtr + 104#64) (cap - 1)) dTail0 ⋆ _) mSf)
          have hOptAny := sep_mono (P := WithDom _ (fun k0 => dH0' k0 ∨ dTail0 k0))
            (P' := OptQqbarAnySlotsAt rootsPtr cap (fun k0 => dH0' k0 ∨ dTail0 k0))
            (fun _ ⟨h1, h2⟩ => by
              unfold OptQqbarAnySlotsAt; simp only [show rootsPtr ≠ 0#64 from hrtNz, ↓reduceIte]
              refine ⟨?_, h2⟩
              obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp h1
              rw [show cap = (cap - 1) + 1 by omega]
              exact sep_iff.mpr ⟨ma, mb, hu1, hd1, Or.inl ha,
                qqbarHdrSlotsAt_to_anySlots hb⟩) hAnyPack
          have hConsFinal : ar.Conserves arSf (optDom rootsPtr dRoots)
              (optDom rootsPtr (fun k0 => dH0' k0 ∨ dTail0 k0)) := by
            intro k0; unfold optDom
            have h1 := hConsSf k0; have h2 := hdRt0 k0; grind
          exact hJ8 0#64 mSf ⟨stSf, arSf, fun k0 => dH0' k0 ∨ dTail0 k0,
            Or.inl rfl, hwfSf, hExt0Sf, harSf, hExtArSf, hConsFinal,
            fun h => absurd h (by decide), fun _ => by framecalc using hOptAny⟩
      · -- `roots_out == 0`: `ok = 1`, pure witness `[c0, c1]`!
        have hrw0S := sep_mono (P := BigRat.AtRat stAdd rw rVal) (P' := BigRat.Slot rw)
          (fun _ h => q_bigRatAtRat_to_slot h)
          (by framecalc using hmIv : (BigRat.AtRat stAdd rw rVal ⋆ _) mIv)
        have hReg64 := hCollapseR4 (mX := mIv) (by framecalc using hrw0S)
        unfold OptQqbarHdrSlotsAt at hReg64
        simp only [show rootsPtr = 0#64 from hrtZ, ↓reduceIte] at hReg64
        exact hJ8 1#64 mIv ⟨stAdd, ar, dRoots, Or.inr rfl, hwfAdd, hExt0Add,
          har, ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar _,
          fun _ => ⟨[], by
            unfold OptQqbarIsoTailAt; simp only [show rootsPtr = 0#64 from hrtZ, ↓reduceIte]
            framecalc using hReg64⟩,
          fun h => absurd h (by decide)⟩
  · -- Body of `if (ivals_out != 0)` copying `rw[2..3]` -> `ivals_out[0]`
    intro _ hJ4
    have hrw1S := sep_mono (P := BigRat.AtRat stAdd (rw + 16#64) 1) (P' := BigRat.Slot (rw + 16#64))
      (fun _ h => q_bigRatAtRat_to_slot h)
      (by framecalc using hAdd2 : (BigRat.AtRat stAdd (rw + 16#64) 1 ⋆ _) mAdd)
    fbranch hivNz hivZ
    · unfold OptQqbarIsoIntervalSlotsAt at hrw1S
      simp only [show ivalsPtr ≠ 0#64 from hivNz, ↓reduceIte] at hrw1S
      rw [show cap = (cap - 1) + 1 by omega] at hrw1S
      unfold QqbarIsoIntervalSlotsAt at hrw1S
      obtain ⟨hnLo, hdLo, hlLn, hsL1, hlLd, hsL2, hmC1⟩ := rc_copy_bigRat_slot
        (by
          framecalc using hrw1S : (BigRat.Slot ivalsPtr ⋆
          BigRat.AtRat stAdd (rw + 32#64) (rVal - 1) ⋆ _) mAdd)
      wp_unfold
      rw [show ivalsPtr + (0 : BitVec 64) * 32 = ivalsPtr from by simp,
          show (2 : BitVec 64) * 16 = 32#64 from by decide,
          show (3 : BitVec 64) * 16 = 48#64 from by decide]
      refine ⟨hnLo, hlLn, hsL1, hdLo, hlLd, hsL2, ?_⟩
      generalize storeMem (storeMem mAdd i64 ivalsPtr hnLo) i64 (ivalsPtr + 8#64) hdLo =
        mIv1 at hmC1 ⊢
      obtain ⟨hnHi, hdHi, hlHn, hsH1, hlHd, hsH2, hmC2⟩ := rc_copy_bigRat_slot
        (by
          framecalc using hmC1 : (BigRat.Slot (ivalsPtr + 16#64) ⋆
          BigRat.AtRat stAdd (rw + 48#64) (rVal + 1) ⋆ _) mIv1)
      rw [show ivalsPtr + 16#64 + 8#64 = ivalsPtr + 24#64 from by
        rw [BitVec.add_assoc]; rfl] at hsH2 hmC2
      refine ⟨hnHi, hlHn, hsH1, hdHi, hlHd, hsH2, ?_⟩
      generalize storeMem (storeMem mIv1 i64 (ivalsPtr + 16#64) hnHi) i64 (ivalsPtr + 24#64) hdHi =
        mIv2 at hmC2 ⊢
      have hr2S :=
        sep_mono (P := BigRat.AtRat stAdd (rw + 32#64) (rVal - 1)) (P' := BigRat.Slot (rw + 32#64))
        (fun _ h => q_bigRatAtRat_to_slot h)
        (by framecalc using hmC2 : (BigRat.AtRat stAdd (rw + 32#64) (rVal - 1) ⋆ _) mIv2)
      have hr3S :=
        sep_mono (P := BigRat.AtRat stAdd (rw + 48#64) (rVal + 1)) (P' := BigRat.Slot (rw + 48#64))
        (fun _ h => q_bigRatAtRat_to_slot h)
        (by framecalc using hr2S : (BigRat.AtRat stAdd (rw + 48#64) (rVal + 1) ⋆ _) mIv2)
      exact hJ4 mIv2 (by
        unfold OptQqbarIsoIntervalTailAt; simp only [show ivalsPtr ≠ 0#64 from hivNz, ↓reduceIte]
        simp only [QqbarIsoIntervalArrayAt, QqbarIsoIntervalAt, List.length_singleton, Nat.mul_one]
        rw [show cap - 1 + 1 = cap by omega] at hr3S
        framecalc using hr3S)
    · have hr2S :=
        sep_mono (P := BigRat.AtRat stAdd (rw + 32#64) (rVal - 1)) (P' := BigRat.Slot (rw + 32#64))
        (fun _ h => q_bigRatAtRat_to_slot h)
        (by framecalc using hrw1S : (BigRat.AtRat stAdd (rw + 32#64) (rVal - 1) ⋆ _) mAdd)
      have hr3S :=
        sep_mono (P := BigRat.AtRat stAdd (rw + 48#64) (rVal + 1)) (P' := BigRat.Slot (rw + 48#64))
        (fun _ h => q_bigRatAtRat_to_slot h)
        (by framecalc using hr2S : (BigRat.AtRat stAdd (rw + 48#64) (rVal + 1) ⋆ _) mAdd)
      unfold OptQqbarIsoIntervalSlotsAt at hr3S
      simp only [show ivalsPtr = 0#64 from hivZ, ↓reduceIte] at hr3S
      exact hJ4 mAdd (by
        unfold OptQqbarIsoIntervalTailAt; simp only [show ivalsPtr = 0#64 from hivZ, ↓reduceIte]
        framecalc using hr3S)

private def rcLinearBranchExpr (ctxPtr arbPtr poolPtr arenaPtr rootsPtr ivalsPtr pSf
    scrPtr scrCapBv arTopBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc" (Arg.var arbPtr,
    Arg.var (4#64 * 16#64), ()) fun p => Expr.load i64 (Arg.var pSf) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 8,
      ()) } fun p_1 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_1.fst,
      ()) } fun p_2 => Expr.load i64 (Arg.var p_2.fst) fun ld =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "bi_neg" (Arg.var poolPtr, Arg.var ld,
    ()) fun p_3 => Expr.load i64 (Arg.var pSf) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 8,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_4.fst,
      ()) } fun p_5 => Expr.load i64 (Arg.var p_5.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p_6 =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p_6.fst)
    (Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 8,
      ()) } fun p_7 => Expr.store (t := i64) (Arg.var scrPtr) (Arg.var p_7.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 16,
      ()) } fun p_8 =>
    Expr.store (t := i64) (Arg.var scrCapBv) (Arg.var p_8.fst)
    (Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
    Expr.ret (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
    (Expr.jump Js.fst (Arg.imm 18446744073709551615, ()))))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_7 => Expr.jnz (Arg.var p_7.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_3.fst,
      Arg.imm 0, ()) } fun p_8 =>
    Expr.jnz (Arg.var p_8.fst)
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize" (Arg.var poolPtr,
    Arg.var p.fst, Arg.var p_3.fst, Arg.var ld, ()) fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_9.fst,
      Arg.imm 0, ()) } fun p_10 => Expr.jnz (Arg.var p_10.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_11 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_11.fst, Arg.imm 16,
      ()) } fun p_12 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_12.fst,
      ()) } fun p_13 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_14 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "br_from_i64" (Arg.var poolPtr,
    Arg.var p_13.fst, Arg.var p_14.fst, ()) fun p_15 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_15.fst, Arg.imm 0, ()) } fun p_16 =>
    Expr.jnz (Arg.var p_16.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p_17 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_17.fst, Arg.imm 16,
      ()) } fun p_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_18.fst,
      ()) } fun p_19 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_20 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_20.fst, Arg.imm 16,
      ()) } fun p_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_21.fst,
      ()) } fun p_22 =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub" (Arg.var poolPtr,
    Arg.var p_19.fst, Arg.var p.fst, Arg.var p_22.fst, ()) fun p_23 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_23.fst, Arg.imm 0, ()) } fun p_24 =>
    Expr.jnz (Arg.var p_24.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p_25 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_25.fst, Arg.imm 16,
      ()) } fun p_26 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_26.fst,
      ()) } fun p_27 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_28 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_28.fst, Arg.imm 16,
      ()) } fun p_29 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_29.fst,
      ()) } fun p_30 =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add" (Arg.var poolPtr,
    Arg.var p_27.fst, Arg.var p.fst, Arg.var p_30.fst, ()) fun p_31 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_31.fst, Arg.imm 0, ()) } fun p_32 =>
    Expr.jnz (Arg.var p_32.fst) (rcLinearOptOutExpr ctxPtr rootsPtr ivalsPtr p.fst Js.fst)
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.imm 0, ())))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.imm 0, ())))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.imm 0, ())))

private theorem rc_linear_branch_wp {Γ : Env}
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hBrFromI64 : Γ.Has "br_from_i64" brFromI64OomSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hSetFmpq : Γ.Has "qqbar_set_fmpq" qqbarSetFmpqFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr pSf
      h0 h1 : BitVec 64}
    {scrCap cap : Nat} {st st2 : PoolState} {ar ar1 : ArenaState}
    {P : FmpqPoly} {c0 c1 : Int}
    {dRoots : BitVec 64 → Prop} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hPge2 : 2 ≤ P.length) (hPne : P ≠ []) (hdegCap : P.length - 1 ≤ cap)
    (hcapLt : cap < 2 ^ 54) (hc1Pos : 0 < c1) (hc1Ne0 : c1 ≠ 0)
    (hEquivPsf : ∀ z : CComplex, evalZPolyC [c0, c1] z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    (_hd0 : BigInt.Denotes st2 h0 c0) (_hd1 : BigInt.Denotes st2 h1 c1)
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2) (har : ar.Wf) (har1 : ar1.Wf)
    (hExtAr1 : ar.clearRetired.Extends ar1)
    (hCons1 : ar.clearRetired.Conserves ar1 (fun _ => False) (inRange pSf (24 + 8 * P.length)))
    (hctx2 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1 scrPtr scrCap ⋆
      MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st2 pSf [c0, c1] P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
      FmpqPolyAt st2 pPtr P ⋆ R) m2)
    (hQ : RcRealCertPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr
      scrCap cap st ar P dRoots R Q) :
    wp Γ Q X (rcLinearBranchExpr ctxPtr arbPtr poolPtr arenaPtr rootsPtr ivalsPtr pSf
      scrPtr (BitVec.ofNat 64 scrCap) (BitVec.ofNat 64 ar.top)) m2 := by
  have hal64 : (((if (4#64 * 16#64 : BitVec 64).toNat = 0 then 8
      else (4#64 * 16#64 : BitVec 64).toNat) + 7) / 8) * 8 = 64 := by decide
  unfold rcLinearBranchExpr
  obtain ⟨_, _, _, hu2⟩ := qqbarCtxPtrs_unpack (by framecalc using hctx2 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1 scrPtr scrCap ⋆ _) m2)
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hu2,
    fun rw m3 hrwRes => ?_⟩
  dsimp only; rw [hal64] at hrwRes
  have hRwU : ∃ u1 : Nat, u1 ≤ scrCap ∧ (rw ≠ 0#64 → u1 = 64 ∧ rw = scrPtr) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1
        (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ region scrPtr u1 ⋆
       MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap st2 pSf [c0, c1] P.length) (inRange pSf (24 + 8 * P.length)) ⋆
       OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
       FmpqPolyAt st2 pPtr P ⋆ R) m3 := by
    rcases hrwRes with ⟨h0', hm3⟩ | ⟨hEq, _, hle, hm3⟩
    · refine ⟨0, Nat.zero_le _, fun h => absurd h0' h, ?_⟩
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
      have hctx := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm3 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st2 ⋆
         FlintArenaAt arenaPtr ar1 ⋆ region scrPtr scrCap ⋆ _) m3)
      framecalc using hctx
    · refine ⟨64, hle, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
      have hctx := qqbarCtxPtrs_pack hsub.1 hsub.2.1 hsub.2.2 (by framecalc using hm3 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 64) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 64)) ⋆ BiPool.At poolPtr st2 ⋆
         FlintArenaAt arenaPtr ar1 ⋆
         region (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆ _) m3)
      rw [← hEq]; framecalc using hctx
  obtain ⟨u1, hu1Le, hRwT, hm3⟩ := hRwU
  obtain ⟨cP3, hs3, tail3, _, hhs3L, _, _, hden3, hFlat3⟩ :=
    fmpzPolyAtCap_unpack (withDom_elim (by framecalc using hm3 :
      (WithDom (FmpzPolyAtCap st2 pSf [c0, c1] P.length) (inRange pSf (24 + 8 * P.length)) ⋆ _) m3))
  match hHs3M : hs3 with
  | [hh0, hh1] =>
    obtain ⟨hhd0, hhd1, _⟩ := hden3
    simp only [List.cons_append, List.nil_append] at hFlat3
    have hldCP3 : loadVal m3 i64 pSf = some cP3 := loadVal_cell64 (by framecalc using hFlat3)
    have hldH0 : loadVal m3 i64 cP3 = some hh0 := by
      have :=
        loadVal_array64 (i := 0) (by simp) (by
        framecalc using hFlat3 : (array64 cP3 (hh0 :: hh1 :: tail3) ⋆ _) m3)
      simpa using this
    have hldH1 : loadVal m3 i64 (cP3 + 8#64) = some hh1 := by
      have :=
        loadVal_array64 (i := 1) (by simp) (by
        framecalc using hFlat3 : (array64 cP3 (hh0 :: hh1 :: tail3) ⋆ _) m3)
      simpa using this
    wp_unfold
    refine ⟨cP3, hldCP3, hh0,
      by rw [show cP3 + (0 : BitVec 64) * 8 = cP3 from by simp]; exact hldH0, ?_⟩
    obtain ⟨h1_3, h2_3, h3_3, hu3⟩ := qqbarCtxPtrs_unpack (by framecalc using hm3 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1
        (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆
       (region scrPtr u1 ⋆ MemDom ar.retired ⋆
        WithDom (FmpzPolyAtCap st2 pSf [c0, c1] P.length) (inRange pSf (24 + 8 * P.length)) ⋆
        OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
        FmpqPolyAt st2 pPtr P ⋆ R)) m3)
    refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, c0, _, hwf2, hhd0, by framecalc using hu3,
      fun n0 st3 m4 hwf3 hExt23 hn0Res hm4 => ?_⟩
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    have hctx4 := qqbarCtxPtrs_pack h1_3 h2_3 h3_3 (by framecalc using hm4 :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
       cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 u1) ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - u1)) ⋆ BiPool.At poolPtr st3 ⋆
       FlintArenaAt arenaPtr ar1 ⋆
       region (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ _) m4)
    obtain ⟨cP4, hs4, tail4, _, hhs4L, _, _, hden4, hFlat4⟩ :=
      fmpzPolyAtCap_unpack (withDom_elim (by framecalc using hctx4 :
        (WithDom (FmpzPolyAtCap st2 pSf [c0, c1] P.length) (inRange pSf (24 + 8 * P.length)) ⋆
          _) m4))
    match hHs4M : hs4 with
    | [hh0', hh1'] =>
      obtain ⟨_, hhd1', _⟩ := hden4
      simp only [List.cons_append, List.nil_append] at hFlat4
      have hhhd1' : BigInt.Denotes st3 hh1' c1 := BigInt.Denotes.mono hExt23 hhd1'
      have hldCP4 : loadVal m4 i64 pSf = some cP4 := loadVal_cell64 (by framecalc using hFlat4)
      have hldH1' : loadVal m4 i64 (cP4 + 8#64) = some hh1' := by
        have := loadVal_array64 (i := 1) (by simp)
          (by framecalc using hFlat4 : (array64 cP4 (hh0' :: hh1' :: tail4) ⋆ _) m4)
        simpa using this
      have hDead1 := withDom_toMemDom (by framecalc using hctx4 :
        (WithDom (FmpzPolyAtCap st2 pSf [c0, c1] P.length) (inRange pSf (24 + 8 * P.length)) ⋆
          _) m4)
      obtain ⟨hsRelL, hmRelL⟩ := rc_qqbarCtx_release_frame har1 hExtAr1 hCons1
        (by framecalc using hDead1 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar1
            (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆
           MemDom (inRange pSf (24 + 8 * P.length)) ⋆ MemDom ar.retired ⋆
           (region scrPtr u1 ⋆ OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
            OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ FmpqPolyAt st2 pPtr P ⋆ R)) m4)
      wp_unfold; rw [show (1 : BitVec 64) * 8 = 8#64 from by decide]
      refine ⟨cP4, hldCP4, hh1', hldH1', hsRelL, ?_⟩
      generalize storeMem m4 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = m5 at hmRelL ⊢
      have hm5P := sep_mono (P' := FmpqPolyAt st3 pPtr P)
        (fun _ h => FmpqPolyAt.mono hExt23 h)
        (by framecalc using hmRelL : (FmpqPolyAt st2 pPtr P ⋆ _) m5)
      -- Join `J2(1)`: `ok` -> restore scratch + return `(ok != 0) ? 1 : ERR`!
      let rVal : Rat := (-c0 : Rat) / (c1 : Rat)
      refine wp_join_vars1 (fun ok mF =>
        ∃ (stF : PoolState) (arF : ArenaState) (dRootsF : BitVec 64 → Prop),
          (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
          arF.Wf ∧ ar.Extends arF ∧
            ar.Conserves arF (optDom rootsPtr dRoots) (optDom rootsPtr dRootsF) ∧
          (ok = 1#64 → ∃ Pr : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
              (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ region scrPtr u1 ⋆
             OptQqbarIsoTailAt stF rootsPtr [(Pr, (CReal.ofRat rVal, 0))] cap dRootsF ⋆
             OptQqbarIsoIntervalTailAt stF ivalsPtr [(rVal - 1, rVal + 1)] cap ⋆
             FmpqPolyAt stF pPtr P ⋆ R) mF) ∧
          (ok = 0#64 →
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
              (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ region scrPtr u1 ⋆
             OptQqbarAnySlotsAt rootsPtr cap dRootsF ⋆
             OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
             FmpqPolyAt stF pPtr P ⋆ R) mF)) ?_ ?_
      · rintro _ ok mF ⟨stF, arF, dRootsF, hok01, hwfF, hExt0F, harF, hExtAr0F, hCons0F, hOkF, hFlF⟩
        -- `J6(1)`: restore scratch, return `(ok != 0) ? 1 : QQBAR_ERR_COUNT`!
        rcases hok01 with rfl | rfl
        · have hmF0 := hFlF rfl
          have hArbF := qqbarCtxPtrs_to_arbCtx (by framecalc using hmF0 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF _ _ ⋆ _) mF)
          obtain ⟨hs1, hs2, hmR⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu1Le
            (by framecalc using hArbF :
              (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆
               region scrPtr u1 ⋆ _) mF)
          wp_unfold; refine ⟨hs1, hs2, ?_⟩
          generalize storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64
            (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) = mR0 at hmR ⊢
          have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
            (ArbCtxPtrs arbPtr poolPtr stF scrPtr scrCap ⋆ _) mR0)
          refine wp_join_vars1 (fun ret mRet => ret = qqbarErrCount ∧ mR0 = mRet)
            (fun _ _ _ ⟨hEq, hM⟩ => by
              subst hEq; subst hM; exact (hQ qqbarErrCount stF arF dRootsF mR0
              hwfF hExt0F harF hExtAr0F hCons0F).2 rfl (by framecalc using hctxR))
            (fun _ hJ6 => ?_)
          fbranch h0Nz h0Z
          · exact absurd rfl h0Nz
          · exact hJ6 qqbarErrCount mR0 ⟨rfl, rfl⟩
        · obtain ⟨Pr, hmF1⟩ := hOkF rfl
          have hArbF := qqbarCtxPtrs_to_arbCtx (by framecalc using hmF1 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF _ _ ⋆ _) mF)
          obtain ⟨hs1, hs2, hmR⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu1Le
            (by framecalc using hArbF :
              (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆
               region scrPtr u1 ⋆ _) mF)
          wp_unfold; refine ⟨hs1, hs2, ?_⟩
          generalize storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64
            (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) = mR0 at hmR ⊢
          have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
            (ArbCtxPtrs arbPtr poolPtr stF scrPtr scrCap ⋆ _) mR0)
          refine wp_join_vars1 (fun ret mRet => ret = 1#64 ∧ mR0 = mRet)
            (fun _ _ _ ⟨hEq, hM⟩ => by
              subst hEq; subst hM
              exact (hQ 1#64 stF arF dRootsF mR0 hwfF hExt0F harF hExtAr0F hCons0F).1
                (by decide) [(Pr, (CReal.ofRat rVal, 0))] [(rVal - 1, rVal + 1)]
                hPne rfl rfl (by rw [show (1#64).toNat = 1 from rfl]; omega)
                (linear_realRootCert hc1Pos hPge2 hEquivPsf)
                (by framecalc using hctxR))
            (fun _ hJ6 => ?_)
          fbranch h1Nz h1Z
          · exact hJ6 1#64 mR0 ⟨rfl, rfl⟩
          · exact absurd h1Z (by decide)
      · -- Body of `if (rw != 0 && n0 != BI_OOM && br_normalize && br_from_i64 && br_sub && br_add)`
        intro J2 hJ2
        have hFailRw0 : ∀ {stX : PoolState} {mX : Mem 64}, stX.Wf → st.Extends stX →
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar
              (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ region scrPtr u1 ⋆
             OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
             FmpqPolyAt stX pPtr P ⋆ R) mX →
            J2 (0#64, ()) mX := fun {stX mX} hwfX hExtX hmX => by
          have hAny :=
            rc_optHdrSlots_to_anySlots (by
            framecalc using hmX : (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ _) mX)
          exact hJ2 0#64 mX ⟨stX, ar, dRoots, Or.inl rfl, hwfX, hExtX, har,
            ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar _,
            fun h => absurd h (by decide), fun _ => by framecalc using hAny⟩
        have h16_1 : BitVec.signExtend 64 (1 : BitVec 32) * 16 = 16#64 := by decide
        have h16_2 : BitVec.signExtend 64 (2 : BitVec 32) * 16 = 32#64 := by decide
        have h16_3 : BitVec.signExtend 64 (3 : BitVec 32) * 16 = 48#64 := by decide
        fbranch hrwNz hrwZ
        · fbranch hn0Ok hn0Oom
          · obtain ⟨rfl, hrwEq⟩ := hRwT hrwNz
            rcases hn0Res with hoom | hn0Den
            · exact absurd hoom hn0Ok
            · have hR4 :=
                rc_region64_to_bigRatSlots4 (by
                rw [hrwEq]; framecalc using hm5P : (region rw 64 ⋆ _) m5)
              have hCollapseR4 : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
                  (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
                   BigRat.Slot (rw + 48#64) ⋆ PX) mX → (region scrPtr 64 ⋆ PX) mX :=
                     fun {PX mX} h => by
                have hr := rc_bigRatSlots4_to_region64 (by framecalc using h :
                  (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
                   BigRat.Slot (rw + 48#64) ⋆ _) mX)
                rw [hrwEq] at hr; exact hr
              -- `br_normalize(pool, rw, n0, c1)`
              obtain ⟨hc1, hc2, hc3, hu5⟩ := qqbarCtxPtrs_unpack (by framecalc using hR4 :
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar _ _ ⋆ _) m5)
              refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
              refine ⟨st3, -c0, c1, _, hwf3, hn0Den, hhhd1', by framecalc using hu5,
                fun rcN stN mN _ hwfN hExt3N => ⟨?_, ?_⟩⟩
              · rintro rfl hzd hmN
                have hExt0N := PoolState.Extends.trans hExt03 hExt3N
                have hctxN := qqbarCtxPtrs_pack hc1 hc2 hc3 (by framecalc using hmN :
                  (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                   cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                   cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 64) ⋆
                   cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 64)) ⋆ BiPool.At poolPtr stN ⋆
                   FlintArenaAt arenaPtr ar ⋆
                   region (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆ _) mN)
                have hmN1 := sep_mono (P' := FmpqPolyAt stN pPtr P)
                  (fun _ h => FmpqPolyAt.mono hExt3N h)
                  (by framecalc using hctxN : (FmpqPolyAt st3 pPtr P ⋆ _) mN)
                have hAtRat0 := sep_mono (P := BigRat.At stN rw (BigRat.mkNorm (-c0) c1 hzd))
                  (P' := BigRat.AtRat stN rw rVal)
                  (fun _ h => by
                    have hr : (BigRat.mkNorm (-c0) c1 hzd).toRat = rVal := by
                      dsimp only [rVal]; rw [rc_mkNorm_val hzd]; grind
                    unfold BigRat.AtRat; rw [← hr, BigRat.ofRat_toRat]; exact h)
                  (by framecalc using hmN1 : (BigRat.At stN rw (BigRat.mkNorm (-c0) c1 hzd) ⋆ _) mN)
                fbranch hbnNz hbnZ
                · -- `br_from_i64(pool, rw + 1, 1)`
                  obtain ⟨_, _, _, huN⟩ := qqbarCtxPtrs_unpack (by framecalc using hAtRat0 :
                    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stN ar _ _ ⋆ _) mN)
                  wp_unfold; rw [h16_1]
                  refine wp_call_spec hBrFromI64 ?_; dsimp only [vals, Arg.val]
                  refine ⟨stN, _, hwfN, by
                    framecalc using huN, fun rc1 st1' m1' _ hwf1' hExtN1 => ⟨?_, ?_⟩⟩
                  · rintro rfl hm1'
                    have hExt01' := PoolState.Extends.trans hExt0N hExtN1
                    have hctx1' :=
                      qqbarCtxPtrs_pack (m := m1') hc1 hc2 hc3 (by framecalc using hm1')
                    have h1'a :=
                      sep_mono (P' := BigRat.AtRat st1' rw rVal) (fun _ h =>
                      BigRat.At.mono hExtN1 h)
                      (by framecalc using hctx1' : (BigRat.AtRat stN rw rVal ⋆ _) m1')
                    have h1'b :=
                      sep_mono (P' := FmpqPolyAt st1' pPtr P) (fun _ h => FmpqPolyAt.mono hExtN1 h)
                      (by framecalc using h1'a : (FmpqPolyAt stN pPtr P ⋆ _) m1')
                    fbranch hf1Nz hf1Z
                    · -- `br_sub(pool, rw + 2, rw, rw + 1)`
                      wp_unfold; rw [h16_2, h16_1]
                      refine rc_br_bin_disj_call hBrSub (ctxPtr := ctxPtr) (polyPtr := polyPtr)
                        (arbPtr := arbPtr) (arenaPtr := arenaPtr) (ar := ar)
                        (scrPtr := scrPtr + 64#64) (scrCap := scrCap - 64) (qa := rVal) (qb := 1)
                        (R := BigRat.Slot (rw + 48#64) ⋆ OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
                          OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ FmpqPolyAt st1' pPtr P ⋆
                            R) hwf1'
                        (by
                          rw [show (IntCast.intCast (BitVec.signExtend 64 (1 : BitVec 32)).toInt :
                            Rat) = 1 from by decide] at h1'b
                          framecalc using h1'b)
                        (fun rcSub stSub mSub _ hwfSub hExt1Sub => ⟨?_, ?_⟩)
                      · rintro rfl hmSub
                        have hExt0Sub := PoolState.Extends.trans hExt01' hExt1Sub
                        have hSub1 := sep_mono (P' := FmpqPolyAt stSub pPtr P)
                          (fun _ h => FmpqPolyAt.mono hExt1Sub h)
                          (by framecalc using hmSub : (FmpqPolyAt st1' pPtr P ⋆ _) mSub)
                        fbranch hsubNz hsubZ
                        · -- `br_add(pool, rw + 3, rw, rw + 1)`
                          wp_unfold; rw [h16_3, h16_1]
                          refine rc_br_bin_disj_call hBrAdd (ctxPtr := ctxPtr) (polyPtr := polyPtr)
                            (arbPtr := arbPtr) (arenaPtr := arenaPtr) (ar := ar)
                            (scrPtr := scrPtr + 64#64) (scrCap := scrCap - 64) (qa := rVal) (qb :=
                              1)
                            (R := BigRat.AtRat stSub (rw + 32#64) (rVal - 1) ⋆
                              OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
                              OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ FmpqPolyAt stSub pPtr P ⋆ R)
                            hwfSub (by framecalc using hSub1)
                            (fun rcAdd stAdd mAdd _ hwfAdd hExtSubAdd => ⟨?_, ?_⟩)
                          · rintro rfl hmAdd
                            have hExt0Add := PoolState.Extends.trans hExt0Sub hExtSubAdd
                            have hAdd1 :=
                              sep_mono (P' := BigRat.AtRat stAdd (rw + 32#64) (rVal - 1))
                              (fun _ h => BigRat.At.mono hExtSubAdd h)
                              (by
                                framecalc using hmAdd : (BigRat.AtRat stSub (rw + 32#64) (rVal -
                                1) ⋆ _) mAdd)
                            have hAdd2 := sep_mono (P' := FmpqPolyAt stAdd pPtr P)
                              (fun _ h => FmpqPolyAt.mono hExtSubAdd h)
                              (by framecalc using hAdd1 : (FmpqPolyAt stSub pPtr P ⋆ _) mAdd)
                            fbranch haddNz haddZ
                            · exact rc_linear_opt_out_wp hQqbarInit hSetFmpq hPge2 hdegCap hcapLt
                                hwfAdd hExt0Add har hCollapseR4 (by framecalc using hAdd2) hJ2
                            · exact absurd haddZ (by decide)
                          · rintro rfl hmAdd
                            have hExt0Add := PoolState.Extends.trans hExt0Sub hExtSubAdd
                            have hAdd2 := sep_mono (P' := FmpqPolyAt stAdd pPtr P)
                              (fun _ h => FmpqPolyAt.mono hExtSubAdd h)
                              (by framecalc using hmAdd : (FmpqPolyAt stSub pPtr P ⋆ _) mAdd)
                            have hr0S :=
                              sep_mono (P := BigRat.AtRat stAdd rw rVal) (P' :=
                              BigRat.Slot rw) (fun _ h => q_bigRatAtRat_to_slot h) (by
                              framecalc using hAdd2 : (BigRat.AtRat stAdd rw rVal ⋆ _) mAdd)
                            have hr1S :=
                              sep_mono (P := BigRat.AtRat stAdd (rw + 16#64) 1) (P' :=
                              BigRat.Slot (rw + 16#64)) (fun _ h => q_bigRatAtRat_to_slot h) (by
                              framecalc using hr0S : (BigRat.AtRat stAdd (rw + 16#64) 1 ⋆ _) mAdd)
                            have hr2S :=
                              sep_mono (P := BigRat.AtRat stSub (rw + 32#64) (rVal - 1)) (P' :=
                              BigRat.Slot (rw + 32#64)) (fun _ h => q_bigRatAtRat_to_slot h) (by
                              framecalc using hr1S : (BigRat.AtRat stSub (rw + 32#64) (rVal - 1) ⋆
                              _) mAdd)
                            have hReg := hCollapseR4 (mX := mAdd) (by framecalc using hr2S)
                            fbranch haddNz haddZ
                            · exact absurd rfl haddNz
                            · exact hFailRw0 hwfAdd hExt0Add (by framecalc using hReg)
                        · exact absurd hsubZ (by decide)
                      · rintro rfl hmSub
                        have hExt0Sub := PoolState.Extends.trans hExt01' hExt1Sub
                        have hSub1 :=
                          sep_mono (P' := FmpqPolyAt stSub pPtr P) (fun _ h =>
                          FmpqPolyAt.mono hExt1Sub h) (by
                          framecalc using hmSub : (FmpqPolyAt st1' pPtr P ⋆ _) mSub)
                        have hr0S :=
                          sep_mono (P := BigRat.AtRat stSub rw rVal) (P' :=
                          BigRat.Slot rw) (fun _ h => q_bigRatAtRat_to_slot h) (by
                          framecalc using hSub1 : (BigRat.AtRat stSub rw rVal ⋆ _) mSub)
                        have hr1S :=
                          sep_mono (P := BigRat.AtRat stSub (rw + 16#64) 1) (P' :=
                          BigRat.Slot (rw + 16#64)) (fun _ h => q_bigRatAtRat_to_slot h) (by
                          framecalc using hr0S : (BigRat.AtRat stSub (rw + 16#64) 1 ⋆ _) mSub)
                        have hReg := hCollapseR4 (mX := mSub) (by framecalc using hr1S)
                        fbranch hsubNz hsubZ
                        · exact absurd rfl hsubNz
                        · exact hFailRw0 hwfSub hExt0Sub (by framecalc using hReg)
                    · exact absurd hf1Z (by decide)
                  · rintro rfl hm1'
                    have hExt01' := PoolState.Extends.trans hExt0N hExtN1
                    have hctx1' :=
                      qqbarCtxPtrs_pack (m := m1') hc1 hc2 hc3 (by framecalc using hm1')
                    have h1'b :=
                      sep_mono (P' := FmpqPolyAt st1' pPtr P) (fun _ h =>
                      FmpqPolyAt.mono hExtN1 h) (by
                      framecalc using hctx1' : (FmpqPolyAt stN pPtr P ⋆ _) m1')
                    have hr0S :=
                      sep_mono (P := BigRat.AtRat stN rw rVal) (P' := BigRat.Slot rw) (fun _ h =>
                      q_bigRatAtRat_to_slot h) (by
                      framecalc using h1'b : (BigRat.AtRat stN rw rVal ⋆ _) m1')
                    have hReg := hCollapseR4 (mX := m1') (by framecalc using hr0S)
                    fbranch hf1Nz hf1Z
                    · exact absurd rfl hf1Nz
                    · exact hFailRw0 hwf1' hExt01' (by framecalc using hReg)
                · exact absurd hbnZ (by decide)
              · rintro rfl hmN
                have hExt0N := PoolState.Extends.trans hExt03 hExt3N
                have hctxN := qqbarCtxPtrs_pack hc1 hc2 hc3 (by framecalc using hmN :
                  (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                   cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                   cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 64) ⋆
                   cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 64)) ⋆ BiPool.At poolPtr stN ⋆
                   FlintArenaAt arenaPtr ar ⋆
                   region (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆ _) mN)
                have hmN1 :=
                  sep_mono (P' := FmpqPolyAt stN pPtr P) (fun _ h => FmpqPolyAt.mono hExt3N h) (by
                  framecalc using hctxN : (FmpqPolyAt st3 pPtr P ⋆ _) mN)
                have hReg := hCollapseR4 (mX := mN) (by framecalc using hmN1)
                fbranch hbnNz hbnZ
                · exact absurd rfl hbnNz
                · exact hFailRw0 hwfN hExt0N (by framecalc using hReg)
          · exact hFailRw0 hwf3 hExt03 (by framecalc using hm5P)
        · exact hFailRw0 hwf3 hExt03 (by framecalc using hm5P)
    | [] | [_] | _ :: _ :: _ :: _ => simp only [List.length_nil, List.length_cons] at hhs4L; omega
  | [] | [_] | _ :: _ :: _ :: _ => simp only [List.length_nil, List.length_cons] at hhs3L; omega

private def rcDeg2SturmBuildExpr {rs : List Ty} (ctxPtr pSf sturm tmpIv tmpEnc : BitVec 64)
    (J2 : Cont [i64]) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var sturm, Arg.imm 0, ()) } fun p_5 =>
    Expr.jnz (Arg.var p_5.fst)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
          args := (Arg.var tmpIv, Arg.imm 0, ()) } fun p_6 =>
        Expr.jnz (Arg.var p_6.fst)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
              args := (Arg.var tmpEnc, Arg.imm 0, ()) } fun p_7 =>
            Expr.jnz (Arg.var p_7.fst)
              (Expr.load i64 (Arg.var ctxPtr) fun ld =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_sturm_build"
                  (Arg.var ld, Arg.var sturm, Arg.var pSf, ()) fun p =>
                  Expr.jump J2 (Arg.var p.fst, ()))
              (Expr.jump J2 (Arg.imm 0, ())))
          (Expr.jump J2 (Arg.imm 0, ())))
      (Expr.jump J2 (Arg.imm 0, ()))

private theorem rc_deg2_sturm_build_wp {rs : List Ty} {Γ : Env}
    (hSturmBuild : Γ.Has "qqbar_sturm_build" qqbarSturmBuildSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr pSf
      sturm tmpIv tmpEnc : BitVec 64}
    {scrCap cap plen deg : Nat} {st st2 : PoolState} {ar ar5 : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly}
    {dRoots dSt dIv dEn : BitVec 64 → Prop} {PSt PIv PEn R : Mem 64 → Prop}
    {m5 : Mem 64} {Q : Post rs} {X : XPost} {J2 : Cont [i64]}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hPlenLt : P.length < 2 ^ 54) (hPsfGe2 : 2 ≤ Psf.length) (hPsfLeP : Psf.length ≤ P.length)
    (hplenEq : plen = Psf.length) (hdegEq : deg = plen - 1) (_hdeg2 : 2 ≤ deg)
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2)
    (har5 : ar5.Wf) (hExt05 : ar.clearRetired.Extends ar5)
    (hC05 : ar.clearRetired.Conserves ar5 (fun _ => False)
      (fun k0 => ((inRange pSf (24 + 8 * P.length) k0 ∨ dSt k0) ∨ dIv k0) ∨ dEn k0))
    (hStT : sturm ≠ 0#64 →
      PSt = region sturm (24 * (deg + 2)) ∧ dSt = inRange sturm (24 * (deg + 2)))
    (hStF : sturm = 0#64 → PSt = emp ∧ dSt = fun _ => False)
    (hIvT : tmpIv ≠ 0#64 → PIv = region tmpIv (32 * deg) ∧ dIv = inRange tmpIv (32 * deg))
    (hIvF : tmpIv = 0#64 → PIv = emp ∧ dIv = fun _ => False)
    (hEnT : tmpEnc ≠ 0#64 → PEn = region tmpEnc (80 * deg) ∧ dEn = inRange tmpEnc (80 * deg))
    (hEnF : tmpEnc = 0#64 → PEn = emp ∧ dEn = fun _ => False)
    (hm5 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar5 scrPtr scrCap ⋆
      PSt ⋆ PIv ⋆ PEn ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
      FmpqPolyAt st2 pPtr P ⋆ R) m5)
    (hJ2 : ∀ scnt m6,
      (∃ (st6 : PoolState) (ar6 : ArenaState) (dDead6 : BitVec 64 → Prop),
        st6.Wf ∧ st.Extends st6 ∧ ar6.Wf ∧ ar.clearRetired.Extends ar6 ∧
        (scnt = 0#64 →
          ar.clearRetired.Conserves ar6 (fun _ => False) dDead6 ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar6 scrPtr scrCap ⋆
           MemDom dDead6 ⋆ MemDom ar.retired ⋆
           OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt st6 pPtr P ⋆ R) m6) ∧
        (scnt ≠ 0#64 → ∃ (sturmPolys : List FmpzPoly) (dSturm6 dTail6 : BitVec 64 → Prop),
          sturmPolys.length = scnt.toNat ∧ scnt.toNat ≤ plen ∧ IsSturmChain sturmPolys Psf ∧
          ar.clearRetired.Conserves ar6 (fun _ => False)
            (fun k0 => (inRange pSf (24 + 8 * P.length) k0 ∨ dSturm6 k0 ∨ dTail6 k0) ∨
              inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar6 scrPtr scrCap ⋆
           WithDom (FmpzPolyArrayAt st6 sturm sturmPolys) dSturm6 ⋆
           MemDom dTail6 ⋆
           QqbarIsoIntervalSlotsAt tmpIv deg ⋆ AcbSlotsAt tmpEnc deg ⋆
           MemDom ar.retired ⋆
           WithDom (FmpzPolyAtCap st6 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
           OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt st6 pPtr P ⋆ R) m6)) → J2 (scnt, ()) m6) :
    wp Γ Q X (rcDeg2SturmBuildExpr ctxPtr pSf sturm tmpIv tmpEnc J2) m5 := by
  unfold rcDeg2SturmBuildExpr
  have hFailAlloc : J2 (0#64, ()) m5 := by
    have hPsfM := withDom_toMemDom (by framecalc using hm5 :
      (WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆ _) m5)
    have ha1 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar5 scrPtr scrCap ⋆
        MemDom dSt ⋆ PIv ⋆ PEn ⋆ MemDom (inRange pSf (24 + 8 * P.length)) ⋆ MemDom ar.retired ⋆
        OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
        FmpqPolyAt st2 pPtr P ⋆ R) m5 := by
      by_cases hb : sturm = 0#64
      · rw [(hStF hb).1] at hPsfM; rw [(hStF hb).2, memDom_empty]; framecalc using hPsfM
      · rw [(hStT hb).1] at hPsfM; rw [(hStT hb).2]
        have h :=
          sep_mono (P := region sturm (24 * (deg + 2))) (P' :=
          MemDom (inRange sturm (24 * (deg + 2))))
          (fun _ hr => region_to_memDom (by omega) hr) (by
            framecalc using hPsfM : (region sturm (24 * (deg + 2)) ⋆ _) m5)
        framecalc using h
    have ha2 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar5 scrPtr scrCap ⋆
        MemDom dSt ⋆ MemDom dIv ⋆ PEn ⋆ MemDom (inRange pSf (24 + 8 * P.length)) ⋆
          MemDom ar.retired ⋆
        OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
        FmpqPolyAt st2 pPtr P ⋆ R) m5 := by
      by_cases hb : tmpIv = 0#64
      · rw [(hIvF hb).1] at ha1; rw [(hIvF hb).2, memDom_empty]; framecalc using ha1
      · rw [(hIvT hb).1] at ha1; rw [(hIvT hb).2]
        have h :=
          sep_mono (P := region tmpIv (32 * deg)) (P' := MemDom (inRange tmpIv (32 * deg)))
          (fun _ hr => region_to_memDom (by omega) hr) (by
            framecalc using ha1 : (region tmpIv (32 * deg) ⋆ _) m5)
        framecalc using h
    have ha3 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar5 scrPtr scrCap ⋆
        MemDom dSt ⋆ MemDom dIv ⋆ MemDom dEn ⋆ MemDom (inRange pSf (24 + 8 * P.length)) ⋆
          MemDom ar.retired ⋆
        OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
        FmpqPolyAt st2 pPtr P ⋆ R) m5 := by
      by_cases hb : tmpEnc = 0#64
      · rw [(hEnF hb).1] at ha2; rw [(hEnF hb).2, memDom_empty]; framecalc using ha2
      · rw [(hEnT hb).1] at ha2; rw [(hEnT hb).2]
        have h :=
          sep_mono (P := region tmpEnc (80 * deg)) (P' := MemDom (inRange tmpEnc (80 * deg)))
          (fun _ hr => region_to_memDom (by omega) hr) (by
            framecalc using ha2 : (region tmpEnc (80 * deg) ⋆ _) m5)
        framecalc using h
    have hmA :=
      memDom_merge (by
      framecalc using ha3 : (MemDom (inRange pSf (24 + 8 * P.length)) ⋆ MemDom dSt ⋆ _) m5)
    have hmB :=
      memDom_merge (by
      framecalc using hmA : (MemDom (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨ dSt k0) ⋆
      MemDom dIv ⋆ _) m5)
    have hmC :=
      memDom_merge (by
      framecalc using hmB : (MemDom (fun k0 => (inRange pSf (24 + 8 * P.length) k0 ∨ dSt k0) ∨
      dIv k0) ⋆ MemDom dEn ⋆ _) m5)
    exact hJ2 0#64 m5 ⟨st2, ar5, _, hwf2, hExt02, har5, hExt05,
      fun _ => ⟨hC05, by framecalc using hmC⟩, fun h => absurd rfl h⟩
  fbranch hstNz hstZ
  · fbranch hivNz hivZ
    · fbranch henNz henZ
      · rw [(hStT hstNz).1, (hIvT hivNz).1, (hEnT henNz).1] at hm5
        have hdStEq := (hStT hstNz).2; have hdIvEq := (hIvT hivNz).2; have hdEnEq :=
          (hEnT henNz).2
        have hStHdr := rc_region_to_fmpzPolyHdrSlotsAt_withDom (plen + 1) sturm (by omega)
          (by rw [show plen + 1 = deg + 2 by omega]; framecalc using hm5 :
            (region sturm (24 * (plen + 1)) ⋆ _) m5)
        rw [show plen + 1 = deg + 2 by omega] at hStHdr
        have hStHdr' : (WithDom (FmpzPolyHdrSlotsAt sturm (plen +
          1)) (inRange sturm (24 * (deg + 2))) ⋆
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar5 scrPtr scrCap ⋆
             region tmpIv (32 * deg) ⋆ region tmpEnc (80 * deg) ⋆
             WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
             MemDom ar.retired ⋆ OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
             OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ FmpqPolyAt st2 pPtr P ⋆ R)) m5 := by
          rw [show plen + 1 = deg + 2 by omega]; framecalc using hStHdr
        have hIvSl := region_to_qqbarIsoIntervalSlotsAt deg tmpIv (by omega)
          (by framecalc using hStHdr' : (region tmpIv (32 * deg) ⋆ _) m5)
        have hEnSl := region_to_acbSlotsAt deg tmpEnc (by omega)
          (by framecalc using hIvSl : (region tmpEnc (80 * deg) ⋆ _) m5)
        obtain ⟨_, _, _, hu5⟩ := qqbarCtxPtrs_unpack (by framecalc using hEnSl :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar5 _ _ ⋆ _) m5)
        have hldPoly5 : loadVal m5 i64 ctxPtr = some polyPtr :=
          loadVal_cell64 (by framecalc using hu5)
        wp_unfold; refine ⟨polyPtr, hldPoly5, ?_⟩
        refine wp_call_spec hSturmBuild ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, arenaPtr, st2, ar5, Psf, P.length,
          inRange sturm (24 * (deg + 2)), inRange pSf (24 + 8 * P.length), _,
          hwf2, har5, hPsfGe2, by omega,
          by unfold FlintPolyCtxPtrs; framecalc using hu5,
          fun scnt st6 ar6 dSturm' m6 hwf6 hExt26 har6 hExt56 hCons56 => ⟨?_, ?_⟩⟩
        · rintro rfl hm6
          have hExt06 := PoolState.Extends.trans hExt02 hExt26
          have hExtAr06 := ArenaState.Extends.trans hExt05 hExt56
          have hctx6 := qqbarCtxPtrs_pack (m := m6) hcap58 hscrPos hscrFit
            (by unfold FlintPolyCtxPtrs at hm6; framecalc using hm6)
          have hm6a :=
            sep_mono (P' := FmpqPolyAt st6 pPtr P) (fun _ h => FmpqPolyAt.mono hExt26 h)
            (by framecalc using hctx6 : (FmpqPolyAt st2 pPtr P ⋆ _) m6)
          have hStM :=
            withDom_toMemDom (by
            framecalc using hm6a : (WithDom (FmpzPolyHdrSlotsAt sturm (plen + 1)) dSturm' ⋆ _) m6)
          have hPsfM :=
            withDom_toMemDom (by
            framecalc using hStM :
            (WithDom (FmpzPolyAtCap st6 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
            _) m6)
          have hIvM :=
            sep_mono (P := region tmpIv (32 * deg)) (P' := MemDom (inRange tmpIv (32 * deg)))
            (fun _ hr => region_to_memDom (by
              omega) hr) (qqbarIsoIntervalSlotsAt_to_region deg tmpIv (by omega) (m := m6) (by
              framecalc using hPsfM))
          have hEnM :=
            sep_mono (P := region tmpEnc (80 * deg)) (P' := MemDom (inRange tmpEnc (80 * deg)))
            (fun _ hr => region_to_memDom (by omega) hr) (acbSlotsAt_to_region deg tmpEnc (by
              omega) (m := m6) (by framecalc using hIvM))
          have hM1 :=
            memDom_merge (by
            framecalc using hEnM : (MemDom (inRange pSf (24 + 8 * P.length)) ⋆ MemDom dSturm' ⋆
            _) m6)
          have hM2 :=
            memDom_merge (by
            framecalc using hM1 : (MemDom (inRange tmpIv (32 * deg)) ⋆
            MemDom (inRange tmpEnc (80 * deg)) ⋆ _) m6)
          have hM3 := memDom_merge (by framecalc using hM2 :
            (MemDom (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨ dSturm' k0) ⋆
             MemDom (fun k0 => inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ⋆
               _) m6)
          have hCons06 : ar.clearRetired.Conserves ar6 (fun _ => False)
              (fun k0 => (inRange pSf (24 + 8 * P.length) k0 ∨ dSturm' k0) ∨
                inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) :=
            rc_conserves_rhs_iff
              (rc_conserves_sub_step
                (dRest := fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨
                  inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0)
                hExt05 hExt56 har6
                (rc_conserves_rhs_iff hC05 fun k0 => by rw [hdStEq, hdIvEq, hdEnEq]; grind)
                hCons56)
              (fun k0 => by grind)
          exact hJ2 0#64 m6 ⟨st6, ar6, _, hwf6, hExt06, har6, hExtAr06,
            fun _ => ⟨hCons06, by framecalc using hM3⟩, fun h => absurd rfl h⟩
        · intro hscNz sturmPolys hspLen hscLe hChain hm6
          have hExt06 := PoolState.Extends.trans hExt02 hExt26
          have hExtAr06 := ArenaState.Extends.trans hExt05 hExt56
          have hctx6 := qqbarCtxPtrs_pack (m := m6) hcap58 hscrPos hscrFit
            (by unfold FlintPolyCtxPtrs at hm6; framecalc using hm6)
          have hm6a :=
            sep_mono (P' := FmpqPolyAt st6 pPtr P) (fun _ h => FmpqPolyAt.mono hExt26 h)
            (by framecalc using hctx6 : (FmpqPolyAt st2 pPtr P ⋆ _) m6)
          obtain ⟨dSturm6, dTail6, hmSp6, hdSp6⟩ := rc_withDom_sep_split
            (by framecalc using hm6a : (WithDom (FmpzPolyArrayAt st6 sturm sturmPolys ⋆
              FmpzPolyHdrSlotsAt (sturm + BitVec.ofNat 64 (24 * scnt.toNat)) (plen + 1 -
                scnt.toNat)) dSturm' ⋆ _) m6)
          have hTailM := withDom_toMemDom (by framecalc using hmSp6 :
            (WithDom (FmpzPolyHdrSlotsAt (sturm + BitVec.ofNat 64 (24 * scnt.toNat)) (plen + 1 -
              scnt.toNat)) dTail6 ⋆ _) m6)
          have hCons06 : ar.clearRetired.Conserves ar6 (fun _ => False)
              (fun k0 => (inRange pSf (24 + 8 * P.length) k0 ∨ dSturm6 k0 ∨ dTail6 k0) ∨
                inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) :=
            rc_conserves_rhs_iff
              (rc_conserves_sub_step
                (dRest := fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨
                  inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0)
                hExt05 hExt56 har6
                (rc_conserves_rhs_iff hC05 fun k0 => by rw [hdStEq, hdIvEq, hdEnEq]; grind)
                hCons56)
              (fun k0 => by have := hdSp6 k0; grind)
          exact hJ2 scnt m6 ⟨st6, ar6, fun _ => False, hwf6, hExt06, har6, hExtAr06,
            fun h0 => absurd h0 hscNz,
            fun _ => ⟨sturmPolys, dSturm6, dTail6, hspLen, by omega, hChain, hCons06, by
              framecalc using hTailM⟩⟩
      · exact hFailAlloc
    · exact hFailAlloc
  · exact hFailAlloc

private def rcDeg2BranchExpr (ctxPtr arbPtr arenaPtr rootsPtr ivalsPtr pSf
    degBv arTopBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc" (Arg.var arenaPtr,
    Arg.var ((degBv + 2) * 24), ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var degBv, Arg.imm 32,
      ()) } fun p_1 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc" (Arg.var arenaPtr,
    Arg.var p_1.fst, ()) fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var degBv, Arg.imm 80,
      ()) } fun p_3 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc" (Arg.var arenaPtr,
    Arg.var p_3.fst, ()) fun p_4 => Expr.group (sig := [[i64]]) (fun _Js =>
    Blocks.cons (fun p_5 => Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 18446744073709551615, ()) } fun p_6 => Expr.jnz (Arg.var p_6.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p.fst)
    (Expr.ret (Arg.imm 18446744073709551615,
    ()))) (rcFoundPostExpr ctxPtr arbPtr arenaPtr rootsPtr ivalsPtr pSf p_2.fst p_4.fst p.fst
    arTopBv)) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_5.fst,
      Arg.imm 0, ()) } fun p_6 =>
    Expr.jnz (Arg.var p_6.fst)
    (Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_sturm_isolate_dfs" (Arg.var ctxPtr, Arg.var p_2.fst,
    Arg.var p_4.fst, Arg.var p.fst, Arg.var p_5.fst, ()) fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ()))
    (Expr.jump Js.fst (Arg.imm 18446744073709551615, ()))) Blocks.nil) fun Js =>
    rcDeg2SturmBuildExpr ctxPtr pSf p.fst p_2.fst p_4.fst Js.fst

private theorem rc_deg2_branch_wp {Γ : Env}
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hSturmBuild : Γ.Has "qqbar_sturm_build" qqbarSturmBuildSpec)
    (hSturmDfs : Γ.Has "qqbar_sturm_isolate_dfs" qqbarSturmIsolateDfsSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr pSf : BitVec 64}
    {scrCap cap plen deg : Nat} {st st2 : PoolState} {ar ar1 : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly}
    {dRoots : BitVec 64 → Prop} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hPne : P ≠ []) (hcapLt : cap < 2 ^ 54) (hdegCap : P.length - 1 ≤ cap)
    (hPlenLt : P.length < 2 ^ 54) (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ [])
    (hPsfGe2 : 2 ≤ Psf.length) (hPsfLeP : Psf.length ≤ P.length) (hPsfLead : 0 < zPolyLead Psf)
    (hSimpPsf : ZPolySimpleRoots Psf)
    (hplenEq : plen = Psf.length) (hdegEq : deg = plen - 1)
    (hplenBv : (BitVec.ofNat 64 plen).toNat = plen)
    (hdegBv : (BitVec.ofNat 64 deg).toNat = deg)
    (hdegNz : BitVec.ofNat 64 deg ≠ 0#64) (hdegGe2 : BitVec.ofNat 64 deg ≠ 1#64)
    (hEquivPsf : ∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2) (har : ar.Wf) (har1 : ar1.Wf)
    (hExtAr1 : ar.clearRetired.Extends ar1)
    (hCons1 : ar.clearRetired.Conserves ar1 (fun _ => False) (inRange pSf (24 + 8 * P.length)))
    (hctx2 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1 scrPtr scrCap ⋆
      MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
      FmpqPolyAt st2 pPtr P ⋆ R) m2)
    (hQ : RcRealCertPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr
      scrCap cap st ar P dRoots R Q) :
    wp Γ Q X (rcDeg2BranchExpr ctxPtr arbPtr arenaPtr rootsPtr ivalsPtr pSf
      (BitVec.ofNat 64 deg) (BitVec.ofNat 64 ar.top)) m2 := by
  unfold rcDeg2BranchExpr
  have hdeg2 : 2 ≤ deg := by
    apply Classical.byContradiction; intro h
    have h1 : deg = 0 ∨ deg = 1 := by omega
    rcases h1 with h0 | h1
    · rw [h0] at hdegNz; exact hdegNz rfl
    · rw [h1] at hdegGe2; exact hdegGe2 rfl
  have hdegP2 : BitVec.ofNat 64 deg + 2 = BitVec.ofNat 64 (deg + 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hdegBv, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have halSt : (((if (BitVec.ofNat 64 (deg + 2) * 24).toNat = 0 then 8
      else (BitVec.ofNat 64 (deg + 2) * 24).toNat) + 7) / 8) * 8 = 24 * (deg + 2) := by
    have hm1 : (BitVec.ofNat 64 (deg + 2) * 24).toNat = 24 * (deg + 2) := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (24 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hm1]; split <;> omega
  have halIv : (((if (BitVec.ofNat 64 deg * 32).toNat = 0 then 8
      else (BitVec.ofNat 64 deg * 32).toNat) + 7) / 8) * 8 = 32 * deg := by
    have hm1 : (BitVec.ofNat 64 deg * 32).toNat = 32 * deg := by
      rw [BitVec.toNat_mul, hdegBv, show (32 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [hm1]; split <;> omega
  have halEn : (((if (BitVec.ofNat 64 deg * 80).toNat = 0 then 8
      else (BitVec.ofNat 64 deg * 80).toNat) + 7) / 8) * 8 = 80 * deg := by
    have hm1 : (BitVec.ofNat 64 deg * 80).toNat = 80 * deg := by
      rw [BitVec.toNat_mul, hdegBv, show (80 : BitVec 64).toNat = 80 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [hm1]; split <;> omega
  -- 3 arena allocations: `sturm`, `tmp_iv`, `tmp_enc`
  obtain ⟨_, _, _, hu2⟩ := qqbarCtxPtrs_unpack (by framecalc using hctx2 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1 scrPtr scrCap ⋆ _) m2)
  rw [hdegP2]
  refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar1, _, har1, by framecalc using hu2, fun sturm m3 hstRes => ?_⟩
  dsimp only; rw [halSt] at hstRes
  have hStU : ∃ (ar3 : ArenaState) (dSt : BitVec 64 → Prop) (PSt : Mem 64 → Prop),
      ar3.Wf ∧ ar1.Extends ar3 ∧ ar1.Conserves ar3 (fun _ => False) dSt ∧
      (sturm ≠ 0#64 → PSt = region sturm (24 * (deg + 2)) ∧ dSt = inRange sturm (24 * (deg + 2))) ∧
      (sturm = 0#64 → PSt = emp ∧ dSt = fun _ => False) ∧
      (FlintArenaAt arenaPtr ar3 ⋆ PSt ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
       cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
       BiPool.At poolPtr st2 ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
       OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
       FmpqPolyAt st2 pPtr P ⋆ R) m3 := by
    rcases hstRes with ⟨h0, hm3⟩ | ⟨hEq, hNe, _, har3, hExt3, hm3⟩
    · exact ⟨ar1, fun _ => False, emp, har1, ArenaState.Extends.refl ar1,
        ArenaState.Conserves.refl ar1 _, fun h => absurd h0 h, fun _ => ⟨rfl, rfl⟩,
        by framecalc using hm3⟩
    · exact ⟨ar1.bump (24 * (deg + 2)), inRange sturm (24 * (deg + 2)),
        region sturm (24 * (deg + 2)), har3, hExt3,
        rc_conserves_bump (fun k => by rw [hEq]), fun _ => ⟨rfl, rfl⟩,
        fun h => absurd h hNe, by framecalc using hm3⟩
  obtain ⟨ar3, dSt, PSt, har3, hExt13, hCons13, hStT, hStF, hm3⟩ := hStU
  wp_unfold
  refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar3, _, har3, by framecalc using hm3, fun tmpIv m4 hivRes => ?_⟩
  dsimp only; rw [halIv] at hivRes
  have hIvU : ∃ (ar4 : ArenaState) (dIv : BitVec 64 → Prop) (PIv : Mem 64 → Prop),
      ar4.Wf ∧ ar3.Extends ar4 ∧ ar3.Conserves ar4 (fun _ => False) dIv ∧
      (tmpIv ≠ 0#64 → PIv = region tmpIv (32 * deg) ∧ dIv = inRange tmpIv (32 * deg)) ∧
      (tmpIv = 0#64 → PIv = emp ∧ dIv = fun _ => False) ∧
      (FlintArenaAt arenaPtr ar4 ⋆ PSt ⋆ PIv ⋆ cell64 ctxPtr polyPtr ⋆
        cell64 (ctxPtr + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
       cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
       BiPool.At poolPtr st2 ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
       OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
       FmpqPolyAt st2 pPtr P ⋆ R) m4 := by
    rcases hivRes with ⟨h0, hm4⟩ | ⟨hEq, hNe, _, har4, hExt4, hm4⟩
    · exact ⟨ar3, fun _ => False, emp, har3, ArenaState.Extends.refl ar3,
        ArenaState.Conserves.refl ar3 _, fun h => absurd h0 h, fun _ => ⟨rfl, rfl⟩,
        by framecalc using hm4⟩
    · exact ⟨ar3.bump (32 * deg), inRange tmpIv (32 * deg), region tmpIv (32 * deg),
        har4, hExt4, rc_conserves_bump (fun k => by rw [hEq]), fun _ => ⟨rfl, rfl⟩,
        fun h => absurd h hNe, by framecalc using hm4⟩
  obtain ⟨ar4, dIv, PIv, har4, hExt34, hCons34, hIvT, hIvF, hm4⟩ := hIvU
  wp_unfold
  refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar4, _, har4, by framecalc using hm4, fun tmpEnc m5 henRes => ?_⟩
  dsimp only; rw [halEn] at henRes
  have hEnU : ∃ (ar5 : ArenaState) (dEn : BitVec 64 → Prop) (PEn : Mem 64 → Prop),
      ar5.Wf ∧ ar4.Extends ar5 ∧ ar4.Conserves ar5 (fun _ => False) dEn ∧
      (tmpEnc ≠ 0#64 → PEn = region tmpEnc (80 * deg) ∧ dEn = inRange tmpEnc (80 * deg)) ∧
      (tmpEnc = 0#64 → PEn = emp ∧ dEn = fun _ => False) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar5 scrPtr scrCap ⋆
       PSt ⋆ PIv ⋆ PEn ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
       OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
       FmpqPolyAt st2 pPtr P ⋆ R) m5 := by
    rcases henRes with ⟨h0, hm5⟩ | ⟨hEq, hNe, _, har5, hExt5, hm5⟩
    · refine ⟨ar4, fun _ => False, emp, har4, ArenaState.Extends.refl ar4,
        ArenaState.Conserves.refl ar4 _, fun h => absurd h0 h, fun _ => ⟨rfl, rfl⟩, ?_⟩
      have hpk := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm5 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st2 ⋆
         FlintArenaAt arenaPtr ar4 ⋆ region scrPtr scrCap ⋆ _) m5)
      framecalc using hpk
    · refine ⟨ar4.bump (80 * deg), inRange tmpEnc (80 * deg), region tmpEnc (80 * deg),
        har5, hExt5, rc_conserves_bump (fun k => by rw [hEq]), fun _ => ⟨rfl, rfl⟩,
        fun h => absurd h hNe, ?_⟩
      have hpk := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm5 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st2 ⋆
         FlintArenaAt arenaPtr (ar4.bump (80 * deg)) ⋆ region scrPtr scrCap ⋆ _) m5)
      framecalc using hpk
  obtain ⟨ar5, dEn, PEn, har5, hExt45, hCons45, hEnT, hEnF, hm5⟩ := hEnU
  have hExt03 := ArenaState.Extends.trans hExtAr1 hExt13
  have hExt04 := ArenaState.Extends.trans hExt03 hExt34
  have hExt05 := ArenaState.Extends.trans hExt04 hExt45
  have hC03 := rc_conserves_merge har3 hExtAr1 hExt13 hCons1 hCons13
  have hC04 := rc_conserves_merge har4 hExt03 hExt34 hC03 hCons34
  have hC05 := rc_conserves_merge har5 hExt04 hExt45 hC04 hCons45
  -- Join `J2(1)`: `scnt = (sturm != 0 && tmp_iv != 0 && tmp_enc != 0) ? qqbar_sturm_build : 0`
  refine wp_join_vars1 (fun scnt m6 =>
    ∃ (st6 : PoolState) (ar6 : ArenaState) (dDead6 : BitVec 64 → Prop),
      st6.Wf ∧ st.Extends st6 ∧ ar6.Wf ∧ ar.clearRetired.Extends ar6 ∧
      (scnt = 0#64 → ar.clearRetired.Conserves ar6 (fun _ => False) dDead6 ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar6 scrPtr scrCap ⋆
         MemDom dDead6 ⋆ MemDom ar.retired ⋆
         OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
         FmpqPolyAt st6 pPtr P ⋆ R) m6) ∧
      (scnt ≠ 0#64 → ∃ (sturmPolys : List FmpzPoly) (dSturm6 dTail6 : BitVec 64 → Prop),
        sturmPolys.length = scnt.toNat ∧ scnt.toNat ≤ plen ∧ IsSturmChain sturmPolys Psf ∧
        ar.clearRetired.Conserves ar6 (fun _ => False)
          (fun k0 => (inRange pSf (24 + 8 * P.length) k0 ∨ dSturm6 k0 ∨ dTail6 k0) ∨
            inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar6 scrPtr scrCap ⋆
         WithDom (FmpzPolyArrayAt st6 sturm sturmPolys) dSturm6 ⋆
         MemDom dTail6 ⋆
         QqbarIsoIntervalSlotsAt tmpIv deg ⋆ AcbSlotsAt tmpEnc deg ⋆
         MemDom ar.retired ⋆
         WithDom (FmpzPolyAtCap st6 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
         OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
         FmpqPolyAt st6 pPtr P ⋆ R) m6)) ?_ ?_
  · -- `J6(1)`: `found = (scnt != 0) ? qqbar_sturm_isolate_dfs : ERR`
    rintro _ scnt m6 ⟨st6, ar6, dDead6, hwf6, hExt06, har6, hExtAr06, hScZ, hScNz⟩
    refine wp_join_vars1 (fun found m7 =>
      ∃ (st7 : PoolState), st7.Wf ∧ st.Extends st7 ∧
        (found = qqbarErrCount → ∃ dDead7 : BitVec 64 → Prop,
          ar.clearRetired.Conserves ar6 (fun _ => False) dDead7 ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
           MemDom dDead7 ⋆ MemDom ar.retired ⋆
           OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt st7 pPtr P ⋆ R) m7) ∧
        (found ≠ qqbarErrCount →
          ∃ (ivals : List (Rat × Rat)) (encs : List AcbVal) (rs : List CReal)
            (dDead7 : BitVec 64 → Prop)
            (_ : ivals.length = found.toNat) (_ : encs.length = found.toNat)
            (_ : rs.length = found.toNat), found.toNat ≤ deg ∧
            (∀ (i : Nat) (hi : i < found.toNat),
              let iv := ivals[i]'(by omega)
              let r := rs[i]'(by omega)
              let enc := encs[i]'(by omega)
              iv.1 < iv.2 ∧ evalZPoly Psf iv.1 * evalZPoly Psf iv.2 < 0 ∧
              CReal.ofRat iv.1 < r ∧ r < CReal.ofRat iv.2 ∧ evalZPolyC Psf (r, 0) = (0, 0) ∧
              (∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
                evalZPolyC Psf (r2, 0) = (0, 0) → r2 = r) ∧
              enc.contains (r, 0) ∧
                (∀ w : CComplex, enc.contains w → evalZPolyC Psf w = (0, 0) → w = (r, 0))) ∧
            (∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
              i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1) ∧
            (∀ r : CReal, evalZPolyC Psf (r, 0) = (0, 0) →
              ∃ (i : Nat) (hi : i < rs.length), rs[i]'hi = r) ∧
            ar.clearRetired.Conserves ar6 (fun _ => False)
              (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨ dDead7 k0 ∨
                inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
             MemDom dDead7 ⋆
             QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆
             QqbarIsoIntervalSlotsAt (tmpIv + BitVec.ofNat 64 (32 * found.toNat)) (deg -
               found.toNat) ⋆
             AcbArrayAt st7 tmpEnc encs ⋆
             AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
             MemDom ar.retired ⋆
             WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
             OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
             FmpqPolyAt st7 pPtr P ⋆ R) m7)) ?_ ?_
    · -- After `found`: check `found == ERR`, optional `ivals_out` copy, optional `roots_out` init!
      rintro _ found m7 ⟨st7, hwf7, hExt07, hFErr, hFOk⟩
      fbranch hfErr hfOk
      · obtain ⟨dDead7, hCons7, hm7⟩ := hFErr hfErr
        obtain ⟨hsRel, hmRel⟩ := rc_qqbarCtx_release_frame har6 hExtAr06 hCons7
          (by framecalc using hm7 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
             MemDom dDead7 ⋆ MemDom ar.retired ⋆
             (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
              FmpqPolyAt st7 pPtr P ⋆ R)) m7)
        wp_unfold; refine ⟨hsRel, ?_⟩
        have hAny := rc_optHdrSlots_to_anySlots (by framecalc using hmRel :
          (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ _)
            (storeMem m7 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
        exact (hQ qqbarErrCount st7 ar dRoots _ hwf7 hExt07 har
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).2 rfl
          (by framecalc using hAny)
      · obtain ⟨ivals, encs, rs, dDead7, hivL, henL, hrsL, hfLeDeg, hEach, hAsc, hComp, hCons7,
          hm7⟩ :=
          hFOk hfOk
        -- `J10(0)`: optional `ivals_out` copy loop (`J12(1)`)
        exact rc_found_post_wp hScrAlloc hQqbarInit hAcbSet hFitLen hSimplify hcap58
          hscrPos hscrFit hPne hcapLt hdegCap hPlenLt hPsfNorm hPsfNe hSimpPsf hPsfLeP hplenEq
          hdegEq hplenBv hEquivPsf hfOk hfLeDeg hivL henL hrsL hEach hAsc hComp hwf7
          hExt07 har har6 hExtAr06 hCons7 (by framecalc using hm7) hQ
    · -- Body of `found = (scnt != 0) ? qqbar_sturm_isolate_dfs : QQBAR_ERR_COUNT`
      intro _ hJ6
      fbranch hscNz hscZ
      · obtain ⟨sturmPolys, dSturm6, dTail6, hspLen, hscLe, hChain, hCons6, hm6⟩ := hScNz hscNz
        refine wp_call_spec hSturmDfs ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st6, ar6,
          Psf, sturmPolys, dSturm6, _, hwf6, har6, hPsfGe2, by omega, hPsfLead, hSimpPsf,
          hspLen.symm, by omega, hChain, by framecalc using hm6,
          fun found st7 m7 hwf7 hExt67 => ⟨?_, ?_⟩⟩
        · rintro rfl hm7
          have hExt07 := PoolState.Extends.trans hExt06 hExt67
          have hm7a :=
            sep_mono (P' :=
            WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)))
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt67 h)
            (by
              framecalc using hm7 :
              (WithDom (FmpzPolyAtCap st6 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
              _) m7)
          have hm7b := sep_mono (P' := FmpqPolyAt st7 pPtr P) (fun _ h => FmpqPolyAt.mono hExt67 h)
            (by framecalc using hm7a : (FmpqPolyAt st6 pPtr P ⋆ _) m7)
          have hStM :=
            withDom_toMemDom (by
            framecalc using hm7b : (WithDom (FmpzPolyArrayAt st7 sturm sturmPolys) dSturm6 ⋆ _) m7)
          have hPsfM :=
            withDom_toMemDom (by
            framecalc using hStM : (WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 +
            8 * P.length)) ⋆ _) m7)
          have hIvM :=
            sep_mono (P := region tmpIv (32 * deg)) (P' := MemDom (inRange tmpIv (32 * deg)))
            (fun _ hr => region_to_memDom (by omega) hr)
            (qqbarIsoIntervalSlotsAt_to_region deg tmpIv (by omega)
              (by framecalc using hPsfM : (QqbarIsoIntervalSlotsAt tmpIv deg ⋆ _) m7))
          have hEnM :=
            sep_mono (P := region tmpEnc (80 * deg)) (P' := MemDom (inRange tmpEnc (80 * deg)))
            (fun _ hr => region_to_memDom (by omega) hr)
            (acbSlotsAt_to_region deg tmpEnc (by omega)
              (by framecalc using hIvM : (AcbSlotsAt tmpEnc deg ⋆ _) m7))
          have hM1 :=
            memDom_merge (by framecalc using hEnM : (MemDom dSturm6 ⋆ MemDom dTail6 ⋆ _) m7)
          have hM2 :=
            memDom_merge (by
            framecalc using hM1 : (MemDom (inRange pSf (24 + 8 * P.length)) ⋆
            MemDom (fun k0 => dSturm6 k0 ∨ dTail6 k0) ⋆ _) m7)
          have hM3 :=
            memDom_merge (by
            framecalc using hM2 : (MemDom (inRange tmpIv (32 * deg)) ⋆
            MemDom (inRange tmpEnc (80 * deg)) ⋆ _) m7)
          have hM4 :=
            memDom_merge (by
            framecalc using hM3 : (MemDom (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨
            dSturm6 k0 ∨ dTail6 k0) ⋆
            MemDom (fun k0 => inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ⋆ _) m7)
          exact hJ6 qqbarErrCount m7 ⟨st7, hwf7, hExt07,
            fun _ => ⟨_, hCons6, by framecalc using hM4⟩, fun h => absurd rfl h⟩
        · intro hfNe ivals encs rs hivL henL hrsL hfLeDeg hEach hAsc hComp hm7
          have hExt07 := PoolState.Extends.trans hExt06 hExt67
          have hm7a :=
            sep_mono (P' :=
            WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)))
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt67 h)
            (by
              framecalc using hm7 :
              (WithDom (FmpzPolyAtCap st6 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
              _) m7)
          have hm7b := sep_mono (P' := FmpqPolyAt st7 pPtr P) (fun _ h => FmpqPolyAt.mono hExt67 h)
            (by framecalc using hm7a : (FmpqPolyAt st6 pPtr P ⋆ _) m7)
          have hStM :=
            withDom_toMemDom (by
            framecalc using hm7b : (WithDom (FmpzPolyArrayAt st7 sturm sturmPolys) dSturm6 ⋆ _) m7)
          have hM1 :=
            memDom_merge (by framecalc using hStM : (MemDom dSturm6 ⋆ MemDom dTail6 ⋆ _) m7)
          exact hJ6 found m7 ⟨st7, hwf7, hExt07, fun h => absurd h hfNe,
            fun _ => ⟨ivals, encs, rs, fun k0 => dSturm6 k0 ∨ dTail6 k0,
              hivL, henL, hrsL, by omega, hEach, hAsc, hComp,
              rc_conserves_rhs_iff hCons6 (fun k0 => by grind), by framecalc using hM1⟩⟩
      · obtain ⟨hCons6, hm6⟩ := hScZ hscZ
        exact hJ6 qqbarErrCount m6 ⟨st6, hwf6, hExt06,
          fun _ => ⟨dDead6, hCons6, hm6⟩, fun h => absurd rfl h⟩
  · intro J2 hJ2
    exact rc_deg2_sturm_build_wp hSturmBuild hcap58 hscrPos hscrFit hPlenLt hPsfGe2
      hPsfLeP hplenEq hdegEq hdeg2 hwf2 hExt02 har5 hExt05 hC05 hStT hStF hIvT hIvF
      hEnT hEnF (by framecalc using hm5) hJ2

/-! ## Fn 12: `qqbar_roots_fmpq_poly_real_cert` -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem qqbar_roots_fmpq_poly_real_cert_wp (Γ : Env)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpSpec)
    (hToSqfree : Γ.Has "qqbar_fmpq_poly_to_sqfree_z" qqbarFmpqPolyToSqfreeZSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hBrFromI64 : Γ.Has "br_from_i64" brFromI64OomSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hSetFmpq : Γ.Has "qqbar_set_fmpq" qqbarSetFmpqFullSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hSturmBuild : Γ.Has "qqbar_sturm_build" qqbarSturmBuildSpec)
    (hSturmDfs : Γ.Has "qqbar_sturm_isolate_dfs" qqbarSturmIsolateDfsSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec) :
    ∀ xs m Q X, qqbarRootsFmpqPolyRealCertFullSpec xs m Q X →
      Func.wp Γ qqbar_roots_fmpq_poly_real_cert.body xs m Q X := by
  rintro ⟨ctxPtr, rootsPtr, ivalsPtr, pPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, cap, dRoots, R,
      hwf, har, hPlenLt, hdegCap, hcapLt, hm, hQ⟩
  dsimp only [Func.wp, qqbar_roots_fmpq_poly_real_cert, qqbar_roots_fmpq_poly_real_cert_body]
  obtain ⟨csP, denP, cP, hdP, hsP, tailP, hdenPpos, hcsPnorm, _, _, hPeq, _, _, _, _, hPflat⟩ :=
    fmpqPolyAt_unpackR (by framecalc using hm : (FmpqPolyAt st pPtr P ⋆ _) m)
  have hPlenEq : P.length = csP.length := by rw [hPeq, qPolyOfZPoly_length hcsPnorm hdenPpos]
  have hPnorm : qPolyIsNormal P := by rw [hPeq]; exact qPolyOfZPoly_isNormal csP denP
  have hldPlen : loadVal m i64 (pPtr + 16#64) = some (BitVec.ofNat 64 P.length) := by
    rw [hPlenEq]; exact loadVal_cell64 (by framecalc using hPflat)
  have hPlenBv : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldPlen, ?_⟩
  fbranch hp0 hpNz
  · have hAny :=
      rc_optHdrSlots_to_anySlots (by
      framecalc using hm : (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ _) m)
    exact (hQ qqbarErrCount st ar dRoots m hwf (PoolState.Extends.refl st) har
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).2 rfl
      (by framecalc using hAny)
  · refine ⟨BitVec.ofNat 64 P.length, hldPlen, ?_⟩
    fbranch hp1 hpNe1
    · have hP1 : P.length = 1 := by
        have := congrArg BitVec.toNat hp1
        rw [hPlenBv, show (1 : BitVec 64).toNat = 1 from rfl] at this; exact this
      have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hRt :=
        rc_optHdrSlots_to_nilTail (st := st) (by
        framecalc using hm : (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ _) m)
      have hIv :=
        rc_optIvSlots_to_nilTail (st := st) (by
        framecalc using hRt : (OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ _) m)
      exact (hQ 0#64 st ar dRoots m hwf (PoolState.Extends.refl st) har
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).1
        (by decide) [] [] hPne rfl rfl (Nat.zero_le _) (rc_const_realRootCert hPnorm hP1)
        (by framecalc using hIv)
    · -- `2 ≤ P.length`: enter arena frame, `p_sf = qqbar_alloc_zp(arena, p->length)`
      have hPge2 : 2 ≤ P.length := by
        apply Classical.byContradiction; intro h
        rcases (by omega : P.length = 0 ∨ P.length = 1) with h0 | h1
        · rw [h0] at hpNz; exact hpNz rfl
        · rw [h1] at hpNe1; exact hpNe1 rfl
      have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hldPoly : loadVal m i64 ctxPtr = some polyPtr :=
        qqbarCtxPtrs_load_poly (by framecalc using hm)
      have hldAr : loadVal m i64 (polyPtr + 8#64) = some arenaPtr :=
        qqbarCtxPtrs_load_arena (by framecalc using hm)
      have hldPool : loadVal m i64 polyPtr = some poolPtr :=
        (qqbarCtxPtrs_load_pool (by framecalc using hm :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
           (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
            FmpqPolyAt st pPtr P ⋆ R)) m)).1
      have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
        qqbarCtxPtrs_load_arb (by framecalc using hm)
      have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) :=
        qqbarCtxPtrs_load_arena_top (by framecalc using hm)
      have hEnt := rc_qqbarCtx_enter_frame (by framecalc using hm :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
         (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
          FmpqPolyAt st pPtr P ⋆ R)) m)
      obtain ⟨hcap58, hscrPos, hscrFit, huEnt⟩ := qqbarCtxPtrs_unpack (by framecalc using hEnt :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
         (MemDom ar.retired ⋆ OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
          OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ FmpqPolyAt st pPtr P ⋆ R)) m)
      refine ⟨polyPtr, hldPoly, arenaPtr, hldAr, polyPtr, hldPoly, poolPtr, hldPool,
        arbPtr, hldArb, BitVec.ofNat 64 ar.top, hldTop, BitVec.ofNat 64 P.length, hldPlen, ?_⟩
      refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, _, har, by omega, by framecalc using huEnt,
        fun pSf ar1 m1 har1 hExtAr1 hpSfRes => ?_⟩
      -- Join `J0(0)`: release `ar` frame + return `QQBAR_ERR_COUNT`
      refine wp_join0 (fun mF =>
        ∃ (stF : PoolState) (arF : ArenaState) (dDead : BitVec 64 → Prop),
          stF.Wf ∧ st.Extends stF ∧ arF.Wf ∧ ar.clearRetired.Extends arF ∧
          ar.clearRetired.Conserves arF (fun _ => False) dDead ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
           MemDom dDead ⋆ MemDom ar.retired ⋆
           OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt stF pPtr P ⋆ R) mF) ?_ ?_
      · rintro _ mF ⟨stF, arF, dDead, hwfF, hExtF, harF, hExtArF, hConsF, hmF⟩
        obtain ⟨hsRel, hmRel⟩ :=
          rc_qqbarCtx_release_frame harF hExtArF hConsF (by framecalc using hmF :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
           MemDom dDead ⋆ MemDom ar.retired ⋆
           (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
            FmpqPolyAt stF pPtr P ⋆ R)) mF)
        wp_unfold; refine ⟨hsRel, ?_⟩
        have hAny := rc_optHdrSlots_to_anySlots (by framecalc using hmRel :
          (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ _)
            (storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
        exact (hQ qqbarErrCount stF ar dRoots _ hwfF hExtF har
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).2 rfl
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
              rw [har1Eq]; exact rc_conserves_bump (fun k => by rw [hpSfEq])
            have hSlot :=
              sep_mono (P := WithDom (FmpzPolyBufAt pSf 0 wsPsf) (inRange pSf (24 + 8 * P.length)))
              (P' := WithDom (FmpzPolySlotCap pSf P.length) (inRange pSf (24 + 8 * P.length)))
              (fun _ ⟨h1, h2⟩ => ⟨⟨0, wsPsf, hwsLen, h1⟩, h2⟩)
              (by framecalc using hm1 :
                (WithDom (FmpzPolyBufAt pSf 0 wsPsf) (inRange pSf (24 + 8 * P.length)) ⋆ _) m1)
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
              · obtain ⟨cPsf, hsPsf, tailPsf, hPsfNorm, hhsPsfLen, _, _, hdenPsf, hPsfFlat⟩ :=
                  fmpzPolyAtCap_unpack (withDom_elim (by framecalc using hctx2 :
                    (WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 +
                      8 * P.length)) ⋆ _) m2))
                let plen : Nat := Psf.length
                let deg : Nat := plen - 1
                have hplenBv : (BitVec.ofNat 64 plen).toNat = plen := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hdegBv : (BitVec.ofNat 64 deg).toNat = deg := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hdegSub : BitVec.ofNat 64 plen - 1 = BitVec.ofNat 64 deg := by
                  apply BitVec.eq_of_toNat_eq
                  have h1le : (1 : BitVec 64) ≤ BitVec.ofNat 64 plen := by
                    rw [BitVec.le_def, hplenBv]; show 1 ≤ plen; omega
                  rw [BitVec.toNat_sub_of_le h1le, hplenBv, hdegBv]; rfl
                have hldPlen2 : loadVal m2 i64 (pSf + 8#64) = some (BitVec.ofNat 64 plen) :=
                  loadVal_cell64 (by framecalc using hPsfFlat)
                wp_unfold; refine ⟨BitVec.ofNat 64 plen, hldPlen2, ?_⟩; rw [hdegSub]
                fbranch hdeg0 hdegNz
                · exfalso; have := congrArg BitVec.toNat hdeg0; rw [hdegBv] at this; simp at this
                  omega
                · fbranch hdeg1 hdegGe2
                  · -- `deg == 1`: linear fast path `Psf = [c0, c1]` with `0 < c1`!
                    have hdegEq1 : deg = 1 := by
                      have := congrArg BitVec.toNat hdeg1
                      rw [hdegBv, show (1 : BitVec 64).toNat = 1 from rfl] at this; exact this
                    match hPsfMatch : Psf with
                    | [c0, c1] =>
                      have hc1Pos : 0 < c1 := by
                        unfold zPolyLead at hPsfLead; rw [← hPsfNorm] at hPsfLead
                        simpa [polyLastD] using hPsfLead
                      have hc1Ne0 : c1 ≠ 0 := by omega
                      match hHsMatch : hsPsf with
                      | [h0, h1] =>
                        obtain ⟨hd0, hd1, _⟩ := hdenPsf
                        have hldS0 : loadVal m2 i64 (arbPtr + 8#64) = some scrPtr := by
                          obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hctx2
                          exact loadVal_cell64 (by framecalc using hu)
                        have hldC0 : loadVal m2 i64 (arbPtr + 16#64) =
                          some (BitVec.ofNat 64 scrCap) := by
                          obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hctx2
                          exact loadVal_cell64 (by framecalc using hu)
                        refine ⟨scrPtr, hldS0, BitVec.ofNat 64 scrCap, hldC0, ?_⟩
                        exact rc_linear_branch_wp (polyPtr := polyPtr) (dRoots := dRoots) (R := R)
                          hScrAlloc hBiNeg hBrNorm hBrFromI64 hBrSub hBrAdd hQqbarInit hSetFmpq
                          hcap58 hscrPos hscrFit hPge2 hPne hdegCap hcapLt hc1Pos hc1Ne0 hEquivPsf
                          hd0 hd1 hwf2 hExt02 har har1 hExtAr1 hCons1
                          (by framecalc using hctx2) hQ
                      | [] | [_] | _ :: _ :: _ :: _ =>
                          simp only [List.length_nil, List.length_cons] at hhsPsfLen; omega
                    | [] | [_] | _ :: _ :: _ :: _ =>
                      have h2 : Psf.length = 2 := by dsimp only [deg, plen] at hdegEq1; omega
                      rw [hPsfMatch] at h2; simp at h2
                  · exact rc_deg2_branch_wp (polyPtr := polyPtr) (poolPtr := poolPtr)
                      (dRoots := dRoots) (R := R) hScrAlloc hQqbarInit hArenaAlloc hSturmBuild
                      hSturmDfs hAcbSet hFitLen hSimplify hcap58 hscrPos hscrFit hPne
                      hcapLt hdegCap hPlenLt hPsfNorm hPsfNe hPsfGe2 hPsfLeP hPsfLead
                      hSimpPsf rfl rfl hplenBv hdegBv hdegNz hdegGe2 hEquivPsf hwf2
                      hExt02 har har1 hExtAr1 hCons1 (by framecalc using hctx2) hQ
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
