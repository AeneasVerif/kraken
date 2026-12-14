/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsAberthIsoStep
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsAberthIsoBody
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
# FrameCalc WP Proof for `qqbar_aberth_isolate_all` (Fn 13) (`Proofs/QqbarRootsAberthIso.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 13: `qqbar_aberth_isolate_all` (`qqbarAberthIsolateAllSpec`)

Proves full memory safety/framing through the heuristic Aberth-Ehrlich iteration and full
mathematical certification via `qqbar_krawczyk_cert` + pairwise-disjoint `acb_overlaps == 0`.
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



private def aiSetupOkExpr {rs : List Ty}
    (ctxPtr poolPtr pts cands w aw mw bndBi : BitVec 64)
    (J0 : Cont [i64]) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var pts,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var cands,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var w,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var aw,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var mw,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var bndBi,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
    (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_set_fmpz" (Arg.var aw, Arg.var bndBi,
    ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 40,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_const_pi" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.imm 96, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 40,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_1 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_set_si" (Arg.var poolPtr,
    Arg.var p.fst, Arg.var p_1.fst, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 40,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_2.fst, Arg.imm 40,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_3.fst,
      ()) } fun p_4 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 7, ()) } fun p_5 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div_si" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var p_4.fst, Arg.var p_5.fst, Arg.imm 96, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump J0 (Arg.imm 1, ()))
    (Expr.jump J0 (Arg.imm 0, ()))) (Expr.jump J0 (Arg.imm 0, ())))
    (Expr.jump J0 (Arg.imm 0, ()))) (Expr.jump J0 (Arg.imm 0, ())))
    (Expr.jump J0 (Arg.imm 0, ()))) (Expr.jump J0 (Arg.imm 0, ())))
    (Expr.jump J0 (Arg.imm 0, ()))) (Expr.jump J0 (Arg.imm 0, ())))
    (Expr.jump J0 (Arg.imm 0, ()))) (Expr.jump J0 (Arg.imm 0, ()))

private theorem ai_setup_ok_wp {rs : List Ty} {Γ : Env}
    (hArbSetZ : Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec)
    (hConstPi : Γ.Has "arb_const_pi" arbConstPiFullSpec)
    (hArbSetSi : Γ.Has "arb_set_si" arbSetSiFullSpec)
    (hArbDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    {ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw bndBi : BitVec 64}
    {scrCap allocP d u1 u2 u3 u4 u5 : Nat} {st st1 : PoolState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m6 : Mem 64}
    {Q : Post rs} {X : XPost} {J0 : Cont [i64]}
    (hcap : scrCap < 2 ^ 58) (hd64 : d ≤ 64) (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (hwf1 : st1.Wf) (hExt01 : st.Extends st1)
    (hPtsT : pts ≠ 0#64 → u1 = 80 * d ∧ pts = scrPtr + BitVec.ofNat 64 0)
    (hCandsT : cands ≠ 0#64 → u2 = 80 * d ∧ cands = scrPtr + BitVec.ofNat 64 (0 + u1))
    (hWT : w ≠ 0#64 → u3 = 640 ∧ w = scrPtr + BitVec.ofNat 64 (0 + u1 + u2))
    (hAwT : aw ≠ 0#64 → u4 = 200 ∧ aw = scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3))
    (hMwT : mw ≠ 0#64 → u5 = 48 ∧ mw = scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4))
    (hbndRes : bndBi = biOom ∨ ∃ b : Int, 0 < b ∧ BigInt.Denotes st1 bndBi b ∧
      (2 ≤ P.length → 0 < zPolyLead P → IsCauchyBound P b))
    (hctx6 : (ArbCtxPtrs ctxPtr poolPtr st1 (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
      (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
      region (scrPtr + BitVec.ofNat 64 0) u1 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1)) u2 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2)) u3 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3)) u4 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4)) u5 ⋆
      AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP ⋆ R) m6)
    (hJ0 : ∀ ok mJ,
      AiOkInv ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
        scrCap allocP d u1 u2 u3 u4 u5 st P dP R ok mJ → J0 (ok, ()) mJ) :
    wp Γ Q X (aiSetupOkExpr ctxPtr poolPtr pts cands w aw mw bndBi J0) m6 := by
  let uTot : Nat := 0 + u1 + u2 + u3 + u4 + u5
  let okInv := AiOkInv ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
    scrCap allocP d u1 u2 u3 u4 u5 st P dP R
  have hCollapseAw5 : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
      AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 →
      (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
       ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆ PX) mX →
      (region scrPtr uTot ⋆ PX) mX := fun hG' h => ai_collapse_aw5 hcap hd64 hu5 hG' h
  have h40_1 : (1#64 : BitVec 64) * 40 = 40#64 := by decide
  have h40_2 : (2#64 : BitVec 64) * 40 = 80#64 := by decide
  unfold aiSetupOkExpr
  have hFail0 : J0 (0#64, ()) m6 := hJ0 0#64 m6
    ⟨st1, Or.inl rfl, hwf1, hExt01, fun _ => by
      have hM := ai_merge5 hcap hu5 (by fperm hctx6 :
        (region (scrPtr + BitVec.ofNat 64 0) u1 ⋆
         region (scrPtr + BitVec.ofNat 64 (0 + u1)) u2 ⋆
         region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2)) u3 ⋆
         region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3)) u4 ⋆
         region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4)) u5 ⋆ _) m6)
      fperm hM, fun h => absurd h (by decide)⟩
  fguard_split hptsNz _; rotate_left; fsteps_straight; exact hFail0
  fguard_split hcandsNz _; rotate_left; fsteps_straight; exact hFail0
  fguard_split hwNz _; rotate_left; fsteps_straight; exact hFail0
  fguard_split hawNz _; rotate_left; fsteps_straight; exact hFail0
  fguard_split hmwNz _; rotate_left; fsteps_straight; exact hFail0
  fguard_split hbndOk _; rotate_left; fsteps_straight; exact hFail0
  obtain ⟨e1, p1⟩ := hPtsT hptsNz
  obtain ⟨e2, p2⟩ := hCandsT hcandsNz
  obtain ⟨e3, p3⟩ := hWT hwNz
  obtain ⟨e4, p4⟩ := hAwT hawNz
  obtain ⟨e5, p5⟩ := hMwT hmwNz
  simp only [Nat.zero_add, BitVec.add_zero] at p1 p2 p3 p4 p5
  rw [e1] at p2 p3 p4 p5; rw [e2] at p3 p4 p5; rw [e3] at p4 p5; rw [e4] at p5
  have hG0 : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 :=
    ⟨e1, p1, e2, p2, e3, p3, e4, p4, e5, p5⟩
  have hm6' := ai_split_init_regions hd64 e1 p1 e2 p2 e3 p3 e4 p4 e5 p5 (by fperm hctx6)
  rcases hbndRes with hoom | ⟨B, _, hBden⟩
  · exact absurd hoom hbndOk
  refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, B, _, hwf1, hBden.1, by fperm hm6', fun m6a hm6a => ?_⟩
  fguard; fsteps_straight; rw [h40_1]
  refine wp_call_spec hConstPi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 uTot, st1, scrCap - uTot, _, hwf1, by decide,
    by fperm hm6a, fun rcPi stPi vPi mPi _ hwfPi hExt1Pi => ⟨?_, ?_⟩⟩
  · rintro rfl _ hmPi
    have hExt0Pi := PoolState.Extends.trans hExt01 hExt1Pi
    have hPa := sep_mono (P' := ArbAt stPi aw (.ball (RatBall.point (B : Rat))))
      (fun _ h => q_arbAt_mono hExt1Pi h) (by fperm hmPi)
    have hPb := sep_mono (P' := WithDom (FmpzPolyAtCap stPi pSfPtr P allocP) dP)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1Pi h) (by fperm hPa)
    fguard; fsteps_straight; rw [h40_2]
    refine ai_arb_set_si_call hArbSetSi hwfPi (by fperm hPb)
      (fun rcS stS mS _ hwfS hExtPiS => ⟨?_, ?_⟩)
    · rintro rfl hmS
      have hExt0S := PoolState.Extends.trans hExt0Pi hExtPiS
      have hSa := sep_mono (P' := ArbAt stS aw (.ball (RatBall.point (B : Rat))))
        (fun _ h => q_arbAt_mono hExtPiS h) (by fperm hmS)
      have hSb := sep_mono (P' := ArbAt stS (aw + 40#64) vPi)
        (fun _ h => q_arbAt_mono hExtPiS h) (by fperm hSa)
      have hSc := sep_mono (P' := WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtPiS h) (by fperm hSb)
      fguard; fsteps_straight; rw [h40_2]
      refine ai_arb_div_si_inplace_call hArbDivSi hwfS (by fperm hSc)
        (fun rcD stD vAw2 mD _ hwfD hExtSD => ⟨?_, ?_⟩)
      · rintro rfl hmD
        have hExt0D := PoolState.Extends.trans hExt0S hExtSD
        have hDa := sep_mono (P' := ArbAt stD aw (.ball (RatBall.point (B : Rat))))
          (fun _ h => q_arbAt_mono hExtSD h) (by fperm hmD)
        have hDb := sep_mono (P' := ArbAt stD (aw + 40#64) vPi)
          (fun _ h => q_arbAt_mono hExtSD h) (by fperm hDa)
        have hDc := sep_mono (P' := WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtSD h) (by fperm hDb)
        fguard; fsteps_straight
        exact hJ0 1#64 mD ⟨stD, Or.inr rfl, hwfD, hExt0D, fun h => absurd h (by decide),
          fun _ => ⟨.ball (RatBall.point (B : Rat)), vPi, vAw2, hG0, by fperm hDc⟩⟩
      · rintro rfl hmD
        have hExt0D := PoolState.Extends.trans hExt0S hExtSD
        have hDc := sep_mono (P' := WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtSD h) (by fperm hmD)
        have ha0S := q_arbAt_to_slot_sep (by fperm hDc :
          (ArbAt stS aw (.ball (RatBall.point (B : Rat))) ⋆ _) mD)
        have ha1S := q_arbAt_to_slot_sep (by fperm ha0S : (ArbAt stS (aw + 40#64) vPi ⋆ _) mD)
        have hReg := hCollapseAw5 hG0 (by fperm ha1S)
        fguard; fsteps_straight
        exact hJ0 0#64 mD ⟨stD, Or.inl rfl, hwfD, hExt0D, fun _ => by fperm hReg,
          fun h => absurd h (by decide)⟩
    · rintro rfl hmS
      have hExt0S := PoolState.Extends.trans hExt0Pi hExtPiS
      have hSc := sep_mono (P' := WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtPiS h) (by fperm hmS)
      have ha0S := q_arbAt_to_slot_sep (by fperm hSc :
        (ArbAt stPi aw (.ball (RatBall.point (B : Rat))) ⋆ _) mS)
      have ha1S := q_arbAt_to_slot_sep (by fperm ha0S : (ArbAt stPi (aw + 40#64) vPi ⋆ _) mS)
      have hReg := hCollapseAw5 hG0 (by fperm ha1S)
      fguard; fsteps_straight
      exact hJ0 0#64 mS ⟨stS, Or.inl rfl, hwfS, hExt0S, fun _ => by fperm hReg,
        fun h => absurd h (by decide)⟩
  · rintro rfl hmPi
    have hExt0Pi := PoolState.Extends.trans hExt01 hExt1Pi
    have hPb := sep_mono (P' := WithDom (FmpzPolyAtCap stPi pSfPtr P allocP) dP)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1Pi h) (by fperm hmPi)
    have ha0S := q_arbAt_to_slot_sep (by fperm hPb :
      (ArbAt st1 aw (.ball (RatBall.point (B : Rat))) ⋆ _) mPi)
    have hReg := hCollapseAw5 hG0 (by fperm ha0S)
    fguard; fsteps_straight
    exact hJ0 0#64 mPi ⟨stPi, Or.inl rfl, hwfPi, hExt0Pi, fun _ => by fperm hReg,
      fun h => absurd h (by decide)⟩

theorem qqbar_aberth_isolate_all_wp (Γ : Env)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hCauchy : Γ.Has "qqbar_cauchy_bound_pow2" qqbarCauchyBoundPow2Spec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec)
    (hConstPi : Γ.Has "arb_const_pi" arbConstPiFullSpec)
    (hArbSetSi : Γ.Has "arb_set_si" arbSetSiFullSpec)
    (hArbDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hArbAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hSinCos : Γ.Has "arb_sin_cos" arbSinCosFullSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hEvalPoly : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hEvalDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbIsZero : Γ.Has "acb_is_zero" acbIsZeroFullSpec)
    (hAcbCZ : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbDiv : Γ.Has "acb_div" acbDivFullSpec)
    (hAcbZero : Γ.Has "acb_zero" acbZeroFullSpec)
    (hAcbSub : Γ.Has "acb_sub" acbSubFullSpec)
    (hAcbInv : Γ.Has "acb_inv" acbInvFullSpec)
    (hAcbAdd : Γ.Has "acb_add" acbAddFullSpec)
    (hAcbOne : Γ.Has "acb_one" acbOneFullSpec)
    (hAcbMul : Γ.Has "acb_mul" acbMulFullSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    (hKrawczyk : Γ.Has "qqbar_krawczyk_cert" qqbarKrawczykCertSpec)
    (hOverlaps : Γ.Has "acb_overlaps" acbOverlapsFullSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec) :
    ∀ xs m Q X, qqbarAberthIsolateAllSpec xs m Q X →
      Func.wp Γ qqbar_aberth_isolate_all.body xs m Q X := by
  rintro ⟨ctxPtr, boxesPtr, pSfPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, scrCap, st, P, allocP, dP, R, hwf, hPne, hm, hQ⟩
  dsimp only [Func.wp, qqbar_aberth_isolate_all, qqbar_aberth_isolate_all_body]
  obtain ⟨_, _, _, _, _, _, hAlLt, _, hPflat⟩ := fmpzPolyAtCap_unpack
    (withDom_elim (by fperm hm : (WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ _) m))
  have hPpos : 1 ≤ P.length := List.length_pos_iff.mpr hPne
  have hPlenLt : P.length < 2 ^ 58 := by omega
  have hldLen : loadVal m i64 (pSfPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
    loadVal_cell64 (by fperm hPflat)
  have hdEq : BitVec.ofNat 64 P.length - 1 = BitVec.ofNat 64 (P.length - 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1le : (1 : BitVec 64) ≤ BitVec.ofNat 64 P.length := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hPpos
    rw [BitVec.toNat_sub_of_le h1le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  fsteps_straight; refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
  fsteps_straight; rw [hdEq]
  let d : Nat := P.length - 1
  have hdBv : (BitVec.ofNat 64 d).toNat = d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hRet0 : Q (0#64, ()) m :=
    (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  fguard_ok hRet0 => hdNz
  fguard_ok hRet0 => hdLe64
  have hd1 : 1 ≤ d := by
    apply Classical.byContradiction; intro h; have h0 : d = 0 := by omega
    dsimp only [d] at h0; rw [h0] at hdNz; exact hdNz rfl
  have hd64 : d ≤ 64 := by rw [hdBv] at hdLe64; exact hdLe64
  have hPge2 : 2 ≤ P.length := by omega
  obtain ⟨hcap, hpos, hfit, hAcb0⟩ := arbCtxPtrs_to_acbCtx
    (by fperm hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  have hldPool : loadVal m i64 ctxPtr = some poolPtr :=
    loadVal_cell64 (by fperm [AcbCtxPtrs] hAcb0)
  have hldS0 : loadVal m i64 (ctxPtr + 8#64) = some scrPtr :=
    loadVal_cell64 (by fperm [AcbCtxPtrs] hAcb0)
  have hldC0 : loadVal m i64 (ctxPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
    loadVal_cell64 (by fperm [AcbCtxPtrs] hAcb0)
  have hd80 : BitVec.ofNat 64 d * 80 = BitVec.ofNat 64 (80 * d) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hdBv, BitVec.toNat_ofNat, show (80 : BitVec 64).toNat = 80 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hal80d : (((if (BitVec.ofNat 64 (80 * d)).toNat = 0 then 8
      else (BitVec.ofNat 64 (80 * d)).toNat) + 7) / 8) * 8 = 80 * d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnz : 80 * d ≠ 0 := by omega
    simp only [hnz, ↓reduceIte]; omega
  have hal640 : (((if (BitVec.ofNat 64 640).toNat = 0 then 8
      else (BitVec.ofNat 64 640).toNat) + 7) / 8) * 8 = 640 := by decide
  have hal200 : (((if (BitVec.ofNat 64 200).toNat = 0 then 8
      else (BitVec.ofNat 64 200).toNat) + 7) / 8) * 8 = 200 := by decide
  have hal48 : (((if (BitVec.ofNat 64 48).toNat = 0 then 8
      else (BitVec.ofNat 64 48).toNat) + 7) / 8) * 8 = 48 := by decide
  fsteps_straight; refine ⟨poolPtr, hldPool, ?_⟩
  fsteps_straight; refine ⟨scrPtr, hldS0, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 scrCap, hldC0, ?_⟩
  fsteps_straight; rw [hd80]
  have hm0' : (ArbCtxPtrs ctxPtr poolPtr st (scrPtr + BitVec.ofNat 64 0) (scrCap - 0) ⋆
      AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero]; exact hm
  refine ai_alloc_call hScrAlloc hcap hpos hfit (Nat.zero_le _) hal80d
    (by fperm hm0' : (ArbCtxPtrs ctxPtr poolPtr st (scrPtr + BitVec.ofNat 64 0) (scrCap - 0) ⋆ _) m)
    (fun pts u1 m1 hu1 hPtsT hm1 => ?_)
  fsteps_straight; rw [hd80]
  refine ai_alloc_call hScrAlloc hcap hpos hfit hu1 hal80d (by fperm hm1)
    (fun cands u2 m2 hu2 hCandsT hm2 => ?_)
  fsteps_straight; rw [show (8 : BitVec 64) * 80 = BitVec.ofNat 64 640 from by decide]
  refine ai_alloc_call hScrAlloc hcap hpos hfit hu2 hal640 (by fperm hm2)
    (fun w u3 m3 hu3 hWT hm3 => ?_)
  fsteps_straight; rw [show (5 : BitVec 64) * 40 = BitVec.ofNat 64 200 from by decide]
  refine ai_alloc_call hScrAlloc hcap hpos hfit hu3 hal200 (by fperm hm3)
    (fun aw u4 m4 hu4 hAwT hm4 => ?_)
  fsteps_straight; rw [show (3 : BitVec 64) * 16 = BitVec.ofNat 64 48 from by decide]
  refine ai_alloc_call hScrAlloc hcap hpos hfit hu4 hal48 (by fperm hm4)
    (fun mw u5 m5 hu5 hMwT hm5 => ?_)
  let uTot : Nat := 0 + u1 + u2 + u3 + u4 + u5
  obtain ⟨h1_5, h2_5, h3_5, hAcb5⟩ := arbCtxPtrs_to_acbCtx
    (by fperm hm5 :
      (ArbCtxPtrs ctxPtr poolPtr st (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆ _) m5)
  refine wp_call_spec hCauchy ?_; dsimp only [vals, Arg.val]
  refine ⟨st, P, allocP, dP, _, hwf, hPne, by fperm [AcbCtxPtrs] hAcb5,
    fun bndBi st1 m6 hwf1 hExt01 hbndRes hm6 => ?_⟩
  have hctx6 := acbCtxPtrs_to_arbCtx h1_5 h2_5 h3_5
    (by fperm [AcbCtxPtrs] hm6 :
      (AcbCtxPtrs ctxPtr poolPtr st1 (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆ _) m6)
  let AllOkGeom := AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5
  let okInv := AiOkInv ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
    scrCap allocP d u1 u2 u3 u4 u5 st P dP R
  let wpState := AiWpState ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
    scrCap allocP d u1 u2 u3 u4 u5 st P dP R
  have hCollapseAw5 : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
      AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 →
      (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
       ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆ PX) mX →
      (region scrPtr uTot ⋆ PX) mX := fun hG' h => ai_collapse_aw5 hcap hd64 hu5 hG' h
  have h40_1 : (1#64 : BitVec 64) * 40 = 40#64 := by decide
  refine wp_join_vars1 okInv ?_ ?_
  · rintro _ ok m7 hOk7
    refine wp_join_vars1 okInv ?_ ?_
    · rintro _ ok8 m8 hOk8
      refine wp_loop_vars2 (fun _ k => d - k.toNat) (fun okL k mL =>
        ∃ stL : PoolState, (okL = 0#64 ∨ okL = 1#64) ∧ k.toNat ≤ d ∧
          stL.Wf ∧ st.Extends stL ∧
          (okL = 0#64 →
            (ArbCtxPtrs ctxPtr poolPtr stL (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             region scrPtr uTot ⋆ AcbSlotsAt boxesPtr d ⋆
             WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mL) ∧
          (okL = 1#64 → ∃ (vAw0 vAw1 vAw2 : ArbVal) (ptsPre : List AcbVal),
            AllOkGeom ∧ ptsPre.length = k.toNat ∧
            (ArbCtxPtrs ctxPtr poolPtr stL (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             AcbArrayAt stL pts ptsPre ⋆
             AcbSlotsAt (pts + BitVec.ofNat 64 (80 * k.toNat)) (d - k.toNat) ⋆
             AcbSlotsAt cands d ⋆ region w 640 ⋆
             ArbAt stL aw vAw0 ⋆ ArbAt stL (aw + 40#64) vAw1 ⋆ ArbAt stL (aw + 80#64) vAw2 ⋆
             ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆
             AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mL))
        ?_ ?_
      · rintro _ okL k mL hBack ⟨stL, hokL01, hkLe, hwfL, hExt0L, hZ_L, hO_L⟩
        refine wp_join0 (fun mEx => wpState 0#64 okL mEx) ?_ ?_
        · intro _ mEx ⟨st9, Pscr9, _, hok901, hwf9, hExt09, _, hO9, hZ9, hm9⟩
          obtain ⟨_, _, _, hAcb9⟩ := arbCtxPtrs_to_acbCtx
            (by fperm hm9 :
              (ArbCtxPtrs ctxPtr poolPtr st9 (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆ _)
                mEx)
          refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
          refine ⟨st9, P, allocP, dP, _, hwf9, by fperm [AcbCtxPtrs] hAcb9, fun mb => ?_⟩
          dsimp only
          exact ai_wp_loop_wp hMagZero hEvalPoly hEvalDeriv hAcbIsZero hAcbCZ hAcbDiv
            hAcbZero hAcbSub hAcbInv hAcbAdd hAcbOne hAcbMul hArfGetMag hMagMax
            hKrawczyk hOverlaps hAcbSet hcap hpos hfit hd64 hdBv rfl hPge2 hu5
            hok901 hwf9 hExt09 hO9 hZ9 (by fperm hm9) hQ
        · intro _ hJ12
          exact ai_pts_init_step_wp hArbSetSi hArbMul hArbAdd hSinCos hMagZero
            hcap hpos hfit hd64 hdBv hu5 hokL01 hkLe hwfL hExt0L hZ_L hO_L hJ12 hBack
      · intro _ hJ
        obtain ⟨st8, hok801, hwf8, hExt08, hZ8, hO8⟩ := hOk8
        fsteps_straight
        refine hJ ok8 0#64 m8 ⟨st8, hok801, Nat.zero_le _, hwf8, hExt08, hZ8, fun h1 => ?_⟩
        obtain ⟨v0, v1, v2, hG, hm8⟩ := hO8 h1
        exact ⟨v0, v1, v2, [], hG, rfl, by
          simp only [AcbArrayAt, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.sub_zero]
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          fperm hm8⟩
    · intro _ hJ4
      obtain ⟨st7, hok701, hwf7, hExt07, hZ7, hO7⟩ := hOk7
      fguard_split hok7Nz hok7Z
      · have hok7_1 : ok = 1#64 := hok701.resolve_left hok7Nz
        obtain ⟨v0, v1, v2, hG, hm7⟩ := hO7 hok7_1
        fsteps_straight; rw [h40_1]
        refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
        refine ⟨st7, v1, _, hwf7,
          by unfold ArbUnaryPre; simp only [↓reduceIte]; fperm hm7,
          fun v1' m7a _ _ _ hm7a => ?_⟩
        unfold ArbUnaryRest at hm7a; simp only [↓reduceIte] at hm7a
        fsteps_straight; rw [h40_1]
        refine ai_arb_div_si_inplace_call hArbDivSi hwf7 (by fperm hm7a)
          (fun rcD st8 v1'' m8 _ hwf8 hExt78 => ⟨?_, ?_⟩)
        · rintro rfl hm8
          have hExt08 := PoolState.Extends.trans hExt07 hExt78
          have h8a := sep_mono (P' := ArbAt st8 aw v0) (fun _ h => q_arbAt_mono hExt78 h)
            (by fperm hm8)
          have h8b := sep_mono (P' := ArbAt st8 (aw + 80#64) v2) (fun _ h => q_arbAt_mono hExt78 h)
            (by fperm h8a)
          have h8c := sep_mono (P' := WithDom (FmpzPolyAtCap st8 pSfPtr P allocP) dP)
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt78 h) (by fperm h8b)
          fsteps_straight
          exact hJ4 1#64 m8 ⟨st8, Or.inr rfl, hwf8, hExt08, fun h => absurd h (by decide),
            fun _ => ⟨v0, v1'', v2, hG, by fperm h8c⟩⟩
        · rintro rfl hm8
          have hExt08 := PoolState.Extends.trans hExt07 hExt78
          have h8c := sep_mono (P' := WithDom (FmpzPolyAtCap st8 pSfPtr P allocP) dP)
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt78 h) (by fperm hm8)
          have ha0S := q_arbAt_to_slot_sep (by fperm h8c : (ArbAt st7 aw v0 ⋆ _) m8)
          have ha2S := q_arbAt_to_slot_sep (by fperm ha0S : (ArbAt st7 (aw + 80#64) v2 ⋆ _) m8)
          have hReg := hCollapseAw5 hG (by fperm ha2S)
          fsteps_straight
          exact hJ4 0#64 m8 ⟨st8, Or.inl rfl, hwf8, hExt08, fun _ => by fperm hReg,
            fun h => absurd h (by decide)⟩
      · fsteps_straight
        exact hJ4 ok m7 ⟨st7, hok701, hwf7, hExt07, hZ7, hO7⟩
  · intro _ hJ0
    exact ai_setup_ok_wp hArbSetZ hConstPi hArbSetSi hArbDivSi hcap hd64 hu5
      hwf1 hExt01 hPtsT hCandsT hWT hAwT hMwT hbndRes (by fperm hctx6) hJ0
end

end LeanQbe.T.Examples.Flint.Proofs
