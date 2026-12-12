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
  have hMerge5 : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
      (region (scrPtr + BitVec.ofNat 64 0) u1 ⋆
       region (scrPtr + BitVec.ofNat 64 (0 + u1)) u2 ⋆
       region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2)) u3 ⋆
       region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3)) u4 ⋆
       region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4)) u5 ⋆ PX) mX →
      (region scrPtr uTot ⋆ PX) mX := fun h => ai_merge5 hcap hu5 h
  have hCollapseAw5 : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
      AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 →
      (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
       ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆ PX) mX →
      (region scrPtr uTot ⋆ PX) mX := fun hG' h => ai_collapse_aw5 hcap hd64 hu5 hG' h
  have h40_1 : BitVec.signExtend 64 (1 : BitVec 32) * 40 = 40#64 := by decide
  have h40_2 : BitVec.signExtend 64 (2 : BitVec 32) * 40 = 80#64 := by decide
  unfold aiSetupOkExpr
  have hFail0 : okInv 0#64 m6 :=
    ⟨st1, Or.inl rfl, hwf1, hExt01, fun _ => by
      have hM := hMerge5 (by framecalc using hctx6 :
        (region (scrPtr + BitVec.ofNat 64 0) u1 ⋆
         region (scrPtr + BitVec.ofNat 64 (0 + u1)) u2 ⋆
         region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2)) u3 ⋆
         region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3)) u4 ⋆
         region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4)) u5 ⋆ _) m6)
      framecalc using hM,
      fun h => absurd h (by decide)⟩
  fbranch hptsNz hptsZ
  · fbranch hcandsNz hcandsZ
    · fbranch hwNz hwZ
      · fbranch hawNz hawZ
        · fbranch hmwNz hmwZ
          · fbranch hbndOk hbndOom
            · obtain ⟨e1, p1⟩ := hPtsT hptsNz
              obtain ⟨e2, p2⟩ := hCandsT hcandsNz
              obtain ⟨e3, p3⟩ := hWT hwNz
              obtain ⟨e4, p4⟩ := hAwT hawNz
              obtain ⟨e5, p5⟩ := hMwT hmwNz
              simp only [Nat.zero_add, BitVec.add_zero] at p1 p2 p3 p4 p5
              rw [e1] at p2 p3 p4 p5
              rw [e2] at p3 p4 p5
              rw [e3] at p4 p5
              rw [e4] at p5
              have hG0 : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 :=
                ⟨e1, p1, e2, p2, e3, p3, e4, p4, e5, p5⟩
              have hm6' := ai_split_init_regions hd64 e1 p1 e2 p2 e3 p3 e4 p4 e5 p5
                (by framecalc using hctx6 :
                  (ArbCtxPtrs ctxPtr poolPtr st1
                    (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
                    (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
                   region (scrPtr + BitVec.ofNat 64 0) u1 ⋆
                   region (scrPtr + BitVec.ofNat 64 (0 + u1)) u2 ⋆
                   region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2)) u3 ⋆
                   region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3)) u4 ⋆
                   region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4)) u5 ⋆
                   AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP ⋆ R) m6)
              rcases hbndRes with hoom | ⟨B, _, hBden⟩
              · exact absurd hoom hbndOk
              · refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
                refine ⟨st1, B, _, hwf1, hBden.1, by framecalc using hm6', fun m6a hm6a => ?_⟩
                fbranch hz0Nz hz0Z
                · wp_unfold; rw [h40_1]
                  refine wp_call_spec hConstPi ?_; dsimp only [vals, Arg.val]
                  refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 uTot, st1, scrCap - uTot, _, hwf1, by
                    decide,
                    by framecalc using hm6a, fun rcPi stPi vPi mPi _ hwfPi hExt1Pi => ⟨?_, ?_⟩⟩
                  · rintro rfl _ hmPi
                    have hExt0Pi := PoolState.Extends.trans hExt01 hExt1Pi
                    have hPa := sep_mono (P' := ArbAt stPi aw (.ball (RatBall.point (B : Rat))))
                      (fun _ h => q_arbAt_mono hExt1Pi h)
                      (by
                        framecalc using hmPi : (ArbAt st1 aw (.ball (RatBall.point (B : Rat))) ⋆
                        _) mPi)
                    have hPb := sep_mono (P' := WithDom (FmpzPolyAtCap stPi pSfPtr P allocP) dP)
                      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1Pi h)
                      (by
                        framecalc using hPa : (WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP ⋆
                        _) mPi)
                    fbranch hpiNz hpiZ
                    · wp_unfold; rw [h40_2]
                      refine ai_arb_set_si_call hArbSetSi hwfPi (by framecalc using hPb)
                        (fun rcS stS mS _ hwfS hExtPiS => ⟨?_, ?_⟩)
                      · rintro rfl hmS
                        have hExt0S := PoolState.Extends.trans hExt0Pi hExtPiS
                        have hSa := sep_mono (P' := ArbAt stS aw (.ball (RatBall.point (B : Rat))))
                          (fun _ h => q_arbAt_mono hExtPiS h)
                          (by
                            framecalc using hmS :
                            (ArbAt stPi aw (.ball (RatBall.point (B : Rat))) ⋆ _) mS)
                        have hSb := sep_mono (P' := ArbAt stS (aw + 40#64) vPi)
                          (fun _ h => q_arbAt_mono hExtPiS h)
                          (by framecalc using hSa : (ArbAt stPi (aw + 40#64) vPi ⋆ _) mS)
                        have hSc := sep_mono (P' := WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP)
                          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtPiS h)
                          (by
                            framecalc using hSb :
                            (WithDom (FmpzPolyAtCap stPi pSfPtr P allocP) dP ⋆ _) mS)
                        fbranch hsiNz hsiZ
                        · wp_unfold; rw [h40_2]
                          refine ai_arb_div_si_inplace_call hArbDivSi hwfS (by framecalc using hSc)
                            (fun rcD stD vAw2 mD _ hwfD hExtSD => ⟨?_, ?_⟩)
                          · rintro rfl hmD
                            have hExt0D := PoolState.Extends.trans hExt0S hExtSD
                            have hDa :=
                              sep_mono (P' := ArbAt stD aw (.ball (RatBall.point (B : Rat))))
                              (fun _ h => q_arbAt_mono hExtSD h)
                              (by
                                framecalc using hmD :
                                (ArbAt stS aw (.ball (RatBall.point (B : Rat))) ⋆ _) mD)
                            have hDb := sep_mono (P' := ArbAt stD (aw + 40#64) vPi)
                              (fun _ h => q_arbAt_mono hExtSD h)
                              (by framecalc using hDa : (ArbAt stS (aw + 40#64) vPi ⋆ _) mD)
                            have hDc :=
                              sep_mono (P' := WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP)
                              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtSD h)
                              (by
                                framecalc using hDb :
                                (WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP ⋆ _) mD)
                            fbranch hdvNz hdvZ
                            · exact hJ0 1#64 mD ⟨stD, Or.inr rfl, hwfD, hExt0D,
                                fun h => absurd h (by decide),
                                fun _ => ⟨.ball (RatBall.point (B : Rat)), vPi, vAw2,
                                  hG0, by framecalc using hDc⟩⟩
                            · exact absurd hdvZ (by decide)
                          · rintro rfl hmD
                            have hExt0D := PoolState.Extends.trans hExt0S hExtSD
                            have hDc :=
                              sep_mono (P' := WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP)
                              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtSD h)
                              (by
                                framecalc using hmD :
                                (WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP ⋆ _) mD)
                            have ha0S :=
                              q_arbAt_to_slot_sep (by
                              framecalc using hDc :
                              (ArbAt stS aw (.ball (RatBall.point (B : Rat))) ⋆ _) mD)
                            have ha1S :=
                              q_arbAt_to_slot_sep (by
                              framecalc using ha0S : (ArbAt stS (aw + 40#64) vPi ⋆ _) mD)
                            have hReg := hCollapseAw5 hG0 (by framecalc using ha1S :
                              (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
                               ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
                               ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆ _) mD)
                            fbranch hdvNz hdvZ
                            · exact absurd rfl hdvNz
                            · exact hJ0 0#64 mD ⟨stD, Or.inl rfl, hwfD, hExt0D,
                                fun _ => by framecalc using hReg, fun h => absurd h (by decide)⟩
                        · exact absurd hsiZ (by decide)
                      · rintro rfl hmS
                        have hExt0S := PoolState.Extends.trans hExt0Pi hExtPiS
                        have hSc := sep_mono (P' := WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP)
                          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtPiS h)
                          (by
                            framecalc using hmS :
                            (WithDom (FmpzPolyAtCap stPi pSfPtr P allocP) dP ⋆ _) mS)
                        have ha0S :=
                          q_arbAt_to_slot_sep (by
                          framecalc using hSc : (ArbAt stPi aw (.ball (RatBall.point (B : Rat))) ⋆
                          _) mS)
                        have ha1S :=
                          q_arbAt_to_slot_sep (by
                          framecalc using ha0S : (ArbAt stPi (aw + 40#64) vPi ⋆ _) mS)
                        have hReg := hCollapseAw5 hG0 (by framecalc using ha1S :
                          (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
                           ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
                           ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆ _) mS)
                        fbranch hsiNz hsiZ
                        · exact absurd rfl hsiNz
                        · exact hJ0 0#64 mS ⟨stS, Or.inl rfl, hwfS, hExt0S,
                            fun _ => by framecalc using hReg, fun h => absurd h (by decide)⟩
                    · exact absurd hpiZ (by decide)
                  · rintro rfl hmPi
                    have hExt0Pi := PoolState.Extends.trans hExt01 hExt1Pi
                    have hPb := sep_mono (P' := WithDom (FmpzPolyAtCap stPi pSfPtr P allocP) dP)
                      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1Pi h)
                      (by
                        framecalc using hmPi : (WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP ⋆
                        _) mPi)
                    have ha0S :=
                      q_arbAt_to_slot_sep (by
                      framecalc using hPb : (ArbAt st1 aw (.ball (RatBall.point (B : Rat))) ⋆
                      _) mPi)
                    have hReg := hCollapseAw5 hG0 (by framecalc using ha0S :
                      (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
                       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
                       ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆ _) mPi)
                    fbranch hpiNz hpiZ
                    · exact absurd rfl hpiNz
                    · exact hJ0 0#64 mPi ⟨stPi, Or.inl rfl, hwfPi, hExt0Pi,
                        fun _ => by framecalc using hReg, fun h => absurd h (by decide)⟩
                · exact absurd hz0Z (by decide)
            · exact hJ0 0#64 m6 hFail0
          · exact hJ0 0#64 m6 hFail0
        · exact hJ0 0#64 m6 hFail0
      · exact hJ0 0#64 m6 hFail0
    · exact hJ0 0#64 m6 hFail0
  · exact hJ0 0#64 m6 hFail0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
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
    (withDom_elim (by framecalc using hm : (WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ _) m))
  have hPpos : 1 ≤ P.length := List.length_pos_iff.mpr hPne
  have hPlenLt : P.length < 2 ^ 58 := by omega
  have hldLen : loadVal m i64 (pSfPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
    loadVal_cell64 (by framecalc using hPflat)
  have hdEq : BitVec.ofNat 64 P.length - 1 = BitVec.ofNat 64 (P.length - 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1le : (1 : BitVec 64) ≤ BitVec.ofNat 64 P.length := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hPpos
    rw [BitVec.toNat_sub_of_le h1le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
  rw [hdEq]
  let d : Nat := P.length - 1
  have hdBv : (BitVec.ofNat 64 d).toNat = d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fbranch hdZero hdNz
  · exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  · fbranch hdGt64 hdLe64
    · exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
    · have hd1 : 1 ≤ d := by
        apply Classical.byContradiction; intro h; have h0 : d = 0 := by omega
        dsimp only [d] at h0; rw [h0] at hdNz; exact hdNz rfl
      have hd64 : d ≤ 64 := by
        rw [hdBv, show (64 : BitVec 64).toNat = 64 from rfl] at hdLe64; exact hdLe64
      have hPge2 : 2 ≤ P.length := by omega
      obtain ⟨hcap, hpos, hfit, hAcb0⟩ := arbCtxPtrs_to_acbCtx
        (by framecalc using hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
      have hldPool : loadVal m i64 ctxPtr = some poolPtr := by
        unfold AcbCtxPtrs at hAcb0; exact loadVal_cell64 (by framecalc using hAcb0)
      have hldS0 : loadVal m i64 (ctxPtr + 8#64) = some scrPtr := by
        unfold AcbCtxPtrs at hAcb0; exact loadVal_cell64 (by framecalc using hAcb0)
      have hldC0 : loadVal m i64 (ctxPtr + 16#64) = some (BitVec.ofNat 64 scrCap) := by
        unfold AcbCtxPtrs at hAcb0; exact loadVal_cell64 (by framecalc using hAcb0)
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
      refine ⟨poolPtr, hldPool, scrPtr, hldS0, BitVec.ofNat 64 scrCap, hldC0, ?_⟩
      -- 5 scratch allocations: `pts`, `cands`, `w`, `aw`, `mw`
      rw [hd80]
      have hm0' : (ArbCtxPtrs ctxPtr poolPtr st (scrPtr + BitVec.ofNat 64 0) (scrCap - 0) ⋆
          AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero]; exact hm
      refine ai_alloc_call hScrAlloc hcap hpos hfit (Nat.zero_le _) hal80d
        (by
          framecalc using hm0' : (ArbCtxPtrs ctxPtr poolPtr st (scrPtr +
          BitVec.ofNat 64 0) (scrCap - 0) ⋆ _) m)
        (fun pts u1 m1 hu1 hPtsT hm1 => ?_)
      wp_unfold; rw [hd80]
      refine ai_alloc_call hScrAlloc hcap hpos hfit hu1 hal80d (by framecalc using hm1)
        (fun cands u2 m2 hu2 hCandsT hm2 => ?_)
      wp_unfold; rw [show (8 : BitVec 64) * 80 = BitVec.ofNat 64 640 from by decide]
      refine ai_alloc_call hScrAlloc hcap hpos hfit hu2 hal640 (by framecalc using hm2)
        (fun w u3 m3 hu3 hWT hm3 => ?_)
      wp_unfold; rw [show (5 : BitVec 64) * 40 = BitVec.ofNat 64 200 from by decide]
      refine ai_alloc_call hScrAlloc hcap hpos hfit hu3 hal200 (by framecalc using hm3)
        (fun aw u4 m4 hu4 hAwT hm4 => ?_)
      wp_unfold; rw [show (3 : BitVec 64) * 16 = BitVec.ofNat 64 48 from by decide]
      refine ai_alloc_call hScrAlloc hcap hpos hfit hu4 hal48 (by framecalc using hm4)
        (fun mw u5 m5 hu5 hMwT hm5 => ?_)
      let uTot : Nat := 0 + u1 + u2 + u3 + u4 + u5
      -- `bnd_bi = qqbar_cauchy_bound_pow2(pool, p_sf)`
      obtain ⟨h1_5, h2_5, h3_5, hAcb5⟩ := arbCtxPtrs_to_acbCtx
        (by framecalc using hm5 :
          (ArbCtxPtrs ctxPtr poolPtr st (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆ _) m5)
      unfold AcbCtxPtrs at hAcb5
      refine wp_call_spec hCauchy ?_; dsimp only [vals, Arg.val]
      refine ⟨st, P, allocP, dP, _, hwf, hPne, by framecalc using hAcb5,
        fun bndBi st1 m6 hwf1 hExt01 hbndRes hm6 => ?_⟩
      have hctx6 := acbCtxPtrs_to_arbCtx h1_5 h2_5 h3_5
        (by unfold AcbCtxPtrs; framecalc using hm6 :
          (AcbCtxPtrs ctxPtr poolPtr st1 (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆ _) m6)
      -- Join 1: `ok = (pts != 0 && ... && arb_div_si != 0) ? 1 : 0`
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
      have h40_1 : BitVec.signExtend 64 (1 : BitVec 32) * 40 = 40#64 := by decide
      refine wp_join_vars1 okInv ?_ ?_
      · -- After `ok` ternary: `if (ok != 0) { arb_mul_2exp_si; ok = arb_div_si; }`
        rintro _ ok m7 hOk7
        refine wp_join_vars1 okInv ?_ ?_
        · -- After `if (ok != 0)`: `while (k < d && ok != 0)` initializing `pts[0..d)`
          rintro _ ok8 m8 hOk8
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
                 AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆
                   R) mL)) ?_ ?_
          · -- Loop body of `while (k < d && ok != 0)`
            rintro _ okL k mL hBack ⟨stL, hokL01, hkLe, hwfL, hExt0L, hZ_L, hO_L⟩
            refine wp_join0 (fun mEx => wpState 0#64 okL mEx) ?_ ?_
            · -- Phase continuation
              intro _ mEx ⟨st9, Pscr9, _, hok901, hwf9, hExt09, _, hO9, hZ9, hm9⟩
              obtain ⟨h1_9, h2_9, h3_9, hAcb9⟩ := arbCtxPtrs_to_acbCtx
                (by framecalc using hm9 :
                  (ArbCtxPtrs ctxPtr poolPtr st9 (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                   (Pscr9 ⋆ AcbSlotsAt boxesPtr d ⋆
                     WithDom (FmpzPolyAtCap st9 pSfPtr P allocP) dP ⋆ R)) mEx)
              unfold AcbCtxPtrs at hAcb9
              refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
              refine ⟨st9, P, allocP, dP, _, hwf9, by framecalc using hAcb9, fun mb => ?_⟩
              -- Outer `while (ok != 0 && wp <= 768 && cert_all == 0)` (`J16(4)`: cert_all, ok, k,
              -- wp)
              dsimp only
              exact ai_wp_loop_wp hMagZero hEvalPoly hEvalDeriv hAcbIsZero hAcbCZ hAcbDiv
                hAcbZero hAcbSub hAcbInv hAcbAdd hAcbOne hAcbMul hArfGetMag hMagMax
                hKrawczyk hOverlaps hAcbSet hcap hpos hfit hd64 hdBv rfl hPge2 hu5
                hok901 hwf9 hExt09 hO9 hZ9 (by framecalc using hm9) hQ
            · intro _ hJ12
              exact ai_pts_init_step_wp hArbSetSi hArbMul hArbAdd hSinCos hMagZero
                hcap hpos hfit hd64 hdBv hu5 hokL01 hkLe hwfL hExt0L hZ_L hO_L hJ12 hBack
          · -- Entry to `pts` init loop `J8(2)`
            intro _ hJ
            obtain ⟨st8, hok801, hwf8, hExt08, hZ8, hO8⟩ := hOk8
            wp_unfold
            refine hJ ok8 0#64 m8 ⟨st8, hok801, Nat.zero_le _, hwf8, hExt08, hZ8, fun h1 => ?_⟩
            obtain ⟨v0, v1, v2, hG, hm8⟩ := hO8 h1
            exact ⟨v0, v1, v2, [], hG, rfl, by
              simp only [AcbArrayAt]
              framecalc using hm8⟩
        · -- Phase continuation
          intro _ hJ4
          obtain ⟨st7, hok701, hwf7, hExt07, hZ7, hO7⟩ := hOk7
          fbranch hok7Nz hok7Z
          · have hok7_1 : ok = 1#64 := by
              rcases hok701 with h0 | h1; exact absurd h0 hok7Nz; exact h1
            obtain ⟨v0, v1, v2, hG, hm7⟩ := hO7 hok7_1
            wp_unfold; rw [h40_1]
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st7, v1, _, hwf7, by
              unfold ArbUnaryPre; simp only [↓reduceIte]; framecalc using hm7,
              fun v1' m7a _ _ _ hm7a => ?_⟩
            unfold ArbUnaryRest at hm7a; simp only [↓reduceIte] at hm7a
            wp_unfold; rw [h40_1]
            refine ai_arb_div_si_inplace_call hArbDivSi hwf7 (by framecalc using hm7a)
              (fun rcD st8 v1'' m8 _ hwf8 hExt78 => ⟨?_, ?_⟩)
            · rintro rfl hm8
              have hExt08 := PoolState.Extends.trans hExt07 hExt78
              have h8a := sep_mono (P' := ArbAt st8 aw v0) (fun _ h => q_arbAt_mono hExt78 h)
                (by framecalc using hm8 : (ArbAt st7 aw v0 ⋆ _) m8)
              have h8b :=
                sep_mono (P' := ArbAt st8 (aw + 80#64) v2) (fun _ h => q_arbAt_mono hExt78 h)
                (by framecalc using h8a : (ArbAt st7 (aw + 80#64) v2 ⋆ _) m8)
              have h8c := sep_mono (P' := WithDom (FmpzPolyAtCap st8 pSfPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt78 h)
                (by framecalc using h8b : (WithDom (FmpzPolyAtCap st7 pSfPtr P allocP) dP ⋆ _) m8)
              exact hJ4 1#64 m8 ⟨st8, Or.inr rfl, hwf8, hExt08, fun h => absurd h (by decide),
                fun _ => ⟨v0, v1'', v2, hG, by framecalc using h8c⟩⟩
            · rintro rfl hm8
              have hExt08 := PoolState.Extends.trans hExt07 hExt78
              have h8c := sep_mono (P' := WithDom (FmpzPolyAtCap st8 pSfPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt78 h)
                (by framecalc using hm8 : (WithDom (FmpzPolyAtCap st7 pSfPtr P allocP) dP ⋆ _) m8)
              have ha0S := q_arbAt_to_slot_sep (by framecalc using h8c : (ArbAt st7 aw v0 ⋆ _) m8)
              have ha2S :=
                q_arbAt_to_slot_sep (by framecalc using ha0S : (ArbAt st7 (aw + 80#64) v2 ⋆ _) m8)
              have hReg := hCollapseAw5 hG
                (by framecalc using ha2S :
                  (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
                   ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
                   ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆ _) m8)
              exact hJ4 0#64 m8 ⟨st8, Or.inl rfl, hwf8, hExt08, fun _ => by framecalc using hReg,
                fun h => absurd h (by decide)⟩
          · exact hJ4 ok m7 ⟨st7, hok701, hwf7, hExt07, hZ7, hO7⟩
      · intro _ hJ0
        exact ai_setup_ok_wp hArbSetZ hConstPi hArbSetSi hArbDivSi hcap hd64 hu5
          hwf1 hExt01 hPtsT hCandsT hWT hAwT hMwT hbndRes (by framecalc using hctx6) hJ0
end

end LeanQbe.T.Examples.Flint.Proofs
