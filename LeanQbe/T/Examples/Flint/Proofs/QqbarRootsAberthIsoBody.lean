/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsAberthIsoStep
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
# FrameCalc WP Proof for `qqbar_aberth_isolate_all` (Fn 13) Loop Phases
(`Proofs/QqbarRootsAberthIsoBody.lean`)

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


/-! ## Loop Phases (4–7): Aberth `j`/`k`/`wp` Loops & Initial Points Loop -/

@[expose] def aiAberthJLoopExpr {rs : List Ty}
    (ctxPtr poolPtr pts w mw kI okI ewp wpr dBv : BitVec 64)
    (J38k : Cont [i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64]]) (fun Js_1 => Blocks.cons (fun p_33 =>
    Expr.group (sig := [[]]) (fun _Js_2 => Blocks.cons (fun _p_34 =>
    aiAberthUpdateExpr ctxPtr poolPtr pts w mw kI p_33.fst ewp wpr J38k) Blocks.nil) fun Js =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p_33.snd.fst, Arg.var dBv, ()) } fun p_34 =>
    Expr.jnz (Arg.var p_34.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_33.fst, Arg.imm 0, ()) } fun p_35 =>
    Expr.jnz (Arg.var p_35.fst) (Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_33.snd.fst, Arg.imm 1,
      ()) } fun p_36 =>
    Expr.jump Js_1.fst (Arg.var p.fst, Arg.var p_36.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_33.snd.fst, Arg.var kI, ()) } fun p_36 =>
    Expr.jnz (Arg.var p_36.fst) (Expr.group (sig := [[i64]]) (fun _Js_2 =>
    Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 4, ()) } fun p_37 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_37.fst, Arg.imm 80,
      ()) } fun p_38 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_38.fst,
      ()) } fun p_39 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kI, Arg.imm 80,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_33.snd.fst, Arg.imm 80,
      ()) } fun p_40 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p_40.fst,
      ()) } fun p_41 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_sub" (Arg.var ctxPtr,
    Arg.var p_39.fst, Arg.var p.fst, Arg.var p_41.fst, Arg.var ewp, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 0, ()))
    (Expr.group (sig := [[i64]]) (fun _Js_2 => Blocks.cons (fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 4, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero" (Arg.var poolPtr,
    Arg.var p.fst, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 5, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 4, ()) } fun p_42 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_42.fst, Arg.imm 80,
      ()) } fun p_43 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_43.fst,
      ()) } fun p_44 =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "acb_inv" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var p_44.fst, Arg.var ewp, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 0, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p_45 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_45.fst, Arg.imm 80,
      ()) } fun p_46 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_46.fst,
      ()) } fun p_47 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 5, ()) } fun p_48 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_48.fst, Arg.imm 80,
      ()) } fun p_49 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_49.fst,
      ()) } fun p_50 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_add" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var p_47.fst, Arg.var p_50.fst, Arg.var ewp, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 0, ()))
    (Expr.jump Js.fst (Arg.var p_33.fst, ()))))
    (Expr.jump Js.fst (Arg.var p_33.fst, ()))))
    (Expr.jump Js.fst (Arg.var p_33.fst, ()))) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var okI, Arg.imm 0, ())

set_option maxHeartbeats 600000 in
private theorem ai_aberth_j_loop_wp {rs : List Ty} {Γ : Env}
    (hAcbCZ : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbDiv : Γ.Has "acb_div" acbDivFullSpec)
    (hAcbSub : Γ.Has "acb_sub" acbSubFullSpec)
    (hAcbInv : Γ.Has "acb_inv" acbInvFullSpec)
    (hAcbAdd : Γ.Has "acb_add" acbAddFullSpec)
    (hAcbOne : Γ.Has "acb_one" acbOneFullSpec)
    (hAcbMul : Γ.Has "acb_mul" acbMulFullSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    {ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw kI okI ewp wpr : BitVec 64}
    {scrCap allocP d u1 u2 u3 u4 u5 : Nat} {st stDv : PoolState} {P : FmpzPoly}
    {ptsVs : List AcbVal} {vw2 : AcbVal} {vmI : Option Rat}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {mZ3 : Mem 64}
    {Q : Post rs} {X : XPost} {J38k : Cont [i64]}
    (hcap : scrCap < 2 ^ 58) (hd64 : d ≤ 64) (hdBv : (BitVec.ofNat 64 d).toNat = d)
    (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (hG : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5)
    (hptsLen : ptsVs.length = d) (hkINat : kI.toNat < d)
    (hkI80 : kI * 80 = BitVec.ofNat 64 (80 * kI.toNat))
    (hokI01 : okI = 0#64 ∨ okI = 1#64) (hokI1 : okI = 1#64)
    (hwfDv : stDv.Wf) (hExt0Dv : st.Extends stDv)
    (hmZ3 : (ArbCtxPtrs ctxPtr poolPtr stDv (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
      (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
      AcbArrayAt stDv pts ptsVs ⋆ AcbSlotsAt cands d ⋆
      AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆
      AcbAt stDv (w + 160#64) vw2 ⋆
      AcbAt stDv (w + 240#64) (.ball (RatBall.point 0), .ball (RatBall.point 0)) ⋆
      AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆
      AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64) ⋆
      region aw 200 ⋆ MagAt mw vmI ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
      AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stDv pSfPtr P allocP) dP ⋆ R) mZ3)
    (hJ38k : ∀ okN mN,
      AiKLoopInv ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
        scrCap allocP d (0 + u1 + u2 + u3 + u4 + u5) st P dP R okN kI mN → J38k (okN, ()) mN) :
    wp Γ Q X (aiAberthJLoopExpr ctxPtr poolPtr pts w mw kI okI ewp wpr
      (BitVec.ofNat 64 d) J38k) mZ3 := by
  let uTot : Nat := 0 + u1 + u2 + u3 + u4 + u5
  have h80_3 : BitVec.signExtend 64 (3 : BitVec 32) * 80 = 240#64 := by decide
  have h80_4 : BitVec.signExtend 64 (4 : BitVec 32) * 80 = 320#64 := by decide
  have h80_5 : BitVec.signExtend 64 (5 : BitVec 32) * 80 = 400#64 := by decide
  unfold aiAberthJLoopExpr
  refine wp_loop_vars2 (fun _ j => d - j.toNat)
    (fun okJ j mJ =>
      ∃ (stJ : PoolState) (vw3 : AcbVal),
        (okJ = 0#64 ∨ okJ = 1#64) ∧ j.toNat ≤ d ∧
        stJ.Wf ∧ st.Extends stJ ∧
        (ArbCtxPtrs ctxPtr poolPtr stJ
          (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
         AcbArrayAt stJ pts ptsVs ⋆ AcbSlotsAt cands d ⋆
         AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆
         AcbAt stJ (w + 160#64) vw2 ⋆
         (if okJ = 1#64 then AcbAt stJ (w + 240#64) vw3 else AcbSlot (w + 240#64)) ⋆
         AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆
         AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64) ⋆
         region aw 200 ⋆
         MagAt mw vmI ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
         AcbSlotsAt boxesPtr d ⋆
         WithDom (FmpzPolyAtCap stJ pSfPtr P allocP) dP ⋆ R) mJ) ?_ ?_
  · rintro _ okJ j mJ hBackJ
      ⟨stJ, vw3, hokJ01, hjLe, hwfJ, hExt0J, hmJ⟩
    refine wp_join0 (fun mAftJ =>
      ∃ (stJ' : PoolState) (vw3' : AcbVal),
        stJ'.Wf ∧ st.Extends stJ' ∧
        (ArbCtxPtrs ctxPtr poolPtr stJ'
          (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
         AcbArrayAt stJ' pts ptsVs ⋆ AcbSlotsAt cands d ⋆
         AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆
         AcbAt stJ' (w + 160#64) vw2 ⋆
         (if okJ = 1#64 then AcbAt stJ' (w + 240#64) vw3' else AcbSlot (w + 240#64)) ⋆
         AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆
         AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64) ⋆
         region aw 200 ⋆
         MagAt mw vmI ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
         AcbSlotsAt boxesPtr d ⋆
         WithDom (FmpzPolyAtCap stJ' pSfPtr P allocP) dP ⋆ R) mAftJ) ?_ ?_
    · -- `J44(0)`: `acb_one(w + 6)`, `w[6] = 1 - w[2]*w[3]`, `pts[k] -= w[2]/w[6]`, `mag_max`!
      intro _ mAftJ ⟨stJ', vw3', hwfJ', hExt0J', hmAftJ⟩
      exact ai_aberth_update_wp hAcbCZ hAcbDiv hAcbSub hAcbOne hAcbMul hArfGetMag
        hMagZero hMagMax hcap hd64 hu5 hG hptsLen hkINat hkI80 hokJ01 hwfJ' hExt0J'
        (by framecalc using hmAftJ) hJ38k
    · -- Condition of `j` loop `J40(2)`: `j < d && ok != 0`
      intro _ hJ44
      fbranch hjLt hjGe
      · fbranch hokJNz hokJZ
        · have hjNat : j.toNat < d := by rw [hdBv] at hjLt; exact hjLt
          have hokJ1 : okJ = 1#64 := by
            rcases hokJ01 with h0 | h1; exact absurd h0 hokJNz; exact h1
          simp only [hokJ1, ↓reduceIte] at hmJ
          -- `J46(1)` after `if (j != k)`
          refine wp_join_vars1 (fun okJ' mJ' =>
            ∃ (stJ' : PoolState) (vw3' : AcbVal),
              (okJ' = 0#64 ∨ okJ' = 1#64) ∧ stJ'.Wf ∧ st.Extends stJ' ∧
              (ArbCtxPtrs ctxPtr poolPtr stJ'
                (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
               AcbArrayAt stJ' pts ptsVs ⋆ AcbSlotsAt cands d ⋆
               AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆
               AcbAt stJ' (w + 160#64) vw2 ⋆
               (if okJ' = 1#64 then AcbAt stJ' (w + 240#64) vw3' else AcbSlot (w + 240#64)) ⋆
               AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆
               AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64) ⋆
               region aw 200 ⋆
               MagAt mw vmI ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
               AcbSlotsAt boxesPtr d ⋆
               WithDom (FmpzPolyAtCap stJ' pSfPtr P allocP) dP ⋆ R) mJ') ?_ ?_
          · rintro _ okJ' mJ' ⟨stJ', vw3', hokJ'01, hwfJ', hExt0J', hmJ'⟩
            have hj1 : (j + 1#64).toNat = j.toNat + 1 := q_bv64_add1_toNat (by omega)
            wp_unfold
            exact hBackJ okJ' (j + 1#64) mJ' (by rw [hj1]; omega)
              ⟨stJ', vw3', hokJ'01, by rw [hj1]; omega, hwfJ', hExt0J', hmJ'⟩
          · intro _ hJ46j
            fbranch hjkNe hjkEq
            · have hjkNat : kI.toNat ≠ j.toNat := fun heq =>
                hjkNe (BitVec.eq_of_toNat_eq heq.symm)
              have hj80 : j * 80 = BitVec.ofNat 64 (80 * j.toNat) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                  show (80 : BitVec 64).toNat = 80 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              obtain ⟨Rpts, hRmono, hReq⟩ := ai_acbArrayAt_split_ne (p := pts)
                (by omega : kI.toNat < ptsVs.length)
                (by omega : j.toNat < ptsVs.length) hjkNat
              rw [hReq stJ] at hmJ
              -- `J48(1)` after `if (acb_sub == 0) ok = 0 else ...`
              refine wp_join_vars1 (fun okJ' mJ' =>
                ∃ (stJ' : PoolState) (vw3' : AcbVal),
                  (okJ' = 0#64 ∨ okJ' = 1#64) ∧ stJ'.Wf ∧ st.Extends stJ' ∧
                  (ArbCtxPtrs ctxPtr poolPtr stJ'
                    (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                   AcbArrayAt stJ' pts ptsVs ⋆ AcbSlotsAt cands d ⋆
                   AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆
                   AcbAt stJ' (w + 160#64) vw2 ⋆
                   (if okJ' = 1#64 then AcbAt stJ' (w + 240#64) vw3' else AcbSlot (w + 240#64)) ⋆
                   AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆
                   AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64) ⋆
                   region aw 200 ⋆
                   MagAt mw vmI ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
                   AcbSlotsAt boxesPtr d ⋆
                   WithDom (FmpzPolyAtCap stJ' pSfPtr P allocP) dP ⋆ R) mJ') ?_ ?_
              · rintro _ okJ' mJ' hInv; exact hJ46j okJ' mJ' hInv
              · intro _ hJ48j
                wp_unfold; rw [h80_4, hkI80, hj80]
                refine ai_acb_bin_disj_call hAcbSub hwfJ (by framecalc using hmJ)
                  (fun rcSub stS vw4 mS' _ hwfS hExtJS => ⟨?_, ?_⟩)
                · rintro rfl hmS'
                  have hExt0S := PoolState.Extends.trans hExt0J hExtJS
                  have hs1 := sep_mono (P' := Rpts stS) (fun _ h => hRmono hExtJS _ h)
                    (by framecalc using hmS' : (Rpts stJ ⋆ _) mS')
                  have hPtsBack := ai_repack_eq (hReq stS)
                    (by framecalc using hs1 :
                      ((AcbAt stS (pts + BitVec.ofNat 64 (80 * kI.toNat)) (ptsVs[kI.toNat]'(by
                        omega)) ⋆
                        AcbAt stS (pts + BitVec.ofNat 64 (80 * j.toNat)) (ptsVs[j.toNat]'(by
                          omega)) ⋆
                        Rpts stS) ⋆
                      (ArbCtxPtrs ctxPtr poolPtr stS (scrPtr + BitVec.ofNat 64 uTot) (scrCap -
                        uTot) ⋆
                       AcbSlotsAt cands d ⋆ AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆
                       AcbAt stJ (w + 160#64) vw2 ⋆ AcbAt stJ (w + 240#64) vw3 ⋆
                       AcbAt stS (w + 320#64) vw4 ⋆ AcbSlot (w + 400#64) ⋆
                       AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64) ⋆
                       region aw 200 ⋆ MagAt mw vmI ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
                       AcbSlotsAt boxesPtr d ⋆
                       WithDom (FmpzPolyAtCap stJ pSfPtr P allocP) dP ⋆ R)) mS')
                  have hs2 := sep_mono (P' := AcbAt stS (w + 160#64) vw2)
                    (fun _ h => q_acbAt_mono hExtJS h)
                    (by framecalc using hPtsBack : (AcbAt stJ (w + 160#64) vw2 ⋆ _) mS')
                  have hs3 := sep_mono (P' := AcbAt stS (w + 240#64) vw3)
                    (fun _ h => q_acbAt_mono hExtJS h)
                    (by framecalc using hs2 : (AcbAt stJ (w + 240#64) vw3 ⋆ _) mS')
                  have hs4 := sep_mono (P' := WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP)
                    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtJS h)
                    (by
                      framecalc using hs3 : (WithDom (FmpzPolyAtCap stJ pSfPtr P allocP) dP ⋆
                      _) mS')
                  fbranch hsubZ hsubNz
                  · exact absurd hsubZ (by decide)
                  · -- `J50(1)` after `if (acb_contains_zero(w+4) == 0 && (inv || add)) ok = 0`
                    refine wp_join_vars1 (fun okJ' mJ' =>
                      ∃ (stJ' : PoolState) (vw3' : AcbVal),
                        (okJ' = 0#64 ∨ okJ' = 1#64) ∧ stJ'.Wf ∧ st.Extends stJ' ∧
                        (ArbCtxPtrs ctxPtr poolPtr stJ'
                          (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                         AcbArrayAt stJ' pts ptsVs ⋆ AcbSlotsAt cands d ⋆
                         AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆
                         AcbAt stJ' (w + 160#64) vw2 ⋆
                         (if okJ' =
                           1#64 then AcbAt stJ' (w + 240#64) vw3' else AcbSlot (w + 240#64)) ⋆
                         AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆
                         AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64) ⋆
                         region aw 200 ⋆
                         MagAt mw vmI ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
                         AcbSlotsAt boxesPtr d ⋆
                         WithDom (FmpzPolyAtCap stJ' pSfPtr P allocP) dP ⋆ R) mJ') ?_ ?_
                    · rintro _ okJ' mJ' hInv; exact hJ48j okJ' mJ' hInv
                    · intro _ hJ50j
                      wp_unfold; rw [h80_4]
                      refine ai_contains_zero_call hAcbCZ hwfS (by
                        framecalc using hs4) (fun cz4 _ => ?_)
                      fbranch hcz4Z hcz4Nz
                      · wp_unfold; rw [h80_5, h80_4]
                        refine ai_acb_inv_disj_call hAcbInv hwfS (by framecalc using hs4)
                          (fun rcInv stIv vw5 mIv _ hwfIv hExtSIv => ⟨?_, ?_⟩)
                        · rintro rfl hmIv
                          have hExt0Iv := PoolState.Extends.trans hExt0S hExtSIv
                          have hi1 := sep_mono (P' := AcbArrayAt stIv pts ptsVs)
                            (fun _ h => AcbArrayAt.mono hExtSIv h)
                            (by framecalc using hmIv : (AcbArrayAt stS pts ptsVs ⋆ _) mIv)
                          have hi2 := sep_mono (P' := AcbAt stIv (w + 160#64) vw2)
                            (fun _ h => q_acbAt_mono hExtSIv h)
                            (by framecalc using hi1 : (AcbAt stS (w + 160#64) vw2 ⋆ _) mIv)
                          have hi3 := sep_mono (P' := AcbAt stIv (w + 240#64) vw3)
                            (fun _ h => q_acbAt_mono hExtSIv h)
                            (by framecalc using hi2 : (AcbAt stS (w + 240#64) vw3 ⋆ _) mIv)
                          have hi4 :=
                            sep_mono (P' := WithDom (FmpzPolyAtCap stIv pSfPtr P allocP) dP)
                            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtSIv h)
                            (by
                              framecalc using hi3 :
                              (WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP ⋆ _) mIv)
                          have hw4S :=
                            q_acbAt_to_slot_sep (by
                            framecalc using hi4 : (AcbAt stIv (w + 320#64) vw4 ⋆ _) mIv)
                          fbranch hinvZ hinvNz
                          · exact absurd hinvZ (by decide)
                          · wp_unfold; rw [h80_3, h80_5]
                            refine ai_acb_bin_inplaceL_call hAcbAdd hwfIv (by framecalc using hw4S)
                              (fun rcAdd stA vw3' mA _ hwfA hExtIvA => ⟨?_, ?_⟩)
                            · rintro rfl hmA
                              have hExt0A := PoolState.Extends.trans hExt0Iv hExtIvA
                              have ha1 := sep_mono (P' := AcbArrayAt stA pts ptsVs)
                                (fun _ h => AcbArrayAt.mono hExtIvA h)
                                (by framecalc using hmA : (AcbArrayAt stIv pts ptsVs ⋆ _) mA)
                              have ha2 := sep_mono (P' := AcbAt stA (w + 160#64) vw2)
                                (fun _ h => q_acbAt_mono hExtIvA h)
                                (by framecalc using ha1 : (AcbAt stIv (w + 160#64) vw2 ⋆ _) mA)
                              have ha3 :=
                                sep_mono (P' := WithDom (FmpzPolyAtCap stA pSfPtr P allocP) dP)
                                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtIvA h)
                                (by
                                  framecalc using ha2 :
                                  (WithDom (FmpzPolyAtCap stIv pSfPtr P allocP) dP ⋆ _) mA)
                              have hw5S :=
                                q_acbAt_to_slot_sep (by
                                framecalc using ha3 : (AcbAt stA (w + 400#64) vw5 ⋆ _) mA)
                              fbranch haddZ haddNz
                              · exact absurd haddZ (by decide)
                              · exact hJ50j okJ mA ⟨stA, vw3', hokJ01, hwfA, hExt0A,
                                  by simp only [hokJ1, ↓reduceIte]; framecalc using hw5S⟩
                            · rintro rfl hmA
                              have hExt0A := PoolState.Extends.trans hExt0Iv hExtIvA
                              have ha1 := sep_mono (P' := AcbArrayAt stA pts ptsVs)
                                (fun _ h => AcbArrayAt.mono hExtIvA h)
                                (by framecalc using hmA : (AcbArrayAt stIv pts ptsVs ⋆ _) mA)
                              have ha2 := sep_mono (P' := AcbAt stA (w + 160#64) vw2)
                                (fun _ h => q_acbAt_mono hExtIvA h)
                                (by framecalc using ha1 : (AcbAt stIv (w + 160#64) vw2 ⋆ _) mA)
                              have ha3 :=
                                sep_mono (P' := WithDom (FmpzPolyAtCap stA pSfPtr P allocP) dP)
                                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtIvA h)
                                (by
                                  framecalc using ha2 :
                                  (WithDom (FmpzPolyAtCap stIv pSfPtr P allocP) dP ⋆ _) mA)
                              have hw5S :=
                                q_acbAt_to_slot_sep (by
                                framecalc using ha3 : (AcbAt stA (w + 400#64) vw5 ⋆ _) mA)
                              fbranch haddZ haddNz
                              · exact hJ50j 0#64 mA ⟨stA, (.indet, .indet), Or.inl rfl, hwfA,
                                  hExt0A,
                                  by simp only [show (0#64 : BitVec 64) ≠ 1#64 by
                                    decide, ↓reduceIte]
                                     framecalc using hw5S⟩
                              · exact absurd rfl haddNz
                        · rintro rfl hmIv
                          have hExt0Iv := PoolState.Extends.trans hExt0S hExtSIv
                          have hi1 := sep_mono (P' := AcbArrayAt stIv pts ptsVs)
                            (fun _ h => AcbArrayAt.mono hExtSIv h)
                            (by framecalc using hmIv : (AcbArrayAt stS pts ptsVs ⋆ _) mIv)
                          have hi2 := sep_mono (P' := AcbAt stIv (w + 160#64) vw2)
                            (fun _ h => q_acbAt_mono hExtSIv h)
                            (by framecalc using hi1 : (AcbAt stS (w + 160#64) vw2 ⋆ _) mIv)
                          have hi4 :=
                            sep_mono (P' := WithDom (FmpzPolyAtCap stIv pSfPtr P allocP) dP)
                            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtSIv h)
                            (by
                              framecalc using hi2 :
                              (WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP ⋆ _) mIv)
                          have hw3S :=
                            q_acbAt_to_slot_sep (by
                            framecalc using hi4 : (AcbAt stS (w + 240#64) vw3 ⋆ _) mIv)
                          have hw4S :=
                            q_acbAt_to_slot_sep (by
                            framecalc using hw3S : (AcbAt stIv (w + 320#64) vw4 ⋆ _) mIv)
                          fbranch hinvZ hinvNz
                          · exact hJ50j 0#64 mIv ⟨stIv, (.indet, .indet), Or.inl rfl, hwfIv,
                              hExt0Iv,
                              by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
                                 framecalc using hw4S⟩
                          · exact absurd rfl hinvNz
                      · have hw4S :=
                          q_acbAt_to_slot_sep (by
                          framecalc using hs4 : (AcbAt stS (w + 320#64) vw4 ⋆ _) mS')
                        exact hJ50j okJ mS' ⟨stS, vw3, hokJ01, hwfS, hExt0S,
                          by simp only [hokJ1, ↓reduceIte]; framecalc using hw4S⟩
                · rintro rfl hmS'
                  have hExt0S := PoolState.Extends.trans hExt0J hExtJS
                  have hs1 := sep_mono (P' := Rpts stS) (fun _ h => hRmono hExtJS _ h)
                    (by framecalc using hmS' : (Rpts stJ ⋆ _) mS')
                  have hPtsBack := ai_repack_eq (hReq stS)
                    (by framecalc using hs1 :
                      ((AcbAt stS (pts + BitVec.ofNat 64 (80 * kI.toNat)) (ptsVs[kI.toNat]'(by
                        omega)) ⋆
                        AcbAt stS (pts + BitVec.ofNat 64 (80 * j.toNat)) (ptsVs[j.toNat]'(by
                          omega)) ⋆
                        Rpts stS) ⋆
                      (ArbCtxPtrs ctxPtr poolPtr stS (scrPtr + BitVec.ofNat 64 uTot) (scrCap -
                        uTot) ⋆
                       AcbSlotsAt cands d ⋆ AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆
                       AcbAt stJ (w + 160#64) vw2 ⋆ AcbAt stJ (w + 240#64) vw3 ⋆
                       AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆
                       AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64) ⋆
                       region aw 200 ⋆ MagAt mw vmI ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
                       AcbSlotsAt boxesPtr d ⋆
                       WithDom (FmpzPolyAtCap stJ pSfPtr P allocP) dP ⋆ R)) mS')
                  have hs2 := sep_mono (P' := AcbAt stS (w + 160#64) vw2)
                    (fun _ h => q_acbAt_mono hExtJS h)
                    (by framecalc using hPtsBack : (AcbAt stJ (w + 160#64) vw2 ⋆ _) mS')
                  have hs4 := sep_mono (P' := WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP)
                    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtJS h)
                    (by
                      framecalc using hs2 : (WithDom (FmpzPolyAtCap stJ pSfPtr P allocP) dP ⋆
                      _) mS')
                  have hw3S :=
                    q_acbAt_to_slot_sep (by
                    framecalc using hs4 : (AcbAt stJ (w + 240#64) vw3 ⋆ _) mS')
                  fbranch hsubZ hsubNz
                  · exact hJ48j 0#64 mS' ⟨stS, (.indet, .indet), Or.inl rfl, hwfS, hExt0S,
                      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
                         framecalc using hw3S⟩
                  · exact absurd rfl hsubNz
            · exact hJ46j okJ mJ ⟨stJ, vw3, hokJ01, hwfJ, hExt0J,
                by simp only [hokJ1, ↓reduceIte]; exact hmJ⟩
        · exact hJ44 mJ ⟨stJ, vw3, hwfJ, hExt0J, hmJ⟩
      · exact hJ44 mJ ⟨stJ, vw3, hwfJ, hExt0J, hmJ⟩
  · intro _ hJ; wp_unfold
    exact hJ okI 0#64 mZ3 ⟨stDv, (.ball (RatBall.point 0), .ball (RatBall.point 0)),
      hokI01, Nat.zero_le _, hwfDv, hExt0Dv,
      by simp only [hokI1, ↓reduceIte]; framecalc using hmZ3⟩

@[expose] def aiAberthKLoopExpr {rs : List Ty}
    (ctxPtr poolPtr pSfPtr pts w mw okS ewp wpr dBv : BitVec 64)
    (JkExit : Cont [i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p.snd.fst, Arg.var dBv, ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_2 => Expr.jnz (Arg.var p_2.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.snd.fst, Arg.imm 80,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p_3.fst,
      ()) } fun p_4 =>
    Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_eval_poly_acb" (Arg.var ctxPtr, Arg.var w, Arg.var pSfPtr,
    Arg.var p_4.fst, Arg.var ewp, ()) fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_5.fst,
      Arg.imm 0, ()) } fun p_6 =>
    Expr.jnz (Arg.var p_6.fst) (Expr.jump JkExit (Arg.imm 0, Arg.var p.snd.fst, ()))
    (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_7 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_7.fst, Arg.imm 80,
      ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_8.fst,
      ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.snd.fst, Arg.imm 80,
      ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p_10.fst,
      ()) } fun p_11 =>
    Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_eval_poly_deriv_acb" (Arg.var ctxPtr, Arg.var p_9.fst,
    Arg.var pSfPtr, Arg.var p_11.fst, Arg.var ewp, ()) fun p_12 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_12.fst, Arg.imm 0, ()) } fun p_13 =>
    Expr.jnz (Arg.var p_13.fst) (Expr.jump JkExit (Arg.imm 0, Arg.var p.snd.fst, ()))
    (Expr.group (sig := [[i64]]) (fun _Js_1 => Blocks.cons (fun p_14 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.snd.fst, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js.fst (Arg.var p_14.fst, Arg.var p.fst, ())) Blocks.nil) fun Js =>
    Expr.call (as := [i64]) (bs := [i64]) "acb_is_zero" (Arg.var w, ()) fun p_14 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_14.fst, Arg.imm 0, ()) } fun p_15 =>
    Expr.jnz (Arg.var p_15.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_16 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_16.fst, Arg.imm 80,
      ()) } fun p_17 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_17.fst,
      ()) } fun p_18 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero" (Arg.var poolPtr,
    Arg.var p_18.fst, ()) fun p_19 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_19.fst, Arg.imm 0, ()) } fun p_20 =>
    Expr.jnz (Arg.var p_20.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_21.fst, Arg.imm 80,
      ()) } fun p_22 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_22.fst,
      ()) } fun p_23 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_24 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_24.fst, Arg.imm 80,
      ()) } fun p_25 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_25.fst,
      ()) } fun p_26 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_div" (Arg.var ctxPtr,
    Arg.var p_23.fst, Arg.var w, Arg.var p_26.fst, Arg.var ewp, ()) fun p_27 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_27.fst, Arg.imm 0, ()) } fun p_28 =>
    Expr.jnz (Arg.var p_28.fst) (Expr.jump JkExit (Arg.imm 0, Arg.var p.snd.fst, ()))
    (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p_29 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_29.fst, Arg.imm 80,
      ()) } fun p_30 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_30.fst,
      ()) } fun p_31 =>
    Expr.call (as := [i64]) (bs := []) "acb_zero" (Arg.var p_31.fst, ()) fun _p_32 =>
    aiAberthJLoopExpr ctxPtr poolPtr pts w mw p.snd.fst p.fst ewp wpr dBv Js.fst))
    (Expr.jump Js.fst (Arg.var p.fst, ()))) (Expr.jump Js.fst (Arg.var p.fst, ())))))
    (Expr.jump JkExit (Arg.var p.fst, Arg.var p.snd.fst, ())))
    (Expr.jump JkExit (Arg.var p.fst, Arg.var p.snd.fst, ()))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.var okS, Arg.imm 0, ())

theorem ai_aberth_k_loop_wp {rs : List Ty} {Γ : Env}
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
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    {ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw okS ewp wpr : BitVec 64}
    {scrCap allocP d u1 u2 u3 u4 u5 : Nat} {st stSw : PoolState} {P : FmpzPoly}
    {ptsVs0 : List AcbVal} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {mZ : Mem 64}
    {Q : Post rs} {X : XPost} {JkExit : Cont [i64, i64]}
    (hcap : scrCap < 2 ^ 58) (hd64 : d ≤ 64) (hdBv : (BitVec.ofNat 64 d).toNat = d)
    (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (hG : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5)
    (hptsLen0 : ptsVs0.length = d) (hokS1 : okS = 1#64)
    (hwfSw : stSw.Wf) (hExt0Sw : st.Extends stSw)
    (hmZ : (ArbCtxPtrs ctxPtr poolPtr stSw (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
      (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
      AcbArrayAt stSw pts ptsVs0 ⋆ AcbSlotsAt cands d ⋆
      AiWSlots8 w ⋆ region aw 200 ⋆
      MagAt mw (some 0) ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
      AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stSw pSfPtr P allocP) dP ⋆ R) mZ)
    (hJkExit : ∀ okK kK mK,
      AiKLoopInv ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
        scrCap allocP d (0 + u1 + u2 + u3 + u4 + u5) st P dP R okK kK mK → JkExit (okK, kK,
          ()) mK) :
    wp Γ Q X (aiAberthKLoopExpr ctxPtr poolPtr pSfPtr pts w mw okS ewp wpr
      (BitVec.ofNat 64 d) JkExit) mZ := by
  let uTot : Nat := 0 + u1 + u2 + u3 + u4 + u5
  let kLoopInv := AiKLoopInv ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
    scrCap allocP d uTot st P dP R
  have hCollapseSlots : ∀ {stX : PoolState} {PX : Mem 64 → Prop} {mX : Mem 64}
      {ptsVs : List AcbVal}, AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 →
      ptsVs.length = d →
      (AcbArrayAt stX pts ptsVs ⋆ AcbSlotsAt cands d ⋆ AiWSlots8 w ⋆
       region aw 200 ⋆ AiMwSlots3 mw ⋆ PX) mX → (region scrPtr uTot ⋆ PX) mX :=
    fun hG' hpl h => ai_collapse_slots hcap hd64 hu5 hG' hpl h
  have h80_1 : BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64 := by decide
  have h80_2 : BitVec.signExtend 64 (2 : BitVec 32) * 80 = 160#64 := by decide
  have h80_3 : BitVec.signExtend 64 (3 : BitVec 32) * 80 = 240#64 := by decide
  unfold aiAberthKLoopExpr
  refine wp_loop_vars2 (fun _ kI => d - kI.toNat)
    (fun okI kI mI => kI.toNat ≤ d ∧ kLoopInv okI kI mI) ?_ ?_
  · rintro _ okI kI mI hBackK ⟨hkILe, stI, vmI, hokI01, hwfI, hExt0I, hOkI, hZI⟩
    fbranch hkILt hkIGe
    · fbranch hokINz hokIZ
      · have hkINat : kI.toNat < d := by rw [hdBv] at hkILt; exact hkILt
        have hokI1 : okI = 1#64 := by
          rcases hokI01 with h0 | h1; exact absurd h0 hokINz; exact h1
        obtain ⟨ptsVs, hptsLen, hmI1⟩ := hOkI hokI1
        have hkI80 : kI * 80 = BitVec.ofNat 64 (80 * kI.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (80 : BitVec 64).toNat = 80 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hFailK : ∀ {stX : PoolState} {vmX : Option Rat} {ptsX : List AcbVal}
            {mX : Mem 64}, stX.Wf → st.Extends stX → ptsX.length = d →
            (ArbCtxPtrs ctxPtr poolPtr stX
              (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             AcbArrayAt stX pts ptsX ⋆ AcbSlotsAt cands d ⋆
             AiWSlots8 w ⋆ region aw 200 ⋆
             MagAt mw vmX ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
             AcbSlotsAt boxesPtr d ⋆
             WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R) mX →
            kLoopInv 0#64 kI mX := fun {stX vmX ptsX mX} hwfX hExtX hplX hmX => by
          have hmwS := sep_mono (P := MagAt mw vmX) (P' := MagSlot mw)
            (fun _ h => ai_magAt_to_slot h)
            (by framecalc using hmX : (MagAt mw vmX ⋆ _) mX)
          have hReg := hCollapseSlots hG hplX
            (by have h1 : (AcbArrayAt stX pts ptsX ⋆ AcbSlotsAt cands d ⋆ AiWSlots8 w ⋆
                  region aw 200 ⋆ AiMwSlots3 mw ⋆
                  (ArbCtxPtrs ctxPtr poolPtr stX
                    (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                   AcbSlotsAt boxesPtr d ⋆
                   WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R)) mX := by
                  unfold AiMwSlots3; framecalc using hmwS
                exact h1)
          exact ⟨stX, vmX, Or.inl rfl, hwfX, hExtX,
            fun h => absurd h (by decide), fun _ => by framecalc using hReg⟩
        -- Evaluate `w[0] = P(pts[k])` and `w[1] = P'(pts[k])`
        have hspK := ai_acbArrayAt_split_eq (st := stI) ptsVs pts kI.toNat (by omega)
        rw [hspK] at hmI1; unfold AiWSlots8 at hmI1
        wp_unfold; rw [hkI80]
        refine ai_eval_poly_ctx_call hEvalPoly hwfI (by framecalc using hmI1)
          (fun rcE stE vw0 mE _ hwfE hExtIE => ⟨?_, ?_⟩)
        · rintro rfl hmE
          have hExt0E := PoolState.Extends.trans hExt0I hExtIE
          have hmE1 := sep_mono (P' := AcbArrayAt stE pts (ptsVs.take kI.toNat))
            (fun _ h => AcbArrayAt.mono hExtIE h)
            (by framecalc using hmE : (AcbArrayAt stI pts (ptsVs.take kI.toNat) ⋆ _) mE)
          have hmE2 := sep_mono (P' := AcbArrayAt stE (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1)))
              (ptsVs.drop (kI.toNat + 1)))
            (fun _ h => AcbArrayAt.mono hExtIE h)
            (by framecalc using hmE1 : (AcbArrayAt stI (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1)))
              (ptsVs.drop (kI.toNat + 1)) ⋆ _) mE)
          fbranch he0Z he0Nz
          · exact absurd he0Z (by decide)
          · wp_unfold; rw [h80_1, hkI80]
            refine ai_eval_deriv_ctx_call hEvalDeriv hwfE (by framecalc using hmE2)
              (fun rcD stD vw1 mD _ hwfD hExtED => ⟨?_, ?_⟩)
            · rintro rfl hmD
              have hExt0D := PoolState.Extends.trans hExt0E hExtED
              have hmD1 := sep_mono (P' := AcbAt stD w vw0)
                (fun _ h => q_acbAt_mono hExtED h)
                (by framecalc using hmD : (AcbAt stE w vw0 ⋆ _) mD)
              have hmD2 := sep_mono (P' := AcbArrayAt stD pts (ptsVs.take kI.toNat))
                (fun _ h => AcbArrayAt.mono hExtED h)
                (by framecalc using hmD1 : (AcbArrayAt stE pts (ptsVs.take kI.toNat) ⋆ _) mD)
              have hmD3 :=
                sep_mono (P' := AcbArrayAt stD (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1)))
                  (ptsVs.drop (kI.toNat + 1)))
                (fun _ h => AcbArrayAt.mono hExtED h)
                (by
                  framecalc using hmD2 : (AcbArrayAt stE (pts +
                  BitVec.ofNat 64 (80 * (kI.toNat + 1)))
                  (ptsVs.drop (kI.toNat + 1)) ⋆ _) mD)
              have hPtsD :=
                ai_repack_split_at (st := stD) (p := pts) (vs := ptsVs) (i := kI.toNat) (by omega)
                (by framecalc using hmD3 :
                  (AcbArrayAt stD pts (ptsVs.take kI.toNat) ⋆
                   AcbAt stD (pts + BitVec.ofNat 64 (80 * kI.toNat)) (ptsVs[kI.toNat]'(by omega)) ⋆
                   AcbArrayAt stD (pts +
                     BitVec.ofNat 64 (80 * (kI.toNat + 1))) (ptsVs.drop (kI.toNat + 1)) ⋆ _) mD)
              fbranch he1Z he1Nz
              · exact absurd he1Z (by decide)
              · -- Join `J38(1)` after `if (acb_is_zero == 0 && acb_contains_zero == 0)`
                refine wp_join_vars1 (fun okN mN => kLoopInv okN kI mN) ?_ ?_
                · rintro _ okN mN hInvN
                  have hk1 : (kI + 1#64).toNat = kI.toNat + 1 :=
                    q_bv64_add1_toNat (by omega)
                  wp_unfold
                  exact hBackK okN (kI + 1#64) mN (by rw [hk1]; omega)
                    ⟨by rw [hk1]; omega, hInvN⟩
                · intro _ hJ38k
                  -- `acb_is_zero(w)`
                  refine wp_call_spec hAcbIsZero ?_; dsimp only [vals, Arg.val]
                  refine ⟨stD, vw0, _, hwfD, by framecalc using hPtsD, ?_⟩
                  fbranch hiz0 hizNz
                  · -- `acb_contains_zero(pool, w + 1)`
                    wp_unfold; rw [h80_1]
                    refine ai_contains_zero_call hAcbCZ hwfD (by framecalc using hPtsD)
                      (fun cz1 _ => ?_)
                    fbranch hcz1Z hcz1Nz
                    · -- `acb_div(ctx, w + 2, w, w + 1, ewp)`
                      wp_unfold; rw [h80_2, h80_1]
                      refine ai_acb_bin_disj_call hAcbDiv hwfD (by framecalc using hPtsD)
                        (fun rcDiv stDv vw2 mDv _ hwfDv hExtDDv => ⟨?_, ?_⟩)
                      · rintro rfl hmDv
                        have hExt0Dv := PoolState.Extends.trans hExt0D hExtDDv
                        have hmDv1 := sep_mono (P' := AcbArrayAt stDv pts ptsVs)
                          (fun _ h => AcbArrayAt.mono hExtDDv h)
                          (by framecalc using hmDv : (AcbArrayAt stD pts ptsVs ⋆ _) mDv)
                        have hmDv2 :=
                          sep_mono (P' := WithDom (FmpzPolyAtCap stDv pSfPtr P allocP) dP)
                          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtDDv h)
                          (by
                            framecalc using hmDv1 :
                            (WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ _) mDv)
                        have hw0S :=
                          q_acbAt_to_slot_sep (by
                          framecalc using hmDv2 : (AcbAt stDv w vw0 ⋆ _) mDv)
                        have hw1S :=
                          q_acbAt_to_slot_sep (by
                          framecalc using hw0S : (AcbAt stDv (w + 80#64) vw1 ⋆ _) mDv)
                        fbranch hdivZ hdivNz
                        · exact absurd hdivZ (by decide)
                        · -- `acb_zero(w + 3)`
                          wp_unfold; rw [h80_3]
                          refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
                          refine ⟨stDv, _, hwfDv, by framecalc using hw1S, fun mZ3 hmZ3 => ?_⟩
                          -- Inner `j` loop `J40(2)`: `(ok, j)` accumulating sum in `w[3]`
                          exact ai_aberth_j_loop_wp hAcbCZ hAcbDiv hAcbSub hAcbInv hAcbAdd hAcbOne
                            hAcbMul hArfGetMag hMagZero hMagMax hcap hd64 hdBv hu5 hG hptsLen hkINat
                              hkI80
                            hokI01 hokI1 hwfDv hExt0Dv (by framecalc using hmZ3) hJ38k
                      · rintro rfl hmDv
                        have hExt0Dv := PoolState.Extends.trans hExt0D hExtDDv
                        have hmDv1 := sep_mono (P' := AcbArrayAt stDv pts ptsVs)
                          (fun _ h => AcbArrayAt.mono hExtDDv h)
                          (by framecalc using hmDv : (AcbArrayAt stD pts ptsVs ⋆ _) mDv)
                        have hmDv2 :=
                          sep_mono (P' := WithDom (FmpzPolyAtCap stDv pSfPtr P allocP) dP)
                          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtDDv h)
                          (by
                            framecalc using hmDv1 :
                            (WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ _) mDv)
                        have hw0S :=
                          q_acbAt_to_slot_sep (by
                          framecalc using hmDv2 : (AcbAt stDv w vw0 ⋆ _) mDv)
                        have hw1S :=
                          q_acbAt_to_slot_sep (by
                          framecalc using hw0S : (AcbAt stDv (w + 80#64) vw1 ⋆ _) mDv)
                        fbranch hdivZ hdivNz
                        · exact hJkExit 0#64 kI mDv (hFailK hwfDv hExt0Dv hptsLen (by
                            unfold AiWSlots8; framecalc using hw1S))
                        · exact absurd rfl hdivNz
                    · have hw0S :=
                        q_acbAt_to_slot_sep (by framecalc using hPtsD : (AcbAt stD w vw0 ⋆ _) mD)
                      have hw1S :=
                        q_acbAt_to_slot_sep (by
                        framecalc using hw0S : (AcbAt stD (w + 80#64) vw1 ⋆ _) mD)
                      exact hJ38k okI mD ⟨stD, vmI, hokI01, hwfD, hExt0D,
                        fun _ => ⟨ptsVs, hptsLen, by unfold AiWSlots8; framecalc using hw1S⟩,
                        fun h0 => absurd h0 hokINz⟩
                  · have hw0S :=
                      q_acbAt_to_slot_sep (by framecalc using hPtsD : (AcbAt stD w vw0 ⋆ _) mD)
                    have hw1S :=
                      q_acbAt_to_slot_sep (by
                      framecalc using hw0S : (AcbAt stD (w + 80#64) vw1 ⋆ _) mD)
                    exact hJ38k okI mD ⟨stD, vmI, hokI01, hwfD, hExt0D,
                      fun _ => ⟨ptsVs, hptsLen, by unfold AiWSlots8; framecalc using hw1S⟩,
                      fun h0 => absurd h0 hokINz⟩
            · rintro rfl hmD
              have hExt0D := PoolState.Extends.trans hExt0E hExtED
              have hmD1 := sep_mono (P' := AcbArrayAt stD pts (ptsVs.take kI.toNat))
                (fun _ h => AcbArrayAt.mono hExtED h)
                (by framecalc using hmD : (AcbArrayAt stE pts (ptsVs.take kI.toNat) ⋆ _) mD)
              have hmD2 :=
                sep_mono (P' := AcbArrayAt stD (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1)))
                  (ptsVs.drop (kI.toNat + 1)))
                (fun _ h => AcbArrayAt.mono hExtED h)
                (by
                  framecalc using hmD1 : (AcbArrayAt stE (pts +
                  BitVec.ofNat 64 (80 * (kI.toNat + 1)))
                  (ptsVs.drop (kI.toNat + 1)) ⋆ _) mD)
              have hPtsD :=
                ai_repack_split_at (st := stD) (p := pts) (vs := ptsVs) (i := kI.toNat) (by omega)
                (by framecalc using hmD2 :
                  (AcbArrayAt stD pts (ptsVs.take kI.toNat) ⋆
                   AcbAt stD (pts + BitVec.ofNat 64 (80 * kI.toNat)) (ptsVs[kI.toNat]'(by omega)) ⋆
                   AcbArrayAt stD (pts +
                     BitVec.ofNat 64 (80 * (kI.toNat + 1))) (ptsVs.drop (kI.toNat + 1)) ⋆ _) mD)
              have hw0S := q_acbAt_to_slot_sep (by framecalc using hPtsD : (AcbAt stE w vw0 ⋆ _) mD)
              fbranch he1Z he1Nz
              · exact hJkExit 0#64 kI mD (hFailK hwfD hExt0D hptsLen (by
                  unfold AiWSlots8; framecalc using hw0S))
              · exact absurd rfl he1Nz
        · rintro rfl hmE
          have hExt0E := PoolState.Extends.trans hExt0I hExtIE
          have hmE1 := sep_mono (P' := AcbArrayAt stE pts (ptsVs.take kI.toNat))
            (fun _ h => AcbArrayAt.mono hExtIE h)
            (by framecalc using hmE : (AcbArrayAt stI pts (ptsVs.take kI.toNat) ⋆ _) mE)
          have hmE2 := sep_mono (P' := AcbArrayAt stE (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1)))
              (ptsVs.drop (kI.toNat + 1)))
            (fun _ h => AcbArrayAt.mono hExtIE h)
            (by framecalc using hmE1 : (AcbArrayAt stI (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1)))
              (ptsVs.drop (kI.toNat + 1)) ⋆ _) mE)
          have hPtsE :=
            ai_repack_split_at (st := stE) (p := pts) (vs := ptsVs) (i := kI.toNat) (by omega)
            (by framecalc using hmE2 :
              (AcbArrayAt stE pts (ptsVs.take kI.toNat) ⋆
               AcbAt stE (pts + BitVec.ofNat 64 (80 * kI.toNat)) (ptsVs[kI.toNat]'(by omega)) ⋆
               AcbArrayAt stE (pts +
                 BitVec.ofNat 64 (80 * (kI.toNat + 1))) (ptsVs.drop (kI.toNat + 1)) ⋆ _) mE)
          fbranch he0Z he0Nz
          · exact hJkExit 0#64 kI mE (hFailK hwfE hExt0E hptsLen (by
              unfold AiWSlots8; framecalc using hPtsE))
          · exact absurd rfl he0Nz
      · exact hJkExit okI kI mI ⟨stI, vmI, hokI01, hwfI, hExt0I, hOkI, hZI⟩
    · exact hJkExit okI kI mI ⟨stI, vmI, hokI01, hwfI, hExt0I, hOkI, hZI⟩
  · intro _ hJ; wp_unfold
    exact hJ okS 0#64 mZ ⟨Nat.zero_le _, stSw, some 0, Or.inr hokS1, hwfSw, hExt0Sw,
      fun _ => ⟨ptsVs0, hptsLen0, by framecalc using hmZ⟩,
      fun h => absurd h (by rw [hokS1]; decide)⟩

@[expose] def aiWpLoopExpr (ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w _aw mw
    okL k mb scrCapBv dBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var dBv,
              ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mb, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 32,
      ()) } fun p => Expr.group (sig := [[i64, i64, i64, i64]]) (fun Js =>
    Blocks.cons (fun p_1 => Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p =>
    Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun _p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ctxPtr, Arg.imm 8,
      ()) } fun p => Expr.store (t := i64) (Arg.var scrPtr) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ctxPtr, Arg.imm 16,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var scrCapBv) (Arg.var p.fst)
    (Expr.ret (Arg.var p_1.fst, ())))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_1.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var dBv, ()) } fun p_2 => Expr.jnz (Arg.var p_2.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var boxesPtr, Arg.var p_3.fst,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cands, Arg.var p_5.fst,
      ()) } fun p_6 =>
    Expr.call (as := [i64, i64]) (bs := []) "acb_set" (Arg.var p_4.fst, Arg.var p_6.fst,
    ()) fun _p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js_1.fst (Arg.var p.fst, ()))
    (Expr.jump Js.fst (Arg.var p.fst, ()))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ()))
    (Expr.jump Js.fst (Arg.var p_1.snd.snd.fst, ()))) Blocks.nil) fun Js_1 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_1.snd.fst, Arg.imm 0, ()) } fun p_2 =>
    Expr.jnz (Arg.var p_2.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
      args := (Arg.var p_1.snd.snd.snd.fst, Arg.imm 768, ()) } fun p_3 =>
    Expr.jnz (Arg.var p_3.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_1.fst,
      Arg.imm 0, ()) } fun p_4 =>
    Expr.jnz (Arg.var p_4.fst) (Expr.group (sig := [[i64]]) (fun _Js_2 => Blocks.cons (fun p =>
    Expr.group (sig := [[i64, i64, i64, i64]]) (fun _Js_3 => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.snd.snd.snd.fst,
      Arg.imm 2, ()) } fun p_5 =>
    Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, Arg.var p_5.fst,
    ())) Blocks.nil) fun Js => Expr.group (sig := [[i64, i64, i64]]) (fun Js_3 =>
    Blocks.cons (fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p_5.snd.snd.fst, Arg.imm 64, ()) } fun p_6 =>
    Expr.jnz (Arg.var p_6.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_5.fst,
      Arg.imm 0, ()) } fun p_7 =>
    Expr.jnz (Arg.var p_7.fst)
    (Expr.call (as := [i64]) (bs := []) "mag_zero" (Arg.var mw, ()) fun _p_8 =>
    Expr.group (sig := [[i64, i64]]) (fun _Js_4 => Blocks.cons (fun p =>
    Expr.group (sig := [[i64, i64]]) (fun _Js => Blocks.cons (fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_5.snd.snd.fst, Arg.imm 1,
      ()) } fun p_10 =>
    Expr.jump Js_3.fst (Arg.var p.fst, Arg.var p_9.snd.fst, Arg.var p_10.fst,
    ())) Blocks.nil) fun Js_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_9 =>
    Expr.jnz (Arg.var p_9.fst) (Expr.group (sig := [[]]) (fun _Js_6 =>
    Blocks.cons (fun _p_10 =>
    aiKrawczykCertExpr ctxPtr pSfPtr pts cands p.fst p_1.fst p_5.snd.snd.fst
    p_1.snd.snd.snd.fst dBv Js_5.fst Js.fst) Blocks.nil) fun Js =>
    Expr.load i64 (Arg.var mw) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var ld,
      Arg.imm 0, ()) } fun p_10 =>
    Expr.jnz (Arg.var p_10.fst) (Expr.jump Js.fst ()) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mw, Arg.imm 8,
      ()) } fun p_11 => Expr.load i64 (Arg.var p_11.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.lshr i64, args := (Arg.var p_1.snd.snd.snd.fst,
      Arg.imm 1, ()) } fun p_12 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p_13.fst, Arg.var p_12.fst,
      ()) } fun p_14 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.sle i64 Ty.bool rfl, args := (Arg.var ld,
      Arg.var p_14.fst, ()) } fun p_15 =>
    Expr.jnz (Arg.var p_15.fst) (Expr.jump Js.fst ()) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_5.snd.snd.fst, Arg.imm 63, ()) } fun p_16 =>
    Expr.jnz (Arg.var p_16.fst) (Expr.jump Js.fst ())
    (Expr.jump Js_5.fst (Arg.var p_1.fst, Arg.var p.snd.fst, ())))))
    (Expr.jump Js_5.fst (Arg.var p_1.fst, Arg.var p.snd.fst, ()))) Blocks.nil) fun Js =>
    aiAberthKLoopExpr ctxPtr poolPtr pSfPtr pts w mw p_5.fst p.fst p_1.snd.snd.snd.fst dBv
    Js.fst)
    (Expr.jump Js.fst (Arg.var p_1.fst, Arg.var p_5.fst, Arg.var p_5.snd.fst,
    Arg.var p_5.snd.snd.fst, ())))
    (Expr.jump Js.fst (Arg.var p_1.fst, Arg.var p_5.fst, Arg.var p_5.snd.fst,
    Arg.var p_5.snd.snd.fst, ()))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.var p_1.snd.fst, Arg.var p_1.snd.snd.fst, Arg.imm 0,
    ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_1.snd.snd.snd.fst,
      Arg.var p.fst, ()) } fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
      args := (Arg.var p_5.fst, Arg.imm 65536, ()) } fun p_6 =>
    Expr.jnz (Arg.var p_6.fst) (Expr.jump Js.fst (Arg.imm 65536, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_1.snd.snd.snd.fst,
      Arg.var p.fst, ()) } fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ()))) (Expr.jump Js_1.fst ()))
    (Expr.jump Js_1.fst ())) (Expr.jump Js_1.fst ())) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, Arg.var okL, Arg.var k, Arg.imm 96, ())

theorem ai_wp_loop_wp {Γ : Env}
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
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
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw okL k mb : BitVec 64}
    {scrCap allocP d u1 u2 u3 u4 u5 : Nat} {st st9 : PoolState} {P : FmpzPoly}
    {Pscr9 : Mem 64 → Prop} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {mEx : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap : scrCap < 2 ^ 58) (hpos : 0 < scrPtr.toNat) (hfit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hd64 : d ≤ 64) (hdBv : (BitVec.ofNat 64 d).toNat = d)
    (hdDef : d = P.length - 1) (hPge2 : 2 ≤ P.length)
    (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (hok901 : okL = 0#64 ∨ okL = 1#64) (hwf9 : st9.Wf) (hExt09 : st.Extends st9)
    (hO9 : 0#64 = 0#64 → okL = 1#64 → AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 ∧
      ∃ (ptsVs : List AcbVal), ptsVs.length = d ∧
        (∀ mS, Pscr9 mS → (AcbArrayAt st9 pts ptsVs ⋆ AcbSlotsAt cands d ⋆
          AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw) mS))
    (hZ9 : 0#64 = 0#64 → okL = 0#64 → ∀ mS, Pscr9 mS →
      region scrPtr (0 + u1 + u2 + u3 + u4 + u5) mS)
    (hm9 : (ArbCtxPtrs ctxPtr poolPtr st9 (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
      (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
      Pscr9 ⋆ AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap st9 pSfPtr P allocP) dP ⋆ R) mEx)
    (hQ : AiIsoPost ctxPtr poolPtr scrPtr boxesPtr pSfPtr scrCap allocP st P dP R Q) :
    wp Γ Q X (aiWpLoopExpr ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
      okL k mb (BitVec.ofNat 64 scrCap) (BitVec.ofNat 64 d)) mEx := by
  let uTot : Nat := 0 + u1 + u2 + u3 + u4 + u5
  let wpState := AiWpState ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
    scrCap allocP d u1 u2 u3 u4 u5 st P dP R
  have hCollapseAll : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
      u1 = 80 * d → pts = scrPtr → u2 = 80 * d → cands = scrPtr + BitVec.ofNat 64 (80 * d) →
      u3 = 640 → w = scrPtr + BitVec.ofNat 64 (80 * d + 80 * d) →
      u4 = 200 → aw = scrPtr + BitVec.ofNat 64 (80 * d + 80 * d + 640) →
      u5 = 48 → mw = scrPtr + BitVec.ofNat 64 (80 * d + 80 * d + 640 + 200) →
      (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
       region aw 200 ⋆ region mw 48 ⋆ PX) mX → (region scrPtr uTot ⋆ PX) mX :=
    fun e1 p1 e2 p2 e3 p3 e4 p4 e5 p5 h =>
      ai_collapse_all hcap hd64 hu5 ⟨e1, p1, e2, p2, e3, p3, e4, p4, e5, p5⟩ h
  have hCollapseSlots : ∀ {stX : PoolState} {PX : Mem 64 → Prop} {mX : Mem 64}
      {ptsVs : List AcbVal}, AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 →
      ptsVs.length = d →
      (AcbArrayAt stX pts ptsVs ⋆ AcbSlotsAt cands d ⋆ AiWSlots8 w ⋆
       region aw 200 ⋆ AiMwSlots3 mw ⋆ PX) mX → (region scrPtr uTot ⋆ PX) mX :=
    fun hG' hpl h => ai_collapse_slots hcap hd64 hu5 hG' hpl h
  unfold aiWpLoopExpr
  refine wp_loop_vars4 (fun _ _ _ wpr => 1536 - wpr.toNat)
    (fun certAll okW _ wpr mW =>
      96 ≤ wpr.toNat ∧ wpr.toNat ≤ 1536 ∧ wpState certAll okW mW) ?_ ?_
  · -- Body of outer `wp` loop (`J16`)
    rintro _ certAll okW kW wpr mW hBackWp ⟨hwpLo, hwpHi, hWpSt⟩
    refine wp_join0 (fun mDone => wpState certAll okW mDone) ?_ ?_
    · -- Exit of `wp` loop (`J20`): `if (cert_all != 0)` copy `cands` -> `boxes_out`, restore!
      intro _ mDone ⟨stD, PscrD, hca01, hokD01, hwfD, hExt0D, hCertD, hOkD, hZ_D, hmD⟩
      refine wp_join_vars1 (fun _ mFin =>
        ∃ (stF : PoolState), stF.Wf ∧ st.Extends stF ∧
          (certAll = 1#64 → ∃ (boxes : List AcbVal) (zs : List CComplex),
            AiCertCands P d boxes zs ∧
            (ArbCtxPtrs ctxPtr poolPtr stF (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             region scrPtr uTot ⋆ AcbArrayAt stF boxesPtr boxes ⋆
             WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R) mFin) ∧
          (certAll = 0#64 →
            (ArbCtxPtrs ctxPtr poolPtr stF (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             region scrPtr uTot ⋆ AcbSlotsAt boxesPtr d ⋆
             WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R) mFin)) ?_ ?_
      · rintro _ _ mFin ⟨stF, hwfF, hExt0F, hC1, hC0⟩
        rcases hca01 with rfl | rfl
        · have hm0 := hC0 rfl
          obtain ⟨hs1, hs2, hmRest⟩ := arbCtxPtrs_restore_region hcap hpos hfit hu5
            (by framecalc using hm0 :
              (ArbCtxPtrs ctxPtr poolPtr stF (scrPtr + BitVec.ofNat 64 uTot)
                (scrCap - uTot) ⋆ region scrPtr uTot ⋆ _) mFin)
          wp_unfold; refine ⟨hs1, hs2, ?_⟩
          exact (hQ 0#64 stF _ (Or.inl rfl) hwfF hExt0F).2 rfl
            (by framecalc using hmRest)
        · obtain ⟨boxes, zs, ⟨hbl, hzl, hcert, hdisj⟩, hm1⟩ := hC1 rfl
          obtain ⟨hs1, hs2, hmRest⟩ := arbCtxPtrs_restore_region hcap hpos hfit hu5
            (by framecalc using hm1 :
              (ArbCtxPtrs ctxPtr poolPtr stF (scrPtr + BitVec.ofNat 64 uTot)
                (scrCap - uTot) ⋆ region scrPtr uTot ⋆ _) mFin)
          wp_unfold; refine ⟨hs1, hs2, ?_⟩
          exact (hQ 1#64 stF _ (Or.inr rfl) hwfF hExt0F).1 rfl boxes zs (by omega)
            (by omega) hPge2 hcert hdisj (by framecalc using hmRest)
      · intro _ hJfin
        fbranch hcaNz hcaZ
        · have hca1 : certAll = 1#64 := by
            rcases hca01 with h0 | h1; exact absurd h0 hcaNz; exact h1
          obtain ⟨hG, candBoxes, zs, hCert, hPscr⟩ := hCertD hca1
          have hmD' := sep_mono (P := PscrD) hPscr
            (by framecalc using hmD : (PscrD ⋆ _) mDone)
          refine wp_loop_vars1 (fun kC => d - kC.toNat) (fun kC mC =>
            kC.toNat ≤ d ∧
            (ArbCtxPtrs ctxPtr poolPtr stD (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             AcbArrayAt stD boxesPtr (candBoxes.take kC.toNat) ⋆
             AcbSlotsAt (boxesPtr + BitVec.ofNat 64 (80 * kC.toNat)) (d - kC.toNat) ⋆
             AcbArrayAt stD cands candBoxes ⋆ region pts (80 * d) ⋆
             region w 640 ⋆ region aw 200 ⋆ region mw 48 ⋆
             WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ R) mC) ?_ ?_
          · rintro _ kC mC hBackC ⟨hkCLe, hmC⟩
            have hcandLen : candBoxes.length = d := hCert.1
            fbranch hkCLt hkCGe
            · have hkCNat : kC.toNat < d := by rw [hdBv] at hkCLt; exact hkCLt
              have hkC80 : kC * 80 = BitVec.ofNat 64 (80 * kC.toNat) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                  show (80 : BitVec 64).toNat = 80 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              have hsp := ai_acbArrayAt_split_eq (st := stD) candBoxes cands kC.toNat (by omega)
              rw [hsp] at hmC
              have hsl : AcbSlotsAt (boxesPtr + BitVec.ofNat 64 (80 * kC.toNat))
                  (d - kC.toNat) =
                  (AcbSlot (boxesPtr + BitVec.ofNat 64 (80 * kC.toNat)) ⋆
                   AcbSlotsAt (boxesPtr + BitVec.ofNat 64 (80 * (kC.toNat + 1)))
                     (d - (kC.toNat + 1))) := by
                have hdk : d - kC.toNat = (d - (kC.toNat + 1)) + 1 := by omega
                conv => lhs; rw [hdk]
                change AcbSlot (boxesPtr + BitVec.ofNat 64 (80 * kC.toNat)) ⋆
                  AcbSlotsAt (boxesPtr + BitVec.ofNat 64 (80 * kC.toNat) + 80#64)
                    (d - (kC.toNat + 1)) = _
                rw [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
                  ← BitVec.ofNat_add,
                  show 80 * kC.toNat + 80 = 80 * (kC.toNat + 1) by omega]
              rw [hsl] at hmC
              wp_unfold; rw [hkC80]
              refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
              refine ⟨stD, candBoxes[kC.toNat]'(by omega), _, hwfD,
                by framecalc using hmC, fun mC' hmC' => ?_⟩
              have hbk1 : (kC + 1#64).toNat = kC.toNat + 1 := q_bv64_add1_toNat (by omega)
              have hTake1 : candBoxes.take (kC.toNat + 1) =
                  candBoxes.take kC.toNat ++ [candBoxes[kC.toNat]'(by omega)] :=
                List.take_succ_eq_append_getElem (by omega)
              have hArr1 := (acbArrayAt_append_one (st := stD)
                (vs := candBoxes.take kC.toNat)
                (v := candBoxes[kC.toNat]'(by omega))
                (p := boxesPtr) (m := mC')).mp (by
                  rw [List.length_take, Nat.min_eq_left (by omega)]
                  framecalc using hmC')
              rw [← hTake1] at hArr1
              have hCandBack := (acbArrayAt_split_at (st := stD) candBoxes cands kC.toNat
                (by omega) (m := mC')).mpr (by framecalc using hArr1)
              exact hBackC (kC + 1#64) mC' (by rw [hbk1]; omega)
                ⟨by rw [hbk1]; omega, by rw [hbk1]; framecalc using hCandBack⟩
            · have hkCEq : kC.toNat = d := by rw [hdBv] at hkCGe; omega
              rw [hkCEq, Nat.sub_self, List.take_of_length_le (by omega)] at hmC
              unfold AcbSlotsAt at hmC
              have hcSl := sep_mono (P := AcbArrayAt stD cands candBoxes)
                (P' := AcbSlotsAt cands d)
                (fun _ ha => hCert.1 ▸ acbArrayAt_to_slots ha)
                (by framecalc using hmC : (AcbArrayAt stD cands candBoxes ⋆ _) mC)
              obtain ⟨e1, p1, e2, p2, e3, p3, e4, p4, e5, p5⟩ := hG
              have hcr := acbSlotsAt_to_region d cands (by omega)
                (by framecalc using hcSl : (AcbSlotsAt cands d ⋆ _) mC)
              rw [p1, p2, p3, p4, p5] at hcr
              have hReg := ai_merge5 hcap hu5 (by
                have h0 : (region (scrPtr + BitVec.ofNat 64 0) u1 ⋆
                    region (scrPtr + BitVec.ofNat 64 (0 + u1)) u2 ⋆
                    region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2)) u3 ⋆
                    region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3)) u4 ⋆
                    region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4)) u5 ⋆
                    (ArbCtxPtrs ctxPtr poolPtr stD
                      (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                     AcbArrayAt stD boxesPtr candBoxes ⋆
                     WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ R)) mC := by
                  rw [e1, e2, e3, e4, e5]
                  simp only [Nat.zero_add, BitVec.add_zero]
                  framecalc using hcr
                exact h0)
              exact hJfin kC mC ⟨stD, hwfD, hExt0D,
                fun _ => ⟨candBoxes, zs, hCert, by framecalc using hReg⟩,
                fun h0 => absurd h0 hcaNz⟩
          · intro _ hJ
            exact hJ 0#64 mDone ⟨Nat.zero_le _, by
              simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                AcbArrayAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
              framecalc using hmD'⟩
        · -- `cert_all == 0`: collapse `PscrD` to `region scrPtr uTot` and jump!
          have hReg : (region scrPtr uTot ⋆
              (ArbCtxPtrs ctxPtr poolPtr stD (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
               AcbSlotsAt boxesPtr d ⋆
               WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ R)) mDone := by
            rcases hokD01 with h0 | h1
            · exact sep_mono (P := PscrD) (hZ_D hcaZ h0)
                (by framecalc using hmD :
                  (PscrD ⋆ (ArbCtxPtrs ctxPtr poolPtr stD
                    (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                   AcbSlotsAt boxesPtr d ⋆
                   WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ R)) mDone)
            · obtain ⟨hG, ptsVs, hpl, hPscr⟩ := hOkD hcaZ h1
              have hm1 := sep_mono (P := PscrD) hPscr
                (by framecalc using hmD :
                  (PscrD ⋆ (ArbCtxPtrs ctxPtr poolPtr stD
                    (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                   AcbSlotsAt boxesPtr d ⋆
                   WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ R)) mDone)
              exact hCollapseSlots hG hpl (by framecalc using hm1 :
                (AcbArrayAt stD pts ptsVs ⋆ AcbSlotsAt cands d ⋆ AiWSlots8 w ⋆
                 region aw 200 ⋆ AiMwSlots3 mw ⋆
                 (ArbCtxPtrs ctxPtr poolPtr stD
                   (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                  AcbSlotsAt boxesPtr d ⋆
                  WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ R)) mDone)
          exact hJfin kW mDone ⟨stD, hwfD, hExt0D,
            fun h1 => absurd (h1.symm.trans hcaZ) (by decide),
            fun _ => by framecalc using hReg⟩
    · -- Condition of outer `wp` loop: `ok != 0 && wp <= 768 && cert_all == 0`
      intro _ hJwpExit
      fbranch hokWNz hokWZ
      · fbranch hwpLe768 hwpGt768
        · fbranch hcaW0 hcaWNz
          · have hokW1 : okW = 1#64 := by
              obtain ⟨_, _, _, hok01, _⟩ := hWpSt
              rcases hok01 with h0 | h1; exact absurd h0 hokWNz; exact h1
            have hwp768 : wpr.toNat ≤ 768 := by
              rw [show (768 : BitVec 64).toNat = 768 from rfl] at hwpLe768
              exact hwpLe768
            have hwp2 : (wpr * 2#64).toNat = 2 * wpr.toNat := by
              rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega)]; omega
            -- Join for `ewp = (wp + extra > ARB_PREC_MAX) ? ARB_PREC_MAX : (wp + extra)`
            refine wp_join_vars1 (fun ewp mEwp => wpState 0#64 1#64 mEwp) ?_ ?_
            · rintro _ ewp mEwp hWpEwp
              -- Break/exit join `J26(4)` of `sweep` loop: `(cert_all, ok, k, sweep)`
              refine wp_join_vars4 (fun caS okS kS _ mS => wpState caS okS mS) ?_ ?_
              · rintro _ caS okS kS _ mS hStS
                wp_unfold
                exact hBackWp caS okS kS (wpr * 2#64) mS
                  (by rw [hwp2]; omega) ⟨by rw [hwp2]; omega, by rw [hwp2]; omega, hStS⟩
              · intro _ hJsweepExit
                -- `sweep` loop `J28(3)`: `(ok, k, sweep)`
                refine wp_loop_vars3 (fun _ _ sw => 64 - sw.toNat)
                  (fun okS _ sw mS => sw.toNat ≤ 64 ∧ wpState 0#64 okS mS) ?_ ?_
                · rintro _ okS kS sw mS hBackSw ⟨hswLe, hStSw⟩
                  fbranch hswLt hswGe
                  · fbranch hokSNz hokSZ
                    · have hswLt64 : sw.toNat < 64 := by
                        rw [show (64 : BitVec 64).toNat = 64 from rfl] at hswLt
                        exact hswLt
                      have hokS1 : okS = 1#64 := by
                        obtain ⟨_, _, _, hok01, _⟩ := hStSw
                        rcases hok01 with h0 | h1; exact absurd h0 hokSNz; exact h1
                      obtain ⟨stSw, PscrSw, _, _, hwfSw, hExt0Sw, _, hOkSw, _, hmSw⟩ := hStSw
                      obtain ⟨hG, ptsVs0, hptsLen0, hPscrSw⟩ := hOkSw rfl hokS1
                      have hmSw' := sep_mono (P := PscrSw) hPscrSw
                        (by framecalc using hmSw : (PscrSw ⋆ _) mS)
                      -- `mag_zero(mw)`
                      unfold AiMwSlots3 at hmSw'
                      refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
                      refine ⟨_, by framecalc using hmSw', fun mZ hmZ => ?_⟩
                      -- Break/exit join `J32(2)` of `k` loop inside `sweep`: `(ok, k)`
                      let kLoopInv : BitVec 64 → BitVec 64 → Mem 64 → Prop :=
                        fun okK _ mK =>
                          ∃ (stK : PoolState) (vm0 : Option Rat),
                            (okK = 0#64 ∨ okK = 1#64) ∧ stK.Wf ∧ st.Extends stK ∧
                            (okK = 1#64 → ∃ ptsVs : List AcbVal, ptsVs.length = d ∧
                              (ArbCtxPtrs ctxPtr poolPtr stK
                                (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                               AcbArrayAt stK pts ptsVs ⋆ AcbSlotsAt cands d ⋆
                               AiWSlots8 w ⋆ region aw 200 ⋆
                               MagAt mw vm0 ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
                               AcbSlotsAt boxesPtr d ⋆
                               WithDom (FmpzPolyAtCap stK pSfPtr P allocP) dP ⋆ R) mK) ∧
                            (okK = 0#64 →
                              (ArbCtxPtrs ctxPtr poolPtr stK
                                (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                               region scrPtr uTot ⋆ AcbSlotsAt boxesPtr d ⋆
                               WithDom (FmpzPolyAtCap stK pSfPtr P allocP) dP ⋆ R) mK)
                      refine wp_join_vars2 kLoopInv ?_ ?_
                      · -- After `k` loop (`J32`): check convergence + Krawczyk + overlaps!
                        rintro _ okK kK mK ⟨stK, vm0, hokK01, hwfK, hExt0K, hOkK, hZK⟩
                        -- Join `J36(2)` after `if (ok != 0 && (...))`: `(cert_all, k)` -> `sweep +
                        -- 1`
                        refine wp_join_vars2 (fun _ kNext mNext => wpState 0#64 okK mNext) ?_ ?_
                        · rintro _ _ kNext mNext hStNext
                          wp_unfold
                          exact hBackSw okK kNext (sw + 1#64) mNext
                            (by rw [q_bv64_add1_toNat (by omega)]; omega)
                            ⟨by rw [q_bv64_add1_toNat (by omega)]; omega, hStNext⟩
                        · intro _ hJnextSw
                          fbranch hokKNz hokKZ
                          · have hokK1 : okK = 1#64 := by
                              rcases hokK01 with h0 | h1; exact absurd h0 hokKNz; exact h1
                            obtain ⟨ptsVs, hptsLen, hmK1⟩ := hOkK hokK1
                            obtain ⟨man0, exp0, _, _, hldMan0, hldExp0⟩ := ai_magAt_loads
                              (by framecalc using hmK1 : (MagAt mw vm0 ⋆ _) mK)
                            -- `J38(0)`: body of Krawczyk + pairwise-disjoint certification!
                            refine wp_join0 (fun mCert =>
                              (ArbCtxPtrs ctxPtr poolPtr stK
                                (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                               AcbArrayAt stK pts ptsVs ⋆ AcbSlotsAt cands d ⋆
                               AiWSlots8 w ⋆ region aw 200 ⋆
                               MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
                               AcbSlotsAt boxesPtr d ⋆
                               WithDom (FmpzPolyAtCap stK pSfPtr P allocP) dP ⋆ R) mCert) ?_ ?_
                            · -- Inside `J38(0)`: Krawczyk loop `J42(2)` + overlaps loop `J50(2)`!
                              intro _ mCert hmCert
                              exact ai_krawczyk_cert_wp hKrawczyk hOverlaps hd64 hdBv hPge2 hG
                                hptsLen
                                hokK1 hcaW0 hwfK hExt0K (by
                                  framecalc using hmCert) hJnextSw hJsweepExit
                            · intro _ hJ38
                              have hmKSl := sep_mono (P := MagAt mw vm0) (P' := MagSlot mw)
                                (fun _ h => ai_magAt_to_slot h)
                                (by framecalc using hmK1 : (MagAt mw vm0 ⋆ _) mK)
                              wp_unfold; refine ⟨man0, hldMan0, ?_⟩
                              fbranch hman0 hmanNz
                              · exact hJ38 mK (by framecalc using hmKSl)
                              · refine ⟨exp0, hldExp0, ?_⟩
                                fbranch hexpLe hexpGt
                                · exact hJ38 mK (by framecalc using hmKSl)
                                · fbranch hsw63 hswNe63
                                  · exact hJ38 mK (by framecalc using hmKSl)
                                  · rw [hcaW0]
                                    exact hJnextSw 0#64 kK mK
                                      ⟨stK, AcbArrayAt stK pts ptsVs ⋆ AcbSlotsAt cands d ⋆
                                        AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw,
                                       Or.inl rfl, Or.inr hokK1, hwfK, hExt0K,
                                       fun h => absurd h (by decide),
                                       fun _ _ => ⟨hG, ptsVs, hptsLen, fun _ h => h⟩,
                                       fun _ h => absurd h (by rw [hokK1]; decide),
                                       by unfold AiMwSlots3; framecalc using hmKSl⟩
                          · wp_unfold; rw [hcaW0]
                            exact hJnextSw 0#64 kK mK
                              ⟨stK, region scrPtr uTot, Or.inl rfl, Or.inl hokKZ,
                               hwfK, hExt0K, fun h => absurd h (by decide),
                               fun _ h => absurd (h.symm.trans hokKZ) (by decide),
                               fun _ _ _ h => h, hZK hokKZ⟩
                      · intro _ hJkExit
                        exact ai_aberth_k_loop_wp hEvalPoly hEvalDeriv hAcbIsZero hAcbCZ hAcbDiv
                          hAcbZero hAcbSub hAcbInv hAcbAdd hAcbOne hAcbMul hArfGetMag hMagZero
                            hMagMax
                          hcap hd64 hdBv hu5 hG hptsLen0 hokS1 hwfSw hExt0Sw
                          (by framecalc using hmZ) hJkExit
                    · wp_unfold; rw [hcaW0]; exact hJsweepExit 0#64 okS kS sw mS hStSw
                  · wp_unfold; rw [hcaW0]; exact hJsweepExit 0#64 okS kS sw mS hStSw
                · intro _ hJ; wp_unfold; exact hJ okW kW 0#64 mEwp ⟨Nat.zero_le _, by
                    rw [hokW1]; exact hWpEwp⟩
            · intro _ hJewp
              fbranch hgtMax hleMax
              · wp_unfold; exact hJewp 65536#64 mW (by rw [hcaW0, hokW1] at hWpSt; exact hWpSt)
              · wp_unfold; exact hJewp (wpr + (mb + 2#64 * BitVec.ofNat 64 d + 32#64)) mW
                  (by rw [hcaW0, hokW1] at hWpSt; exact hWpSt)
          · exact hJwpExit mW hWpSt
        · exact hJwpExit mW hWpSt
      · exact hJwpExit mW hWpSt
  · intro _ hJ; wp_unfold
    exact hJ 0#64 okL k 96#64 mEx ⟨by decide, by decide,
      st9, Pscr9, Or.inl rfl, hok901, hwf9, hExt09,
      fun h => absurd h (by decide), fun _ => hO9 rfl, fun _ => hZ9 rfl, hm9⟩

@[expose] def aiPtsInitSincosExpr {rs : List Ty}
    (ctxPtr pts aw okL k : BitVec 64) (J14 : Cont [i64]) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 4, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 40,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 80,
      ()) } fun p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p_13.fst,
      ()) } fun p_14 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p_15 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_15.fst, Arg.imm 40,
      ()) } fun p_16 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_16.fst,
      ()) } fun p_17 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_sin_cos" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var p_14.fst, Arg.var p_17.fst, Arg.imm 96, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump J14 (Arg.imm 0, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 80, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 80,
      ()) } fun p_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p_18.fst,
      ()) } fun p_19 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var p_19.fst, Arg.var aw, Arg.imm 96, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump J14 (Arg.imm 0, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 80, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 40,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 4, ()) } fun p_20 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_20.fst, Arg.imm 40,
      ()) } fun p_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_21.fst,
      ()) } fun p_22 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var p_22.fst, Arg.var aw, Arg.imm 96, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump J14 (Arg.imm 0, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 80, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 24,
      ()) } fun p =>
    Expr.call (as := [i64]) (bs := []) "mag_zero" (Arg.var p.fst, ()) fun _p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 80, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 64,
      ()) } fun p =>
    Expr.call (as := [i64]) (bs := []) "mag_zero" (Arg.var p.fst, ()) fun _p =>
    Expr.jump J14 (Arg.var okL, ()))))

set_option maxHeartbeats 600000 in
private theorem ai_pts_init_sincos_wp {rs : List Ty} {Γ : Env}
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hSinCos : Γ.Has "arb_sin_cos" arbSinCosFullSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    {ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw okL k : BitVec 64}
    {scrCap allocP d u1 u2 u3 u4 u5 : Nat} {st st3 : PoolState} {P : FmpzPoly}
    {vAw0 vAw1 vAw2 va3' : ArbVal} {ptsPre : List AcbVal}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post rs} {X : XPost} {J14 : Cont [i64]}
    (_hcap : scrCap < 2 ^ 58) (hpos : 0 < scrPtr.toNat) (hfit : scrPtr.toNat + scrCap < 2 ^ 64)
    (_hd64 : d ≤ 64) (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (hG : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5)
    (hkNat : k.toNat < d) (hokL1 : okL = 1#64) (hPreLen : ptsPre.length = k.toNat)
    (hk80 : k * 80 = BitVec.ofNat 64 (80 * k.toNat))
    (hwf3 : st3.Wf) (hExt03 : st.Extends st3)
    (h3d : (ArbCtxPtrs ctxPtr poolPtr st3 (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
      (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
      AcbArrayAt st3 pts ptsPre ⋆
      AcbSlotsAt (pts + BitVec.ofNat 64 (80 * k.toNat)) (d - k.toNat) ⋆
      AcbSlotsAt cands d ⋆ region w 640 ⋆
      ArbAt st3 aw vAw0 ⋆ ArbAt st3 (aw + 40#64) vAw1 ⋆ ArbAt st3 (aw + 80#64) vAw2 ⋆
      ArbAt st3 (aw + 120#64) va3' ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆
      AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap st3 pSfPtr P allocP) dP ⋆ R) m3)
    (hFailInitK : ∀ {stX : PoolState} {mX : Mem 64}, stX.Wf → st.Extends stX →
      (ArbCtxPtrs ctxPtr poolPtr stX (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
        (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
       AcbArrayAt stX pts ptsPre ⋆
       AcbSlotsAt (pts + BitVec.ofNat 64 (80 * k.toNat)) (d - k.toNat) ⋆
       AcbSlotsAt cands d ⋆ region w 640 ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
       ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆
       AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R) mX →
      (ArbCtxPtrs ctxPtr poolPtr stX (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
        (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
       region scrPtr (0 + u1 + u2 + u3 + u4 + u5) ⋆ AcbSlotsAt boxesPtr d ⋆
       WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R) mX)
    (hJ14 : ∀ okN mN,
      (∃ stN : PoolState, (okN = 0#64 ∨ okN = 1#64) ∧ stN.Wf ∧ st.Extends stN ∧
        (okN = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr stN (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
            (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
           region scrPtr (0 + u1 + u2 + u3 + u4 + u5) ⋆ AcbSlotsAt boxesPtr d ⋆
           WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R) mN) ∧
        (okN = 1#64 → ∃ vNew : AcbVal,
          (ArbCtxPtrs ctxPtr poolPtr stN (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
            (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
           AcbArrayAt stN pts (ptsPre ++ [vNew]) ⋆
           AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (k.toNat + 1))) (d - (k.toNat + 1)) ⋆
           AcbSlotsAt cands d ⋆ region w 640 ⋆
           ArbAt stN aw vAw0 ⋆ ArbAt stN (aw + 40#64) vAw1 ⋆ ArbAt stN (aw + 80#64) vAw2 ⋆
           ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆
           AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R) mN)) →
      J14 (okN, ()) mN) :
    wp Γ Q X (aiPtsInitSincosExpr ctxPtr pts aw okL k J14) m3 := by
  let uTot : Nat := 0 + u1 + u2 + u3 + u4 + u5
  have h40_3 : BitVec.signExtend 64 (3 : BitVec 32) * 40 = 120#64 := by decide
  have h40_4 : BitVec.signExtend 64 (4 : BitVec 32) * 40 = 160#64 := by decide
  unfold aiPtsInitSincosExpr
  · -- Split `AcbSlot (pts + 80*k)` into `ArbSlot` (real) + `ArbSlot` (imag)
    have hSlSp : AcbSlotsAt (pts + BitVec.ofNat 64 (80 * k.toNat)) (d - k.toNat) =
        ((ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat)) ⋆
          ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64)) ⋆
         AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (k.toNat + 1))) (d -
           (k.toNat + 1))) := by
      have hdk : d - k.toNat = (d - (k.toNat + 1)) + 1 := by omega
      conv => lhs; rw [hdk]
      change AcbSlot (pts + BitVec.ofNat 64 (80 * k.toNat)) ⋆
        AcbSlotsAt (pts + BitVec.ofNat 64 (80 * k.toNat) + 80#64) (d -
          (k.toNat + 1)) = _
      unfold AcbSlot
      have ha80 : pts + BitVec.ofNat 64 (80 * k.toNat) + 80#64 =
          pts + BitVec.ofNat 64 (80 * (k.toNat + 1)) := by
        rw [BitVec.add_assoc,
          show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
          ← BitVec.ofNat_add, show 80 * k.toNat + 80 = 80 * (k.toNat + 1) by omega]
      rw [ha80]
    rw [hSlSp] at h3d
    have ⟨hu1g, _, hu2g, _, hu3g, _, hu4g, _, hu5g, _⟩ := hG
    have hsNe0 : aw + 160#64 ≠ 0#64 := by
      rw [hG.2.2.2.2.2.2.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ai_scr_sub_ne_zero hpos hfit (by omega)
    have hcNe0 : pts + BitVec.ofNat 64 (80 * k.toNat) ≠ 0#64 := by
      rw [hG.2.1]; exact ai_scr_sub_ne_zero hpos hfit (by omega)
    wp_unfold; rw [h40_4, hk80, h40_3]
    refine ai_arb_sin_cos_call hSinCos hwf3 (by decide) hsNe0 hcNe0 (by
      framecalc using h3d)
      (fun rc4 st4 vS vC m4 _ hwf4 hExt34 => ⟨?_, ?_⟩)
    · rintro rfl hm4
      have hExt04 := PoolState.Extends.trans hExt03 hExt34
      have h4a :=
        sep_mono (P' := ArbAt st4 aw vAw0) (fun _ h => q_arbAt_mono hExt34 h)
        (by framecalc using hm4 : (ArbAt st3 aw vAw0 ⋆ _) m4)
      have h4b :=
        sep_mono (P' := ArbAt st4 (aw + 40#64) vAw1) (fun _ h =>
        q_arbAt_mono hExt34 h)
        (by framecalc using h4a : (ArbAt st3 (aw + 40#64) vAw1 ⋆ _) m4)
      have h4c :=
        sep_mono (P' := ArbAt st4 (aw + 80#64) vAw2) (fun _ h =>
        q_arbAt_mono hExt34 h)
        (by framecalc using h4b : (ArbAt st3 (aw + 80#64) vAw2 ⋆ _) m4)
      have h4d :=
        sep_mono (P' := AcbArrayAt st4 pts ptsPre) (fun _ h =>
        AcbArrayAt.mono hExt34 h)
        (by framecalc using h4c : (AcbArrayAt st3 pts ptsPre ⋆ _) m4)
      have h4e := sep_mono (P' := WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt34 h)
        (by
          framecalc using h4d : (WithDom (FmpzPolyAtCap st3 pSfPtr P allocP) dP ⋆
          _) m4)
      have ha3S :=
        q_arbAt_to_slot_sep (by
        framecalc using h4e : (ArbAt st4 (aw + 120#64) va3' ⋆ _) m4)
      fbranch hs4Z hs4Nz
      · exact absurd hs4Z (by decide)
      · wp_unfold; rw [hk80]
        refine ai_arb_bin_inplaceL_call hArbMul hwf4 (by framecalc using ha3S)
          (fun rc5 st5 vRe m5 _ hwf5 hExt45 => ⟨?_, ?_⟩)
        · rintro rfl hm5
          have hExt05 := PoolState.Extends.trans hExt04 hExt45
          have h5a :=
            sep_mono (P' := ArbAt st5 (aw + 40#64) vAw1) (fun _ h =>
            q_arbAt_mono hExt45 h)
            (by framecalc using hm5 : (ArbAt st4 (aw + 40#64) vAw1 ⋆ _) m5)
          have h5b :=
            sep_mono (P' := ArbAt st5 (aw + 80#64) vAw2) (fun _ h =>
            q_arbAt_mono hExt45 h)
            (by framecalc using h5a : (ArbAt st4 (aw + 80#64) vAw2 ⋆ _) m5)
          have h5c :=
            sep_mono (P' := ArbAt st5 (aw + 160#64) vS) (fun _ h =>
            q_arbAt_mono hExt45 h)
            (by framecalc using h5b : (ArbAt st4 (aw + 160#64) vS ⋆ _) m5)
          have h5d :=
            sep_mono (P' := AcbArrayAt st5 pts ptsPre) (fun _ h =>
            AcbArrayAt.mono hExt45 h)
            (by framecalc using h5c : (AcbArrayAt st4 pts ptsPre ⋆ _) m5)
          have h5e :=
            sep_mono (P' := WithDom (FmpzPolyAtCap st5 pSfPtr P allocP) dP)
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt45 h)
            (by
              framecalc using h5d :
              (WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP ⋆ _) m5)
          fbranch hs5Z hs5Nz
          · exact absurd hs5Z (by decide)
          · wp_unfold; rw [hk80, h40_4]
            refine ai_arb_bin_disj_call hArbMul hwf5 (by framecalc using h5e)
              (fun rc6 st6 vIm m6 _ hwf6 hExt56 => ⟨?_, ?_⟩)
            · rintro rfl hm6
              have hExt06 := PoolState.Extends.trans hExt05 hExt56
              have h6a :=
                sep_mono (P' := ArbAt st6 (aw + 40#64) vAw1) (fun _ h =>
                q_arbAt_mono hExt56 h)
                (by framecalc using hm6 : (ArbAt st5 (aw + 40#64) vAw1 ⋆ _) m6)
              have h6b :=
                sep_mono (P' := ArbAt st6 (aw + 80#64) vAw2) (fun _ h =>
                q_arbAt_mono hExt56 h)
                (by framecalc using h6a : (ArbAt st5 (aw + 80#64) vAw2 ⋆ _) m6)
              have h6c :=
                sep_mono (P' :=
                ArbAt st6 (pts + BitVec.ofNat 64 (80 * k.toNat)) vRe)
                (fun _ h => q_arbAt_mono hExt56 h)
                (by
                  framecalc using h6b : (ArbAt st5 (pts +
                  BitVec.ofNat 64 (80 * k.toNat)) vRe ⋆ _) m6)
              have h6d :=
                sep_mono (P' := AcbArrayAt st6 pts ptsPre) (fun _ h =>
                AcbArrayAt.mono hExt56 h)
                (by framecalc using h6c : (AcbArrayAt st5 pts ptsPre ⋆ _) m6)
              have h6e :=
                sep_mono (P' := WithDom (FmpzPolyAtCap st6 pSfPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt56 h)
                (by
                  framecalc using h6d :
                  (WithDom (FmpzPolyAtCap st5 pSfPtr P allocP) dP ⋆ _) m6)
              have ha4S :=
                q_arbAt_to_slot_sep (by
                framecalc using h6e : (ArbAt st6 (aw + 160#64) vS ⋆ _) m6)
              fbranch hs6Z hs6Nz
              · exact absurd hs6Z (by decide)
              · obtain ⟨mvR, hmR1⟩ := ai_arbAt_split_rad (by framecalc using ha4S :
                  (ArbAt st6 (pts + BitVec.ofNat 64 (80 * k.toNat)) vRe ⋆ _) m6)
                obtain ⟨mvI, hmR2⟩ := ai_arbAt_split_rad (by framecalc using hmR1 :
                  (ArbAt st6 (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64) vIm ⋆
                    _) m6)
                wp_unfold; rw [hk80]
                refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
                refine ⟨_, by framecalc using hmR2, fun mZ1 hmZ1 => ?_⟩
                wp_unfold; rw [hk80]
                refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
                refine ⟨_, by framecalc using hmZ1, fun mZ2 hmZ2 => ?_⟩
                obtain ⟨vPt, hmPt⟩ :=
                  ai_acb_zero_rad_repack (p := pts + BitVec.ofNat 64 (80 * k.toNat))
                  (by framecalc using hmZ2 :
                    (ArfAt st6 (pts + BitVec.ofNat 64 (80 * k.toNat)) mvR ⋆
                     MagAt (pts + BitVec.ofNat 64 (80 * k.toNat) + 24#64) (some 0) ⋆
                     ArfAt st6 (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64) mvI ⋆
                     MagAt (pts + BitVec.ofNat 64 (80 * k.toNat) +
                       64#64) (some 0) ⋆ _) mZ2)
                have hApp :=
                  (acbArrayAt_append_one (st := st6) (vs := ptsPre) (v :=
                  vPt) (p := pts) (m := mZ2)).mp
                  (by rw [hPreLen]; framecalc using hmPt)
                exact hJ14 okL mZ2 ⟨st6, Or.inr hokL1, hwf6, hExt06,
                  fun h => absurd h (by rw [hokL1]; decide),
                  fun _ => ⟨vPt, by framecalc using hApp⟩⟩
            · rintro rfl hm6
              have hExt06 := PoolState.Extends.trans hExt05 hExt56
              have h6d :=
                sep_mono (P' := AcbArrayAt st6 pts ptsPre) (fun _ h =>
                AcbArrayAt.mono hExt56 h)
                (by framecalc using hm6 : (AcbArrayAt st5 pts ptsPre ⋆ _) m6)
              have h6e :=
                sep_mono (P' := WithDom (FmpzPolyAtCap st6 pSfPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt56 h)
                (by
                  framecalc using h6d :
                  (WithDom (FmpzPolyAtCap st5 pSfPtr P allocP) dP ⋆ _) m6)
              have ha0S :=
                q_arbAt_to_slot_sep (by
                framecalc using h6e : (ArbAt st6 aw vAw0 ⋆ _) m6)
              have ha1S :=
                q_arbAt_to_slot_sep (by
                framecalc using ha0S : (ArbAt st5 (aw + 40#64) vAw1 ⋆ _) m6)
              have ha2S :=
                q_arbAt_to_slot_sep (by
                framecalc using ha1S : (ArbAt st5 (aw + 80#64) vAw2 ⋆ _) m6)
              have ha4S :=
                q_arbAt_to_slot_sep (by
                framecalc using ha2S : (ArbAt st6 (aw + 160#64) vS ⋆ _) m6)
              have hrS :=
                q_arbAt_to_slot_sep (by
                framecalc using ha4S : (ArbAt st5 (pts +
                BitVec.ofNat 64 (80 * k.toNat)) vRe ⋆ _) m6)
              have hSlBack :=
                ai_repack_slot_split1 (p := pts) (k := k.toNat) (d := d) (by omega)
                (by framecalc using hrS :
                  (ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat)) ⋆
                   ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64) ⋆
                   AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (k.toNat + 1))) (d -
                     (k.toNat + 1)) ⋆ _) m6)
              fbranch hs6Z hs6Nz
              · exact hJ14 0#64 m6 ⟨st6, Or.inl rfl, hwf6, hExt06,
                  fun _ => hFailInitK hwf6 hExt06 (by framecalc using hSlBack),
                  fun h => absurd h (by decide)⟩
              · exact absurd rfl hs6Nz
        · rintro rfl hm5
          have hExt05 := PoolState.Extends.trans hExt04 hExt45
          have h5d :=
            sep_mono (P' := AcbArrayAt st5 pts ptsPre) (fun _ h =>
            AcbArrayAt.mono hExt45 h)
            (by framecalc using hm5 : (AcbArrayAt st4 pts ptsPre ⋆ _) m5)
          have h5e :=
            sep_mono (P' := WithDom (FmpzPolyAtCap st5 pSfPtr P allocP) dP)
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt45 h)
            (by
              framecalc using h5d :
              (WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP ⋆ _) m5)
          have ha0S :=
            q_arbAt_to_slot_sep (by
            framecalc using h5e : (ArbAt st5 aw vAw0 ⋆ _) m5)
          have ha1S :=
            q_arbAt_to_slot_sep (by
            framecalc using ha0S : (ArbAt st4 (aw + 40#64) vAw1 ⋆ _) m5)
          have ha2S :=
            q_arbAt_to_slot_sep (by
            framecalc using ha1S : (ArbAt st4 (aw + 80#64) vAw2 ⋆ _) m5)
          have ha4S :=
            q_arbAt_to_slot_sep (by
            framecalc using ha2S : (ArbAt st4 (aw + 160#64) vS ⋆ _) m5)
          have hSlBack :=
            ai_repack_slot_split1 (p := pts) (k := k.toNat) (d := d) (by omega)
            (by framecalc using ha4S :
              (ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat)) ⋆
               ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64) ⋆
               AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (k.toNat + 1))) (d -
                 (k.toNat + 1)) ⋆ _) m5)
          fbranch hs5Z hs5Nz
          · exact hJ14 0#64 m5 ⟨st5, Or.inl rfl, hwf5, hExt05,
              fun _ => hFailInitK hwf5 hExt05 (by framecalc using hSlBack),
              fun h => absurd h (by decide)⟩
          · exact absurd rfl hs5Nz
    · rintro rfl hm4
      have hExt04 := PoolState.Extends.trans hExt03 hExt34
      have h4d :=
        sep_mono (P' := AcbArrayAt st4 pts ptsPre) (fun _ h =>
        AcbArrayAt.mono hExt34 h)
        (by framecalc using hm4 : (AcbArrayAt st3 pts ptsPre ⋆ _) m4)
      have h4e := sep_mono (P' := WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt34 h)
        (by
          framecalc using h4d : (WithDom (FmpzPolyAtCap st3 pSfPtr P allocP) dP ⋆
          _) m4)
      have ha0S :=
        q_arbAt_to_slot_sep (by framecalc using h4e : (ArbAt st3 aw vAw0 ⋆ _) m4)
      have ha1S :=
        q_arbAt_to_slot_sep (by
        framecalc using ha0S : (ArbAt st3 (aw + 40#64) vAw1 ⋆ _) m4)
      have ha2S :=
        q_arbAt_to_slot_sep (by
        framecalc using ha1S : (ArbAt st3 (aw + 80#64) vAw2 ⋆ _) m4)
      have ha3S :=
        q_arbAt_to_slot_sep (by
        framecalc using ha2S : (ArbAt st4 (aw + 120#64) va3' ⋆ _) m4)
      have hSlBack :=
        ai_repack_slot_split1 (p := pts) (k := k.toNat) (d := d) (by omega)
        (by framecalc using ha3S :
          (ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat)) ⋆
           ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64) ⋆
           AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (k.toNat + 1))) (d -
             (k.toNat + 1)) ⋆ _) m4)
      fbranch hs4Z hs4Nz
      · exact hJ14 0#64 m4 ⟨st4, Or.inl rfl, hwf4, hExt04,
          fun _ => hFailInitK hwf4 hExt04 (by framecalc using hSlBack),
          fun h => absurd h (by decide)⟩
      · exact absurd rfl hs4Nz

@[expose] def aiPtsInitStepExpr {rs : List Ty}
    (ctxPtr poolPtr pts aw okL k dBv : BitVec 64)
    (J12 : Cont []) (JBack : Cont [i64, i64]) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var k,
      Arg.var dBv, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var okL,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var k, Arg.imm 1,
                ()) } fun p_1 =>
    Expr.jump JBack (Arg.var p.fst, Arg.var p_1.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 40,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_set_si" (Arg.var poolPtr,
    Arg.var p.fst, Arg.var k, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 0, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 40,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p_1 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 40,
      ()) } fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_2.fst,
      ()) } fun p_3 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_4.fst, Arg.imm 40,
      ()) } fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_5.fst,
      ()) } fun p_6 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var p_3.fst, Arg.var p_6.fst, Arg.imm 96, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 0, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 40,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_7.fst, Arg.imm 40,
      ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_8.fst,
      ()) } fun p_9 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_10.fst, Arg.imm 40,
      ()) } fun p_11 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_11.fst,
      ()) } fun p_12 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var p_9.fst, Arg.var p_12.fst, Arg.imm 96, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 0,
      ())) (aiPtsInitSincosExpr ctxPtr pts aw okL k Js.fst)))) (Expr.jump J12 ()))
      (Expr.jump J12 ())

set_option maxHeartbeats 600000 in
theorem ai_pts_init_step_wp {rs : List Ty} {Γ : Env}
    (hArbSetSi : Γ.Has "arb_set_si" arbSetSiFullSpec)
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hArbAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hSinCos : Γ.Has "arb_sin_cos" arbSinCosFullSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    {ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw okL k : BitVec 64}
    {scrCap allocP d u1 u2 u3 u4 u5 : Nat} {st stL : PoolState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {mL : Mem 64}
    {Q : Post rs} {X : XPost} {J12 : Cont []} {JBack : Cont [i64, i64]}
    (hcap : scrCap < 2 ^ 58) (hpos : 0 < scrPtr.toNat) (hfit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hd64 : d ≤ 64) (hdBv : (BitVec.ofNat 64 d).toNat = d)
    (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (hokL01 : okL = 0#64 ∨ okL = 1#64) (hkLe : k.toNat ≤ d)
    (hwfL : stL.Wf) (hExt0L : st.Extends stL)
    (hZ_L : okL = 0#64 →
      (ArbCtxPtrs ctxPtr poolPtr stL (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
        (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
       region scrPtr (0 + u1 + u2 + u3 + u4 + u5) ⋆ AcbSlotsAt boxesPtr d ⋆
       WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mL)
    (hO_L : okL = 1#64 → ∃ (vAw0 vAw1 vAw2 : ArbVal) (ptsPre : List AcbVal),
      AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 ∧ ptsPre.length = k.toNat ∧
      (ArbCtxPtrs ctxPtr poolPtr stL (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
        (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
       AcbArrayAt stL pts ptsPre ⋆
       AcbSlotsAt (pts + BitVec.ofNat 64 (80 * k.toNat)) (d - k.toNat) ⋆
       AcbSlotsAt cands d ⋆ region w 640 ⋆
       ArbAt stL aw vAw0 ⋆ ArbAt stL (aw + 40#64) vAw1 ⋆ ArbAt stL (aw + 80#64) vAw2 ⋆
       ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆
       AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mL)
    (hJ12 : ∀ mEx,
      AiWpState ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
        scrCap allocP d u1 u2 u3 u4 u5 st P dP R 0#64 okL mEx → J12 () mEx)
    (hBack : ∀ ok' k' mN, d - k'.toNat < d - k.toNat →
      (∃ stN : PoolState, (ok' = 0#64 ∨ ok' = 1#64) ∧ k'.toNat ≤ d ∧
        stN.Wf ∧ st.Extends stN ∧
        (ok' = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr stN (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
            (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
           region scrPtr (0 + u1 + u2 + u3 + u4 + u5) ⋆ AcbSlotsAt boxesPtr d ⋆
           WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R) mN) ∧
        (ok' = 1#64 → ∃ (vAw0 vAw1 vAw2 : ArbVal) (ptsPre : List AcbVal),
          AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 ∧ ptsPre.length = k'.toNat ∧
          (ArbCtxPtrs ctxPtr poolPtr stN (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
            (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
           AcbArrayAt stN pts ptsPre ⋆
           AcbSlotsAt (pts + BitVec.ofNat 64 (80 * k'.toNat)) (d - k'.toNat) ⋆
           AcbSlotsAt cands d ⋆ region w 640 ⋆
           ArbAt stN aw vAw0 ⋆ ArbAt stN (aw + 40#64) vAw1 ⋆ ArbAt stN (aw + 80#64) vAw2 ⋆
           ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆
           AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R) mN)) →
      JBack (ok', k', ()) mN) :
    wp Γ Q X (aiPtsInitStepExpr ctxPtr poolPtr pts aw okL k (BitVec.ofNat 64 d) J12 JBack) mL := by
  let uTot : Nat := 0 + u1 + u2 + u3 + u4 + u5
  have hCollapseAw5 : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
      AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 →
      (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
       ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆ PX) mX →
      (region scrPtr uTot ⋆ PX) mX :=
    fun hG' h => ai_collapse_aw5 hcap hd64 hu5 hG' h
  have h40_1 : BitVec.signExtend 64 (1 : BitVec 32) * 40 = 40#64 := by decide
  have h40_2 : BitVec.signExtend 64 (2 : BitVec 32) * 40 = 80#64 := by decide
  have h40_3 : BitVec.signExtend 64 (3 : BitVec 32) * 40 = 120#64 := by decide
  have h40_4 : BitVec.signExtend 64 (4 : BitVec 32) * 40 = 160#64 := by decide
  unfold aiPtsInitStepExpr
  fbranch hkLt hkGe
  · fbranch hokLNz hokLZ
    · have hkNat : k.toNat < d := by rw [hdBv] at hkLt; exact hkLt
      have hokL1 : okL = 1#64 := by
        rcases hokL01 with h0 | h1; exact absurd h0 hokLNz; exact h1
      obtain ⟨vAw0, vAw1, vAw2, ptsPre, hG, hPreLen, hmL1⟩ := hO_L hokL1
      have hk80 : k * 80 = BitVec.ofNat 64 (80 * k.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (80 : BitVec 64).toNat = 80 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hFailInitK : ∀ {stX : PoolState} {mX : Mem 64}, stX.Wf → st.Extends stX →
          (ArbCtxPtrs ctxPtr poolPtr stX (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
           AcbArrayAt stX pts ptsPre ⋆
           AcbSlotsAt (pts + BitVec.ofNat 64 (80 * k.toNat)) (d - k.toNat) ⋆
           AcbSlotsAt cands d ⋆ region w 640 ⋆
           ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
           ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆
           AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R) mX →
          (ArbCtxPtrs ctxPtr poolPtr stX (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
           region scrPtr uTot ⋆ AcbSlotsAt boxesPtr d ⋆
           WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R) mX := fun {stX mX} _ _ hmX => by
        have hps1 := sep_mono (P := AcbArrayAt stX pts ptsPre) (P' := AcbSlotsAt pts k.toNat)
          (fun _ ha => hPreLen ▸ acbArrayAt_to_slots ha)
          (by framecalc using hmX : (AcbArrayAt stX pts ptsPre ⋆ _) mX)
        have hpsAll := (acbSlotsAt_append (p := pts) (n1 := k.toNat) (n2 := d - k.toNat)
          (R := ArbCtxPtrs ctxPtr poolPtr stX (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
            AcbSlotsAt cands d ⋆ region w 640 ⋆
            ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
            ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆
            AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R)
          (m := mX)).mp (by framecalc using hps1)
        rw [show k.toNat + (d - k.toNat) = d by omega] at hpsAll
        have hReg := hCollapseAw5 hG (by framecalc using hpsAll :
          (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
           ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
           ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆ _) mX)
        framecalc using hReg
      -- `J14(1)` after `if (arb_set_si || ... || arb_mul) ok = 0 else mag_zero*2`
      refine wp_join_vars1 (fun okN mN =>
        ∃ stN : PoolState, (okN = 0#64 ∨ okN = 1#64) ∧ stN.Wf ∧ st.Extends stN ∧
          (okN = 0#64 →
            (ArbCtxPtrs ctxPtr poolPtr stN (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             region scrPtr uTot ⋆ AcbSlotsAt boxesPtr d ⋆
             WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R) mN) ∧
          (okN = 1#64 → ∃ vNew : AcbVal,
            (ArbCtxPtrs ctxPtr poolPtr stN (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             AcbArrayAt stN pts (ptsPre ++ [vNew]) ⋆
             AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (k.toNat + 1))) (d - (k.toNat + 1)) ⋆
             AcbSlotsAt cands d ⋆ region w 640 ⋆
             ArbAt stN aw vAw0 ⋆ ArbAt stN (aw + 40#64) vAw1 ⋆ ArbAt stN (aw + 80#64) vAw2 ⋆
             ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆
             AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R) mN)) ?_ ?_
      · rintro _ okN mN ⟨stN, hokN01, hwfN, hExt0N, hNZ, hNO⟩
        have hk1 : (k + 1#64).toNat = k.toNat + 1 := q_bv64_add1_toNat (by omega)
        wp_unfold
        refine hBack okN (k + 1#64) mN (by rw [hk1]; omega)
          ⟨stN, hokN01, by rw [hk1]; omega, hwfN, hExt0N, hNZ, fun h1 => ?_⟩
        obtain ⟨vNew, hmNO⟩ := hNO h1
        exact ⟨vAw0, vAw1, vAw2, ptsPre ++ [vNew], hG, by simp [hPreLen, hk1],
          by rw [hk1]; exact hmNO⟩
      · intro _ hJ14
        wp_unfold; rw [h40_3]
        refine ai_arb_set_si_call hArbSetSi hwfL (by framecalc using hmL1)
          (fun rc1 st1 m1 _ hwf1 hExtL1 => ⟨?_, ?_⟩)
        · rintro rfl hm1
          have hExt01 := PoolState.Extends.trans hExt0L hExtL1
          have h1a := sep_mono (P' := ArbAt st1 aw vAw0) (fun _ h => q_arbAt_mono hExtL1 h)
            (by framecalc using hm1 : (ArbAt stL aw vAw0 ⋆ _) m1)
          have h1b :=
            sep_mono (P' := ArbAt st1 (aw + 40#64) vAw1) (fun _ h => q_arbAt_mono hExtL1 h)
            (by framecalc using h1a : (ArbAt stL (aw + 40#64) vAw1 ⋆ _) m1)
          have h1c :=
            sep_mono (P' := ArbAt st1 (aw + 80#64) vAw2) (fun _ h => q_arbAt_mono hExtL1 h)
            (by framecalc using h1b : (ArbAt stL (aw + 80#64) vAw2 ⋆ _) m1)
          have h1d :=
            sep_mono (P' := AcbArrayAt st1 pts ptsPre) (fun _ h => AcbArrayAt.mono hExtL1 h)
            (by framecalc using h1c : (AcbArrayAt stL pts ptsPre ⋆ _) m1)
          have h1e := sep_mono (P' := WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP)
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtL1 h)
            (by framecalc using h1d : (WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ _) m1)
          fbranch hs1Z hs1Nz
          · exact absurd hs1Z (by decide)
          · wp_unfold; rw [h40_3, h40_1]
            refine ai_arb_bin_inplaceL_call hArbMul hwf1 (by framecalc using h1e)
              (fun rc2 st2 va3 m2 _ hwf2 hExt12 => ⟨?_, ?_⟩)
            · rintro rfl hm2
              have hExt02 := PoolState.Extends.trans hExt01 hExt12
              have h2a := sep_mono (P' := ArbAt st2 aw vAw0) (fun _ h => q_arbAt_mono hExt12 h)
                (by framecalc using hm2 : (ArbAt st1 aw vAw0 ⋆ _) m2)
              have h2b :=
                sep_mono (P' := ArbAt st2 (aw + 80#64) vAw2) (fun _ h => q_arbAt_mono hExt12 h)
                (by framecalc using h2a : (ArbAt st1 (aw + 80#64) vAw2 ⋆ _) m2)
              have h2c :=
                sep_mono (P' := AcbArrayAt st2 pts ptsPre) (fun _ h => AcbArrayAt.mono hExt12 h)
                (by framecalc using h2b : (AcbArrayAt st1 pts ptsPre ⋆ _) m2)
              have h2d := sep_mono (P' := WithDom (FmpzPolyAtCap st2 pSfPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
                (by framecalc using h2c : (WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP ⋆ _) m2)
              fbranch hs2Z hs2Nz
              · exact absurd hs2Z (by decide)
              · wp_unfold; rw [h40_3, h40_2]
                refine ai_arb_bin_inplaceL_call hArbAdd hwf2 (by framecalc using h2d)
                  (fun rc3 st3 va3' m3 _ hwf3 hExt23 => ⟨?_, ?_⟩)
                · rintro rfl hm3
                  have hExt03 := PoolState.Extends.trans hExt02 hExt23
                  have h3a := sep_mono (P' := ArbAt st3 aw vAw0) (fun _ h => q_arbAt_mono hExt23 h)
                    (by framecalc using hm3 : (ArbAt st2 aw vAw0 ⋆ _) m3)
                  have h3b :=
                    sep_mono (P' := ArbAt st3 (aw + 40#64) vAw1) (fun _ h => q_arbAt_mono hExt23 h)
                    (by framecalc using h3a : (ArbAt st2 (aw + 40#64) vAw1 ⋆ _) m3)
                  have h3c :=
                    sep_mono (P' := AcbArrayAt st3 pts ptsPre) (fun _ h => AcbArrayAt.mono hExt23 h)
                    (by framecalc using h3b : (AcbArrayAt st2 pts ptsPre ⋆ _) m3)
                  have h3d := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pSfPtr P allocP) dP)
                    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt23 h)
                    (by
                      framecalc using h3c : (WithDom (FmpzPolyAtCap st2 pSfPtr P allocP) dP ⋆ _) m3)
                  fbranch hs3Z hs3Nz
                  · exact absurd hs3Z (by decide)
                  exact ai_pts_init_sincos_wp hArbMul hSinCos hMagZero hcap hpos hfit hd64 hu5 hG
                    hkNat hokL1 hPreLen hk80 hwf3 hExt03 (by framecalc using h3d) hFailInitK hJ14
                · rintro rfl hm3
                  have hExt03 := PoolState.Extends.trans hExt02 hExt23
                  have h3c :=
                    sep_mono (P' := AcbArrayAt st3 pts ptsPre) (fun _ h => AcbArrayAt.mono hExt23 h)
                    (by framecalc using hm3 : (AcbArrayAt st2 pts ptsPre ⋆ _) m3)
                  have h3d := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pSfPtr P allocP) dP)
                    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt23 h)
                    (by
                      framecalc using h3c : (WithDom (FmpzPolyAtCap st2 pSfPtr P allocP) dP ⋆ _) m3)
                  have ha0S :=
                    q_arbAt_to_slot_sep (by framecalc using h3d : (ArbAt st2 aw vAw0 ⋆ _) m3)
                  have ha1S :=
                    q_arbAt_to_slot_sep (by
                    framecalc using ha0S : (ArbAt st2 (aw + 40#64) vAw1 ⋆ _) m3)
                  have ha2S :=
                    q_arbAt_to_slot_sep (by
                    framecalc using ha1S : (ArbAt st3 (aw + 80#64) vAw2 ⋆ _) m3)
                  fbranch hs3Z hs3Nz
                  · exact hJ14 0#64 m3 ⟨st3, Or.inl rfl, hwf3, hExt03,
                      fun _ => hFailInitK hwf3 hExt03 (by framecalc using ha2S),
                      fun h => absurd h (by decide)⟩
                  · exact absurd rfl hs3Nz
            · rintro rfl hm2
              have hExt02 := PoolState.Extends.trans hExt01 hExt12
              have h2c :=
                sep_mono (P' := AcbArrayAt st2 pts ptsPre) (fun _ h => AcbArrayAt.mono hExt12 h)
                (by framecalc using hm2 : (AcbArrayAt st1 pts ptsPre ⋆ _) m2)
              have h2d := sep_mono (P' := WithDom (FmpzPolyAtCap st2 pSfPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
                (by framecalc using h2c : (WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP ⋆ _) m2)
              have ha0S := q_arbAt_to_slot_sep (by framecalc using h2d : (ArbAt st1 aw vAw0 ⋆ _) m2)
              have ha1S :=
                q_arbAt_to_slot_sep (by framecalc using ha0S : (ArbAt st2 (aw + 40#64) vAw1 ⋆ _) m2)
              have ha2S :=
                q_arbAt_to_slot_sep (by framecalc using ha1S : (ArbAt st1 (aw + 80#64) vAw2 ⋆ _) m2)
              fbranch hs2Z hs2Nz
              · exact hJ14 0#64 m2 ⟨st2, Or.inl rfl, hwf2, hExt02,
                  fun _ => hFailInitK hwf2 hExt02 (by framecalc using ha2S),
                  fun h => absurd h (by decide)⟩
              · exact absurd rfl hs2Nz
        · rintro rfl hm1
          have hExt01 := PoolState.Extends.trans hExt0L hExtL1
          have h1d :=
            sep_mono (P' := AcbArrayAt st1 pts ptsPre) (fun _ h => AcbArrayAt.mono hExtL1 h)
            (by framecalc using hm1 : (AcbArrayAt stL pts ptsPre ⋆ _) m1)
          have h1e := sep_mono (P' := WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP)
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtL1 h)
            (by framecalc using h1d : (WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ _) m1)
          have ha0S := q_arbAt_to_slot_sep (by framecalc using h1e : (ArbAt stL aw vAw0 ⋆ _) m1)
          have ha1S :=
            q_arbAt_to_slot_sep (by framecalc using ha0S : (ArbAt stL (aw + 40#64) vAw1 ⋆ _) m1)
          have ha2S :=
            q_arbAt_to_slot_sep (by framecalc using ha1S : (ArbAt stL (aw + 80#64) vAw2 ⋆ _) m1)
          fbranch hs1Z hs1Nz
          · exact hJ14 0#64 m1 ⟨st1, Or.inl rfl, hwf1, hExt01,
              fun _ => hFailInitK hwf1 hExt01 (by framecalc using ha2S),
              fun h => absurd h (by decide)⟩
          · exact absurd rfl hs1Nz
    · exact hJ12 mL ⟨stL, region scrPtr uTot, Or.inl rfl, Or.inl hokLZ, hwfL, hExt0L,
        fun h => absurd h (by decide),
        fun _ h => absurd (h.symm.trans hokLZ) (by decide),
        fun _ _ _ h => h, hZ_L hokLZ⟩
  · have hkEq : k.toNat = d := by rw [hdBv] at hkGe; omega
    rcases hokL01 with h0 | h1
    · exact hJ12 mL ⟨stL, region scrPtr uTot, Or.inl rfl, Or.inl h0, hwfL, hExt0L,
        fun h => absurd h (by decide), fun _ h => absurd (h.symm.trans h0) (by decide),
        fun _ _ _ h => h, hZ_L h0⟩
    · obtain ⟨vAw0, vAw1, vAw2, ptsPre, hG, hPreLen, hmL1⟩ := hO_L h1
      rw [hkEq, Nat.sub_self] at hmL1; simp only [AcbSlotsAt] at hmL1
      have ha0S := q_arbAt_to_slot_sep (by framecalc using hmL1 : (ArbAt stL aw vAw0 ⋆ _) mL)
      have ha1S :=
        q_arbAt_to_slot_sep (by framecalc using ha0S : (ArbAt stL (aw + 40#64) vAw1 ⋆ _) mL)
      have ha2S :=
        q_arbAt_to_slot_sep (by framecalc using ha1S : (ArbAt stL (aw + 80#64) vAw2 ⋆ _) mL)
      have hawR := ai_arbSlots5_to_region200 (by framecalc using ha2S :
        (ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
         ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ _) mL)
      have hwSl := ai_region640_to_acbSlots8 (by framecalc using hawR : (region w 640 ⋆ _) mL)
      have hmwSl := ai_region48_to_magSlots3 (by framecalc using hwSl : (region mw 48 ⋆ _) mL)
      exact hJ12 mL ⟨stL, AcbArrayAt stL pts ptsPre ⋆ AcbSlotsAt cands d ⋆
          AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw,
        Or.inl rfl, Or.inr h1, hwfL, hExt0L,
        fun h => absurd h (by decide),
        fun _ _ => ⟨hG, ptsPre, by omega, fun _ h => h⟩,
        fun _ h => absurd h (by rw [h1]; decide),
        by unfold AiWSlots8 AiMwSlots3; framecalc using hmwSl⟩

end

end LeanQbe.T.Examples.Flint.Proofs
