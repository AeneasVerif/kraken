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
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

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
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

public section


/-! ## Loop Phases (4–7): Aberth `j`/`k`/`wp` Loops & Initial Points Loop -/

@[expose] noncomputable def aiAberthJLoopExpr {rs : List Ty}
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
  let jHeap (okX : BitVec 64) (stX : PoolState) (v3 : AcbVal) : Mem 64 → Prop :=
    ArbCtxPtrs ctxPtr poolPtr stX (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
    AcbArrayAt stX pts ptsVs ⋆ AcbSlotsAt cands d ⋆
    AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆ AcbAt stX (w + 160#64) vw2 ⋆
    (if okX = 1#64 then AcbAt stX (w + 240#64) v3 else AcbSlot (w + 240#64)) ⋆
    AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆
    AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64) ⋆
    region aw 200 ⋆ MagAt mw vmI ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
    AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R
  let jInv (okX : BitVec 64) (mX : Mem 64) : Prop :=
    ∃ (stX : PoolState) (v3 : AcbVal),
      (okX = 0#64 ∨ okX = 1#64) ∧ stX.Wf ∧ st.Extends stX ∧ jHeap okX stX v3 mX
  have h80_3 : (3#64 : BitVec 64) * 80 = 240#64 := rfl
  have h80_4 : (4#64 : BitVec 64) * 80 = 320#64 := rfl
  have h80_5 : (5#64 : BitVec 64) * 80 = 400#64 := rfl
  unfold aiAberthJLoopExpr
  refine wp_loop_vars2 (fun _ j => d - j.toNat)
    (fun okJ j mJ => j.toNat ≤ d ∧ jInv okJ mJ) ?_ ?_
  · rintro _ okJ j mJ hBackJ ⟨hjLe, stJ, vw3, hokJ01, hwfJ, hExt0J, hmJ⟩
    refine wp_join0 (fun mAftJ =>
      ∃ (stJ' : PoolState) (vw3' : AcbVal),
        stJ'.Wf ∧ st.Extends stJ' ∧ jHeap okJ stJ' vw3' mAftJ) ?_ ?_
    · intro _ mAftJ ⟨stJ', vw3', hwfJ', hExt0J', hmAftJ⟩
      dsimp only [jHeap] at hmAftJ
      exact ai_aberth_update_wp hAcbCZ hAcbDiv hAcbSub hAcbOne hAcbMul hArfGetMag
        hMagZero hMagMax hcap hd64 hu5 hG hptsLen hkINat hkI80 hokJ01 hwfJ' hExt0J'
        (fperm% hmAftJ) hJ38k
    · intro _ hJ44
      fguard_split hjLt hjGe; rotate_left
      · fsteps_straight; exact hJ44 mJ ⟨stJ, vw3, hwfJ, hExt0J, hmJ⟩
      fguard_split hokJNz hokJZ; rotate_left
      · fsteps_straight; exact hJ44 mJ ⟨stJ, vw3, hwfJ, hExt0J, hmJ⟩
      have hjNat : j.toNat < d := by rw [hdBv] at hjLt; exact hjLt
      have hokJ1 : okJ = 1#64 := by
        rcases hokJ01 with h0 | h1; exact absurd h0 hokJNz; exact h1
      dsimp only [jHeap] at hmJ; simp only [hokJ1, ↓reduceIte] at hmJ
      refine wp_join_vars1 jInv ?_ ?_
      · rintro _ okJ' mJ' hInv'
        have hj1 : (j + 1#64).toNat = j.toNat + 1 := q_bv64_add1_toNat (by omega)
        fsteps_straight
        exact hBackJ okJ' (j + 1#64) mJ' (by rw [hj1]; omega) ⟨by rw [hj1]; omega, hInv'⟩
      · intro _ hJ46j
        fguard_split hjkNe hjkEq; rotate_left
        · fsteps_straight
          exact hJ46j okJ mJ ⟨stJ, vw3, hokJ01, hwfJ, hExt0J, by
            dsimp only [jHeap]; simp only [hokJ1, ↓reduceIte]; exact hmJ⟩
        have hjkNat : kI.toNat ≠ j.toNat := fun heq => hjkNe (BitVec.eq_of_toNat_eq heq.symm)
        have hj80 : j * 80 = BitVec.ofNat 64 (80 * j.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (80 : BitVec 64).toNat = 80 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hkLtV : kI.toNat < ptsVs.length := by omega
        have hjLtV : j.toNat < ptsVs.length := by omega
        obtain ⟨Rpts, hRmono, hReq⟩ := ai_acbArrayAt_split_ne (p := pts) hkLtV hjLtV hjkNat
        rw [hReq stJ] at hmJ
        refine wp_join_vars1 jInv (fun _ okJ' mJ' hInv => hJ46j okJ' mJ' hInv) (fun _ hJ48j => ?_)
        fsteps_straight; rw [h80_4, hkI80, hj80]
        refine ai_acb_bin_disj_call hAcbSub hwfJ (fperm% hmJ)
          (fun rcSub stS vw4 mS' _ hwfS hExtJS => ⟨?_, ?_⟩)
        · rintro rfl hmS'
          have hExt0S := PoolState.Extends.trans hExt0J hExtJS
          fsep_apply! [hRmono hExtJS, q_acbAt_mono hExtJS,
            q_fmpzPolyAtCap_withDom_mono hExtJS] at hmS'
          have hmS' := ai_repack_eq (hReq stS) (fperm% hmS' :
            ((AcbAt stS (pts + BitVec.ofNat 64 (80 * kI.toNat)) (ptsVs[kI.toNat]'hkLtV) ⋆
              AcbAt stS (pts + BitVec.ofNat 64 (80 * j.toNat)) (ptsVs[j.toNat]'hjLtV) ⋆
              Rpts stS) ⋆ _) mS')
          fguard
          refine wp_join_vars1 jInv (fun _ okJ' mJ' hInv => hJ48j okJ' mJ' hInv)
            (fun _ hJ50j => ?_)
          fsteps_straight; rw [h80_4]
          refine ai_contains_zero_call hAcbCZ hwfS (fperm% hmS') (fun cz4 _ => ?_)
          fguard_split hcz4Z hcz4Nz; rotate_left
          · fsep_apply [q_acbAt_to_slot (p := w + 320#64)] at hmS'
            fsteps_straight
            exact hJ50j okJ mS' ⟨stS, vw3, hokJ01, hwfS, hExt0S, by
              dsimp only [jHeap]; simp only [hokJ1, ↓reduceIte]; exact fperm% hmS'⟩
          fsteps_straight; rw [h80_5, h80_4]
          refine ai_acb_inv_disj_call hAcbInv hwfS (fperm% hmS')
            (fun rcInv stIv vw5 mIv _ hwfIv hExtSIv => ⟨?_, ?_⟩)
          · rintro rfl hmIv
            have hExt0Iv := PoolState.Extends.trans hExt0S hExtSIv
            fsep_apply! [AcbArrayAt.mono hExtSIv, q_acbAt_mono hExtSIv,
              q_fmpzPolyAtCap_withDom_mono hExtSIv,
              q_acbAt_to_slot (p := w + 320#64)] at hmIv
            fguard; fsteps_straight; rw [h80_3, h80_5]
            refine ai_acb_bin_inplaceL_call hAcbAdd hwfIv (fperm% hmIv)
              (fun rcAdd stA vw3' mA _ hwfA hExtIvA => ⟨?_, ?_⟩)
            · rintro rfl hmA
              have hExt0A := PoolState.Extends.trans hExt0Iv hExtIvA
              fsep_apply! [AcbArrayAt.mono hExtIvA, q_acbAt_mono hExtIvA,
                q_fmpzPolyAtCap_withDom_mono hExtIvA,
                q_acbAt_to_slot (p := w + 400#64)] at hmA
              fguard; fsteps_straight
              exact hJ50j okJ mA ⟨stA, vw3', hokJ01, hwfA, hExt0A, by
                dsimp only [jHeap]; simp only [hokJ1, ↓reduceIte]; exact fperm% hmA⟩
            · rintro rfl hmA
              have hExt0A := PoolState.Extends.trans hExt0Iv hExtIvA
              fsep_apply! [AcbArrayAt.mono hExtIvA, q_acbAt_mono hExtIvA,
                q_fmpzPolyAtCap_withDom_mono hExtIvA,
                q_acbAt_to_slot (p := w + 400#64)] at hmA
              fguard; fsteps_straight
              exact hJ50j 0#64 mA ⟨stA, (.indet, .indet), Or.inl rfl, hwfA, hExt0A, by
                dsimp only [jHeap]; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
                exact fperm% hmA⟩
          · rintro rfl hmIv
            have hExt0Iv := PoolState.Extends.trans hExt0S hExtSIv
            fsep_apply! [AcbArrayAt.mono hExtSIv, q_acbAt_mono hExtSIv,
              q_fmpzPolyAtCap_withDom_mono hExtSIv,
              q_acbAt_to_slot (p := w + 240#64), q_acbAt_to_slot (p := w + 320#64)] at hmIv
            fguard; fsteps_straight
            exact hJ50j 0#64 mIv ⟨stIv, (.indet, .indet), Or.inl rfl, hwfIv, hExt0Iv, by
              dsimp only [jHeap]; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
              exact fperm% hmIv⟩
        · rintro rfl hmS'
          have hExt0S := PoolState.Extends.trans hExt0J hExtJS
          fsep_apply! [hRmono hExtJS, q_acbAt_mono hExtJS,
            q_fmpzPolyAtCap_withDom_mono hExtJS, q_acbAt_to_slot (p := w + 240#64)] at hmS'
          have hmS' := ai_repack_eq (hReq stS) (fperm% hmS' :
            ((AcbAt stS (pts + BitVec.ofNat 64 (80 * kI.toNat)) (ptsVs[kI.toNat]'hkLtV) ⋆
              AcbAt stS (pts + BitVec.ofNat 64 (80 * j.toNat)) (ptsVs[j.toNat]'hjLtV) ⋆
              Rpts stS) ⋆ _) mS')
          fguard; fsteps_straight
          exact hJ48j 0#64 mS' ⟨stS, (.indet, .indet), Or.inl rfl, hwfS, hExt0S, by
            dsimp only [jHeap]; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
            exact fperm% hmS'⟩
  · intro _ hJ; fsteps_straight
    exact hJ okI 0#64 mZ3 ⟨Nat.zero_le _, stDv,
      (.ball (RatBall.point 0), .ball (RatBall.point 0)),
      hokI01, hwfDv, hExt0Dv, by
        dsimp only [jHeap]; simp only [hokI1, ↓reduceIte]; exact fperm% hmZ3⟩

@[expose] noncomputable def aiAberthKLoopExpr {rs : List Ty}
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
  have h80_1 : (1#64 : BitVec 64) * 80 = 80#64 := rfl
  have h80_2 : (2#64 : BitVec 64) * 80 = 160#64 := rfl
  have h80_3 : (3#64 : BitVec 64) * 80 = 240#64 := rfl
  unfold aiAberthKLoopExpr
  refine wp_loop_vars2 (fun _ kI => d - kI.toNat)
    (fun okI kI mI => kI.toNat ≤ d ∧ kLoopInv okI kI mI) ?_ ?_
  · rintro _ okI kI mI hBackK ⟨hkILe, stI, vmI, hokI01, hwfI, hExt0I, hOkI, hZI⟩
    fguard_split hkILt hkIGe; rotate_left
    · fsteps_straight; exact hJkExit okI kI mI ⟨stI, vmI, hokI01, hwfI, hExt0I, hOkI, hZI⟩
    fguard_split hokINz hokIZ; rotate_left
    · fsteps_straight; exact hJkExit okI kI mI ⟨stI, vmI, hokI01, hwfI, hExt0I, hOkI, hZI⟩
    have hkINat : kI.toNat < d := by rw [hdBv] at hkILt; exact hkILt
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
      fsep_apply [ai_magAt_to_slot] at hmX
      have hReg := hCollapseSlots hG hplX (fperm% [AiMwSlots3] hmX :
        (AcbArrayAt stX pts ptsX ⋆ AcbSlotsAt cands d ⋆ AiWSlots8 w ⋆
          region aw 200 ⋆ AiMwSlots3 mw ⋆ _) mX)
      exact ⟨stX, vmX, Or.inl rfl, hwfX, hExtX,
        fun h => absurd h (by decide), fun _ => fperm% hReg⟩
    have hkLtV : kI.toNat < ptsVs.length := by omega
    have hspK := ai_acbArrayAt_split_eq (st := stI) ptsVs pts kI.toNat hkLtV
    rw [hspK] at hmI1; unfold AiWSlots8 at hmI1
    fsteps_straight; rw [hkI80]
    refine ai_eval_poly_ctx_call hEvalPoly hwfI (fperm% hmI1)
      (fun rcE stE vw0 mE _ hwfE hExtIE => ⟨?_, ?_⟩)
    · rintro rfl hmE
      have hExt0E := PoolState.Extends.trans hExt0I hExtIE
      fsep_apply! [AcbArrayAt.mono hExtIE] at hmE
      fguard; fsteps_straight; rw [h80_1, hkI80]
      refine ai_eval_deriv_ctx_call hEvalDeriv hwfE (fperm% hmE)
        (fun rcD stD vw1 mD _ hwfD hExtED => ⟨?_, ?_⟩)
      · rintro rfl hmD
        have hExt0D := PoolState.Extends.trans hExt0E hExtED
        fsep_apply! [q_acbAt_mono hExtED, AcbArrayAt.mono hExtED] at hmD
        have hPtsD := ai_repack_split_at (st := stD) (p := pts) (vs := ptsVs) (i := kI.toNat)
          hkLtV (fperm% hmD :
            (AcbArrayAt stD pts (ptsVs.take kI.toNat) ⋆
             AcbAt stD (pts + BitVec.ofNat 64 (80 * kI.toNat)) (ptsVs[kI.toNat]'hkLtV) ⋆
             AcbArrayAt stD (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1)))
               (ptsVs.drop (kI.toNat + 1)) ⋆ _) mD)
        fguard
        refine wp_join_vars1 (fun okN mN => kLoopInv okN kI mN) ?_ ?_
        · rintro _ okN mN hInvN
          have hk1 : (kI + 1#64).toNat = kI.toNat + 1 := q_bv64_add1_toNat (by omega)
          fsteps_straight
          exact hBackK okN (kI + 1#64) mN (by rw [hk1]; omega) ⟨by rw [hk1]; omega, hInvN⟩
        · intro _ hJ38k
          refine wp_call_spec hAcbIsZero ?_; dsimp only [vals, Arg.val]
          refine ⟨stD, vw0, _, hwfD, fperm% hPtsD, ?_⟩
          fguard_split hiz0 hizNz; rotate_left
          · fsep_apply! [q_acbAt_to_slot] at hPtsD; fsteps_straight
            exact hJ38k okI mD ⟨stD, vmI, hokI01, hwfD, hExt0D,
              fun _ => ⟨ptsVs, hptsLen, fperm% [AiWSlots8] hPtsD⟩,
              fun h0 => absurd h0 hokINz⟩
          fsteps_straight; rw [h80_1]
          refine ai_contains_zero_call hAcbCZ hwfD (fperm% hPtsD) (fun cz1 _ => ?_)
          fguard_split hcz1Z hcz1Nz; rotate_left
          · fsep_apply! [q_acbAt_to_slot] at hPtsD; fsteps_straight
            exact hJ38k okI mD ⟨stD, vmI, hokI01, hwfD, hExt0D,
              fun _ => ⟨ptsVs, hptsLen, fperm% [AiWSlots8] hPtsD⟩,
              fun h0 => absurd h0 hokINz⟩
          fsteps_straight; rw [h80_2, h80_1]
          refine ai_acb_bin_disj_call hAcbDiv hwfD (fperm% hPtsD)
            (fun rcDiv stDv vw2 mDv _ hwfDv hExtDDv => ⟨?_, ?_⟩)
          · rintro rfl hmDv
            have hExt0Dv := PoolState.Extends.trans hExt0D hExtDDv
            fsep_apply! [AcbArrayAt.mono hExtDDv, q_fmpzPolyAtCap_withDom_mono hExtDDv,
              q_acbAt_to_slot (p := w), q_acbAt_to_slot (p := w + 80#64)] at hmDv
            fguard; fsteps_straight; rw [h80_3]
            refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
            refine ⟨stDv, _, hwfDv, fperm% hmDv, fun mZ3 hmZ3 => ?_⟩
            exact ai_aberth_j_loop_wp hAcbCZ hAcbDiv hAcbSub hAcbInv hAcbAdd hAcbOne
              hAcbMul hArfGetMag hMagZero hMagMax hcap hd64 hdBv hu5 hG hptsLen hkINat
              hkI80 hokI01 hokI1 hwfDv hExt0Dv (fperm% hmZ3) hJ38k
          · rintro rfl hmDv
            have hExt0Dv := PoolState.Extends.trans hExt0D hExtDDv
            fsep_apply! [AcbArrayAt.mono hExtDDv, q_fmpzPolyAtCap_withDom_mono hExtDDv,
              q_acbAt_to_slot (p := w), q_acbAt_to_slot (p := w + 80#64)] at hmDv
            fguard; fsteps_straight
            exact hJkExit 0#64 kI mDv (hFailK hwfDv hExt0Dv hptsLen (fperm% [AiWSlots8] hmDv))
      · rintro rfl hmD
        have hExt0D := PoolState.Extends.trans hExt0E hExtED
        fsep_apply! [AcbArrayAt.mono hExtED, q_acbAt_to_slot (p := w)] at hmD
        have hPtsD := ai_repack_split_at (st := stD) (p := pts) (vs := ptsVs) (i := kI.toNat)
          hkLtV (fperm% hmD :
            (AcbArrayAt stD pts (ptsVs.take kI.toNat) ⋆
             AcbAt stD (pts + BitVec.ofNat 64 (80 * kI.toNat)) (ptsVs[kI.toNat]'hkLtV) ⋆
             AcbArrayAt stD (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1)))
               (ptsVs.drop (kI.toNat + 1)) ⋆ _) mD)
        fguard; fsteps_straight
        exact hJkExit 0#64 kI mD (hFailK hwfD hExt0D hptsLen (fperm% [AiWSlots8] hPtsD))
    · rintro rfl hmE
      have hExt0E := PoolState.Extends.trans hExt0I hExtIE
      fsep_apply! [AcbArrayAt.mono hExtIE] at hmE
      have hPtsE := ai_repack_split_at (st := stE) (p := pts) (vs := ptsVs) (i := kI.toNat)
        hkLtV (fperm% hmE :
          (AcbArrayAt stE pts (ptsVs.take kI.toNat) ⋆
           AcbAt stE (pts + BitVec.ofNat 64 (80 * kI.toNat)) (ptsVs[kI.toNat]'hkLtV) ⋆
           AcbArrayAt stE (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1)))
             (ptsVs.drop (kI.toNat + 1)) ⋆ _) mE)
      fguard; fsteps_straight
      exact hJkExit 0#64 kI mE (hFailK hwfE hExt0E hptsLen (fperm% [AiWSlots8] hPtsE))
  · intro _ hJ; fsteps_straight
    exact hJ okS 0#64 mZ ⟨Nat.zero_le _, stSw, some 0, Or.inr hokS1, hwfSw, hExt0Sw,
      fun _ => ⟨ptsVs0, hptsLen0, fperm% hmZ⟩,
      fun h => absurd h (by rw [hokS1]; decide)⟩

@[expose] noncomputable def aiWpLoopExpr (ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w _aw mw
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
            (fperm% hm0 : (ArbCtxPtrs ctxPtr poolPtr stF (scrPtr + BitVec.ofNat 64 uTot)
              (scrCap - uTot) ⋆ region scrPtr uTot ⋆ _) mFin)
          fsteps_straight; refine ⟨hs1, ?_⟩; fsteps_straight; refine ⟨hs2, ?_⟩; fsteps_straight
          dsimp only [Arg.val]; rw [hdDef] at hmRest
          exact (hQ 0#64 stF _ (Or.inl rfl) hwfF hExt0F).2 rfl (fperm% hmRest)
        · obtain ⟨boxes, zs, ⟨hbl, hzl, hcert, hdisj⟩, hm1⟩ := hC1 rfl
          obtain ⟨hs1, hs2, hmRest⟩ := arbCtxPtrs_restore_region hcap hpos hfit hu5
            (fperm% hm1 : (ArbCtxPtrs ctxPtr poolPtr stF (scrPtr + BitVec.ofNat 64 uTot)
              (scrCap - uTot) ⋆ region scrPtr uTot ⋆ _) mFin)
          fsteps_straight; refine ⟨hs1, ?_⟩; fsteps_straight; refine ⟨hs2, ?_⟩; fsteps_straight
          dsimp only [Arg.val]
          exact (hQ 1#64 stF _ (Or.inr rfl) hwfF hExt0F).1 rfl boxes zs (by omega)
            (by omega) hPge2 hcert hdisj (fperm% hmRest)
      · intro _ hJfin
        fguard_split hcaNz hcaZ
        · have hca1 : certAll = 1#64 := by
            rcases hca01 with h0 | h1; exact absurd h0 hcaNz; exact h1
          obtain ⟨hG, candBoxes, zs, hCert, hPscr⟩ := hCertD hca1
          fsep_apply [hPscr] at hmD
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
            fguard_split hkCLt hkCGe
            · have hkCNat : kC.toNat < d := by rw [hdBv] at hkCLt; exact hkCLt
              have hkC80 : kC * 80 = BitVec.ofNat 64 (80 * kC.toNat) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                  show (80 : BitVec 64).toNat = 80 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              have hkCLtV : kC.toNat < candBoxes.length := by omega
              have hsp := ai_acbArrayAt_split_eq (st := stD) candBoxes cands kC.toNat hkCLtV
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
              fsteps_straight; rw [hkC80]
              refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
              refine ⟨stD, candBoxes[kC.toNat]'hkCLtV, _, hwfD,
                by fperm hmC, fun mC' hmC' => ?_⟩
              have hbk1 : (kC + 1#64).toNat = kC.toNat + 1 := q_bv64_add1_toNat (by omega)
              have hTake1 : candBoxes.take (kC.toNat + 1) =
                  candBoxes.take kC.toNat ++ [candBoxes[kC.toNat]'(by omega)] :=
                List.take_succ_eq_append_getElem (by omega)
              have hArr1 := (acbArrayAt_append_one (st := stD)
                (vs := candBoxes.take kC.toNat)
                (v := candBoxes[kC.toNat]'(by omega))
                (p := boxesPtr) (m := mC')).mp (by
                  rw [List.length_take, Nat.min_eq_left (by omega)]
                  exact fperm% hmC')
              rw [← hTake1] at hArr1
              have hCandBack := (acbArrayAt_split_at (st := stD) candBoxes cands kC.toNat
                hkCLtV (m := mC')).mpr (fperm% hArr1)
              fsteps_straight
              exact hBackC (kC + 1#64) mC' (by rw [hbk1]; omega)
                ⟨by rw [hbk1]; omega, by rw [hbk1]; exact fperm% hCandBack⟩
            · have hkCEq : kC.toNat = d := by rw [hdBv] at hkCGe; omega
              rw [hkCEq, Nat.sub_self, List.take_of_length_le (by omega)] at hmC
              unfold AcbSlotsAt at hmC
              have hToSl : ∀ m0, AcbArrayAt stD cands candBoxes m0 → AcbSlotsAt cands d m0 :=
                fun _ ha => hCert.1 ▸ acbArrayAt_to_slots ha
              have hfit80 : 80 * d ≤ 2 ^ 64 := by omega
              fsep_apply [hToSl, acbSlotsAt_to_region d cands hfit80] at hmC
              obtain ⟨e1, p1, e2, p2, e3, p3, e4, p4, e5, p5⟩ := hG
              rw [p1, p2, p3, p4, p5] at hmC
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
                  exact fperm% hmC
                exact h0)
              fsteps_straight
              exact hJfin kC mC ⟨stD, hwfD, hExt0D,
                fun _ => ⟨candBoxes, zs, hCert, fperm% hReg⟩,
                fun h0 => absurd h0 hcaNz⟩
          · intro _ hJ; fsteps_straight
            exact hJ 0#64 mDone ⟨Nat.zero_le _, by
              simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                AcbArrayAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
              exact fperm% hmD⟩
        · have hReg : (region scrPtr uTot ⋆
              (ArbCtxPtrs ctxPtr poolPtr stD (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
               AcbSlotsAt boxesPtr d ⋆
               WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ R)) mDone := by
            rcases hokD01 with h0 | h1
            · fsep_apply [hZ_D hcaZ h0] at hmD; exact fperm% hmD
            · obtain ⟨hG, ptsVs, hpl, hPscr⟩ := hOkD hcaZ h1
              fsep_apply [hPscr] at hmD
              exact hCollapseSlots hG hpl (fperm% hmD)
          fsteps_straight
          exact hJfin kW mDone ⟨stD, hwfD, hExt0D,
            fun h1 => absurd (h1.symm.trans hcaZ) (by decide),
            fun _ => fperm% hReg⟩
    · intro _ hJwpExit
      fguard_split hokWNz hokWZ; rotate_left; · fsteps_straight; exact hJwpExit mW hWpSt
      fguard_split hwpLe768 hwpGt768; rotate_left; · fsteps_straight; exact hJwpExit mW hWpSt
      fguard_split hcaW0 hcaWNz; rotate_left; · fsteps_straight; exact hJwpExit mW hWpSt
      have hokW1 : okW = 1#64 := by
        obtain ⟨_, _, _, hok01, _⟩ := hWpSt
        rcases hok01 with h0 | h1; exact absurd h0 hokWNz; exact h1
      have hwp768 : wpr.toNat ≤ 768 := hwpLe768
      have hwp2 : (wpr * 2#64).toNat = 2 * wpr.toNat := by
        rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      refine wp_join_vars1 (fun ewp mEwp => wpState 0#64 1#64 mEwp) ?_ ?_
      · rintro _ ewp mEwp hWpEwp
        refine wp_join_vars4 (fun caS okS kS _ mS => wpState caS okS mS) ?_ ?_
        · rintro _ caS okS kS _ mS hStS
          fsteps_straight
          exact hBackWp caS okS kS (wpr * 2#64) mS
            (by rw [hwp2]; omega) ⟨by rw [hwp2]; omega, by rw [hwp2]; omega, hStS⟩
        · intro _ hJsweepExit
          refine wp_loop_vars3 (fun _ _ sw => 64 - sw.toNat)
            (fun okS _ sw mS => sw.toNat ≤ 64 ∧ wpState 0#64 okS mS) ?_ ?_
          · rintro _ okS kS sw mS hBackSw ⟨hswLe, hStSw⟩
            fguard_split hswLt hswGe; rotate_left
            · fsteps_straight; rw [hcaW0]; exact hJsweepExit 0#64 okS kS sw mS hStSw
            fguard_split hokSNz hokSZ; rotate_left
            · fsteps_straight; rw [hcaW0]; exact hJsweepExit 0#64 okS kS sw mS hStSw
            have hswLt64 : sw.toNat < 64 := hswLt
            have hokS1 : okS = 1#64 := by
              obtain ⟨_, _, _, hok01, _⟩ := hStSw
              rcases hok01 with h0 | h1; exact absurd h0 hokSNz; exact h1
            obtain ⟨stSw, PscrSw, _, _, hwfSw, hExt0Sw, _, hOkSw, _, hmSw⟩ := hStSw
            obtain ⟨hG, ptsVs0, hptsLen0, hPscrSw⟩ := hOkSw rfl hokS1
            fsep_apply [hPscrSw] at hmSw
            unfold AiMwSlots3 at hmSw
            refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
            refine ⟨_, fperm% hmSw, fun mZ hmZ => ?_⟩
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
            · rintro _ okK kK mK ⟨stK, vm0, hokK01, hwfK, hExt0K, hOkK, hZK⟩
              refine wp_join_vars2 (fun _ kNext mNext => wpState 0#64 okK mNext) ?_ ?_
              · rintro _ _ kNext mNext hStNext
                fsteps_straight
                exact hBackSw okK kNext (sw + 1#64) mNext
                  (by rw [q_bv64_add1_toNat (by omega)]; omega)
                  ⟨by rw [q_bv64_add1_toNat (by omega)]; omega, hStNext⟩
              · intro _ hJnextSw
                fguard_split hokKNz hokKZ; rotate_left
                · fsteps_straight; rw [hcaW0]
                  exact hJnextSw 0#64 kK mK
                    ⟨stK, region scrPtr uTot, Or.inl rfl, Or.inl hokKZ,
                     hwfK, hExt0K, fun h => absurd h (by decide),
                     fun _ h => absurd (h.symm.trans hokKZ) (by decide),
                     fun _ _ _ h => h, hZK hokKZ⟩
                have hokK1 : okK = 1#64 := by
                  rcases hokK01 with h0 | h1; exact absurd h0 hokKNz; exact h1
                obtain ⟨ptsVs, hptsLen, hmK1⟩ := hOkK hokK1
                obtain ⟨man0, exp0, _, _, hldMan0, hldExp0⟩ := ai_magAt_loads
                  (fperm% hmK1 : (MagAt mw vm0 ⋆ _) mK)
                refine wp_join0 (fun mCert =>
                  (ArbCtxPtrs ctxPtr poolPtr stK
                    (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                   AcbArrayAt stK pts ptsVs ⋆ AcbSlotsAt cands d ⋆
                   AiWSlots8 w ⋆ region aw 200 ⋆
                   MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
                   AcbSlotsAt boxesPtr d ⋆
                   WithDom (FmpzPolyAtCap stK pSfPtr P allocP) dP ⋆ R) mCert) ?_ ?_
                · intro _ mCert hmCert
                  exact ai_krawczyk_cert_wp hKrawczyk hOverlaps hd64 hdBv hPge2 hG hptsLen
                    hokK1 hcaW0 hwfK hExt0K (fperm% hmCert) hJnextSw hJsweepExit
                · intro _ hJ38
                  fsep_apply [ai_magAt_to_slot] at hmK1
                  fsteps_straight; refine ⟨man0, hldMan0, ?_⟩
                  fguard_split hman0 hmanNz
                  · fsteps_straight; exact hJ38 mK (fperm% hmK1)
                  fsteps_straight; refine ⟨exp0, hldExp0, ?_⟩
                  fguard_split hexpLe hexpGt
                  · fsteps_straight; exact hJ38 mK (fperm% hmK1)
                  fguard_split hsw63 hswNe63
                  · fsteps_straight; exact hJ38 mK (fperm% hmK1)
                  fsteps_straight; rw [hcaW0]
                  exact hJnextSw 0#64 kK mK
                    ⟨stK, AcbArrayAt stK pts ptsVs ⋆ AcbSlotsAt cands d ⋆
                      AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw,
                     Or.inl rfl, Or.inr hokK1, hwfK, hExt0K,
                     fun h => absurd h (by decide),
                     fun _ _ => ⟨hG, ptsVs, hptsLen, fun _ h => h⟩,
                     fun _ h => absurd h (by rw [hokK1]; decide),
                     fperm% [AiMwSlots3] hmK1⟩
            · intro _ hJkExit
              exact ai_aberth_k_loop_wp hEvalPoly hEvalDeriv hAcbIsZero hAcbCZ hAcbDiv
                hAcbZero hAcbSub hAcbInv hAcbAdd hAcbOne hAcbMul hArfGetMag hMagZero hMagMax
                hcap hd64 hdBv hu5 hG hptsLen0 hokS1 hwfSw hExt0Sw (fperm% hmZ) hJkExit
          · intro _ hJ; fsteps_straight
            exact hJ okW kW 0#64 mEwp ⟨Nat.zero_le _, by rw [hokW1]; exact hWpEwp⟩
      · intro _ hJewp
        fguard_split hgtMax hleMax
        · fsteps_straight; exact hJewp 65536#64 mW (by rw [hcaW0, hokW1] at hWpSt; exact hWpSt)
        · fsteps_straight; exact hJewp _ mW (by rw [hcaW0, hokW1] at hWpSt; exact hWpSt)
  · intro _ hJ; fsteps_straight
    exact hJ 0#64 okL k 96#64 mEx ⟨by decide, by decide,
      st9, Pscr9, Or.inl rfl, hok901, hwf9, hExt09,
      fun h => absurd h (by decide), fun _ => hO9 rfl, fun _ => hZ9 rfl, hm9⟩

@[expose] noncomputable def aiPtsInitSincosExpr {rs : List Ty}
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
  have h40_3 : (3#64 : BitVec 64) * 40 = 120#64 := rfl
  have h40_4 : (4#64 : BitVec 64) * 40 = 160#64 := rfl
  unfold aiPtsInitSincosExpr
  have hSlSp : AcbSlotsAt (pts + BitVec.ofNat 64 (80 * k.toNat)) (d - k.toNat) =
      ((ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat)) ⋆
        ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64)) ⋆
       AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (k.toNat + 1))) (d - (k.toNat + 1))) := by
    have hdk : d - k.toNat = (d - (k.toNat + 1)) + 1 := by omega
    conv => lhs; rw [hdk]
    change AcbSlot (pts + BitVec.ofNat 64 (80 * k.toNat)) ⋆
      AcbSlotsAt (pts + BitVec.ofNat 64 (80 * k.toNat) + 80#64) (d - (k.toNat + 1)) = _
    unfold AcbSlot
    have ha80 : pts + BitVec.ofNat 64 (80 * k.toNat) + 80#64 =
        pts + BitVec.ofNat 64 (80 * (k.toNat + 1)) := by
      rw [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
        ← BitVec.ofNat_add, show 80 * k.toNat + 80 = 80 * (k.toNat + 1) by omega]
    rw [ha80]
  rw [hSlSp] at h3d
  have ⟨hu1g, _, hu2g, _, hu3g, _, hu4g, _, hu5g, _⟩ := hG
  have hsNe0 : aw + 160#64 ≠ 0#64 := by
    rw [hG.2.2.2.2.2.2.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ai_scr_sub_ne_zero hpos hfit (by omega)
  have hcNe0 : pts + BitVec.ofNat 64 (80 * k.toNat) ≠ 0#64 := by
    rw [hG.2.1]; exact ai_scr_sub_ne_zero hpos hfit (by omega)
  fsteps_straight; rw [h40_4, hk80, h40_3]
  refine ai_arb_sin_cos_call hSinCos hwf3 (by decide) hsNe0 hcNe0 (fperm% h3d)
    (fun rc4 st4 vS vC m4 _ hwf4 hExt34 => ⟨?_, ?_⟩)
  · rintro rfl hm4
    have hExt04 := PoolState.Extends.trans hExt03 hExt34
    fsep_apply! [q_arbAt_mono hExt34, AcbArrayAt.mono hExt34,
      q_fmpzPolyAtCap_withDom_mono hExt34, q_arbAt_to_slot (p := aw + 120#64)] at hm4
    fguard; fsteps_straight; rw [hk80]
    refine ai_arb_bin_inplaceL_call hArbMul hwf4 (fperm% hm4)
      (fun rc5 st5 vRe m5 _ hwf5 hExt45 => ⟨?_, ?_⟩)
    · rintro rfl hm5
      have hExt05 := PoolState.Extends.trans hExt04 hExt45
      fsep_apply! [q_arbAt_mono hExt45, AcbArrayAt.mono hExt45,
        q_fmpzPolyAtCap_withDom_mono hExt45] at hm5
      fguard; fsteps_straight; rw [hk80, h40_4]
      refine ai_arb_bin_disj_call hArbMul hwf5 (fperm% hm5)
        (fun rc6 st6 vIm m6 _ hwf6 hExt56 => ⟨?_, ?_⟩)
      · rintro rfl hm6
        have hExt06 := PoolState.Extends.trans hExt05 hExt56
        fsep_apply! [q_arbAt_mono hExt56, AcbArrayAt.mono hExt56,
          q_fmpzPolyAtCap_withDom_mono hExt56, q_arbAt_to_slot (p := aw + 160#64)] at hm6
        fguard
        obtain ⟨mvR, hmR1⟩ := ai_arbAt_split_rad (fperm% hm6 :
          (ArbAt st6 (pts + BitVec.ofNat 64 (80 * k.toNat)) vRe ⋆ _) m6)
        obtain ⟨mvI, hmR2⟩ := ai_arbAt_split_rad (fperm% hmR1 :
          (ArbAt st6 (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64) vIm ⋆ _) m6)
        fsteps_straight; rw [hk80]
        refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
        refine ⟨_, fperm% hmR2, fun mZ1 hmZ1 => ?_⟩
        fsteps_straight; rw [hk80]
        rw [show pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64 + 24#64 =
            pts + BitVec.ofNat 64 (80 * k.toNat) + 64#64 by rw [BitVec.add_assoc]; rfl] at hmZ1
        refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
        refine ⟨_, fperm% hmZ1, fun mZ2 hmZ2 => ?_⟩
        obtain ⟨vPt, hmPt⟩ := ai_acb_zero_rad_repack (p := pts + BitVec.ofNat 64 (80 * k.toNat))
          (fperm% hmZ2 : (ArfAt st6 (pts + BitVec.ofNat 64 (80 * k.toNat)) mvR ⋆
            MagAt (pts + BitVec.ofNat 64 (80 * k.toNat) + 24#64) (some 0) ⋆
            ArfAt st6 (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64) mvI ⋆
            MagAt (pts + BitVec.ofNat 64 (80 * k.toNat) + 64#64) (some 0) ⋆ _) mZ2)
        have hApp := (acbArrayAt_append_one (st := st6) (vs := ptsPre) (v := vPt) (p := pts)
          (m := mZ2)).mp (by rw [hPreLen]; exact fperm% hmPt)
        fsteps_straight
        exact hJ14 okL mZ2 ⟨st6, Or.inr hokL1, hwf6, hExt06,
          fun h => absurd h (by rw [hokL1]; decide), fun _ => ⟨vPt, fperm% hApp⟩⟩
      · rintro rfl hm6
        have hExt06 := PoolState.Extends.trans hExt05 hExt56
        fsep_apply! [AcbArrayAt.mono hExt56, q_fmpzPolyAtCap_withDom_mono hExt56,
          q_arbAt_to_slot] at hm6
        have hSlBack := ai_repack_slot_split1 (p := pts) (k := k.toNat) (d := d) (by omega)
          (fperm% hm6 : (ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat)) ⋆
            ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64) ⋆
            AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (k.toNat + 1))) (d - (k.toNat + 1)) ⋆ _) m6)
        fguard; fsteps_straight
        exact hJ14 0#64 m6 ⟨st6, Or.inl rfl, hwf6, hExt06,
          fun _ => hFailInitK hwf6 hExt06 (fperm% hSlBack), fun h => absurd h (by decide)⟩
    · rintro rfl hm5
      have hExt05 := PoolState.Extends.trans hExt04 hExt45
      fsep_apply! [AcbArrayAt.mono hExt45, q_fmpzPolyAtCap_withDom_mono hExt45,
        q_arbAt_to_slot] at hm5
      have hSlBack := ai_repack_slot_split1 (p := pts) (k := k.toNat) (d := d) (by omega)
        (fperm% hm5 : (ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat)) ⋆
          ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64) ⋆
          AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (k.toNat + 1))) (d - (k.toNat + 1)) ⋆ _) m5)
      fguard; fsteps_straight
      exact hJ14 0#64 m5 ⟨st5, Or.inl rfl, hwf5, hExt05,
        fun _ => hFailInitK hwf5 hExt05 (fperm% hSlBack), fun h => absurd h (by decide)⟩
  · rintro rfl hm4
    have hExt04 := PoolState.Extends.trans hExt03 hExt34
    fsep_apply! [AcbArrayAt.mono hExt34, q_fmpzPolyAtCap_withDom_mono hExt34,
      q_arbAt_to_slot] at hm4
    have hSlBack := ai_repack_slot_split1 (p := pts) (k := k.toNat) (d := d) (by omega)
      (fperm% hm4 : (ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat)) ⋆
        ArbSlot (pts + BitVec.ofNat 64 (80 * k.toNat) + 40#64) ⋆
        AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (k.toNat + 1))) (d - (k.toNat + 1)) ⋆ _) m4)
    fguard; fsteps_straight
    exact hJ14 0#64 m4 ⟨st4, Or.inl rfl, hwf4, hExt04,
      fun _ => hFailInitK hwf4 hExt04 (fperm% hSlBack), fun h => absurd h (by decide)⟩

@[expose] noncomputable def aiPtsInitStepExpr {rs : List Ty}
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
  have h40_1 : (1#64 : BitVec 64) * 40 = 40#64 := rfl
  have h40_2 : (2#64 : BitVec 64) * 40 = 80#64 := rfl
  have h40_3 : (3#64 : BitVec 64) * 40 = 120#64 := rfl
  unfold aiPtsInitStepExpr
  fguard_split hkLt hkGe; rotate_left
  · have hkEq : k.toNat = d := by rw [hdBv] at hkGe; omega
    fsteps_straight
    rcases hokL01 with h0 | h1
    · exact hJ12 mL ⟨stL, region scrPtr uTot, Or.inl rfl, Or.inl h0, hwfL, hExt0L,
        fun h => absurd h (by decide), fun _ h => absurd (h.symm.trans h0) (by decide),
        fun _ _ _ h => h, hZ_L h0⟩
    · obtain ⟨vAw0, vAw1, vAw2, ptsPre, hG, hPreLen, hmL1⟩ := hO_L h1
      rw [hkEq, Nat.sub_self] at hmL1; simp only [AcbSlotsAt] at hmL1
      fsep_apply! [q_arbAt_to_slot] at hmL1
      have hawR := ai_arbSlots5_to_region200 (fperm% hmL1 :
        (ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
         ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ _) mL)
      fsep_apply [ai_region640_to_acbSlots8, ai_region48_to_magSlots3] at hawR
      exact hJ12 mL ⟨stL, AcbArrayAt stL pts ptsPre ⋆ AcbSlotsAt cands d ⋆
          AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw,
        Or.inl rfl, Or.inr h1, hwfL, hExt0L,
        fun h => absurd h (by decide),
        fun _ _ => ⟨hG, ptsPre, by omega, fun _ h => h⟩,
        fun _ h => absurd h (by rw [h1]; decide),
        fperm% [AiWSlots8, AiMwSlots3] hawR⟩
  fguard_split hokLNz hokLZ; rotate_left
  · fsteps_straight
    exact hJ12 mL ⟨stL, region scrPtr uTot, Or.inl rfl, Or.inl hokLZ, hwfL, hExt0L,
      fun h => absurd h (by decide),
      fun _ h => absurd (h.symm.trans hokLZ) (by decide),
      fun _ _ _ h => h, hZ_L hokLZ⟩
  have hkNat : k.toNat < d := by rw [hdBv] at hkLt; exact hkLt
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
    have hToSl : ∀ m0, AcbArrayAt stX pts ptsPre m0 → AcbSlotsAt pts k.toNat m0 :=
      fun _ ha => hPreLen ▸ acbArrayAt_to_slots ha
    fsep_apply [hToSl] at hmX
    have hpsAll := (acbSlotsAt_append (p := pts) (n1 := k.toNat) (n2 := d - k.toNat)
      (m := mX)).mp (fperm% hmX :
        (AcbSlotsAt pts k.toNat ⋆
          AcbSlotsAt (pts + BitVec.ofNat 64 (80 * k.toNat)) (d - k.toNat) ⋆ _) mX)
    rw [show k.toNat + (d - k.toNat) = d by omega] at hpsAll
    have hReg := ai_collapse_aw5 hcap hd64 hu5 hG (fperm% hpsAll :
      (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
       ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆ _) mX)
    exact fperm% hReg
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
    fsteps_straight
    refine hBack okN (k + 1#64) mN (by rw [hk1]; omega)
      ⟨stN, hokN01, by rw [hk1]; omega, hwfN, hExt0N, hNZ, fun h1 => ?_⟩
    obtain ⟨vNew, hmNO⟩ := hNO h1
    exact ⟨vAw0, vAw1, vAw2, ptsPre ++ [vNew], hG, by simp [hPreLen, hk1], by rw [hk1]; exact hmNO⟩
  · intro _ hJ14
    fsteps_straight; rw [h40_3]
    refine ai_arb_set_si_call hArbSetSi hwfL (fperm% hmL1)
      (fun rc1 st1 m1 _ hwf1 hExtL1 => ⟨?_, ?_⟩)
    · rintro rfl hm1
      have hExt01 := PoolState.Extends.trans hExt0L hExtL1
      fsep_apply! [q_arbAt_mono hExtL1, AcbArrayAt.mono hExtL1,
        q_fmpzPolyAtCap_withDom_mono hExtL1] at hm1
      fguard; fsteps_straight; rw [h40_3, h40_1]
      refine ai_arb_bin_inplaceL_call hArbMul hwf1 (fperm% hm1)
        (fun rc2 st2 va3 m2 _ hwf2 hExt12 => ⟨?_, ?_⟩)
      · rintro rfl hm2
        have hExt02 := PoolState.Extends.trans hExt01 hExt12
        fsep_apply! [q_arbAt_mono hExt12, AcbArrayAt.mono hExt12,
          q_fmpzPolyAtCap_withDom_mono hExt12] at hm2
        fguard; fsteps_straight; rw [h40_3, h40_2]
        refine ai_arb_bin_inplaceL_call hArbAdd hwf2 (fperm% hm2)
          (fun rc3 st3 va3' m3 _ hwf3 hExt23 => ⟨?_, ?_⟩)
        · rintro rfl hm3
          have hExt03 := PoolState.Extends.trans hExt02 hExt23
          fsep_apply! [q_arbAt_mono hExt23, AcbArrayAt.mono hExt23,
            q_fmpzPolyAtCap_withDom_mono hExt23] at hm3
          fguard
          exact ai_pts_init_sincos_wp hArbMul hSinCos hMagZero hcap hpos hfit hd64 hu5 hG
            hkNat hokL1 hPreLen hk80 hwf3 hExt03 (fperm% hm3) hFailInitK hJ14
        · rintro rfl hm3
          have hExt03 := PoolState.Extends.trans hExt02 hExt23
          fsep_apply! [AcbArrayAt.mono hExt23, q_fmpzPolyAtCap_withDom_mono hExt23,
            q_arbAt_to_slot] at hm3
          fguard; fsteps_straight
          exact hJ14 0#64 m3 ⟨st3, Or.inl rfl, hwf3, hExt03,
            fun _ => hFailInitK hwf3 hExt03 (fperm% hm3), fun h => absurd h (by decide)⟩
      · rintro rfl hm2
        have hExt02 := PoolState.Extends.trans hExt01 hExt12
        fsep_apply! [AcbArrayAt.mono hExt12, q_fmpzPolyAtCap_withDom_mono hExt12,
          q_arbAt_to_slot] at hm2
        fguard; fsteps_straight
        exact hJ14 0#64 m2 ⟨st2, Or.inl rfl, hwf2, hExt02,
          fun _ => hFailInitK hwf2 hExt02 (fperm% hm2), fun h => absurd h (by decide)⟩
    · rintro rfl hm1
      have hExt01 := PoolState.Extends.trans hExt0L hExtL1
      fsep_apply! [AcbArrayAt.mono hExtL1, q_fmpzPolyAtCap_withDom_mono hExtL1,
        q_arbAt_to_slot] at hm1
      fguard; fsteps_straight
      exact hJ14 0#64 m1 ⟨st1, Or.inl rfl, hwf1, hExt01,
        fun _ => hFailInitK hwf1 hExt01 (fperm% hm1), fun h => absurd h (by decide)⟩

end

end LeanQbe.T.Examples.Flint.Proofs
