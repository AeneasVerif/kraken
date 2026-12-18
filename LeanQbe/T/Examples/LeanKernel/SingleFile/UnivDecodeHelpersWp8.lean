/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Universal `∀ bs : List UInt8` Mode-V Pin (`induct`/`ctor`) & Spec Decoder WPs
(`SingleFile/UnivDecodeHelpersWp8`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`) universal `∀ bs : List UInt8` WPs
completing Mode-V pin & spec decoding in `SingleFile/Decode.lean`:
1. `lk_sf_dec_pin_one_univ_wp`: master universal WP across ALL 5 `ConstantInfo` pin kinds
   (`0` thmInfo, `1` defnInfo, `2` inductInfo with Lean 4.38 7-flag layout, `3` ctorInfo,
   `5` quotInfo, plus invalid kinds & all cursor/bounds/OOM rollback paths).
2. `lk_sf_dec_mode_v_spec_univ_wp`: universal WP for `lk_sf_dec_mode_v_spec` (6 optional
   table lookups, `num_pins * 32` allocation + zeroing, `num_pins` pin decode loop, and
   `lk_sf_free_mode_v_spec` rollback on any failure).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeHelpersWp8 leaked arch imports: {arch.toList}"

/-! ## 1. Pin Kinds `2` (`inductInfo`) & `3` (`ctorInfo`) + `lk_sf_dec_pin_one_univ_wp` -/

private theorem bag_opt3_step1 (a b c ex rest : Bag) :
    bagAdd a (bagAdd b (bagAdd c (bagAdd ex rest))) =
      bagAdd a (bagAdd b (bagAdd c (bagAdd ex rest))) := rfl

private theorem bag_opt3_step2 (ex1 b c ex rest : Bag) :
    bagAdd ex1 (bagAdd b (bagAdd c (bagAdd ex rest))) =
      bagAdd b (bagAdd c (bagAdd (bagAdd ex1 ex) rest)) := by
  funext q; dsimp only [bagAdd]; omega

private theorem bag_opt3_step3 (ex2 c ex rest : Bag) :
    bagAdd ex2 (bagAdd c (bagAdd ex rest)) =
      bagAdd c (bagAdd (bagAdd ex2 ex) rest) := by
  funext q; dsimp only [bagAdd]; omega

private theorem bag_swap_head2 (a b c : Bag) :
    bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := by
  funext q; dsimp only [bagAdd]; omega

private theorem dec_pin_opt_dec1_wp {M : DecodeModel} {Γ : Env}
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec M))
    {rt a : BitVec 64} {st : M.St} {ex0 roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {tail : Expr Val Cont [i32]}
    (hm : (M.inv rt st (bagAdd (bagOfOpt a) (bagAdd ex0 roots)) ⋆ F) m)
    (hk : ∀ st1 ex1 m1, M.PreservesRoots st st1 roots →
      (M.inv rt st1 (bagAdd ex1 roots) ⋆ F) m1 → wp Γ Q X tail m1) :
    wp Γ Q X (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => tail) Blocks.nil)
      (fun Js => Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
          args := (Arg.var a, Arg.imm (t := i64) 0, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var a, ())
            fun _ => Expr.jump Js.fst ())
          (Expr.jump Js.fst ()))) m := by
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jd, ⟨⟩⟩ ⟨hJd, _⟩; dsimp only [Blocks.get] at hJd
    by_cases ha0 : a = 0#64
    · have hgo : _Jd () m := hJd () m (hk st ex0 m (DecodeModel.PreservesRoots.refl _ _)
        (by rw [ha0, bagOfOpt_zero, bagAdd_empty_left] at hm; exact hm))
      clear hJd hk; subst ha0; sym => fsteps
    · sym => fsteps; ftactic =>
        rw [bagOfOpt_ne_zero ha0] at hm
        refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
        refine ⟨st, bagAdd ex0 roots, F, hm, fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
        rw [← bagAdd_assoc] at hm1
        have hgo : _Jd () m1 := hJd () m1 (hk st1 (bagAdd ex1 ex0) m1
          (DecodeModel.PreservesRoots.of_add_right hp1) hm1)
        clear hJd hk; sym => fsteps

private theorem dec_pin_dec3_cps {M : DecodeModel} {Γ : Env}
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec M))
    {rt a b cObj : BitVec 64} {st : M.St} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {k : Expr Val Cont [i32]}
    (hm : (M.inv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b)
        (bagAdd (bagSingle cObj) roots))) ⋆ F) m)
    (hk : ∀ st3 ex3 m3, M.PreservesRoots st st3 roots →
      (M.inv rt st3 (bagAdd ex3 roots) ⋆ F) m3 → wp Γ Q X k m3) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var a, ())
      fun _ => Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var b, ())
      fun _ => Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var cObj, ())
      fun _ => k) m := by
  refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
  refine ⟨st, bagAdd (bagSingle b) (bagAdd (bagSingle cObj) roots), F, hm,
    fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
  rw [bag_swap_head2] at hm1
  refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
  refine ⟨st1, bagAdd ex1 (bagAdd (bagSingle cObj) roots), F, hm1,
    fun _ st2 ex2 m2 hp2 hm2 => ?_⟩
  have hsw : bagAdd ex2 (bagAdd ex1 (bagAdd (bagSingle cObj) roots)) =
      bagAdd (bagSingle cObj) (bagAdd (bagAdd ex2 ex1) roots) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hsw] at hm2
  refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
  refine ⟨st2, bagAdd (bagAdd ex2 ex1) roots, F, hm2, fun _ st3 ex3 m3 hp3 hm3 => ?_⟩
  rw [← bagAdd_assoc] at hm3
  exact hk st3 (bagAdd ex3 (bagAdd ex2 ex1)) m3
    (((DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right hp1)).trans
      (DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right hp2))).trans
      (DecodeModel.PreservesRoots.of_add_right hp3)) hm3

private theorem dec_pin_store_ci_wp {M : DecodeModel} {Γ : Env}
    (hInc : Γ.Has "lk_inc" (lkIncObjSpec M))
    {rt c tbl out ci ni : BitVec 64} {pk : BitVec 32} {m0 mF : Mem 64}
    {Q : Post [i32]} {X : XPost} (E : PinOneCtx M rt c tbl out m0 Q)
    {posF : Nat} {stF : M.St} {exF : Bag}
    (hposF : posF ≤ E.bs.length) (hniLt : ni.toNat < E.nps.length)
    (hniSz : ni.toNat < E.nvs.size) (hdenN0 : M.den E.st (E.nps[ni.toNat]'hniLt)
      (.name (E.nvs[ni.toNat]'hniSz)))
    (hnmPosR : 0 < E.roots (E.nps[ni.toNat]'hniLt))
    (hpF : M.PreservesRoots E.st stF E.roots)
    (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆ E.sfCur posF 0#32) mF)
    (hOk : ci ≠ 0#64 → exF = bagSingle ci ∧
      ∃ pM : UnivPinSpec, univDecPinOne E.nvs E.evs (E.bs.drop E.pos) =
        some (pM, E.bs.drop posF) ∧ pM.name = E.nvs[ni.toNat]'hniSz ∧
        M.denCinfo stF ci pM.expected ∧ pk.toNat = pM.pinKind) :
    wp Γ Q X (Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
        args := (Arg.var ci, Arg.imm (t := i64) 0, ()) } fun p34 =>
      Expr.jnz (Arg.var p34.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var c, Arg.imm (t := i64) 24, ()) } fun p =>
          Expr.store (t := i32) (Arg.imm 2) (Arg.var p.fst) (Expr.ret (Arg.imm (t := i32) 0, ())))
        (Expr.load i64 (Arg.var tbl) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var ni, Arg.imm (t := i64) 8, ()) } fun p35 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ld, Arg.var p35.fst, ()) } fun p36 =>
              Expr.load i64 (Arg.var p36.fst) fun ld1 =>
                Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var ld1, ()) fun _ =>
                  Expr.load i64 (Arg.var tbl) fun ld2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var ni, Arg.imm (t := i64) 8, ()) } fun p38 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ld2, Arg.var p38.fst, ()) } fun p39 =>
                        Expr.load i64 (Arg.var p39.fst) fun ld3 =>
                          Expr.store (t := i64) (Arg.var ld3) (Arg.var out)
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var out, Arg.imm (t := i64) 8, ()) } fun p40 =>
                              Expr.store (t := i64) (Arg.var ci) (Arg.var p40.fst)
                                (Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var out, Arg.imm (t := i64) 16, ()) } fun p41 =>
                                  Expr.store (t := i32) (Arg.var pk) (Arg.var p41.fst)
                                    (Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var out, Arg.imm (t := i64) 20, ()) }
                                      fun p42 =>
                                      Expr.store (t := i32) (Arg.imm 0) (Arg.var p42.fst)
                                        (Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var out, Arg.imm (t := i64) 24, ()) }
                                          fun p43 =>
                                          Expr.store (t := i64) (Arg.imm 0) (Arg.var p43.fst)
                                            (Expr.ret (Arg.imm (t := i32) 1, ())))))))) mF := by
  by_cases hci0 : ci = 0#64
  · subst hci0; dsimp only [PinOneCtx.sfCur] at hmF; unfold sfCursorMem at hmF
    sym => fsteps; ftactic =>
      exact E.fail hposF hpF (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc)
  · obtain ⟨hexF, pM, hdecP, hnmEq, hdenCi, hpkP⟩ := hOk hci0
    subst hexF
    obtain ⟨RnF, hmFNm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := mF)
      (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hmF; framecalc using hmF)
    have hKeepF : ∃ _ : Unit, _ := ⟨(), hmF⟩; clear hmF
    sym => fsteps; ftactic =>
      rcases hKeepF with ⟨_, hmF⟩; clear hmFNm
      refine sf_wp_call_m hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
      refine ⟨rt, stF, bagAdd (bagSingle ci) E.roots, E.sfCur posF 0#32,
        bagAdd_pos_right hnmPosR, hmF, fun st8 m8 hp8 hm8 => ?_⟩
      clear hmF
      obtain ⟨Rn8, hm8Nm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m8)
        (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm8; framecalc using hm8)
      have hKeep8 : ∃ _ : Unit, _ := ⟨(), hm8⟩; clear hm8
      sym => fsteps; ftactic =>
        rcases hKeep8 with ⟨_, hm8⟩; clear hm8Nm
        dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm8; unfold univPinEntryMem at hm8
        sym => fsteps; ftactic =>
          refine E.hk 1#32 posF 0#32 st8 (E.nps[ni.toNat]'hniLt) ci 0#64 pk 0#32
            (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt)) (bagSingle ci)) _ hposF
            (hpF.trans (DecodeModel.PreservesRoots.of_add_right hp8))
            (by unfold univPinEntryMem; rw [bagAdd_assoc]; framecalc)
            (fun h => absurd h (by decide)) fun _ =>
            ⟨rfl, rfl, M.den_ne_zero E.st _ _ hdenN0, hci0, rfl, rfl, pM, hdecP,
              by rw [hnmEq]; exact hp8.1 _ _ (bagAdd_pos_right hnmPosR)
                   (hpF.1 _ _ hnmPosR hdenN0),
              hp8.1 _ _ (bagAdd_pos_left (bagSingle_pos ci)) hdenCi, hpkP⟩

private theorem dec_pin_2_finish_wp {M : DecodeModel} {Γ : Env}
    (hMV : DecodeModeVSpecs M Γ)
    {rt c tbl out cv npN niN allO ctsO nnN : BitVec 64} {fl : BitVec 32}
    {m0 mC : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx M rt c tbl out m0 Q)
    {pos10 : Nat} {stC : M.St} {cvM : LkConstantVal} {npV nidxV nnV : BitVec 64}
    {allM ctsM : List LkName} {J : Cont [i64]}
    (hpos10 : pos10 ≤ E.bs.length)
    (hp0C : M.PreservesRoots E.st stC E.roots)
    (hdenCv : M.den stC cv (.cval cvM)) (hdenNp : M.den stC npN (.nat npV.toNat))
    (hdenNi : M.den stC niN (.nat nidxV.toNat)) (hdenAll : M.den stC allO (.nameList allM))
    (hdenCts : M.den stC ctsO (.nameList ctsM)) (hdenNn : M.den stC nnN (.nat nnV.toNat))
    (hmC : (M.inv rt stC (bagAdd (bagSingle cv) (bagAdd (bagSingle npN) (bagAdd (bagSingle niN)
      (bagAdd (bagSingle allO) (bagAdd (bagSingle ctsO) (bagAdd (bagSingle nnN) E.roots)))))) ⋆
      E.sfCur pos10 0#32) mC)
    (hAfterCi : ∀ (ci : BitVec 64) (stF : M.St) (exF : Bag) (mF : Mem 64),
      M.PreservesRoots E.st stF E.roots →
      (M.inv rt stF (bagAdd exF E.roots) ⋆ E.sfCur pos10 0#32) mF →
      (ci ≠ 0#64 → exF = bagSingle ci ∧
        let f := fl.toNat
        let iv : LkInductiveVal :=
          { toConstantVal := cvM, numParams := npV.toNat, numIndices := nidxV.toNat
          , all := allM, ctors := ctsM, numNested := nnV.toNat
          , isRec := (f &&& 1) != 0, isUnsafe := (f &&& 2) != 0
          , isImpredicative := (f &&& 4) != 0, isK := (f &&& 8) != 0
          , hasProjections := (f &&& 16) != 0, hasEta := (f &&& 32) != 0
          , hasLargeElim := (f &&& 64) != 0, isReflexive := false }
        M.denCinfo stF ci (.inductInfo iv)) →
      wp Γ Q X (Expr.jump J (Arg.var ci, ())) mF) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lk_induct_val_mk"
      (Arg.var rt, Arg.var cv, Arg.var npN, Arg.var niN, Arg.var allO, Arg.var ctsO, ())
      fun p1 => Expr.call (as := [i64, i64, i64, i32]) (bs := [i64]) "lk_induct_val_finish"
        (Arg.var rt, Arg.var p1.fst, Arg.var nnN, Arg.var fl, ())
        fun p2 => Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
            args := (Arg.var p2.fst, Arg.imm (t := i64) 0, ()) } fun p3 =>
          Expr.jnz (Arg.var p3.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var c, Arg.imm (t := i64) 24, ()) } fun p4 =>
              Expr.store (t := i32) (Arg.imm 2) (Arg.var p4.fst)
                (Expr.ret (Arg.imm (t := i32) 0, ())))
            (Expr.call (as := [i64, i64]) (bs := [i64]) "lk_cinfo_mk_induct"
              (Arg.var rt, Arg.var p2.fst, ()) fun p5 =>
              Expr.jump J (Arg.var p5.fst, ()))) mC := by
  refine sf_wp_call_m hMV.hInductValMk (lkCtor5ObjSpec_mono M _) ?_ (fun _ _ h => h)
  refine ⟨stC, bagAdd (bagSingle nnN) E.roots, .cval cvM, .nat npV.toNat, .nat nidxV.toNat,
    .nameList allM, .nameList ctsM, .inductValPartial cvM npV.toNat nidxV.toNat allM ctsM,
    E.sfCur pos10 0#32, ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hdenCv, hdenNp, hdenNi, hdenAll, hdenCts, hmC,
    fun stO exO mO hpO hmO => by
      clear hAfterCi
      rw [bag_swap_head2] at hmO
      refine sf_wp_call_m hMV.hInductValFinish (lkInductValFinishObjSpec_mono M) ?_ (fun _ _ h => h)
      dsimp only [sfCps, lkInductValFinishObjSpec, vals, Arg.val]; rw [ite_eq_left rfl]
      refine ⟨stO, bagAdd exO E.roots, E.sfCur pos10 0#32, hmO, fun stF exF mF hpF hmF => ?_⟩
      rw [← bagAdd_assoc] at hmF
      dsimp only [PinOneCtx.sfCur] at hmF; unfold sfCursorMem at hmF; sym => fsteps; ftactic =>
        exact E.fail hpos10 ((hp0C.trans (DecodeModel.PreservesRoots.of_add_right hpO)).trans
          (DecodeModel.PreservesRoots.of_add_right hpF))
          (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc),
    fun iv stD mD hivNe hpD hdenIv hmD => ?_⟩
  refine sf_wp_call_m hMV.hInductValFinish (lkInductValFinishObjSpec_mono M) ?_ (fun _ _ h => h)
  dsimp only [sfCps, lkInductValFinishObjSpec, vals, Arg.val]; rw [ite_eq_right hivNe]
  refine ⟨stD, E.roots, cvM, npV.toNat, nidxV.toNat, nnV.toNat, allM, ctsM, E.sfCur pos10 0#32,
    hdenIv, hpD.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenNn, hmD,
    fun stE mE hpE hdenIvF hmE => ?_⟩
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hMV.hCinfoInduct (lkCtor1ObjSpec_mono M _) ?_ (fun _ _ h => h)
    refine ⟨stE, E.roots, _, _, E.sfCur pos10 0#32, ⟨_, rfl, rfl⟩, hdenIvF, hmE,
      fun stO exO mO hpO hmO => hAfterCi 0#64 stO exO mO
        (((hp0C.trans (DecodeModel.PreservesRoots.of_add_right hpD)).trans hpE).trans hpO) hmO
        (fun h => absurd rfl h),
      fun ci stF mF _ hpF hdenCi hmF => hAfterCi ci stF (bagSingle ci) mF
        (((hp0C.trans (DecodeModel.PreservesRoots.of_add_right hpD)).trans hpE).trans hpF) hmF
        (fun _ => ⟨rfl, hdenCi⟩)⟩

private theorem dec_pin_3_finish_wp {M : DecodeModel} {Γ : Env}
    (hMV : DecodeModeVSpecs M Γ)
    {rt c tbl out cv indP ciN npN nfN : BitVec 64} {iu : BitVec 32}
    {m0 mD : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx M rt c tbl out m0 Q)
    {pos9 : Nat} {stD : M.St} {cvM : LkConstantVal} {indM : LkName}
    {cidxV npV nfV : BitVec 64} {J : Cont [i64]}
    (hpos9 : pos9 ≤ E.bs.length)
    (hp0D : M.PreservesRoots E.st stD E.roots)
    (hdenCv : M.den stD cv (.cval cvM)) (hdenInd : M.den stD indP (.name indM))
    (hdenCiN : M.den stD ciN (.nat cidxV.toNat)) (hdenNpN : M.den stD npN (.nat npV.toNat))
    (hdenNfN : M.den stD nfN (.nat nfV.toNat))
    (hmD : (M.inv rt stD (bagAdd (bagSingle cv) (bagAdd (bagSingle indP) (bagAdd (bagSingle ciN)
      (bagAdd (bagSingle npN) (bagAdd (bagSingle nfN) E.roots))))) ⋆ E.sfCur pos9 0#32) mD)
    (hAfterCi : ∀ (ci : BitVec 64) (stF : M.St) (exF : Bag) (mF : Mem 64),
      M.PreservesRoots E.st stF E.roots →
      (M.inv rt stF (bagAdd exF E.roots) ⋆ E.sfCur pos9 0#32) mF →
      (ci ≠ 0#64 → exF = bagSingle ci ∧
        M.denCinfo stF ci (.ctorInfo ⟨cvM, indM, cidxV.toNat, npV.toNat, nfV.toNat,
          iu ≠ 0#32⟩)) →
      wp Γ Q X (Expr.jump J (Arg.var ci, ())) mF) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lk_ctor_val_mk"
      (Arg.var rt, Arg.var cv, Arg.var indP, Arg.var ciN, Arg.var npN, Arg.var nfN, ())
      fun p1 => Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_val_set_unsafe"
        (Arg.var p1.fst, Arg.var iu, ())
        fun p2 => Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
            args := (Arg.var p2.fst, Arg.imm (t := i64) 0, ()) } fun p3 =>
          Expr.jnz (Arg.var p3.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var c, Arg.imm (t := i64) 24, ()) } fun p4 =>
              Expr.store (t := i32) (Arg.imm 2) (Arg.var p4.fst)
                (Expr.ret (Arg.imm (t := i32) 0, ())))
            (Expr.call (as := [i64, i64]) (bs := [i64]) "lk_cinfo_mk_ctor"
              (Arg.var rt, Arg.var p2.fst, ()) fun p5 =>
              Expr.jump J (Arg.var p5.fst, ()))) mD := by
  refine sf_wp_call_m hMV.hCtorValMk (lkCtor5ObjSpec_mono M _) ?_ (fun _ _ h => h)
  refine ⟨stD, E.roots, .cval cvM, .name indM, .nat cidxV.toNat, .nat npV.toNat, .nat nfV.toNat,
    .ctorValPartial cvM indM cidxV.toNat npV.toNat nfV.toNat, E.sfCur pos9 0#32,
    ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hdenCv, hdenInd, hdenCiN, hdenNpN, hdenNfN, hmD,
    fun stO exO mO hpO hmO => by
      clear hAfterCi
      refine sf_wp_call_m hMV.hCtorValSetUnsafe (lkCtorValSetUnsafeObjSpec_mono M) ?_
        (fun _ _ h => h)
      dsimp only [sfCps, lkCtorValSetUnsafeObjSpec, vals, Arg.val]; rw [ite_eq_left rfl]
      dsimp only [PinOneCtx.sfCur] at hmO; unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
        exact E.fail hpos9 (hp0D.trans hpO)
          (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc),
    fun ct stE mE hctNe hpE hdenCt hmE => ?_⟩
  refine sf_wp_call_m hMV.hCtorValSetUnsafe (lkCtorValSetUnsafeObjSpec_mono M) ?_ (fun _ _ h => h)
  dsimp only [sfCps, lkCtorValSetUnsafeObjSpec, vals, Arg.val]; rw [ite_eq_right hctNe]
  refine ⟨rt, stE, E.roots, cvM, indM, cidxV.toNat, npV.toNat, nfV.toNat, E.sfCur pos9 0#32,
    hdenCt, hmE, fun stF mF hpF hdenCtF hmF => ?_⟩
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hMV.hCinfoCtor (lkCtor1ObjSpec_mono M _) ?_ (fun _ _ h => h)
    refine ⟨stF, E.roots, _, _, E.sfCur pos9 0#32, ⟨_, rfl, rfl⟩, hdenCtF, hmF,
      fun stO exO mO hpO hmO => hAfterCi 0#64 stO exO mO
        (((hp0D.trans hpE).trans hpF).trans hpO) hmO (fun h => absurd rfl h),
      fun ci stG mG _ hpG hdenCi hmG => hAfterCi ci stG (bagSingle ci) mG
        (((hp0D.trans hpE).trans hpF).trans hpG) hmG (fun _ => ⟨rfl, hdenCi⟩)⟩

private theorem dec_pin_one_2_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M))
    (hMV : DecodeModeVSpecs M Γ)
    {rt c tbl out : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx M rt c tbl out m Q) (hlt : E.pos < E.bs.length)
    (hcvOk : pinHasValidCval E.nvs E.ne.toNat (E.bs.drop (E.pos + 1)))
    (hpk : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 2#32) :
    Func.wp Γ lk_sf_dec_pin_one.body (rt, c, tbl, out, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE; have hszE := E.hszE
  rcases hcvOk with ⟨niM, lpsM0, tiM, r1, r2, r3, hd1, hniM, hdlps, hd2, htiM⟩
  have hlen1 := pin_u32_len_ge hd1; have hlen2 := pin_u32_len_ge hd2
  dsimp [lk_sf_dec_pin_one]; unfold Func.wp lk_sf_dec_pin_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [PinOneCtx.Ftbl]; framecalc using hm0,
    fun pk pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
  obtain ⟨hpos1Eq, hu8Eq⟩ := hu8 rfl
  have hpkEq : pk = 2#32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    rw [← hpk]; exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  subst hpkEq
  have hpos1Ge : pos1 + 4 ≤ E.bs.length := by rw [hpos1Eq]; simp at hlen1; omega
  unfold sfCursorMem at hm1; sym => fsteps; ftactic =>
    refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
    refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
      by unfold sfCursorMem; framecalc using hm1, fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu1 => ?_⟩
    clear hm1; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
    have he2 : err2 = 0#32 := herr2.mpr ⟨rfl, hpos1Ge⟩; subst he2
    obtain ⟨_, hu1Eq⟩ := hu1 rfl; rw [hpos1Eq] at hu1Eq; rw [hu1Eq] at hd1
    rcases Prod.mk.inj (Option.some.inj hd1) with ⟨hniEq, hr1Eq⟩; rw [← hpos1Eq] at hu1Eq
    let ni : BitVec 64 := ni32.setWidth 64
    have hniNat : ni.toNat = ni32.toNat := bv64_setWidth32_toNat ni32
    have hniLt : ni.toNat < E.nps.length := by omega
    have hniSz : ni.toNat < E.nvs.size := by omega
    have h1f : E.nn.ule ni = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
    unfold sfCursorMem at hm2
    obtain ⟨Rnp, hm2Np⟩ : ∃ Rnp, (cell (t := i32) (c + 24#64) 0#32 ⋆
        cell64 tbl E.np ⋆ cell64 (tbl + 8#64) E.nn ⋆ Rnp) m2 := by
      dsimp only [PinOneCtx.Ftbl] at hm2; unfold lkSfDecTablesMem at hm2
      exact ⟨_, by framecalc using hm2⟩
    have hKeep2 : ∃ _ : Unit, _ := ⟨(), hm2⟩; have hKeepNp : ∃ _ : Unit, _ := ⟨(), hm2Np⟩
    clear hm2 hm2Np; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; rcases hKeepNp with ⟨_, hm2Np⟩; sym => fsteps; ftactic =>
        rcases hKeep2 with ⟨_, hm2⟩; clear hm2Np
        refine sf_wp_call_m hIdx (univDecIdxListSpec_mono M) ?_ (fun _ _ h => h)
        refine ⟨LkName, LkDecVal.name, LkDecVal.nameList, E.buf, E.bs, pos2, 0#32, E.pad,
          E.st, E.nps, E.nvs, E.roots,
          lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.ep E.eps ⋆
            univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆ E.R,
          LkDecScalarVal.nameListNil, LkDecListConsStep.name, hpos2, E.hfit, E.hlenN, by omega,
          E.hfitN, E.htdN, E.hsubN,
          by dsimp only [PinOneCtx.Ftbl] at hm2; unfold sfCursorMem; framecalc using hm2,
          fun lps pos3 err3 st3 ex3 m3 hpos3 hp3 hm3 hlpsOk => ?_⟩
        clear hm2
        by_cases hlps0 : lps = 0#64
        · subst hlps0; sym => fsteps; ftactic =>
            exact E.fail hpos3 hp3
              (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl]; framecalc using hm3)
        · obtain ⟨_, he30, hex3, lpsM, hlpsDec, hdenLps⟩ := hlpsOk hlps0
          subst he30; subst hex3; rw [← hr1Eq, hlpsDec] at hdlps
          rcases Prod.mk.inj (Option.some.inj hdlps) with ⟨_, hr2Eq⟩
          have hpos3Ge : pos3 + 4 ≤ E.bs.length := by rw [← hr2Eq] at hlen2; simp at hlen2; omega
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
            refine ⟨E.buf, E.bs, pos3, 0#32, E.pad,
              M.inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos3, E.hfit,
              by dsimp only [PinOneCtx.Ftbl]; framecalc using hm3,
              fun ti32 pos4 err4 m4 hpos4 hm4 herr4 hu2 => ?_⟩
            clear hm3; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
            have he4 : err4 = 0#32 := herr4.mpr ⟨rfl, hpos3Ge⟩; subst he4
            obtain ⟨_, hu2Eq⟩ := hu2 rfl; rw [← hr2Eq, hu2Eq] at hd2
            rcases Prod.mk.inj (Option.some.inj hd2) with ⟨htiEq, _⟩
            let ti : BitVec 64 := ti32.setWidth 64
            have htiNat : ti.toNat = ti32.toNat := bv64_setWidth32_toNat ti32
            have htiLt : ti.toNat < E.eps.length := by omega
            have htiSz : ti.toNat < E.evs.size := by omega
            have h2f : E.ne.ule ti = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
            have hdenN0 := E.htdN.2.1 ni.toNat hniSz hniLt
            have hdenE0 := E.htdE.2.1 ti.toNat htiSz htiLt
            have hnmPosR : 0 < E.roots (E.nps[ni.toNat]'hniLt) :=
              E.hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero E.st _ _ hdenN0))
            have htyPosR : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
              E.hsubE _ (bagOfNzList_pos_of_getElem htiLt (M.den_ne_zero E.st _ _ hdenE0))
            unfold sfCursorMem at hm4
            obtain ⟨Rchk4, hm4Chk⟩ := E.chk_ne_name_cell (stX := st3)
              (bX := bagAdd (bagSingle lps) E.roots) (posX := pos4) (mX := m4)
              hniLt (by framecalc using hm4)
            have hKeep4 : ∃ _ : Unit, (M.inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆
                E.sfCur pos4 0#32) m4 :=
              ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc using hm4⟩
            have hKeep4C : ∃ _ : Unit, _ := ⟨(), hm4Chk⟩; clear hm4 hm4Chk
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; rcases hKeep4C with ⟨_, hm4Chk⟩; sym => fsteps; ftactic =>
                rcases hKeep4 with ⟨_, hm4⟩; clear hm4Chk
                refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨rt, st3, bagAdd (bagSingle lps) E.roots, E.sfCur pos4 0#32,
                  bagAdd_pos_right hnmPosR, hm4, fun st5 m5 hp5 hm5 => ?_⟩
                clear hm4
                obtain ⟨Rt5, hm5Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m5)
                  (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm5; framecalc using hm5)
                have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5; sym => fsteps; ftactic =>
                  rcases hKeep5 with ⟨_, hm5⟩; clear hm5Ty
                  refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨rt, st5, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                      (bagAdd (bagSingle lps) E.roots), E.sfCur pos4 0#32,
                    bagAdd_pos_right (bagAdd_pos_right htyPosR), hm5, fun st6 m6 hp6 hm6 => ?_⟩
                  clear hm5
                  have hp36 : M.PreservesRoots E.st st6 E.roots :=
                    (hp3.trans (DecodeModel.PreservesRoots.of_add_right hp5)).trans
                      (DecodeModel.PreservesRoots.of_add_right
                        (DecodeModel.PreservesRoots.of_add_right hp6))
                  dsimp only [Arg.val] at hm6
                  have hbagCv : bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                      (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                        (bagAdd (bagSingle lps) E.roots)) =
                      bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                        (bagAdd (bagSingle lps) (bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                          E.roots)) := by funext q; dsimp only [bagAdd]; omega
                  rw [hbagCv] at hm6
                  obtain ⟨Rn6, hm6Nm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m6)
                    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm6; framecalc using hm6)
                  obtain ⟨Rt6, hm6Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m6)
                    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm6; framecalc using hm6)
                  have hKeepT6 : ∃ _ : Unit, _ := ⟨(), hm6Ty⟩
                  have hKeep6 : ∃ _ : Unit, _ := ⟨(), hm6⟩; clear hm6 hm6Ty
                  sym => fsteps; ftactic =>
                    clear hm6Nm; rcases hKeepT6 with ⟨_, hm6Ty⟩; sym => fsteps; ftactic =>
                      rcases hKeep6 with ⟨_, hm6⟩; clear hm6Ty
                      let cvM : LkConstantVal :=
                        { name := E.nvs[ni.toNat]'hniSz, levelParams := lpsM
                        , type := E.evs[ti.toNat]'htiSz }
                      refine sf_wp_call_m hMV.hCvalMk (lkCtor3ObjSpec_mono M _) ?_ (fun _ _ h => h)
                      refine ⟨st6, E.roots, .name (E.nvs[ni.toNat]'hniSz), .nameList lpsM,
                        .expr (E.evs[ti.toNat]'htiSz), .cval cvM, E.sfCur pos4 0#32,
                        ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                        hp6.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                          (hp5.1 _ _ (bagAdd_pos_right hnmPosR) (hp3.1 _ _ hnmPosR hdenN0)),
                        hp6.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                          (hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenLps),
                        hp6.1 _ _ (bagAdd_pos_right (bagAdd_pos_right htyPosR))
                          (hp5.1 _ _ (bagAdd_pos_right htyPosR) (hp3.1 _ _ htyPosR hdenE0)),
                        hm6,
                        fun stO exO mO hpO hmO => by
                          dsimp only [PinOneCtx.sfCur] at hmO; unfold sfCursorMem at hmO
                          sym => fsteps; ftactic =>
                            exact E.fail hpos4 (hp36.trans hpO)
                              (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc),
                        fun cv st7 m7 hcvNe hp7 hdenCv hm7 => ?_⟩
                      have hp07 : M.PreservesRoots E.st st7 E.roots := hp36.trans hp7
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jci, ⟨⟩⟩ ⟨hJci, _⟩; dsimp only [Blocks.get] at hJci
                        have hAfterCi (ci : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag)
                            (mF : Mem 64) (hposF : posF ≤ E.bs.length)
                            (hpF : M.PreservesRoots E.st stF E.roots)
                            (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆ E.sfCur posF 0#32) mF)
                            (hOk : ci ≠ 0#64 → exF = bagSingle ci ∧
                              ∃ pM : UnivPinSpec, univDecPinOne E.nvs E.evs (E.bs.drop E.pos) =
                                some (pM, E.bs.drop posF) ∧ pM.name = cvM.name ∧
                                M.denCinfo stF ci pM.expected ∧ 2 = pM.pinKind) :
                            _Jci (ci, ()) mF := by
                          apply hJci; clear hJci
                          exact dec_pin_store_ci_wp hMV.hInc E hposF hniLt hniSz hdenN0 hnmPosR
                            hpF hmF hOk
                        clear hJci
                        sym => fsteps; ftactic =>
                          refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos4, 0#32, E.pad,
                            M.inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl, hpos4, E.hfit,
                            by dsimp only [PinOneCtx.sfCur] at hm7; framecalc using hm7,
                            fun npV pos5 err5 m5 hpos5 hm5 herr5 hu64a => ?_⟩
                          clear hm7
                          refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos5, err5, E.pad,
                            M.inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl, hpos5, E.hfit,
                            hm5, fun nidxV pos6 err6 m6 hpos6 hm6 herr6 hu64b => ?_⟩
                          clear hm5
                          obtain ⟨Rnp6, hm6Np⟩ : ∃ Rnp6, (cell64 tbl E.np ⋆
                              cell64 (tbl + 8#64) E.nn ⋆ Rnp6) m6 := by
                            dsimp only [PinOneCtx.Ftbl] at hm6; unfold lkSfDecTablesMem at hm6
                            exact ⟨_, by framecalc using hm6⟩
                          have hKeep6 : ∃ _ : Unit, _ := ⟨(), hm6⟩; clear hm6
                          sym => fsteps; ftactic =>
                            rcases hKeep6 with ⟨_, hm6⟩; clear hm6Np
                            refine sf_wp_call_m hIdx (univDecIdxListSpec_mono M) ?_ (fun _ _ h => h)
                            refine ⟨LkName, LkDecVal.name, LkDecVal.nameList, E.buf, E.bs, pos6,
                              err6, E.pad, st7, E.nps, E.nvs, bagAdd (bagSingle cv) E.roots,
                              lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.ep
                                E.eps ⋆ univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆ E.R,
                              LkDecScalarVal.nameListNil, LkDecListConsStep.name, hpos6, E.hfit,
                              E.hlenN, by omega, E.hfitN, E.htdN.preserve E.hsubN hp07.1,
                              fun _ h => bagAdd_pos_right (E.hsubN _ h),
                              by dsimp only [PinOneCtx.Ftbl] at hm6; framecalc using hm6,
                              fun allO pos7 err7 st8 ex8 m7 hpos7 hp8 hm7 hallOk => ?_⟩
                            clear hm6
                            by_cases hall0 : allO = 0#64
                            · subst hall0; clear hAfterCi; sym => fsteps; ftactic =>
                                rw [bagAdd_swap2] at hm7
                                refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M) ?_
                                  (fun _ _ h => h)
                                refine ⟨st8, bagAdd ex8 E.roots, E.sfCur pos7 err7,
                                  by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl]
                                     framecalc using hm7,
                                  fun _ stD exD mD hpD hmD => ?_⟩
                                rw [← bagAdd_assoc] at hmD; sym => fsteps; ftactic =>
                                  exact E.fail hpos7 ((hp07.trans
                                    (DecodeModel.PreservesRoots.of_add_right hp8)).trans
                                    (DecodeModel.PreservesRoots.of_add_right hpD)) hmD
                            · obtain ⟨he60, he70, hex8, allM, hallDec, hdenAll⟩ := hallOk hall0
                              subst he60; subst he70; subst hex8
                              have ⟨he50, _⟩ := herr6.mp rfl
                              have ⟨_, hu64aEq⟩ := hu64a he50; have ⟨_, hu64bEq⟩ := hu64b rfl
                              have hp08 : M.PreservesRoots E.st st8 E.roots :=
                                hp07.trans (DecodeModel.PreservesRoots.of_add_right hp8)
                              obtain ⟨Rnp7, hm7Np⟩ : ∃ Rnp7, (cell64 tbl E.np ⋆
                                  cell64 (tbl + 8#64) E.nn ⋆ Rnp7) m7 := by
                                unfold lkSfDecTablesMem at hm7; exact ⟨_, by framecalc using hm7⟩
                              have hKeep7 : ∃ _ : Unit, _ := ⟨(), hm7⟩; clear hm7
                              sym => fsteps; ftactic =>
                                rcases hKeep7 with ⟨_, hm7⟩; clear hm7Np
                                refine sf_wp_call_m hIdx (univDecIdxListSpec_mono M) ?_
                                  (fun _ _ h => h)
                                refine ⟨LkName, LkDecVal.name, LkDecVal.nameList, E.buf, E.bs, pos7,
                                  0#32, E.pad, st8, E.nps, E.nvs,
                                  bagAdd (bagSingle allO) (bagAdd (bagSingle cv) E.roots),
                                  lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.ep
                                    E.eps ⋆ univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆
                                    E.R, LkDecScalarVal.nameListNil, LkDecListConsStep.name, hpos7,
                                  E.hfit, E.hlenN, by omega, E.hfitN,
                                  E.htdN.preserve E.hsubN hp08.1,
                                  fun _ h => bagAdd_pos_right (bagAdd_pos_right (E.hsubN _ h)),
                                  by framecalc using hm7,
                                  fun ctsO pos8 err8 st9 ex9 m8 hpos8 hp9 hm8 hctsOk => ?_⟩
                                clear hm7
                                by_cases hcts0 : ctsO = 0#64
                                · subst hcts0; clear hAfterCi; sym => fsteps; ftactic =>
                                    have hsw1 : bagAdd ex9 (bagAdd (bagSingle allO)
                                        (bagAdd (bagSingle cv) E.roots)) =
                                        bagAdd (bagSingle cv) (bagAdd (bagSingle allO)
                                          (bagAdd ex9 E.roots)) := by
                                      funext q; dsimp only [bagAdd]; omega
                                    rw [hsw1] at hm8
                                    refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M) ?_
                                      (fun _ _ h => h)
                                    refine ⟨st9, bagAdd (bagSingle allO) (bagAdd ex9 E.roots),
                                      E.sfCur pos8 err8,
                                      by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl]
                                         framecalc using hm8,
                                      fun _ stD1 exD1 mD1 hpD1 hmD1 => ?_⟩
                                    rw [bag_swap_head2] at hmD1; sym => fsteps; ftactic =>
                                      refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M) ?_
                                        (fun _ _ h => h)
                                      refine ⟨stD1, bagAdd exD1 (bagAdd ex9 E.roots),
                                        E.sfCur pos8 err8, hmD1,
                                        fun _ stD2 exD2 mD2 hpD2 hmD2 => ?_⟩
                                      have hmg : bagAdd exD2 (bagAdd exD1 (bagAdd ex9 E.roots)) =
                                          bagAdd (bagAdd exD2 (bagAdd exD1 ex9)) E.roots := by
                                        funext q; dsimp only [bagAdd]; omega
                                      rw [hmg] at hmD2; sym => fsteps; ftactic =>
                                        exact E.fail hpos8 (((hp08.trans
                                          (DecodeModel.PreservesRoots.of_add_right
                                            (DecodeModel.PreservesRoots.of_add_right hp9))).trans
                                          (DecodeModel.PreservesRoots.of_add_right
                                            (DecodeModel.PreservesRoots.of_add_right hpD1))).trans
                                          (DecodeModel.PreservesRoots.of_add_right
                                            (DecodeModel.PreservesRoots.of_add_right hpD2))) hmD2
                                · obtain ⟨_, he80, hex9, ctsM, hctsDec, hdenCts⟩ := hctsOk hcts0
                                  subst he80; subst hex9
                                  have hp09 : M.PreservesRoots E.st st9 E.roots :=
                                    hp08.trans (DecodeModel.PreservesRoots.of_add_right
                                      (DecodeModel.PreservesRoots.of_add_right hp9))
                                  let r9 := bagAdd (bagSingle ctsO) (bagAdd (bagSingle allO)
                                    (bagAdd (bagSingle cv) E.roots))
                                  sym => fsteps; ftactic =>
                                    refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                                    refine ⟨E.buf, E.bs, pos8, 0#32, E.pad,
                                      M.inv rt st9 r9 ⋆ E.Ftbl, hpos8, E.hfit,
                                      by dsimp only [r9, PinOneCtx.Ftbl]; framecalc using hm8,
                                      fun nnV pos9 err9 m9 hpos9 hm9 herr9 hu64c => ?_⟩
                                    clear hm8
                                    refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
                                    refine ⟨E.buf, E.bs, pos9, err9, E.pad,
                                      M.inv rt st9 r9 ⋆ E.Ftbl, hpos9, E.hfit, hm9,
                                      fun fl pos10 err10 m10 hpos10 hm10 herr10 hufl => ?_⟩
                                    clear hm9; unfold sfCursorMem at hm10
                                    by_cases he10 : err10 ≠ 0#32
                                    · clear hAfterCi; sym => fsteps; ftactic =>
                                        have hsw : r9 = bagAdd (bagSingle cv) (bagAdd
                                            (bagSingle allO)
                                            (bagAdd (bagSingle ctsO) E.roots)) := by
                                          funext q; dsimp only [r9, bagAdd]; omega
                                        rw [hsw] at hm10
                                        refine dec_pin_dec3_cps hMV.hDec
                                          (F := E.sfCur pos10 err10) (m := m10)
                                          (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                              framecalc using hm10)
                                          fun stD3 exD3 mD3 hpD3 hmD3 => ?_
                                        sym => fsteps; ftactic =>
                                          exact E.fail hpos10 (hp09.trans hpD3) hmD3
                                    · have he100 : err10 = 0#32 := Classical.not_not.mp he10
                                      subst he100
                                      have ⟨he90, _⟩ := herr10.mp rfl
                                      have ⟨_, hu64cEq⟩ := hu64c he90
                                      have ⟨_, huflEq⟩ := hufl rfl
                                      sym => fsteps; ftactic =>
                                        refine nat_u64_opt_cps hMV.hNatU64
                                          (F := E.sfCur pos10 0#32)
                                          (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                              framecalc using hm10)
                                          fun npN stA exA mA hpA hnpOk hmA => ?_
                                        clear hm10
                                        refine nat_u64_opt_cps hMV.hNatU64
                                          (F := E.sfCur pos10 0#32) hmA
                                          fun niN stB exB mB hpB hniOk hmB => ?_
                                        clear hmA
                                        refine nat_u64_opt_cps hMV.hNatU64
                                          (F := E.sfCur pos10 0#32) hmB
                                          fun nnN stC exC mC hpC hnnOk hmC => ?_
                                        clear hmB
                                        have hp9C : M.PreservesRoots st9 stC r9 :=
                                          (hpA.trans (DecodeModel.PreservesRoots.of_add_right
                                            (DecodeModel.PreservesRoots.of_add_right hpB))).trans
                                            (DecodeModel.PreservesRoots.of_add_right
                                              (DecodeModel.PreservesRoots.of_add_right
                                                (DecodeModel.PreservesRoots.of_add_right
                                                  (DecodeModel.PreservesRoots.of_add_right hpC))))
                                        have hp0C : M.PreservesRoots E.st stC E.roots :=
                                          hp09.trans (DecodeModel.PreservesRoots.of_add_right
                                            (DecodeModel.PreservesRoots.of_add_right
                                              (DecodeModel.PreservesRoots.of_add_right hp9C)))
                                        by_cases hnat0 : npN = 0#64 ∨ niN = 0#64 ∨ nnN = 0#64
                                        · clear hAfterCi
                                          sym => fsteps_nogrp; ftactic =>
                                            rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩
                                            dsimp only [Blocks.get] at hJoom
                                            have hOom : _Joom () mC := by
                                              apply hJoom; clear hJoom
                                              have hbagO : bagAdd (bagOfOpt nnN) (bagAdd exC
                                                  (bagAdd (bagOfOpt niN) (bagAdd exB
                                                    (bagAdd (bagOfOpt npN) (bagAdd exA r9))))) =
                                                  bagAdd (bagOfOpt npN) (bagAdd (bagAdd exC
                                                    (bagAdd exB exA)) (bagAdd (bagOfOpt niN)
                                                      (bagAdd (bagOfOpt nnN) r9))) := by
                                                funext q; dsimp only [bagAdd]; omega
                                              rw [hbagO] at hmC
                                              refine dec_pin_opt_dec1_wp hMV.hDec hmC
                                                fun st1 ex1 m1 hp1 hm1 => ?_
                                              rw [bag_swap_head2] at hm1
                                              refine dec_pin_opt_dec1_wp hMV.hDec hm1
                                                fun st2 ex2 m2 hp2 hm2 => ?_
                                              rw [bag_swap_head2] at hm2
                                              refine dec_pin_opt_dec1_wp hMV.hDec hm2
                                                fun st3' ex3' m3' hp3' hm3' => ?_
                                              have hsw : bagAdd ex3' r9 = bagAdd (bagSingle cv)
                                                  (bagAdd (bagSingle allO) (bagAdd (bagSingle ctsO)
                                                    (bagAdd ex3' E.roots))) := by
                                                funext q; dsimp only [r9, bagAdd]; omega
                                              rw [hsw] at hm3'
                                              refine dec_pin_dec3_cps hMV.hDec hm3'
                                                fun stF exF mF hpF hmF => ?_
                                              rw [← bagAdd_assoc] at hmF
                                              dsimp only [PinOneCtx.sfCur] at hmF
                                              unfold sfCursorMem at hmF; sym => fsteps; ftactic =>
                                                exact E.fail hpos10
                                                  ((((hp0C.trans
                                                    (DecodeModel.PreservesRoots.of_add_right
                                                      (DecodeModel.PreservesRoots.of_add_right
                                                        (DecodeModel.PreservesRoots.of_add_right
                                                          (DecodeModel.PreservesRoots.of_add_right
                                                            (DecodeModel.PreservesRoots.of_add_right
                                                              hp1)))))).trans
                                                    (DecodeModel.PreservesRoots.of_add_right
                                                      (DecodeModel.PreservesRoots.of_add_right
                                                        (DecodeModel.PreservesRoots.of_add_right
                                                          (DecodeModel.PreservesRoots.of_add_right
                                                            hp2))))).trans
                                                    (DecodeModel.PreservesRoots.of_add_right
                                                      (DecodeModel.PreservesRoots.of_add_right
                                                        (DecodeModel.PreservesRoots.of_add_right
                                                          hp3')))).trans
                                                    (DecodeModel.PreservesRoots.of_add_right hpF))
                                                  (by dsimp only [PinOneCtx.sfCur]
                                                      unfold sfCursorMem; framecalc)
                                            clear hJoom
                                            by_cases h1 : npN = 0#64; · subst h1; sym => fsteps
                                            by_cases h2 : niN = 0#64; · subst h2; sym => fsteps
                                            have h3 : nnN = 0#64 := by
                                              rcases hnat0 with h | h | h <;>
                                                first | exact h | contradiction
                                            subst h3; sym => fsteps
                                        · have ⟨hnpNe, hrestN⟩ := not_or.mp hnat0
                                          have ⟨hniNe, hnnNe⟩ := not_or.mp hrestN
                                          obtain ⟨hexA, hdenNp⟩ := hnpOk hnpNe
                                          obtain ⟨hexB, hdenNi⟩ := hniOk hniNe
                                          obtain ⟨hexC, hdenNn⟩ := hnnOk hnnNe
                                          subst hexA; subst hexB; subst hexC
                                          rw [bagOfOpt_ne_zero hnpNe, bagOfOpt_ne_zero hniNe,
                                            bagOfOpt_ne_zero hnnNe] at hmC
                                          have hbag5 : bagAdd (bagSingle nnN) (bagAdd bagEmpty
                                              (bagAdd (bagSingle niN) (bagAdd bagEmpty
                                                (bagAdd (bagSingle npN) (bagAdd bagEmpty r9))))) =
                                              bagAdd (bagSingle cv) (bagAdd (bagSingle npN)
                                                (bagAdd (bagSingle niN) (bagAdd (bagSingle allO)
                                                  (bagAdd (bagSingle ctsO) (bagAdd (bagSingle nnN)
                                                    E.roots))))) := by
                                            funext q; dsimp only [r9, bagAdd, bagEmpty]; omega
                                          rw [hbag5] at hmC
                                          sym => fsteps_nogrp; ftactic =>
                                            rintro ⟨_Joom, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps; ftactic =>
                                              refine dec_pin_2_finish_wp hMV E hpos10 hp0C
                                                (hp9C.1 _ _ (bagAdd_pos_right (bagAdd_pos_right
                                                  (bagAdd_pos_left (bagSingle_pos _))))
                                                  (hp9.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                                                    (bagSingle_pos _)))
                                                    (hp8.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                                      hdenCv)))
                                                (hpC.1 _ _ (bagAdd_pos_right (bagAdd_pos_right
                                                  (bagAdd_pos_left (by rw [bagOfOpt_ne_zero hnpNe]
                                                                       exact bagSingle_pos _))))
                                                  (hpB.1 _ _ (bagAdd_pos_left (by
                                                    rw [bagOfOpt_ne_zero hnpNe]
                                                    exact bagSingle_pos _)) hdenNp))
                                                (hpC.1 _ _ (bagAdd_pos_left (by
                                                  rw [bagOfOpt_ne_zero hniNe]
                                                  exact bagSingle_pos _)) hdenNi)
                                                (hp9C.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                                                  (bagSingle_pos _)))
                                                  (hp9.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                                    hdenAll))
                                                (hp9C.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                                  hdenCts)
                                                hdenNn hmC fun ci stF exF mF hpF hmF hok => by
                                                have hgo := hAfterCi ci pos10 stF exF mF hpos10 hpF
                                                  hmF fun hne => by
                                                  obtain ⟨hex, hden⟩ := hok hne
                                                  refine ⟨hex, ⟨cvM.name, .inductInfo _, 2⟩, ?_,
                                                    rfl, hden, rfl⟩
                                                  rw [dec_pin_finish_cval_prefix hniNat htiNat hniSz
                                                    htiSz hu8Eq hu1Eq hlpsDec hu2Eq]
                                                  dsimp only [Option.bind]; rw [hu64aEq]
                                                  dsimp only [Option.bind]; rw [hu64bEq]
                                                  dsimp only [Option.bind]; rw [hallDec]
                                                  dsimp only [Option.bind]; rw [hctsDec]
                                                  dsimp only [Option.bind]; rw [hu64cEq]
                                                  dsimp only [Option.bind]; rw [huflEq]; rfl
                                                clear hAfterCi; sym => fsteps

private theorem dec_pin_one_3_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M))
    (hMV : DecodeModeVSpecs M Γ)
    {rt c tbl out : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx M rt c tbl out m Q) (hlt : E.pos < E.bs.length)
    (hcvOk : pinHasValidCval E.nvs E.ne.toNat (E.bs.drop (E.pos + 1)))
    (hpk : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 3#32) :
    Func.wp Γ lk_sf_dec_pin_one.body (rt, c, tbl, out, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE; have hszE := E.hszE
  rcases hcvOk with ⟨niM, lpsM0, tiM, r1, r2, r3, hd1, hniM, hdlps, hd2, htiM⟩
  have hlen1 := pin_u32_len_ge hd1; have hlen2 := pin_u32_len_ge hd2
  dsimp [lk_sf_dec_pin_one]; unfold Func.wp lk_sf_dec_pin_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [PinOneCtx.Ftbl]; framecalc using hm0,
    fun pk pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
  obtain ⟨hpos1Eq, hu8Eq⟩ := hu8 rfl
  have hpkEq : pk = 3#32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    rw [← hpk]; exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  subst hpkEq
  have hpos1Ge : pos1 + 4 ≤ E.bs.length := by rw [hpos1Eq]; simp at hlen1; omega
  unfold sfCursorMem at hm1; sym => fsteps; ftactic =>
    refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
    refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
      by unfold sfCursorMem; framecalc using hm1, fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu1 => ?_⟩
    clear hm1; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
    have he2 : err2 = 0#32 := herr2.mpr ⟨rfl, hpos1Ge⟩; subst he2
    obtain ⟨_, hu1Eq⟩ := hu1 rfl; rw [hpos1Eq] at hu1Eq; rw [hu1Eq] at hd1
    rcases Prod.mk.inj (Option.some.inj hd1) with ⟨hniEq, hr1Eq⟩; rw [← hpos1Eq] at hu1Eq
    let ni : BitVec 64 := ni32.setWidth 64
    have hniNat : ni.toNat = ni32.toNat := bv64_setWidth32_toNat ni32
    have hniLt : ni.toNat < E.nps.length := by omega
    have hniSz : ni.toNat < E.nvs.size := by omega
    have h1f : E.nn.ule ni = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
    unfold sfCursorMem at hm2
    obtain ⟨Rnp, hm2Np⟩ : ∃ Rnp, (cell (t := i32) (c + 24#64) 0#32 ⋆
        cell64 tbl E.np ⋆ cell64 (tbl + 8#64) E.nn ⋆ Rnp) m2 := by
      dsimp only [PinOneCtx.Ftbl] at hm2; unfold lkSfDecTablesMem at hm2
      exact ⟨_, by framecalc using hm2⟩
    have hKeep2 : ∃ _ : Unit, _ := ⟨(), hm2⟩; have hKeepNp : ∃ _ : Unit, _ := ⟨(), hm2Np⟩
    clear hm2 hm2Np; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; rcases hKeepNp with ⟨_, hm2Np⟩; sym => fsteps; ftactic =>
        rcases hKeep2 with ⟨_, hm2⟩; clear hm2Np
        refine sf_wp_call_m hIdx (univDecIdxListSpec_mono M) ?_ (fun _ _ h => h)
        refine ⟨LkName, LkDecVal.name, LkDecVal.nameList, E.buf, E.bs, pos2, 0#32, E.pad,
          E.st, E.nps, E.nvs, E.roots,
          lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.ep E.eps ⋆
            univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆ E.R,
          LkDecScalarVal.nameListNil, LkDecListConsStep.name, hpos2, E.hfit, E.hlenN, by omega,
          E.hfitN, E.htdN, E.hsubN,
          by dsimp only [PinOneCtx.Ftbl] at hm2; unfold sfCursorMem; framecalc using hm2,
          fun lps pos3 err3 st3 ex3 m3 hpos3 hp3 hm3 hlpsOk => ?_⟩
        clear hm2
        by_cases hlps0 : lps = 0#64
        · subst hlps0; sym => fsteps; ftactic =>
            exact E.fail hpos3 hp3
              (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl]; framecalc using hm3)
        · obtain ⟨_, he30, hex3, lpsM, hlpsDec, hdenLps⟩ := hlpsOk hlps0
          subst he30; subst hex3; rw [← hr1Eq, hlpsDec] at hdlps
          rcases Prod.mk.inj (Option.some.inj hdlps) with ⟨_, hr2Eq⟩
          have hpos3Ge : pos3 + 4 ≤ E.bs.length := by rw [← hr2Eq] at hlen2; simp at hlen2; omega
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
            refine ⟨E.buf, E.bs, pos3, 0#32, E.pad,
              M.inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos3, E.hfit,
              by dsimp only [PinOneCtx.Ftbl]; framecalc using hm3,
              fun ti32 pos4 err4 m4 hpos4 hm4 herr4 hu2 => ?_⟩
            clear hm3; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
            have he4 : err4 = 0#32 := herr4.mpr ⟨rfl, hpos3Ge⟩; subst he4
            obtain ⟨_, hu2Eq⟩ := hu2 rfl; rw [← hr2Eq, hu2Eq] at hd2
            rcases Prod.mk.inj (Option.some.inj hd2) with ⟨htiEq, _⟩
            let ti : BitVec 64 := ti32.setWidth 64
            have htiNat : ti.toNat = ti32.toNat := bv64_setWidth32_toNat ti32
            have htiLt : ti.toNat < E.eps.length := by omega
            have htiSz : ti.toNat < E.evs.size := by omega
            have h2f : E.ne.ule ti = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
            have hdenN0 := E.htdN.2.1 ni.toNat hniSz hniLt
            have hdenE0 := E.htdE.2.1 ti.toNat htiSz htiLt
            have hnmPosR : 0 < E.roots (E.nps[ni.toNat]'hniLt) :=
              E.hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero E.st _ _ hdenN0))
            have htyPosR : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
              E.hsubE _ (bagOfNzList_pos_of_getElem htiLt (M.den_ne_zero E.st _ _ hdenE0))
            unfold sfCursorMem at hm4
            obtain ⟨Rchk4, hm4Chk⟩ := E.chk_ne_name_cell (stX := st3)
              (bX := bagAdd (bagSingle lps) E.roots) (posX := pos4) (mX := m4)
              hniLt (by framecalc using hm4)
            have hKeep4 : ∃ _ : Unit, (M.inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆
                E.sfCur pos4 0#32) m4 :=
              ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc using hm4⟩
            have hKeep4C : ∃ _ : Unit, _ := ⟨(), hm4Chk⟩; clear hm4 hm4Chk
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; rcases hKeep4C with ⟨_, hm4Chk⟩; sym => fsteps; ftactic =>
                rcases hKeep4 with ⟨_, hm4⟩; clear hm4Chk
                refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨rt, st3, bagAdd (bagSingle lps) E.roots, E.sfCur pos4 0#32,
                  bagAdd_pos_right hnmPosR, hm4, fun st5 m5 hp5 hm5 => ?_⟩
                clear hm4
                obtain ⟨Rt5, hm5Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m5)
                  (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm5; framecalc using hm5)
                have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5; sym => fsteps; ftactic =>
                  rcases hKeep5 with ⟨_, hm5⟩; clear hm5Ty
                  refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨rt, st5, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                      (bagAdd (bagSingle lps) E.roots), E.sfCur pos4 0#32,
                    bagAdd_pos_right (bagAdd_pos_right htyPosR), hm5, fun st6 m6 hp6 hm6 => ?_⟩
                  clear hm5
                  have hp36 : M.PreservesRoots E.st st6 E.roots :=
                    (hp3.trans (DecodeModel.PreservesRoots.of_add_right hp5)).trans
                      (DecodeModel.PreservesRoots.of_add_right
                        (DecodeModel.PreservesRoots.of_add_right hp6))
                  dsimp only [Arg.val] at hm6
                  have hbagCv : bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                      (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                        (bagAdd (bagSingle lps) E.roots)) =
                      bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                        (bagAdd (bagSingle lps) (bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                          E.roots)) := by funext q; dsimp only [bagAdd]; omega
                  rw [hbagCv] at hm6
                  obtain ⟨Rn6, hm6Nm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m6)
                    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm6; framecalc using hm6)
                  obtain ⟨Rt6, hm6Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m6)
                    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm6; framecalc using hm6)
                  have hKeepT6 : ∃ _ : Unit, _ := ⟨(), hm6Ty⟩
                  have hKeep6 : ∃ _ : Unit, _ := ⟨(), hm6⟩; clear hm6 hm6Ty
                  sym => fsteps; ftactic =>
                    clear hm6Nm; rcases hKeepT6 with ⟨_, hm6Ty⟩; sym => fsteps; ftactic =>
                      rcases hKeep6 with ⟨_, hm6⟩; clear hm6Ty
                      let cvM : LkConstantVal :=
                        { name := E.nvs[ni.toNat]'hniSz, levelParams := lpsM
                        , type := E.evs[ti.toNat]'htiSz }
                      refine sf_wp_call_m hMV.hCvalMk (lkCtor3ObjSpec_mono M _) ?_ (fun _ _ h => h)
                      refine ⟨st6, E.roots, .name (E.nvs[ni.toNat]'hniSz), .nameList lpsM,
                        .expr (E.evs[ti.toNat]'htiSz), .cval cvM, E.sfCur pos4 0#32,
                        ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                        hp6.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                          (hp5.1 _ _ (bagAdd_pos_right hnmPosR) (hp3.1 _ _ hnmPosR hdenN0)),
                        hp6.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                          (hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenLps),
                        hp6.1 _ _ (bagAdd_pos_right (bagAdd_pos_right htyPosR))
                          (hp5.1 _ _ (bagAdd_pos_right htyPosR) (hp3.1 _ _ htyPosR hdenE0)),
                        hm6,
                        fun stO exO mO hpO hmO => by
                          dsimp only [PinOneCtx.sfCur] at hmO; unfold sfCursorMem at hmO
                          sym => fsteps; ftactic =>
                            exact E.fail hpos4 (hp36.trans hpO)
                              (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc),
                        fun cv st7 m7 hcvNe hp7 hdenCv hm7 => ?_⟩
                      have hp07 : M.PreservesRoots E.st st7 E.roots := hp36.trans hp7
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jci, ⟨⟩⟩ ⟨hJci, _⟩; dsimp only [Blocks.get] at hJci
                        have hAfterCi (ci : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag)
                            (mF : Mem 64) (hposF : posF ≤ E.bs.length)
                            (hpF : M.PreservesRoots E.st stF E.roots)
                            (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆ E.sfCur posF 0#32) mF)
                            (hOk : ci ≠ 0#64 → exF = bagSingle ci ∧
                              ∃ pM : UnivPinSpec, univDecPinOne E.nvs E.evs (E.bs.drop E.pos) =
                                some (pM, E.bs.drop posF) ∧ pM.name = cvM.name ∧
                                M.denCinfo stF ci pM.expected ∧ 3 = pM.pinKind) :
                            _Jci (ci, ()) mF := by
                          apply hJci; clear hJci
                          exact dec_pin_store_ci_wp hMV.hInc E hposF hniLt hniSz hdenN0 hnmPosR
                            hpF hmF hOk
                        clear hJci
                        sym => fsteps; ftactic =>
                          let r7 := bagAdd (bagSingle cv) E.roots
                          refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos4, 0#32, E.pad, M.inv rt st7 r7 ⋆ E.Ftbl, hpos4,
                            E.hfit, by dsimp only [r7, PinOneCtx.sfCur] at hm7 ⊢
                                       framecalc using hm7,
                            fun ind32 pos5 err5 m5 hpos5 hm5 herr5 hu3 => ?_⟩
                          clear hm7; apply FC.Head.head_wp_zext rfl (by decide)
                          dsimp only [Arg.val]
                          refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos5, err5, E.pad, M.inv rt st7 r7 ⋆ E.Ftbl, hpos5,
                            E.hfit, hm5, fun cidxV pos6 err6 m6 hpos6 hm6 herr6 hu64a => ?_⟩
                          clear hm5
                          refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos6, err6, E.pad, M.inv rt st7 r7 ⋆ E.Ftbl, hpos6,
                            E.hfit, hm6, fun npV pos7 err7 m7 hpos7 hm7 herr7 hu64b => ?_⟩
                          clear hm6
                          refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos7, err7, E.pad, M.inv rt st7 r7 ⋆ E.Ftbl, hpos7,
                            E.hfit, hm7, fun nfV pos8 err8 m8 hpos8 hm8 herr8 hu64c => ?_⟩
                          clear hm7
                          refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos8, err8, E.pad, M.inv rt st7 r7 ⋆ E.Ftbl, hpos8,
                            E.hfit, hm8, fun iu pos9 err9 m9 hpos9 hm9 herr9 hui => ?_⟩
                          clear hm8
                          let indI : BitVec 64 := ind32.setWidth 64
                          have hindNat : indI.toNat = ind32.toNat := bv64_setWidth32_toNat ind32
                          unfold sfCursorMem at hm9
                          obtain ⟨R9, hm9Chk⟩ : ∃ R9, (cell (t := i32) (c + 24#64) err9 ⋆
                              cell64 (tbl + 8#64) E.nn ⋆ R9) m9 := by
                            dsimp only [PinOneCtx.Ftbl] at hm9; unfold lkSfDecTablesMem at hm9
                            exact ⟨_, by framecalc using hm9⟩
                          have hKeep9 : ∃ _ : Unit, _ := ⟨(), hm9⟩; clear hm9
                          by_cases hbad3 : err9 ≠ 0#32 ∨ E.nn.ule indI = true
                          · clear hAfterCi
                            have hKeep9C : ∃ _ : Unit, _ := ⟨(), hm9Chk⟩; clear hm9Chk
                            sym => fsteps_nogrp; ftactic =>
                              rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩; dsimp only [Blocks.get] at hJ3
                              have hFail3 : _J3 () m9 := by
                                rcases hKeep9 with ⟨_, hm9⟩; clear hKeep9C; apply hJ3
                                sym => fsteps; ftactic =>
                                  refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M) ?_
                                    (fun _ _ h => h)
                                  refine ⟨st7, E.roots, E.sfCur pos9 err9,
                                    by dsimp only [r7, PinOneCtx.sfCur] at hm9 ⊢
                                       unfold sfCursorMem; framecalc using hm9,
                                    fun _ stD exD mD hpD hmD => ?_⟩
                                  dsimp only [PinOneCtx.sfCur] at hmD; unfold sfCursorMem at hmD
                                  sym => fsteps; ftactic =>
                                    exact E.fail hpos9 (hp07.trans hpD)
                                      (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                          framecalc)
                              clear hJ3 hKeep9; rcases hKeep9C with ⟨_, hm9Chk⟩
                              by_cases he9 : err9 ≠ 0#32; · sym => fsteps
                              have he90 : err9 = 0#32 := Classical.not_not.mp he9; subst he90
                              have h1 : E.nn.ule indI = true := by
                                rcases hbad3 with h | h; exact absurd rfl h; exact h
                              sym => fsteps
                          · have ⟨he9n, h1n⟩ := not_or.mp hbad3
                            have he90 : err9 = 0#32 := Classical.not_not.mp he9n; subst he90
                            have h1f := Bool.eq_false_iff.mpr h1n
                            have ⟨he80, _⟩ := herr9.mp rfl; have ⟨he70, _⟩ := herr8.mp he80
                            have ⟨he60, _⟩ := herr7.mp he70; have ⟨he50, _⟩ := herr6.mp he60
                            have ⟨_, hu3Eq⟩ := hu3 he50; have ⟨_, hu64aEq⟩ := hu64a he60
                            have ⟨_, hu64bEq⟩ := hu64b he70; have ⟨_, hu64cEq⟩ := hu64c he80
                            have ⟨_, huiEq⟩ := hui rfl
                            have hindLt : indI.toNat < E.nps.length := by
                              have := bv64_lt_of_ule_false h1f; omega
                            have hindSz : indI.toNat < E.nvs.size := by omega
                            have hdenInd0 := E.htdN.2.1 indI.toNat hindSz hindLt
                            have hindPosR : 0 < E.roots (E.nps[indI.toNat]'hindLt) :=
                              E.hsubN _ (bagOfNzList_pos_of_getElem hindLt
                                (M.den_ne_zero E.st _ _ hdenInd0))
                            have hKeep9C : ∃ _ : Unit, _ := ⟨(), hm9Chk⟩; clear hm9Chk
                            sym => fsteps_nogrp; ftactic =>
                              rintro ⟨_J3, ⟨⟩⟩ ⟨_, _⟩; rcases hKeep9C with ⟨_, hm9Chk⟩
                              sym => fsteps; ftactic =>
                                rcases hKeep9 with ⟨_, hm9⟩; clear hm9Chk
                                refine nat_u64_opt_cps hMV.hNatU64 (F := E.sfCur pos9 0#32)
                                  (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                      framecalc using hm9)
                                  fun ciN stA exA mA hpA hciOk hmA => ?_
                                clear hm9
                                refine nat_u64_opt_cps hMV.hNatU64 (F := E.sfCur pos9 0#32) hmA
                                  fun npN stB exB mB hpB hnpOk hmB => ?_
                                clear hmA
                                refine nat_u64_opt_cps hMV.hNatU64 (F := E.sfCur pos9 0#32) hmB
                                  fun nfN stC exC mC hpC hnfOk hmC => ?_
                                clear hmB
                                have hp7C : M.PreservesRoots st7 stC r7 :=
                                  (hpA.trans (DecodeModel.PreservesRoots.of_add_right
                                    (DecodeModel.PreservesRoots.of_add_right hpB))).trans
                                    (DecodeModel.PreservesRoots.of_add_right
                                      (DecodeModel.PreservesRoots.of_add_right
                                        (DecodeModel.PreservesRoots.of_add_right
                                          (DecodeModel.PreservesRoots.of_add_right hpC))))
                                have hp0C : M.PreservesRoots E.st stC E.roots :=
                                  hp07.trans (DecodeModel.PreservesRoots.of_add_right hp7C)
                                by_cases hnat0 : ciN = 0#64 ∨ npN = 0#64 ∨ nfN = 0#64
                                · clear hAfterCi
                                  sym => fsteps_nogrp; ftactic =>
                                    rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
                                    have hOom : _Joom () mC := by
                                      apply hJoom; clear hJoom
                                      have hbagO : bagAdd (bagOfOpt nfN) (bagAdd exC
                                          (bagAdd (bagOfOpt npN) (bagAdd exB
                                            (bagAdd (bagOfOpt ciN) (bagAdd exA r7))))) =
                                          bagAdd (bagOfOpt ciN) (bagAdd (bagAdd exC
                                            (bagAdd exB exA)) (bagAdd (bagOfOpt npN)
                                              (bagAdd (bagOfOpt nfN) r7))) := by
                                        funext q; dsimp only [bagAdd]; omega
                                      rw [hbagO] at hmC
                                      refine dec_pin_opt_dec1_wp hMV.hDec hmC
                                        fun st1 ex1 m1 hp1 hm1 => ?_
                                      rw [bag_swap_head2] at hm1
                                      refine dec_pin_opt_dec1_wp hMV.hDec hm1
                                        fun st2 ex2 m2 hp2 hm2 => ?_
                                      rw [bag_swap_head2] at hm2
                                      refine dec_pin_opt_dec1_wp hMV.hDec hm2
                                        fun st3' ex3' m3' hp3' hm3' => ?_
                                      have hsw : bagAdd ex3' r7 = bagAdd (bagSingle cv)
                                          (bagAdd ex3' E.roots) := by
                                        funext q; dsimp only [r7, bagAdd]; omega
                                      rw [hsw] at hm3'
                                      refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M)
                                        ?_ (fun _ _ h => h)
                                      refine ⟨st3', bagAdd ex3' E.roots, E.sfCur pos9 0#32, hm3',
                                        fun _ stF exF mF hpF hmF => ?_⟩
                                      rw [← bagAdd_assoc] at hmF
                                      dsimp only [PinOneCtx.sfCur] at hmF; unfold sfCursorMem at hmF
                                      sym => fsteps; ftactic =>
                                        exact E.fail hpos9
                                          ((((hp0C.trans
                                            (DecodeModel.PreservesRoots.of_add_right
                                              (DecodeModel.PreservesRoots.of_add_right
                                                (DecodeModel.PreservesRoots.of_add_right
                                                  hp1)))).trans
                                            (DecodeModel.PreservesRoots.of_add_right
                                              (DecodeModel.PreservesRoots.of_add_right hp2))).trans
                                            (DecodeModel.PreservesRoots.of_add_right hp3')).trans
                                            (DecodeModel.PreservesRoots.of_add_right hpF))
                                          (by dsimp only [PinOneCtx.sfCur]
                                              unfold sfCursorMem; framecalc)
                                    clear hJoom
                                    by_cases h1 : ciN = 0#64; · subst h1; sym => fsteps
                                    by_cases h2 : npN = 0#64; · subst h2; sym => fsteps
                                    have h3 : nfN = 0#64 := by
                                      rcases hnat0 with h | h | h <;>
                                        first | exact h | contradiction
                                    subst h3; sym => fsteps
                                · have ⟨hciNe, hrestN⟩ := not_or.mp hnat0
                                  have ⟨hnpNe, hnfNe⟩ := not_or.mp hrestN
                                  obtain ⟨hexA, hdenCiN⟩ := hciOk hciNe
                                  obtain ⟨hexB, hdenNpN⟩ := hnpOk hnpNe
                                  obtain ⟨hexC, hdenNfN⟩ := hnfOk hnfNe
                                  subst hexA; subst hexB; subst hexC
                                  rw [bagOfOpt_ne_zero hciNe, bagOfOpt_ne_zero hnpNe,
                                    bagOfOpt_ne_zero hnfNe] at hmC
                                  obtain ⟨RindC, hmCInd⟩ := tbl_name_cell_at hindLt E.hfitNp
                                    (m := mC)
                                    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hmC
                                        framecalc using hmC)
                                  have hKeepC : ∃ _ : Unit, _ := ⟨(), hmC⟩
                                  have hKeepIC : ∃ _ : Unit, _ := ⟨(), hmCInd⟩; clear hmC hmCInd
                                  sym => fsteps_nogrp; ftactic =>
                                    rintro ⟨_Joom, ⟨⟩⟩ ⟨_, _⟩; rcases hKeepIC with ⟨_, hmCInd⟩
                                    sym => fsteps; ftactic =>
                                      rcases hKeepC with ⟨_, hmC⟩; clear hmCInd
                                      let rC := bagAdd (bagSingle nfN) (bagAdd bagEmpty (bagAdd
                                        (bagSingle npN) (bagAdd bagEmpty (bagAdd (bagSingle ciN)
                                          (bagAdd bagEmpty r7)))))
                                      refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_
                                        (fun _ _ h => h)
                                      refine ⟨rt, stC, rC, E.sfCur pos9 0#32,
                                        by dsimp only [rC, r7]
                                           exact bagAdd_pos_right (bagAdd_pos_right
                                             (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
                                               (bagAdd_pos_right (bagAdd_pos_right hindPosR)))))),
                                        hmC, fun stD mD hpD hmD => ?_⟩
                                      clear hmC
                                      have hp0D : M.PreservesRoots E.st stD E.roots :=
                                        hp0C.trans (DecodeModel.PreservesRoots.of_add_right
                                          (DecodeModel.PreservesRoots.of_add_right
                                            (DecodeModel.PreservesRoots.of_add_right
                                              (DecodeModel.PreservesRoots.of_add_right
                                                (DecodeModel.PreservesRoots.of_add_right
                                                  (DecodeModel.PreservesRoots.of_add_right
                                                    (DecodeModel.PreservesRoots.of_add_right
                                                      hpD)))))))
                                      have hbag5 : bagAdd (bagSingle (E.nps[indI.toNat]'hindLt))
                                          rC = bagAdd (bagSingle cv) (bagAdd (bagSingle
                                            (E.nps[indI.toNat]'hindLt)) (bagAdd (bagSingle ciN)
                                              (bagAdd (bagSingle npN) (bagAdd (bagSingle nfN)
                                                E.roots)))) := by
                                        funext q; dsimp only [rC, r7, bagAdd, bagEmpty]; omega
                                      dsimp only [Arg.val] at hmD; rw [hbag5] at hmD
                                      obtain ⟨RindD, hmDInd⟩ := tbl_name_cell_at hindLt E.hfitNp
                                        (m := mD) (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl]
                                                      at hmD; framecalc using hmD)
                                      have hKeepD : ∃ _ : Unit, _ := ⟨(), hmD⟩; clear hmD
                                      sym => fsteps; ftactic =>
                                        rcases hKeepD with ⟨_, hmD⟩; clear hmDInd
                                        refine dec_pin_3_finish_wp hMV E hpos9 hp0D
                                          (hpD.1 _ _ (by
                                            dsimp only [rC, r7]
                                            exact bagAdd_pos_right (bagAdd_pos_right
                                              (bagAdd_pos_right (bagAdd_pos_right
                                                (bagAdd_pos_right (bagAdd_pos_right
                                                  (bagAdd_pos_left (bagSingle_pos _))))))))
                                            (hp7C.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenCv))
                                          (hpD.1 _ _ (by dsimp only [rC, r7]
                                                         exact bagAdd_pos_right (bagAdd_pos_right
                                                           (bagAdd_pos_right (bagAdd_pos_right
                                                             (bagAdd_pos_right (bagAdd_pos_right
                                                               (bagAdd_pos_right hindPosR)))))))
                                            (hp0C.1 _ _ hindPosR hdenInd0))
                                          (hpD.1 _ _ (by dsimp only [rC]
                                                         exact bagAdd_pos_right (bagAdd_pos_right
                                                           (bagAdd_pos_right (bagAdd_pos_right
                                                             (bagAdd_pos_left (bagSingle_pos _))))))
                                            (hpC.1 _ _ (bagAdd_pos_right (bagAdd_pos_right
                                              (bagAdd_pos_left (by rw [bagOfOpt_ne_zero hciNe]
                                                                   exact bagSingle_pos _))))
                                              (hpB.1 _ _ (bagAdd_pos_left (by
                                                rw [bagOfOpt_ne_zero hciNe]
                                                exact bagSingle_pos _)) hdenCiN)))
                                          (hpD.1 _ _ (by dsimp only [rC]
                                                         exact bagAdd_pos_right (bagAdd_pos_right
                                                           (bagAdd_pos_left (bagSingle_pos _))))
                                            (hpC.1 _ _ (bagAdd_pos_left (by
                                              rw [bagOfOpt_ne_zero hnpNe]
                                              exact bagSingle_pos _)) hdenNpN))
                                          (hpD.1 _ _ (by dsimp only [rC]
                                                         exact bagAdd_pos_left (bagSingle_pos _))
                                            hdenNfN)
                                          hmD fun ci stG exG mG hpG hmG hok => by
                                          have hgo := hAfterCi ci pos9 stG exG mG hpos9 hpG hmG
                                            fun hne => by
                                            obtain ⟨hex, hden⟩ := hok hne
                                            refine ⟨hex, ⟨cvM.name, .ctorInfo ⟨cvM,
                                              E.nvs[indI.toNat]'hindSz, cidxV.toNat, npV.toNat,
                                              nfV.toNat, iu ≠ 0#32⟩, 3⟩, ?_, rfl, hden, rfl⟩
                                            rw [dec_pin_finish_cval_prefix hniNat htiNat hniSz
                                              htiSz hu8Eq hu1Eq hlpsDec hu2Eq]
                                            dsimp only [Option.bind]; rw [hu3Eq]
                                            dsimp only [Option.bind]; rw [hu64aEq]
                                            dsimp only [Option.bind]; rw [hu64bEq]
                                            dsimp only [Option.bind]; rw [hu64cEq]
                                            dsimp only [Option.bind]; rw [huiEq]
                                            dsimp only [Option.bind]
                                            rw [← hindNat, Array.getElem?_eq_getElem hindSz]
                                            dsimp only [Option.bind]
                                            have hiuB : (iu.toNat != 0) = decide (iu ≠ 0#32) := by
                                              by_cases h0 : iu = 0#32
                                              · subst h0; rfl
                                              · have hne0 : iu.toNat ≠ 0 :=
                                                  fun h => h0 (BitVec.eq_of_toNat_eq h)
                                                simp [bne_iff_ne, hne0, h0]
                                            rw [hiuB]; rfl
                                          clear hAfterCi; sym => fsteps

public section

/-- MASTER Universal `∀ bs : List UInt8` FrameCalc WP for `lk_sf_dec_pin_one(rt, c, tbl, out)`:
covers ALL 5 `ConstantInfo` pin kinds (`0` thmInfo, `1` defnInfo, `2` inductInfo with Lean 4.38
7-flag layout, `3` ctorInfo, `5` quotInfo), invalid pin kinds, and every cursor/bounds/OOM rollback
path! -/
theorem lk_sf_dec_pin_one_univ_wp (M : DecodeModel) (Γ : Env)
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M))
    (hHints : Γ.Has "lk_sf_dec_hints" (univDecHintsSpec M))
    (hMV : DecodeModeVSpecs M Γ) :
    ∀ xs m Q X, univDecPinOneSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_pin_one.body xs m Q X := by
  rintro ⟨rt, c, tbl, out, ⟨⟩⟩ m Q X
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, oNm, oCi, oResv, oPk, oPad,
     roots, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩
  let E : PinOneCtx M rt c tbl out m Q :=
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, oNm, oCi, oResv, oPk, oPad,
     roots, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩
  by_cases hlt : pos < bs.length
  · by_cases hcv : pinHasValidCval nvs ne.toNat (bs.drop (pos + 1))
    · let t := (bs[pos]'hlt).toBitVec.setWidth 32
      by_cases ht1 : t = 1#32
      · exact dec_pin_one_1_wp hU8 hU32 hIdx hHints hMV E hlt hcv ht1
      · by_cases ht2 : t = 2#32
        · exact dec_pin_one_2_wp hU8 hU32 hU64 hIdx hMV E hlt hcv ht2
        · by_cases ht3 : t = 3#32
          · exact dec_pin_one_3_wp hU8 hU32 hU64 hIdx hMV E hlt hcv ht3
          · exact dec_pin_one_0_5_inv_wp hU8 hU32 hIdx hMV E hlt hcv ⟨ht1, ht2, ht3⟩
    · exact dec_pin_one_bad_cval_wp hU8 hU32 hIdx hMV.toDecodeBaseSpecs E hlt hcv
  · exact dec_pin_one_eof_wp hU8 E (Nat.le_of_not_lt hlt)

/-! ## 2. Mode-V Spec Decoder (`lk_sf_dec_mode_v_spec_univ_wp`) -/

/-- Optional table-entry denotation (`0#64` iff `none`; non-null + `M.den` iff `some`). -/
@[expose] def OptDen {α : Type} (M : DecodeModel) (st : M.St) (p : BitVec 64)
    (v : Option α) (toVal : α → LkDecVal) : Prop :=
  match v with
  | none => p = 0#64
  | some a => p ≠ 0#64 ∧ M.den st p (toVal a)

theorem OptDen.preserve {α : Type} {M : DecodeModel} {st st' : M.St} {p : BitVec 64}
    {v : Option α} {toVal : α → LkDecVal} {roots : Bag}
    (h : OptDen M st p v toVal) (hp : M.PreservesRoots st st' roots)
    (hpos : p ≠ 0#64 → 0 < roots p) : OptDen M st' p v toVal := by
  cases v with
  | none => exact h
  | some a => exact ⟨h.1, hp.1 p (toVal a) (hpos h.1) h.2⟩

/-- Pointwise denotation of decoded `LkSfPinEntry` structs against `List UnivPinSpec`. -/
@[expose] def PinsDen (M : DecodeModel) (st : M.St) (entries : List PinEntryTuple)
    (specs : List UnivPinSpec) : Prop :=
  entries.length = specs.length ∧
  ∀ (i : Nat) (hi1 : i < entries.length) (hi2 : i < specs.length),
    let e := entries[i]'hi1
    let s := specs[i]'hi2
    e.1 ≠ 0#64 ∧ e.2.1 ≠ 0#64 ∧ e.2.2.2.1 = 0#32 ∧ e.2.2.2.2 = 0#64 ∧
    M.denName st e.1 s.name ∧ M.denCinfo st e.2.1 s.expected ∧ e.2.2.1.toNat = s.pinKind

theorem bagOfPins_pos_of_getElem {xs : List PinEntryTuple} {i : Nat} (hi : i < xs.length) :
    ((xs[i]'hi).1 ≠ 0#64 → 0 < bagOfPins (xs.map fun e => (e.1, e.2.1)) (xs[i]'hi).1) ∧
    ((xs[i]'hi).2.1 ≠ 0#64 → 0 < bagOfPins (xs.map fun e => (e.1, e.2.1)) (xs[i]'hi).2.1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.map_cons, bagOfPins]
      constructor
      · intro hne; rw [bagOfOpt_ne_zero hne]; exact bagAdd_pos_left (bagSingle_pos _)
      · intro hne; rw [bagOfOpt_ne_zero hne]
        exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
    | succ k =>
      simp only [List.getElem_cons_succ, List.map_cons, bagOfPins]
      have ⟨h1, h2⟩ := ih (Nat.lt_of_succ_lt_succ hi)
      exact ⟨fun h => bagAdd_pos_right (bagAdd_pos_right (h1 h)),
        fun h => bagAdd_pos_right (bagAdd_pos_right (h2 h))⟩

theorem PinsDen.preserve {M : DecodeModel} {st st' : M.St} {entries : List PinEntryTuple}
    {specs : List UnivPinSpec} {roots : Bag} (h : PinsDen M st entries specs)
    (hp : M.PreservesRoots st st' roots)
    (hsub : ∀ q, 0 < bagOfPins (entries.map fun e => (e.1, e.2.1)) q → 0 < roots q) :
    PinsDen M st' entries specs := by
  refine ⟨h.1, fun i hi1 hi2 => ?_⟩
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.2 i hi1 hi2
  have ⟨hp1, hp2⟩ := bagOfPins_pos_of_getElem hi1
  exact ⟨h1, h2, h3, h4, hp.1 _ _ (hsub _ (hp1 h1)) h5, hp.1 _ _ (hsub _ (hp2 h2)) h6, h7⟩

/-- Full heap denotation of a decoded `LkSfModeVSpec` against `UnivModeVBlob`. -/
@[expose] def ModeVBlobDen (M : DecodeModel) (st : M.St)
    (rsl ev ro pm cw cs : BitVec 64) (entries : List PinEntryTuple) (mv : UnivModeVBlob) : Prop :=
  OptDen M st rsl mv.rslWpName LkDecVal.name ∧
  OptDen M st ev mv.evalWpName LkDecVal.name ∧
  OptDen M st ro mv.resOkHead LkDecVal.expr ∧
  OptDen M st pm mv.prodMkHead LkDecVal.expr ∧
  OptDen M st cw mv.csWithinHead LkDecVal.expr ∧
  OptDen M st cs mv.csHead LkDecVal.expr ∧
  PinsDen M st entries mv.pins

theorem ModeVBlobDen.preserve {M : DecodeModel} {st st' : M.St}
    {rsl ev ro pm cw cs : BitVec 64} {entries : List PinEntryTuple} {mv : UnivModeVBlob}
    {roots : Bag} (h : ModeVBlobDen M st rsl ev ro pm cw cs entries mv)
    (hp : M.PreservesRoots st st' roots)
    (hsub : ∀ q, 0 < bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
      (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
        (bagOfPins (entries.map fun e => (e.1, e.2.1)))))))) q → 0 < roots q) :
    ModeVBlobDen M st' rsl ev ro pm cw cs entries mv := by
  refine ⟨h.1.preserve hp fun hne => hsub _ (by
      rw [bagOfOpt_ne_zero hne]; exact bagAdd_pos_left (bagSingle_pos _)),
    h.2.1.preserve hp fun hne => hsub _ (by
      rw [bagOfOpt_ne_zero hne]; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))),
    h.2.2.1.preserve hp fun hne => hsub _ (by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))),
    h.2.2.2.1.preserve hp fun hne => hsub _ (by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_left (bagSingle_pos _))))),
    h.2.2.2.2.1.preserve hp fun hne => hsub _ (by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_left (bagSingle_pos _)))))),
    h.2.2.2.2.2.1.preserve hp fun hne => hsub _ (by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))))))),
    h.2.2.2.2.2.2.preserve hp fun _ hq => hsub _ (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))))⟩

theorem univDecPinsAux_append {nvs : Array LkName} {evs : Array LkExpr}
    {k : Nat} {bs bs1 bs2 : List UInt8} {ps : List UnivPinSpec} {p : UnivPinSpec}
    (h1 : univDecPinsAux nvs evs k bs = some (ps, bs1))
    (h2 : univDecPinOne nvs evs bs1 = some (p, bs2)) :
    univDecPinsAux nvs evs (k + 1) bs = some (ps ++ [p], bs2) := by
  induction k generalizing bs ps with
  | zero =>
    simp only [univDecPinsAux, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simp only [univDecPinsAux, List.nil_append]
    rw [h2]; rfl
  | succ m ih =>
    unfold univDecPinsAux at h1 ⊢
    cases hhd : univDecPinOne nvs evs bs with
    | none => simp [hhd] at h1
    | some hd =>
      simp only [hhd, bind, Option.bind] at h1 ⊢
      cases htl : univDecPinsAux nvs evs m hd.2 with
      | none => simp [htl] at h1
      | some tl =>
        simp only [htl, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [ih htl]; rfl

/-- Universal `∀ bs : List UInt8` soundness contract for
`lk_sf_dec_mode_v_spec(rt, c, tbl, mv, num_pins)`: decodes 6 optional table heads +
`num_pins` pin entries into a zero-initialized `LkSfModeVSpec`, or rolls back via
`lk_sf_free_mode_v_spec` leaving `mv` zeroed on any failure. -/
@[expose] def univDecModeVSpecSpec (M : DecodeModel) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, c, tbl, mv, numPins, ()) m Q _ =>
    rt ≠ 0#64 ∧ mv ≠ 0#64 ∧
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (np nn lp nl ep ne : BitVec 64)
      (nps eps : List (BitVec 64)) (nvs : Array LkName) (evs : Array LkExpr)
      (mvPad : BitVec 32) (roots : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      nn.toNat * 8 < 2 ^ 64 ∧ ne.toNat * 8 < 2 ^ 64 ∧
      nps.length = nn.toNat ∧ nvs.size = nn.toNat ∧
      eps.length = ne.toNat ∧ evs.size = ne.toNat ∧
      TableDen M st nps nvs LkDecVal.name ∧ TableDen M st eps evs LkDecVal.expr ∧
      (∀ q, 0 < bagOfNzList nps q → 0 < roots q) ∧
      (∀ q, 0 < bagOfNzList eps q → 0 < roots q) ∧
      (M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 ep eps ⋆
        sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ R) m ∧
      ∀ (ok : BitVec 32) (pos' : Nat) (err' : BitVec 32) (st' : M.St)
        (rsl ev ro pm cw cs pins npOut : BitVec 64) (en : BitVec 32)
        (pinEntries : List PinEntryTuple) (tokP : Option M.RawTok)
        (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → M.PreservesRoots st st' roots →
        (if ok = 0#32 then
          rsl = 0#64 ∧ ev = 0#64 ∧ ro = 0#64 ∧ pm = 0#64 ∧ cw = 0#64 ∧ cs = 0#64 ∧
          pins = 0#64 ∧ npOut = 0#64 ∧ en = 0#32 ∧ pinEntries = [] ∧ tokP = none
         else
          err' = 0#32 ∧ 1 ≤ numPins.toNat ∧ numPins.toNat ≤ 256 ∧
          pins ≠ 0#64 ∧ npOut = numPins ∧ en = 1#32 ∧ pinEntries.length = numPins.toNat ∧
          (∃ t, tokP = some t ∧ M.rawLive st' pins (numPins.toNat * 32) t ∧
            (∀ q szq tokq, M.rawLive st q szq tokq → q ≠ pins)) ∧
          extra = bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
            (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
              (bagOfPins (pinEntries.map fun e => (e.1, e.2.1)))))))) ∧
          ∃ mvM : UnivModeVBlob,
            univDecModeVSpec nvs evs numPins.toNat (bs.drop pos) = some (mvM, bs.drop pos') ∧
            ModeVBlobDen M st' rsl ev ro pm cw cs pinEntries mvM) →
        (M.inv rt st' (bagAdd extra roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
          array64 np nps ⋆ array64 ep eps ⋆
          sfModeVSpecMem mv rsl ev ro pm cw cs pins npOut en mvPad ⋆
          univPinArrayMem pins pinEntries ⋆
          tokP.elim emp (fun t => M.rawSlack pins (numPins.toNat * 32) t) ⋆ R) m' →
        Q (ok, ()) m'

theorem univDecModeVSpecSpec_mono (M : DecodeModel) :
    SfSpecMono (univDecModeVSpecSpec M) := by
  rintro ⟨rt, c, tbl, mv, numPins, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨hrt, hmv, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, mvPad,
     roots, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩ imp
  exact ⟨hrt, hmv, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, mvPad,
    roots, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm,
    fun ok pos' err' st' rsl ev ro pm cw cs pins npOut en pes tokP ex m' a b c d =>
      imp _ _ (hk ok pos' err' st' rsl ev ro pm cw cs pins npOut en pes tokP ex m' a b c d)⟩

end

private theorem addBag_eq_bagOfOpt {res : BitVec 64} {ab : Bag}
    (h : if res = 0#64 then ab = bagEmpty else ab = bagSingle res) : ab = bagOfOpt res := by
  by_cases h0 : res = 0#64
  · rw [ite_eq_left h0] at h; rw [h, h0, bagOfOpt_zero]
  · rw [ite_eq_right h0] at h; rw [h, bagOfOpt_ne_zero h0]

private theorem mv_zero_pins_inv_done {n : Nat} {pes : List PinEntryTuple}
    (hlen : pes.length = n)
    (hz : ∀ j (hj : j < pes.length), j < n → pes[j]'hj = (0#64, 0#64, 0#32, 0#32, 0#64)) :
    pes = List.replicate n (0#64, 0#64, 0#32, 0#32, 0#64) := by
  apply List.ext_getElem (by rw [hlen, List.length_replicate])
  intro j h1 h2; rw [List.getElem_replicate]; exact hz j h1 (by omega)

private def mvZeroPinsLoopInv (praw numPins : BitVec 64) (F : Mem 64 → Prop) :
    BitVec 64 → Mem 64 → Prop := fun z ml =>
  ∃ pes : List PinEntryTuple,
    pes.length = numPins.toNat ∧ z.toNat ≤ numPins.toNat ∧
    (∀ j (hj : j < pes.length), j < z.toNat → pes[j]'hj = (0#64, 0#64, 0#32, 0#32, 0#64)) ∧
    (univPinArrayMem praw pes ⋆ F) ml

private def mvDecPinsLoopInv (M : DecodeModel) (rt c tbl mv buf : BitVec 64)
    (bs : List UInt8) (pos6 : Nat) (pad mvPad : BitVec 32)
    (np nn lp nl ep ne : BitVec 64) (nps eps : List (BitVec 64))
    (nvs : Array LkName) (evs : Array LkExpr)
    (rsl ev ro pm cw cs praw numPins : BitVec 64) (tokP : M.RawTok)
    (stMal : M.St) (b6 roots : Bag) (R : Mem 64 → Prop) : BitVec 64 → Mem 64 → Prop :=
  fun i ml =>
    ∃ (posI : Nat) (stI : M.St) (pes : List PinEntryTuple) (specs : List UnivPinSpec),
      i.toNat ≤ numPins.toNat ∧ posI ≤ bs.length ∧
      pes.length = numPins.toNat ∧ specs.length = i.toNat ∧
      M.PreservesRoots stMal stI (bagAdd b6 roots) ∧
      (∀ j (hj : j < pes.length), i.toNat ≤ j → pes[j]'hj = (0#64, 0#64, 0#32, 0#32, 0#64)) ∧
      PinsDen M stI (pes.take i.toNat) specs ∧
      univDecPinsAux nvs evs i.toNat (bs.drop pos6) = some (specs, bs.drop posI) ∧
      (M.inv rt stI (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) (bagAdd b6 roots)) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posI) 0#32 pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 ep eps ⋆
        sfModeVSpecMem mv rsl ev ro pm cw cs praw numPins 0#32 mvPad ⋆
        univPinArrayMem praw pes ⋆ M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R) ml

private theorem dec_mv_opt_get_step {M : DecodeModel} {Γ : Env} {α : Type}
    (hOpt : Γ.Has "lk_sf_opt_table_get" (univOptTableGetSpec M))
    {rt table len : BitVec 64} {idx err : BitVec 32} {errOut : BitVec 64}
    {st : M.St} {ptrs : List (BitVec 64)} {valsA : Array α} {toVal : α → LkDecVal}
    {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {k : (BitVec 64 × PUnit) → Expr Val Cont [i32]}
    (hlen : ptrs.length = len.toNat) (hsz : valsA.size = ptrs.length)
    (hfit : len.toNat * 8 < 2 ^ 64) (htd : TableDen M st ptrs valsA toVal)
    (hsub : ∀ q, 0 < bagOfNzList ptrs q → 0 < roots q)
    (hm : (M.inv rt st roots ⋆ array64 table ptrs ⋆ cell (t := i32) errOut err ⋆ F) m)
    (hk : ∀ (res : BitVec 64) (st' : M.St) (err' : BitVec 32) (m' : Mem 64),
      M.PreservesRoots st st' roots →
      (M.inv rt st' (bagAdd (bagOfOpt res) roots) ⋆ array64 table ptrs ⋆
        cell (t := i32) errOut err' ⋆ F) m' →
      (err' = 0#32 → err = 0#32 ∧ ∃ optV, univOptTableGet valsA idx.toNat = some optV ∧
        OptDen M st' res optV toVal) →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i32, i64]) (bs := [i64]) "lk_sf_opt_table_get"
      (Arg.var table, Arg.var len, Arg.var idx, Arg.var errOut, ()) k) m := by
  refine sf_wp_call_m hOpt (univOptTableGetSpec_mono M) ?_ (fun _ _ h => h)
  refine ⟨α, toVal, rt, st, ptrs, valsA, roots, err, F, hlen, hsz, hfit, htd, hsub, hm,
    fun res st' err' ab m' hp hm' hab hok => ?_⟩
  rw [addBag_eq_bagOfOpt hab] at hm'
  exact hk res st' err' m' hp hm' fun he0 => by
    obtain ⟨he, optV, hg, hmV⟩ := hok he0
    refine ⟨he, optV, hg, ?_⟩
    cases optV <;> exact hmV

private theorem dec_mv_preserves_after_free {M : DecodeModel}
    {st0 st1 st2 stI stF : M.St} {roots : Bag} {praw : BitVec 64}
    (hp01 : M.PreservesRoots st0 st1 roots) (hp12 : M.PreservesRoots st1 st2 roots)
    (hp2I : M.PreservesRoots st2 stI roots) (hpIF : M.PreservesRootsExcept stI stF roots praw)
    (hfresh : ∀ q szq tokq, M.rawLive st1 q szq tokq → q ≠ praw) :
    M.PreservesRoots st0 stF roots :=
  ⟨fun q v hq hd => hpIF.1 q v hq (hp2I.1 q v hq (hp12.1 q v hq (hp01.1 q v hq hd))),
   fun q szq tokq hl =>
     let hl1 := hp01.2 q szq tokq hl
     hpIF.2 q szq tokq (hfresh q szq tokq hl1) (hp2I.2 q szq tokq (hp12.2 q szq tokq hl1))⟩

private theorem pinsDen_step_append {M : DecodeModel} {stI stP : M.St}
    {pesI : List PinEntryTuple} {spI : List UnivPinSpec} {k : Nat}
    {nmP ciP : BitVec 64} {pkP : BitVec 32} {pM : UnivPinSpec} {rest : Bag}
    (hkLt : k < pesI.length) (hspLen : spI.length = k)
    (hdenI : PinsDen M stI (pesI.take k) spI)
    (hpP : M.PreservesRoots stI stP (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) rest))
    (hnmNe : nmP ≠ 0#64) (hciNe : ciP ≠ 0#64)
    (hdenNm : M.denName stP nmP pM.name) (hdenCi : M.denCinfo stP ciP pM.expected)
    (hpkP : pkP.toNat = pM.pinKind) :
    PinsDen M stP ((pesI.set k (nmP, ciP, pkP, 0#32, 0#64)).take (k + 1)) (spI ++ [pM]) := by
  have htake : (pesI.set k (nmP, ciP, pkP, 0#32, 0#64)).take (k + 1) =
      pesI.take k ++ [(nmP, ciP, pkP, 0#32, 0#64)] := by
    apply List.ext_getElem (by simp; omega)
    intro j hj1 hj2
    rw [List.getElem_take]
    by_cases hje : j = k
    · subst j
      rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]
      simp
    · have hjlt : j < k := by simp at hj1; omega
      rw [List.getElem_set_ne (Ne.symm hje),
        List.getElem_append_left (by simp; omega), List.getElem_take]
  rw [htake]
  have hlenT : (pesI.take k).length = spI.length := hdenI.1
  refine ⟨by simp [hlenT], fun j hj1 hj2 => ?_⟩
  by_cases hjl : j < (pesI.take k).length
  · have hjl' : j < spI.length := by omega
    rw [List.getElem_append_left hjl, List.getElem_append_left hjl']
    have ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hdenI.2 j hjl hjl'
    have hjTake : (pesI.take k)[j]'hjl = pesI[j]'(by simp at hjl; omega) := List.getElem_take
    have ⟨hp1, hp2⟩ := bagOfPins_pos_of_getElem (xs := pesI) (i := j) (by simp at hjl; omega)
    rw [← hjTake] at hp1 hp2
    exact ⟨a1, a2, a3, a4,
      hpP.1 _ _ (bagAdd_pos_left (hp1 a1)) a5, hpP.1 _ _ (bagAdd_pos_left (hp2 a2)) a6, a7⟩
  · have hjeq : j = spI.length := by simp at hj2; omega
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [show j - (pesI.take k).length = 0 by omega,
      show j - spI.length = 0 by omega, List.getElem_cons_zero]
    exact ⟨hnmNe, hciNe, trivial, trivial, hdenNm, hdenCi, hpkP⟩

private theorem optDen6_preserve {M : DecodeModel} {st st' : M.St}
    {rsl ev ro pm cw cs : BitVec 64} {rslM evM : Option LkName}
    {roM pmM cwM csM : Option LkExpr} {roots : Bag}
    (h : OptDen M st rsl rslM LkDecVal.name ∧ OptDen M st ev evM LkDecVal.name ∧
      OptDen M st ro roM LkDecVal.expr ∧ OptDen M st pm pmM LkDecVal.expr ∧
      OptDen M st cw cwM LkDecVal.expr ∧ OptDen M st cs csM LkDecVal.expr)
    (hp : M.PreservesRoots st st' (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
      (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))) roots)) :
    OptDen M st' rsl rslM LkDecVal.name ∧ OptDen M st' ev evM LkDecVal.name ∧
    OptDen M st' ro roM LkDecVal.expr ∧ OptDen M st' pm pmM LkDecVal.expr ∧
    OptDen M st' cw cwM LkDecVal.expr ∧ OptDen M st' cs csM LkDecVal.expr :=
  ⟨h.1.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]; exact bagAdd_pos_left (bagAdd_pos_left (bagSingle_pos _)),
   h.2.1.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))),
   h.2.2.1.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left
        (bagSingle_pos _)))),
   h.2.2.2.1.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_left (bagSingle_pos _))))),
   h.2.2.2.2.1.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))))),
   h.2.2.2.2.2.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_right (bagSingle_pos _))))))⟩

private abbrev decMvPinLoopExpr (rt c tbl mv praw numPins : BitVec 64) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p47 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
        args := (Arg.var p47.fst, Arg.var numPins, ()) } fun p48 =>
      Expr.jnz (Arg.var p48.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p47.fst, Arg.imm (t := i64) 32, ()) } fun p49 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var praw, Arg.var p49.fst, ()) } fun p50 =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_sf_dec_pin_one"
              (Arg.var rt, Arg.var c, Arg.var tbl, Arg.var p50.fst, ()) fun p51 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                  args := (Arg.var p51.fst, Arg.imm (t := i32) 0, ()) } fun p52 =>
                Expr.jnz (Arg.var p52.fst)
                  (Expr.call (as := [i64, i64]) (bs := []) "lk_sf_free_mode_v_spec"
                    (Arg.var rt, Arg.var mv, ()) fun _ => Expr.ret (Arg.imm (t := i32) 0, ()))
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p47.fst, Arg.imm (t := i64) 1, ()) } fun p =>
                    Expr.jump Js.fst (Arg.var p.fst, ())))
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var mv, Arg.imm (t := i64) 64, ()) } fun p =>
          Expr.store (t := i32) (Arg.imm 1) (Arg.var p.fst)
            (Expr.ret (Arg.imm (t := i32) 1, ())))) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm (t := i64) 0, ()))

private theorem dec_mv_spec_pin_loop_wp {M : DecodeModel} {Γ : Env}
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec M))
    (hPin : Γ.Has "lk_sf_dec_pin_one" (univDecPinOneSpec M))
    {rt c tbl mv buf np nn lp nl ep ne rsl ev ro pm cw cs praw numPins : BitVec 64}
    {pad mvPad : BitVec 32} {bs : List UInt8} {pos pos1 pos2 pos3 pos4 pos5 pos6 : Nat}
    {rslI evI roI pmI cwI csI : BitVec 32}
    {nps eps : List (BitVec 64)} {nvs : Array LkName} {evs : Array LkExpr}
    {rslM evM : Option LkName} {roM pmM cwM csM : Option LkExpr}
    {tokP : M.RawTok} {st st6 stM : M.St} {roots : Bag} {R : Mem 64 → Prop}
    {m0 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrt : rt ≠ 0#64) (hmv : mv ≠ 0#64) (hprawNe : praw ≠ 0#64)
    (hnpGe1 : 1 ≤ numPins.toNat) (hnpLe256 : numPins.toNat ≤ 256)
    (hpos6 : pos6 ≤ bs.length) (hfit : bs.length < 2 ^ 64)
    (hfitN : nn.toNat * 8 < 2 ^ 64) (hfitE : ne.toNat * 8 < 2 ^ 64)
    (hlenN : nps.length = nn.toNat) (hszN : nvs.size = nn.toNat)
    (hlenE : eps.length = ne.toNat) (hszE : evs.size = ne.toNat)
    (htdN : TableDen M st nps nvs LkDecVal.name) (htdE : TableDen M st eps evs LkDecVal.expr)
    (hsubN : ∀ q, 0 < bagOfNzList nps q → 0 < roots q)
    (hsubE : ∀ q, 0 < bagOfNzList eps q → 0 < roots q)
    (hp06 : M.PreservesRoots st st6 roots)
    (hpM : M.PreservesRoots st6 stM (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
      (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))) roots))
    (hliveP : M.rawLive stM praw (numPins.toNat * 32) tokP)
    (hfresh : ∀ q szq tokq, M.rawLive st6 q szq tokq → q ≠ praw)
    (hden6 : OptDen M st6 rsl rslM LkDecVal.name ∧ OptDen M st6 ev evM LkDecVal.name ∧
      OptDen M st6 ro roM LkDecVal.expr ∧ OptDen M st6 pm pmM LkDecVal.expr ∧
      OptDen M st6 cw cwM LkDecVal.expr ∧ OptDen M st6 cs csM LkDecVal.expr)
    (hu1Eq : univDecU32 (bs.drop pos) = some (rslI.toNat, bs.drop pos1))
    (hu2Eq : univDecU32 (bs.drop pos1) = some (evI.toNat, bs.drop pos2))
    (hu3Eq : univDecU32 (bs.drop pos2) = some (roI.toNat, bs.drop pos3))
    (hu4Eq : univDecU32 (bs.drop pos3) = some (pmI.toNat, bs.drop pos4))
    (hu5Eq : univDecU32 (bs.drop pos4) = some (cwI.toNat, bs.drop pos5))
    (hu6Eq : univDecU32 (bs.drop pos5) = some (csI.toNat, bs.drop pos6))
    (hrslG : univOptTableGet nvs rslI.toNat = some rslM)
    (hevG : univOptTableGet nvs evI.toNat = some evM)
    (hroG : univOptTableGet evs roI.toNat = some roM)
    (hpmG : univOptTableGet evs pmI.toNat = some pmM)
    (hcwG : univOptTableGet evs cwI.toNat = some cwM)
    (hcsG : univOptTableGet evs csI.toNat = some csM)
    (hm0 : (M.inv rt stM (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
        (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs))))))
        roots) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos6) 0#32 pad ⋆
      bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
      array64 np nps ⋆ array64 ep eps ⋆
      sfModeVSpecMem mv rsl ev ro pm cw cs praw numPins 0#32 mvPad ⋆
      univPinArrayMem praw (List.replicate numPins.toNat (0#64, 0#64, 0#32, 0#32, 0#64)) ⋆
      M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R) m0)
    (hk : ∀ (ok : BitVec 32) (pos' : Nat) (err' : BitVec 32) (st' : M.St)
      (rsl' ev' ro' pm' cw' cs' pins' npOut : BitVec 64) (en : BitVec 32)
      (pinEntries : List PinEntryTuple) (tokP' : Option M.RawTok) (extra : Bag) (m' : Mem 64),
      pos' ≤ bs.length → M.PreservesRoots st st' roots →
      (if ok = 0#32 then
        rsl' = 0#64 ∧ ev' = 0#64 ∧ ro' = 0#64 ∧ pm' = 0#64 ∧ cw' = 0#64 ∧ cs' = 0#64 ∧
        pins' = 0#64 ∧ npOut = 0#64 ∧ en = 0#32 ∧ pinEntries = [] ∧ tokP' = none
       else
        err' = 0#32 ∧ 1 ≤ numPins.toNat ∧ numPins.toNat ≤ 256 ∧
        pins' ≠ 0#64 ∧ npOut = numPins ∧ en = 1#32 ∧ pinEntries.length = numPins.toNat ∧
        (∃ t, tokP' = some t ∧ M.rawLive st' pins' (numPins.toNat * 32) t ∧
          (∀ q szq tokq, M.rawLive st q szq tokq → q ≠ pins')) ∧
        extra = bagAdd (bagOfOpt rsl') (bagAdd (bagOfOpt ev') (bagAdd (bagOfOpt ro')
          (bagAdd (bagOfOpt pm') (bagAdd (bagOfOpt cw') (bagAdd (bagOfOpt cs')
            (bagOfPins (pinEntries.map fun e => (e.1, e.2.1)))))))) ∧
        ∃ mvM : UnivModeVBlob,
          univDecModeVSpec nvs evs numPins.toNat (bs.drop pos) = some (mvM, bs.drop pos') ∧
          ModeVBlobDen M st' rsl' ev' ro' pm' cw' cs' pinEntries mvM) →
      (M.inv rt st' (bagAdd extra roots) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 ep eps ⋆
        sfModeVSpecMem mv rsl' ev' ro' pm' cw' cs' pins' npOut en mvPad ⋆
        univPinArrayMem pins' pinEntries ⋆
        tokP'.elim emp (fun t => M.rawSlack pins' (numPins.toNat * 32) t) ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (decMvPinLoopExpr rt c tbl mv praw numPins) m0 := by
  let b6 := bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
    (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))
  have hhpM0 : M.PreservesRoots st stM roots :=
    hp06.trans (DecodeModel.PreservesRoots.of_add_right hpM)
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => numPins.toNat - i.toNat)
    (mvDecPinsLoopInv M rt c tbl mv buf bs pos6 pad mvPad np nn lp
      nl ep ne nps eps nvs evs rsl ev ro pm cw cs praw numPins tokP stM b6 roots R)
    (fun _L2 hL2 => by
      dsimp only [wp, vals, Arg.val]
      refine hL2 0#64 m0 ⟨pos6, stM,
        List.replicate numPins.toNat (0#64, 0#64, 0#32, 0#32, 0#64),
        [], Nat.zero_le _, hpos6, List.length_replicate, rfl,
        DecodeModel.PreservesRoots.refl _ _, fun j hj _ => by simp,
        ⟨by simp, fun i hi1 _ => by simp at hi1⟩, rfl, ?_⟩
      rw [List.map_replicate, bagOfPins_replicate_zero, bagAdd_empty_left]
      dsimp only [b6]; framecalc using hm0)
    fun _L2 i mi ⟨posI, stI, pesI, spI, hile, hposI, hlenI, hspLen, hpMI, htailZ,
      hdenI, hdecI, hmi⟩ ih2 => ?_
  dsimp only [Blocks.get] at hmi ⊢
  by_cases hilt : i.toNat < numPins.toNat
  · have hult2 : i.ult numPins = true := by simp [BitVec.ult, hilt]
    have hiLtP : i.toNat < pesI.length := by omega
    have hm32 : i * (32 : BitVec 64) = BitVec.ofNat 64 (i.toNat * 32) :=
      sfBv64MulEq i 32 (by decide) (by omega)
    have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hp0I : M.PreservesRoots st stI roots :=
      hhpM0.trans (DecodeModel.PreservesRoots.of_add_right hpMI)
    have heZero := htailZ i.toNat hiLtP (Nat.le_refl _)
    have hmie := univPinArrayMem_entry_at hiLtP (by omega) (m := mi) (by framecalc using hmi)
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hPin (univDecPinOneSpec_mono M) ?_ (fun _ _ h => h)
      refine ⟨buf, bs, posI, pad, stI, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs,
        0#64, 0#64, 0#64, 0#32, 0#32,
        bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) (bagAdd b6 roots),
        sfModeVSpecMem mv rsl ev ro pm cw cs praw numPins 0#32 mvPad ⋆
          univPinArrayMem praw (pesI.take i.toNat) ⋆
          univPinArrayMem (praw + BitVec.ofNat 64 ((i.toNat + 1) * 32))
            (pesI.drop (i.toNat + 1)) ⋆ M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R,
        hposI, hfit, hfitN, hfitE, hlenN, hszN, hlenE, hszE,
        htdN.preserve hsubN hp0I.1, htdE.preserve hsubE hp0I.1,
        fun _ h => bagAdd_pos_right (bagAdd_pos_right (hsubN _ h)),
        fun _ h => bagAdd_pos_right (bagAdd_pos_right (hsubE _ h)),
        by dsimp only [Arg.val]; rw [hm32]; rw [heZero] at hmie; framecalc using hmie,
        fun okP posP errP stP nmP ciP rvP pkP pdP exP mP hposP hpP hmP hfailP hokP => ?_⟩
      clear hmi hmie
      by_cases hok0 : okP = 0#32
      · subst hok0
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hfailP rfl
        have hmP' := univPinArrayMem_set_at (base := praw) (xs := pesI) (i := i.toNat)
          (v := pesI[i.toNat]'hiLtP)
          (R := M.inv rt stP (bagAdd exP (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1)))
            (bagAdd b6 roots))) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posP) errP pad ⋆
            bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆
            array64 ep eps ⋆ sfModeVSpecMem mv rsl ev ro pm cw cs praw numPins 0#32 mvPad ⋆
            M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R)
          hiLtP (by omega) (m := mP)
          (by dsimp only [Arg.val] at hmP; rw [hm32] at hmP; rw [heZero]; framecalc using hmP)
        rw [List.set_getElem_self] at hmP'
        have hbagFail : bagAdd exP (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1)))
            (bagAdd b6 roots)) = bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
            (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
              (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) (bagAdd exP roots))))))) := by
          funext q; dsimp only [b6, bagAdd]; omega
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hFreeMv (univFreeModeVSpecSpec_mono M) ?_ (fun _ _ h => h)
          dsimp only [sfCps, univFreeModeVSpecSpec, vals, Arg.val]
          rw [ite_eq_right (not_or.mpr ⟨hrt, hmv⟩)]
          refine ⟨stP, rsl, ev, ro, pm, cw, cs, praw, numPins, 0#32, mvPad, pesI, some tokP,
            bagAdd exP roots,
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posP) errP pad ⋆
              bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆
              array64 ep eps ⋆ R,
            by rw [ite_eq_right hprawNe]
               exact ⟨hlenI, by omega, tokP, rfl, hpP.2 _ _ _ (hpMI.2 _ _ _ hliveP)⟩,
            by rw [← hbagFail]; simp only [Option.elim]; framecalc using hmP',
            fun stF exF mF hpF hmF => ?_⟩
          rw [ite_eq_right hprawNe] at hpF
          have hpIF : M.PreservesRootsExcept stP stF roots praw :=
            ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right hq) hd, hpF.2⟩
          sym => fsteps; ftactic =>
            rw [← bagAdd_assoc] at hmF
            exact hk 0#32 posP errP stF 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 [] none
              (bagAdd exF exP) mF hposP
              (dec_mv_preserves_after_free hp06 (DecodeModel.PreservesRoots.of_add_right hpM)
                ((DecodeModel.PreservesRoots.of_add_right hpMI).trans
                  (DecodeModel.PreservesRoots.of_add_right
                    (DecodeModel.PreservesRoots.of_add_right hpP))) hpIF hfresh)
              (by rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl⟩)
              (by simp only [univPinArrayMem, Option.elim]; framecalc using hmF)
      · obtain ⟨rfl, rfl, hnmNe, hciNe, rfl, rfl, pM, hdecP, hdenNm, hdenCi, hpkP⟩ := hokP hok0
        let pesI' := pesI.set i.toNat (nmP, ciP, pkP, 0#32, 0#64)
        have hmP' := univPinArrayMem_set_at (base := praw) (xs := pesI) (i := i.toNat)
          (v := (nmP, ciP, pkP, 0#32, 0#64))
          (R := M.inv rt stP (bagAdd (bagAdd (bagSingle nmP) (bagSingle ciP))
            (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) (bagAdd b6 roots))) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posP) 0#32 pad ⋆
            bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆
            array64 ep eps ⋆ sfModeVSpecMem mv rsl ev ro pm cw cs praw numPins 0#32 mvPad ⋆
            M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R)
          hiLtP (by omega) (m := mP)
          (by dsimp only [Arg.val] at hmP; rw [hm32] at hmP; framecalc using hmP)
        have hbagSet : bagAdd (bagAdd (bagSingle nmP) (bagSingle ciP))
            (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) (bagAdd b6 roots)) =
            bagAdd (bagOfPins (pesI'.map fun e => (e.1, e.2.1))) (bagAdd b6 roots) := by
          have h1 := bagOfPins_set_zero (xs := pesI) (v := (nmP, ciP, pkP, 0#32, 0#64)) hiLtP
            (by rw [heZero]) (by rw [heZero])
          dsimp only [pesI']; rw [h1, bagOfOpt_ne_zero hnmNe, bagOfOpt_ne_zero hciNe]
          simp only [bagAdd_assoc]
        have hnext := ih2 (i + (1 : BitVec 64)) mP (by rw [hi1]; omega)
          ⟨posP, stP, pesI', spI ++ [pM], by rw [hi1]; omega, hposP,
            by simp [pesI', hlenI], by simp [hspLen]; omega,
            hpMI.trans (DecodeModel.PreservesRoots.of_add_right hpP),
            fun j hj hge => by
              rw [List.getElem_set_ne (by omega)]
              exact htailZ j (by simp [pesI'] at hj; exact hj) (by omega),
            by rw [hi1]; exact pinsDen_step_append hiLtP hspLen hdenI hpP hnmNe hciNe
                 hdenNm hdenCi hpkP,
            by rw [hi1]; exact univDecPinsAux_append hdecI hdecP,
            by rw [← hbagSet]; framecalc using hmP'⟩
        clear ih2; sym => fsteps
  · have hult2 : i.ult numPins = false := by simp [BitVec.ult, hilt]
    have hieq : i.toNat = numPins.toNat := by omega
    rw [hieq] at hdenI hdecI
    rw [List.take_of_length_le (by omega)] at hdenI
    unfold sfModeVSpecMem at hmi; sym => fsteps; ftactic =>
      have hpM6 : M.PreservesRoots st6 stI (bagAdd b6 roots) := hpM.trans hpMI
      have hden6I := optDen6_preserve hden6 hpM6
      let exF := bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
        (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
          (bagOfPins (pesI.map fun e => (e.1, e.2.1))))))))
      have hbagF : bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) (bagAdd b6 roots) =
          bagAdd exF roots := by funext q; dsimp only [exF, b6, bagAdd]; omega
      refine hk 1#32 posI 0#32 stI rsl ev ro pm cw cs praw numPins 1#32 pesI (some tokP) exF _
        hposI (hp06.trans (DecodeModel.PreservesRoots.of_add_right hpM6)) ?_
        (by rw [← hbagF]; simp only [Option.elim]; unfold sfModeVSpecMem; framecalc)
      rw [ite_eq_right (by decide)]
      refine ⟨rfl, hnpGe1, hnpLe256, hprawNe, rfl, rfl, hlenI,
        ⟨tokP, rfl, hpMI.2 _ _ _ hliveP,
          fun q szq tokq hl => hfresh q szq tokq (hp06.2 _ _ _ hl)⟩,
        rfl, ⟨rslM, evM, roM, pmM, cwM, csM, spI⟩, ?_,
        ⟨hden6I.1, hden6I.2.1, hden6I.2.2.1, hden6I.2.2.2.1,
         hden6I.2.2.2.2.1, hden6I.2.2.2.2.2, hdenI⟩⟩
      unfold univDecModeVSpec
      have hcond : (numPins.toNat == 0 || numPins.toNat > 256) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hcond]; decide)]
      dsimp only [bind, Option.bind]
      rw [hu1Eq]; dsimp only; rw [hu2Eq]; dsimp only; rw [hu3Eq]; dsimp only
      rw [hu4Eq]; dsimp only; rw [hu5Eq]; dsimp only; rw [hu6Eq]; dsimp only
      rw [hrslG]; dsimp only; rw [hevG]; dsimp only; rw [hroG]; dsimp only
      rw [hpmG]; dsimp only; rw [hcwG]; dsimp only; rw [hcsG]; dsimp only
      rw [hdecI]

private abbrev decMvZeroAndPinsExpr (rt c tbl mv praw numPins : BitVec 64) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p43 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
        args := (Arg.var p43.fst, Arg.var numPins, ()) } fun p44 =>
      Expr.jnz (Arg.var p44.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p43.fst, Arg.imm (t := i64) 32, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var praw, Arg.var p.fst, ()) } fun p =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p43.fst, Arg.imm (t := i64) 32, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var praw, Arg.var p.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p.fst, Arg.imm (t := i64) 8, ()) } fun p =>
                    Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p43.fst, Arg.imm (t := i64) 32, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var praw, Arg.var p.fst, ()) } fun p =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var p.fst, Arg.imm (t := i64) 16, ()) } fun p =>
                            Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
                              (Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p43.fst, Arg.imm (t := i64) 32, ()) } fun p =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var praw, Arg.var p.fst, ()) } fun p =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p.fst, Arg.imm (t := i64) 20, ()) } fun p =>
                                    Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
                                      (Expr.let_
                                        { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p43.fst, Arg.imm (t := i64) 32, ()) }
                                        fun p =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var praw, Arg.var p.fst, ()) } fun p =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var p.fst, Arg.imm (t := i64) 24, ()) }
                                            fun p =>
                                            Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
                                              (Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var p43.fst, Arg.imm (t := i64) 1,
                                                    ()) } fun p =>
                                                Expr.jump Js.fst (Arg.var p.fst, ())))))))
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var mv, Arg.imm (t := i64) 48, ()) } fun p45 =>
          Expr.store (t := i64) (Arg.var praw) (Arg.var p45.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var mv, Arg.imm (t := i64) 56, ()) } fun p46 =>
              Expr.store (t := i64) (Arg.var numPins) (Arg.var p46.fst)
                (decMvPinLoopExpr rt c tbl mv praw numPins)))) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm (t := i64) 0, ()))

private theorem dec_mv_zero_and_pins_wp {M : DecodeModel} {Γ : Env}
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec M))
    (hPin : Γ.Has "lk_sf_dec_pin_one" (univDecPinOneSpec M))
    {rt c tbl mv buf np nn lp nl ep ne rsl ev ro pm cw cs praw numPins : BitVec 64}
    {pad mvPad : BitVec 32} {bs : List UInt8} {pos pos1 pos2 pos3 pos4 pos5 pos6 : Nat}
    {rslI evI roI pmI cwI csI : BitVec 32}
    {nps eps : List (BitVec 64)} {nvs : Array LkName} {evs : Array LkExpr}
    {rslM evM : Option LkName} {roM pmM cwM csM : Option LkExpr}
    {pes0 : List PinEntryTuple} {tokP : M.RawTok} {st st6 stM : M.St} {roots : Bag}
    {R : Mem 64 → Prop} {mM : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrt : rt ≠ 0#64) (hmv : mv ≠ 0#64) (hprawNe : praw ≠ 0#64)
    (hnpGe1 : 1 ≤ numPins.toNat) (hnpLe256 : numPins.toNat ≤ 256)
    (hpos6 : pos6 ≤ bs.length) (hfit : bs.length < 2 ^ 64)
    (hfitN : nn.toNat * 8 < 2 ^ 64) (hfitE : ne.toNat * 8 < 2 ^ 64)
    (hlenN : nps.length = nn.toNat) (hszN : nvs.size = nn.toNat)
    (hlenE : eps.length = ne.toNat) (hszE : evs.size = ne.toNat)
    (htdN : TableDen M st nps nvs LkDecVal.name) (htdE : TableDen M st eps evs LkDecVal.expr)
    (hsubN : ∀ q, 0 < bagOfNzList nps q → 0 < roots q)
    (hsubE : ∀ q, 0 < bagOfNzList eps q → 0 < roots q)
    (hp06 : M.PreservesRoots st st6 roots)
    (hpM : M.PreservesRoots st6 stM (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
      (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))) roots))
    (hliveP : M.rawLive stM praw (numPins.toNat * 32) tokP)
    (hfresh : ∀ q szq tokq, M.rawLive st6 q szq tokq → q ≠ praw)
    (hden6 : OptDen M st6 rsl rslM LkDecVal.name ∧ OptDen M st6 ev evM LkDecVal.name ∧
      OptDen M st6 ro roM LkDecVal.expr ∧ OptDen M st6 pm pmM LkDecVal.expr ∧
      OptDen M st6 cw cwM LkDecVal.expr ∧ OptDen M st6 cs csM LkDecVal.expr)
    (hu1Eq : univDecU32 (bs.drop pos) = some (rslI.toNat, bs.drop pos1))
    (hu2Eq : univDecU32 (bs.drop pos1) = some (evI.toNat, bs.drop pos2))
    (hu3Eq : univDecU32 (bs.drop pos2) = some (roI.toNat, bs.drop pos3))
    (hu4Eq : univDecU32 (bs.drop pos3) = some (pmI.toNat, bs.drop pos4))
    (hu5Eq : univDecU32 (bs.drop pos4) = some (cwI.toNat, bs.drop pos5))
    (hu6Eq : univDecU32 (bs.drop pos5) = some (csI.toNat, bs.drop pos6))
    (hrslG : univOptTableGet nvs rslI.toNat = some rslM)
    (hevG : univOptTableGet nvs evI.toNat = some evM)
    (hroG : univOptTableGet evs roI.toNat = some roM)
    (hpmG : univOptTableGet evs pmI.toNat = some pmM)
    (hcwG : univOptTableGet evs cwI.toNat = some cwM)
    (hcsG : univOptTableGet evs csI.toNat = some csM)
    (hlen0 : pes0.length = numPins.toNat)
    (hmM' : (univPinArrayMem praw pes0 ⋆
      M.inv rt stM (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
        (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs))))))
        roots) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos6) 0#32 pad ⋆
      bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
      array64 np nps ⋆ array64 ep eps ⋆
      sfModeVSpecMem mv rsl ev ro pm cw cs 0#64 0#64 0#32 mvPad ⋆
      M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R) mM)
    (hk : ∀ (ok : BitVec 32) (pos' : Nat) (err' : BitVec 32) (st' : M.St)
      (rsl' ev' ro' pm' cw' cs' pins' npOut : BitVec 64) (en : BitVec 32)
      (pinEntries : List PinEntryTuple) (tokP' : Option M.RawTok) (extra : Bag) (m' : Mem 64),
      pos' ≤ bs.length → M.PreservesRoots st st' roots →
      (if ok = 0#32 then
        rsl' = 0#64 ∧ ev' = 0#64 ∧ ro' = 0#64 ∧ pm' = 0#64 ∧ cw' = 0#64 ∧ cs' = 0#64 ∧
        pins' = 0#64 ∧ npOut = 0#64 ∧ en = 0#32 ∧ pinEntries = [] ∧ tokP' = none
       else
        err' = 0#32 ∧ 1 ≤ numPins.toNat ∧ numPins.toNat ≤ 256 ∧
        pins' ≠ 0#64 ∧ npOut = numPins ∧ en = 1#32 ∧ pinEntries.length = numPins.toNat ∧
        (∃ t, tokP' = some t ∧ M.rawLive st' pins' (numPins.toNat * 32) t ∧
          (∀ q szq tokq, M.rawLive st q szq tokq → q ≠ pins')) ∧
        extra = bagAdd (bagOfOpt rsl') (bagAdd (bagOfOpt ev') (bagAdd (bagOfOpt ro')
          (bagAdd (bagOfOpt pm') (bagAdd (bagOfOpt cw') (bagAdd (bagOfOpt cs')
            (bagOfPins (pinEntries.map fun e => (e.1, e.2.1)))))))) ∧
        ∃ mvM : UnivModeVBlob,
          univDecModeVSpec nvs evs numPins.toNat (bs.drop pos) = some (mvM, bs.drop pos') ∧
          ModeVBlobDen M st' rsl' ev' ro' pm' cw' cs' pinEntries mvM) →
      (M.inv rt st' (bagAdd extra roots) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 ep eps ⋆
        sfModeVSpecMem mv rsl' ev' ro' pm' cw' cs' pins' npOut en mvPad ⋆
        univPinArrayMem pins' pinEntries ⋆
        tokP'.elim emp (fun t => M.rawSlack pins' (numPins.toNat * 32) t) ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (decMvZeroAndPinsExpr rt c tbl mv praw numPins) mM := by
  let Fz := M.inv rt stM (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
      (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))) roots) ⋆
    sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos6) 0#32 pad ⋆
    bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ array64 ep eps ⋆
    sfModeVSpecMem mv rsl ev ro pm cw cs 0#64 0#64 0#32 mvPad ⋆
    M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun z => (z, ())) (fun z => numPins.toNat - z.toNat) (mvZeroPinsLoopInv praw numPins Fz)
    (fun _L hL => by
      dsimp only [wp, vals, Arg.val]
      exact hL 0#64 mM ⟨pes0, hlen0, Nat.zero_le _, fun _ _ h => by simp at h,
        by dsimp only [Fz]; framecalc using hmM'⟩)
    fun _L z mz ⟨pesZ, hlenZ, hzle, hzeroZ, hmz⟩ ih => ?_
  dsimp only [Blocks.get] at hmz ⊢
  by_cases hzlt : z.toNat < numPins.toNat
  · have hult : z.ult numPins = true := by simp [BitVec.ult, hzlt]
    have hzLtP : z.toNat < pesZ.length := by omega
    have hm32 : z * (32 : BitVec 64) = BitVec.ofNat 64 (z.toNat * 32) :=
      sfBv64MulEq z 32 (by decide) (by omega)
    have hz1 : (z + (1 : BitVec 64)).toNat = z.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hgo : ∀ mZ', (univPinEntryMem (praw + BitVec.ofNat 64 (z.toNat * 32))
        0#64 0#64 0#32 0#32 0#64 ⋆ univPinArrayMem praw (pesZ.take z.toNat) ⋆
        univPinArrayMem (praw + BitVec.ofNat 64 ((z.toNat + 1) * 32)) (pesZ.drop (z.toNat + 1)) ⋆
        Fz) mZ' → _L (z + (1 : BitVec 64), ()) mZ' := fun mZ' hmZ' =>
      ih (z + (1 : BitVec 64)) mZ' (by rw [hz1]; omega)
        ⟨_, by simp [hlenZ], by rw [hz1]; omega,
          fun j hj hjl => by
            by_cases hje : j = z.toNat
            · subst hje; simp [List.getElem_set_self]
            · rw [List.getElem_set_ne (Ne.symm hje)]
              exact hzeroZ j (by simp at hj; exact hj) (by rw [hz1] at hjl; omega),
          univPinArrayMem_set_at (base := praw) (xs := pesZ) (i := z.toNat)
            (v := (0#64, 0#64, 0#32, 0#32, 0#64)) (R := Fz) (m := mZ') hzLtP (by omega)
            (by framecalc using hmZ')⟩
    clear ih
    have hmze := univPinArrayMem_entry_at hzLtP (by omega) hmz
    unfold univPinEntryMem at hmze; sym => fsteps; ftactic =>
      unfold univPinEntryMem; framecalc
  · have hult : z.ult numPins = false := by simp [BitVec.ult, hzlt]
    have hzeq : z.toNat = numPins.toNat := by omega
    have hpesRep := mv_zero_pins_inv_done hlenZ (fun j hj hjl => hzeroZ j hj (by omega))
    subst hpesRep
    dsimp only [Fz] at hmz; unfold sfModeVSpecMem at hmz
    sym => fsteps_nogrp; ftactic =>
      refine dec_mv_spec_pin_loop_wp hFreeMv hPin hrt hmv hprawNe hnpGe1 hnpLe256 hpos6 hfit
        hfitN hfitE hlenN hszN hlenE hszE htdN htdE hsubN hsubE hp06 hpM hliveP hfresh hden6
        hu1Eq hu2Eq hu3Eq hu4Eq hu5Eq hu6Eq hrslG hevG hroG hpmG hcwG hcsG ?_ hk
      unfold sfModeVSpecMem; framecalc

public section

/-- Universal `∀ bs : List UInt8` FrameCalc WP for
`lk_sf_dec_mode_v_spec(rt, c, tbl, mv, num_pins)`. -/
theorem lk_sf_dec_mode_v_spec_univ_wp (M : DecodeModel) (Γ : Env)
    (hMal : Γ.Has "c0_mheap_malloc" (mheapMallocObjSpec M))
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hOpt : Γ.Has "lk_sf_opt_table_get" (univOptTableGetSpec M))
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec M))
    (hPin : Γ.Has "lk_sf_dec_pin_one" (univDecPinOneSpec M)) :
    ∀ xs m Q X, univDecModeVSpecSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_mode_v_spec.body xs m Q X := by
  dsimp [lk_sf_dec_mode_v_spec]
  rintro ⟨rt, c, tbl, mv, numPins, ⟨⟩⟩ m Q X
    ⟨hrt, hmv, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, mvPad,
     roots, R, hpos, hfit, hfitN, hfitE, hlenN, hszN, hlenE, hszE, htdN, htdE, hsubN, hsubE,
     hm, hk⟩
  unfold Func.wp lk_sf_dec_mode_v_spec_body
  let Ftbl := lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ array64 ep eps ⋆ R
  let Frest := bytes buf bs ⋆ Ftbl
  let FailZero := fun (posF : Nat) (errF : BitVec 32) (stF : M.St) (exF : Bag) (mF : Mem 64)
      (hposF : posF ≤ bs.length) (hpF : M.PreservesRoots st stF roots)
      (hmF : (M.inv rt stF (bagAdd exF roots) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posF) errF pad ⋆
        sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Frest) mF) =>
    hk 0#32 posF errF stF 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 [] none exF mF
      hposF hpF
      (by rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by simp only [univPinArrayMem, Option.elim]; dsimp only [Frest, Ftbl] at hmF
          framecalc using hmF)
  by_cases hbadNp : numPins = 0#64 ∨ (256#64 : BitVec 64).ult numPins = true
  · sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jbad, ⟨⟩⟩ ⟨hJbad, _⟩; dsimp only [Blocks.get] at hJbad
      have hGoBad : _Jbad () m := by
        apply hJbad; clear hJbad; unfold sfCursorMem at hm; sym => fsteps; ftactic =>
          exact FailZero pos 1#32 st bagEmpty _ hpos (DecodeModel.PreservesRoots.refl _ _)
            (by rw [bagAdd_empty_left]; unfold sfCursorMem; dsimp only [Frest, Ftbl]; framecalc)
      clear hJbad
      by_cases h0 : numPins = 0#64; · subst h0; sym => fsteps
      have hgt : (256#64 : BitVec 64).ult numPins = true := by
        rcases hbadNp with h | h; exact absurd h h0; exact h
      sym => fsteps
  · have ⟨hnpNe0, hnpLe⟩ := not_or.mp hbadNp
    have hnpGe1 : 1 ≤ numPins.toNat :=
      Nat.pos_of_ne_zero fun h => hnpNe0 (BitVec.eq_of_toNat_eq h)
    have hnpLeF : (256#64 : BitVec 64).ult numPins = false := Bool.eq_false_iff.mpr hnpLe
    have hnpLe256 : numPins.toNat ≤ 256 := by
      have h1 := hnpLeF
      unfold BitVec.ult at h1; simp only [decide_eq_false_iff_not] at h1
      have h2 : (256#64 : BitVec 64).toNat = 256 := rfl; omega
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jbad, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps; ftactic =>
        let F0 := M.inv rt st roots ⋆
          sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Ftbl
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨buf, bs, pos, 0#32, pad, F0, hpos, hfit,
          by dsimp only [F0, Ftbl]; framecalc using hm,
          fun rslI pos1 err1 m1 hpos1 hm1 herr1 hu1 => ?_⟩
        clear hm
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨buf, bs, pos1, err1, pad, F0, hpos1, hfit, hm1,
          fun evI pos2 err2 m2 hpos2 hm2 herr2 hu2 => ?_⟩
        clear hm1
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨buf, bs, pos2, err2, pad, F0, hpos2, hfit, hm2,
          fun roI pos3 err3 m3 hpos3 hm3 herr3 hu3 => ?_⟩
        clear hm2
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨buf, bs, pos3, err3, pad, F0, hpos3, hfit, hm3,
          fun pmI pos4 err4 m4 hpos4 hm4 herr4 hu4 => ?_⟩
        clear hm3
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨buf, bs, pos4, err4, pad, F0, hpos4, hfit, hm4,
          fun cwI pos5 err5 m5 hpos5 hm5 herr5 hu5 => ?_⟩
        clear hm4
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨buf, bs, pos5, err5, pad, F0, hpos5, hfit, hm5,
          fun csI pos6 err6 m6 hpos6 hm6 herr6 hu6 => ?_⟩
        clear hm5; unfold sfCursorMem at hm6
        by_cases he6 : err6 ≠ 0#32
        · sym => fsteps; ftactic =>
            exact FailZero pos6 err6 st bagEmpty m6 hpos6 (DecodeModel.PreservesRoots.refl _ _)
              (by rw [bagAdd_empty_left]; unfold sfCursorMem; dsimp only [F0, Frest] at hm6 ⊢
                  framecalc using hm6)
        · have he60 : err6 = 0#32 := Classical.not_not.mp he6; subst he60
          have ⟨he50, _⟩ := herr6.mp rfl; have ⟨he40, _⟩ := herr5.mp he50
          have ⟨he30, _⟩ := herr4.mp he40; have ⟨he20, _⟩ := herr3.mp he30
          have ⟨he10, _⟩ := herr2.mp he20
          have ⟨_, hu1Eq⟩ := hu1 he10; have ⟨_, hu2Eq⟩ := hu2 he20
          have ⟨_, hu3Eq⟩ := hu3 he30; have ⟨_, hu4Eq⟩ := hu4 he40
          have ⟨_, hu5Eq⟩ := hu5 he50; have ⟨_, hu6Eq⟩ := hu6 rfl
          dsimp only [F0, Ftbl] at hm6
          unfold lkSfDecTablesMem sfModeVSpecMem at hm6
          obtain ⟨Funt, hFunt, hm6'⟩ : ∃ Funt : Mem 64 → Prop,
              Funt = (cell64 c buf ⋆ cell64 (c + 8#64) (BitVec.ofNat 64 bs.length) ⋆
                cell64 (c + 16#64) (BitVec.ofNat 64 pos6) ⋆ cell (t := i32) (c + 28#64) pad ⋆
                bytes buf bs ⋆ cell64 (tbl + 16#64) lp ⋆ cell64 (tbl + 24#64) nl ⋆
                cell64 (mv + 48#64) 0#64 ⋆ cell64 (mv + 56#64) 0#64 ⋆
                cell (t := i32) (mv + 64#64) 0#32 ⋆ cell (t := i32) (mv + 68#64) mvPad ⋆ R) ∧
              (M.inv rt st roots ⋆ array64 np nps ⋆ array64 ep eps ⋆
                cell (t := i32) (c + 24#64) 0#32 ⋆ cell64 tbl np ⋆ cell64 (tbl + 8#64) nn ⋆
                cell64 (tbl + 32#64) ep ⋆ cell64 (tbl + 40#64) ne ⋆ cell64 mv 0#64 ⋆
                cell64 (mv + 8#64) 0#64 ⋆ cell64 (mv + 16#64) 0#64 ⋆ cell64 (mv + 24#64) 0#64 ⋆
                cell64 (mv + 32#64) 0#64 ⋆ cell64 (mv + 40#64) 0#64 ⋆ Funt) m6 :=
            ⟨_, rfl, by framecalc using hm6⟩
          clear hm6
          sym => fsteps; ftactic =>
            refine dec_mv_opt_get_step hOpt hlenN (by omega) hfitN htdN hsubN
              (by framecalc using hm6') fun rsl st1 e1 mA1 hp1 hmA1 hok1 => ?_
            clear hm6'; sym => fsteps; ftactic =>
              refine dec_mv_opt_get_step hOpt hlenN (by omega) hfitN
                (htdN.preserve hsubN hp1.1) (fun _ h => bagAdd_pos_right (hsubN _ h))
                (by framecalc) fun ev st2 e2 mA2 hp2 hmA2 hok2 => ?_
              clear hmA1; sym => fsteps; ftactic =>
                have hp02 : M.PreservesRoots st st2 roots :=
                  hp1.trans (DecodeModel.PreservesRoots.of_add_right hp2)
                refine dec_mv_opt_get_step hOpt hlenE (by omega) hfitE
                  (htdE.preserve hsubE hp02.1)
                  (fun _ h => bagAdd_pos_right (bagAdd_pos_right (hsubE _ h)))
                  (by framecalc) fun ro st3 e3 mA3 hp3 hmA3 hok3 => ?_
                clear hmA2; sym => fsteps; ftactic =>
                  have hp03 : M.PreservesRoots st st3 roots := hp02.trans
                    (DecodeModel.PreservesRoots.of_add_right
                      (DecodeModel.PreservesRoots.of_add_right hp3))
                  refine dec_mv_opt_get_step hOpt hlenE (by omega) hfitE
                    (htdE.preserve hsubE hp03.1)
                    (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (hsubE _ h))))
                    (by framecalc) fun pm st4 e4 mA4 hp4 hmA4 hok4 => ?_
                  clear hmA3; sym => fsteps; ftactic =>
                    have hp04 : M.PreservesRoots st st4 roots := hp03.trans
                      (DecodeModel.PreservesRoots.of_add_right
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right hp4)))
                    refine dec_mv_opt_get_step hOpt hlenE (by omega) hfitE
                      (htdE.preserve hsubE hp04.1)
                      (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
                        (bagAdd_pos_right (hsubE _ h)))))
                      (by framecalc) fun cw st5 e5 mA5 hp5 hmA5 hok5 => ?_
                    clear hmA4; sym => fsteps; ftactic =>
                      have hp05 : M.PreservesRoots st st5 roots := hp04.trans
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right
                            (DecodeModel.PreservesRoots.of_add_right
                              (DecodeModel.PreservesRoots.of_add_right hp5))))
                      refine dec_mv_opt_get_step hOpt hlenE (by omega) hfitE
                        (htdE.preserve hsubE hp05.1)
                        (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
                          (bagAdd_pos_right (bagAdd_pos_right (hsubE _ h))))))
                        (by framecalc) fun cs st6 e6 mA6 hp6 hmA6 hok6 => ?_
                      clear hmA5
                      have hp06 : M.PreservesRoots st st6 roots := hp05.trans
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right
                            (DecodeModel.PreservesRoots.of_add_right
                              (DecodeModel.PreservesRoots.of_add_right
                                (DecodeModel.PreservesRoots.of_add_right hp6)))))
                      let b6 := bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
                        (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))
                      have hbag6 : bagAdd (bagOfOpt cs) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt pm)
                          (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt ev)
                            (bagAdd (bagOfOpt rsl) roots))))) = bagAdd b6 roots := by
                        funext q; dsimp only [b6, bagAdd]; omega
                      have hbag6Free : bagAdd b6 roots = bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
                          (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
                            (bagAdd (bagOfOpt cs)
                              (bagAdd (bagOfPins ([] : List _)) roots)))))) := by
                        funext q; dsimp only [b6, bagOfPins, bagAdd, bagEmpty]; omega
                      rw [hbag6] at hmA6
                      by_cases heOpt : e6 ≠ 0#32
                      · sym => fsteps; ftactic =>
                          refine sf_wp_call_m hFreeMv (univFreeModeVSpecSpec_mono M) ?_
                            (fun _ _ h => h)
                          dsimp only [sfCps, univFreeModeVSpecSpec, vals, Arg.val]
                          rw [ite_eq_right (not_or.mpr ⟨hrt, hmv⟩)]
                          refine ⟨st6, rsl, ev, ro, pm, cw, cs, 0#64, 0#64, 0#32, mvPad, [], none,
                            roots, sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                              (BitVec.ofNat 64 pos6) e6 pad ⋆ Frest,
                            by rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩,
                            by simp only [List.map_nil, univPinArrayMem, Option.elim]
                               rw [← hbag6Free]; subst hFunt; unfold sfCursorMem sfModeVSpecMem
                               dsimp only [Frest, Ftbl]; unfold lkSfDecTablesMem; framecalc,
                            fun stF exF mF hpF hmF => ?_⟩
                          rw [ite_eq_left rfl] at hpF; sym => fsteps; ftactic =>
                            exact FailZero pos6 e6 stF exF mF hpos6 (hp06.trans hpF)
                              (by framecalc using hmF)
                      · have heOpt0 : e6 = 0#32 := Classical.not_not.mp heOpt; subst heOpt0
                        obtain ⟨he5', csM, hcsG, hdenCs⟩ := hok6 rfl
                        obtain ⟨he4', cwM, hcwG, hdenCw⟩ := hok5 he5'
                        obtain ⟨he3', pmM, hpmG, hdenPm⟩ := hok4 he4'
                        obtain ⟨he2', roM, hroG, hdenRo⟩ := hok3 he3'
                        obtain ⟨he1', evM, hevG, hdenEv⟩ := hok2 he2'
                        obtain ⟨_, rslM, hrslG, hdenRsl⟩ := hok1 he1'
                        have hden6 : OptDen M st6 rsl rslM LkDecVal.name ∧
                            OptDen M st6 ev evM LkDecVal.name ∧
                            OptDen M st6 ro roM LkDecVal.expr ∧
                            OptDen M st6 pm pmM LkDecVal.expr ∧
                            OptDen M st6 cw cwM LkDecVal.expr ∧
                            OptDen M st6 cs csM LkDecVal.expr :=
                          ⟨hdenRsl.preserve (hp2.trans (DecodeModel.PreservesRoots.of_add_right
                              (hp3.trans (DecodeModel.PreservesRoots.of_add_right
                                (hp4.trans (DecodeModel.PreservesRoots.of_add_right
                                  (hp5.trans (DecodeModel.PreservesRoots.of_add_right hp6))))))))
                              (fun h => by rw [bagOfOpt_ne_zero h]
                                           exact bagAdd_pos_left (bagSingle_pos _)),
                           hdenEv.preserve (hp3.trans (DecodeModel.PreservesRoots.of_add_right
                              (hp4.trans (DecodeModel.PreservesRoots.of_add_right
                                (hp5.trans (DecodeModel.PreservesRoots.of_add_right hp6))))))
                              (fun h => by rw [bagOfOpt_ne_zero h]
                                           exact bagAdd_pos_left (bagSingle_pos _)),
                           hdenRo.preserve (hp4.trans (DecodeModel.PreservesRoots.of_add_right
                              (hp5.trans (DecodeModel.PreservesRoots.of_add_right hp6))))
                              (fun h => by rw [bagOfOpt_ne_zero h]
                                           exact bagAdd_pos_left (bagSingle_pos _)),
                           hdenPm.preserve (hp5.trans (DecodeModel.PreservesRoots.of_add_right
                              hp6)) (fun h => by rw [bagOfOpt_ne_zero h]
                                                 exact bagAdd_pos_left (bagSingle_pos _)),
                           hdenCw.preserve hp6 (fun h => by
                             rw [bagOfOpt_ne_zero h]; exact bagAdd_pos_left (bagSingle_pos _)),
                           hdenCs⟩
                        have hsh : (numPins <<< (5 : Nat)).toNat = numPins.toNat * 32 := by
                          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                            Nat.mod_eq_of_lt (by omega)]
                        sym => fsteps; ftactic =>
                          refine sf_wp_call_m hMal (mheapMallocObjSpec_mono M) ?_ (fun _ _ h => h)
                          refine ⟨by dsimp only [Arg.val]; rw [hsh]; omega, st6, bagAdd b6 roots,
                            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos6)
                              0#32 pad ⋆ sfModeVSpecMem mv rsl ev ro pm cw cs 0#64 0#64 0#32
                              mvPad ⋆ Frest,
                            by subst hFunt; unfold sfCursorMem sfModeVSpecMem
                               dsimp only [Frest, Ftbl]; unfold lkSfDecTablesMem; framecalc,
                            fun stO mO hpO hmO => by
                              unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
                                refine sf_wp_call_m hFreeMv (univFreeModeVSpecSpec_mono M) ?_
                                  (fun _ _ h => h)
                                dsimp only [sfCps, univFreeModeVSpecSpec, vals, Arg.val]
                                rw [ite_eq_right (not_or.mpr ⟨hrt, hmv⟩)]
                                refine ⟨stO, rsl, ev, ro, pm, cw, cs, 0#64, 0#64, 0#32, mvPad, [],
                                  none, roots, sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                                    (BitVec.ofNat 64 pos6) 2#32 pad ⋆ Frest,
                                  by rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩,
                                  by simp only [List.map_nil, univPinArrayMem, Option.elim]
                                     rw [← hbag6Free]; unfold sfCursorMem; framecalc,
                                  fun stF exF mF hpF hmF => ?_⟩
                                rw [ite_eq_left rfl] at hpF; sym => fsteps; ftactic =>
                                  exact FailZero pos6 2#32 stF exF mF hpos6
                                    ((hp06.trans (DecodeModel.PreservesRoots.of_add_right
                                      hpO)).trans hpF) (by framecalc using hmF),
                            fun praw stM tokP mM hprawNe hpM hliveP hfresh hmM => ?_⟩
                          clear hmA6; dsimp only [Arg.val] at hliveP hmM; rw [hsh] at hliveP hmM
                          obtain ⟨pes0, hlen0, hmM'⟩ := univ_region_to_pinArrayMem (base := praw)
                            (n := numPins.toNat) (by omega) (m := mM) (by framecalc using hmM)
                          clear hmM
                          sym => fsteps_nogrp; ftactic =>
                            exact dec_mv_zero_and_pins_wp hFreeMv hPin hrt hmv hprawNe hnpGe1
                              hnpLe256 hpos6 hfit hfitN hfitE hlenN hszN hlenE hszE htdN htdE
                              hsubN hsubE hp06 hpM hliveP hfresh hden6 hu1Eq hu2Eq hu3Eq hu4Eq
                              hu5Eq hu6Eq hrslG hevG hroG hpmG hcwG hcsG hlen0
                              (by framecalc using hmM') hk

end

#assert_std3 lk_sf_dec_pin_one_univ_wp
#assert_std3 OptDen
#assert_std3 OptDen.preserve
#assert_std3 PinsDen
#assert_std3 bagOfPins_pos_of_getElem
#assert_std3 PinsDen.preserve
#assert_std3 ModeVBlobDen
#assert_std3 ModeVBlobDen.preserve
#assert_std3 univDecPinsAux_append
#assert_std3 univDecModeVSpecSpec
#assert_std3 univDecModeVSpecSpec_mono
#assert_std3 lk_sf_dec_mode_v_spec_univ_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
