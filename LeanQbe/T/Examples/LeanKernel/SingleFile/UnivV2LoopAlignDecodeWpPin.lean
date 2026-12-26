/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Linear Mode-V `lk_sf_dec_pin_one` WP on `(lkDecodeModelV2NoMdGeom G)`
(`UnivV2LoopAlignDecodeWpPin`)

Architecture-free (`0` ISA imports, `set_option framecalc.check true`, `XPost := False`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of
public declarations) Mode-V pin decoder WP directly on compiled
`SingleFile/Decode.lean`'s `lk_sf_dec_pin_one.body`:
- **`PinNoMdSpecs`** (internal `private structure`, not exported): zero-mock linear Mode-V spec
  bundle extending `DecodeBaseSpecs (lkDecodeModelV2NoMdGeom G) Γ` with the REAL compiled C0 specs
  from
  `UnivV2LoopAlignDecodeWpEnv` (`lk_quot_val_mk`, linear `lk_induct_val_mk`/`lk_induct_val_finish`,
  linear `lk_ctor_val_mk`/`lk_ctor_val_set_unsafe`, and `lk_cinfo_mk_{defn,thm,quot,induct,ctor}`).
- **`lk_sf_dec_pin_one_v2NoMd_wp`:** discharges `univDecPinOneSpec (lkDecodeModelV2NoMdGeom G)`
across all 5
  kinds (`0` thmInfo, `1` defnInfo, `2` inductInfo, `3` ctorInfo, `5` quotInfo), invalid pin kinds,
  and all EOF/bounds/OOM rollback paths, plugging directly into
  `UnivDecodeHelpersWp8.lk_sf_dec_mode_v_spec_univ_wp` and
  `UnivV2LoopAlignDecodeWpMv.lk_sf_decode_mode_v_blob_no13_wp`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpPin

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpDec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpEnv
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDecodeWpPin leaked arch imports: {arch.toList}"

section
private abbrev dmMd (G : List RegionEntry → Prop) : DecodeModel := lkDecodeModelV2NoMdGeom G

private structure PinNoMdSpecs (G : List RegionEntry →
    Prop) (Γ : Env) extends DecodeBaseSpecs (dmMd G) Γ where
  hQuotValMk : Γ.Has "lk_quot_val_mk" (lkCtor1U32ObjSpec (dmMd G) fun a qk out =>
    ∃ cv, a = .cval cv ∧ out = .quotVal ⟨cv, univDecQuotKindClamp qk.toNat⟩)
  hInductValMk : Γ.Has "lk_induct_val_mk" (lkInductValMkLiveNoMdSpec G)
  hInductValFinish : Γ.Has "lk_induct_val_finish" (lkInductValFinishLiveNoMdSpec G)
  hCtorValMk : Γ.Has "lk_ctor_val_mk" (lkCtorValMkLiveNoMdSpec G)
  hCtorValSetUnsafe : Γ.Has "lk_ctor_val_set_unsafe" (lkCtorValSetUnsafeLiveNoMdSpec G)
  hCinfoDefn : Γ.Has "lk_cinfo_mk_defn" (lkCtor1ObjSpec (dmMd G) fun a out =>
    ∃ v, a = .defnVal v ∧ out = .cinfo (.defnInfo v))
  hCinfoThm : Γ.Has "lk_cinfo_mk_thm" (lkCtor1ObjSpec (dmMd G) fun a out =>
    ∃ v, a = .thmVal v ∧ out = .cinfo (.thmInfo v))
  hCinfoQuot : Γ.Has "lk_cinfo_mk_quot" (lkCtor1ObjSpec (dmMd G) fun a out =>
    ∃ v, a = .quotVal v ∧ out = .cinfo (.quotInfo v))
  hCinfoInduct : Γ.Has "lk_cinfo_mk_induct" (lkCtor1ObjSpec (dmMd G) fun a out =>
    ∃ v, a = .inductVal v ∧ out = .cinfo (.inductInfo v))
  hCinfoCtor : Γ.Has "lk_cinfo_mk_ctor" (lkCtor1ObjSpec (dmMd G) fun a out =>
    ∃ v, a = .ctorVal v ∧ out = .cinfo (.ctorInfo v))

/-! ## 1. Spec Monotonicity & Shared Pin-Decoding Helpers -/

private theorem lkInductValMkLiveNoMdSpec_mono {G : List RegionEntry →
    Prop} : SfSpecMono (lkInductValMkLiveNoMdSpec G) := by
  rintro ⟨rt, cv, np, ni, all, cts, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨st, rest, cvM, npM, niM, allM, ctsM, R, h1, h2, h3, h4, h5, hm, hoom, hok⟩ imp
  exact ⟨st, rest, cvM, npM, niM, allM, ctsM, R, h1, h2, h3, h4, h5, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun r st' m' hr hp hd hm' => imp _ _ (hok r st' m' hr hp hd hm')⟩

private theorem lkInductValFinishLiveNoMdSpec_mono {G : List RegionEntry →
    Prop} : SfSpecMono (lkInductValFinishLiveNoMdSpec G) := by
  rintro ⟨rt, o, nn, fl, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  dsimp only [lkInductValFinishLiveNoMdSpec] at h ⊢
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at h ⊢
    rcases h with ⟨st, rest, R, hm, hk⟩
    exact ⟨st, rest, R, hm, fun st' ex m' hp hm' => imp _ _ (hk st' ex m' hp hm')⟩
  · rw [ite_eq_right ho] at h ⊢
    rcases h with ⟨st, rest, cv, np, ni, nnM, all, cts, R, h1, h2, hm, hk⟩
    exact ⟨st, rest, cv, np, ni, nnM, all, cts, R, h1, h2, hm,
      fun st' m' hp hd hm' => imp _ _ (hk st' m' hp hd hm')⟩

private theorem lkCtorValMkLiveNoMdSpec_mono {G : List RegionEntry →
    Prop} : SfSpecMono (lkCtorValMkLiveNoMdSpec G) := by
  rintro ⟨rt, cv, ind, cidx, np, nf, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨st, rest, cvM, indM, cidxM, npM, nfM, R, h1, h2, h3, h4, h5, hm, hoom, hok⟩ imp
  exact ⟨st, rest, cvM, indM, cidxM, npM, nfM, R, h1, h2, h3, h4, h5, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun r st' m' hr hp hd hm' => imp _ _ (hok r st' m' hr hp hd hm')⟩

private theorem lkCtorValSetUnsafeLiveNoMdSpec_mono {G : List RegionEntry → Prop} :
    SfSpecMono (lkCtorValSetUnsafeLiveNoMdSpec G) := by
  rintro ⟨o, iu, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  dsimp only [lkCtorValSetUnsafeLiveNoMdSpec] at h ⊢
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact imp _ _ h
  · rw [ite_eq_right ho] at h ⊢
    rcases h with ⟨rt, st, rest, cv, ind, cidx, np, nf, R, h1, hm, hk⟩
    exact ⟨rt, st, rest, cv, ind, cidx, np, nf, R, h1, hm,
      fun st' m' hp hd hm' => imp _ _ (hk st' m' hp hd hm')⟩

private theorem bag_swap_head2 (a b c : Bag) :
    bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := by
  funext q; dsimp only [bagAdd]; omega

private theorem pin_opt_dec1_wp {G : List RegionEntry →
    Prop} {Γ : Env} (hDec : Γ.Has "lk_dec" (lkDecObjSpec (dmMd G)))
    {rt a : BitVec 64} {st : DecodeSt} {ex0 roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {tail : Expr Val Cont [i32]}
    (hm : ((dmMd G).inv rt st (bagAdd (bagOfOpt a) (bagAdd ex0 roots)) ⋆ F) m)
    (hk : ∀ st1 ex1 m1, (dmMd G).PreservesRoots st st1 roots →
      ((dmMd G).inv rt st1 (bagAdd ex1 roots) ⋆ F) m1 → wp Γ Q X tail m1) :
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
        refine sf_wp_call_m hDec (lkDecObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
        refine ⟨st, bagAdd ex0 roots, F, hm, fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
        rw [← bagAdd_assoc] at hm1
        have hgo : _Jd () m1 := hJd () m1 (hk st1 (bagAdd ex1 ex0) m1
          (DecodeModel.PreservesRoots.of_add_right hp1) hm1)
        clear hJd hk; sym => fsteps

private theorem pin_dec3_cps {G : List RegionEntry →
    Prop} {Γ : Env} (hDec : Γ.Has "lk_dec" (lkDecObjSpec (dmMd G)))
    {rt a b cObj : BitVec 64} {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {k : Expr Val Cont [i32]}
    (hm : ((dmMd G).inv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b)
        (bagAdd (bagSingle cObj) roots))) ⋆ F) m)
    (hk : ∀ st3 ex3 m3, (dmMd G).PreservesRoots st st3 roots →
      ((dmMd G).inv rt st3 (bagAdd ex3 roots) ⋆ F) m3 → wp Γ Q X k m3) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var a, ())
      fun _ => Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var b, ())
      fun _ => Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var cObj, ())
      fun _ => k) m := by
  refine sf_wp_call_m hDec (lkDecObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
  refine ⟨st, bagAdd (bagSingle b) (bagAdd (bagSingle cObj) roots), F, hm,
    fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
  rw [bag_swap_head2] at hm1
  refine sf_wp_call_m hDec (lkDecObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
  refine ⟨st1, bagAdd ex1 (bagAdd (bagSingle cObj) roots), F, hm1,
    fun _ st2 ex2 m2 hp2 hm2 => ?_⟩
  have hsw : bagAdd ex2 (bagAdd ex1 (bagAdd (bagSingle cObj) roots)) =
      bagAdd (bagSingle cObj) (bagAdd (bagAdd ex2 ex1) roots) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hsw] at hm2
  refine sf_wp_call_m hDec (lkDecObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
  refine ⟨st2, bagAdd (bagAdd ex2 ex1) roots, F, hm2, fun _ st3 ex3 m3 hp3 hm3 => ?_⟩
  rw [← bagAdd_assoc] at hm3
  exact hk st3 (bagAdd ex3 (bagAdd ex2 ex1)) m3
    (((DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right hp1)).trans
      (DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right hp2))).trans
      (DecodeModel.PreservesRoots.of_add_right hp3)) hm3

private theorem pin_store_ci_wp {G : List RegionEntry → Prop} {Γ : Env}
    (hInc : Γ.Has "lk_inc" (lkIncObjSpec (dmMd G)))
    {rt c tbl out ci ni : BitVec 64} {pk : BitVec 32} {m0 mF : Mem 64}
    {Q : Post [i32]} {X : XPost} (E : PinOneCtx (dmMd G) rt c tbl out m0 Q)
    {posF : Nat} {stF : DecodeSt} {exF : Bag}
    (hposF : posF ≤ E.bs.length) (hniLt : ni.toNat < E.nps.length)
    (hniSz : ni.toNat < E.nvs.size)
    (hdenN0 : lkDecodeDenNz E.st (E.nps[ni.toNat]'hniLt) (.name (E.nvs[ni.toNat]'hniSz)))
    (hnmPosR : 0 < E.roots (E.nps[ni.toNat]'hniLt))
    (hpF : (dmMd G).PreservesRoots E.st stF E.roots)
    (hmF : ((dmMd G).inv rt stF (bagAdd exF E.roots) ⋆ E.sfCur posF 0#32) mF)
    (hOk : ci ≠ 0#64 → exF = bagSingle ci ∧
      ∃ pM : UnivPinSpec, univDecPinOne E.nvs E.evs (E.bs.drop E.pos) =
        some (pM, E.bs.drop posF) ∧ pM.name = E.nvs[ni.toNat]'hniSz ∧
        (dmMd G).denCinfo stF ci pM.expected ∧ pk.toNat = pM.pinKind) :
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
      refine sf_wp_call_m hInc (lkIncObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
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
            ⟨rfl, rfl, (dmMd G).den_ne_zero E.st _ _ hdenN0, hci0, rfl, rfl, pM, hdecP,
              by rw [hnmEq]; exact hp8.1 _ _ (bagAdd_pos_right hnmPosR)
                   (hpF.1 _ _ hnmPosR hdenN0),
              hp8.1 _ _ (bagAdd_pos_left (bagSingle_pos ci)) hdenCi, hpkP⟩

private theorem pin_2_finish_live_wp {G : List RegionEntry →
    Prop} {Γ : Env} (hMV : PinNoMdSpecs G Γ)
    {rt c tbl out cv npN niN allO ctsO nnN : BitVec 64} {fl : BitVec 32}
    {m0 mC : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx (dmMd G) rt c tbl out m0 Q)
    {pos10 : Nat} {stC : DecodeSt} {cvM : LkConstantVal} {npV nidxV nnV : BitVec 64}
    {allM ctsM : List LkName} {J : Cont [i64]}
    (hpos10 : pos10 ≤ E.bs.length)
    (hp0C : (dmMd G).PreservesRoots E.st stC E.roots)
    (hdenCv : lkDecodeDenNz stC cv (.cval cvM)) (hdenNp : lkDecodeDenNz stC npN (.nat npV.toNat))
    (hdenNi : lkDecodeDenNz stC niN (.nat nidxV.toNat))
    (hdenAll : lkDecodeDenNz stC allO (.nameList allM))
    (hdenCts : lkDecodeDenNz stC ctsO (.nameList ctsM))
    (hdenNn : lkDecodeDenNz stC nnN (.nat nnV.toNat))
    (hmC : ((dmMd G).inv rt stC (bagAdd (bagSingle cv) (bagAdd (bagSingle npN)
      (bagAdd (bagSingle niN) (bagAdd (bagSingle allO) (bagAdd (bagSingle ctsO)
        (bagAdd (bagSingle nnN) E.roots)))))) ⋆ E.sfCur pos10 0#32) mC)
    (hAfterCi : ∀ (ci : BitVec 64) (stF : DecodeSt) (exF : Bag) (mF : Mem 64),
      (dmMd G).PreservesRoots E.st stF E.roots →
      ((dmMd G).inv rt stF (bagAdd exF E.roots) ⋆ E.sfCur pos10 0#32) mF →
      (ci ≠ 0#64 → exF = bagSingle ci ∧
        let f := fl.toNat
        let iv : LkInductiveVal :=
          { toConstantVal := cvM, numParams := npV.toNat, numIndices := nidxV.toNat
          , all := allM, ctors := ctsM, numNested := nnV.toNat
          , isRec := (f &&& 1) != 0, isUnsafe := (f &&& 2) != 0
          , isImpredicative := (f &&& 4) != 0, isK := (f &&& 8) != 0
          , hasProjections := (f &&& 16) != 0, hasEta := (f &&& 32) != 0
          , hasLargeElim := (f &&& 64) != 0, isReflexive := false }
        (dmMd G).denCinfo stF ci (.inductInfo iv)) →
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
  refine sf_wp_call_m hMV.hInductValMk lkInductValMkLiveNoMdSpec_mono ?_ (fun _ _ h => h)
  refine ⟨stC, bagAdd (bagSingle nnN) E.roots, cvM, npV.toNat, nidxV.toNat, allM, ctsM,
    E.sfCur pos10 0#32, hdenCv, hdenNp, hdenNi, hdenAll, hdenCts, hmC,
    fun stO exO mO hpO hmO => by
      clear hAfterCi
      rw [bag_swap_head2] at hmO
      refine sf_wp_call_m hMV.hInductValFinish lkInductValFinishLiveNoMdSpec_mono ?_
        (fun _ _ h => h)
      dsimp only [sfCps, lkInductValFinishLiveNoMdSpec, vals, Arg.val]; rw [ite_eq_left rfl]
      refine ⟨stO, bagAdd exO E.roots, E.sfCur pos10 0#32, hmO, fun stF exF mF hpF hmF => ?_⟩
      rw [← bagAdd_assoc] at hmF
      change ((dmMd G).inv _ _ _ ⋆ _) mF at hmF
      dsimp only [PinOneCtx.sfCur] at hmF; unfold sfCursorMem at hmF; sym => fsteps; ftactic =>
        exact E.fail hpos10 ((hp0C.trans (DecodeModel.PreservesRoots.of_add_right hpO)).trans
          (DecodeModel.PreservesRoots.of_add_right hpF))
          (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc),
    fun iv stD mD hivNe hpD hpartIv hmD => ?_⟩
  refine sf_wp_call_m hMV.hInductValFinish lkInductValFinishLiveNoMdSpec_mono ?_
        (fun _ _ h => h)
  dsimp only [sfCps, lkInductValFinishLiveNoMdSpec, vals, Arg.val]; rw [ite_eq_right hivNe]
  refine ⟨stD, E.roots, cvM, npV.toNat, nidxV.toNat, nnV.toNat, allM, ctsM, E.sfCur pos10 0#32,
    hpartIv, hpD.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenNn, hmD,
    fun stE mE hpE hdenIvF hmE => ?_⟩
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hMV.hCinfoInduct
      (lkCtor1ObjSpec_mono (dmMd G) _) ?_ (fun _ _ h => h)
    refine ⟨stE, E.roots, _, _, E.sfCur pos10 0#32, ⟨_, rfl, rfl⟩, hdenIvF, hmE,
      fun stO exO mO hpO hmO => hAfterCi 0#64 stO exO mO
        (((hp0C.trans (DecodeModel.PreservesRoots.of_add_right hpD)).trans hpE).trans hpO) hmO
        (fun h => absurd rfl h),
      fun ci stF mF _ hpF hdenCi hmF => hAfterCi ci stF (bagSingle ci) mF
        (((hp0C.trans (DecodeModel.PreservesRoots.of_add_right hpD)).trans hpE).trans hpF) hmF
        (fun _ => ⟨rfl, hdenCi⟩)⟩

private theorem pin_3_finish_live_wp {G : List RegionEntry →
    Prop} {Γ : Env} (hMV : PinNoMdSpecs G Γ)
    {rt c tbl out cv indP ciN npN nfN : BitVec 64} {iu : BitVec 32}
    {m0 mD : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx (dmMd G) rt c tbl out m0 Q)
    {pos9 : Nat} {stD : DecodeSt} {cvM : LkConstantVal} {indM : LkName}
    {cidxV npV nfV : BitVec 64} {J : Cont [i64]}
    (hpos9 : pos9 ≤ E.bs.length)
    (hp0D : (dmMd G).PreservesRoots E.st stD E.roots)
    (hdenCv : lkDecodeDenNz stD cv (.cval cvM)) (hdenInd : lkDecodeDenNz stD indP (.name indM))
    (hdenCiN : lkDecodeDenNz stD ciN (.nat cidxV.toNat))
    (hdenNpN : lkDecodeDenNz stD npN (.nat npV.toNat))
    (hdenNfN : lkDecodeDenNz stD nfN (.nat nfV.toNat))
    (hmD : ((dmMd G).inv rt stD (bagAdd (bagSingle cv) (bagAdd (bagSingle indP)
      (bagAdd (bagSingle ciN) (bagAdd (bagSingle npN) (bagAdd (bagSingle nfN) E.roots))))) ⋆
      E.sfCur pos9 0#32) mD)
    (hAfterCi : ∀ (ci : BitVec 64) (stF : DecodeSt) (exF : Bag) (mF : Mem 64),
      (dmMd G).PreservesRoots E.st stF E.roots →
      ((dmMd G).inv rt stF (bagAdd exF E.roots) ⋆ E.sfCur pos9 0#32) mF →
      (ci ≠ 0#64 → exF = bagSingle ci ∧
        (dmMd G).denCinfo stF ci (.ctorInfo ⟨cvM, indM, cidxV.toNat, npV.toNat, nfV.toNat,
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
  refine sf_wp_call_m hMV.hCtorValMk lkCtorValMkLiveNoMdSpec_mono ?_ (fun _ _ h => h)
  refine ⟨stD, E.roots, cvM, indM, cidxV.toNat, npV.toNat, nfV.toNat, E.sfCur pos9 0#32,
    hdenCv, hdenInd, hdenCiN, hdenNpN, hdenNfN, hmD,
    fun stO exO mO hpO hmO => by
      clear hAfterCi
      refine sf_wp_call_m hMV.hCtorValSetUnsafe lkCtorValSetUnsafeLiveNoMdSpec_mono ?_
        (fun _ _ h => h)
      dsimp only [sfCps, lkCtorValSetUnsafeLiveNoMdSpec, vals, Arg.val]; rw [ite_eq_left rfl]
      change ((dmMd G).inv _ _ _ ⋆ _) mO at hmO
      dsimp only [PinOneCtx.sfCur] at hmO; unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
        exact E.fail hpos9 (hp0D.trans hpO)
          (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc),
    fun ct stE mE hctNe hpE hpartCt hmE => ?_⟩
  refine sf_wp_call_m hMV.hCtorValSetUnsafe lkCtorValSetUnsafeLiveNoMdSpec_mono ?_
        (fun _ _ h => h)
  dsimp only [sfCps, lkCtorValSetUnsafeLiveNoMdSpec, vals, Arg.val]; rw [ite_eq_right hctNe]
  refine ⟨rt, stE, E.roots, cvM, indM, cidxV.toNat, npV.toNat, nfV.toNat, E.sfCur pos9 0#32,
    hpartCt, hmE, fun stF mF hpF hdenCtF hmF => ?_⟩
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hMV.hCinfoCtor
      (lkCtor1ObjSpec_mono (dmMd G) _) ?_ (fun _ _ h => h)
    refine ⟨stF, E.roots, _, _, E.sfCur pos9 0#32, ⟨_, rfl, rfl⟩, hdenCtF, hmF,
      fun stO exO mO hpO hmO => hAfterCi 0#64 stO exO mO
        (((hp0D.trans hpE).trans hpF).trans hpO) hmO (fun h => absurd rfl h),
      fun ci stG mG _ hpG hdenCi hmG => hAfterCi ci stG (bagSingle ci) mG
        (((hp0D.trans hpE).trans hpF).trans hpG) hmG (fun _ => ⟨rfl, hdenCi⟩)⟩

/-! ## 2. All 4 Dispatch Cases of `lk_sf_dec_pin_one` over `PinNoMdSpecs` -/

private theorem dec_pin_live_0_5_inv_wp {G : List RegionEntry → Prop} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec (dmMd G)))
    (hMV : PinNoMdSpecs G Γ)
    {rt c tbl out : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx (dmMd G) rt c tbl out m Q) (hlt : E.pos < E.bs.length)
    (hcvOk : pinHasValidCval E.nvs E.ne.toNat (E.bs.drop (E.pos + 1)))
    (hpk : let t := (E.bs[E.pos]'hlt).toBitVec.setWidth 32
      t ≠ 1#32 ∧ t ≠ 2#32 ∧ t ≠ 3#32) :
    Func.wp Γ lk_sf_dec_pin_one.body (rt, c, tbl, out, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE; have hszE := E.hszE
  rcases hcvOk with ⟨niM, lpsM0, tiM, r1, r2, r3, hd1, hniM, hdlps, hd2, htiM⟩
  have hlen1 := pin_u32_len_ge hd1; have hlen2 := pin_u32_len_ge hd2
  dsimp [lk_sf_dec_pin_one]; unfold Func.wp lk_sf_dec_pin_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, (dmMd G).inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [PinOneCtx.Ftbl]; framecalc using hm0,
    fun pk pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
  obtain ⟨hpos1Eq, hu8Eq⟩ := hu8 rfl
  have hpkEq : pk = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  rw [← hpkEq] at hpk; rcases hpk with ⟨hne1, hne2, hne3⟩
  have hpos1Ge : pos1 + 4 ≤ E.bs.length := by rw [hpos1Eq]; simp at hlen1; omega
  unfold sfCursorMem at hm1; sym => fsteps; ftactic =>
    refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
    refine ⟨E.buf, E.bs, pos1, 0#32, E.pad,
      (dmMd G).inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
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
        refine sf_wp_call_m hIdx (univDecIdxListSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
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
              (dmMd G).inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos3, E.hfit,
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
              E.hsubN _
                (bagOfNzList_pos_of_getElem hniLt ((dmMd G).den_ne_zero E.st _ _ hdenN0))
            have htyPosR : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
              E.hsubE _
                (bagOfNzList_pos_of_getElem htiLt ((dmMd G).den_ne_zero E.st _ _ hdenE0))
            unfold sfCursorMem at hm4
            obtain ⟨Rchk4, hm4Chk⟩ := E.chk_ne_name_cell (stX := st3)
              (bX := bagAdd (bagSingle lps) E.roots) (posX := pos4) (mX := m4)
              hniLt (by framecalc using hm4)
            have hKeep4 :
              ∃ _ : Unit, ((dmMd G).inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆
                E.sfCur pos4 0#32) m4 :=
              ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc using hm4⟩
            have hKeep4C : ∃ _ : Unit, _ := ⟨(), hm4Chk⟩; clear hm4 hm4Chk
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; rcases hKeep4C with ⟨_, hm4Chk⟩; sym => fsteps; ftactic =>
                rcases hKeep4 with ⟨_, hm4⟩; clear hm4Chk
                refine sf_wp_call_m hMV.hInc
                  (lkIncObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                refine ⟨rt, st3, bagAdd (bagSingle lps) E.roots, E.sfCur pos4 0#32,
                  bagAdd_pos_right hnmPosR, hm4, fun st5 m5 hp5 hm5 => ?_⟩
                clear hm4
                obtain ⟨Rt5, hm5Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m5)
                  (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm5; framecalc using hm5)
                have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5; sym => fsteps; ftactic =>
                  rcases hKeep5 with ⟨_, hm5⟩; clear hm5Ty
                  refine sf_wp_call_m hMV.hInc
                    (lkIncObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                  refine ⟨rt, st5, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                      (bagAdd (bagSingle lps) E.roots), E.sfCur pos4 0#32,
                    bagAdd_pos_right (bagAdd_pos_right htyPosR), hm5, fun st6 m6 hp6 hm6 => ?_⟩
                  clear hm5
                  have hp36 : (dmMd G).PreservesRoots E.st st6 E.roots :=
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
                      refine sf_wp_call_m hMV.hCvalMk (lkCtor3ObjSpec_mono (dmMd G) _) ?_
                        (fun _ _ h => h)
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
                      have hp07 : (dmMd G).PreservesRoots E.st st7 E.roots :=
                        hp36.trans hp7
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jci, ⟨⟩⟩ ⟨hJci, _⟩; dsimp only [Blocks.get] at hJci
                        have hAfterCi (ci : BitVec 64) (posF : Nat) (stF : DecodeSt) (exF : Bag)
                            (mF : Mem 64) (hposF : posF ≤ E.bs.length)
                            (hpF : (dmMd G).PreservesRoots E.st stF E.roots)
                            (hmF : ((dmMd G).inv rt stF (bagAdd exF E.roots) ⋆
                              E.sfCur posF 0#32) mF)
                            (hOk : ci ≠ 0#64 → exF = bagSingle ci ∧
                              ∃ pM : UnivPinSpec, univDecPinOne E.nvs E.evs (E.bs.drop E.pos) =
                                some (pM, E.bs.drop posF) ∧ pM.name = cvM.name ∧
                                (dmMd G).denCinfo stF ci pM.expected ∧ pk.toNat = pM.pinKind) :
                            _Jci (ci, ()) mF := by
                          apply hJci; clear hJci
                          exact pin_store_ci_wp hMV.hInc E hposF hniLt hniSz hdenN0 hnmPosR
                            hpF hmF hOk
                        clear hJci
                        by_cases hpk0 : pk = 0#32
                        · subst hpk0
                          sym => fsteps; ftactic =>
                            refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
                            refine ⟨E.buf, E.bs, pos4, 0#32, E.pad,
                              (dmMd G).inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl,
                            hpos4,
                              E.hfit, by dsimp only [PinOneCtx.sfCur] at hm7; framecalc using hm7,
                              fun vi32 pos5 err5 m5 hpos5 hm5 herr5 hu3 => ?_⟩
                            clear hm7; apply FC.Head.head_wp_zext rfl (by decide)
                            dsimp only [Arg.val]
                            let vi : BitVec 64 := vi32.setWidth 64
                            have hviNat : vi.toNat = vi32.toNat := bv64_setWidth32_toNat vi32
                            unfold sfCursorMem at hm5
                            obtain ⟨R5, hm5Chk⟩ : ∃ R5, (cell (t := i32) (c + 24#64) err5 ⋆
                                cell64 (tbl + 40#64) E.ne ⋆ R5) m5 := by
                              dsimp only [PinOneCtx.Ftbl] at hm5; unfold lkSfDecTablesMem at hm5
                              exact ⟨_, by framecalc using hm5⟩
                            have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5
                            by_cases hbadV : err5 ≠ 0#32 ∨ E.ne.ule vi = true
                            · clear hAfterCi
                              have hKeep5C : ∃ _ : Unit, _ := ⟨(), hm5Chk⟩; clear hm5Chk
                              sym => fsteps_nogrp; ftactic =>
                                rintro ⟨_Jv, ⟨⟩⟩ ⟨hJv, _⟩; dsimp only [Blocks.get] at hJv
                                have hFailV : _Jv () m5 := by
                                  rcases hKeep5 with ⟨_, hm5⟩; clear hKeep5C; apply hJv
                                  sym => fsteps; ftactic =>
                                    refine sf_wp_call_m hMV.hDec
                                      (lkDecObjSpec_mono (dmMd G))
                                      ?_ (fun _ _ h => h)
                                    refine ⟨st7, E.roots, E.sfCur pos5 err5,
                                      by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                         framecalc using hm5,
                                      fun _ stD exD mD hpD hmD => ?_⟩
                                    dsimp only [PinOneCtx.sfCur] at hmD; unfold sfCursorMem at hmD
                                    sym => fsteps; ftactic =>
                                      exact E.fail hpos5 (hp07.trans hpD)
                                        (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                            framecalc)
                                clear hJv hKeep5; rcases hKeep5C with ⟨_, hm5Chk⟩
                                by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                                have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                                have h2 : E.ne.ule vi = true := by
                                  rcases hbadV with h | h; exact absurd rfl h; exact h
                                sym => fsteps
                            · have ⟨he5n, h2n⟩ := not_or.mp hbadV
                              have he50 : err5 = 0#32 := Classical.not_not.mp he5n; subst he50
                              have h2f := Bool.eq_false_iff.mpr h2n
                              have ⟨_, hu3Eq⟩ := hu3 rfl
                              have hviLt : vi.toNat < E.eps.length := by
                                have := bv64_lt_of_ule_false h2f; omega
                              have hviSz : vi.toNat < E.evs.size := by omega
                              have hdenV0 := E.htdE.2.1 vi.toNat hviSz hviLt
                              have hvPosR : 0 < E.roots (E.eps[vi.toNat]'hviLt) :=
                                E.hsubE _ (bagOfNzList_pos_of_getElem hviLt
                                  ((dmMd G).den_ne_zero E.st _ _ hdenV0))
                              rcases hKeep5 with ⟨_, hm5⟩; clear hm5Chk
                              obtain ⟨Rv5, hm5V⟩ : ∃ Rv5, (cell (t := i32) (c + 24#64) 0#32 ⋆
                                  cell64 (tbl + 40#64) E.ne ⋆ cell64 (tbl + 32#64) E.ep ⋆
                                  cell64 (E.ep + vi * 8#64) (E.eps[vi.toNat]'hviLt) ⋆ Rv5) m5 := by
                                have h1 := univ_array64_cell_at hviLt (Nat.le_of_lt E.hfitEp)
                                  (R := (dmMd G).inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆
                                    cell64 c E.buf ⋆
                                    cell64 (c + 8#64) (BitVec.ofNat 64 E.bs.length) ⋆
                                    cell64 (c + 16#64) (BitVec.ofNat 64 pos5) ⋆
                                    cell (t := i32) (c + 24#64) 0#32 ⋆
                                    cell (t := i32) (c + 28#64) E.pad ⋆ bytes E.buf E.bs ⋆
                                    lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆
                                    array64 E.np E.nps ⋆
                                    univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆ E.R)
                                  (m := m5)
                                  (by dsimp only [PinOneCtx.Ftbl] at hm5; framecalc using hm5)
                                rw [← sfBv64MulEq vi 8 (by decide)
                                  (by have := E.hfitE; omega)] at h1
                                unfold lkSfDecTablesMem at h1; exact ⟨_, by framecalc using h1⟩
                              have hKeep5b : ∃ _ : Unit,
                                  ((dmMd G).inv rt st7 (bagAdd (bagSingle cv)
                                  E.roots) ⋆ E.sfCur pos5 0#32) m5 :=
                                ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                        framecalc using hm5⟩
                              have hKeepV : ∃ _ : Unit, _ := ⟨(), hm5V⟩; clear hm5 hm5V
                              sym => fsteps_nogrp; ftactic =>
                                rintro ⟨_Jv, ⟨⟩⟩ ⟨_, _⟩; rcases hKeepV with ⟨_, hm5V⟩
                                sym => fsteps; ftactic =>
                                  rcases hKeep5b with ⟨_, hm5⟩; clear hm5V
                                  refine sf_wp_call_m hMV.hInc
                                    (lkIncObjSpec_mono (dmMd G)) ?_
                                    (fun _ _ h => h)
                                  refine ⟨rt, st7, bagAdd (bagSingle cv) E.roots, E.sfCur pos5 0#32,
                                    bagAdd_pos_right hvPosR, hm5, fun st8 m8 hp8 hm8 => ?_⟩
                                  clear hm5
                                  obtain ⟨Rv8, hm8V⟩ := tbl_expr_cell_at hviLt E.hfitEp (m := m8)
                                    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm8
                                        framecalc using hm8)
                                  have hKeep8 : ∃ _ : Unit, _ := ⟨(), hm8⟩; clear hm8
                                  sym => fsteps; ftactic =>
                                    rcases hKeep8 with ⟨_, hm8⟩; clear hm8V
                                    refine sf_wp_call_scalar hMV.hListNil ?_
                                    obtain ⟨st9, hp9, hdenAll, hm9⟩ := (dmMd G).scalar_intro
                                      rt st8 (bagAdd (bagSingle (E.eps[vi.toNat]'hviLt))
                                        (bagAdd (bagSingle cv) E.roots)) 1#64 (.nameList [])
                                      (E.sfCur pos5 0#32) m8 LkDecScalarVal.nameListNil hm8
                                    clear hm8
                                    have hp09 : (dmMd G).PreservesRoots E.st st9 E.roots :=
                                      (hp07.trans
                                        (DecodeModel.PreservesRoots.of_add_right hp8)).trans
                                        (DecodeModel.PreservesRoots.of_add_right
                                          (DecodeModel.PreservesRoots.of_add_right hp9))
                                    have hbag3 : bagAdd (bagSingle 1#64) (bagAdd (bagSingle
                                        (E.eps[vi.toNat]'hviLt)) (bagAdd (bagSingle cv) E.roots)) =
                                        bagAdd (bagSingle cv) (bagAdd (bagSingle
                                          (E.eps[vi.toNat]'hviLt)) (bagAdd (bagSingle 1#64)
                                            E.roots)) := by funext q; dsimp only [bagAdd]; omega
                                    rw [hbag3] at hm9
                                    refine sf_wp_call_m hMV.hThmValMk
                                      (lkCtor3ObjSpec_mono (dmMd G) _) ?_ (fun _ _ h => h)
                                    refine ⟨st9, E.roots, .cval cvM,
                                      .expr (E.evs[vi.toNat]'hviSz), .nameList [],
                                      .thmVal ⟨cvM, E.evs[vi.toNat]'hviSz, []⟩, E.sfCur pos5 0#32,
                                      ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                                      hp9.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                                        (bagSingle_pos _))) (hp8.1 _ _ (bagAdd_pos_left
                                          (bagSingle_pos _)) hdenCv),
                                      hp9.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                        (hp8.1 _ _ (bagAdd_pos_right hvPosR)
                                          (hp07.1 _ _ hvPosR hdenV0)), hdenAll, hm9,
                                      fun stO exO mO hpO hmO => by
                                        clear hAfterCi; dsimp only [PinOneCtx.sfCur] at hmO
                                        unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
                                          exact E.fail hpos5 (hp09.trans hpO)
                                            (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                                framecalc),
                                      fun tv st10 m10 htvNe hp10 hdenTv hm10 => ?_⟩
                                    sym => fsteps; ftactic =>
                                      refine sf_wp_call_m hMV.hCinfoThm
                                        (lkCtor1ObjSpec_mono (dmMd G) _) ?_ (fun _ _ h => h)
                                      refine ⟨st10, E.roots, _,
                                        .cinfo (.thmInfo ⟨cvM, E.evs[vi.toNat]'hviSz, []⟩),
                                        E.sfCur pos5 0#32, ⟨_, rfl, rfl⟩, hdenTv, hm10,
                                        fun stO exO mO hpO hmO => by
                                          have hgo := hAfterCi 0#64 pos5 stO exO mO hpos5
                                            ((hp09.trans hp10).trans hpO) hmO
                                            (fun h => absurd rfl h)
                                          clear hAfterCi; sym => fsteps,
                                        fun ci st11 m11 hciNe hp11 hdenCi hm11 => by
                                          have hgo := hAfterCi ci pos5 st11 (bagSingle ci) m11 hpos5
                                            ((hp09.trans hp10).trans hp11) hm11 fun _ =>
                                            ⟨rfl, ⟨cvM.name, .thmInfo ⟨cvM, E.evs[vi.toNat]'hviSz,
                                              []⟩, 0⟩, ?_, rfl, hdenCi, rfl⟩
                                          · clear hAfterCi; sym => fsteps
                                          · rw [dec_pin_finish_cval_prefix hniNat htiNat hniSz htiSz
                                              hu8Eq hu1Eq hlpsDec hu2Eq]
                                            dsimp only [Option.bind]; rw [hu3Eq]
                                            dsimp only [Option.bind]
                                            rw [← hviNat, Array.getElem?_eq_getElem hviSz]; rfl⟩
                        · by_cases hpk5 : pk = 5#32
                          · subst hpk5
                            sym => fsteps; ftactic =>
                              refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
                              refine ⟨E.buf, E.bs, pos4, 0#32, E.pad,
                                (dmMd G).inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl,
                                hpos4, E.hfit,
                                by dsimp only [PinOneCtx.sfCur] at hm7; framecalc using hm7,
                                fun qk pos5 err5 m5 hpos5 hm5 herr5 huq => ?_⟩
                              clear hm7; unfold sfCursorMem at hm5
                              by_cases he5 : err5 ≠ 0#32
                              · clear hAfterCi; sym => fsteps; ftactic =>
                                  refine sf_wp_call_m hMV.hDec
                                    (lkDecObjSpec_mono (dmMd G)) ?_
                                    (fun _ _ h => h)
                                  refine ⟨st7, E.roots, E.sfCur pos5 err5,
                                    by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                       framecalc using hm5,
                                    fun _ stD exD mD hpD hmD => ?_⟩
                                  sym => fsteps; ftactic => exact E.fail hpos5 (hp07.trans hpD) hmD
                              · have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                                obtain ⟨_, huqEq⟩ := huq rfl
                                sym => fsteps; ftactic =>
                                  refine sf_wp_call_m hMV.hQuotValMk
                                    (lkCtor1U32ObjSpec_mono (dmMd G) _) ?_ (fun _ _ h => h)
                                  refine ⟨st7, E.roots, .cval cvM,
                                    .quotVal ⟨cvM, univDecQuotKindClamp qk.toNat⟩,
                                    E.sfCur pos5 0#32, ⟨_, rfl, rfl⟩, hdenCv,
                                    by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                       framecalc using hm5,
                                    fun stO exO mO hpO hmO => by
                                      clear hAfterCi; dsimp only [PinOneCtx.sfCur] at hmO
                                      unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
                                        exact E.fail hpos5 (hp07.trans hpO)
                                          (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                              framecalc),
                                    fun qv st8 m8 hqvNe hp8 hdenQv hm8 => ?_⟩
                                  sym => fsteps; ftactic =>
                                    refine sf_wp_call_m hMV.hCinfoQuot
                                      (lkCtor1ObjSpec_mono (dmMd G) _) ?_ (fun _ _ h => h)
                                    refine ⟨st8, E.roots, _,
                                      .cinfo (.quotInfo ⟨cvM, univDecQuotKindClamp qk.toNat⟩),
                                      E.sfCur pos5 0#32, ⟨_, rfl, rfl⟩, hdenQv, hm8,
                                      fun stO exO mO hpO hmO => by
                                        have hgo := hAfterCi 0#64 pos5 stO exO mO hpos5
                                          ((hp07.trans hp8).trans hpO) hmO (fun h => absurd rfl h)
                                        clear hAfterCi; sym => fsteps,
                                      fun ci st9 m9 hciNe hp9 hdenCi hm9 => by
                                        have hgo := hAfterCi ci pos5 st9 (bagSingle ci) m9 hpos5
                                          ((hp07.trans hp8).trans hp9) hm9 fun _ =>
                                          ⟨rfl, ⟨cvM.name, .quotInfo ⟨cvM, univDecQuotKindClamp
                                            qk.toNat⟩, 5⟩, ?_, rfl, hdenCi, rfl⟩
                                        · clear hAfterCi; sym => fsteps
                                        · rw [dec_pin_finish_cval_prefix hniNat htiNat hniSz htiSz
                                            hu8Eq hu1Eq hlpsDec hu2Eq]
                                          dsimp only [Option.bind]; rw [huqEq]; rfl⟩
                          · clear hAfterCi; sym => fsteps; ftactic =>
                              refine sf_wp_call_m hMV.hDec
                                (lkDecObjSpec_mono (dmMd G)) ?_
                                (fun _ _ h => h)
                              refine ⟨st7, E.roots, E.sfCur pos4 0#32, hm7,
                                fun _ stD exD mD hpD hmD => ?_⟩
                              dsimp only [PinOneCtx.sfCur] at hmD; unfold sfCursorMem at hmD
                              sym => fsteps; ftactic =>
                                exact E.fail hpos4 (hp07.trans hpD)
                                  (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc)

private theorem dec_pin_live_1_wp {G : List RegionEntry → Prop} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec (dmMd G)))
    (hHints : Γ.Has "lk_sf_dec_hints" (univDecHintsSpec (dmMd G)))
    (hMV : PinNoMdSpecs G Γ)
    {rt c tbl out : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx (dmMd G) rt c tbl out m Q) (hlt : E.pos < E.bs.length)
    (hcvOk : pinHasValidCval E.nvs E.ne.toNat (E.bs.drop (E.pos + 1)))
    (hpk : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 1#32) :
    Func.wp Γ lk_sf_dec_pin_one.body (rt, c, tbl, out, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE; have hszE := E.hszE
  rcases hcvOk with ⟨niM, lpsM0, tiM, r1, r2, r3, hd1, hniM, hdlps, hd2, htiM⟩
  have hlen1 := pin_u32_len_ge hd1; have hlen2 := pin_u32_len_ge hd2
  dsimp [lk_sf_dec_pin_one]; unfold Func.wp lk_sf_dec_pin_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, (dmMd G).inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [PinOneCtx.Ftbl]; framecalc using hm0,
    fun pk pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
  obtain ⟨hpos1Eq, hu8Eq⟩ := hu8 rfl
  have hpkEq : pk = 1#32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    rw [← hpk]; exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  subst hpkEq
  have hpos1Ge : pos1 + 4 ≤ E.bs.length := by rw [hpos1Eq]; simp at hlen1; omega
  unfold sfCursorMem at hm1; sym => fsteps; ftactic =>
    refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
    refine ⟨E.buf, E.bs, pos1, 0#32, E.pad,
      (dmMd G).inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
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
        refine sf_wp_call_m hIdx (univDecIdxListSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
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
              (dmMd G).inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos3, E.hfit,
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
              E.hsubN _
                (bagOfNzList_pos_of_getElem hniLt ((dmMd G).den_ne_zero E.st _ _ hdenN0))
            have htyPosR : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
              E.hsubE _
                (bagOfNzList_pos_of_getElem htiLt ((dmMd G).den_ne_zero E.st _ _ hdenE0))
            unfold sfCursorMem at hm4
            obtain ⟨Rchk4, hm4Chk⟩ := E.chk_ne_name_cell (stX := st3)
              (bX := bagAdd (bagSingle lps) E.roots) (posX := pos4) (mX := m4)
              hniLt (by framecalc using hm4)
            have hKeep4 :
              ∃ _ : Unit, ((dmMd G).inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆
                E.sfCur pos4 0#32) m4 :=
              ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc using hm4⟩
            have hKeep4C : ∃ _ : Unit, _ := ⟨(), hm4Chk⟩; clear hm4 hm4Chk
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; rcases hKeep4C with ⟨_, hm4Chk⟩; sym => fsteps; ftactic =>
                rcases hKeep4 with ⟨_, hm4⟩; clear hm4Chk
                refine sf_wp_call_m hMV.hInc
                  (lkIncObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                refine ⟨rt, st3, bagAdd (bagSingle lps) E.roots, E.sfCur pos4 0#32,
                  bagAdd_pos_right hnmPosR, hm4, fun st5 m5 hp5 hm5 => ?_⟩
                clear hm4
                obtain ⟨Rt5, hm5Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m5)
                  (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm5; framecalc using hm5)
                have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5; sym => fsteps; ftactic =>
                  rcases hKeep5 with ⟨_, hm5⟩; clear hm5Ty
                  refine sf_wp_call_m hMV.hInc
                    (lkIncObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                  refine ⟨rt, st5, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                      (bagAdd (bagSingle lps) E.roots), E.sfCur pos4 0#32,
                    bagAdd_pos_right (bagAdd_pos_right htyPosR), hm5, fun st6 m6 hp6 hm6 => ?_⟩
                  clear hm5
                  have hp36 : (dmMd G).PreservesRoots E.st st6 E.roots :=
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
                      refine sf_wp_call_m hMV.hCvalMk (lkCtor3ObjSpec_mono (dmMd G) _) ?_
                        (fun _ _ h => h)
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
                      have hp07 : (dmMd G).PreservesRoots E.st st7 E.roots :=
                        hp36.trans hp7
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jci, ⟨⟩⟩ ⟨hJci, _⟩; dsimp only [Blocks.get] at hJci
                        have hAfterCi (ci : BitVec 64) (posF : Nat) (stF : DecodeSt) (exF : Bag)
                            (mF : Mem 64) (hposF : posF ≤ E.bs.length)
                            (hpF : (dmMd G).PreservesRoots E.st stF E.roots)
                            (hmF : ((dmMd G).inv rt stF (bagAdd exF E.roots) ⋆
                              E.sfCur posF 0#32) mF)
                            (hOk : ci ≠ 0#64 → exF = bagSingle ci ∧
                              ∃ pM : UnivPinSpec, univDecPinOne E.nvs E.evs (E.bs.drop E.pos) =
                                some (pM, E.bs.drop posF) ∧ pM.name = cvM.name ∧
                                (dmMd G).denCinfo stF ci pM.expected ∧ 1 = pM.pinKind) :
                            _Jci (ci, ()) mF := by
                          apply hJci; clear hJci
                          exact pin_store_ci_wp hMV.hInc E hposF hniLt hniSz hdenN0 hnmPosR
                            hpF hmF hOk
                        clear hJci
                        sym => fsteps; ftactic =>
                          refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos4, 0#32, E.pad,
                            (dmMd G).inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl,
                            hpos4,
                            E.hfit, by dsimp only [PinOneCtx.sfCur] at hm7; framecalc using hm7,
                            fun vi32 pos5 err5 m5 hpos5 hm5 herr5 hu3 => ?_⟩
                          clear hm7; apply FC.Head.head_wp_zext rfl (by decide)
                          dsimp only [Arg.val]
                          let vi : BitVec 64 := vi32.setWidth 64
                          have hviNat : vi.toNat = vi32.toNat := bv64_setWidth32_toNat vi32
                          unfold sfCursorMem at hm5
                          obtain ⟨R5, hm5Chk⟩ : ∃ R5, (cell (t := i32) (c + 24#64) err5 ⋆
                              cell64 (tbl + 40#64) E.ne ⋆ R5) m5 := by
                            dsimp only [PinOneCtx.Ftbl] at hm5; unfold lkSfDecTablesMem at hm5
                            exact ⟨_, by framecalc using hm5⟩
                          have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5
                          by_cases hbadV : err5 ≠ 0#32 ∨ E.ne.ule vi = true
                          · clear hAfterCi
                            have hKeep5C : ∃ _ : Unit, _ := ⟨(), hm5Chk⟩; clear hm5Chk
                            sym => fsteps_nogrp; ftactic =>
                              rintro ⟨_Jv, ⟨⟩⟩ ⟨hJv, _⟩; dsimp only [Blocks.get] at hJv
                              have hFailV : _Jv () m5 := by
                                rcases hKeep5 with ⟨_, hm5⟩; clear hKeep5C; apply hJv
                                sym => fsteps; ftactic =>
                                  refine sf_wp_call_m hMV.hDec
                                    (lkDecObjSpec_mono (dmMd G)) ?_
                                    (fun _ _ h => h)
                                  refine ⟨st7, E.roots, E.sfCur pos5 err5,
                                    by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                       framecalc using hm5,
                                    fun _ stD exD mD hpD hmD => ?_⟩
                                  dsimp only [PinOneCtx.sfCur] at hmD; unfold sfCursorMem at hmD
                                  sym => fsteps; ftactic =>
                                    exact E.fail hpos5 (hp07.trans hpD)
                                      (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                          framecalc)
                              clear hJv hKeep5; rcases hKeep5C with ⟨_, hm5Chk⟩
                              by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                              have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                              have h2 : E.ne.ule vi = true := by
                                rcases hbadV with h | h; exact absurd rfl h; exact h
                              sym => fsteps
                          · have ⟨he5n, h2n⟩ := not_or.mp hbadV
                            have he50 : err5 = 0#32 := Classical.not_not.mp he5n; subst he50
                            have h2f := Bool.eq_false_iff.mpr h2n
                            have ⟨_, hu3Eq⟩ := hu3 rfl
                            have hviLt : vi.toNat < E.eps.length := by
                              have := bv64_lt_of_ule_false h2f; omega
                            have hviSz : vi.toNat < E.evs.size := by omega
                            have hdenV0 := E.htdE.2.1 vi.toNat hviSz hviLt
                            have hvPosR : 0 < E.roots (E.eps[vi.toNat]'hviLt) :=
                              E.hsubE _ (bagOfNzList_pos_of_getElem hviLt
                                ((dmMd G).den_ne_zero E.st _ _ hdenV0))
                            have hKeep5C : ∃ _ : Unit, _ := ⟨(), hm5Chk⟩; clear hm5Chk
                            sym => fsteps_nogrp; ftactic =>
                              rintro ⟨_Jv, ⟨⟩⟩ ⟨_, _⟩; rcases hKeep5C with ⟨_, hm5Chk⟩
                              sym => fsteps; ftactic =>
                                rcases hKeep5 with ⟨_, hm5⟩; clear hm5Chk
                                refine sf_wp_call_m hHints (univDecHintsSpec_mono (dmMd G)) ?_
                                  (fun _ _ h => h)
                                refine ⟨E.buf, E.bs, pos5, E.pad, st7,
                                  bagAdd (bagSingle cv) E.roots, E.Ftbl, hpos5, E.hfit,
                                  by unfold sfCursorMem; framecalc using hm5,
                                  fun hints pos6 err6 st8 ex8 m6 hpos6 hp8 hm6 hhOk => ?_⟩
                                clear hm5
                                by_cases hh0 : hints = 0#64
                                · subst hh0; clear hAfterCi; sym => fsteps; ftactic =>
                                    rw [bagAdd_swap2] at hm6
                                    refine sf_wp_call_m hMV.hDec
                                      (lkDecObjSpec_mono (dmMd G))
                                      ?_ (fun _ _ h => h)
                                    refine ⟨st8, bagAdd ex8 E.roots, E.sfCur pos6 err6,
                                      by dsimp only [PinOneCtx.sfCur]; framecalc using hm6,
                                      fun _ stD exD mD hpD hmD => ?_⟩
                                    rw [← bagAdd_assoc] at hmD
                                    sym => fsteps; ftactic =>
                                      exact E.fail hpos6 ((hp07.trans
                                        (DecodeModel.PreservesRoots.of_add_right hp8)).trans
                                        (DecodeModel.PreservesRoots.of_add_right hpD)) hmD
                                · obtain ⟨he60, hex8, hM, hhDec, hdenH⟩ := hhOk hh0
                                  subst he60; subst hex8; sym => fsteps; ftactic =>
                                    refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
                                    refine ⟨E.buf, E.bs, pos6, 0#32, E.pad,
                                      (dmMd G).inv rt st8 (bagAdd (bagSingle hints)
                                        (bagAdd (bagSingle cv) E.roots)) ⋆ E.Ftbl, hpos6, E.hfit,
                                      by framecalc using hm6,
                                      fun saf pos7 err7 m7 hpos7 hm7 herr7 hu8s => ?_⟩
                                    clear hm6; unfold sfCursorMem at hm7
                                    by_cases he7 : err7 ≠ 0#32
                                    · clear hAfterCi; sym => fsteps; ftactic =>
                                        rw [bagAdd_swap2] at hm7
                                        refine sf_wp_call_m hMV.hDec
                                          (lkDecObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                                        refine ⟨st8, bagAdd (bagSingle hints) E.roots,
                                          E.sfCur pos7 err7,
                                          by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                             framecalc using hm7,
                                          fun _ stD1 exD1 mD1 hpD1 hmD1 => ?_⟩
                                        rw [bagAdd_swap2] at hmD1; sym => fsteps; ftactic =>
                                          refine sf_wp_call_m hMV.hDec
                                            (lkDecObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                                          refine ⟨stD1, bagAdd exD1 E.roots, E.sfCur pos7 err7,
                                            hmD1, fun _ stD2 exD2 mD2 hpD2 hmD2 => ?_⟩
                                          rw [← bagAdd_assoc] at hmD2; sym => fsteps; ftactic =>
                                            exact E.fail hpos7 (((hp07.trans
                                              (DecodeModel.PreservesRoots.of_add_right hp8)).trans
                                              (DecodeModel.PreservesRoots.of_add_right hpD1)).trans
                                              (DecodeModel.PreservesRoots.of_add_right hpD2)) hmD2
                                    · have he70 : err7 = 0#32 := Classical.not_not.mp he7
                                      subst he70; obtain ⟨_, hu8sEq⟩ := hu8s rfl
                                      obtain ⟨Rv7, hm7V⟩ : ∃ Rv7,
                                          (cell (t := i32) (c + 24#64) 0#32 ⋆
                                          cell64 (tbl + 32#64) E.ep ⋆
                                          cell64 (E.ep + vi * 8#64) (E.eps[vi.toNat]'hviLt) ⋆
                                          Rv7) m7 := by
                                        have h1 := univ_array64_cell_at hviLt
                                          (Nat.le_of_lt E.hfitEp)
                                          (R := (dmMd G).inv rt st8 (bagAdd (bagSingle hints)
                                              (bagAdd (bagSingle cv) E.roots)) ⋆ cell64 c E.buf ⋆
                                            cell64 (c + 8#64) (BitVec.ofNat 64 E.bs.length) ⋆
                                            cell64 (c + 16#64) (BitVec.ofNat 64 pos7) ⋆
                                            cell (t := i32) (c + 24#64) 0#32 ⋆
                                            cell (t := i32) (c + 28#64) E.pad ⋆ bytes E.buf E.bs ⋆
                                            lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆
                                            array64 E.np E.nps ⋆
                                            univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆
                                            E.R) (m := m7)
                                          (by dsimp only [PinOneCtx.Ftbl] at hm7
                                              framecalc using hm7)
                                        rw [← sfBv64MulEq vi 8 (by decide)
                                          (by have := E.hfitE; omega)] at h1
                                        unfold lkSfDecTablesMem at h1
                                        exact ⟨_, by framecalc using h1⟩
                                      have hKeep7 :
                                        ∃ _ : Unit, ((dmMd G).inv rt st8 (bagAdd
                                          (bagSingle hints) (bagAdd (bagSingle cv) E.roots)) ⋆
                                          E.sfCur pos7 0#32) m7 :=
                                        ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                                framecalc using hm7⟩
                                      clear hm7; sym => fsteps; ftactic =>
                                        rcases hKeep7 with ⟨_, hm7⟩; clear hm7V
                                        refine sf_wp_call_m hMV.hInc
                                          (lkIncObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                                        refine ⟨rt, st8, bagAdd (bagSingle hints)
                                            (bagAdd (bagSingle cv) E.roots), E.sfCur pos7 0#32,
                                          bagAdd_pos_right (bagAdd_pos_right hvPosR), hm7,
                                          fun st9 m9 hp9 hm9 => ?_⟩
                                        clear hm7
                                        obtain ⟨Rv9, hm9V⟩ := tbl_expr_cell_at hviLt E.hfitEp
                                          (m := m9) (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl]
                                                        at hm9; framecalc using hm9)
                                        have hKeep9 : ∃ _ : Unit, _ := ⟨(), hm9⟩; clear hm9
                                        sym => fsteps; ftactic =>
                                          rcases hKeep9 with ⟨_, hm9⟩; clear hm9V
                                          refine sf_wp_call_scalar hMV.hListNil ?_
                                          obtain ⟨st10, hp10, hdenAll, hm10⟩ :=
                                            (dmMd G).scalar_intro rt st9
                                            (bagAdd (bagSingle (E.eps[vi.toNat]'hviLt))
                                              (bagAdd (bagSingle hints)
                                                (bagAdd (bagSingle cv) E.roots)))
                                            1#64 (.nameList []) (E.sfCur pos7 0#32) m9
                                            LkDecScalarVal.nameListNil hm9
                                          clear hm9
                                          have hp010 :
                                              (dmMd G).PreservesRoots E.st st10 E.roots :=
                                            ((hp07.trans (DecodeModel.PreservesRoots.of_add_right
                                              hp8)).trans (DecodeModel.PreservesRoots.of_add_right
                                                (DecodeModel.PreservesRoots.of_add_right
                                                  hp9))).trans
                                              (DecodeModel.PreservesRoots.of_add_right
                                                (DecodeModel.PreservesRoots.of_add_right
                                                  (DecodeModel.PreservesRoots.of_add_right hp10)))
                                          have hbag4 : bagAdd (bagSingle 1#64) (bagAdd (bagSingle
                                              (E.eps[vi.toNat]'hviLt)) (bagAdd (bagSingle hints)
                                                (bagAdd (bagSingle cv) E.roots))) =
                                              bagAdd (bagSingle cv) (bagAdd (bagSingle
                                                (E.eps[vi.toNat]'hviLt)) (bagAdd (bagSingle hints)
                                                  (bagAdd (bagSingle 1#64) E.roots))) := by
                                            funext q; dsimp only [bagAdd]; omega
                                          rw [hbag4] at hm10
                                          refine sf_wp_call_m hMV.hDefnValMk
                                            (lkDefnValMkObjSpec_mono (dmMd G)) ?_
                                            (fun _ _ h => h)
                                          refine ⟨st10, E.roots, cvM, E.evs[vi.toNat]'hviSz, hM, [],
                                            E.sfCur pos7 0#32,
                                            hp10.1 _ _ (bagAdd_pos_right (bagAdd_pos_right
                                              (bagAdd_pos_left (bagSingle_pos _))))
                                              (hp9.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                                                (bagSingle_pos _)))
                                                (hp8.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                                  hdenCv)),
                                            hp10.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                              (hp9.1 _ _
                                                (bagAdd_pos_right (bagAdd_pos_right hvPosR))
                                                (hp8.1 _ _ (bagAdd_pos_right hvPosR)
                                                  (hp07.1 _ _ hvPosR hdenV0))),
                                            hp10.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                                              (bagSingle_pos _)))
                                              (hp9.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenH),
                                            hdenAll, hm10,
                                            fun stO exO mO hpO hmO => by
                                              clear hAfterCi; dsimp only [PinOneCtx.sfCur] at hmO
                                              unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
                                                exact E.fail hpos7 (hp010.trans hpO)
                                                  (by dsimp only [PinOneCtx.sfCur]
                                                      unfold sfCursorMem; framecalc),
                                            fun dv st11 m11 hdvNe hp11 hdenDv hm11 => ?_⟩
                                          sym => fsteps; ftactic =>
                                            refine sf_wp_call_m hMV.hCinfoDefn
                                              (lkCtor1ObjSpec_mono (dmMd G) _) ?_
                                              (fun _ _ h => h)
                                            refine ⟨st11, E.roots, _,
                                              .cinfo (.defnInfo ⟨cvM, E.evs[vi.toNat]'hviSz, hM,
                                                univDecSafetyClamp saf.toNat, []⟩),
                                              E.sfCur pos7 0#32, ⟨_, rfl, rfl⟩, hdenDv, hm11,
                                              fun stO exO mO hpO hmO => by
                                                have hgo := hAfterCi 0#64 pos7 stO exO mO hpos7
                                                  ((hp010.trans hp11).trans hpO) hmO
                                                  (fun h => absurd rfl h)
                                                clear hAfterCi; sym => fsteps,
                                              fun ci st12 m12 hciNe hp12 hdenCi hm12 => by
                                                have hgo := hAfterCi ci pos7 st12 (bagSingle ci) m12
                                                  hpos7 ((hp010.trans hp11).trans hp12) hm12
                                                  fun _ =>
                                                  ⟨rfl, ⟨cvM.name, .defnInfo ⟨cvM,
                                                    E.evs[vi.toNat]'hviSz, hM,
                                                    univDecSafetyClamp saf.toNat, []⟩, 1⟩,
                                                    ?_, rfl, hdenCi, rfl⟩
                                                · clear hAfterCi; sym => fsteps
                                                · rw [dec_pin_finish_cval_prefix hniNat htiNat hniSz
                                                    htiSz hu8Eq hu1Eq hlpsDec hu2Eq]
                                                  dsimp only [Option.bind]; rw [hu3Eq]
                                                  dsimp only [Option.bind]
                                                  rw [← hviNat, Array.getElem?_eq_getElem hviSz]
                                                  dsimp only [Option.bind]; rw [hhDec]
                                                  dsimp only [Option.bind]; rw [hu8sEq]; rfl⟩

private theorem dec_pin_live_2_wp {G : List RegionEntry → Prop} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec (dmMd G)))
    (hMV : PinNoMdSpecs G Γ)
    {rt c tbl out : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx (dmMd G) rt c tbl out m Q) (hlt : E.pos < E.bs.length)
    (hcvOk : pinHasValidCval E.nvs E.ne.toNat (E.bs.drop (E.pos + 1)))
    (hpk : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 2#32) :
    Func.wp Γ lk_sf_dec_pin_one.body (rt, c, tbl, out, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE; have hszE := E.hszE
  rcases hcvOk with ⟨niM, lpsM0, tiM, r1, r2, r3, hd1, hniM, hdlps, hd2, htiM⟩
  have hlen1 := pin_u32_len_ge hd1; have hlen2 := pin_u32_len_ge hd2
  dsimp [lk_sf_dec_pin_one]; unfold Func.wp lk_sf_dec_pin_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, (dmMd G).inv rt E.st E.roots ⋆ E.Ftbl,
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
    refine ⟨E.buf, E.bs, pos1, 0#32, E.pad,
      (dmMd G).inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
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
        refine sf_wp_call_m hIdx (univDecIdxListSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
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
              (dmMd G).inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos3, E.hfit,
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
              E.hsubN _
                (bagOfNzList_pos_of_getElem hniLt ((dmMd G).den_ne_zero E.st _ _ hdenN0))
            have htyPosR : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
              E.hsubE _
                (bagOfNzList_pos_of_getElem htiLt ((dmMd G).den_ne_zero E.st _ _ hdenE0))
            unfold sfCursorMem at hm4
            obtain ⟨Rchk4, hm4Chk⟩ := E.chk_ne_name_cell (stX := st3)
              (bX := bagAdd (bagSingle lps) E.roots) (posX := pos4) (mX := m4)
              hniLt (by framecalc using hm4)
            have hKeep4 :
              ∃ _ : Unit, ((dmMd G).inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆
                E.sfCur pos4 0#32) m4 :=
              ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc using hm4⟩
            have hKeep4C : ∃ _ : Unit, _ := ⟨(), hm4Chk⟩; clear hm4 hm4Chk
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; rcases hKeep4C with ⟨_, hm4Chk⟩; sym => fsteps; ftactic =>
                rcases hKeep4 with ⟨_, hm4⟩; clear hm4Chk
                refine sf_wp_call_m hMV.hInc
                  (lkIncObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                refine ⟨rt, st3, bagAdd (bagSingle lps) E.roots, E.sfCur pos4 0#32,
                  bagAdd_pos_right hnmPosR, hm4, fun st5 m5 hp5 hm5 => ?_⟩
                clear hm4
                obtain ⟨Rt5, hm5Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m5)
                  (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm5; framecalc using hm5)
                have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5; sym => fsteps; ftactic =>
                  rcases hKeep5 with ⟨_, hm5⟩; clear hm5Ty
                  refine sf_wp_call_m hMV.hInc
                    (lkIncObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                  refine ⟨rt, st5, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                      (bagAdd (bagSingle lps) E.roots), E.sfCur pos4 0#32,
                    bagAdd_pos_right (bagAdd_pos_right htyPosR), hm5, fun st6 m6 hp6 hm6 => ?_⟩
                  clear hm5
                  have hp36 : (dmMd G).PreservesRoots E.st st6 E.roots :=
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
                      refine sf_wp_call_m hMV.hCvalMk (lkCtor3ObjSpec_mono (dmMd G) _) ?_
                        (fun _ _ h => h)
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
                      have hp07 : (dmMd G).PreservesRoots E.st st7 E.roots :=
                        hp36.trans hp7
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jci, ⟨⟩⟩ ⟨hJci, _⟩; dsimp only [Blocks.get] at hJci
                        have hAfterCi (ci : BitVec 64) (posF : Nat) (stF : DecodeSt) (exF : Bag)
                            (mF : Mem 64) (hposF : posF ≤ E.bs.length)
                            (hpF : (dmMd G).PreservesRoots E.st stF E.roots)
                            (hmF : ((dmMd G).inv rt stF (bagAdd exF E.roots) ⋆
                              E.sfCur posF 0#32) mF)
                            (hOk : ci ≠ 0#64 → exF = bagSingle ci ∧
                              ∃ pM : UnivPinSpec, univDecPinOne E.nvs E.evs (E.bs.drop E.pos) =
                                some (pM, E.bs.drop posF) ∧ pM.name = cvM.name ∧
                                (dmMd G).denCinfo stF ci pM.expected ∧ 2 = pM.pinKind) :
                            _Jci (ci, ()) mF := by
                          apply hJci; clear hJci
                          exact pin_store_ci_wp hMV.hInc E hposF hniLt hniSz hdenN0 hnmPosR
                            hpF hmF hOk
                        clear hJci
                        sym => fsteps; ftactic =>
                          refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos4, 0#32, E.pad,
                            (dmMd G).inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl,
                            hpos4,
                            E.hfit, by dsimp only [PinOneCtx.sfCur] at hm7; framecalc using hm7,
                            fun npV pos5 err5 m5 hpos5 hm5 herr5 hu64a => ?_⟩
                          clear hm7
                          refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos5, err5, E.pad,
                            (dmMd G).inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl,
                            hpos5,
                            E.hfit, hm5, fun nidxV pos6 err6 m6 hpos6 hm6 herr6 hu64b => ?_⟩
                          clear hm5
                          obtain ⟨Rnp6, hm6Np⟩ : ∃ Rnp6, (cell64 tbl E.np ⋆
                              cell64 (tbl + 8#64) E.nn ⋆ Rnp6) m6 := by
                            dsimp only [PinOneCtx.Ftbl] at hm6; unfold lkSfDecTablesMem at hm6
                            exact ⟨_, by framecalc using hm6⟩
                          have hKeep6 : ∃ _ : Unit, _ := ⟨(), hm6⟩; clear hm6
                          sym => fsteps; ftactic =>
                            rcases hKeep6 with ⟨_, hm6⟩; clear hm6Np
                            refine sf_wp_call_m hIdx (univDecIdxListSpec_mono (dmMd G)) ?_
                              (fun _ _ h => h)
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
                                refine sf_wp_call_m hMV.hDec
                                  (lkDecObjSpec_mono (dmMd G)) ?_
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
                              have hp08 : (dmMd G).PreservesRoots E.st st8 E.roots :=
                                hp07.trans (DecodeModel.PreservesRoots.of_add_right hp8)
                              obtain ⟨Rnp7, hm7Np⟩ : ∃ Rnp7, (cell64 tbl E.np ⋆
                                  cell64 (tbl + 8#64) E.nn ⋆ Rnp7) m7 := by
                                unfold lkSfDecTablesMem at hm7; exact ⟨_, by framecalc using hm7⟩
                              have hKeep7 : ∃ _ : Unit, _ := ⟨(), hm7⟩; clear hm7
                              sym => fsteps; ftactic =>
                                rcases hKeep7 with ⟨_, hm7⟩; clear hm7Np
                                refine sf_wp_call_m hIdx (univDecIdxListSpec_mono (dmMd G)) ?_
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
                                    refine sf_wp_call_m hMV.hDec
                                      (lkDecObjSpec_mono (dmMd G))
                                      ?_ (fun _ _ h => h)
                                    refine ⟨st9, bagAdd (bagSingle allO) (bagAdd ex9 E.roots),
                                      E.sfCur pos8 err8,
                                      by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl]
                                         framecalc using hm8,
                                      fun _ stD1 exD1 mD1 hpD1 hmD1 => ?_⟩
                                    rw [bag_swap_head2] at hmD1; sym => fsteps; ftactic =>
                                      refine sf_wp_call_m hMV.hDec
                                        (lkDecObjSpec_mono (dmMd G))
                                        ?_ (fun _ _ h => h)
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
                                  have hp09 : (dmMd G).PreservesRoots E.st st9 E.roots :=
                                    hp08.trans (DecodeModel.PreservesRoots.of_add_right
                                      (DecodeModel.PreservesRoots.of_add_right hp9))
                                  let r9 := bagAdd (bagSingle ctsO) (bagAdd (bagSingle allO)
                                    (bagAdd (bagSingle cv) E.roots))
                                  sym => fsteps; ftactic =>
                                    refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                                    refine ⟨E.buf, E.bs, pos8, 0#32, E.pad,
                                      (dmMd G).inv rt st9 r9 ⋆ E.Ftbl, hpos8, E.hfit,
                                      by dsimp only [r9, PinOneCtx.Ftbl]; framecalc using hm8,
                                      fun nnV pos9 err9 m9 hpos9 hm9 herr9 hu64c => ?_⟩
                                    clear hm8
                                    refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
                                    refine ⟨E.buf, E.bs, pos9, err9, E.pad,
                                      (dmMd G).inv rt st9 r9 ⋆ E.Ftbl, hpos9, E.hfit, hm9,
                                      fun fl pos10 err10 m10 hpos10 hm10 herr10 hufl => ?_⟩
                                    clear hm9; unfold sfCursorMem at hm10
                                    by_cases he10 : err10 ≠ 0#32
                                    · clear hAfterCi; sym => fsteps; ftactic =>
                                        have hsw : r9 = bagAdd (bagSingle cv) (bagAdd
                                            (bagSingle allO)
                                            (bagAdd (bagSingle ctsO) E.roots)) := by
                                          funext q; dsimp only [r9, bagAdd]; omega
                                        rw [hsw] at hm10
                                        refine pin_dec3_cps hMV.hDec (st := st9) (roots := E.roots)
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
                                        let prR :=
                                          @DecodeModel.PreservesRoots.of_add_right (dmMd G)
                                        have hp9C : (dmMd G).PreservesRoots st9 stC r9 :=
                                          (hpA.trans (prR (prR hpB))).trans
                                            (prR (prR (prR (prR hpC))))
                                        have hp0C : (dmMd G).PreservesRoots E.st stC E.roots :=
                                          hp09.trans (prR (prR (prR hp9C)))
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
                                              refine pin_opt_dec1_wp hMV.hDec hmC
                                                fun _ _ _ hp1 hm1 => ?_
                                              rw [bag_swap_head2] at hm1
                                              refine pin_opt_dec1_wp hMV.hDec hm1
                                                fun _ _ _ hp2 hm2 => ?_
                                              rw [bag_swap_head2] at hm2
                                              refine pin_opt_dec1_wp hMV.hDec hm2
                                                fun _ ex3' _ hp3' hm3' => ?_
                                              have hsw : bagAdd ex3' r9 = bagAdd (bagSingle cv)
                                                  (bagAdd (bagSingle allO) (bagAdd (bagSingle ctsO)
                                                    (bagAdd ex3' E.roots))) := by
                                                funext q; dsimp only [r9, bagAdd]; omega
                                              rw [hsw] at hm3'
                                              refine pin_dec3_cps hMV.hDec hm3'
                                                fun _ _ _ hpF hmF => ?_
                                              rw [← bagAdd_assoc] at hmF
                                              dsimp only [PinOneCtx.sfCur] at hmF
                                              unfold sfCursorMem at hmF; sym => fsteps; ftactic =>
                                                exact E.fail hpos10
                                                  ((((hp0C.trans
                                                    (prR (prR (prR (prR (prR hp1)))))).trans
                                                    (prR (prR (prR (prR hp2))))).trans
                                                    (prR (prR (prR hp3')))).trans (prR hpF))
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
                                              refine pin_2_finish_live_wp hMV E hpos10 hp0C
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

private theorem dec_pin_live_3_wp {G : List RegionEntry → Prop} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec (dmMd G)))
    (hMV : PinNoMdSpecs G Γ)
    {rt c tbl out : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx (dmMd G) rt c tbl out m Q) (hlt : E.pos < E.bs.length)
    (hcvOk : pinHasValidCval E.nvs E.ne.toNat (E.bs.drop (E.pos + 1)))
    (hpk : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 3#32) :
    Func.wp Γ lk_sf_dec_pin_one.body (rt, c, tbl, out, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE; have hszE := E.hszE
  rcases hcvOk with ⟨niM, lpsM0, tiM, r1, r2, r3, hd1, hniM, hdlps, hd2, htiM⟩
  have hlen1 := pin_u32_len_ge hd1; have hlen2 := pin_u32_len_ge hd2
  dsimp [lk_sf_dec_pin_one]; unfold Func.wp lk_sf_dec_pin_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, (dmMd G).inv rt E.st E.roots ⋆ E.Ftbl,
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
    refine ⟨E.buf, E.bs, pos1, 0#32, E.pad,
      (dmMd G).inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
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
        refine sf_wp_call_m hIdx (univDecIdxListSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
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
              (dmMd G).inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos3, E.hfit,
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
              E.hsubN _
                (bagOfNzList_pos_of_getElem hniLt ((dmMd G).den_ne_zero E.st _ _ hdenN0))
            have htyPosR : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
              E.hsubE _
                (bagOfNzList_pos_of_getElem htiLt ((dmMd G).den_ne_zero E.st _ _ hdenE0))
            unfold sfCursorMem at hm4
            obtain ⟨Rchk4, hm4Chk⟩ := E.chk_ne_name_cell (stX := st3)
              (bX := bagAdd (bagSingle lps) E.roots) (posX := pos4) (mX := m4)
              hniLt (by framecalc using hm4)
            have hKeep4 :
              ∃ _ : Unit, ((dmMd G).inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆
                E.sfCur pos4 0#32) m4 :=
              ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc using hm4⟩
            have hKeep4C : ∃ _ : Unit, _ := ⟨(), hm4Chk⟩; clear hm4 hm4Chk
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; rcases hKeep4C with ⟨_, hm4Chk⟩; sym => fsteps; ftactic =>
                rcases hKeep4 with ⟨_, hm4⟩; clear hm4Chk
                refine sf_wp_call_m hMV.hInc
                  (lkIncObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                refine ⟨rt, st3, bagAdd (bagSingle lps) E.roots, E.sfCur pos4 0#32,
                  bagAdd_pos_right hnmPosR, hm4, fun st5 m5 hp5 hm5 => ?_⟩
                clear hm4
                obtain ⟨Rt5, hm5Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m5)
                  (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm5; framecalc using hm5)
                have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5; sym => fsteps; ftactic =>
                  rcases hKeep5 with ⟨_, hm5⟩; clear hm5Ty
                  refine sf_wp_call_m hMV.hInc
                    (lkIncObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                  refine ⟨rt, st5, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                      (bagAdd (bagSingle lps) E.roots), E.sfCur pos4 0#32,
                    bagAdd_pos_right (bagAdd_pos_right htyPosR), hm5, fun st6 m6 hp6 hm6 => ?_⟩
                  clear hm5
                  have hp36 : (dmMd G).PreservesRoots E.st st6 E.roots :=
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
                      refine sf_wp_call_m hMV.hCvalMk (lkCtor3ObjSpec_mono (dmMd G) _) ?_
                        (fun _ _ h => h)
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
                      have hp07 : (dmMd G).PreservesRoots E.st st7 E.roots :=
                        hp36.trans hp7
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jci, ⟨⟩⟩ ⟨hJci, _⟩; dsimp only [Blocks.get] at hJci
                        have hAfterCi (ci : BitVec 64) (posF : Nat) (stF : DecodeSt) (exF : Bag)
                            (mF : Mem 64) (hposF : posF ≤ E.bs.length)
                            (hpF : (dmMd G).PreservesRoots E.st stF E.roots)
                            (hmF : ((dmMd G).inv rt stF (bagAdd exF E.roots) ⋆
                              E.sfCur posF 0#32) mF)
                            (hOk : ci ≠ 0#64 → exF = bagSingle ci ∧
                              ∃ pM : UnivPinSpec, univDecPinOne E.nvs E.evs (E.bs.drop E.pos) =
                                some (pM, E.bs.drop posF) ∧ pM.name = cvM.name ∧
                                (dmMd G).denCinfo stF ci pM.expected ∧ 3 = pM.pinKind) :
                            _Jci (ci, ()) mF := by
                          apply hJci; clear hJci
                          exact pin_store_ci_wp hMV.hInc E hposF hniLt hniSz hdenN0 hnmPosR
                            hpF hmF hOk
                        clear hJci
                        sym => fsteps; ftactic =>
                          let r7 := bagAdd (bagSingle cv) E.roots
                          refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos4, 0#32, E.pad,
                            (dmMd G).inv rt st7 r7 ⋆ E.Ftbl,
                            hpos4, E.hfit, by dsimp only [r7, PinOneCtx.sfCur] at hm7 ⊢
                                              framecalc using hm7,
                            fun ind32 pos5 err5 m5 hpos5 hm5 herr5 hu3 => ?_⟩
                          clear hm7; apply FC.Head.head_wp_zext rfl (by decide)
                          dsimp only [Arg.val]
                          refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos5, err5, E.pad,
                            (dmMd G).inv rt st7 r7 ⋆ E.Ftbl,
                            hpos5, E.hfit, hm5, fun cidxV pos6 err6 m6 hpos6 hm6 herr6 hu64a => ?_⟩
                          clear hm5
                          refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos6, err6, E.pad,
                            (dmMd G).inv rt st7 r7 ⋆ E.Ftbl,
                            hpos6, E.hfit, hm6, fun npV pos7 err7 m7 hpos7 hm7 herr7 hu64b => ?_⟩
                          clear hm6
                          refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos7, err7, E.pad,
                            (dmMd G).inv rt st7 r7 ⋆ E.Ftbl,
                            hpos7, E.hfit, hm7, fun nfV pos8 err8 m8 hpos8 hm8 herr8 hu64c => ?_⟩
                          clear hm7
                          refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos8, err8, E.pad,
                            (dmMd G).inv rt st7 r7 ⋆ E.Ftbl,
                            hpos8, E.hfit, hm8, fun iu pos9 err9 m9 hpos9 hm9 herr9 hui => ?_⟩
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
                                  refine sf_wp_call_m hMV.hDec
                                    (lkDecObjSpec_mono (dmMd G)) ?_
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
                                ((dmMd G).den_ne_zero E.st _ _ hdenInd0))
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
                                have hp7C : (dmMd G).PreservesRoots st7 stC r7 :=
                                  (hpA.trans (DecodeModel.PreservesRoots.of_add_right
                                    (DecodeModel.PreservesRoots.of_add_right hpB))).trans
                                    (DecodeModel.PreservesRoots.of_add_right
                                      (DecodeModel.PreservesRoots.of_add_right
                                        (DecodeModel.PreservesRoots.of_add_right
                                          (DecodeModel.PreservesRoots.of_add_right hpC))))
                                have hp0C : (dmMd G).PreservesRoots E.st stC E.roots :=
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
                                      refine pin_opt_dec1_wp hMV.hDec hmC
                                        fun st1 ex1 m1 hp1 hm1 => ?_
                                      rw [bag_swap_head2] at hm1
                                      refine pin_opt_dec1_wp hMV.hDec hm1
                                        fun st2 ex2 m2 hp2 hm2 => ?_
                                      rw [bag_swap_head2] at hm2
                                      refine pin_opt_dec1_wp hMV.hDec hm2
                                        fun st3' ex3' m3' hp3' hm3' => ?_
                                      have hsw : bagAdd ex3' r7 = bagAdd (bagSingle cv)
                                          (bagAdd ex3' E.roots) := by
                                        funext q; dsimp only [r7, bagAdd]; omega
                                      rw [hsw] at hm3'
                                      refine sf_wp_call_m hMV.hDec
                                        (lkDecObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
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
                                      refine sf_wp_call_m hMV.hInc
                                        (lkIncObjSpec_mono (dmMd G)) ?_ (fun _ _ h => h)
                                      refine ⟨rt, stC, rC, E.sfCur pos9 0#32,
                                        by dsimp only [rC, r7]
                                           exact bagAdd_pos_right (bagAdd_pos_right
                                             (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
                                               (bagAdd_pos_right (bagAdd_pos_right hindPosR)))))),
                                        hmC, fun stD mD hpD hmD => ?_⟩
                                      clear hmC
                                      have hp0D : (dmMd G).PreservesRoots E.st stD E.roots :=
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
                                        refine pin_3_finish_live_wp hMV E hpos9 hp0D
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


end

public section

/-- **Master Zero-Mock Real-C0 `lk_sf_dec_pin_one` WP on `(lkDecodeModelV2NoMdGeom G)`:**
discharges `univDecPinOneSpec (lkDecodeModelV2NoMdGeom G)` directly on compiled
`lk_sf_dec_pin_one.body`
from `PinNoMdSpecs G Γ` (ZERO mocks, ZERO uninhabited specs, plugs directly into
`UnivDecodeHelpersWp8.lk_sf_dec_mode_v_spec_univ_wp` and
`UnivV2LoopAlignDecodeWpMv.lk_sf_decode_mode_v_blob_no13_wp`)! -/
theorem lk_sf_dec_pin_one_v2NoMd_wp {G : List RegionEntry → Prop} (Γ : Env)
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec (lkDecodeModelV2NoMdGeom G)))
    (hHints : Γ.Has "lk_sf_dec_hints" (univDecHintsSpec (lkDecodeModelV2NoMdGeom G)))
    (hB : DecodeBaseSpecs (lkDecodeModelV2NoMdGeom G) Γ)
    (hQuotValMk :
      Γ.Has "lk_quot_val_mk" (lkCtor1U32ObjSpec (lkDecodeModelV2NoMdGeom G) fun a qk out =>
      ∃ cv, a = .cval cv ∧ out = .quotVal ⟨cv, univDecQuotKindClamp qk.toNat⟩))
    (hInductValMk : Γ.Has "lk_induct_val_mk" (lkInductValMkLiveNoMdSpec G))
    (hInductValFinish : Γ.Has "lk_induct_val_finish" (lkInductValFinishLiveNoMdSpec G))
    (hCtorValMk : Γ.Has "lk_ctor_val_mk" (lkCtorValMkLiveNoMdSpec G))
    (hCtorValSetUnsafe : Γ.Has "lk_ctor_val_set_unsafe" (lkCtorValSetUnsafeLiveNoMdSpec G))
    (hCinfoDefn : Γ.Has "lk_cinfo_mk_defn" (lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G) fun a out =>
      ∃ v, a = .defnVal v ∧ out = .cinfo (.defnInfo v)))
    (hCinfoThm : Γ.Has "lk_cinfo_mk_thm" (lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G) fun a out =>
      ∃ v, a = .thmVal v ∧ out = .cinfo (.thmInfo v)))
    (hCinfoQuot : Γ.Has "lk_cinfo_mk_quot" (lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G) fun a out =>
      ∃ v, a = .quotVal v ∧ out = .cinfo (.quotInfo v)))
    (hCinfoInduct :
      Γ.Has "lk_cinfo_mk_induct" (lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G) fun a out =>
      ∃ v, a = .inductVal v ∧ out = .cinfo (.inductInfo v)))
    (hCinfoCtor : Γ.Has "lk_cinfo_mk_ctor" (lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G) fun a out =>
      ∃ v, a = .ctorVal v ∧ out = .cinfo (.ctorInfo v))) :
    ∀ xs m Q X, univDecPinOneSpec (lkDecodeModelV2NoMdGeom G) xs m Q X →
      Func.wp Γ lk_sf_dec_pin_one.body xs m Q X := by
  let hMV : PinNoMdSpecs G Γ :=
    { toDecodeBaseSpecs := hB, hQuotValMk := hQuotValMk, hInductValMk := hInductValMk
    , hInductValFinish := hInductValFinish, hCtorValMk := hCtorValMk
    , hCtorValSetUnsafe := hCtorValSetUnsafe, hCinfoDefn := hCinfoDefn
    , hCinfoThm := hCinfoThm, hCinfoQuot := hCinfoQuot, hCinfoInduct := hCinfoInduct
    , hCinfoCtor := hCinfoCtor }
  rintro ⟨rt, c, tbl, out, ⟨⟩⟩ m Q X
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, oNm, oCi, oResv, oPk, oPad,
     roots, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩
  let E : PinOneCtx (lkDecodeModelV2NoMdGeom G) rt c tbl out m Q :=
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, oNm, oCi, oResv, oPk, oPad,
     roots, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩
  by_cases hlt : pos < bs.length
  · by_cases hcv : pinHasValidCval nvs ne.toNat (bs.drop (pos + 1))
    · let t := (bs[pos]'hlt).toBitVec.setWidth 32
      by_cases ht1 : t = 1#32
      · exact dec_pin_live_1_wp hU8 hU32 hIdx hHints hMV E hlt hcv ht1
      · by_cases ht2 : t = 2#32
        · exact dec_pin_live_2_wp hU8 hU32 hU64 hIdx hMV E hlt hcv ht2
        · by_cases ht3 : t = 3#32
          · exact dec_pin_live_3_wp hU8 hU32 hU64 hIdx hMV E hlt hcv ht3
          · exact dec_pin_live_0_5_inv_wp hU8 hU32 hIdx hMV E hlt hcv ⟨ht1, ht2, ht3⟩
    · exact dec_pin_one_bad_cval_wp hU8 hU32 hIdx hMV.toDecodeBaseSpecs E hlt hcv
  · exact dec_pin_one_eof_wp hU8 E (Nat.le_of_not_lt hlt)

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lk_sf_dec_pin_one_v2NoMd_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpPin
