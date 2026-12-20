/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBaseWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total Memory-Safe Termination of Mode-V & NativeBin Proof-Gate Expression Builders
(`SingleFile/UnivSafeAddIndGlueBuilders`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 Bridge 2
helper module proving total memory-safe termination (`LkDecodePreservesReach`, zero heap leaks on
every OOM branch!) of all 5 Mode-V / NativeBin expected-type expression builders:
1. `lkSfMkCsApp3Spec_total_safe` (`lk_sf_mk_cs_app3`)
2. `lkSfMkExpectedCsTypeSpec_total_safe` (`lk_sf_mk_expected_cs_type`)
3. `lkSfNbMkAppBorrowedNatSpec_total_safe` (`lk_sf_nb_mk_app_borrowed_nat`)
4. `lkSfNbMkU64ExprSpec_total_safe` (`lk_sf_nb_mk_u64_expr`)
5. `lkSfNbMkExpectedTypeSpec_total_safe` (`lk_sf_nb_mk_expected_type`)
plus shared proof-gate utilities (`lkDecodeInv_add_scalar1`, `sfPropOomToWctx_from_zero`,
`dec_scalar1_step`, `dec_opt_reach_step`). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBuilders

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineProofs TypeChecker.EngineWpState
open Kernel Wp Wp2 NativeBinCb NativeBinWpCore
open FullWpBadHdr FullWpCanon FullWpL1Env FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivSafeAddIndGlueBase UnivSafeAddIndGlueBaseWp
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeAddIndGlueBuilders leaked arch imports: {arch.toList}"

private theorem array64_get_cell_pg :
    ∀ {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
      {i : Nat} (hi : i < xs.length),
      (array64 base xs ⋆ R) m →
      ∃ Ri, (cell64 (base + BitVec.ofNat 64 i * 8#64) (xs[i]'hi) ⋆ Ri) m
  | _, [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | base, x :: xs, R, m, 0, _, hm => by
    simp only [array64] at hm
    exact ⟨array64 (base + 8#64) xs ⋆ R,
      by simpa using (by fperm hm : (cell64 base x ⋆ (array64 (base + 8#64) xs ⋆ R)) m)⟩
  | base, x :: xs, R, m, j + 1, hi, hm => by
    simp only [array64] at hm
    obtain ⟨Rj, hRj⟩ := array64_get_cell_pg (base := base + 8#64) (xs := xs)
      (R := cell64 base x ⋆ R) (i := j) (by simp at hi; omega) (by fperm hm)
    have hoff : base + 8#64 + BitVec.ofNat 64 j * 8#64 =
        base + BitVec.ofNat 64 (j + 1) * 8#64 := by
      rw [BitVec.add_assoc]; congr 1
      rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.one_mul, BitVec.add_comm]
    exact ⟨Rj, by simpa only [hoff, List.getElem_cons_succ] using hRj⟩

public section

/-! ## 1. Shared Proof-Gate Root & `sfPropOomToWctx` Helpers -/

theorem liveExprIn_ne_zero_pg {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact hc.1
  | fvar _ | mvar _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hc.1
  | sort _ => rcases he with ⟨_, hc, _, _⟩; exact hc.1
  | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact hc.1
  | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact hc.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _, _, _⟩; exact hc.1
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩; exact hc.1

theorem liveNatIn_ne_zero_pg {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {n : Nat}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) (hn : LiveNatIn st.1 p n) : p ≠ 0#64 :=
  liveNatIn_ne_zero_uncond hn fun q o h => ((lkDecodeInv_to_twoZoneExt_rc hm).2.2.1 q o h).1

theorem lkDecodeInv_add_scalar1 {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) :
    (lkDecodeModel.inv rt st (bagAdd (bagSingle 1#64) roots) ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hF⟩ := sep_iff.mp hm
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, fun q hq => ?_, hnd, fun q eo heo => ?_, hwmem⟩, hF⟩
  · dsimp only [bagAdd, bagSingle] at hq
    by_cases h1 : q = 1#64
    · subst q; exact Or.inr (Or.inl (by decide))
    · rw [ite_eq_right h1, Nat.zero_add] at hq; exact hrl q hq
  · have hns := (w.objWf q eo (Or.inl heo)).2.1
    have h1 : q ≠ 1#64 := fun heq => by subst q; simp [isTaggedScalar] at hns
    have hb : bagAdd (bagSingle 1#64) roots q = roots q := by
      simp only [bagAdd, bagSingle, ite_eq_right h1, Nat.zero_add]
    rw [hb]; exact hrc q eo heo

theorem sfPropOomToWctx_from_zero
    {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi errCode : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64} {k : Mem 64 → Prop}
    (hm : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
      fuel0 0#32 uc pi cpi cenv cver ⋆ F) m)
    (hk : ∀ m', (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
      fuel0 (if errCode = 15#32 then 1#32 else 0#32) uc pi cpi cenv cver ⋆ F) m' → k m') :
    sfPropOomToWctx wctx errCode m k := by
  dsimp only [sfPropOomToWctx]
  by_cases h15 : errCode = 15#32
  · rw [ite_eq_left h15]
    refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm; fperm hm,
      fun m' hm' => hk m' (by
        rw [ite_eq_left h15]; unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; fperm hm')⟩
  · rw [ite_eq_right h15]
    exact hk m (by rw [ite_eq_right h15]; exact hm)

theorem dec_scalar1_step {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i32]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hK : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → K (rc, ()) m') :
    lkCps lkDecReachSpec (rt, 1#64, ()) K m :=
  ⟨st, roots, F, lkDecodeInv_add_scalar1 hm, hK⟩

theorem dec_opt_reach_step {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop}
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagOfOptPtr p) roots) ⋆ F) m)
    (hK : ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → K m') :
    (if p ≠ 0#64 then lkCps lkDecReachSpec (rt, p, ()) (fun _ m' => K m') m else K m) := by
  by_cases hp : p ≠ 0#64
  · rw [ite_eq_left hp]
    have hbo : bagOfOptPtr p = bagSingle p := by unfold bagOfOptPtr; rw [ite_eq_right hp]
    rw [hbo] at hm
    exact ⟨st, roots, F, hm, fun _ st' ex' m' hpr hle hm' => hK st' ex' m' hpr hle hm'⟩
  · rw [ite_eq_right hp]
    have hp0 : p = 0#64 := Classical.not_not.mp hp
    have hbo : bagOfOptPtr p = bagEmpty := by unfold bagOfOptPtr; rw [ite_eq_left hp0]
    rw [hbo, bagAdd_empty_left] at hm
    exact hK st bagEmpty m (DecodeModel.PreservesRoots.refl _ _) (LkHeapLeOn.refl _ st.1)
      (by rw [bagAdd_empty_left]; exact hm)

/-! ## 2. Mode-V Expression Builders (`lk_sf_mk_cs_app3`, `lk_sf_mk_expected_cs_type`) -/

/-- Total memory-safe termination of `lk_sf_mk_cs_app3(rt, head, trig)` over `lkDecodeModel.inv`:
builds `((head prog_lit) inbuf_lit) scr_lit`, preserving `LkDecodePreservesReach` and returning
either `0#64` (OOM, zero leak!) or a newly-owned live expression rooted in `bagSingle res`! -/
theorem lkSfMkCsApp3Spec_total_safe {rt head trig progN inbufN scrL fuel pf : BitVec 64}
    {k32 p32 : BitVec 32} {headE : LkExpr} {progV inbufV : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hHead : LiveExprIn st.1 head headE) (hProg : LiveNatIn st.1 progN progV)
    (hIn : LiveNatIn st.1 inbufN inbufV)
    (hRHead : HeapReach st.1 (fun q => 0 < roots q) head)
    (hRIn : HeapReach st.1 (fun q => 0 < roots q) inbufN)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           lkSfWpTriggerMem trig k32 p32 progN inbufN scrL fuel pf ⋆ F) m)
    (hQ : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (res ≠ 0#64 → ∃ eOut : LkExpr, LiveExprIn st'.1 res eOut) →
      (lkDecodeModel.inv rt st' (bagAdd (bagOfOptPtr res) (bagAdd ex' roots)) ⋆
       lkSfWpTriggerMem trig k32 p32 progN inbufN scrL fuel pf ⋆ F) m' →
      Q (res, ()) m') :
    lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec lkCpp0MkNatLitExprReachSpec
      lkNatFromU64ReachSpec lkExprMkAppReachSpec (rt, head, trig, ()) m Q
      (fun _ _ _ _ => False) := by
  let Ftr := lkSfWpTriggerMem trig k32 p32 progN inbufN scrL fuel pf ⋆ F
  have hm0 : (lkDecodeModel.inv rt st roots ⋆ Ftr) m := by dsimp only [Ftr]; fperm hm
  have hRet0 : ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ Ftr) m' → Q (0#64, ()) m' :=
    fun st' ex' m' hp hle hm' =>
      hQ 0#64 st' ex' m' hp hle (fun h => absurd rfl h) (by
        unfold bagOfOptPtr; rw [ite_eq_left rfl, bagAdd_empty_left]; dsimp only [Ftr] at hm'
        fperm hm')
  dsimp only [lkSfMkCsApp3Spec, lkCps]
  refine ⟨progN, _, by unfold lkSfWpTriggerMem at hm; fperm hm, ?_⟩
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .nat progV) hProg) hm0
    fun st1 m1 hp1 _ hle1 hm1 => ?_
  have hLe01 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st1.1 :=
    fun p o _ ho => hle1 p o trivial ho
  refine ⟨progN, _, by dsimp only [Ftr] at hm1; unfold lkSfWpTriggerMem at hm1; fperm hm1, ?_⟩
  have hProg1 : lkDecodeModel.denNat st1 progN progV :=
    ⟨liveNatIn_ne_zero_pg hm1 (liveNatIn_mono hle1 hProg), liveNatIn_mono hle1 hProg⟩
  refine ⟨st1, roots, progV, Ftr, hProg1, hm1,
    fun st2 ex2 m2 hp2 hle2 hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hRet0 st2 ex2 m2 (hp1.trans hp2) (lkHeapLeOn_reach_trans hLe01 hle2) hm2,
    fun eProg st2 m2 hepNe hp2 hle2 hdenEP hm2 => ?_⟩
  dsimp only; rw [ite_eq_right hepNe]
  have hp02 : lkDecodeModel.PreservesRoots st st2 roots := hp1.trans hp2
  have hLe02 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st2.1 :=
    lkHeapLeOn_reach_trans hLe01 (fun p o _ ho => hle2 p o trivial ho)
  refine ⟨inbufN, _, by dsimp only [Ftr] at hm2; unfold lkSfWpTriggerMem at hm2; fperm hm2, ?_⟩
  have hIn2 : LiveNatIn st2.1 inbufN inbufV := liveNatIn_mono_on hLe02 hRIn hIn
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .nat inbufV) hIn2) hm2
    fun st3 m3 hp3 _ hle3 hm3 => ?_
  have hp03 : lkDecodeModel.PreservesRoots st st3 roots :=
    hp02.trans (hp3.mono fun _ hq => bagAdd_pos_right hq)
  have hLe03 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st3.1 :=
    lkHeapLeOn_reach_trans hLe02 (fun p o _ ho => hle3 p o trivial ho)
  refine ⟨inbufN, _, by dsimp only [Ftr] at hm3; unfold lkSfWpTriggerMem at hm3; fperm hm3, ?_⟩
  have hIn3 : lkDecodeModel.denNat st3 inbufN inbufV :=
    ⟨liveNatIn_ne_zero_pg hm3 (liveNatIn_mono hle3 hIn2), liveNatIn_mono hle3 hIn2⟩
  refine ⟨st3, bagAdd (bagSingle eProg) roots, inbufV, Ftr, hIn3, hm3,
    fun st4 ex4 m4 hp4 hle4 hm4 => by
      dsimp only; rw [ite_eq_left rfl]
      have hb : bagAdd ex4 (bagAdd (bagSingle eProg) roots) =
          bagAdd (bagSingle eProg) (bagAdd ex4 roots) := by funext q; dsimp only [bagAdd]; omega
      rw [hb] at hm4
      refine ⟨st4, bagAdd ex4 roots, Ftr, hm4, fun _ st5 ex5 m5 hp5 hle5 hm5 => ?_⟩
      have hp04 : lkDecodeModel.PreservesRoots st st4 roots :=
        hp03.trans (hp4.mono fun _ hq => bagAdd_pos_right hq)
      have hLe04 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st4.1 :=
        lkHeapLeOn_reach_trans hLe03
          (fun p o hp ho => hle4 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      exact hRet0 st5 (bagAdd ex5 ex4) m5
        (hp04.trans (hp5.mono fun _ hq => bagAdd_pos_right hq))
        (lkHeapLeOn_reach_trans hLe04 (fun p o hp ho =>
          hle5 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho))
        (by rwa [← bagAdd_assoc] at hm5),
    fun eIn st4 m4 heinNe hp4 hle4 hdenEIn hm4 => ?_⟩
  dsimp only; rw [ite_eq_right heinNe]
  have hp04 : lkDecodeModel.PreservesRoots st st4 roots :=
    hp03.trans (hp4.mono fun _ hq => bagAdd_pos_right hq)
  have hLe04 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st4.1 :=
    lkHeapLeOn_reach_trans hLe03 (fun p o _ ho => hle4 p o trivial ho)
  have hEP4 : lkDecodeModel.denExpr st4 eProg (.lit (.natVal progV)) :=
    lkDecodeDenNz_mono (hle3.trans hle4) hdenEP
  refine ⟨scrL, _, by dsimp only [Ftr] at hm4; unfold lkSfWpTriggerMem at hm4; fperm hm4, ?_⟩
  refine ⟨st4, bagAdd (bagSingle eIn) (bagAdd (bagSingle eProg) roots), Ftr, hm4,
    fun st5 m5 hp5 hle5 hm5 => by
      dsimp only; rw [ite_eq_left rfl]
      have hp05 := hp04.trans (hp5.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe05 := lkHeapLeOn_reach_trans hLe04 (fun p o _ ho => hle5 p o trivial ho)
      refine ⟨st5, bagAdd (bagSingle eProg) roots, Ftr, hm5, fun _ st6 ex6 m6 hp6 hle6 hm6 => ?_⟩
      have hb : bagAdd ex6 (bagAdd (bagSingle eProg) roots) =
          bagAdd (bagSingle eProg) (bagAdd ex6 roots) := by funext q; dsimp only [bagAdd]; omega
      rw [hb] at hm6
      refine ⟨st6, bagAdd ex6 roots, Ftr, hm6, fun _ st7 ex7 m7 hp7 hle7 hm7 => ?_⟩
      have hp06 := hp05.trans (hp6.mono fun _ hq => bagAdd_pos_right hq)
      have hLe06 := lkHeapLeOn_reach_trans hLe05
        (fun p o hp ho => hle6 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      exact hRet0 st7 (bagAdd ex7 ex6) m7
        (hp06.trans (hp7.mono fun _ hq => bagAdd_pos_right hq))
        (lkHeapLeOn_reach_trans hLe06 (fun p o hp ho =>
          hle7 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho))
        (by rwa [← bagAdd_assoc] at hm7),
    fun scrN st5 m5 hscrNe hp5 hle5 hdenScr hm5 => ?_⟩
  dsimp only; rw [ite_eq_right hscrNe]
  have hp05 := hp04.trans (hp5.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe05 := lkHeapLeOn_reach_trans hLe04 (fun p o _ ho => hle5 p o trivial ho)
  refine ⟨st5, bagAdd (bagSingle eIn) (bagAdd (bagSingle eProg) roots), scrL.toNat, Ftr,
    hdenScr, hm5,
    fun st6 ex6 m6 hp6 hle6 hm6 => by
      dsimp only; rw [ite_eq_left rfl]
      have hp06 := hp05.trans (hp6.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe06 := lkHeapLeOn_reach_trans hLe05 (fun p o hp ho =>
        hle6 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      have hb6 : bagAdd ex6 (bagAdd (bagSingle eIn) (bagAdd (bagSingle eProg) roots)) =
          bagAdd (bagSingle eIn) (bagAdd (bagSingle eProg) (bagAdd ex6 roots)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb6] at hm6
      refine ⟨st6, bagAdd (bagSingle eProg) (bagAdd ex6 roots), Ftr, hm6,
        fun _ st7 ex7 m7 hp7 hle7 hm7 => ?_⟩
      have hb7 : bagAdd ex7 (bagAdd (bagSingle eProg) (bagAdd ex6 roots)) =
          bagAdd (bagSingle eProg) (bagAdd (bagAdd ex7 ex6) roots) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb7] at hm7
      refine ⟨st7, bagAdd (bagAdd ex7 ex6) roots, Ftr, hm7, fun _ st8 ex8 m8 hp8 hle8 hm8 => ?_⟩
      have hp07 := hp06.trans (hp7.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe07 := lkHeapLeOn_reach_trans hLe06 (fun p o hp ho =>
        hle7 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      exact hRet0 st8 (bagAdd ex8 (bagAdd ex7 ex6)) m8
        (hp07.trans (hp8.mono fun _ hq => bagAdd_pos_right hq))
        (lkHeapLeOn_reach_trans hLe07 (fun p o hp ho =>
          hle8 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho))
        (by rwa [← bagAdd_assoc] at hm8),
    fun eScr st6 m6 hescNe hp6 hle6 hdenEScr hm6 => ?_⟩
  dsimp only; rw [ite_eq_right hescNe]
  have hp06 := hp05.trans (hp6.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe06 := lkHeapLeOn_reach_trans hLe05 (fun p o _ ho => hle6 p o trivial ho)
  have hHead6 : LiveExprIn st6.1 head headE :=
    liveExprIn_mono_on hLe06 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRHead hHead
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .expr headE) hHead6) hm6
    fun st7 m7 hp7 _ hle7 hm7 => ?_
  have hp07 := hp06.trans (hp7.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
  have hLe07 := lkHeapLeOn_reach_trans hLe06 (fun p o _ ho => hle7 p o trivial ho)
  have hHead7 : lkDecodeModel.denExpr st7 head headE :=
    ⟨liveExprIn_ne_zero_pg (liveExprIn_mono hle7 hHead6), liveExprIn_mono hle7 hHead6⟩
  have hEP7 : lkDecodeModel.denExpr st7 eProg (.lit (.natVal progV)) :=
    lkDecodeDenNz_mono ((hle5.trans hle6).trans hle7) hEP4
  have hEIn7 : lkDecodeModel.denExpr st7 eIn (.lit (.natVal inbufV)) :=
    lkDecodeDenNz_mono ((hle5.trans hle6).trans hle7) hdenEIn
  have hEScr7 : lkDecodeModel.denExpr st7 eScr (.lit (.natVal scrL.toNat)) :=
    lkDecodeDenNz_mono hle7 hdenEScr
  have hb7 : bagAdd (bagSingle head) (bagAdd (bagSingle eScr) (bagAdd (bagSingle eIn)
      (bagAdd (bagSingle eProg) roots))) =
      bagAdd (bagSingle head) (bagAdd (bagSingle eProg)
        (bagAdd (bagSingle eScr) (bagAdd (bagSingle eIn) roots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb7] at hm7
  refine ⟨st7, bagAdd (bagSingle eScr) (bagAdd (bagSingle eIn) roots), headE, .lit (.natVal progV),
    Ftr, hHead7, hEP7, hm7,
    fun st8 ex8 m8 hp8 hle8 hm8 => by
      dsimp only; rw [ite_eq_left rfl]
      have hp08 := hp07.trans (hp8.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe08 := lkHeapLeOn_reach_trans hLe07 (fun p o hp ho =>
        hle8 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      have hb8 : bagAdd ex8 (bagAdd (bagSingle eScr) (bagAdd (bagSingle eIn) roots)) =
          bagAdd (bagSingle eScr) (bagAdd (bagSingle eIn) (bagAdd ex8 roots)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb8] at hm8
      refine ⟨st8, bagAdd (bagSingle eIn) (bagAdd ex8 roots), Ftr, hm8,
        fun _ st9 ex9 m9 hp9 hle9 hm9 => ?_⟩
      have hb9 : bagAdd ex9 (bagAdd (bagSingle eIn) (bagAdd ex8 roots)) =
          bagAdd (bagSingle eIn) (bagAdd (bagAdd ex9 ex8) roots) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb9] at hm9
      refine ⟨st9, bagAdd (bagAdd ex9 ex8) roots, Ftr, hm9,
        fun _ st10 ex10 m10 hp10 hle10 hm10 => ?_⟩
      refine dec_scalar1_step hm10 fun _ st11 ex11 m11 hp11 hle11 hm11 => ?_
      have hp09 := hp08.trans (hp9.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe09 := lkHeapLeOn_reach_trans hLe08 (fun p o hp ho =>
        hle9 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      have hp010 := hp09.trans (hp10.mono fun _ hq => bagAdd_pos_right hq)
      have hLe010 := lkHeapLeOn_reach_trans hLe09 (fun p o hp ho =>
        hle10 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      exact hRet0 st11 (bagAdd ex11 (bagAdd ex10 (bagAdd ex9 ex8))) m11
        (hp010.trans (hp11.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)))
        (lkHeapLeOn_reach_trans hLe010 (fun p o hp ho =>
          hle11 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho))
        (by
          have hf : bagAdd ex11 (bagAdd ex10 (bagAdd (bagAdd ex9 ex8) roots)) =
              bagAdd (bagAdd ex11 (bagAdd ex10 (bagAdd ex9 ex8))) roots := by
            funext q; dsimp only [bagAdd]; omega
          rwa [hf] at hm11),
    fun a1 st8 m8 ha1Ne hp8 hle8 hdenA1 hm8 => ?_⟩
  dsimp only; rw [ite_eq_right ha1Ne]
  have hp08 := hp07.trans (hp8.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe08 := lkHeapLeOn_reach_trans hLe07 (fun p o _ ho => hle8 p o trivial ho)
  have hb8 : bagAdd (bagSingle a1) (bagAdd (bagSingle eScr) (bagAdd (bagSingle eIn) roots)) =
      bagAdd (bagSingle a1) (bagAdd (bagSingle eIn) (bagAdd (bagSingle eScr) roots)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb8] at hm8
  refine ⟨st8, bagAdd (bagSingle eScr) roots, _, .lit (.natVal inbufV), Ftr,
    hdenA1, lkDecodeDenNz_mono hle8 hEIn7, hm8,
    fun st9 ex9 m9 hp9 hle9 hm9 => by
      dsimp only; rw [ite_eq_left rfl]
      have hp09 := hp08.trans (hp9.mono fun _ hq => bagAdd_pos_right hq)
      have hLe09 := lkHeapLeOn_reach_trans hLe08 (fun p o hp ho =>
        hle9 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      have hb9 : bagAdd ex9 (bagAdd (bagSingle eScr) roots) =
          bagAdd (bagSingle eScr) (bagAdd ex9 roots) := by funext q; dsimp only [bagAdd]; omega
      rw [hb9] at hm9
      refine ⟨st9, bagAdd ex9 roots, Ftr, hm9, fun _ st10 ex10 m10 hp10 hle10 hm10 => ?_⟩
      refine dec_scalar1_step hm10 fun _ st11 ex11 m11 hp11 hle11 hm11 => ?_
      refine dec_scalar1_step hm11 fun _ st12 ex12 m12 hp12 hle12 hm12 => ?_
      have hp010 := hp09.trans (hp10.mono fun _ hq => bagAdd_pos_right hq)
      have hLe010 := lkHeapLeOn_reach_trans hLe09 (fun p o hp ho =>
        hle10 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      have hp011 := hp010.trans (hp11.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe011 := lkHeapLeOn_reach_trans hLe010 (fun p o hp ho =>
        hle11 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      exact hRet0 st12 (bagAdd ex12 (bagAdd ex11 (bagAdd ex10 ex9))) m12
        (hp011.trans (hp12.mono fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))
        (lkHeapLeOn_reach_trans hLe011 (fun p o hp ho =>
          hle12 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho))
        (by
          have hf : bagAdd ex12 (bagAdd ex11 (bagAdd ex10 (bagAdd ex9 roots))) =
              bagAdd (bagAdd ex12 (bagAdd ex11 (bagAdd ex10 ex9))) roots := by
            funext q; dsimp only [bagAdd]; omega
          rwa [hf] at hm12),
    fun a2 st9 m9 ha2Ne hp9 hle9 hdenA2 hm9 => ?_⟩
  dsimp only; rw [ite_eq_right ha2Ne]
  have hp09 := hp08.trans (hp9.mono fun _ hq => bagAdd_pos_right hq)
  have hLe09 := lkHeapLeOn_reach_trans hLe08 (fun p o _ ho => hle9 p o trivial ho)
  refine ⟨st9, roots, _, .lit (.natVal scrL.toNat), Ftr,
    hdenA2, lkDecodeDenNz_mono (hle8.trans hle9) hEScr7, hm9,
    fun st10 ex10 m10 hp10 hle10 hm10 => by
      refine dec_scalar1_step hm10 fun _ st11 ex11 m11 hp11 hle11 hm11 => ?_
      refine dec_scalar1_step hm11 fun _ st12 ex12 m12 hp12 hle12 hm12 => ?_
      refine dec_scalar1_step hm12 fun _ st13 ex13 m13 hp13 hle13 hm13 => ?_
      have hp010 := hp09.trans hp10
      have hLe010 := lkHeapLeOn_reach_trans hLe09 hle10
      have hp011 := hp010.trans (hp11.mono fun _ hq => bagAdd_pos_right hq)
      have hLe011 := lkHeapLeOn_reach_trans hLe010 (fun p o hp ho =>
        hle11 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      have hp012 := hp011.trans (hp12.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe012 := lkHeapLeOn_reach_trans hLe011 (fun p o hp ho =>
        hle12 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      exact hRet0 st13 (bagAdd ex13 (bagAdd ex12 (bagAdd ex11 ex10))) m13
        (hp012.trans (hp13.mono fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))
        (lkHeapLeOn_reach_trans hLe012 (fun p o hp ho =>
          hle13 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho))
        (by
          have hf : bagAdd ex13 (bagAdd ex12 (bagAdd ex11 (bagAdd ex10 roots))) =
              bagAdd (bagAdd ex13 (bagAdd ex12 (bagAdd ex11 ex10))) roots := by
            funext q; dsimp only [bagAdd]; omega
          rwa [hf] at hm13),
    fun a3 st10 m10 ha3Ne hp10 hle10 hdenA3 hm10 => ?_⟩
  refine dec_scalar1_step hm10 fun _ st11 ex11 m11 hp11 hle11 hm11 => ?_
  refine dec_scalar1_step hm11 fun _ st12 ex12 m12 hp12 hle12 hm12 => ?_
  refine dec_scalar1_step hm12 fun _ st13 ex13 m13 hp13 hle13 hm13 => ?_
  have hp010 := hp09.trans hp10
  have hLe010 := lkHeapLeOn_reach_trans hLe09 (fun p o _ ho => hle10 p o trivial ho)
  have hp011 := hp010.trans (hp11.mono fun _ hq => bagAdd_pos_right hq)
  have hLe011 := lkHeapLeOn_reach_trans hLe010 (fun p o hp ho =>
    hle11 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
  have hp012 := hp011.trans (hp12.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe012 := lkHeapLeOn_reach_trans hLe011 (fun p o hp ho =>
    hle12 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
  have hp013 := hp012.trans (hp13.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
  have hLe013 := lkHeapLeOn_reach_trans hLe012 (fun p o hp ho =>
    hle13 p o (heapReach_mono_roots (fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho)
  have hA3Live : ∃ eOut, LiveExprIn st13.1 a3 eOut := by
    have h1 := hp11.1 a3 (.expr _) (bagAdd_pos_left (bagSingle_pos a3)) hdenA3
    have h2 := hp12.1 a3 (.expr _) (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos a3))) h1
    have h3 := hp13.1 a3 (.expr _)
      (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos a3)))) h2
    exact ⟨_, h3.2⟩
  have hbo : bagOfOptPtr a3 = bagSingle a3 := by unfold bagOfOptPtr; rw [ite_eq_right ha3Ne]
  have hf : bagAdd ex13 (bagAdd ex12 (bagAdd ex11 (bagAdd (bagSingle a3) roots))) =
      bagAdd (bagOfOptPtr a3) (bagAdd (bagAdd ex13 (bagAdd ex12 ex11)) roots) := by
    rw [hbo]; funext q; dsimp only [bagAdd]; omega
  rw [hf] at hm13
  exact hQ a3 st13 (bagAdd ex13 (bagAdd ex12 ex11)) m13 hp013 hLe013 (fun _ => hA3Live)
    (by dsimp only [Ftr] at hm13; fperm hm13)

/-- Total memory-safe termination of `lk_sf_mk_expected_cs_type(rt, mctx, trig)`. -/
theorem lkSfMkExpectedCsTypeSpec_total_safe
    {rt mctx trig tcSt hkCfg roH pm cw cs pExec u8 u9 u10 u11 u12 : BitVec 64}
    {k32 p32 : BitVec 32} {progN inbufN scrL fuel pf : BitVec 64}
    {cwE csE : LkExpr} {progV inbufV : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hCw : cw ≠ 0#64 → LiveExprIn st.1 cw cwE ∧ HeapReach st.1 (fun q => 0 < roots q) cw)
    (hCs : cs ≠ 0#64 → LiveExprIn st.1 cs csE ∧ HeapReach st.1 (fun q => 0 < roots q) cs)
    (hProg : LiveNatIn st.1 progN progV) (hIn : LiveNatIn st.1 inbufN inbufV)
    (hRIn : HeapReach st.1 (fun q => 0 < roots q) inbufN)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           lkSfModeVCtxMem mctx tcSt hkCfg trig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
           lkSfWpTriggerMem trig k32 p32 progN inbufN scrL fuel pf ⋆ F) m)
    (hQ : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (res ≠ 0#64 → ∃ eOut : LkExpr, LiveExprIn st'.1 res eOut) →
      (lkDecodeModel.inv rt st' (bagAdd (bagOfOptPtr res) (bagAdd ex' roots)) ⋆
       lkSfModeVCtxMem mctx tcSt hkCfg trig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       lkSfWpTriggerMem trig k32 p32 progN inbufN scrL fuel pf ⋆ F) m' →
      Q (res, ()) m') :
    lkSfMkExpectedCsTypeSpec
      (lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec lkCpp0MkNatLitExprReachSpec
        lkNatFromU64ReachSpec lkExprMkAppReachSpec)
      lkDecReachSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec
      (rt, mctx, trig, ()) m Q (fun _ _ _ _ => False) := by
  let Fm := lkSfModeVCtxMem mctx tcSt hkCfg trig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
    lkSfWpTriggerMem trig k32 p32 progN inbufN scrL fuel pf ⋆ F
  have hRet0 : ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ Fm) m' → Q (0#64, ()) m' :=
    fun st' ex' m' hp hle hm' =>
      hQ 0#64 st' ex' m' hp hle (fun h => absurd rfl h) (by
        unfold bagOfOptPtr; rw [ite_eq_left rfl, bagAdd_empty_left]; dsimp only [Fm] at hm'
        fperm hm')
  dsimp only [lkSfMkExpectedCsTypeSpec, lkCps]
  refine ⟨k32, cw, cs, _, by unfold lkSfModeVCtxMem lkSfWpTriggerMem at hm; fperm hm, ?_⟩
  let hd := if k32 = 2#32 then cw else cs
  by_cases hhd0 : hd = 0#64
  · rw [ite_eq_left hhd0]
    exact hRet0 st bagEmpty m (DecodeModel.PreservesRoots.refl _ _) (LkHeapLeOn.refl _ st.1)
      (by rw [bagAdd_empty_left]; dsimp only [Fm]; fperm hm)
  rw [ite_eq_right hhd0]
  have ⟨hdE, hHdLive, hHdReach⟩ : ∃ hdE, LiveExprIn st.1 hd hdE ∧
      HeapReach st.1 (fun q => 0 < roots q) hd := by
    by_cases hk2 : k32 = 2#32
    · have heq : hd = cw := by dsimp only [hd]; rw [ite_eq_left hk2]
      rw [heq] at hhd0 ⊢; exact ⟨cwE, hCw hhd0⟩
    · have heq : hd = cs := by dsimp only [hd]; rw [ite_eq_right hk2]
      rw [heq] at hhd0 ⊢; exact ⟨csE, hCs hhd0⟩
  refine lkSfMkCsApp3Spec_total_safe hHdLive hProg hIn hHdReach hRIn
    (F := lkSfModeVCtxMem mctx tcSt hkCfg trig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆ F)
    (by fperm hm) fun a3 st1 ex1 m1 hp1 hle1 ha3Live hm1 => ?_
  by_cases ha3 : a3 = 0#64
  · rw [ite_eq_left ha3]
    rw [ha3] at hm1; unfold bagOfOptPtr at hm1; rw [ite_eq_left rfl, bagAdd_empty_left] at hm1
    exact hRet0 st1 ex1 m1 hp1 hle1 (by dsimp only [Fm]; fperm hm1)
  rw [ite_eq_right ha3]
  by_cases hk3 : k32 = 3#32
  · rw [ite_eq_left hk3]
    exact hQ a3 st1 ex1 m1 hp1 hle1 ha3Live (by fperm hm1)
  rw [ite_eq_right hk3]
  have hboA3 : bagOfOptPtr a3 = bagSingle a3 := by unfold bagOfOptPtr; rw [ite_eq_right ha3]
  rw [hboA3] at hm1
  refine ⟨fuel, _, by unfold lkSfWpTriggerMem at hm1; fperm hm1, ?_⟩
  refine ⟨st1, bagAdd (bagSingle a3) (bagAdd ex1 roots), Fm, by dsimp only [Fm]; fperm hm1,
    fun st2 m2 hp2 hle2 hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hp02 := hp1.trans (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe02 := lkHeapLeOn_reach_trans hle1 (fun p o _ ho => hle2 p o trivial ho)
      refine ⟨st2, bagAdd ex1 roots, Fm, hm2, fun _ st3 ex3 m3 hp3 hle3 hm3 => ?_⟩
      exact hRet0 st3 (bagAdd ex3 ex1) m3
        (hp02.trans (hp3.mono fun _ hq => bagAdd_pos_right hq))
        (lkHeapLeOn_reach_trans hLe02 (fun p o hp ho =>
          hle3 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho))
        (by rwa [← bagAdd_assoc] at hm3),
    fun fN st2 m2 hfNe hp2 hle2 hdenFN hm2 => ?_⟩
  dsimp only; rw [ite_eq_right hfNe]
  have hp02 := hp1.trans (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe02 := lkHeapLeOn_reach_trans hle1 (fun p o _ ho => hle2 p o trivial ho)
  refine ⟨st2, bagAdd (bagSingle a3) (bagAdd ex1 roots), fuel.toNat, Fm, hdenFN, hm2,
    fun st3 ex3 m3 hp3 hle3 hm3 => by
      dsimp only; rw [ite_eq_left rfl]
      have hp03 := hp02.trans (hp3.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe03 := lkHeapLeOn_reach_trans hLe02 (fun p o hp ho =>
        hle3 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      have hb3 : bagAdd ex3 (bagAdd (bagSingle a3) (bagAdd ex1 roots)) =
          bagAdd (bagSingle a3) (bagAdd (bagAdd ex3 ex1) roots) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb3] at hm3
      refine ⟨st3, bagAdd (bagAdd ex3 ex1) roots, Fm, hm3, fun _ st4 ex4 m4 hp4 hle4 hm4 => ?_⟩
      exact hRet0 st4 (bagAdd ex4 (bagAdd ex3 ex1)) m4
        (hp03.trans (hp4.mono fun _ hq => bagAdd_pos_right hq))
        (lkHeapLeOn_reach_trans hLe03 (fun p o hp ho =>
          hle4 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho))
        (by rwa [← bagAdd_assoc] at hm4),
    fun eF st3 m3 hefNe hp3 hle3 hdenEF hm3 => ?_⟩
  dsimp only; rw [ite_eq_right hefNe]
  have hp03 := hp02.trans (hp3.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe03 := lkHeapLeOn_reach_trans hLe02 (fun p o _ ho => hle3 p o trivial ho)
  obtain ⟨eA3, hA3L⟩ := ha3Live ha3
  have hA3_3 : lkDecodeModel.denExpr st3 a3 eA3 :=
    ⟨ha3, liveExprIn_mono (hle2.trans hle3) hA3L⟩
  have hb3 : bagAdd (bagSingle eF) (bagAdd (bagSingle a3) (bagAdd ex1 roots)) =
      bagAdd (bagSingle a3) (bagAdd (bagSingle eF) (bagAdd ex1 roots)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb3] at hm3
  refine ⟨st3, bagAdd ex1 roots, eA3, .lit (.natVal fuel.toNat), Fm, hA3_3, hdenEF, hm3,
    fun st4 ex4 m4 hp4 hle4 hm4 => by
      refine dec_scalar1_step hm4 fun _ st5 ex5 m5 hp5 hle5 hm5 => ?_
      have hp04 := hp03.trans (hp4.mono fun _ hq => bagAdd_pos_right hq)
      have hLe04 := lkHeapLeOn_reach_trans hLe03 (fun p o hp ho =>
        hle4 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      exact hRet0 st5 (bagAdd ex5 (bagAdd ex4 ex1)) m5
        (hp04.trans (hp5.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)))
        (lkHeapLeOn_reach_trans hLe04 (fun p o hp ho =>
          hle5 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho))
        (by
          have hf : bagAdd ex5 (bagAdd ex4 (bagAdd ex1 roots)) =
              bagAdd (bagAdd ex5 (bagAdd ex4 ex1)) roots := by
            funext q; dsimp only [bagAdd]; omega
          rwa [hf] at hm5),
    fun a4 st4 m4 ha4Ne hp4 hle4 hdenA4 hm4 => ?_⟩
  refine dec_scalar1_step hm4 fun _ st5 ex5 m5 hp5 hle5 hm5 => ?_
  have hp04 := hp03.trans (hp4.mono fun _ hq => bagAdd_pos_right hq)
  have hLe04 := lkHeapLeOn_reach_trans hLe03 (fun p o _ ho => hle4 p o trivial ho)
  have hp05 := hp04.trans (hp5.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe05 := lkHeapLeOn_reach_trans hLe04 (fun p o hp ho =>
    hle5 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
  have hA4Live : ∃ eOut, LiveExprIn st5.1 a4 eOut :=
    ⟨_, (hp5.1 a4 (.expr _) (bagAdd_pos_left (bagSingle_pos a4)) hdenA4).2⟩
  have hbo4 : bagOfOptPtr a4 = bagSingle a4 := by unfold bagOfOptPtr; rw [ite_eq_right ha4Ne]
  have hf : bagAdd ex5 (bagAdd (bagSingle a4) (bagAdd ex1 roots)) =
      bagAdd (bagOfOptPtr a4) (bagAdd (bagAdd ex5 ex1) roots) := by
    rw [hbo4]; funext q; dsimp only [bagAdd]; omega
  rw [hf] at hm5
  exact hQ a4 st5 (bagAdd ex5 ex1) m5 hp05 hLe05 (fun _ => hA4Live)
    (by dsimp only [Fm] at hm5; fperm hm5)

/-! ## 3. NativeBin Builders (`mk_app_borrowed_nat`, `mk_u64_expr`, `mk_expected_type`) -/

/-- Total memory-safe termination of `lk_sf_nb_mk_app_borrowed_nat(rt, head, natObj)`. -/
theorem lkSfNbMkAppBorrowedNatSpec_total_safe {rt head natObj : BitVec 64}
    {headE : LkExpr} {nV : Nat} {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hHead : LiveExprIn st.1 head headE) (hNat : LiveNatIn st.1 natObj nV)
    (hRHead : HeapReach st.1 (fun q => 0 < roots q) head)
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hQ : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (res ≠ 0#64 → ∃ eOut : LkExpr, LiveExprIn st'.1 res eOut) →
      (lkDecodeModel.inv rt st' (bagAdd (bagOfOptPtr res) (bagAdd ex' roots)) ⋆ F) m' →
      Q (res, ()) m') :
    lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec
      (rt, head, natObj, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfNbMkAppBorrowedNatSpec, lkCps]
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .nat nV) hNat) hm
    fun st1 m1 hp1 _ hle1 hm1 => ?_
  have hLe01 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st1.1 :=
    fun p o _ ho => hle1 p o trivial ho
  have hNat1 : lkDecodeModel.denNat st1 natObj nV :=
    ⟨liveNatIn_ne_zero_pg hm1 (liveNatIn_mono hle1 hNat), liveNatIn_mono hle1 hNat⟩
  refine ⟨st1, roots, nV, F, hNat1, hm1,
    fun st2 ex2 m2 hp2 hle2 hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hQ 0#64 st2 ex2 m2 (hp1.trans hp2) (lkHeapLeOn_reach_trans hLe01 hle2)
        (fun h => absurd rfl h)
        (by unfold bagOfOptPtr; rw [ite_eq_left rfl, bagAdd_empty_left]; exact hm2),
    fun lit st2 m2 hlitNe hp2 hle2 hdenLit hm2 => ?_⟩
  dsimp only; rw [ite_eq_right hlitNe]
  have hp02 := hp1.trans hp2
  have hLe02 := lkHeapLeOn_reach_trans hLe01 (fun p o _ ho => hle2 p o trivial ho)
  have hHead2 : LiveExprIn st2.1 head headE :=
    liveExprIn_mono_on hLe02 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRHead hHead
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .expr headE) hHead2) hm2
    fun st3 m3 hp3 _ hle3 hm3 => ?_
  have hp03 := hp02.trans (hp3.mono fun _ hq => bagAdd_pos_right hq)
  have hLe03 := lkHeapLeOn_reach_trans hLe02 (fun p o _ ho => hle3 p o trivial ho)
  have hHead3 : lkDecodeModel.denExpr st3 head headE :=
    ⟨liveExprIn_ne_zero_pg (liveExprIn_mono hle3 hHead2), liveExprIn_mono hle3 hHead2⟩
  refine ⟨st3, roots, headE, .lit (.natVal nV), F, hHead3, lkDecodeDenNz_mono hle3 hdenLit, hm3,
    fun st4 ex4 m4 hp4 hle4 hm4 =>
      hQ 0#64 st4 ex4 m4 (hp03.trans hp4) (lkHeapLeOn_reach_trans hLe03 hle4)
        (fun h => absurd rfl h)
        (by unfold bagOfOptPtr; rw [ite_eq_left rfl, bagAdd_empty_left]; exact hm4),
    fun res st4 m4 hresNe hp4 hle4 hdenR hm4 =>
      hQ res st4 bagEmpty m4 (hp03.trans hp4)
        (lkHeapLeOn_reach_trans hLe03 (fun p o _ ho => hle4 p o trivial ho))
        (fun _ => ⟨_, hdenR.2⟩)
        (by unfold bagOfOptPtr; rw [ite_eq_right hresNe, bagAdd_empty_left]; exact hm4)⟩

/-- Total memory-safe termination of `lk_sf_nb_mk_u64_expr(rt, head, rc)`. -/
theorem lkSfNbMkU64ExprSpec_total_safe {rt head rc : BitVec 64} {headE : LkExpr}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hHead : LiveExprIn st.1 head headE) (hRHead : HeapReach st.1 (fun q => 0 < roots q) head)
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hQ : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (res ≠ 0#64 → ∃ eOut : LkExpr, LiveExprIn st'.1 res eOut) →
      (lkDecodeModel.inv rt st' (bagAdd (bagOfOptPtr res) (bagAdd ex' roots)) ⋆ F) m' →
      Q (res, ()) m') :
    lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
      lkExprMkAppReachSpec (rt, head, rc, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfNbMkU64ExprSpec, lkCps]
  refine ⟨st, roots, F, hm,
    fun st1 m1 hp1 hle1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hQ 0#64 st1 bagEmpty m1 hp1 (fun p o _ ho => hle1 p o trivial ho)
        (fun h => absurd rfl h) (by
          unfold bagOfOptPtr; rw [ite_eq_left rfl, bagAdd_empty_left, bagAdd_empty_left]
          exact hm1),
    fun rcN st1 m1 hrcNe hp1 hle1 hdenN hm1 => ?_⟩
  dsimp only; rw [ite_eq_right hrcNe]
  have hLe01 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st1.1 :=
    fun p o _ ho => hle1 p o trivial ho
  refine ⟨st1, roots, rc.toNat, F, hdenN, hm1,
    fun st2 ex2 m2 hp2 hle2 hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hQ 0#64 st2 ex2 m2 (hp1.trans hp2) (lkHeapLeOn_reach_trans hLe01 hle2)
        (fun h => absurd rfl h)
        (by unfold bagOfOptPtr; rw [ite_eq_left rfl, bagAdd_empty_left]; exact hm2),
    fun rcLit st2 m2 hlitNe hp2 hle2 hdenL hm2 => ?_⟩
  dsimp only; rw [ite_eq_right hlitNe]
  have hp02 := hp1.trans hp2
  have hLe02 := lkHeapLeOn_reach_trans hLe01 (fun p o _ ho => hle2 p o trivial ho)
  have hHead2 : LiveExprIn st2.1 head headE :=
    liveExprIn_mono_on hLe02 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRHead hHead
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .expr headE) hHead2) hm2
    fun st3 m3 hp3 _ hle3 hm3 => ?_
  have hp03 := hp02.trans (hp3.mono fun _ hq => bagAdd_pos_right hq)
  have hLe03 := lkHeapLeOn_reach_trans hLe02 (fun p o _ ho => hle3 p o trivial ho)
  have hHead3 : lkDecodeModel.denExpr st3 head headE :=
    ⟨liveExprIn_ne_zero_pg (liveExprIn_mono hle3 hHead2), liveExprIn_mono hle3 hHead2⟩
  refine ⟨st3, roots, headE, .lit (.natVal rc.toNat), F, hHead3, lkDecodeDenNz_mono hle3 hdenL, hm3,
    fun st4 ex4 m4 hp4 hle4 hm4 =>
      hQ 0#64 st4 ex4 m4 (hp03.trans hp4) (lkHeapLeOn_reach_trans hLe03 hle4)
        (fun h => absurd rfl h)
        (by unfold bagOfOptPtr; rw [ite_eq_left rfl, bagAdd_empty_left]; exact hm4),
    fun res st4 m4 hresNe hp4 hle4 hdenR hm4 =>
      hQ res st4 bagEmpty m4 (hp03.trans hp4)
        (lkHeapLeOn_reach_trans hLe03 (fun p o _ ho => hle4 p o trivial ho))
        (fun _ => ⟨_, hdenR.2⟩)
        (by unfold bagOfOptPtr; rw [ite_eq_right hresNe, bagAdd_empty_left]; exact hm4)⟩

/-- Total memory-safe termination of `lk_sf_nb_mk_expected_type(rt, nctx, trig)`. -/
theorem lkSfNbMkExpectedTypeSpec_total_safe
    {rt cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {idx : Nat} {shW : List (BitVec 64)} (hidx : idx < shW.length)
    {b0N b1N b0Sz b1Sz wc proofE t7 : BitVec 64}
    {shE sbaE zbaE : LkExpr} {n0 n1 : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hSh : shW[idx]'hidx ≠ 0#64 → LiveExprIn st.1 (shW[idx]'hidx) shE ∧
      HeapReach st.1 (fun q => 0 < roots q) (shW[idx]'hidx))
    (hSba : LiveExprIn st.1 sbaH sbaE) (hRSba : HeapReach st.1 (fun q => 0 < roots q) sbaH)
    (hZba : LiveExprIn st.1 zbaH zbaE) (hRZba : HeapReach st.1 (fun q => 0 < roots q) zbaH)
    (hB0 : LiveNatIn st.1 b0N n0) (hB1 : LiveNatIn st.1 b1N n1)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
           array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
           array64 singH shW ⋆ F) m)
    (hQ : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (res ≠ 0#64 → ∃ eOut : LkExpr, LiveExprIn st'.1 res eOut) →
      (lkDecodeModel.inv rt st' (bagAdd (bagOfOptPtr res) (bagAdd ex' roots)) ⋆
       lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
       array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
       array64 singH shW ⋆ F) m' →
      Q (res, ()) m') :
    lkSfNbMkExpectedTypeSpec
      (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
      (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
        lkExprMkAppReachSpec)
      lkIncSpec lkDecReachSpec lkExprMkAppReachSpec
      (rt, cbCtx, trBuf, ()) m Q (fun _ _ _ _ => False) := by
  let Fnb := lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
    array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
    array64 singH shW ⋆ F
  have hm0 : (lkDecodeModel.inv rt st roots ⋆ Fnb) m := by dsimp only [Fnb]; fperm hm
  have hRet0 : ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ Fnb) m' → Q (0#64, ()) m' :=
    fun st' ex' m' hp hle hm' =>
      hQ 0#64 st' ex' m' hp hle (fun h => absurd rfl h) (by
        unfold bagOfOptPtr; rw [ite_eq_left rfl, bagAdd_empty_left]; dsimp only [Fnb] at hm'
        fperm hm')
  have hTrCells : ∀ {mx : Mem 64} {Rx : Mem 64 → Prop}, (Fnb ⋆ Rx) mx →
      (∃ R0, (cell64 (cbCtx + 48#64) singH ⋆ cell64 trBuf (BitVec.ofNat 64 idx) ⋆
        cell64 (singH + BitVec.ofNat 64 idx * 8#64) (shW[idx]'hidx) ⋆ R0) mx) ∧
      (∃ R1, (cell64 (cbCtx + 56#64) sbaH ⋆ cell64 (trBuf + 8#64) b0N ⋆ R1) mx) ∧
      (∃ R2, (cell64 (cbCtx + 56#64) sbaH ⋆ cell64 (trBuf + 16#64) b1N ⋆ R2) mx) ∧
      (∃ R3, (cell64 (cbCtx + 64#64) zbaH ⋆ cell64 (trBuf + 40#64) wc ⋆ R3) mx) := by
    intro mx Rx hmx
    dsimp only [Fnb] at hmx
    unfold lkSfNativeBinCtxMem at hmx
    simp only [array64, BitVec.add_assoc] at hmx
    rw [show (8 : BitVec 64) + 8 = 16#64 by decide,
      show (8 : BitVec 64) + 16#64 = 24#64 by decide,
      show (8 : BitVec 64) + 24#64 = 32#64 by decide,
      show (8 : BitVec 64) + 32#64 = 40#64 by decide,
      show (8 : BitVec 64) + 40#64 = 48#64 by decide,
      show (8 : BitVec 64) + 48#64 = 56#64 by decide,
      show (8 : BitVec 64) = 8#64 from rfl] at hmx
    refine ⟨?_, ⟨_, by fperm hmx⟩, ⟨_, by fperm hmx⟩, ⟨_, by fperm hmx⟩⟩
    obtain ⟨mC, mRest1, hu1, hd1, hC, hRest1⟩ := sep_iff.mp (by fperm hmx :
      (cell64 (cbCtx + 48#64) singH ⋆ (cell64 trBuf (BitVec.ofNat 64 idx) ⋆
        (array64 singH shW ⋆ (cell64 cbCtx blk ⋆ cell64 (cbCtx + 8#64) pins ⋆
          cell64 (cbCtx + 16#64) np ⋆ cell64 (cbCtx + 24#64) tbl ⋆
          cell64 (cbCtx + 32#64) nEnt ⋆ cell64 (cbCtx + 40#64) trBuf ⋆
          cell64 (cbCtx + 56#64) sbaH ⋆ cell64 (cbCtx + 64#64) zbaH ⋆
          cell64 (cbCtx + 72#64) u64H ⋆ cell64 (cbCtx + 80#64) mrd ⋆
          cell64 (cbCtx + 88#64) fl ⋆ cell64 (cbCtx + 96#64) rsv ⋆
          cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) b0Sz ⋆ cell64 (trBuf + 32#64) b1Sz ⋆
          cell64 (trBuf + 40#64) wc ⋆ cell64 (trBuf + 48#64) proofE ⋆
          cell64 (trBuf + 56#64) t7 ⋆ emp ⋆ F ⋆ Rx)))) mx)
    obtain ⟨mT, mRest2, hu2, hd2, hT, hRest2⟩ := sep_iff.mp hRest1
    obtain ⟨Rsh2, hRsh2⟩ := array64_get_cell_pg hidx hRest2
    have hComb := sep_iff.mpr ⟨mC, mRest1, hu1, hd1, hC,
      sep_iff.mpr ⟨mT, mRest2, hu2, hd2, hT, hRsh2⟩⟩
    exact ⟨Rsh2, by fperm hComb⟩
  obtain ⟨⟨R0, hm0C⟩, ⟨R1, hm1C⟩, _, _⟩ := hTrCells (by fperm hm0)
  dsimp only [lkSfNbMkExpectedTypeSpec, lkCps]
  refine ⟨singH, BitVec.ofNat 64 idx, shW[idx]'hidx, R0, hm0C, ?_⟩
  by_cases hsh0 : shW[idx]'hidx = 0#64
  · rw [ite_eq_left hsh0]
    exact hRet0 st bagEmpty m (DecodeModel.PreservesRoots.refl _ _) (LkHeapLeOn.refl _ st.1)
      (by rw [bagAdd_empty_left]; exact hm0)
  rw [ite_eq_right hsh0]
  obtain ⟨hShLive, hShReach⟩ := hSh hsh0
  refine ⟨sbaH, b0N, R1, hm1C, ?_⟩
  refine lkSfNbMkAppBorrowedNatSpec_total_safe hSba hB0 hRSba hm0
    fun eB0 st1 ex1 m1 hp1 hle1 hEB0L hm1 => ?_
  by_cases heb0 : eB0 = 0#64
  · rw [ite_eq_left heb0]
    rw [heb0] at hm1; unfold bagOfOptPtr at hm1; rw [ite_eq_left rfl, bagAdd_empty_left] at hm1
    exact hRet0 st1 ex1 m1 hp1 hle1 hm1
  rw [ite_eq_right heb0]
  have hbo0 : bagOfOptPtr eB0 = bagSingle eB0 := by unfold bagOfOptPtr; rw [ite_eq_right heb0]
  rw [hbo0] at hm1
  obtain ⟨_, _, ⟨R2, hm2C⟩, _⟩ := hTrCells (by fperm hm1)
  refine ⟨sbaH, b1N, R2, hm2C, ?_⟩
  have hSba1 : LiveExprIn st1.1 sbaH sbaE :=
    liveExprIn_mono_on hle1 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRSba hSba
  have hRSba1 : HeapReach st1.1 (fun q => 0 < bagAdd (bagSingle eB0) (bagAdd ex1 roots) q) sbaH :=
    heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      (lkHeapLeOn_reach_mono hle1 hRSba)
  have hB1_1 : LiveNatIn st1.1 b1N n1 := liveNatIn_mono_on hle1 hRB1 hB1
  refine lkSfNbMkAppBorrowedNatSpec_total_safe hSba1 hB1_1 hRSba1 hm1
    fun eB1 st2 ex2 m2 hp2 hle2 hEB1L hm2 => ?_
  have hp02 := hp1.trans (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe02 := lkHeapLeOn_reach_trans hle1 (fun p o hp ho =>
    hle2 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
  by_cases heb1 : eB1 = 0#64
  · rw [ite_eq_left heb1]
    rw [heb1] at hm2; unfold bagOfOptPtr at hm2; rw [ite_eq_left rfl, bagAdd_empty_left] at hm2
    have hb2 : bagAdd ex2 (bagAdd (bagSingle eB0) (bagAdd ex1 roots)) =
        bagAdd (bagSingle eB0) (bagAdd (bagAdd ex2 ex1) roots) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb2] at hm2
    refine ⟨st2, bagAdd (bagAdd ex2 ex1) roots, Fnb, hm2, fun _ st3 ex3 m3 hp3 hle3 hm3 => ?_⟩
    exact hRet0 st3 (bagAdd ex3 (bagAdd ex2 ex1)) m3
      (hp02.trans (hp3.mono fun _ hq => bagAdd_pos_right hq))
      (lkHeapLeOn_reach_trans hLe02
        (fun p o hp ho => hle3 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho))
      (by rwa [← bagAdd_assoc] at hm3)
  rw [ite_eq_right heb1]
  have hbo1 : bagOfOptPtr eB1 = bagSingle eB1 := by unfold bagOfOptPtr; rw [ite_eq_right heb1]
  rw [hbo1] at hm2
  obtain ⟨_, _, _, ⟨R3, hm3C⟩⟩ := hTrCells (by fperm hm2)
  refine ⟨zbaH, wc, R3, hm3C, ?_⟩
  have hZba2 : LiveExprIn st2.1 zbaH zbaE :=
    liveExprIn_mono_on hLe02 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRZba hZba
  have hRZba2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle eB1)
      (bagAdd ex2 (bagAdd (bagSingle eB0) (bagAdd ex1 roots))) q) zbaH :=
    heapReach_mono_roots (fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))
      (lkHeapLeOn_reach_mono hLe02 hRZba)
  refine lkSfNbMkU64ExprSpec_total_safe hZba2 hRZba2 hm2
    fun eB2 st3 ex3 m3 hp3 hle3 hEB2L hm3 => ?_
  have hp03 := hp02.trans (hp3.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))
  have hLe03 := lkHeapLeOn_reach_trans hLe02 (fun p o hp ho =>
    hle3 p o (heapReach_mono_roots (fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))) hp) ho)
  by_cases heb2 : eB2 = 0#64
  · rw [ite_eq_left heb2]
    rw [heb2] at hm3; unfold bagOfOptPtr at hm3; rw [ite_eq_left rfl, bagAdd_empty_left] at hm3
    have hb3 : bagAdd ex3 (bagAdd (bagSingle eB1) (bagAdd ex2 (bagAdd (bagSingle eB0)
        (bagAdd ex1 roots)))) =
        bagAdd (bagSingle eB1) (bagAdd (bagSingle eB0)
          (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) roots)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb3] at hm3
    refine ⟨st3, bagAdd (bagSingle eB0) (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) roots), Fnb, hm3,
      fun _ st4 ex4 m4 hp4 hle4 hm4 => ?_⟩
    have hb4 : bagAdd ex4 (bagAdd (bagSingle eB0) (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) roots)) =
        bagAdd (bagSingle eB0) (bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) roots) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb4] at hm4
    refine ⟨st4, bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) roots, Fnb, hm4,
      fun _ st5 ex5 m5 hp5 hle5 hm5 => ?_⟩
    have hp04 := hp03.trans (hp4.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
    have hLe04 := lkHeapLeOn_reach_trans hLe03 (fun p o hp ho =>
      hle4 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
    exact hRet0 st5 (bagAdd ex5 (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1)))) m5
      (hp04.trans (hp5.mono fun _ hq => bagAdd_pos_right hq))
      (lkHeapLeOn_reach_trans hLe04
        (fun p o hp ho => hle5 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho))
      (by rwa [← bagAdd_assoc] at hm5)
  rw [ite_eq_right heb2]
  have hbo2 : bagOfOptPtr eB2 = bagSingle eB2 := by unfold bagOfOptPtr; rw [ite_eq_right heb2]
  rw [hbo2] at hm3
  have hSh3 : LiveExprIn st3.1 (shW[idx]'hidx) shE :=
    liveExprIn_mono_on hLe03 (fun _ _ hp hs => TwoZoneReach.step hp hs) hShReach hShLive
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .expr shE) hSh3) hm3
    fun st4 m4 hp4 _ hle4 hm4 => ?_
  let ex123 := bagAdd ex3 (bagAdd ex2 ex1)
  have hp04 := hp03.trans (hp4.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_right (bagAdd_pos_right hq))))))
  have hLe04 := lkHeapLeOn_reach_trans hLe03 (fun p o _ ho => hle4 p o trivial ho)
  obtain ⟨e0V, he0L1⟩ := hEB0L heb0
  obtain ⟨e1V, he1L2⟩ := hEB1L heb1
  obtain ⟨e2V, he2L3⟩ := hEB2L heb2
  have hSh4 : lkDecodeModel.denExpr st4 (shW[idx]'hidx) shE :=
    ⟨hsh0, liveExprIn_mono hle4 hSh3⟩
  have hE0_4 : lkDecodeModel.denExpr st4 eB0 e0V := by
    have h1 := hp2.1 eB0 (.expr e0V) (bagAdd_pos_left (bagSingle_pos eB0)) ⟨heb0, he0L1⟩
    have h2 := hp3.1 eB0 (.expr e0V)
      (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos eB0)))) h1
    exact lkDecodeDenNz_mono hle4 h2
  have hE1_4 : lkDecodeModel.denExpr st4 eB1 e1V := by
    have h1 := hp3.1 eB1 (.expr e1V) (bagAdd_pos_left (bagSingle_pos eB1)) ⟨heb1, he1L2⟩
    exact lkDecodeDenNz_mono hle4 h1
  have hE2_4 : lkDecodeModel.denExpr st4 eB2 e2V :=
    lkDecodeDenNz_mono hle4 ⟨heb2, he2L3⟩
  have hb4 : bagAdd (bagSingle (shW[idx]'hidx)) (bagAdd (bagSingle eB2) (bagAdd ex3
      (bagAdd (bagSingle eB1) (bagAdd ex2 (bagAdd (bagSingle eB0) (bagAdd ex1 roots)))))) =
      bagAdd (bagSingle (shW[idx]'hidx)) (bagAdd (bagSingle eB0)
        (bagAdd (bagSingle eB2) (bagAdd (bagSingle eB1) (bagAdd ex123 roots)))) := by
    funext q; dsimp only [ex123, bagAdd]; omega
  rw [hb4] at hm4
  refine ⟨st4, bagAdd (bagSingle eB2) (bagAdd (bagSingle eB1) (bagAdd ex123 roots)), shE, e0V,
    Fnb, hSh4, hE0_4, hm4,
    fun st5 ex5 m5 hp5 hle5 hm5 => by
      dsimp only; rw [ite_eq_left rfl]
      have hp05 := hp04.trans (hp5.mono fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
      have hLe05 := lkHeapLeOn_reach_trans hLe04 (fun p o hp ho =>
        hle5 p o (heapReach_mono_roots (fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho)
      have hb5 : bagAdd ex5 (bagAdd (bagSingle eB2) (bagAdd (bagSingle eB1) (bagAdd ex123 roots))) =
          bagAdd (bagSingle eB2) (bagAdd (bagSingle eB1) (bagAdd (bagAdd ex5 ex123) roots)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb5] at hm5
      refine ⟨st5, bagAdd (bagSingle eB1) (bagAdd (bagAdd ex5 ex123) roots), Fnb, hm5,
        fun _ st6 ex6 m6 hp6 hle6 hm6 => ?_⟩
      have hb6 : bagAdd ex6 (bagAdd (bagSingle eB1) (bagAdd (bagAdd ex5 ex123) roots)) =
          bagAdd (bagSingle eB1) (bagAdd (bagAdd ex6 (bagAdd ex5 ex123)) roots) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb6] at hm6
      refine ⟨st6, bagAdd (bagAdd ex6 (bagAdd ex5 ex123)) roots, Fnb, hm6,
        fun _ st7 ex7 m7 hp7 hle7 hm7 => ?_⟩
      refine dec_scalar1_step hm7 fun _ st8 ex8 m8 hp8 hle8 hm8 => ?_
      have hp06 := hp05.trans (hp6.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe06 := lkHeapLeOn_reach_trans hLe05 (fun p o hp ho =>
        hle6 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      have hp07 := hp06.trans (hp7.mono fun _ hq => bagAdd_pos_right hq)
      have hLe07 := lkHeapLeOn_reach_trans hLe06 (fun p o hp ho =>
        hle7 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      exact hRet0 st8 (bagAdd ex8 (bagAdd ex7 (bagAdd ex6 (bagAdd ex5 ex123)))) m8
        (hp07.trans (hp8.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)))
        (lkHeapLeOn_reach_trans hLe07 (fun p o hp ho =>
          hle8 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho))
        (by
          have hf : bagAdd ex8 (bagAdd ex7 (bagAdd (bagAdd ex6 (bagAdd ex5 ex123)) roots)) =
              bagAdd (bagAdd ex8 (bagAdd ex7 (bagAdd ex6 (bagAdd ex5 ex123)))) roots := by
            funext q; dsimp only [bagAdd]; omega
          rwa [hf] at hm8),
    fun a1 st5 m5 ha1Ne hp5 hle5 hdenA1 hm5 => ?_⟩
  dsimp only; rw [ite_eq_right ha1Ne]
  have hp05 := hp04.trans (hp5.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
  have hLe05 := lkHeapLeOn_reach_trans hLe04 (fun p o _ ho => hle5 p o trivial ho)
  have hb5 : bagAdd (bagSingle a1) (bagAdd (bagSingle eB2) (bagAdd (bagSingle eB1)
      (bagAdd ex123 roots))) =
      bagAdd (bagSingle a1) (bagAdd (bagSingle eB1)
        (bagAdd (bagSingle eB2) (bagAdd ex123 roots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb5] at hm5
  refine ⟨st5, bagAdd (bagSingle eB2) (bagAdd ex123 roots), _, e1V, Fnb,
    hdenA1, lkDecodeDenNz_mono hle5 hE1_4, hm5,
    fun st6 ex6 m6 hp6 hle6 hm6 => by
      dsimp only; rw [ite_eq_left rfl]
      have hp06 := hp05.trans (hp6.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe06 := lkHeapLeOn_reach_trans hLe05 (fun p o hp ho =>
        hle6 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      have hb6 : bagAdd ex6 (bagAdd (bagSingle eB2) (bagAdd ex123 roots)) =
          bagAdd (bagSingle eB2) (bagAdd (bagAdd ex6 ex123) roots) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb6] at hm6
      refine ⟨st6, bagAdd (bagAdd ex6 ex123) roots, Fnb, hm6, fun _ st7 ex7 m7 hp7 hle7 hm7 => ?_⟩
      refine dec_scalar1_step hm7 fun _ st8 ex8 m8 hp8 hle8 hm8 => ?_
      refine dec_scalar1_step hm8 fun _ st9 ex9 m9 hp9 hle9 hm9 => ?_
      have hp07 := hp06.trans (hp7.mono fun _ hq => bagAdd_pos_right hq)
      have hLe07 := lkHeapLeOn_reach_trans hLe06 (fun p o hp ho =>
        hle7 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      have hp08 := hp07.trans (hp8.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe08 := lkHeapLeOn_reach_trans hLe07 (fun p o hp ho =>
        hle8 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      exact hRet0 st9 (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 (bagAdd ex6 ex123)))) m9
        (hp08.trans (hp9.mono fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))
        (lkHeapLeOn_reach_trans hLe08 (fun p o hp ho =>
          hle9 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho))
        (by
          have hf : bagAdd ex9 (bagAdd ex8 (bagAdd ex7 (bagAdd (bagAdd ex6 ex123) roots))) =
              bagAdd (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 (bagAdd ex6 ex123)))) roots := by
            funext q; dsimp only [bagAdd]; omega
          rwa [hf] at hm9),
    fun a2 st6 m6 ha2Ne hp6 hle6 hdenA2 hm6 => ?_⟩
  dsimp only; rw [ite_eq_right ha2Ne]
  have hp06 := hp05.trans (hp6.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe06 := lkHeapLeOn_reach_trans hLe05 (fun p o _ ho => hle6 p o trivial ho)
  refine ⟨st6, bagAdd ex123 roots, _, e2V, Fnb,
    hdenA2, lkDecodeDenNz_mono (hle5.trans hle6) hE2_4, hm6,
    fun st7 ex7 m7 hp7 hle7 hm7 => by
      refine dec_scalar1_step hm7 fun _ st8 ex8 m8 hp8 hle8 hm8 => ?_
      refine dec_scalar1_step hm8 fun _ st9 ex9 m9 hp9 hle9 hm9 => ?_
      refine dec_scalar1_step hm9 fun _ st10 ex10 m10 hp10 hle10 hm10 => ?_
      have hp07 := hp06.trans (hp7.mono fun _ hq => bagAdd_pos_right hq)
      have hLe07 := lkHeapLeOn_reach_trans hLe06 (fun p o hp ho =>
        hle7 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      have hp08 := hp07.trans (hp8.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe08 := lkHeapLeOn_reach_trans hLe07 (fun p o hp ho =>
        hle8 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      have hp09 := hp08.trans (hp9.mono fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
      have hLe09 := lkHeapLeOn_reach_trans hLe08 (fun p o hp ho =>
        hle9 p o (heapReach_mono_roots (fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho)
      exact hRet0 st10 (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 ex123)))) m10
        (hp09.trans (hp10.mono fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))))
        (lkHeapLeOn_reach_trans hLe09 (fun p o hp ho =>
          hle10 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))) hp) ho))
        (by
          have hf : bagAdd ex10 (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 (bagAdd ex123 roots)))) =
              bagAdd (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 ex123)))) roots := by
            funext q; dsimp only [bagAdd]; omega
          rwa [hf] at hm10),
    fun a3 st7 m7 ha3Ne hp7 hle7 hdenA3 hm7 => ?_⟩
  refine dec_scalar1_step hm7 fun _ st8 ex8 m8 hp8 hle8 hm8 => ?_
  refine dec_scalar1_step hm8 fun _ st9 ex9 m9 hp9 hle9 hm9 => ?_
  refine dec_scalar1_step hm9 fun _ st10 ex10 m10 hp10 hle10 hm10 => ?_
  have hp07 := hp06.trans (hp7.mono fun _ hq => bagAdd_pos_right hq)
  have hLe07 := lkHeapLeOn_reach_trans hLe06 (fun p o _ ho => hle7 p o trivial ho)
  have hp08 := hp07.trans (hp8.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe08 := lkHeapLeOn_reach_trans hLe07 (fun p o hp ho =>
    hle8 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
  have hp09 := hp08.trans (hp9.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
  have hLe09 := lkHeapLeOn_reach_trans hLe08 (fun p o hp ho =>
    hle9 p o (heapReach_mono_roots (fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho)
  have hp010 := hp09.trans (hp10.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))
  have hLe010 := lkHeapLeOn_reach_trans hLe09 (fun p o hp ho =>
    hle10 p o (heapReach_mono_roots (fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))) hp) ho)
  have hA3Live : ∃ eOut, LiveExprIn st10.1 a3 eOut := by
    have h1 := hp8.1 a3 (.expr _) (bagAdd_pos_left (bagSingle_pos a3)) hdenA3
    have h2 := hp9.1 a3 (.expr _) (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos a3))) h1
    have h3 := hp10.1 a3 (.expr _)
      (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos a3)))) h2
    exact ⟨_, h3.2⟩
  have hbo3 : bagOfOptPtr a3 = bagSingle a3 := by unfold bagOfOptPtr; rw [ite_eq_right ha3Ne]
  have hf : bagAdd ex10 (bagAdd ex9 (bagAdd ex8 (bagAdd (bagSingle a3) (bagAdd ex123 roots)))) =
      bagAdd (bagOfOptPtr a3) (bagAdd (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 ex123))) roots) := by
    rw [hbo3]; funext q; dsimp only [bagAdd]; omega
  rw [hf] at hm10
  exact hQ a3 st10 (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 ex123))) m10 hp010 hLe010
    (fun _ => hA3Live) (by dsimp only [Fnb] at hm10; fperm hm10)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 liveExprIn_ne_zero_pg
#assert_std3 liveNatIn_ne_zero_pg
#assert_std3 lkDecodeInv_add_scalar1
#assert_std3 sfPropOomToWctx_from_zero
#assert_std3 dec_scalar1_step
#assert_std3 dec_opt_reach_step
#assert_std3 lkSfMkCsApp3Spec_total_safe
#assert_std3 lkSfMkExpectedCsTypeSpec_total_safe
#assert_std3 lkSfNbMkAppBorrowedNatSpec_total_safe
#assert_std3 lkSfNbMkU64ExprSpec_total_safe
#assert_std3 lkSfNbMkExpectedTypeSpec_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBuilders
