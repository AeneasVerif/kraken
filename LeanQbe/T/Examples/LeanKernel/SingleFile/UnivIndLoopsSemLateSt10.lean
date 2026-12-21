/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateBase
import LeanQbe.T.Logic.FrameCalc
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
# Wave-E6 Late Inductive Loop Semantics: Stage 10 (`SingleFile/UnivIndLoopsSemLateSt10`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
`ok = true` heap-denotation semantic dischargers for compiled C0 Stage 10
(`lkAddIndMkRecInfosSpec` on `lkIndPreK 36`) and its Stage-11/12 collectors (`collect_Cs` &
`collect_minor_premises`):

1. **Stage 10 Compiled Loop Walkers (`lkAddIndMkRecInfosSpec` on `lkIndPreK 36`)**:
   - `sfIndStage10_initLoop_sem`: walks compiled `lkAddIndMkRecInfosInit` initializing all `M`
     `LkIndRecInfoVal` structs (`64` B stride: `mC = 1, mMajor = 1`, empty `idxVec`/`minVec`).
   - `sfIndStage10_p1Loop_sem`: walks compiled `lkAddIndMkRecInfosP1` (`P1Pi` + `P1Tail`) populating
     index fvars, major premise, and motive `cfv` for every `dIdx < M`.
   - `sfIndStage10_p2Loop_sem`: walks compiled `lkAddIndMkRecInfosP2` (`P2Ctor`) populating minor
     premises for every constructor of every `dIdx < M`, exiting with `LkIndStage10RecLayout`.
   - `SfIndStage10LoopCtx`, `sfIndStage10_mkRecInfos_ok_sem` (`LkIndLoopOkSpec`, wiring `MR 108`'s
     `sfIndStage10_mkRecInfos_alloc_frame`!), and `sfIndStage10_mkRecInfos_stage_sem`
     (`LkIndLoopStageSpec` via `sfIndStage10_mkRecInfos_compiled`).
2. **Compiled `collect_Cs` & `collect_minor_premises` Exact Count/Layout Walkers**:
   - `sfIndStage10_pushExpVoidList_sem`: walks compiled `lkIndPushExpVoidList`, proving on
     `ok = true` that destination objvec size advances by exact `xs.length`.
   - `sfIndStage10_collectCs_sem`: unwraps compiled `"lean__add_inductive_fn__collect_Cs"` at
     `lkIndPreK k` (`k ∈ {38, 39}`), proving from `LkIndStage10RecLayout` that `csDst` grows by
     exact `vd.types.length` (`numMotives`).
   - `sfIndStage10_collectMinors_sem`: unwraps compiled
     `"lean__add_inductive_fn__collect_minor_premises"` at `lkIndPreK k` (`k ∈ {38, 39}`), proving
     from `LkIndStage10RecLayout` that on `ok = true`, `∃ minorLists d' c' R', minorLists.length =
     vd.types.length ∧ (lkIndObjVecMem msDst d' (sz0 + BitVec.ofNat 64
     (minorLists.map List.length).sum) c' ⋆ R') m'`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt10

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (lkCps lkCps_mono SpecMono lkIncSpec_mono)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Late
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemLateSt10 leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)

private theorem bv64_ult_false_ge_s10 {a b : BitVec 64} (h : a.ult b = false) :
    b.toNat ≤ a.toNat := by
  rw [BitVec.ult, decide_eq_false_iff_not] at h; omega

private theorem bv64_ult_true_lt_s10 {a b : BitVec 64} (h : a.ult b = true) :
    a.toNat < b.toNat := by
  rw [BitVec.ult, decide_eq_true_eq] at h; exact h

private theorem bv64_ofNat_add1_s10 {n : Nat} (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt h]

private theorem lkIndObjVecPushBorrowed_mono_s10 : SpecMono lkIndObjVecPushBorrowedSpec := by
  rintro ⟨rt, v, o, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkIndObjVecPushBorrowedSpec] at h ⊢
  refine lkCps_mono lkIncSpec_mono h fun () m1 ⟨data, sz, cap, R, hm, hbr⟩ =>
    ⟨data, sz, cap, R, hm, ?_⟩
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at hbr ⊢
    dsimp only at hbr ⊢
    let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
    by_cases hov : ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true
    · rw [ite_eq_left hov] at hbr ⊢
      exact lkCps_mono Env.QuotProofs.lkDecCoreSpec_mono hbr fun _ _ hq => himp _ _ hq
    · rw [ite_eq_right hov] at hbr ⊢
      have hA : ∀ (raw : BitVec 64) (m2 : Mem 64),
          (if raw = 0#64 then
            lkCps lkDecCoreSpec (rt, o, ()) (fun _ m3 => Q1 (0#32, ()) m3) m2
           else ∃ (old : BitVec 64) (R1 : Mem 64 → Prop),
             (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m2 ∧
             ∀ m3, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆
               cell64 (raw + sz * 8#64) o ⋆ R1) m3 → Q1 (1#32, ()) m3) →
          (if raw = 0#64 then
            lkCps lkDecCoreSpec (rt, o, ()) (fun _ m3 => Q2 (0#32, ()) m3) m2
           else ∃ (old : BitVec 64) (R1 : Mem 64 → Prop),
             (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m2 ∧
             ∀ m3, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆
               cell64 (raw + sz * 8#64) o ⋆ R1) m3 → Q2 (1#32, ()) m3) := by
        intro raw m2 ha
        by_cases hr0 : raw = 0#64
        · rw [ite_eq_left hr0] at ha ⊢
          exact lkCps_mono Env.QuotProofs.lkDecCoreSpec_mono ha fun _ _ hq => himp _ _ hq
        · rw [ite_eq_right hr0] at ha ⊢
          rcases ha with ⟨old, R1, hm2, hk⟩
          exact ⟨old, R1, hm2, fun m3 hm3 => himp _ _ (hk m3 hm3)⟩
      by_cases hd0 : data = 0#64
      · rw [ite_eq_left hd0] at hbr ⊢
        exact lkCps_mono c0MheapMallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m2 ha => hA raw m2 ha
      · rw [ite_eq_right hd0] at hbr ⊢
        exact lkCps_mono c0MheapReallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m2 ha => hA raw m2 ha
  · rw [ite_eq_right hsc] at hbr ⊢
    rcases hbr with ⟨old, R1, hm1, hk⟩
    exact ⟨old, R1, hm1, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩

private theorem p1Pi_kmono_s10 {Γc : Env} {rt self dIdx : BitVec 64}
    {onErr : BitVec 32 → BitVec 64 → Mem 64 → Prop}
    {onDone1 onDone2 : BitVec 64 → Mem 64 → Prop}
    (hD : ∀ t m, onDone1 t m → onDone2 t m) :
    ∀ {np : Nat} {t i : BitVec 64} {m : Mem 64},
      lkAddIndMkRecInfosP1Pi Γc rt self dIdx onErr onDone1 np t i m →
      lkAddIndMkRecInfosP1Pi Γc rt self dIdx onErr onDone2 np t i m := by
  intro np
  induction np with
  | zero => intro _ _ _ h; exact False.elim h
  | succ _ ih =>
    intro t i m h
    dsimp only [lkAddIndMkRecInfosP1Pi] at h ⊢
    refine wp6_cCall1_mono (b := i32) h fun tag _ h0 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h0 ⊢; exact hD _ _ h0
    · rw [ite_eq_right ht] at h0 ⊢
      refine wp6_mRd64_lift h0 fun nparams _ h1 => ?_
      by_cases hi : i.ult nparams = true
      · rw [ite_eq_left hi] at h1 ⊢
        exact wp6_cCall1_mono (b := i64) h1 fun _ _ h2 =>
          wp6_mArrAt_lift h2 fun _ h3 =>
          wp6_cAdopt_mono h3 (fun _ _ hx => hx) fun _ _ h4 =>
          wp6_cDec_mono h4 fun _ h5 =>
          wp6_cTryE_mono h5 (fun _ _ hx => hx) fun _ _ h6 =>
          wp6_cDec_mono h6 fun _ h7 => ih h7
      · rw [ite_eq_right hi] at h1 ⊢
        refine wp6_cAdopt_mono h1 (fun _ _ hx => hx) fun _ _ h2 =>
          wp6_mRd64_lift h2 fun _ _ h3 =>
          wp6_cCall1_mono (b := i32) h3 fun rc _ h4 => ?_
        by_cases hrc : rc = 0#32
        · rw [ite_eq_left hrc] at h4 ⊢; exact h4
        · rw [ite_eq_right hrc] at h4 ⊢
          exact wp6_cCall1_mono (b := i64) h4 fun _ _ h5 =>
            wp6_cAdopt_mono h5 (fun _ _ hx => hx) fun _ _ h6 =>
            wp6_cDecs_mono h6 fun _ h7 =>
            wp6_cTryE_mono h7 (fun _ _ hx => hx) fun _ _ h8 =>
            wp6_cDec_mono h8 fun _ h9 => ih h9

private theorem p1Tail_kmono_s10 {Γc : Env} {rt self M nmT nmMot ihStr dIdx tEnd : BitVec 64}
    {Q : Post tyExpV} {K1 K2 : Mem 64 → Prop} (hK : ∀ m, K1 m → K2 m) {m : Mem 64}
    (h : lkAddIndMkRecInfosP1Tail Γc rt self M nmT nmMot ihStr dIdx tEnd Q K1 m) :
    lkAddIndMkRecInfosP1Tail Γc rt self M nmT nmMot ihStr dIdx tEnd Q K2 m := by
  dsimp only [lkAddIndMkRecInfosP1Tail] at h ⊢
  refine wp6_mArrAt_lift h fun _ h1 => wp6_mVecSzDOff_lift h1 fun _ _ h2 =>
    wp6_cAdopt_mono h2 (fun _ _ hx => hx) fun _ _ h3 =>
    wp6_mRecAt_lift h3 fun _ h4 => wp6_mRecAt_lift h4 fun _ h5 =>
    wp6_cAdopt_mono h5 (fun _ _ hx => hx) fun _ _ h6 =>
    wp6_cAdopt_mono h6 (fun _ _ hx => hx) fun _ _ h7 =>
    wp6_mRecWr_lift h7 fun _ h8 =>
    wp6_mRd64_lift h8 fun _ _ h9 => wp6_cCall0_mono h9 fun _ h10 =>
    wp6_mRd64_lift h10 fun _ _ h11 =>
    wp6_cAdopt_mono h11 (fun _ _ hx => hx) fun _ _ h12 =>
    wp6_mWr64_lift h12 fun _ h13 =>
    wp6_cMkBind_mono h13 (fun _ _ hx => hx) fun _ _ h14 =>
    wp6_mRecAt_lift h14 fun _ h15 => wp6_mRecAt_lift h15 fun _ h16 =>
    wp6_cMkBind_mono h16 (fun _ _ hx => hx) fun _ _ h17 => ?_
  by_cases hM : (1#64 : BitVec 64).ult M = true
  · rw [ite_eq_left hM] at h17 ⊢
    exact wp6_cAdopt_mono h17 (fun _ _ hx => hx) fun _ _ h18 =>
      wp6_cDec_mono h18 fun _ h19 =>
      wp6_cAdopt_mono h19 (fun _ _ hx => hx) fun _ _ h20 =>
      wp6_mRd64_lift h20 fun _ _ h21 => wp6_mWr64_lift h21 fun _ h22 =>
      wp6_cDecs_mono h22 fun _ h23 => hK _ h23
  · rw [ite_eq_right hM] at h17 ⊢
    exact wp6_cCall0_mono h17 fun _ h18 =>
      wp6_cDec_mono h18 fun _ h19 =>
      wp6_cAdopt_mono h19 (fun _ _ hx => hx) fun _ _ h20 =>
      wp6_mRd64_lift h20 fun _ _ h21 => wp6_mWr64_lift h21 fun _ h22 =>
      wp6_cDecs_mono h22 fun _ h23 => hK _ h23

private theorem p2AfterUi_kmono_s10 {Γc : Env}
    {rt self dIdx indNm cnm sh sn bu uVec vVec tEnd itIdxs cApp cs : BitVec 64}
    {exitOut : BitVec 32 → Mem 64 → Prop} {K1 K2 : BitVec 64 → Mem 64 → Prop}
    (hK : ∀ nxt m, K1 nxt m → K2 nxt m) {m : Mem 64}
    (h : lkAddIndMkRecInfosP2AfterUi Γc rt self dIdx indNm cnm sh sn bu uVec vVec tEnd itIdxs
      cApp cs exitOut K1 m) :
    lkAddIndMkRecInfosP2AfterUi Γc rt self dIdx indNm cnm sh sn bu uVec vVec tEnd itIdxs
      cApp cs exitOut K2 m := by
  dsimp only [lkAddIndMkRecInfosP2AfterUi] at h ⊢
  refine wp6_mVecSzD_lift h fun _ _ h1 =>
    wp6_cMkBind_mono h1 (fun _ _ hx => hx) fun _ _ h2 =>
    wp6_mVecSzD_lift h2 fun _ _ h3 =>
    wp6_cMkBind_mono h3 (fun _ _ hx => hx) fun _ _ h4 =>
    wp6_cDecs_mono h4 fun _ h5 => wp6_cVecDel_mono h5 fun _ h6 =>
    wp6_cDec_mono h6 fun _ h7 => wp6_cVecDel_mono h7 fun _ h8 =>
    wp6_cVecDel_mono h8 fun _ h9 => wp6_cVecDel_mono h9 fun _ h10 =>
    wp6_mLctxExit_mono h10 fun _ h11 => wp6_mRd64_lift h11 fun _ _ h12 =>
    wp6_cCall1_mono (b := i64) h12 fun _ _ h13 =>
    wp6_cAdopt_mono h13 (fun _ _ hx => hx) fun _ _ h14 =>
    wp6_cAdopt_mono h14 (fun _ _ hx => hx) fun _ _ h15 =>
    wp6_mRd64_lift h15 fun _ _ h16 =>
    wp6_cCall1_mono (b := i32) h16 fun rc _ h17 => ?_
  by_cases hrc : rc = 0#32
  · rw [ite_eq_left hrc] at h17 ⊢; exact h17
  · rw [ite_eq_right hrc] at h17 ⊢
    exact wp6_cCall1_mono (b := i64) h17 fun _ _ h18 =>
      wp6_cDecs_mono h18 fun _ h19 => hK _ _ h19

private theorem recXsLoop_kmono_s10 {Γc : Env} {rt self xs : BitVec 64}
    {onErr : BitVec 32 → BitVec 64 → Mem 64 → Prop}
    {onDone1 onDone2 : BitVec 64 → Mem 64 → Prop} (hD : ∀ u m, onDone1 u m → onDone2 u m) :
    ∀ {nx : Nat} {u : BitVec 64} {m : Mem 64},
      lkAddIndRecXsLoop Γc rt self xs onErr onDone1 nx u m →
      lkAddIndRecXsLoop Γc rt self xs onErr onDone2 nx u m := by
  intro nx
  induction nx with
  | zero => intro _ _ h; exact False.elim h
  | succ _ ih =>
    intro u m h
    dsimp only [lkAddIndRecXsLoop] at h ⊢
    refine wp6_cCall1_mono (b := i32) h fun tag _ hx0 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at hx0 ⊢; exact hD _ _ hx0
    · rw [ite_eq_right ht] at hx0 ⊢
      exact wp6_cAdopt_mono hx0 (fun _ _ hx => hx) fun _ _ b1 =>
        wp6_cPushV_mono b1 (fun _ _ hx => hx) fun _ b2 =>
        wp6_cCall1_mono (b := i64) b2 fun _ _ b3 =>
        wp6_cAdopt_mono b3 (fun _ _ hx => hx) fun _ _ b4 =>
        wp6_cTryE_mono b4 (fun _ _ hx => hx) fun _ _ b5 =>
        wp6_cDecs_mono b5 fun _ b6 => ih b6

private theorem recPiLoop_kmono_s10 {Γc : Env} {rt self bu uVec : BitVec 64}
    {onErr : BitVec 32 → BitVec 64 → Mem 64 → Prop}
    {onDone1 onDone2 : BitVec 64 → Mem 64 → Prop} (hD : ∀ t m, onDone1 t m → onDone2 t m) :
    ∀ {np : Nat} {t i : BitVec 64} {m : Mem 64},
      lkAddIndRecPiLoop Γc rt self bu uVec onErr onDone1 np t i m →
      lkAddIndRecPiLoop Γc rt self bu uVec onErr onDone2 np t i m := by
  intro np
  induction np with
  | zero => intro _ _ _ h; exact False.elim h
  | succ _ ih =>
    intro t i m h
    dsimp only [lkAddIndRecPiLoop] at h ⊢
    refine wp6_cCall1_mono (b := i32) h fun tag _ p0 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at p0 ⊢; exact hD _ _ p0
    · rw [ite_eq_right ht] at p0 ⊢
      refine wp6_mRd64_lift p0 fun np0 _ p1 => ?_
      by_cases hi : i.ult np0 = true
      · rw [ite_eq_left hi] at p1 ⊢
        exact wp6_cCall1_mono (b := i64) p1 fun _ _ p2 =>
          wp6_mArrAt_lift p2 fun _ p3 =>
          wp6_cAdopt_mono p3 (fun _ _ hx => hx) fun _ _ p4 =>
          wp6_cDec_mono p4 fun _ p5 => ih p5
      · rw [ite_eq_right hi] at p1 ⊢
        refine wp6_cAdopt_mono p1 (fun _ _ hx => hx) fun _ _ p2 =>
          wp6_cPushV_mono p2 (fun _ _ hx => hx) fun _ p3 =>
          wp6_cCall1_mono (b := i64) p3 fun _ _ p4 =>
          wp6_cTryOU_mono p4 (fun _ _ hx => hx) fun hasU _ _ p5 => ?_
        by_cases hhu : hasU = true
        · rw [ite_eq_left hhu] at p5 ⊢
          exact wp6_cPushV_mono p5 (fun _ _ hx => hx) fun _ p6 =>
            wp6_cCall1_mono (b := i64) p6 fun _ _ p7 =>
            wp6_cAdopt_mono p7 (fun _ _ hx => hx) fun _ _ p8 =>
            wp6_cDecs_mono p8 fun _ p9 => ih p9
        · rw [ite_eq_right hhu] at p5 ⊢
          exact wp6_cCall1_mono (b := i64) p5 fun _ _ p6 =>
            wp6_cAdopt_mono p6 (fun _ _ hx => hx) fun _ _ p7 =>
            wp6_cDecs_mono p7 fun _ p8 => ih p8

private theorem p2UiLoop_kmono_s10 {Γc : Env} {rt self ihStr vVec uVec : BitVec 64}
    {errC : BitVec 32 → Mem 64 → Prop} {K1 K2 : Mem 64 → Prop} (hK : ∀ m, K1 m → K2 m) :
    ∀ {nu : Nat} {uIdx : BitVec 64} {m : Mem 64},
      lkAddIndRecUiLoop Γc rt self uVec errC
        (fun uiObj xs xsh xsn uInf uTy kNext =>
          lkAddIndMkRecInfosP2AfterXs Γc rt self ihStr vVec uiObj xs xsh xsn uInf uTy errC kNext)
        K1 nu uIdx m →
      lkAddIndRecUiLoop Γc rt self uVec errC
        (fun uiObj xs xsh xsn uInf uTy kNext =>
          lkAddIndMkRecInfosP2AfterXs Γc rt self ihStr vVec uiObj xs xsh xsn uInf uTy errC kNext)
        K2 nu uIdx m := by
  intro nu
  induction nu with
  | zero => intro _ _ h; exact False.elim h
  | succ _ ih =>
    intro uIdx m h
    dsimp only [lkAddIndRecUiLoop] at h ⊢
    refine wp6_mRd64_lift h fun uSz _ h0 => ?_
    by_cases hu : uIdx.ult uSz = false
    · rw [ite_eq_left hu] at h0 ⊢; exact hK _ h0
    · rw [ite_eq_right hu] at h0 ⊢
      exact wp6_mRd64_lift h0 fun _ _ h1 => wp6_mRd64_lift h1 fun _ _ h2 =>
        wp6_cTryE_mono h2 (fun _ _ hx => hx) fun _ _ h3 =>
        wp6_cTryE_mono h3 (fun _ _ hx => hx) fun _ _ h4 =>
        wp6_mLctxEnter_mono h4 fun _ _ _ h5 =>
        wp6_cAdopt_mono h5 (fun _ _ hx => hx) fun _ _ ⟨nx, hX⟩ =>
          ⟨nx, recXsLoop_kmono_s10 (fun _ _ hx0 => by
            dsimp only [lkAddIndMkRecInfosP2AfterXs] at hx0 ⊢
            exact wp6_cAdopt_mono hx0 (fun _ _ hx => hx) fun _ _ a1 =>
              wp6_cTryE_mono a1 (fun _ _ hx => hx) fun _ _ a2 =>
              wp6_mRd64_lift a2 fun _ _ a3 => wp6_mRd64_lift a3 fun _ _ a4 =>
              wp6_mVecSzD_lift a4 fun _ _ a5 =>
              wp6_cAdopt_mono a5 (fun _ _ hx => hx) fun _ _ a6 =>
              wp6_mVecSzD_lift a6 fun _ _ a7 =>
              wp6_cAdopt_mono a7 (fun _ _ hx => hx) fun _ _ a8 =>
              wp6_cAdopt_mono a8 (fun _ _ hx => hx) fun _ _ a9 =>
              wp6_mVecSzD_lift a9 fun _ _ a10 =>
              wp6_cMkBind_mono a10 (fun _ _ hx => hx) fun _ _ a11 =>
              wp6_cDecs_mono a11 fun _ a12 => wp6_cVecDel_mono a12 fun _ a13 =>
              wp6_cVecDel_mono a13 fun _ a14 => wp6_mLctxExit_mono a14 fun _ a15 =>
              wp6_cCall1_mono (b := i64) a15 fun _ _ a16 =>
              wp6_cCall1_mono (b := i64) a16 fun _ _ a17 =>
              wp6_cCall1_mono (b := i64) a17 fun _ _ a18 =>
              wp6_cAdopt_mono a18 (fun _ _ hx => hx) fun _ _ a19 =>
              wp6_cAdopt_mono a19 (fun _ _ hx => hx) fun _ _ a20 =>
              wp6_cPushV_mono a20 (fun _ _ hx => hx) fun _ a21 =>
              wp6_cDecs_mono a21 fun _ a22 => ih a22) hX⟩

private theorem p2Ctor_kmono_s10 {Γc : Env} {rt self ihStr dIdx indNm : BitVec 64}
    {exitOut : BitVec 32 → Mem 64 → Prop} {K1 K2 : Mem 64 → Prop} (hK : ∀ m, K1 m → K2 m) :
    ∀ {nc : Nat} {cs : BitVec 64} {m : Mem 64},
      lkAddIndMkRecInfosP2Ctor Γc rt self ihStr dIdx indNm exitOut K1 nc cs m →
      lkAddIndMkRecInfosP2Ctor Γc rt self ihStr dIdx indNm exitOut K2 nc cs m := by
  intro nc
  induction nc with
  | zero => intro _ _ h; exact False.elim h
  | succ _ ih =>
    intro cs m h
    dsimp only [lkAddIndMkRecInfosP2Ctor] at h ⊢
    by_cases hnil : cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hnil] at h ⊢; exact hK _ h
    · rw [ite_eq_right hnil] at h ⊢
      dsimp only [lkAddIndRecCtorEnter] at h ⊢
      exact wp6_cCall1_mono (b := i64) h fun _ _ h1 =>
        wp6_cCall1_mono (b := i64) h1 fun _ _ h2 =>
        wp6_mLctxEnter_mono h2 fun _ _ _ h3 =>
        wp6_cAdopt_mono h3 (fun _ _ hx => hx) fun _ _ h4 =>
        wp6_cAdopt_mono h4 (fun _ _ hx => hx) fun _ _ h5 =>
        wp6_cAdopt_mono h5 (fun _ _ hx => hx) fun _ _ h6 =>
        wp6_cCall1_mono (b := i64) h6 fun _ _ h7 =>
        wp6_cCall0_mono h7 fun _ ⟨np, hPi⟩ =>
          ⟨np, recPiLoop_kmono_s10 (fun _ _ p0 => by
            dsimp only [lkAddIndMkRecInfosP2AfterPi] at p0 ⊢
            exact wp6_cAdopt_mono p0 (fun _ _ hx => hx) fun _ _ a1 =>
              wp6_cTryE_mono a1 (fun _ _ hx => hx) fun _ _ a2 =>
              wp6_mRd64_lift a2 fun _ _ a3 => wp6_mRd64_lift a3 fun _ _ a4 =>
              wp6_mVecSzD_lift a4 fun _ _ a5 =>
              wp6_cAdopt_mono a5 (fun _ _ hx => hx) fun _ _ a6 =>
              wp6_mRd64_lift a6 fun _ _ a7 => wp6_cCall0_mono a7 fun _ a8 =>
              wp6_cCall0_mono a8 fun _ a9 => wp6_mRd64_lift a9 fun _ _ a10 =>
              wp6_cAdopt_mono a10 (fun _ _ hx => hx) fun _ _ a11 =>
              wp6_mVecSzDOff_lift a11 fun _ _ a12 =>
              wp6_cAdopt_mono a12 (fun _ _ hx => hx) fun _ _ a13 =>
              wp6_mVecSzD_lift a13 fun _ _ a14 =>
              wp6_cAdopt_mono a14 (fun _ _ hx => hx) fun _ _ a15 =>
              wp6_cAdopt_mono a15 (fun _ _ hx => hx) fun _ _ ⟨nu, hU⟩ =>
                ⟨nu, p2UiLoop_kmono_s10 (fun _ hA =>
                  p2AfterUi_kmono_s10 (fun _ _ hN => ih hN) hA) hU⟩) hPi⟩

private theorem lkIndPushExpVoidList_mono_s10 {rt dst : BitVec 64} {Keep : Mem 64 → Prop} :
    ∀ {xs : List (BitVec 64)} {mx : Mem 64} {P1 P2 : Post tyExpV},
      (∀ r m', P1 r m' → P2 r m') →
      lkIndPushExpVoidList rt dst Keep xs mx P1 →
      lkIndPushExpVoidList rt dst Keep xs mx P2 := by
  intro xs
  induction xs with
  | nil => intro mx P1 P2 hi ⟨hk0, hq0⟩; exact ⟨hk0, hi _ _ hq0⟩
  | cons _ _ ih =>
    intro mx P1 P2 hi ⟨hk0, hp0⟩
    refine ⟨hk0, lkCps_mono lkIndObjVecPushBorrowed_mono_s10 hp0 fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hok0 : ok = 0#32
    · rw [ite_eq_left hok0] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hok0] at h1 ⊢; exact ih hi h1

private theorem lkAddIndCollectMinorsChain_mono_s10 {rt msDst : BitVec 64} {Keep : Mem 64 → Prop} :
    ∀ {mls : List (List (BitVec 64))} {mx : Mem 64} {P1 P2 : Post tyExpV},
      (∀ r m', P1 r m' → P2 r m') →
      lkAddIndCollectMinorsChain rt msDst Keep mls mx P1 →
      lkAddIndCollectMinorsChain rt msDst Keep mls mx P2 := by
  intro mls
  induction mls with
  | nil => intro mx P1 P2 hi ⟨hk0, hq0⟩; exact ⟨hk0, hi _ _ hq0⟩
  | cons _ _ ih =>
    intro mx P1 P2 hi ⟨hk0, hp0⟩
    refine ⟨hk0, lkIndPushExpVoidList_mono_s10 (fun ⟨ok, err, ⟨⟩⟩ m1 h1 => ?_) hp0⟩
    dsimp only at h1 ⊢
    cases ok
    · simp only [↓reduceIte] at h1 ⊢; exact hi _ _ h1
    · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢; exact ih hi h1

public section

/-! ## 1. Stage 10 Compiled Loop Walkers (`lkAddIndMkRecInfosSpec` on `lkIndPreK 36`) -/

/-- Compiled Stage-10 `LkIndRecInfo` array-init loop walker (`lkAddIndMkRecInfosInit`):
walks `k = 0 .. M - 1` proving at exit (`k.ult M = false`) that `k = M` and `InitInv M m` holds! -/
theorem sfIndStage10_initLoop_sem {Γc : Env} {self : BitVec 64} {M : Nat}
    {onDone1 onDone2 : Mem 64 → Prop} {InitInv : Nat → Mem 64 → Prop}
    (hMfit : M < 2 ^ 64)
    (hDone : ∀ {m}, InitInv M m → onDone1 m → onDone2 m)
    (hStep : ∀ {k : Nat} {m : Mem 64} {K : Mem 64 → Prop},
      k < M → InitInv k m →
      (Env.InductiveWp6.mRd64 (self + 152#64) fun r1 =>
       Env.InductiveWp6.mWr64 (r1 + BitVec.ofNat 64 k * 64#64) 1#64 <|
       mRecWr self (BitVec.ofNat 64 k) 8#64 1#64 <|
       Env.InductiveWp6.mRd64 (self + 152#64) fun r3 =>
         Env.InductiveWp6.cCall0 Γc "lk_ind_objvec_init" ty1
           (r3 + BitVec.ofNat 64 k * 64#64 + 16#64, ()) <|
       Env.InductiveWp6.mRd64 (self + 152#64) fun r4 =>
         Env.InductiveWp6.cCall0 Γc "lk_ind_objvec_init" ty1
           (r4 + BitVec.ofNat 64 k * 64#64 + 40#64, ()) K) m →
      (Env.InductiveWp6.mRd64 (self + 152#64) fun r1 =>
       Env.InductiveWp6.mWr64 (r1 + BitVec.ofNat 64 k * 64#64) 1#64 <|
       mRecWr self (BitVec.ofNat 64 k) 8#64 1#64 <|
       Env.InductiveWp6.mRd64 (self + 152#64) fun r3 =>
         Env.InductiveWp6.cCall0 Γc "lk_ind_objvec_init" ty1
           (r3 + BitVec.ofNat 64 k * 64#64 + 16#64, ()) <|
       Env.InductiveWp6.mRd64 (self + 152#64) fun r4 =>
         Env.InductiveWp6.cCall0 Γc "lk_ind_objvec_init" ty1
           (r4 + BitVec.ofNat 64 k * 64#64 + 40#64, ())
           (fun m' => K m' ∧ InitInv (k + 1) m')) m) :
    ∀ {nk k : Nat} {m : Mem 64},
      k ≤ M → InitInv k m →
      lkAddIndMkRecInfosInit Γc self (BitVec.ofNat 64 M) onDone1 nk (BitVec.ofNat 64 k) m →
      lkAddIndMkRecInfosInit Γc self (BitVec.ofNat 64 M) onDone2 nk (BitVec.ofNat 64 k) m := by
  intro nk
  induction nk with
  | zero => intro _ _ _ _ h; exact False.elim h
  | succ _ ih =>
    intro k m hle hInv hL
    dsimp only [lkAddIndMkRecInfosInit] at hL ⊢
    by_cases hlt : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 M) = false
    · rw [ite_eq_left hlt] at hL ⊢
      have hge := bv64_ult_false_ge_s10 hlt
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hMfit, Nat.mod_eq_of_lt (by omega)] at hge
      have hkEq : k = M := by omega
      subst hkEq
      exact hDone hInv hL
    · rw [ite_eq_right hlt] at hL ⊢
      have hltT : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 M) = true := by
        cases h : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 M)
        · exact absurd h hlt
        · rfl
      have hkLt := bv64_ult_true_lt_s10 hltT
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hMfit, Nat.mod_eq_of_lt (by omega)] at hkLt
      have hAdd : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) :=
        bv64_ofNat_add1_s10 (by omega)
      rw [hAdd] at hL ⊢
      have h1 := hStep hkLt hInv hL
      exact wp6_mRd64_lift h1 fun _ _ h2 => wp6_mWr64_lift h2 fun _ h3 =>
        wp6_mRecWr_lift h3 fun _ h4 => wp6_mRd64_lift h4 fun _ _ h5 =>
        wp6_cCall0_mono h5 fun _ h6 => wp6_mRd64_lift h6 fun _ _ h7 =>
        wp6_cCall0_mono h7 fun _ ⟨hNextL, hNextI⟩ => ih (by omega) hNextI hNextL

/-- Compiled Stage-10 Pass-1 loop walker (`lkAddIndMkRecInfosP1`): walks `dIdx = 0 .. M - 1`
building index fvars, major premise, and motive `cfv` for every inductive type! -/
theorem sfIndStage10_p1Loop_sem {Γc : Env} {rt self nmT nmMot ihStr : BitVec 64} {M : Nat}
    {Q : Post tyExpV} {onDone1 onDone2 : Mem 64 → Prop} {P1Inv : Nat → Mem 64 → Prop}
    (hMfit : M < 2 ^ 64)
    (hDone : ∀ {m}, P1Inv M m → onDone1 m → onDone2 m)
    (hStep : ∀ {d : Nat} {m : Mem 64} {Knext : Mem 64 → Prop},
      d < M → P1Inv d m →
      (mIndAt self (BitVec.ofNat 64 d) fun it =>
       Env.InductiveWp6.cCall1 Γc "lk_indtype_type" ty1 i64 (it, ()) fun ity =>
       cWhnf Γc rt self ity
         (fun e => Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] fun m' => Q (false, e, ()) m')
         fun t0 m1 => ∃ np : Nat,
           lkAddIndMkRecInfosP1Pi Γc rt self (BitVec.ofNat 64 d)
             (fun e tCur => Env.InductiveWp6.cDec Γc rt tCur
               (Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] fun m' => Q (false, e, ()) m'))
             (fun tEnd => lkAddIndMkRecInfosP1Tail Γc rt self (BitVec.ofNat 64 M) nmT nmMot ihStr
               (BitVec.ofNat 64 d) tEnd Q Knext)
             np t0 0#64 m1) m →
      (mIndAt self (BitVec.ofNat 64 d) fun it =>
       Env.InductiveWp6.cCall1 Γc "lk_indtype_type" ty1 i64 (it, ()) fun ity =>
       cWhnf Γc rt self ity
         (fun e => Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] fun m' => Q (false, e, ()) m')
         fun t0 m1 => ∃ np : Nat,
           lkAddIndMkRecInfosP1Pi Γc rt self (BitVec.ofNat 64 d)
             (fun e tCur => Env.InductiveWp6.cDec Γc rt tCur
               (Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] fun m' => Q (false, e, ()) m'))
             (fun tEnd => lkAddIndMkRecInfosP1Tail Γc rt self (BitVec.ofNat 64 M) nmT nmMot ihStr
               (BitVec.ofNat 64 d) tEnd Q (fun mx => Knext mx ∧ P1Inv (d + 1) mx))
             np t0 0#64 m1) m) :
    ∀ {n1 d : Nat} {m : Mem 64},
      d ≤ M → P1Inv d m →
      lkAddIndMkRecInfosP1 Γc rt self (BitVec.ofNat 64 M) nmT nmMot ihStr Q onDone1 n1
        (BitVec.ofNat 64 d) m →
      lkAddIndMkRecInfosP1 Γc rt self (BitVec.ofNat 64 M) nmT nmMot ihStr Q onDone2 n1
        (BitVec.ofNat 64 d) m := by
  intro n1
  induction n1 with
  | zero => intro _ _ _ _ h; exact False.elim h
  | succ _ ih =>
    intro d m hle hInv hL
    dsimp only [lkAddIndMkRecInfosP1] at hL ⊢
    by_cases hlt : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 M) = false
    · rw [ite_eq_left hlt] at hL ⊢
      have hge := bv64_ult_false_ge_s10 hlt
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hMfit, Nat.mod_eq_of_lt (by omega)] at hge
      have hdEq : d = M := by omega
      subst hdEq
      exact hDone hInv hL
    · rw [ite_eq_right hlt] at hL ⊢
      have hltT : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 M) = true := by
        cases h : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 M)
        · exact absurd h hlt
        · rfl
      have hdLt := bv64_ult_true_lt_s10 hltT
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hMfit, Nat.mod_eq_of_lt (by omega)] at hdLt
      have hAdd : BitVec.ofNat 64 d + 1#64 = BitVec.ofNat 64 (d + 1) :=
        bv64_ofNat_add1_s10 (by omega)
      rw [hAdd] at hL ⊢
      have h1 := hStep hdLt hInv hL
      exact wp6_mArrAt_lift h1 fun _ h2 =>
        wp6_cCall1_mono (b := i64) h2 fun _ _ h3 =>
        wp6_cTryE_mono h3 (fun _ _ hx => hx) fun _ _ ⟨np, hPi⟩ =>
          ⟨np, p1Pi_kmono_s10 (fun _ _ hT =>
            p1Tail_kmono_s10 (fun _ ⟨hNextL, hNextI⟩ => ih (by omega) hNextI hNextL) hT) hPi⟩

/-- Compiled Stage-10 Pass-2 loop walker (`lkAddIndMkRecInfosP2`): walks `dIdx = 0 .. M - 1`
building minor premises for every constructor, proving at exit (`dIdx.ult M = false`) that
`dIdx = M` and `InvPost m'` holds after freeing `[ihStr, nmMot, nmT]`! -/
theorem sfIndStage10_p2Loop_sem {Γc : Env} {rt self nmT nmMot ihStr : BitVec 64} {M : Nat}
    {Q : Post tyExpV} {P2Inv : Nat → Mem 64 → Prop} {InvPost : Mem 64 → Prop}
    (hMfit : M < 2 ^ 64)
    (hExit : ∀ {m K}, P2Inv M m →
      Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] K m →
      Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] (fun m' => K m' ∧ InvPost m') m)
    (hStep : ∀ {d : Nat} {m : Mem 64} {Knext : Mem 64 → Prop},
      d < M → P2Inv d m →
      (mIndAt self (BitVec.ofNat 64 d) fun it => cIndName Γc it fun indNm =>
       cIndCtors Γc it fun cs0 m1 => ∃ nc : Nat,
         lkAddIndMkRecInfosP2Ctor Γc rt self ihStr (BitVec.ofNat 64 d) indNm
           (fun e => Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] fun m' =>
             Q (false, e, ()) m')
           Knext nc cs0 m1) m →
      (mIndAt self (BitVec.ofNat 64 d) fun it => cIndName Γc it fun indNm =>
       cIndCtors Γc it fun cs0 m1 => ∃ nc : Nat,
         lkAddIndMkRecInfosP2Ctor Γc rt self ihStr (BitVec.ofNat 64 d) indNm
           (fun e => Env.InductiveWp6.cDecs Γc rt [ihStr, nmMot, nmT] fun m' =>
             Q (false, e, ()) m' ∧ (false = true → InvPost m'))
           (fun mx => Knext mx ∧ P2Inv (d + 1) mx) nc cs0 m1) m) :
    ∀ {n2 d : Nat} {m : Mem 64},
      d ≤ M → P2Inv d m →
      lkAddIndMkRecInfosP2 Γc rt self (BitVec.ofNat 64 M) nmT nmMot ihStr Q n2
        (BitVec.ofNat 64 d) m →
      lkAddIndMkRecInfosP2 Γc rt self (BitVec.ofNat 64 M) nmT nmMot ihStr
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
        n2 (BitVec.ofNat 64 d) m := by
  intro n2
  induction n2 with
  | zero => intro _ _ _ _ h; exact False.elim h
  | succ _ ih =>
    intro d m hle hInv hL
    dsimp only [lkAddIndMkRecInfosP2] at hL ⊢
    by_cases hlt : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 M) = false
    · rw [ite_eq_left hlt] at hL ⊢
      have hge := bv64_ult_false_ge_s10 hlt
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hMfit, Nat.mod_eq_of_lt (by omega)] at hge
      have hdEq : d = M := by omega
      subst hdEq
      exact wp6_cDecs_mono (hExit hInv hL) fun _ ⟨hq, hp⟩ => ⟨hq, fun _ => hp⟩
    · rw [ite_eq_right hlt] at hL ⊢
      have hltT : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 M) = true := by
        cases h : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 M)
        · exact absurd h hlt
        · rfl
      have hdLt := bv64_ult_true_lt_s10 hltT
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hMfit, Nat.mod_eq_of_lt (by omega)] at hdLt
      have hAdd : BitVec.ofNat 64 d + 1#64 = BitVec.ofNat 64 (d + 1) :=
        bv64_ofNat_add1_s10 (by omega)
      rw [hAdd] at hL ⊢
      have h1 := hStep hdLt hInv hL
      exact wp6_mArrAt_lift h1 fun _ h2 =>
        wp6_cCall1_mono (b := i64) h2 fun _ _ h3 =>
        wp6_cCall1_mono (b := i64) h3 fun _ _ ⟨nc, hC⟩ =>
          ⟨nc, p2Ctor_kmono_s10 (fun _ ⟨hNextL, hNextI⟩ => ih (by omega) hNextI hNextL) hC⟩

/-- Stage-10 semantic bundle wiring `sfIndStage10_mkRecInfos_alloc_frame` (`MR 108`) with
`sfIndStage10_initLoop_sem`, `sfIndStage10_p1Loop_sem`, and `sfIndStage10_p2Loop_sem`! -/
structure SfIndStage10LoopCtx (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (rt self : BitVec 64) (M : Nat) (InvPre InvPost : Mem 64 → Prop) : Prop where
  M_fit : M < 2 ^ 64
  entry_alloc : ∀ {m}, InvPre m →
    ∃ (oldRecPtr oldRecLen : BitVec 64) (P : Mem 64 → Prop),
      (∃ Rm, (cell64 (self + 176#64) (BitVec.ofNat 64 M) ⋆ Rm) m) ∧
      (∀ K : BitVec 64 → Mem 64 → Prop,
        Env.InductiveWp6.cCall1 (lkIndPreK 36 Γext Ψ ro) "c0_mheap_malloc" ty2 i64
          (rt, BitVec.ofNat 64 M * 64#64, ()) K m →
        Env.InductiveWp6.cCall1 (lkIndPreK 36 Γext Ψ ro) "c0_mheap_malloc" ty2 i64
          (rt, BitVec.ofNat 64 M * 64#64, ())
          (fun raw m0 => K raw m0 ∧
            (raw ≠ 0#64 → (cell64 (self + 152#64) oldRecPtr ⋆
              cell64 (self + 160#64) oldRecLen ⋆ P) m0)) m) ∧
      (∀ (raw : BitVec 64) (m1 : Mem 64) (nk : Nat) (Q : Post tyExpV),
        raw ≠ 0#64 →
        (cell64 (self + 152#64) raw ⋆ cell64 (self + 160#64) (BitVec.ofNat 64 M) ⋆ P) m1 →
        lkAddIndMkRecInfosInit (lkIndPreK 36 Γext Ψ ro) self (BitVec.ofNat 64 M)
          (lkAddIndMkRecInfosAfterInit (lkIndPreK 36 Γext Ψ ro) rt self (BitVec.ofNat 64 M) Q)
          nk 0#64 m1 →
        lkAddIndMkRecInfosInit (lkIndPreK 36 Γext Ψ ro) self (BitVec.ofNat 64 M)
          (lkAddIndMkRecInfosAfterInit (lkIndPreK 36 Γext Ψ ro) rt self (BitVec.ofNat 64 M)
            (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m')))
          nk 0#64 m1)

/-- **Stage 10 `ok = true` Heap-Denotation Discharger (`sfIndStage10_mkRecInfos_ok_sem`)**:
discharges `LkIndLoopOkSpec (lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro))` directly via
`MR 108`'s `sfIndStage10_mkRecInfos_alloc_frame`! -/
theorem sfIndStage10_mkRecInfos_ok_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self : BitVec 64} {M : Nat} {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage10LoopCtx Γext Ψ ro rt self M InvPre InvPost) :
    LkIndLoopOkSpec (lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro))
      rt self InvPre InvPost := by
  rcases ctx with ⟨_, hEntry⟩
  intro m Q hPre hSpec
  obtain ⟨oldPtr, oldLen, P, hM, hAlloc, hInitOk⟩ := hEntry hPre
  exact sfIndStage10_mkRecInfos_alloc_frame hM hAlloc
    (fun raw m1 nk hr0 hP hIn => hInitOk raw m1 nk Q hr0 hP hIn)
    (fun _ hq => ⟨hq, fun hf => by cases hf⟩) hSpec

/-- **Stage 10 Full Compiled Stage Discharger (`sfIndStage10_mkRecInfos_stage_sem`)**:
upgrades `sfIndStage10_mkRecInfos_ok_sem` via `MR 108`'s `sfIndStage10_mkRecInfos_compiled` into
full `LkIndLoopStageSpec` (with unconditional `ok = false → err ≠ 0#32`). -/
theorem sfIndStage10_mkRecInfos_stage_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {rt self : BitVec 64} {M : Nat} {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage10LoopCtx Γext Ψ ro rt self M InvPre InvPost) :
    LkIndLoopStageSpec (lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro))
      rt self InvPre InvPost :=
  sfIndStage10_mkRecInfos_compiled hΨm (sfIndStage10_mkRecInfos_ok_sem ctx)

/-! ## 2. Compiled `collect_Cs` & `collect_minor_premises` Exact Count Walkers -/

/-- Compiled `lkIndPushExpVoidList` exact count walker: proves on `ok = true` that pushing `xs`
into `dst` advances `dst`'s `lkIndObjVecMem` size from `sz0` to `sz0 + xs.length`! -/
theorem sfIndStage10_pushExpVoidList_sem {rt dst : BitVec 64} {Keep : Mem 64 → Prop}
    (hIncPres : ∀ {o d s c m} {K : Post []},
      (∃ R, (lkIndObjVecMem dst d s c ⋆ R) m) →
      lkCps lkIncSpec (o, ()) K m →
      lkCps lkIncSpec (o, ()) (fun () m1 => K () m1 ∧
        ∃ Rp, (lkIndObjVecMem dst d s c ⋆ Rp) m1) m) :
    ∀ {xs : List (BitVec 64)} {sz0 : BitVec 64} {m : Mem 64} {Q : Post tyExpV},
      (∃ d c R, (lkIndObjVecMem dst d sz0 c ⋆ R) m) →
      lkIndPushExpVoidList rt dst Keep xs m Q →
      lkIndPushExpVoidList rt dst Keep xs m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = true → err = 0#32 ∧
            ∃ d' c' R', (lkIndObjVecMem dst d' (sz0 + BitVec.ofNat 64 xs.length) c' ⋆ R') m')) := by
  intro xs
  induction xs with
  | nil =>
    intro sz0 m Q ⟨d, c, R, hm⟩ ⟨hK, hq⟩
    refine ⟨hK, hq, fun _ => ⟨rfl, d, c, R, ?_⟩⟩
    simpa using hm
  | cons x rest ih =>
    intro sz0 m Q ⟨d, c, R, hm⟩ ⟨hK, hPush⟩
    refine ⟨hK, ?_⟩
    have hP1 := lkIndObjVecPushBorrowed_ok_step
      (fun K hInc => hIncPres ⟨R, hm⟩ hInc) hPush
    refine lkCps_mono lkIndObjVecPushBorrowed_mono_s10 hP1 fun ⟨ok, ⟨⟩⟩ m1 ⟨h1, hok⟩ => ?_
    dsimp only at h1 ⊢
    by_cases hok0 : ok = 0#32
    · rw [ite_eq_left hok0] at h1 ⊢
      exact ⟨h1, fun hf => by cases hf⟩
    · rw [ite_eq_right hok0] at h1 ⊢
      obtain ⟨_, d1, c1, R1, hm1⟩ := hok hok0
      have hRec := ih (sz0 := sz0 + 1#64) ⟨d1, c1, cell64 (d1 + sz0 * 8#64) x ⋆ R1,
        by fperm hm1⟩ h1
      have hSzEq : (sz0 + 1#64) + BitVec.ofNat 64 rest.length =
          sz0 + BitVec.ofNat 64 (rest.length + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [List.length_cons, ← hSzEq]
      exact hRec

/-- **Compiled `collect_Cs` Exact Motive-Count Walker (`sfIndStage10_collectCs_sem`)**:
unwraps `"lean__add_inductive_fn__collect_Cs"` at `lkIndPreK k` (`k ∈ {38, 39}`), pins `recLen =
vd.types.length` from `LkIndStage10RecLayout`, and proves on `ok = true` that `csDst` grows by
EXACTLY `vd.types.length` (`numMotives`)! -/
theorem sfIndStage10_collectCs_sem {k : Nat} (hk : k = 38 ∨ k = 39)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self csDst sz0 : BitVec 64} {vd : VInductDecl} {m : Mem 64} {Q : Post tyExpV}
    (hLayout : LkIndStage10RecLayout self vd m)
    (hDst : ∃ d c R, (lkIndObjVecMem csDst d sz0 c ⋆ R) m)
    (hIncPres : ∀ {o d s c mx} {K : Post []},
      (∃ R, (lkIndObjVecMem csDst d s c ⋆ R) mx) →
      lkCps lkIncSpec (o, ()) K mx →
      lkCps lkIncSpec (o, ()) (fun () m1 => K () m1 ∧
        ∃ Rp, (lkIndObjVecMem csDst d s c ⋆ Rp) m1) mx)
    (hCall : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__collect_Cs" ty3 tyExpV
      (rt, self, csDst, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__collect_Cs" ty3 tyExpV
      (rt, self, csDst, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
        (ok = true → err = 0#32 ∧
          ∃ d' c' R',
            (lkIndObjVecMem csDst d' (sz0 + BitVec.ofNat 64 vd.types.length) c' ⋆ R') m'))
      (fun _ _ _ _ => False) := by
  have hniC : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lean__add_inductive_fn__collect_Cs") = false := by
    rcases hk with rfl | rfl <;> t_kernel_rfl
  obtain ⟨Q1, hSpec, hQ1⟩ := lkIndPreK_unwrap_collect_Cs hniC hCall
  refine lkIndPreK_enter_collect_Cs hniC ?_
  rcases hSpec with ⟨recPtr, recLen, infos, hlen, hfit, hPush⟩
  rcases hLayout with ⟨recPtrL, infosL, _, RL, _, _, hfitL, hmL, _⟩
  have hKeepM : ∃ R, (cell64 (self + 152#64) recPtr ⋆ cell64 (self + 160#64) recLen ⋆
      lkIndRecInfoArray recPtr infos ⋆ R) m := by
    cases hI : infos with
    | nil => rw [hI] at hPush; exact hPush.1
    | cons _ _ => rw [hI] at hPush; exact hPush.1
  rcases hKeepM with ⟨Rk, hmK⟩
  have hLenEq : recLen = BitVec.ofNat 64 vd.types.length :=
    sfLoopCell64_agree (R1 := cell64 (self + 152#64) recPtr ⋆ lkIndRecInfoArray recPtr infos ⋆ Rk)
      (R2 := cell64 (self + 152#64) recPtrL ⋆ lkIndRecInfoArray recPtrL infosL ⋆ RL)
      (by fperm hmK) (by fperm hmL)
  subst hLenEq
  have hInfLen : infos.length = vd.types.length := by
    rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hP := sfIndStage10_pushExpVoidList_sem hIncPres hDst hPush
  refine ⟨recPtr, BitVec.ofNat 64 vd.types.length, infos, hlen, hfit, ?_⟩
  have hMapLen : (infos.map LkIndRecInfoVal.mC).length = vd.types.length := by
    rw [List.length_map, hInfLen]
  rw [hMapLen] at hP
  exact lkIndPushExpVoidList_mono_s10
    (fun ⟨ok, err, ⟨⟩⟩ m' ⟨hq1, hpost⟩ => ⟨hQ1 _ _ hq1, hpost⟩) hP

/-- Compiled `lkAddIndCollectMinorsChain` exact sum-of-lengths walker: proves on `ok = true` that
pushing all `minorLists` into `msDst` advances `msDst`'s size by exact
`(minorLists.map List.length).sum`! -/
theorem sfIndStage10_collectMinorsChain_sem {rt msDst : BitVec 64} {Keep : Mem 64 → Prop}
    (hIncPres : ∀ {o d s c mx} {K : Post []},
      (∃ R, (lkIndObjVecMem msDst d s c ⋆ R) mx) →
      lkCps lkIncSpec (o, ()) K mx →
      lkCps lkIncSpec (o, ()) (fun () m1 => K () m1 ∧
        ∃ Rp, (lkIndObjVecMem msDst d s c ⋆ Rp) m1) mx) :
    ∀ {mls : List (List (BitVec 64))} {sz0 : BitVec 64} {m : Mem 64} {Q : Post tyExpV},
      (∃ d c R, (lkIndObjVecMem msDst d sz0 c ⋆ R) m) →
      lkAddIndCollectMinorsChain rt msDst Keep mls m Q →
      lkAddIndCollectMinorsChain rt msDst Keep mls m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = true → err = 0#32 ∧
            ∃ d' c' R',
              (lkIndObjVecMem msDst d'
                (sz0 + BitVec.ofNat 64 (mls.map List.length).sum) c' ⋆ R') m')) := by
  intro mls
  induction mls with
  | nil =>
    intro sz0 m Q ⟨d, c, R, hm⟩ ⟨hK, hq⟩
    refine ⟨hK, hq, fun _ => ⟨rfl, d, c, R, ?_⟩⟩
    simpa using hm
  | cons ms rest ih =>
    intro sz0 m Q hDst ⟨hK, hPush⟩
    refine ⟨hK, ?_⟩
    have hP := sfIndStage10_pushExpVoidList_sem hIncPres hDst hPush
    refine lkIndPushExpVoidList_mono_s10 (fun ⟨ok, err, ⟨⟩⟩ m1 ⟨h1, hok⟩ => ?_) hP
    dsimp only at h1 ⊢
    cases ok
    · simp only [↓reduceIte] at h1 ⊢
      exact ⟨h1, fun hf => by cases hf⟩
    · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
      obtain ⟨_, d1, c1, R1, hm1⟩ := hok rfl
      have hRec := ih ⟨d1, c1, R1, hm1⟩ h1
      have hSumEq : (sz0 + BitVec.ofNat 64 ms.length) +
            BitVec.ofNat 64 (rest.map List.length).sum =
          sz0 + BitVec.ofNat 64 ((ms :: rest).map List.length).sum := by
        apply BitVec.eq_of_toNat_eq
        simp only [List.map_cons, List.sum_cons, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [← hSumEq]
      exact hRec

/-- **Compiled `collect_minor_premises` Exact Count Walker (`sfIndStage10_collectMinors_sem`)**:
unwraps `"lean__add_inductive_fn__collect_minor_premises"` at `lkIndPreK k` (`k ∈ {38, 39}`),
pins `recLen = vd.types.length`, and proves on `ok = true` that `msDst` grows by the exact total
number of collected minor premises across all `vd.types`! -/
theorem sfIndStage10_collectMinors_sem {k : Nat} (hk : k = 38 ∨ k = 39)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self msDst sz0 : BitVec 64} {vd : VInductDecl} {m : Mem 64} {Q : Post tyExpV}
    (hLayout : LkIndStage10RecLayout self vd m)
    (hDst : ∃ d c R, (lkIndObjVecMem msDst d sz0 c ⋆ R) m)
    (hIncPres : ∀ {o d s c mx} {K : Post []},
      (∃ R, (lkIndObjVecMem msDst d s c ⋆ R) mx) →
      lkCps lkIncSpec (o, ()) K mx →
      lkCps lkIncSpec (o, ()) (fun () m1 => K () m1 ∧
        ∃ Rp, (lkIndObjVecMem msDst d s c ⋆ Rp) m1) mx)
    (hCall : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__collect_minor_premises" ty3 tyExpV
      (rt, self, msDst, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__collect_minor_premises" ty3 tyExpV
      (rt, self, msDst, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
        (ok = true → err = 0#32 ∧
          ∃ (minorLists : List (List (BitVec 64))) (d' c' : BitVec 64) (R' : Mem 64 → Prop),
            minorLists.length = vd.types.length ∧
            (lkIndObjVecMem msDst d'
              (sz0 + BitVec.ofNat 64 (minorLists.map List.length).sum) c' ⋆ R') m'))
      (fun _ _ _ _ => False) := by
  have hniM : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lean__add_inductive_fn__collect_minor_premises") = false := by
    rcases hk with rfl | rfl <;> t_kernel_rfl
  obtain ⟨Q1, hSpec, hQ1⟩ := lkIndPreK_unwrap_collect_minors hniM hCall
  refine lkIndPreK_enter_collect_minors hniM ?_
  rcases hSpec with ⟨recPtr, recLen, infos, minorLists, hlenI, hlenM, hfit, hEach, hCh⟩
  rcases hLayout with ⟨recPtrL, infosL, _, RL, _, _, hfitL, hmL, _⟩
  have hKeepM : ∃ R, (cell64 (self + 152#64) recPtr ⋆ cell64 (self + 160#64) recLen ⋆
      lkIndRecInfoArray recPtr infos ⋆ R) m := by
    cases minorLists with
    | nil => rcases hCh.1 with ⟨Rk, hmK, _⟩; exact ⟨Rk, hmK⟩
    | cons _ _ => rcases hCh.1 with ⟨Rk, hmK, _⟩; exact ⟨Rk, hmK⟩
  rcases hKeepM with ⟨Rk, hmK⟩
  have hLenEq : recLen = BitVec.ofNat 64 vd.types.length :=
    sfLoopCell64_agree (R1 := cell64 (self + 152#64) recPtr ⋆ lkIndRecInfoArray recPtr infos ⋆ Rk)
      (R2 := cell64 (self + 152#64) recPtrL ⋆ lkIndRecInfoArray recPtrL infosL ⋆ RL)
      (by fperm hmK) (by fperm hmL)
  subst hLenEq
  have hMlen : minorLists.length = vd.types.length := by
    rw [hlenM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hC := sfIndStage10_collectMinorsChain_sem hIncPres hDst hCh
  refine ⟨recPtr, BitVec.ofNat 64 vd.types.length, infos, minorLists, hlenI, hlenM, hfit, hEach, ?_⟩
  exact lkAddIndCollectMinorsChain_mono_s10 (fun ⟨ok, err, ⟨⟩⟩ m' ⟨hq1, hpost⟩ =>
    ⟨hQ1 _ _ hq1, fun hok =>
      let ⟨herr, d', c', R', hm'⟩ := hpost hok
      ⟨herr, minorLists, d', c', R', hMlen, hm'⟩⟩) hC

end

/-! ## 3. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 sfIndStage10_initLoop_sem
#assert_std3 sfIndStage10_p1Loop_sem
#assert_std3 sfIndStage10_p2Loop_sem
#assert_std3 SfIndStage10LoopCtx
#assert_std3 sfIndStage10_mkRecInfos_ok_sem
#assert_std3 sfIndStage10_mkRecInfos_stage_sem
#assert_std3 sfIndStage10_pushExpVoidList_sem
#assert_std3 sfIndStage10_collectCs_sem
#assert_std3 sfIndStage10_collectMinorsChain_sem
#assert_std3 sfIndStage10_collectMinors_sem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt10
