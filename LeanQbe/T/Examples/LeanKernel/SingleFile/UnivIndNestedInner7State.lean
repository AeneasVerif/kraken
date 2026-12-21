/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base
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
# Wave-E6 Nested Inner-7 State: `lk_ind_check_no_nested_aux` & `320`-B State Split
(`SingleFile/UnivIndNestedInner7State`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
direct compiled walkers for `SfNestedInner7`:

1. **`sfPsetStk_init_pres` & Full Direct `lk_ind_check_no_nested_aux` Walker**:
   - `sfPsetStk_init_pres`: walks `c0MheapMallocSpec(24)` → `Env.Spec.lkPsetInitSpec` →
     `c0MheapMallocSpec(512)` (including OOM cleanup) into `SfPsetStkInv`.
   - `lkNestedPushChildren_pres_stkInv`, `lkNestedFindLoop_pres_stkInv`,
     `lkIndCheckNoNestedAuxSpec_pres`, and `lkIndPre8_noNested_pres`: walk ALL of real compiled
     `lkIndCheckNoNestedAuxSpec` on `lkIndPreK 8`/`6` (`lkIndMkAsciiNameSpec`, `lkNestedPredCps`,
     `lkNestedPushChildren`, `lkNestedFindLoop` full fuel induction, `lkNestedLoopExit`, and fresh
     `pfx`/`s` `lkDecCoreSpec`).
2. **Exact `320`-Byte Split (`sfRegion320_to_nestedState`)**:
   - Exact converse of `sfNestedState320_to_region`: splits `region st 320` into the `14` header
     fields (`st+0..120`, with `st+48` as `region (st+48) 24` for `lk_lctx_init`) and all `8`
     `24`-byte `LkIndObjVec` regions (`st+128..296`) for `lk_nested_state_new`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7State

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3 LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5 LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
  (lkNestedStateNewSpec lkNestedStateNewAfterSafety lkNestedStateNewLoop)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndNestedInner7State leaked arch imports: {arch.toList}"

/-! ## 0. Private Monotonicity & Read-Only Spec Helpers -/

private theorem lkObjTagSpec_pres_ro_s {o : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} (hP : P m) (h : lkObjTagSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkObjTagSpec (o, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact ⟨h, hP, rfl⟩
  · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hq, hP, rfl⟩

private theorem lkCtorGetSpec_pres_ro_s {o : BitVec 64} {i : BitVec 32} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post ty1} (hP : P m)
    (h : lkCtorGetSpec (o, i, ()) m Q (fun _ _ _ _ => False)) :
    lkCtorGetSpec (o, i, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m) (fun _ _ _ _ => False) := by
  rcases h with ⟨v, R, hm, hq⟩; exact ⟨v, R, hm, hq, hP, rfl⟩

private theorem lkIsLikelyUnsharedSpec_pres_ro_s {o : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} (hP : P m)
    (h : lkIsLikelyUnsharedSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkIsLikelyUnsharedSpec (o, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m)
      (fun _ _ _ _ => False) := by
  dsimp only [lkIsLikelyUnsharedSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact ⟨h, hP, rfl⟩
  · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hq, hP, rfl⟩

private theorem lkNameIsPrefixOfSpec_pres_ro_s {pool p n : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} (hP : P m)
    (h : lkNameIsPrefixOfSpec (pool, p, n, ()) m Q (fun _ _ _ _ => False)) :
    lkNameIsPrefixOfSpec (pool, p, n, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m)
      (fun _ _ _ _ => False) := by
  rcases h with ⟨NatAt, np, nn, hc, hd, hp, hn, hq⟩
  exact ⟨NatAt, np, nn, hc, hd, hp, hn, hq, hP, rfl⟩

private theorem lkObjTagSpec_mono_s : SpecMono lkObjTagSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkObjTagSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩

private theorem lkCtorGetSpec_mono_s : SpecMono lkCtorGetSpec := by
  rintro ⟨o, i, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkIsLikelyUnsharedSpec_mono_s : SpecMono lkIsLikelyUnsharedSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkIsLikelyUnsharedSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩

private theorem lkNameIsPrefixOfSpec_mono_s : SpecMono lkNameIsPrefixOfSpec := by
  rintro ⟨pool, p, n, ⟨⟩⟩ m Q1 Q2 _ _ ⟨NatAt, np, nn, hc, hd, hp, hn, hq⟩ hi
  exact ⟨NatAt, np, nn, hc, hd, hp, hn, hi _ _ hq⟩

private theorem lkNestedPredCps_mono_s {pool pfx cur : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Bool → Mem 64 → Prop}
    (h : lkNestedPredCps pool pfx cur Q1 m) (hi : ∀ b m', Q1 b m' → Q2 b m') :
    lkNestedPredCps pool pfx cur Q2 m := by
  dsimp only [lkNestedPredCps] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono_s h fun ⟨t, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases ht : t = 4#32 ∨ t = 11#32
  · rw [ite_eq_left ht] at h1 ⊢
    exact lkCps_mono lkCtorGetSpec_mono_s h1 fun _ _ h2 =>
      lkCps_mono lkNameIsPrefixOfSpec_mono_s h2 fun _ _ h3 => hi _ _ h3
  · rw [ite_eq_right ht] at h1 ⊢; exact hi _ _ h1

private theorem lkNestedPredCps_pres_ro_s {pool pfx cur : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} {Qhit : Bool → Mem 64 → Prop} (hP : P m)
    (h : lkNestedPredCps pool pfx cur Qhit m) :
    lkNestedPredCps pool pfx cur (fun b m' => Qhit b m' ∧ P m' ∧ m' = m) m := by
  dsimp only [lkNestedPredCps] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono_s (lkObjTagSpec_pres_ro_s hP h) ?_
  rintro ⟨t, ⟨⟩⟩ m1 ⟨h1, hP1, rfl⟩; dsimp only at h1 ⊢
  by_cases ht : t = 4#32 ∨ t = 11#32
  · rw [ite_eq_left ht] at h1 ⊢
    refine lkCps_mono lkCtorGetSpec_mono_s (lkCtorGetSpec_pres_ro_s hP1 h1) ?_
    rintro ⟨nm, ⟨⟩⟩ m2 ⟨h2, hP2, rfl⟩
    exact lkNameIsPrefixOfSpec_pres_ro_s hP2 h2
  · rw [ite_eq_right ht] at h1 ⊢; exact ⟨h1, hP1, rfl⟩

private theorem c0MheapMallocSpec_mono_s : SpecMono c0MheapMallocSpec := by
  rintro ⟨rt, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hm, hk⟩ hi
  exact ⟨regs, live, R, hm, fun p m' hp => hi _ _ (hk p m' hp)⟩

private theorem c0MheapReallocSpec_mono_s : SpecMono c0MheapReallocSpec := by
  rintro ⟨rt, p, sz, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [c0MheapReallocSpec] at h ⊢
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h ⊢; exact c0MheapMallocSpec_mono_s _ _ _ _ _ _ h hi
  · rw [ite_eq_right hp] at h ⊢
    rcases h with ⟨regs, live, R, oc, bs, hl, hb, hm, hk⟩
    refine ⟨regs, live, R, oc, bs, hl, hb, hm, ?_⟩
    by_cases hsz : sz = 0#64
    · rw [ite_eq_left hsz] at hk ⊢; exact fun r' m' hg hm' => hi _ _ (hk r' m' hg hm')
    · rw [ite_eq_right hsz] at hk ⊢; exact fun p' m' hp' => hi _ _ (hk p' m' hp')

private theorem c0MheapFreeSpec_mono_s : SpecMono c0MheapFreeSpec := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hbr⟩ hi
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => hi _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨c, hl, hm, hk⟩; exact ⟨c, hl, hm, fun r' m' hg hm' => hi _ _ (hk r' m' hg hm')⟩

private theorem lkPsetDestroySpec_mono_s : SpecMono lkPsetDestroySpec := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, es, c, l, R, hbr⟩ hi
  refine ⟨regs, live, es, c, l, R, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => hi _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right he] at hbr ⊢
    rcases hbr with ⟨ec, hl, hm, hk⟩
    exact ⟨ec, hl, hm, fun r' m' hg hm' => hi _ _ (hk r' m' hg hm')⟩

private theorem lkPsetInsertStrongSpec_mono_s : SpecMono lkPsetInsertStrongSpec := by
  rintro ⟨rt, s, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, es, c, l, xs, ac, R, h1, h2, hm, hk⟩ hi
  refine ⟨regs, live, es, c, l, xs, ac, R, h1, h2, hm, ?_⟩
  by_cases hh : es ≠ 0#64 ∧
      Runtime.ProofsContainers2.lkPsetProbeAux xs (c - 1#64) a b
        (lkHashPair a b &&& (c - 1#64)) c.toNat = true
  · rw [ite_eq_left hh] at hk ⊢; exact hi _ _ hk
  · rw [ite_eq_right hh] at hk ⊢; exact fun r m' hr => hi _ _ (hk r m' hr)

private theorem lkPsetInitSpecE_mono_s : SpecMono Env.Spec.lkPsetInitSpec := by
  rintro ⟨s, ⟨⟩⟩ m Q1 Q2 _ _ ⟨R, hm, hk⟩ hi; exact ⟨R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

private theorem lkDecCoreSpec_mono_s : SpecMono lkDecCoreSpec := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with (hD | hU) | hNf
  · left; left
    rcases hD with ⟨H_h, H_p, F, hInv, hbr⟩; refine ⟨H_h, H_p, F, hInv, ?_⟩
    rcases hbr with ⟨po, hp, hq⟩ | ⟨hc, hk⟩ | ⟨eo, H', ms, h1, h2, h3, h4, hk⟩
    · exact Or.inl ⟨po, hp, hi _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hc, fun m' hd hm' => hi _ _ (hk m' hd hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, H', ms, h1, h2, h3, h4, fun m' hd hm' => hi _ _ (hk m' hd hm')⟩)
  · left; right
    rcases hU with ⟨H_h, H_p, F, hInv, hbr⟩; refine ⟨H_h, H_p, F, hInv, ?_⟩
    rcases hbr with ⟨po, hp, hq⟩ | ⟨hc, hk⟩ | ⟨eo, stp, PH, h1, h2, h3, hk⟩
    · exact Or.inl ⟨po, hp, hi _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hc, fun m' hm' => hi _ _ (hk m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, stp, PH, h1, h2, h3, fun H' m' hP hm' => hi _ _ (hk H' m' hP hm')⟩)
  · right; dsimp only [lkDecNonFreeSpec] at hNf ⊢
    by_cases hsc : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hsc] at hNf ⊢; exact hi _ _ hNf
    · rw [ite_eq_right hsc] at hNf ⊢
      rcases hNf with ⟨hdr, R, hnl, hm, hk⟩
      exact ⟨hdr, R, hnl, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

private theorem sfSlotArrUpdate_pres_stkInv {rt ps stk : BitVec 64}
    {regs0 : List RegionEntry} {liveBase : AllocMap} {mFixed m : Mem 64}
    {slots slots' : List (BitVec 64 × BitVec 64)} {R0 : Mem 64 → Prop} {K : Mem 64 → Prop}
    {minB : Nat}
    (hLenEq : slots'.length = slots.length) (hFit : slots.length * 16 ≤ 2 ^ 64)
    (hInv : SfPsetStkInv rt regs0 liveBase mFixed ps stk m)
    (hCapB : ∃ regs live stkCap R, minB ≤ stkCap ∧ stkCap ≤ 2 ^ 64 ∧
      live stk = some stkCap ∧ (MultiHeapInv rt regs live ⋆ R) m)
    (hMinEq : slots.length * 16 ≤ minB)
    (hmArr : (lkPair64Arr stk slots ⋆ R0) m)
    (hCont : ∀ m', (lkPair64Arr stk slots' ⋆ R0) m' → K m') :
    ∃ R1 : Mem 64 → Prop, (lkPair64Arr stk slots ⋆ R1) m ∧
      ∀ m', (lkPair64Arr stk slots' ⋆ R1) m' →
        K m' ∧ SfPsetStkInv rt regs0 liveBase mFixed ps stk m' ∧
        ∃ regs live stkCap R, minB ≤ stkCap ∧ stkCap ≤ 2 ^ 64 ∧
          live stk = some stkCap ∧ (MultiHeapInv rt regs live ⋆ R) m' := by
  rcases hInv with ⟨regs, entries, pCap, pLen, pAlloc, psCap, stkCap,
    hGeom, hpsNe, hstkNe, hpsStk, hlp, hls, h24, hpsFit, he0, heNe, hmInv⟩
  dsimp only at hmInv
  obtain ⟨rC, lC, scC, RC, hleC, hfitC, hlC, hmC⟩ := hCapB
  let liveI : AllocMap :=
    if entries = 0#64 then (liveBase.insert ps psCap).insert stk stkCap
    else ((liveBase.insert ps psCap).insert stk stkCap).insert entries pAlloc
  obtain ⟨_, hmCEq, _⟩ := sep_tighten_r hmC
  obtain ⟨_, hmIEq, _⟩ := sep_tighten_r (by fperm hmInv : (MultiHeapInv rt regs liveI ⋆ _) m)
  obtain ⟨_, hlEq, _⟩ := multiHeapInv_det_split hmCEq hmIEq
  have hScEq : scC = stkCap := by
    have hS : liveI stk = some stkCap := by
      dsimp only [liveI]
      by_cases h0 : entries = 0#64
      · rw [ite_eq_left h0]; simp [AllocMap.insert]
      · rw [ite_eq_right h0]; simp [AllocMap.insert, (heNe h0).2.1.symm]
    rw [hlEq] at hlC; exact Option.some.inj (hlC.symm.trans hS)
  subst hScEq
  have hmInvS : (region stk scC ⋆
      (MultiHeapInv rt regs liveI ⋆ lkPsetHdrMem ps entries pCap pLen ⋆
        region (ps + 24#64) (psCap - 24) ⋆
        (if entries = 0#64 then emp else region entries pAlloc) ⋆ Eq mFixed)) m := by fperm hmInv
  obtain ⟨mTail, mR2, hmSub, _, _, hUpd⟩ :=
    sep_same_region_sub_i7 (by omega) hfitC (fun _ h => lkPair64Arr_to_region_i7 hFit h)
      hmArr hmInvS
  refine ⟨Eq mTail ⋆ Eq mR2, hmSub, fun m' hm' => ?_⟩
  obtain ⟨hmReg', hmArr'⟩ := hUpd (lkPair64Arr stk slots') m'
    (fun _ h => by rw [← hLenEq]; exact lkPair64Arr_to_region_i7 (by omega) h) hm'
  have hS : liveI stk = some scC := by
    dsimp only [liveI]
    by_cases h0 : entries = 0#64
    · rw [ite_eq_left h0]; simp [AllocMap.insert]
    · rw [ite_eq_right h0]; simp [AllocMap.insert, (heNe h0).2.1.symm]
  exact ⟨hCont m' hmArr',
    ⟨regs, entries, pCap, pLen, pAlloc, psCap, scC, hGeom, hpsNe, hstkNe, hpsStk, hlp, hls, h24,
      hpsFit, he0, heNe, by dsimp only; fperm hmReg'⟩,
    ⟨regs, liveI, scC, _, hleC, hfitC, hS, by fperm hmReg'⟩⟩

private theorem lkPsetInsertStrongSpec_pres_stkCap_s {rt ps stk a b : BitVec 64}
    {regs0 : List RegionEntry} {liveBase : AllocMap} {mFixed m : Mem 64} {minB : Nat}
    {Q : Post [i32]}
    (hInv : SfPsetStkInv rt regs0 liveBase mFixed ps stk m)
    (hCapB : ∃ regs live stkCap R, minB ≤ stkCap ∧ stkCap ≤ 2 ^ 64 ∧
      live stk = some stkCap ∧ (MultiHeapInv rt regs live ⋆ R) m)
    (hIns : lkPsetInsertStrongSpec (rt, ps, a, b, ()) m Q (fun _ _ _ _ => False)) :
    lkPsetInsertStrongSpec (rt, ps, a, b, ()) m
      (fun r m' => Q r m' ∧ SfPsetStkInv rt regs0 liveBase mFixed ps stk m' ∧
        ∃ regs live stkCap R, minB ≤ stkCap ∧ stkCap ≤ 2 ^ 64 ∧
          live stk = some stkCap ∧ (MultiHeapInv rt regs live ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hIns1 := sfPsetStk_psetInsert_pres hInv hIns
  rcases hInv with ⟨regsI, entriesI, pCapI, pLenI, pAllocI, psCap, stkCap,
    _, _, _, _, _, _, _, _, _, heNeI, hmInv⟩
  dsimp only at hmInv
  obtain ⟨rC, lC, scC, RC, hleC, hfitC, hlC, hmC⟩ := hCapB
  let liveI : AllocMap :=
    if entriesI = 0#64 then (liveBase.insert ps psCap).insert stk stkCap
    else ((liveBase.insert ps psCap).insert stk stkCap).insert entriesI pAllocI
  obtain ⟨_, hmCEq, _⟩ := sep_tighten_r hmC
  obtain ⟨_, hmIEq, _⟩ := sep_tighten_r (by fperm hmInv : (MultiHeapInv rt regsI liveI ⋆ _) m)
  obtain ⟨_, hlEq, _⟩ := multiHeapInv_det_split hmCEq hmIEq
  have hScEq : scC = stkCap := by
    have hS : liveI stk = some stkCap := by
      dsimp only [liveI]
      by_cases h0 : entriesI = 0#64
      · rw [ite_eq_left h0]; simp [AllocMap.insert]
      · rw [ite_eq_right h0]; simp [AllocMap.insert, (heNeI h0).2.1.symm]
    rw [hlEq] at hlC; exact Option.some.inj (hlC.symm.trans hS)
  subst hScEq
  rcases hIns1 with ⟨regs, live, entries, cap, len, es, allocCap, R, h1, h2, hm, hk⟩
  obtain ⟨_, hmEq, _⟩ := sep_tighten_r (by fperm hm : (MultiHeapInv rt regs live ⋆ _) m)
  obtain ⟨_, hlEq2, _⟩ := multiHeapInv_det_split hmIEq hmEq
  have hLiveStk : live stk = some scC := by
    rw [← hlEq2]; dsimp only [liveI]
    by_cases h0 : entriesI = 0#64
    · rw [ite_eq_left h0]; simp [AllocMap.insert]
    · rw [ite_eq_right h0]; simp [AllocMap.insert, (heNeI h0).2.1.symm]
  have hEntNeStk : entries ≠ 0#64 → entries ≠ stk := fun hne => by
    have hE : entries = entriesI := sfCell64_agree
      (by dsimp only [lkPsetHdrMem] at hm; fperm hm)
      (by dsimp only [lkPsetHdrMem] at hmInv; fperm hmInv)
    rw [hE]; exact (heNeI (hE ▸ hne)).2.1
  refine ⟨regs, live, entries, cap, len, es, allocCap, R, h1, h2, hm, ?_⟩
  by_cases hh : entries ≠ 0#64 ∧
      Runtime.ProofsContainers2.lkPsetProbeAux es (cap - 1#64) a b
        (lkHashPair a b &&& (cap - 1#64)) cap.toNat = true
  · rw [ite_eq_left hh] at hk ⊢
    exact ⟨hk.1, hk.2, regs, live, scC, _, hleC, hfitC, hLiveStk, by fperm hm⟩
  · rw [ite_eq_right hh] at hk ⊢
    intro r m' hPost
    obtain ⟨hq, hInv'⟩ := hk r m' hPost
    refine ⟨hq, hInv', ?_⟩
    rcases hPost with ⟨_, _, hm'⟩ | ⟨r1, l1, e1, c1, es1, ac1, _, _, _, _, _, _, _, _, _, _,
        hNoReh, hReh, hM⟩
    · exact ⟨regs, live, scC, _, hleC, hfitC, hLiveStk, by fperm hm'⟩
    · have hl1Stk : l1 stk = some scC := by
        by_cases hGrow : cap = 0#64 ∨ cap.ult ((len + 1#64) * 2#64) = true
        · obtain ⟨hNone, _, _, hl1Eq⟩ := hReh hGrow
          have he1Ne : e1 ≠ stk := fun hEq => by rw [hEq, hLiveStk] at hNone; cases hNone
          rw [hl1Eq]
          by_cases he0 : entries = 0#64
          · rw [ite_eq_left he0]; simp [AllocMap.insert, he1Ne.symm, hLiveStk]
          · rw [ite_eq_right he0]
            simp [AllocMap.erase, AllocMap.insert, (hEntNeStk he0).symm, he1Ne.symm, hLiveStk]
        · have ⟨hcNe, huF⟩ := not_or.mp hGrow
          rw [(hNoReh hcNe (Bool.eq_false_iff.mpr huF)).2.1]; exact hLiveStk
      cases hp : Runtime.ProofsHashMap.lkPsetInsProbe es1 c1 a b with
      | none => rw [hp] at hM; exact ⟨r1, l1, scC, _, hleC, hfitC, hl1Stk, by fperm hM.2⟩
      | some o => cases o with
        | none => rw [hp] at hM; exact ⟨r1, l1, scC, _, hleC, hfitC, hl1Stk, by fperm hM.2⟩
        | some dst => rw [hp] at hM; exact ⟨r1, l1, scC, _, hleC, hfitC, hl1Stk, by fperm hM.2.2.2⟩

public section

/-! ## 1. `sfPsetStk_init_pres` & Full Direct Compiled `lk_ind_check_no_nested_aux` Walker -/

/-- Initializes `SfPsetStkInv` across `c0MheapMallocSpec(24)` (`ps`) → `Env.Spec.lkPsetInitSpec` →
`c0MheapMallocSpec(512)` (`stk`), including OOM cleanup when `stk = 0#64`! -/
theorem sfPsetStk_init_pres {rt : BitVec 64} {regs0 : List RegionEntry} {liveBase : AllocMap}
    {mFixed m : Mem 64} {K0 : Mem 64 → Prop} {K1 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm0 : (MultiHeapInv rt regs0 liveBase ⋆ Eq mFixed) m)
    (hSpec : lkCps c0MheapMallocSpec (rt, 24#64, ()) (fun (ps, ()) m1 =>
      if ps = 0#64 then K0 m1
      else lkCps Env.Spec.lkPsetInitSpec (ps, ()) (fun () =>
        lkCps c0MheapMallocSpec (rt, 512#64, ()) (fun (stk, ()) m2 =>
          if stk = 0#64 then
            lkCps lkPsetDestroySpec (rt, ps, ()) (fun () =>
            lkCps c0MheapFreeSpec (rt, ps, ()) (fun () => K0)) m2
          else K1 ps stk m2)) m1) m) :
    lkCps c0MheapMallocSpec (rt, 24#64, ()) (fun (ps, ()) m1 =>
      if ps = 0#64 then K0 m1 ∧ ∃ r', SameRegionsGeom regs0 r' ∧
        (MultiHeapInv rt r' liveBase ⋆ Eq mFixed) m1
      else lkCps Env.Spec.lkPsetInitSpec (ps, ()) (fun () =>
        lkCps c0MheapMallocSpec (rt, 512#64, ()) (fun (stk, ()) m2 =>
          if stk = 0#64 then
            lkCps lkPsetDestroySpec (rt, ps, ()) (fun () =>
            lkCps c0MheapFreeSpec (rt, ps, ()) (fun () m3 =>
              K0 m3 ∧ ∃ r', SameRegionsGeom regs0 r' ∧
                (MultiHeapInv rt r' liveBase ⋆ Eq mFixed) m3)) m2
          else K1 ps stk m2 ∧ SfPsetStkInv rt regs0 liveBase mFixed ps stk m2 ∧
            ∃ regs live stkCap R, 512 ≤ stkCap ∧ stkCap ≤ 2 ^ 64 ∧
              live stk = some stkCap ∧ (MultiHeapInv rt regs live ⋆ R) m2)) m1) m := by
  dsimp only [lkCps, c0MheapMallocSpec] at hSpec ⊢
  rcases hSpec with ⟨regs1, live1, R1, hm1, hk1⟩
  obtain ⟨mR1, hm1Eq, hR1m⟩ := sep_tighten_r hm1
  obtain ⟨hR1Eq, hL1Eq, hM1Eq⟩ := multiHeapInv_det_split hm0 hm1Eq
  subst hR1Eq; subst hL1Eq; subst hM1Eq
  refine ⟨regs0, liveBase, Eq mFixed, hm1Eq, fun ps m1 hRes1 => ?_⟩
  have hCont1 := hk1 ps m1 (by
    rcases hRes1 with ⟨rfl, ho, hm'⟩ | ⟨r', c', hg, h1, h2, h3, h4, h5, h6, h7, h8, hm'⟩
    · exact Or.inl ⟨rfl, ho, sep_mono_r (fun _ h => h ▸ hR1m) hm'⟩
    · exact Or.inr ⟨r', c', hg, h1, h2, h3, h4, h5, h6, h7, h8,
        sep_mono_r (fun _ h => h ▸ hR1m) hm'⟩)
  by_cases hps0 : ps = 0#64
  · rw [ite_eq_left hps0] at hCont1 ⊢
    rcases hRes1 with ⟨_, _, hm'⟩ | ⟨_, _, _, hne, _⟩
    · exact ⟨hCont1, regs0, sameRegionsGeom_refl_i7 regs0, hm'⟩
    · exact absurd hps0 hne
  · rw [ite_eq_right hps0] at hCont1 ⊢
    rcases hRes1 with ⟨rfl, _, _⟩ | ⟨r1, psCap, hg1, _, _, h24, _, _, _, hfitPs, hlp, hmPs⟩
    · exact absurd rfl hps0
    · have h24' : 24 ≤ psCap := h24
      have hpsFit : psCap ≤ 2 ^ 64 := by omega
      -- Step 2: `Env.Spec.lkPsetInitSpec (ps, ())`
      rcases hCont1 with ⟨Rp, hmRp, hkRp⟩
      have hSplitPs : (region ps 24 ⋆ (region (ps + 24#64) (psCap - 24) ⋆
          MultiHeapInv rt r1 (liveBase.insert ps psCap) ⋆ Eq mFixed)) m1 := by
        have hEq := (region_merge_eq (a := ps) (n1 := 24) (n2 := psCap - 24) (n := psCap)
          (by omega) hpsFit).symm
        have hmPs' : (region ps psCap ⋆
            (MultiHeapInv rt r1 (liveBase.insert ps psCap) ⋆ Eq mFixed)) m1 := by fperm hmPs
        rw [hEq] at hmPs'; fperm hmPs'
      obtain ⟨mP0, mR0, huP0, hdP0, hP0, hR0⟩ := sep_iff.mp hmRp
      obtain ⟨mP1, mR1', huP1, hdP1, hP1, hR1'⟩ := sep_iff.mp hSplitPs
      have hEqRp : mR0 = mR1' := sep_same_dom_compl_eq_i7
        (region_mem_iff hP0) (region_mem_iff hP1) huP0 hdP0 huP1 hdP1
      refine ⟨Eq mR1', sep_iff.mpr ⟨mP1, mR1', huP1, hdP1, hP1, rfl⟩, fun m2 hm2 => ?_⟩
      have hMalStk := hkRp m2 (sep_mono_r (fun _ h => h ▸ (hEqRp ▸ hR0)) hm2)
      have hm2Inv : (MultiHeapInv rt r1 (liveBase.insert ps psCap) ⋆
          (lkPsetHdrMem ps 0#64 0#64 0#64 ⋆ region (ps + 24#64) (psCap - 24) ⋆ Eq mFixed)) m2 := by
        have t := sep_mono_r (fun _ h => h ▸ hR1') hm2
        fperm [lkPtrPairSetMem, lkPsetHdrMem] t
      -- Step 3: `c0MheapMallocSpec (rt, 512#64, ())`
      dsimp only [c0MheapMallocSpec] at hMalStk ⊢
      rcases hMalStk with ⟨regs2, live2, R2, hm2M, hk2⟩
      obtain ⟨mR2, hm2MEq, hR2m⟩ := sep_tighten_r hm2M
      obtain ⟨m2R, hm2InvEq, hm2InvR⟩ := sep_tighten_r hm2Inv
      obtain ⟨hR2Eq, hL2Eq, hM2Eq⟩ := multiHeapInv_det_split hm2InvEq hm2MEq
      subst hR2Eq; subst hL2Eq; subst hM2Eq
      refine ⟨r1, liveBase.insert ps psCap, Eq m2R, hm2MEq, fun stk m3 hRes2 => ?_⟩
      have hCont2 := hk2 stk m3 (by
        rcases hRes2 with ⟨rfl, ho, hm'⟩ | ⟨r', c', hg, h1, h2, h3, h4, h5, h6, h7, h8, hm'⟩
        · exact Or.inl ⟨rfl, ho, sep_mono_r (fun _ h => h ▸ hR2m) hm'⟩
        · exact Or.inr ⟨r', c', hg, h1, h2, h3, h4, h5, h6, h7, h8,
            sep_mono_r (fun _ h => h ▸ hR2m) hm'⟩)
      dsimp only at hCont2 ⊢
      by_cases hstk0 : stk = 0#64
      · rw [ite_eq_left hstk0] at hCont2 ⊢
        rcases hRes2 with ⟨_, _, hm3'⟩ | ⟨_, _, _, hne, _⟩
        · have hm3Inv : (MultiHeapInv rt r1 (liveBase.insert ps psCap) ⋆
              lkPsetHdrMem ps 0#64 0#64 0#64 ⋆ region (ps + 24#64) (psCap - 24) ⋆
              Eq mFixed) m3 := by
            have t := sep_mono_r (fun _ h => h ▸ hm2InvR) hm3'; fperm t
          -- `lkPsetDestroySpec (rt, ps)` (`entries = 0`) + `c0MheapFreeSpec (rt, ps)`!
          dsimp only [lkPsetDestroySpec] at hCont2 ⊢
          rcases hCont2 with ⟨rD, lD, eD, cD, lnD, RD, hDbr⟩
          have hEd0 : eD = 0#64 := by
            by_cases h0 : eD = 0#64
            · exact h0
            · rw [ite_eq_right h0] at hDbr; rcases hDbr with ⟨_, _, hmD, _⟩
              exact sfCell64_agree (by dsimp only [lkPsetHdrMem] at hmD; fperm hmD)
                (by dsimp only [lkPsetHdrMem] at hm3Inv; fperm hm3Inv)
          subst hEd0; rw [ite_eq_left rfl] at hDbr
          rcases hDbr with ⟨hmD, hkD⟩
          obtain ⟨mRD, hmDEq, hRDm⟩ := sep_tighten_r hmD
          obtain ⟨_, hm3MhEq, hm3R⟩ := sep_tighten_r (by fperm hm3Inv :
            (MultiHeapInv rt r1 (liveBase.insert ps psCap) ⋆
              (lkPsetHdrMem ps 0#64 0#64 0#64 ⋆ (region (ps + 24#64) (psCap - 24) ⋆ Eq mFixed))) m3)
          obtain ⟨_, hmDMhEq, hmDR⟩ := sep_tighten_r (by fperm hmDEq :
            (MultiHeapInv rt rD lD ⋆ (lkPsetHdrMem ps 0#64 cD lnD ⋆ Eq mRD)) m3)
          obtain ⟨hRDEq, hLDEq, hMDEq⟩ := multiHeapInv_det_split hm3MhEq hmDMhEq
          subst hRDEq; subst hLDEq; subst hMDEq
          obtain ⟨mD1, mD2, huD1, hdD1, hD1, hD2⟩ := sep_iff.mp hmDR
          obtain ⟨mI1, mI2, huI1, hdI1, hI1, hI2⟩ := sep_iff.mp hm3R
          subst hD2
          have hRDFrame : (region (ps + 24#64) (psCap - 24) ⋆ Eq mFixed) mRD :=
            (sep_same_dom_compl_eq_i7
              (region_mem_iff (lkPsetHdrMem_to_reg24_i7 hD1))
              (region_mem_iff (lkPsetHdrMem_to_reg24_i7 hI1)) huD1 hdD1 huI1 hdI1) ▸ hI2
          refine ⟨r1, liveBase.insert ps psCap, 0#64, cD, lnD, Eq mRD, ?_⟩
          rw [ite_eq_left rfl]
          refine ⟨hmDEq, fun m4 hm4 => ?_⟩
          have hFps := hkD m4 (sep_mono_r (fun _ h => h ▸ hRDm) hm4)
          have hm4Reg : (MultiHeapInv rt r1 (liveBase.insert ps psCap) ⋆
              (region ps psCap ⋆ Eq mFixed)) m4 := by
            have t1 : ((lkPsetHdrMem ps 0#64 0#64 0#64 ⋆ region (ps + 24#64) (psCap - 24)) ⋆
                (MultiHeapInv rt r1 (liveBase.insert ps psCap) ⋆ Eq mFixed)) m4 := by
              have t := sep_mono_r (fun _ h => h ▸ hRDFrame) hm4; fperm t
            have t2 := sep_mono (fun _ hp =>
              reg_merge_i7 (n1 := 24) (n2 := psCap - 24) (n := psCap) (by omega) hpsFit
                (sep_mono (fun _ hh => lkPsetHdrMem_to_reg24_i7 hh) hp)) t1
            fperm t2
          dsimp only [lkCps, c0MheapFreeSpec] at hFps ⊢
          rcases hFps with ⟨rF, lF, RF, hFbr⟩; rw [ite_eq_right hps0] at hFbr
          rcases hFbr with ⟨cF, hLiveF, hmF, hkF⟩
          obtain ⟨mRF, hmFEq, hRFm⟩ := sep_tighten_r hmF
          obtain ⟨_, hm4Eq, hm4R⟩ := sep_tighten_r hm4Reg
          obtain ⟨_, hmFMhEq, hmFR⟩ := sep_tighten_r (by fperm hmFEq :
            (MultiHeapInv rt rF lF ⋆ (region ps cF ⋆ Eq mRF)) m4)
          obtain ⟨hRFEq, hLFEq, hMFEq⟩ := multiHeapInv_det_split hm4Eq hmFMhEq
          subst hRFEq; subst hLFEq; subst hMFEq
          have hcF : cF = psCap :=
            Option.some.inj (hLiveF.symm.trans (by simp [AllocMap.insert]))
          subst hcF
          obtain ⟨mF1, mF2, huF1, hdF1, hF1, hF2⟩ := sep_iff.mp hmFR
          obtain ⟨mG1, mG2, huG1, hdG1, hG1, hG2⟩ := sep_iff.mp hm4R
          subst hF2
          have hEqFix : mRF = mFixed :=
            (sep_same_dom_compl_eq_i7 (region_mem_iff hF1) (region_mem_iff hG1)
              huF1 hdF1 huG1 hdG1).trans hG2.symm
          refine ⟨r1, liveBase.insert ps cF, Eq mRF, ?_⟩
          rw [ite_eq_right hps0]
          refine ⟨cF, hLiveF, hmFEq, fun r5 m5 hg5 hm5 =>
            ⟨hkF r5 m5 hg5 (sep_mono_r (fun _ h => h ▸ hRFm) hm5), r5,
              sameRegionsGeom_trans_i7 hg1 hg5,
              by rwa [allocMap_erase_insert_self_i7 _ hlp, hEqFix] at hm5⟩⟩
        · exact absurd hstk0 hne
      · rw [ite_eq_right hstk0] at hCont2 ⊢
        rcases hRes2 with ⟨rfl, _, _⟩ |
          ⟨r2, stkCap, hg2, _, _, h512, _, _, _, hfitStk, hNoneStk, hmStk⟩
        · exact absurd rfl hstk0
        · have h512' : 512 ≤ stkCap := h512
          have hpsStk : ps ≠ stk := by
            intro hEq; subst hEq; simp [AllocMap.insert] at hNoneStk
          have hls : liveBase stk = none := by
            simp [AllocMap.insert, hpsStk.symm] at hNoneStk; exact hNoneStk
          have hm3Inv : (MultiHeapInv rt r2 ((liveBase.insert ps psCap).insert stk stkCap) ⋆
              lkPsetHdrMem ps 0#64 0#64 0#64 ⋆ region (ps + 24#64) (psCap - 24) ⋆ emp ⋆
              region stk stkCap ⋆ Eq mFixed) m3 := by
            have t := sep_mono_r (fun _ h => h ▸ hm2InvR) hmStk; fperm t
          refine ⟨hCont2, ⟨r2, 0#64, 0#64, 0#64, 0, psCap, stkCap,
            sameRegionsGeom_trans_i7 hg1 hg2, hps0, hstk0, hpsStk, hlp, hls, h24', hpsFit,
            fun _ => rfl, fun h => absurd rfl h,
            by dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl]; exact hm3Inv⟩,
            r2, (liveBase.insert ps psCap).insert stk stkCap, stkCap, _, h512', by omega,
            by simp [AllocMap.insert], by fperm hm3Inv⟩

/-- `lkNestedPushChildren` preserves `SfPsetStkInv` and the stack capacity witness across ALL `5`
expression tag arms (`10`, `11`, `5`, `6/7`, `8`, and leaf fallthrough)! -/
theorem lkNestedPushChildren_pres_stkInv {cur off : BitVec 64} {tag : BitVec 32}
    {cap' stk' top1 : BitVec 64} {slots' : List (BitVec 64 × BitVec 64)}
    {rt ps : BitVec 64} {regs0 : List RegionEntry} {liveBase : AllocMap} {mFixed m : Mem 64}
    {K : BitVec 64 → List (BitVec 64 × BitVec 64) → Mem 64 → Prop}
    (hCapOk : slots'.length * 16 ≤ 2 ^ 64)
    (hInv : SfPsetStkInv rt regs0 liveBase mFixed ps stk' m)
    (hCapB : ∃ regs live stkCap R, slots'.length * 16 ≤ stkCap ∧ stkCap ≤ 2 ^ 64 ∧
      live stk' = some stkCap ∧ (MultiHeapInv rt regs live ⋆ R) m)
    (hPush : lkNestedPushChildren cur off tag cap' stk' top1 slots' K m) :
    lkNestedPushChildren cur off tag cap' stk' top1 slots'
      (fun t sl m' => K t sl m' ∧ SfPsetStkInv rt regs0 liveBase mFixed ps stk' m' ∧
        ∃ regs live stkCap R, slots'.length * 16 ≤ stkCap ∧ stkCap ≤ 2 ^ 64 ∧
          live stk' = some stkCap ∧ (MultiHeapInv rt regs live ⋆ R) m') m := by
  dsimp only [lkNestedPushChildren] at hPush ⊢
  rcases hPush with ⟨h1, h2, h3, h4, hBody⟩
  refine ⟨h1, h2, h3, h4, ?_⟩
  let Pstk (mx : Mem 64) : Prop :=
    SfPsetStkInv rt regs0 liveBase mFixed ps stk' mx ∧
    ∃ regs live stkCap R, slots'.length * 16 ≤ stkCap ∧ stkCap ≤ 2 ^ 64 ∧
      live stk' = some stkCap ∧ (MultiHeapInv rt regs live ⋆ R) mx
  have hUpd1 : ∀ {sl sl' : List (BitVec 64 × BitVec 64)} {mx : Mem 64} {K1 : Mem 64 → Prop},
      sl.length = slots'.length → sl'.length = sl.length → Pstk mx →
      (∃ R, (lkPair64Arr stk' sl ⋆ R) mx ∧ ∀ m', (lkPair64Arr stk' sl' ⋆ R) m' → K1 m') →
      ∃ R, (lkPair64Arr stk' sl ⋆ R) mx ∧ ∀ m', (lkPair64Arr stk' sl' ⋆ R) m' →
        K1 m' ∧ Pstk m' := by
    intro sl sl' mx K1 hSl hSl' ⟨hI, hCB⟩ ⟨R, hmR, hkR⟩
    exact sfSlotArrUpdate_pres_stkInv hSl' (by rw [hSl]; exact hCapOk) hI hCB
      (by rw [hSl]; exact Nat.le_refl _) hmR hkR
  have hP0 : Pstk m := ⟨hInv, hCapB⟩
  by_cases h10 : tag = 10#32
  · rw [ite_eq_left h10] at hBody ⊢
    refine lkCps_mono lkCtorGetSpec_mono_s (lkCtorGetSpec_pres_ro_s (P := Pstk) hP0 hBody) ?_
    rintro ⟨c1, ⟨⟩⟩ m5 ⟨hU, hP5, rfl⟩; exact hUpd1 rfl (by simp) hP5 hU
  · rw [ite_eq_right h10] at hBody ⊢
    by_cases h11 : tag = 11#32
    · rw [ite_eq_left h11] at hBody ⊢
      refine lkCps_mono lkCtorGetSpec_mono_s (lkCtorGetSpec_pres_ro_s (P := Pstk) hP0 hBody) ?_
      rintro ⟨c2, ⟨⟩⟩ m5 ⟨hU, hP5, rfl⟩; exact hUpd1 rfl (by simp) hP5 hU
    · rw [ite_eq_right h11] at hBody ⊢
      by_cases h5 : tag = 5#32
      · rw [ite_eq_left h5] at hBody ⊢
        refine lkCps_mono lkCtorGetSpec_mono_s (lkCtorGetSpec_pres_ro_s (P := Pstk) hP0 hBody) ?_
        rintro ⟨c1, ⟨⟩⟩ m5 ⟨hU1, hP5, rfl⟩
        obtain ⟨R5, hm5, hk5⟩ := hUpd1 rfl (by simp) hP5 hU1
        refine ⟨R5, hm5, fun m6 hm6 => ?_⟩
        obtain ⟨hGet2, hP6⟩ := hk5 m6 hm6
        refine lkCps_mono lkCtorGetSpec_mono_s (lkCtorGetSpec_pres_ro_s (P := Pstk) hP6 hGet2) ?_
        rintro ⟨c0, ⟨⟩⟩ m7 ⟨hU2, hP7, rfl⟩; exact hUpd1 (by simp) (by simp) hP7 hU2
      · rw [ite_eq_right h5] at hBody ⊢
        by_cases h67 : tag = 6#32 ∨ tag = 7#32
        · rw [ite_eq_left h67] at hBody ⊢
          refine lkCps_mono lkCtorGetSpec_mono_s (lkCtorGetSpec_pres_ro_s (P := Pstk) hP0 hBody) ?_
          rintro ⟨c2, ⟨⟩⟩ m5 ⟨hU1, hP5, rfl⟩
          obtain ⟨R5, hm5, hk5⟩ := hUpd1 rfl (by simp) hP5 hU1
          refine ⟨R5, hm5, fun m6 hm6 => ?_⟩
          obtain ⟨hGet2, hP6⟩ := hk5 m6 hm6
          refine lkCps_mono lkCtorGetSpec_mono_s
            (lkCtorGetSpec_pres_ro_s (P := Pstk) hP6 hGet2) ?_
          rintro ⟨c1, ⟨⟩⟩ m7 ⟨hU2, hP7, rfl⟩; exact hUpd1 (by simp) (by simp) hP7 hU2
        · rw [ite_eq_right h67] at hBody ⊢
          by_cases h8 : tag = 8#32
          · rw [ite_eq_left h8] at hBody ⊢
            refine lkCps_mono lkCtorGetSpec_mono_s
              (lkCtorGetSpec_pres_ro_s (P := Pstk) hP0 hBody) ?_
            rintro ⟨c3, ⟨⟩⟩ m5 ⟨hU1, hP5, rfl⟩
            obtain ⟨R5, hm5, hk5⟩ := hUpd1 rfl (by simp) hP5 hU1
            refine ⟨R5, hm5, fun m6 hm6 => ?_⟩
            obtain ⟨hGet2, hP6⟩ := hk5 m6 hm6
            refine lkCps_mono lkCtorGetSpec_mono_s
              (lkCtorGetSpec_pres_ro_s (P := Pstk) hP6 hGet2) ?_
            rintro ⟨c2, ⟨⟩⟩ m7 ⟨hU2, hP7, rfl⟩
            obtain ⟨R7, hm7, hk7⟩ := hUpd1 (by simp) (by simp) hP7 hU2
            refine ⟨R7, hm7, fun m8 hm8 => ?_⟩
            obtain ⟨hGet3, hP8⟩ := hk7 m8 hm8
            refine lkCps_mono lkCtorGetSpec_mono_s
              (lkCtorGetSpec_pres_ro_s (P := Pstk) hP8 hGet3) ?_
            rintro ⟨c1, ⟨⟩⟩ m9 ⟨hU3, hP9, rfl⟩; exact hUpd1 (by simp) (by simp) hP9 hU3
          · rw [ite_eq_right h8] at hBody ⊢; exact ⟨hBody, hP0⟩

private theorem lkNestedPushChildren_mono_s {cur off : BitVec 64} {tag : BitVec 32}
    {cap' stk' top1 : BitVec 64} {slots' : List (BitVec 64 × BitVec 64)} {m : Mem 64}
    {K1 K2 : BitVec 64 → List (BitVec 64 × BitVec 64) → Mem 64 → Prop}
    (h : lkNestedPushChildren cur off tag cap' stk' top1 slots' K1 m)
    (hi : ∀ t sl m', K1 t sl m' → K2 t sl m') :
    lkNestedPushChildren cur off tag cap' stk' top1 slots' K2 m := by
  dsimp only [lkNestedPushChildren] at h ⊢
  rcases h with ⟨h1, h2, h3, h4, hb⟩; refine ⟨h1, h2, h3, h4, ?_⟩
  by_cases h10 : tag = 10#32
  · rw [ite_eq_left h10] at hb ⊢
    exact lkCps_mono lkCtorGetSpec_mono_s hb fun _ _ ⟨R, hm, hk⟩ =>
      ⟨R, hm, fun _ h => hi _ _ _ (hk _ h)⟩
  · rw [ite_eq_right h10] at hb ⊢
    by_cases h11 : tag = 11#32
    · rw [ite_eq_left h11] at hb ⊢
      exact lkCps_mono lkCtorGetSpec_mono_s hb fun _ _ ⟨R, hm, hk⟩ =>
        ⟨R, hm, fun _ h => hi _ _ _ (hk _ h)⟩
    · rw [ite_eq_right h11] at hb ⊢
      by_cases h5 : tag = 5#32
      · rw [ite_eq_left h5] at hb ⊢
        exact lkCps_mono lkCtorGetSpec_mono_s hb fun _ _ ⟨R1, hm1, hk1⟩ =>
          ⟨R1, hm1, fun _ h => lkCps_mono lkCtorGetSpec_mono_s (hk1 _ h) fun _ _ ⟨R2, hm2, hk2⟩ =>
            ⟨R2, hm2, fun _ h2 => hi _ _ _ (hk2 _ h2)⟩⟩
      · rw [ite_eq_right h5] at hb ⊢
        by_cases h67 : tag = 6#32 ∨ tag = 7#32
        · rw [ite_eq_left h67] at hb ⊢
          exact lkCps_mono lkCtorGetSpec_mono_s hb fun _ _ ⟨R1, hm1, hk1⟩ =>
            ⟨R1, hm1, fun _ h => lkCps_mono lkCtorGetSpec_mono_s (hk1 _ h) fun _ _ ⟨R2, hm2, hk2⟩ =>
              ⟨R2, hm2, fun _ h2 => hi _ _ _ (hk2 _ h2)⟩⟩
        · rw [ite_eq_right h67] at hb ⊢
          by_cases h8 : tag = 8#32
          · rw [ite_eq_left h8] at hb ⊢
            exact lkCps_mono lkCtorGetSpec_mono_s hb fun _ _ ⟨R1, hm1, hk1⟩ =>
              ⟨R1, hm1, fun _ h => lkCps_mono lkCtorGetSpec_mono_s (hk1 _ h)
                fun _ _ ⟨R2, hm2, hk2⟩ =>
                ⟨R2, hm2, fun _ h2 => lkCps_mono lkCtorGetSpec_mono_s (hk2 _ h2)
                  fun _ _ ⟨R3, hm3, hk3⟩ =>
                  ⟨R3, hm3, fun _ h3 => hi _ _ _ (hk3 _ h3)⟩⟩⟩
          · rw [ite_eq_right h8] at hb ⊢; exact hi _ _ _ hb

private theorem c0MheapReallocSpec_cap_ge_s {rt stk newSz : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (hstkNe : stk ≠ 0#64) (hNz : newSz ≠ 0#64)
    (hRe : c0MheapReallocSpec (rt, stk, newSz, ()) m Q (fun _ _ _ _ => False)) :
    c0MheapReallocSpec (rt, stk, newSz, ()) m
      (fun (np, ()) m' => Q (np, ()) m' ∧
        (np ≠ 0#64 → ∃ regs' live' newCap R',
          newSz.toNat ≤ newCap ∧ newCap < 2 ^ 64 ∧ live' np = some newCap ∧
          (MultiHeapInv rt regs' live' ⋆ R') m'))
      (fun _ _ _ _ => False) := by
  dsimp only [c0MheapReallocSpec] at hRe ⊢
  rw [ite_eq_right hstkNe] at hRe ⊢
  rcases hRe with ⟨regs, live, R, oc, bs, hl, hb, hm, hk⟩
  rw [ite_eq_right hNz] at hk
  refine ⟨regs, live, R, oc, bs, hl, hb, hm, ?_⟩
  rw [ite_eq_right hNz]
  intro np m' hPost
  refine ⟨hk np m' hPost, fun hne => ?_⟩
  rcases hPost with ⟨rfl, _, _⟩ | ⟨r', nc, bs', _, _, _, hge, _, _, _, hfit, _, _, _, hm'⟩
  · exact absurd rfl hne
  · exact ⟨r', (live.erase stk).insert np nc, nc, bytes np bs' ⋆ R, hge, by omega,
      by simp [AllocMap.insert], by fperm hm'⟩

/-- **Full Direct Compiled `lkNestedFindLoop` Preservation**: inducts on `fuel : Nat` over ALL
branches of `lk_ind_check_no_nested_aux`'s inlined `lean::find_tpl`, preserving `SfPsetStkInv` and
restoring exact `(MultiHeapInv rt regs' liveBase ⋆ Eq mFixed)` before `lkDecCoreSpec (rt, pfx)`! -/
theorem lkNestedFindLoop_pres_stkInv {rt pool pfx ps : BitVec 64}
    {regs0 : List RegionEntry} {liveBase : AllocMap} {mFixed : Mem 64}
    {InvPost : Mem 64 → Prop} {Q : Post [i32]}
    (hDecPres : ∀ {regs' : List RegionEntry} {mx : Mem 64} {Q0 : Post [i32]},
      SameRegionsGeom regs0 regs' →
      (MultiHeapInv rt regs' liveBase ⋆ Eq mFixed) mx →
      lkDecCoreSpec (rt, pfx, ()) mx Q0 (fun _ _ _ _ => False) →
      lkDecCoreSpec (rt, pfx, ()) mx (fun r m' => Q0 r m' ∧ InvPost m') (fun _ _ _ _ => False)) :
    ∀ {fuel : Nat} {cap stk top : BitVec 64} {slots : List (BitVec 64 × BitVec 64)} {m : Mem 64},
      SfPsetStkInv rt regs0 liveBase mFixed ps stk m →
      (∃ regs live stkCap R, cap.toNat * 16 ≤ stkCap ∧ stkCap ≤ 2 ^ 64 ∧
        live stk = some stkCap ∧ (MultiHeapInv rt regs live ⋆ R) m) →
      lkNestedFindLoop lkPsetInsertStrongSpec lkPsetDestroySpec rt pool pfx ps
        fuel cap stk top slots m Q →
      lkNestedFindLoop lkPsetInsertStrongSpec lkPsetDestroySpec rt pool pfx ps
        fuel cap stk top slots m (fun r m' => Q r m' ∧ InvPost m') := by
  have hExitPres : ∀ {s fnd : BitVec 64} {oom : BitVec 32} {mx : Mem 64},
      SfPsetStkInv rt regs0 liveBase mFixed ps s mx →
      lkNestedLoopExit lkPsetDestroySpec rt pfx ps s fnd oom Q mx →
      lkNestedLoopExit lkPsetDestroySpec rt pfx ps s fnd oom
        (fun r m' => Q r m' ∧ InvPost m') mx := by
    intro s fnd oom mx hI hEx
    dsimp only [lkNestedLoopExit] at hEx ⊢
    refine lkCps_mono c0MheapFreeSpec_mono_s (sfPsetStk_exit_pres hI hEx) fun () m1 h1 =>
      lkCps_mono lkPsetDestroySpec_mono_s h1 fun () m2 h2 =>
      lkCps_mono c0MheapFreeSpec_mono_s h2 fun () m3 ⟨hDec, regs', hGeom', hm3⟩ =>
        hDecPres hGeom' hm3 hDec
  intro fuel; induction fuel with
  | zero =>
    intro cap stk top slots m hInv _ hLoop
    dsimp only [lkNestedFindLoop] at hLoop ⊢
    by_cases ht : top = 0#64
    · rw [ite_eq_left ht] at hLoop ⊢; exact hExitPres hInv hLoop
    · rw [ite_eq_right ht] at hLoop ⊢; exact False.elim hLoop
  | succ fuel' ih =>
    intro cap stk top slots m hInv hCapLive hLoop
    dsimp only [lkNestedFindLoop] at hLoop ⊢
    by_cases ht : top = 0#64
    · rw [ite_eq_left ht] at hLoop ⊢; exact hExitPres hInv hLoop
    · rw [ite_eq_right ht] at hLoop ⊢
      rcases hLoop with ⟨hTopLe, hCapMax, hSlotsLen, hArrEx, hTag⟩
      refine ⟨hTopLe, hCapMax, hSlotsLen, hArrEx, ?_⟩
      refine lkCps_mono lkObjTagSpec_mono_s (lkObjTagSpec_pres_ro_s hInv hTag) ?_
      rintro ⟨tag, ⟨⟩⟩ m1 ⟨hBr, hInv1, rfl⟩; dsimp only at hBr ⊢
      by_cases hLeaf : tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32
      · rw [ite_eq_left hLeaf] at hBr ⊢
        refine lkNestedPredCps_mono_s (lkNestedPredCps_pres_ro_s hInv1 hBr)
          fun hit m2 ⟨h2, hI2, rfl⟩ => ?_
        by_cases hHit : hit = true
        · rw [ite_eq_left hHit] at h2 ⊢; exact hExitPres hI2 h2
        · rw [ite_eq_right hHit] at h2 ⊢; exact ih hI2 hCapLive h2
      · rw [ite_eq_right hLeaf] at hBr ⊢
        have hAfterC : ∀ {mx : Mem 64},
            SfPsetStkInv rt regs0 liveBase mFixed ps stk mx →
            (∃ regs live stkCap R, cap.toNat * 16 ≤ stkCap ∧ stkCap ≤ 2 ^ 64 ∧
              live stk = some stkCap ∧ (MultiHeapInv rt regs live ⋆ R) mx) →
            lkNestedAfterCache lkPsetDestroySpec rt pool pfx ps
              (slots.getD (top - 1#64).toNat (0#64, 0#64)).1
              (slots.getD (top - 1#64).toNat (0#64, 0#64)).2 tag cap stk (top - 1#64) slots Q
              (fun c s t sl m' => lkNestedFindLoop lkPsetInsertStrongSpec lkPsetDestroySpec
                rt pool pfx ps fuel' c s t sl m' Q) mx →
            lkNestedAfterCache lkPsetDestroySpec rt pool pfx ps
              (slots.getD (top - 1#64).toNat (0#64, 0#64)).1
              (slots.getD (top - 1#64).toNat (0#64, 0#64)).2 tag cap stk (top - 1#64) slots
              (fun r m' => Q r m' ∧ InvPost m')
              (fun c s t sl m' => lkNestedFindLoop lkPsetInsertStrongSpec lkPsetDestroySpec
                rt pool pfx ps fuel' c s t sl m' (fun r m'' => Q r m'' ∧ InvPost m'')) mx := by
          intro mx hIx hCapX hAc
          dsimp only [lkNestedAfterCache] at hAc ⊢
          refine lkNestedPredCps_mono_s (lkNestedPredCps_pres_ro_s hIx hAc)
            fun hit m3 ⟨h3, hI3, rfl⟩ => ?_
          by_cases hHit : hit = true
          · rw [ite_eq_left hHit] at h3 ⊢; exact hExitPres hI3 h3
          · rw [ite_eq_right hHit] at h3 ⊢
            by_cases hSkip : tag.ule 4#32 = true ∨ tag = 9#32
            · rw [ite_eq_left hSkip] at h3 ⊢; exact ih hI3 hCapX h3
            · rw [ite_eq_right hSkip] at h3 ⊢
              by_cases hGrow : cap.ult (top - 1#64 + 3#64) = true
              · rw [ite_eq_left hGrow] at h3 ⊢
                let ncap := (cap <<< (1 : Nat)) + 3#64
                by_cases hOv : ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true
                · rw [ite_eq_left hOv] at h3 ⊢; exact hExitPres hI3 h3
                · rw [ite_eq_right hOv] at h3 ⊢
                  have ⟨h1, h2⟩ := not_or.mp hOv
                  have hlt : cap.toNat < ncap.toNat := by
                    unfold BitVec.ule at h1; simp at h1; omega
                  have hleN : ncap.toNat ≤ 0x01000000 := by
                    unfold BitVec.ult at h2; simp at h2; omega
                  have hSh : (ncap <<< (4 : Nat)).toNat = ncap.toNat * 16 := by
                    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
                    rw [Nat.mod_eq_of_lt (by omega)]
                  have hNz : ncap <<< (4 : Nat) ≠ 0#64 := fun hz => by
                    have h0 : (ncap <<< (4 : Nat)).toNat = 0 := by rw [hz]; rfl
                    omega
                  have hstkNe : stk ≠ 0#64 := by
                    rcases hI3 with ⟨_, _, _, _, _, _, _, _, _, hne, _⟩; exact hne
                  have hRe1 := c0MheapReallocSpec_cap_ge_s hstkNe hNz
                    (sfPsetStk_realloc_pres hNz hI3 h3)
                  refine lkCps_mono c0MheapReallocSpec_mono_s hRe1 ?_
                  rintro ⟨np, ⟨⟩⟩ m4 ⟨⟨h4, hI40, hI4N⟩, hCap4⟩; dsimp only at h4 ⊢
                  by_cases hnp : np = 0#64
                  · rw [ite_eq_left hnp] at h4 ⊢; exact hExitPres (hI40 hnp) h4
                  · rw [ite_eq_right hnp] at h4 ⊢
                    rcases h4 with ⟨slots', hPush'⟩
                    have hI4 := hI4N hnp
                    have hLen' : slots'.length = ncap.toNat := hPush'.2.2.1
                    have hCapLive4 : ∃ regs live stkCap R, slots'.length * 16 ≤ stkCap ∧
                        stkCap ≤ 2 ^ 64 ∧ live np = some stkCap ∧
                        (MultiHeapInv rt regs live ⋆ R) m4 := by
                      obtain ⟨r', l', nc, R', hge, hlt64, hl', hm'⟩ := hCap4 hnp
                      exact ⟨r', l', nc, R', by rw [hLen', ← hSh]; exact hge, by omega, hl', hm'⟩
                    refine ⟨slots', lkNestedPushChildren_mono_s
                      (lkNestedPushChildren_pres_stkInv (by omega) hI4 hCapLive4 hPush')
                      fun t' sl' m5 ⟨hNext, hI5, hC5⟩ =>
                        ih hI5 (by rw [← hLen']; exact hC5) hNext⟩
              · rw [ite_eq_right hGrow] at h3 ⊢
                have hCapS : ∃ regs live stkCap R, slots.length * 16 ≤ stkCap ∧ stkCap ≤ 2 ^ 64 ∧
                    live stk = some stkCap ∧ (MultiHeapInv rt regs live ⋆ R) m3 := by
                  rw [hSlotsLen]; exact hCapX
                exact lkNestedPushChildren_mono_s
                  (lkNestedPushChildren_pres_stkInv (by omega) hI3 hCapS h3)
                  fun t' sl' m5 ⟨hNext, hI5, hC5⟩ =>
                    ih hI5 (by rw [← hSlotsLen]; exact hC5) hNext
        refine lkCps_mono lkIsLikelyUnsharedSpec_mono_s
          (lkIsLikelyUnsharedSpec_pres_ro_s hInv1 hBr) ?_
        rintro ⟨unsh, ⟨⟩⟩ m2 ⟨h2, hI2, rfl⟩; dsimp only at h2 ⊢
        by_cases hu : unsh = 0#32
        · rw [ite_eq_left hu] at h2 ⊢
          refine lkCps_mono lkPsetInsertStrongSpec_mono_s
            (lkPsetInsertStrongSpec_pres_stkCap_s hI2 hCapLive h2) ?_
          rintro ⟨ins, ⟨⟩⟩ m3 ⟨h3, hI3, hC3⟩; dsimp only at h3 ⊢
          by_cases hi2 : ins = 2#32
          · rw [ite_eq_left hi2] at h3 ⊢; exact hExitPres hI3 h3
          · rw [ite_eq_right hi2] at h3 ⊢
            by_cases hi0 : ins = 0#32
            · rw [ite_eq_left hi0] at h3 ⊢; exact ih hI3 hC3 h3
            · rw [ite_eq_right hi0] at h3 ⊢; exact hAfterC hI3 hC3 h3
        · rw [ite_eq_right hu] at h2 ⊢; exact hAfterC hI2 hCapLive h2

/-- **Full Direct Compiled `lkIndCheckNoNestedAuxSpec` Preservation** on `lkIndPreK 6` specs:
walks `lkIndMkAsciiNameSpec lkNestedBytes` (allocating `"_nested"` string+name + OOM cleanup),
`sfPsetStk_init_pres` (`malloc(24)` + `pset_init` + `malloc(512)`), initial `(e, 0)` write,
`lkNestedFindLoop_pres_stkInv`, and `lkNestedLoopExit`, delegating ONLY the fresh-object
`lkDecCoreSpec` teardown to `hBase`! -/
theorem lkIndCheckNoNestedAuxSpec_pres {rt pool e : BitVec 64} {Inv : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hBase : ∃ regs0 live0 rm0 mFix0,
      (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ Eq mFix0) m ∧
      (∀ regs' rm' m1, SameRegionsGeom regs0 regs' →
        (MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm' ⋆ Eq mFix0) m1 → Inv m1) ∧
      (∀ s cap1 regs1 rm1 m1 Q0,
        SameRegionsGeom regs0 regs1 → s ≠ 0#64 → isTaggedScalar s = false → live0 s = none →
        (MultiHeapInv rt regs1 (live0.insert s cap1) ⋆ lkRtMetaMem rt rm1 ⋆
         LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
         cell64 (s + 8#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
         cell64 (s + 16#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
         cell64 (s + 24#64) (BitVec.ofNat 64 lkNestedBytes.length) ⋆
         bytes (s + 32#64) (lkNestedBytes ++ [0]) ⋆
         region (s + BitVec.ofNat 64 (32 + (lkNestedBytes.length + 1)))
           (cap1 - (32 + (lkNestedBytes.length + 1))) ⋆ Eq mFix0) m1 →
        lkDecCoreSpec (rt, s, ()) m1 Q0 (fun _ _ _ _ => False) →
        lkDecCoreSpec (rt, s, ()) m1 (fun r m' => Q0 r m' ∧ Inv m') (fun _ _ _ _ => False)) ∧
      (∀ s cap1 pfx cap2 preH bs regs2 rm2 m2 Q0,
        SameRegionsGeom regs0 regs2 →
        s ≠ 0#64 → pfx ≠ 0#64 → live0 s = none → (live0.insert s cap1) pfx = none →
        (MultiHeapInv rt regs2 ((live0.insert s cap1).insert pfx cap2) ⋆ lkRtMetaMem rt rm2 ⋆
         LeanObjHdr.bytesRep.atPtr pfx (lkMkCtorHdr 1 2 8) ⋆
         cell64 (pfx + 8#64) 1#64 ⋆ cell64 (pfx + 16#64) s ⋆
         cell64 (pfx + 24#64) (lkMixHash preH (lkHashStrBytes bs 11#64)) ⋆
         region (pfx + 32#64) (cap2 - 32) ⋆
         LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
         cell64 (s + 8#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
         cell64 (s + 16#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
         cell64 (s + 24#64) (BitVec.ofNat 64 lkNestedBytes.length) ⋆
         bytes (s + 32#64) (lkNestedBytes ++ [0]) ⋆
         region (s + BitVec.ofNat 64 (32 + (lkNestedBytes.length + 1)))
           (cap1 - (32 + (lkNestedBytes.length + 1))) ⋆ Eq mFix0) m2 →
        lkDecCoreSpec (rt, pfx, ()) m2 Q0 (fun _ _ _ _ => False) →
        lkDecCoreSpec (rt, pfx, ()) m2 (fun r m' => Q0 r m' ∧ Inv m') (fun _ _ _ _ => False)))
    (hSpec : lkIndCheckNoNestedAuxSpec (lkIndMkAsciiNameSpec lkNestedBytes)
      Env.Spec.lkPsetInitSpec lkPsetInsertStrongSpec lkPsetDestroySpec
      (rt, pool, e, ()) m Q (fun _ _ _ _ => False)) :
    lkIndCheckNoNestedAuxSpec (lkIndMkAsciiNameSpec lkNestedBytes)
      Env.Spec.lkPsetInitSpec lkPsetInsertStrongSpec lkPsetDestroySpec
      (rt, pool, e, ()) m (fun r m' => Q r m' ∧ Inv m') (fun _ _ _ _ => False) := by
  rcases hBase with ⟨regs0, live0, rm0, mFix0, hm0, hOomInv, hDecS, hDecPfx⟩
  dsimp only [lkIndCheckNoNestedAuxSpec, lkCps, lkIndMkAsciiNameSpec] at hSpec ⊢
  rcases hSpec with ⟨regsM, liveM, rmM, RM, hmM, hOomM, hContM⟩
  obtain ⟨mRM, hmMEq, hRMm⟩ := sep_tighten_r hmM
  obtain ⟨_, hm0Mh, hm0R⟩ := sep_tighten_r (by fperm hm0 :
    (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆ Eq mFix0)) m)
  obtain ⟨_, hmMMh, hmMR⟩ := sep_tighten_r (by fperm hmMEq :
    (MultiHeapInv rt regsM liveM ⋆ (lkRtMetaMem rt rmM ⋆ Eq mRM)) m)
  obtain ⟨hRgEq, hLvEq, hMhREq⟩ := multiHeapInv_det_split hm0Mh hmMMh
  subst hRgEq; subst hLvEq; subst hMhREq
  have hRtDom : ∀ {ra rb : LkRtMeta} {ma mb : Mem 64},
      lkRtMetaMem rt ra ma → lkRtMetaMem rt rb mb → ∀ k, k ∈ ma ↔ k ∈ mb := by
    have hStep8 : ∀ {a v : BitVec 64} {n : Nat} {mx : Mem 64}, n + 8 ≤ 2 ^ 64 →
        (region a n ⋆ cell64 (a + BitVec.ofNat 64 n) v) mx → region a (n + 8) mx :=
      fun hfit hm => reg_merge_i7 rfl hfit (sep_mono_r (fun _ hc => cell_to_region (b := 8) hc) hm)
    have hToR : ∀ (r : LkRtMeta) (mx : Mem 64), lkRtMetaMem rt r mx →
        region (rt + 1552#64) 48 mx := fun r mx hmx => by
      dsimp only [lkRtMetaMem] at hmx
      have h0 : (((((cell64 (rt + 1552#64) r.delStack ⋆
          cell64 (rt + 1552#64 + 8#64) (BitVec.ofNat 64 r.delLen)) ⋆
          cell64 (rt + 1552#64 + 16#64) (BitVec.ofNat 64 r.delCap)) ⋆
          cell64 (rt + 1552#64 + 24#64) (BitVec.ofNat 64 r.liveObjs)) ⋆
          cell64 (rt + 1552#64 + 32#64) (BitVec.ofNat 64 r.liveMpzLimbs)) ⋆
          cell64 (rt + 1552#64 + 40#64) (BitVec.ofNat 64 r.oomDrops)) mx := by
        have e1 : rt + 1552#64 + 8#64 = rt + 1560#64 := by bv_omega
        have e2 : rt + 1552#64 + 16#64 = rt + 1568#64 := by bv_omega
        have e3 : rt + 1552#64 + 24#64 = rt + 1576#64 := by bv_omega
        have e4 : rt + 1552#64 + 32#64 = rt + 1584#64 := by bv_omega
        have e5 : rt + 1552#64 + 40#64 = rt + 1592#64 := by bv_omega
        rw [e1, e2, e3, e4, e5]; fperm hmx
      exact hStep8 (n := 40) (by decide) (sep_mono (fun _ h40 =>
        hStep8 (n := 32) (by decide) (sep_mono (fun _ h32 =>
        hStep8 (n := 24) (by decide) (sep_mono (fun _ h24 =>
        hStep8 (n := 16) (by decide) (sep_mono (fun _ h16 =>
        hStep8 (n := 8) (by decide) (sep_mono (fun _ h8 => cell_to_region (b := 8) h8) h16))
          h24)) h32)) h40)) h0)
    intro ra rb ma mb ha hb k; rw [region_mem_iff (hToR ra ma ha), region_mem_iff (hToR rb mb hb)]
  obtain ⟨mRt1, mR1, hu1, hd1, hRt1, hR1⟩ := sep_iff.mp hmMR
  obtain ⟨mRt0, mR0, hu0, hd0, hRt0, hR0⟩ := sep_iff.mp hm0R
  subst hR1; subst hR0
  have hmRMEq : mRM = mFix0 := sep_same_dom_compl_eq_i7
    (hRtDom hRt1 hRt0) (fun _ => Iff.rfl) hu1 hd1 hu0 hd0
  subst mRM
  refine ⟨regs0, live0, rmM, Eq mFix0, hmMEq, fun m1 hoom hm1 =>
    ⟨hOomM m1 hoom (sep_mono_r (fun _ h => h ▸ hRMm) hm1),
      hOomInv regs0 rmM m1 (sameRegionsGeom_refl_i7 regs0) hm1⟩, fun s m1 hS => ?_⟩
  rcases hS with ⟨regs1, cap1, hg1, hsNe, hsAl, hsNs, htot1, hcap1, hlsNone, hmS⟩
  have hMk := hContM s m1 ⟨regs1, cap1, hg1, hsNe, hsAl, hsNs, htot1, hcap1, hlsNone,
    sep_mono_r (fun _ h => h ▸ hRMm) hmS⟩
  dsimp only [lkNameMkStrSpec] at hMk ⊢
  rcases hMk with ⟨preH, bs, regsN, liveN, rmN, RN, hHash, hStr, hmN, hOomN, hOkN⟩
  obtain ⟨mRN, hmNEq, hRNm⟩ := sep_tighten_r hmN
  obtain ⟨_, hmSMh, hmSR⟩ := sep_tighten_r (by fperm hmS :
    (MultiHeapInv rt regs1 (live0.insert s cap1) ⋆ _) m1)
  obtain ⟨_, hmNMh, hmNR⟩ := sep_tighten_r (by fperm hmNEq :
    (MultiHeapInv rt regsN liveN ⋆ (lkRtMetaMem rt rmN ⋆ Eq mRN)) m1)
  obtain ⟨hRNEq, hLNEq, hMNREq⟩ := multiHeapInv_det_split hmSMh hmNMh
  subst hRNEq; subst hLNEq; subst hMNREq
  obtain ⟨mRtN, mRN', huN, hdN, hRtN, hRN'⟩ := sep_iff.mp hmNR
  obtain ⟨mRtS, mRS, huS, hdS, hRtS, hRS⟩ := sep_iff.mp hmSR
  subst hRN'
  have hmRN_frame : (LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
      cell64 (s + 16#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
      cell64 (s + 24#64) (BitVec.ofNat 64 lkNestedBytes.length) ⋆
      bytes (s + 32#64) (lkNestedBytes ++ [0]) ⋆
      region (s + BitVec.ofNat 64 (32 + (lkNestedBytes.length + 1)))
        (cap1 - (32 + (lkNestedBytes.length + 1))) ⋆ Eq mFix0) mRN := by
    have hEq := sep_same_dom_compl_eq_i7 (hRtDom hRtN hRtS) (fun _ => Iff.rfl) huN hdN huS hdS
    have hRS' : _ := hEq ▸ hRS
    fperm hRS'
  refine ⟨preH, bs, regs1, live0.insert s cap1, rmN, Eq mRN, hHash, hStr, hmNEq, ?_, ?_⟩
  · intro m2 hoom hm2
    have hDec1 := hOomN m2 hoom (sep_mono_r (fun _ h => h ▸ hRNm) hm2)
    have hm2Full : (MultiHeapInv rt regs1 (live0.insert s cap1) ⋆ lkRtMetaMem rt rmN ⋆
        LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        cell64 (s + 8#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
        cell64 (s + 16#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
        cell64 (s + 24#64) (BitVec.ofNat 64 lkNestedBytes.length) ⋆
        bytes (s + 32#64) (lkNestedBytes ++ [0]) ⋆
        region (s + BitVec.ofNat 64 (32 + (lkNestedBytes.length + 1)))
          (cap1 - (32 + (lkNestedBytes.length + 1))) ⋆ Eq mFix0) m2 := by
      have t := sep_mono_r (fun _ h => h ▸ hmRN_frame) hm2; fperm t
    refine lkDecCoreSpec_mono_s _ _ _ _ _ _
      (lkDecCoreSpec_scalar_pres (P := fun mx => mx = m2) (Or.inr rfl) rfl hDec1) ?_
    rintro _ m3 ⟨hDec2, rfl, _⟩
    exact hDecS s cap1 regs1 rmN m3 _ hg1 hsNe hsNs hlsNone hm2Full hDec2
  · intro pfx m2 hPfx
    rcases hPfx with ⟨regs2, cap2, hg2, hpNe, hpAl, hpNs, h32, hcap2, hlpNone, hmPfx⟩
    have hAfter := hOkN pfx m2 ⟨regs2, cap2, hg2, hpNe, hpAl, hpNs, h32, hcap2, hlpNone,
      sep_mono_r (fun _ h => h ▸ hRNm) hmPfx⟩
    rw [ite_eq_right hpNe] at hAfter ⊢
    have hmPfxFull : (MultiHeapInv rt regs2 ((live0.insert s cap1).insert pfx cap2) ⋆
        (lkRtMetaMem rt { rmN with liveObjs := (BitVec.ofNat 64 rmN.liveObjs + 1#64).toNat } ⋆
         LeanObjHdr.bytesRep.atPtr pfx (lkMkCtorHdr 1 2 8) ⋆
         cell64 (pfx + 8#64) 1#64 ⋆ cell64 (pfx + 16#64) s ⋆
         cell64 (pfx + 24#64) (lkMixHash preH (lkHashStrBytes bs 11#64)) ⋆
         region (pfx + 32#64) (cap2 - 32) ⋆
         LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
         cell64 (s + 8#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
         cell64 (s + 16#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
         cell64 (s + 24#64) (BitVec.ofNat 64 lkNestedBytes.length) ⋆
         bytes (s + 32#64) (lkNestedBytes ++ [0]) ⋆
         region (s + BitVec.ofNat 64 (32 + (lkNestedBytes.length + 1)))
           (cap1 - (32 + (lkNestedBytes.length + 1))) ⋆ Eq mFix0)) m2 := by
      have t := sep_mono_r (fun _ h => h ▸ hmRN_frame) hmPfx; fperm t
    obtain ⟨mPfxFix, hmPfxEq, hPfxFix⟩ := sep_tighten_r hmPfxFull
    have hDecPfx' : ∀ {regs' : List RegionEntry} {mx : Mem 64} {Q0 : Post [i32]},
        SameRegionsGeom regs2 regs' →
        (MultiHeapInv rt regs' ((live0.insert s cap1).insert pfx cap2) ⋆ Eq mPfxFix) mx →
        lkDecCoreSpec (rt, pfx, ()) mx Q0 (fun _ _ _ _ => False) →
        lkDecCoreSpec (rt, pfx, ()) mx (fun r m' => Q0 r m' ∧ Inv m')
          (fun _ _ _ _ => False) := fun {regs' mx Q0} hg' hm' hD =>
      hDecPfx s cap1 pfx cap2 preH bs regs' _ mx Q0
        (sameRegionsGeom_trans_i7 (sameRegionsGeom_trans_i7 hg1 hg2) hg') hsNe hpNe hlsNone
        hlpNone (by have t := sep_mono_r (fun _ h => h ▸ hPfxFix) hm'; fperm t) hD
    have hInit := sfPsetStk_init_pres hmPfxEq hAfter
    refine lkCps_mono c0MheapMallocSpec_mono_s hInit fun ⟨ps, ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢
    by_cases hps0 : ps = 0#64
    · rw [ite_eq_left hps0] at h3 ⊢
      rcases h3 with ⟨hDec, r', hg', hm'⟩
      exact hDecPfx' hg' hm' hDec
    · rw [ite_eq_right hps0] at h3 ⊢
      refine lkCps_mono lkPsetInitSpecE_mono_s h3 fun () m4 h4 =>
        lkCps_mono c0MheapMallocSpec_mono_s h4 fun ⟨stk, ⟨⟩⟩ m5 h5 => ?_
      dsimp only at h5 ⊢
      by_cases hstk0 : stk = 0#64
      · rw [ite_eq_left hstk0] at h5 ⊢
        refine lkCps_mono lkPsetDestroySpec_mono_s h5 fun () m6 h6 =>
          lkCps_mono c0MheapFreeSpec_mono_s h6 fun () m7 ⟨hDec, r', hg', hm'⟩ =>
            hDecPfx' hg' hm' hDec
      · rw [ite_eq_right hstk0] at h5 ⊢
        rcases h5 with ⟨⟨slots0, R0, hLen32, hmArr0, hk4⟩, hInv5, hCap5⟩
        obtain ⟨R1, hmArr1, hkArr1⟩ :=
          sfSlotArrUpdate_pres_stkInv (slots' := slots0.set 0 (e, 0#64))
          (minB := 512) (by simp) (by rw [hLen32]; decide) hInv5 hCap5 (by rw [hLen32]; decide)
          hmArr0 hk4
        refine ⟨slots0, R1, hLen32, hmArr1, fun m6 hm6 => ?_⟩
        obtain ⟨⟨fuel, hLoop⟩, hInv6, hCap6⟩ := hkArr1 m6 hm6
        exact ⟨fuel, lkNestedFindLoop_pres_stkInv hDecPfx' hInv6 hCap6 hLoop⟩

/-- Lifts `lkIndCheckNoNestedAuxSpec_pres` directly into `lkIndPreK 8 Γext Ψ ro` by unwrapping
and re-entering all `4` `lkIndPreK 6` callees (`lk_ind_mk_nested_name`, `lk_pset_init`,
`lk_pset_insert`, `lk_pset_destroy`), discharging `SfPrecheckLeafPres.noNest_pres`! -/
theorem lkIndPre8_noNested_pres {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool e : BitVec 64} {Inv : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hBase : ∃ regs0 live0 rm0 mFix0,
      (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ Eq mFix0) m ∧
      (∀ regs' rm' m1, SameRegionsGeom regs0 regs' →
        (MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm' ⋆ Eq mFix0) m1 → Inv m1) ∧
      (∀ s cap1 regs1 rm1 m1 Q0,
        SameRegionsGeom regs0 regs1 → s ≠ 0#64 → isTaggedScalar s = false → live0 s = none →
        (MultiHeapInv rt regs1 (live0.insert s cap1) ⋆ lkRtMetaMem rt rm1 ⋆
         LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
         cell64 (s + 8#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
         cell64 (s + 16#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
         cell64 (s + 24#64) (BitVec.ofNat 64 lkNestedBytes.length) ⋆
         bytes (s + 32#64) (lkNestedBytes ++ [0]) ⋆
         region (s + BitVec.ofNat 64 (32 + (lkNestedBytes.length + 1)))
           (cap1 - (32 + (lkNestedBytes.length + 1))) ⋆ Eq mFix0) m1 →
        lkDecCoreSpec (rt, s, ()) m1 Q0 (fun _ _ _ _ => False) →
        lkDecCoreSpec (rt, s, ()) m1 (fun r m' => Q0 r m' ∧ Inv m') (fun _ _ _ _ => False)) ∧
      (∀ s cap1 pfx cap2 preH bs regs2 rm2 m2 Q0,
        SameRegionsGeom regs0 regs2 →
        s ≠ 0#64 → pfx ≠ 0#64 → live0 s = none → (live0.insert s cap1) pfx = none →
        (MultiHeapInv rt regs2 ((live0.insert s cap1).insert pfx cap2) ⋆ lkRtMetaMem rt rm2 ⋆
         LeanObjHdr.bytesRep.atPtr pfx (lkMkCtorHdr 1 2 8) ⋆
         cell64 (pfx + 8#64) 1#64 ⋆ cell64 (pfx + 16#64) s ⋆
         cell64 (pfx + 24#64) (lkMixHash preH (lkHashStrBytes bs 11#64)) ⋆
         region (pfx + 32#64) (cap2 - 32) ⋆
         LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
         cell64 (s + 8#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
         cell64 (s + 16#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
         cell64 (s + 24#64) (BitVec.ofNat 64 lkNestedBytes.length) ⋆
         bytes (s + 32#64) (lkNestedBytes ++ [0]) ⋆
         region (s + BitVec.ofNat 64 (32 + (lkNestedBytes.length + 1)))
           (cap1 - (32 + (lkNestedBytes.length + 1))) ⋆ Eq mFix0) m2 →
        lkDecCoreSpec (rt, pfx, ()) m2 Q0 (fun _ _ _ _ => False) →
        lkDecCoreSpec (rt, pfx, ()) m2 (fun r m' => Q0 r m' ∧ Inv m') (fun _ _ _ _ => False)))
    (hCall : Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_ind_check_no_nested_aux" ty3 [i32]
      (rt, pool, e, ()) m Q (fun _ _ _ _ => False)) :
    Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_ind_check_no_nested_aux" ty3 [i32]
      (rt, pool, e, ()) m (fun r m' => Q r m' ∧ Inv m') (fun _ _ _ _ => False) := by
  have hMapLoop : ∀ {S1 S2 : Spec ty4 [i32]} {D1 D2 : Spec ty2 []}
      {pfx ps : BitVec 64} {fuel : Nat} {cap stk top : BitVec 64}
      {slots : List (BitVec 64 × BitVec 64)} {mx : Mem 64} {Q0 : Post [i32]},
      SpecMono S1 →
      (∀ xs my Q1, S1 xs my Q1 (fun _ _ _ _ => False) → S2 xs my Q1 (fun _ _ _ _ => False)) →
      (∀ xs my Q1, D1 xs my Q1 (fun _ _ _ _ => False) → D2 xs my Q1 (fun _ _ _ _ => False)) →
      lkNestedFindLoop S1 D1 rt pool pfx ps fuel cap stk top slots mx Q0 →
      lkNestedFindLoop S2 D2 rt pool pfx ps fuel cap stk top slots mx Q0 := by
    intro S1 S2 D1 D2 pfx ps fuel
    induction fuel with
    | zero =>
      intro cap stk top slots mx Q0 _ hS hD hl; dsimp only [lkNestedFindLoop] at hl ⊢
      by_cases ht : top = 0#64
      · rw [ite_eq_left ht] at hl ⊢
        dsimp only [lkNestedLoopExit] at hl ⊢
        exact lkCps_mono c0MheapFreeSpec_mono_s hl fun () _ h1 => hD _ _ _ h1
      · rw [ite_eq_right ht] at hl ⊢; exact hl
    | succ f' ih =>
      intro cap stk top slots mx Q0 hS1m hS hD hl; dsimp only [lkNestedFindLoop] at hl ⊢
      by_cases ht : top = 0#64
      · rw [ite_eq_left ht] at hl ⊢
        dsimp only [lkNestedLoopExit] at hl ⊢
        exact lkCps_mono c0MheapFreeSpec_mono_s hl fun () _ h1 => hD _ _ _ h1
      · rw [ite_eq_right ht] at hl ⊢
        rcases hl with ⟨h1, h2, h3, h4, hT⟩; refine ⟨h1, h2, h3, h4, ?_⟩
        refine lkCps_mono lkObjTagSpec_mono_s hT fun ⟨tag, ⟨⟩⟩ m1 hBr => ?_
        dsimp only at hBr ⊢
        by_cases hLf : tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32
        · rw [ite_eq_left hLf] at hBr ⊢
          refine lkNestedPredCps_mono_s hBr fun hit m2 h2 => ?_
          by_cases hh : hit = true
          · rw [ite_eq_left hh] at h2 ⊢
            dsimp only [lkNestedLoopExit] at h2 ⊢
            exact lkCps_mono c0MheapFreeSpec_mono_s h2 fun () _ h3 => hD _ _ _ h3
          · rw [ite_eq_right hh] at h2 ⊢; exact ih hS1m hS hD h2
        · rw [ite_eq_right hLf] at hBr ⊢
          have hAc : ∀ my, lkNestedAfterCache D1 rt pool pfx ps
              (slots.getD (top - 1#64).toNat (0#64, 0#64)).1
              (slots.getD (top - 1#64).toNat (0#64, 0#64)).2 tag cap stk (top - 1#64) slots Q0
              (fun c s t sl m' => lkNestedFindLoop S1 D1 rt pool pfx ps f' c s t sl m' Q0) my →
              lkNestedAfterCache D2 rt pool pfx ps
              (slots.getD (top - 1#64).toNat (0#64, 0#64)).1
              (slots.getD (top - 1#64).toNat (0#64, 0#64)).2 tag cap stk (top - 1#64) slots Q0
              (fun c s t sl m' => lkNestedFindLoop S2 D2 rt pool pfx ps f' c s t sl m' Q0) my := by
            intro my ha; dsimp only [lkNestedAfterCache] at ha ⊢
            refine lkNestedPredCps_mono_s ha fun hit m3 h3 => ?_
            by_cases hh : hit = true
            · rw [ite_eq_left hh] at h3 ⊢
              dsimp only [lkNestedLoopExit] at h3 ⊢
              exact lkCps_mono c0MheapFreeSpec_mono_s h3 fun () _ h4 => hD _ _ _ h4
            · rw [ite_eq_right hh] at h3 ⊢
              by_cases hSk : tag.ule 4#32 = true ∨ tag = 9#32
              · rw [ite_eq_left hSk] at h3 ⊢; exact ih hS1m hS hD h3
              · rw [ite_eq_right hSk] at h3 ⊢
                by_cases hGr : cap.ult (top - 1#64 + 3#64) = true
                · rw [ite_eq_left hGr] at h3 ⊢
                  let ncap := (cap <<< (1 : Nat)) + 3#64
                  by_cases hOv : ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true
                  · rw [ite_eq_left hOv] at h3 ⊢
                    dsimp only [lkNestedLoopExit] at h3 ⊢
                    exact lkCps_mono c0MheapFreeSpec_mono_s h3 fun () _ h4 => hD _ _ _ h4
                  · rw [ite_eq_right hOv] at h3 ⊢
                    refine lkCps_mono c0MheapReallocSpec_mono_s h3 fun ⟨np, ⟨⟩⟩ m4 h4 => ?_
                    dsimp only at h4 ⊢
                    by_cases hnp : np = 0#64
                    · rw [ite_eq_left hnp] at h4 ⊢
                      dsimp only [lkNestedLoopExit] at h4 ⊢
                      exact lkCps_mono c0MheapFreeSpec_mono_s h4 fun () _ h5 => hD _ _ _ h5
                    · rw [ite_eq_right hnp] at h4 ⊢
                      rcases h4 with ⟨sl', hp'⟩
                      exact ⟨sl', lkNestedPushChildren_mono_s hp' fun _ _ _ hn => ih hS1m hS hD hn⟩
                · rw [ite_eq_right hGr] at h3 ⊢
                  exact lkNestedPushChildren_mono_s h3 fun _ _ _ hn => ih hS1m hS hD hn
          refine lkCps_mono lkIsLikelyUnsharedSpec_mono_s hBr fun ⟨unsh, ⟨⟩⟩ m2 h2 => ?_
          dsimp only at h2 ⊢
          by_cases hu : unsh = 0#32
          · rw [ite_eq_left hu] at h2 ⊢
            refine hS _ _ _ (lkCps_mono hS1m h2 fun ⟨ins, ⟨⟩⟩ m3 h3 => ?_)
            dsimp only at h3 ⊢
            by_cases hi2 : ins = 2#32
            · rw [ite_eq_left hi2] at h3 ⊢
              dsimp only [lkNestedLoopExit] at h3 ⊢
              exact lkCps_mono c0MheapFreeSpec_mono_s h3 fun () _ h4 => hD _ _ _ h4
            · rw [ite_eq_right hi2] at h3 ⊢
              by_cases hi0 : ins = 0#32
              · rw [ite_eq_left hi0] at h3 ⊢; exact ih hS1m hS hD h3
              · rw [ite_eq_right hi0] at h3 ⊢; exact hAc m3 h3
          · rw [ite_eq_right hu] at h2 ⊢; exact hAc m2 h2
  have hUnwrapS : ∀ {M1 M2 : Spec ty1 ty1} {I1 I2 : Spec ty1 []}
      {S1 S2 : Spec ty4 [i32]} {D1 D2 : Spec ty2 []} {Q0 : Post [i32]},
      SpecMono M2 → SpecMono I2 → SpecMono S1 →
      (∀ xs my Q1, M1 xs my Q1 (fun _ _ _ _ => False) → M2 xs my Q1 (fun _ _ _ _ => False)) →
      (∀ xs my Q1, I1 xs my Q1 (fun _ _ _ _ => False) → I2 xs my Q1 (fun _ _ _ _ => False)) →
      (∀ xs my Q1, S1 xs my Q1 (fun _ _ _ _ => False) → S2 xs my Q1 (fun _ _ _ _ => False)) →
      (∀ xs my Q1, D1 xs my Q1 (fun _ _ _ _ => False) → D2 xs my Q1 (fun _ _ _ _ => False)) →
      lkIndCheckNoNestedAuxSpec M1 I1 S1 D1 (rt, pool, e, ()) m Q0 (fun _ _ _ _ => False) →
      lkIndCheckNoNestedAuxSpec M2 I2 S2 D2 (rt, pool, e, ()) m Q0 (fun _ _ _ _ => False) := by
    intro M1 M2 I1 I2 S1 S2 D1 D2 Q0 hM2m hI2m hS1m hM hI hS hD hSpec
    dsimp only [lkIndCheckNoNestedAuxSpec] at hSpec ⊢
    refine lkCps_mono hM2m (hM _ _ _ hSpec) fun ⟨pfx, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases hp0 : pfx = 0#64
    · rw [ite_eq_left hp0] at h1 ⊢; exact h1
    · rw [ite_eq_right hp0] at h1 ⊢
      refine lkCps_mono c0MheapMallocSpec_mono_s h1 fun ⟨ps, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases hps0 : ps = 0#64
      · rw [ite_eq_left hps0] at h2 ⊢; exact h2
      · rw [ite_eq_right hps0] at h2 ⊢
        refine lkCps_mono hI2m (hI _ _ _ h2) fun () m3 h3 =>
          lkCps_mono c0MheapMallocSpec_mono_s h3 fun ⟨stk, ⟨⟩⟩ m4 h4 => ?_
        dsimp only at h4 ⊢
        by_cases hstk0 : stk = 0#64
        · rw [ite_eq_left hstk0] at h4 ⊢; exact hD _ _ _ h4
        · rw [ite_eq_right hstk0] at h4 ⊢
          rcases h4 with ⟨sl0, R0, hl, hmA, hk4⟩
          exact ⟨sl0, R0, hl, hmA, fun m5 hm5 =>
            let ⟨fl, hL⟩ := hk4 m5 hm5
            ⟨fl, hMapLoop (S1 := S1) (S2 := S2) (D1 := D1) (D2 := D2) hS1m hS hD hL⟩⟩
  have hMkMono : SpecMono (lkIndMkAsciiNameSpec lkNestedBytes) := by
    rintro ⟨rt', ⟨⟩⟩ mx Q1 Q2 _ _ ⟨r, l, rm, R, hm, ho, hk⟩ hi
    exact ⟨r, l, rm, R, hm, fun m1 h1 h2 => hi _ _ (ho m1 h1 h2), fun s m1 hs =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨a, b, r', l', rm', R', h1, h2, hm', ho', hk'⟩ hi' =>
        ⟨a, b, r', l', rm', R', h1, h2, hm', fun m2 h3 h4 =>
          lkDecCoreSpec_mono_s _ _ _ _ _ _ (ho' m2 h3 h4) fun _ _ hd =>
            lkDecCoreSpec_mono_s _ _ _ _ _ _ hd fun _ _ hq => hi' _ _ hq,
          fun p m2 hp => hi' _ _ (hk' p m2 hp)⟩) (hk s m1 hs) hi⟩
  have hcMono : ∀ {as bs : List Ty} (nm : Sym),
      SpecMono (Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) nm as bs) :=
    fun _ _ _ _ _ _ _ ⟨Q', hc, hQ'⟩ hi => ⟨Q', hc, fun r m' h => hi r m' (hQ' r m' h)⟩
  rcases hCall with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hNn, hQ1⟩ := lkIndPre8_unwrap_noNested hc
  have hUnw := hUnwrapS
    (M2 := lkIndMkAsciiNameSpec lkNestedBytes) (I2 := Env.Spec.lkPsetInitSpec)
    (S2 := lkPsetInsertStrongSpec) (D2 := lkPsetDestroySpec)
    hMkMono lkPsetInitSpecE_mono_s (hcMono "lk_pset_insert")
    (fun ⟨_, ⟨⟩⟩ _ _ ⟨_, h, hq⟩ => let ⟨_, hs, hq'⟩ := lkIndPre6_unwrap_mkNested h
      hMkMono _ _ _ _ _ _ hs fun r m' hx => hq r m' (hq' r m' hx))
    (fun ⟨_, ⟨⟩⟩ _ _ ⟨_, h, hq⟩ => let ⟨_, hs, hq'⟩ := lkIndPreK_unwrap_psetInit (Or.inl rfl) h
      lkPsetInitSpecE_mono_s _ _ _ _ _ _ hs fun r m' hx => hq r m' (hq' r m' hx))
    (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ ⟨_, h, hq⟩ =>
      let ⟨_, hs, hq'⟩ := lkIndPreK_unwrap_psetInsert (Or.inl rfl) h
      lkPsetInsertStrongSpec_mono_s _ _ _ _ _ _ hs fun r m' hx => hq r m' (hq' r m' hx))
    (fun ⟨_, _, ⟨⟩⟩ _ _ ⟨_, h, hq⟩ =>
      let ⟨_, hs, hq'⟩ := lkIndPreK_unwrap_psetDestroy (Or.inl rfl) h
      lkPsetDestroySpec_mono_s _ _ _ _ _ _ hs fun r m' hx => hq r m' (hq' r m' hx)) hNn
  have hPres := lkIndCheckNoNestedAuxSpec_pres hBase hUnw
  have hRe := hUnwrapS
    (M2 := Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_ind_mk_nested_name" ty1 ty1)
    (I2 := Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_pset_init" ty1 [])
    (S2 := Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_pset_insert" ty4 [i32])
    (D2 := Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_pset_destroy" ty2 [])
    (hcMono "lk_ind_mk_nested_name") (hcMono "lk_pset_init")
    lkPsetInsertStrongSpec_mono_s
    (fun ⟨_, ⟨⟩⟩ _ _ h => ⟨_, lkIndPre6_enter_mkNested h, fun _ _ hx => hx⟩)
    (fun ⟨_, ⟨⟩⟩ _ _ h => ⟨_, lkIndPreK_enter_psetInit (Or.inl rfl) h, fun _ _ hx => hx⟩)
    (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ h =>
      ⟨_, lkIndPreK_enter_psetInsert (Or.inl rfl) h, fun _ _ hx => hx⟩)
    (fun ⟨_, _, ⟨⟩⟩ _ _ h =>
      ⟨_, lkIndPreK_enter_psetDestroy (Or.inl rfl) h, fun _ _ hx => hx⟩) hPres
  exact ⟨fun r m' => Q1 r m' ∧ Inv m', lkIndPre8_enter_noNested hRe,
    fun r m' ⟨hq1, hi⟩ => ⟨hQ0 r m' (hQ1 r m' hq1), hi⟩⟩

/-! ## 2. Exact `320`-Byte Split (`sfRegion320_to_nestedState`) -/

/-- Exact converse of `sfNestedState320_to_region`: splits `region st 320` into the `14` header
fields (`st+0..120`, with `st+48` as `region (st+48) 24` for `lk_lctx_init`) and all `8` `24`-byte
`LkIndObjVec` header regions (`st+128..296`) for `lk_nested_state_new`! -/
theorem sfRegion320_to_nestedState {st : BitVec 64} {m : Mem 64} (h : region st 320 m) :
    ∃ (v0 v8 v16 v24 v32 v40 v72 v80 v96 v104 v112 v120 : BitVec 64) (v88 v92 : BitVec 32),
      (cell64 st v0 ⋆ cell64 (st + 8#64) v8 ⋆ cell64 (st + 16#64) v16 ⋆
       cell64 (st + 24#64) v24 ⋆ cell64 (st + 32#64) v32 ⋆ cell64 (st + 40#64) v40 ⋆
       region (st + 48#64) 24 ⋆ cell64 (st + 72#64) v72 ⋆ cell64 (st + 80#64) v80 ⋆
       cell (t := i32) (st + 88#64) v88 ⋆ cell (t := i32) (st + 92#64) v92 ⋆
       cell64 (st + 96#64) v96 ⋆ cell64 (st + 104#64) v104 ⋆ cell64 (st + 112#64) v112 ⋆
       cell64 (st + 120#64) v120 ⋆
       region (st + 128#64) 24 ⋆ region (st + 152#64) 24 ⋆ region (st + 176#64) 24 ⋆
       region (st + 200#64) 24 ⋆ region (st + 224#64) 24 ⋆ region (st + 248#64) 24 ⋆
       region (st + 272#64) 24 ⋆ region (st + 296#64) 24) m := by
  have sp : ∀ {a : BitVec 64} {n1 n2 n : Nat} {mx : Mem 64},
      n1 + n2 = n → n ≤ 2 ^ 64 → region a n mx →
      (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) mx := fun hs hf hr => by
    rw [← region_merge_eq hs hf] at hr; exact hr
  have h8 : ∀ {a : BitVec 64} {mx : Mem 64}, region a 8 mx → ∃ v : BitVec 64, cell64 a v mx :=
    fun hr => region_to_cell_bits (b := 8) hr
  have h4 : ∀ {a : BitVec 64} {mx : Mem 64}, region a 4 mx →
      ∃ v : BitVec 32, cell (t := i32) a v mx :=
    fun hr => region_to_cell_bits (b := 4) hr
  have hHdrVecs : (region st 128 ⋆ region (st + 128#64) 192) m := sp (by decide) (by decide) h
  have hVecs : ∀ {mx : Mem 64}, region (st + 128#64) 192 mx →
      (region (st + 128#64) 24 ⋆ region (st + 152#64) 24 ⋆ region (st + 176#64) 24 ⋆
       region (st + 200#64) 24 ⋆ region (st + 224#64) 24 ⋆ region (st + 248#64) 24 ⋆
       region (st + 272#64) 24 ⋆ region (st + 296#64) 24) mx := by
    intro mx hr
    have step24 : ∀ {off n2 : Nat} {my : Mem 64}, 24 + n2 ≤ 192 →
        region (st + BitVec.ofNat 64 off) (24 + n2) my →
        ∃ m1 m2, m1.union m2 = my ∧ m1.inter m2 = ∅ ∧
          region (st + BitVec.ofNat 64 off) 24 m1 ∧
          region (st + BitVec.ofNat 64 (off + 24)) n2 m2 := by
      intro off n2 my hle hreg
      obtain ⟨m1, m2, hu, hd, r1, r2⟩ := sep_iff.mp (sp rfl (by omega) hreg)
      have heq : st + BitVec.ofNat 64 off + BitVec.ofNat 64 24 =
          st + BitVec.ofNat 64 (off + 24) := by
        rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 24).symm
      exact ⟨m1, m2, hu, hd, r1, heq ▸ r2⟩
    obtain ⟨m1, r1, hu1, hd1, v1, hr1⟩ := step24 (off := 128) (n2 := 168) (by decide) hr
    obtain ⟨m2, r2, hu2, hd2, v2, hr2⟩ := step24 (off := 152) (n2 := 144) (by decide) hr1
    obtain ⟨m3, r3, hu3, hd3, v3, hr3⟩ := step24 (off := 176) (n2 := 120) (by decide) hr2
    obtain ⟨m4, r4, hu4, hd4, v4, hr4⟩ := step24 (off := 200) (n2 := 96) (by decide) hr3
    obtain ⟨m5, r5, hu5, hd5, v5, hr5⟩ := step24 (off := 224) (n2 := 72) (by decide) hr4
    obtain ⟨m6, r6, hu6, hd6, v6, hr6⟩ := step24 (off := 248) (n2 := 48) (by decide) hr5
    obtain ⟨m7, m8, hu7, hd7, v7, v8⟩ := step24 (off := 272) (n2 := 24) (by decide) hr6
    have t : (region (st + 128#64) 24 ⋆ (region (st + 152#64) 24 ⋆ (region (st + 176#64) 24 ⋆
        (region (st + 200#64) 24 ⋆ (region (st + 224#64) 24 ⋆ (region (st + 248#64) 24 ⋆
        (region (st + 272#64) 24 ⋆ region (st + 296#64) 24))))))) mx :=
      sep_iff.mpr ⟨_, _, hu1, hd1, v1, sep_iff.mpr ⟨_, _, hu2, hd2, v2,
      sep_iff.mpr ⟨_, _, hu3, hd3, v3, sep_iff.mpr ⟨_, _, hu4, hd4, v4,
      sep_iff.mpr ⟨_, _, hu5, hd5, v5, sep_iff.mpr ⟨_, _, hu6, hd6, v6,
      sep_iff.mpr ⟨_, _, hu7, hd7, v7, v8⟩⟩⟩⟩⟩⟩⟩
    fperm t
  have hHdr : ∀ {mx : Mem 64}, region st 128 mx →
      ∃ v0 v8 v16 v24 v32 v40 v72 v80 v96 v104 v112 v120 v88 v92,
        (cell64 st v0 ⋆ cell64 (st + 8#64) v8 ⋆ cell64 (st + 16#64) v16 ⋆
         cell64 (st + 24#64) v24 ⋆ cell64 (st + 32#64) v32 ⋆ cell64 (st + 40#64) v40 ⋆
         region (st + 48#64) 24 ⋆ cell64 (st + 72#64) v72 ⋆ cell64 (st + 80#64) v80 ⋆
         cell (t := i32) (st + 88#64) v88 ⋆ cell (t := i32) (st + 92#64) v92 ⋆
         cell64 (st + 96#64) v96 ⋆ cell64 (st + 104#64) v104 ⋆ cell64 (st + 112#64) v112 ⋆
         cell64 (st + 120#64) v120) mx := by
    intro mx hr
    have step8 : ∀ {off n2 : Nat} {a : BitVec 64} {my : Mem 64},
        8 + n2 ≤ 128 → region (a + BitVec.ofNat 64 off) (8 + n2) my →
        ∃ (v : BitVec 64) (m1 m2 : Mem 64), m1.union m2 = my ∧ m1.inter m2 = ∅ ∧
          cell64 (a + BitVec.ofNat 64 off) v m1 ∧
          region (a + BitVec.ofNat 64 (off + 8)) n2 m2 := by
      intro off n2 a my hle hreg
      obtain ⟨m1, m2, hu, hd, r1, r2⟩ := sep_iff.mp (sp rfl (by omega) hreg)
      obtain ⟨v, c1⟩ := h8 r1
      have heq : a + BitVec.ofNat 64 off + BitVec.ofNat 64 8 =
          a + BitVec.ofNat 64 (off + 8) := by
        rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 8).symm
      exact ⟨v, m1, m2, hu, hd, c1, heq ▸ r2⟩
    have step4 : ∀ {off n2 : Nat} {a : BitVec 64} {my : Mem 64},
        4 + n2 ≤ 128 → region (a + BitVec.ofNat 64 off) (4 + n2) my →
        ∃ (v : BitVec 32) (m1 m2 : Mem 64), m1.union m2 = my ∧ m1.inter m2 = ∅ ∧
          cell (t := i32) (a + BitVec.ofNat 64 off) v m1 ∧
          region (a + BitVec.ofNat 64 (off + 4)) n2 m2 := by
      intro off n2 a my hle hreg
      obtain ⟨m1, m2, hu, hd, r1, r2⟩ := sep_iff.mp (sp rfl (by omega) hreg)
      obtain ⟨v, c1⟩ := h4 r1
      have heq : a + BitVec.ofNat 64 off + BitVec.ofNat 64 4 =
          a + BitVec.ofNat 64 (off + 4) := by
        rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 4).symm
      exact ⟨v, m1, m2, hu, hd, c1, heq ▸ r2⟩
    have hr0 : region (st + BitVec.ofNat 64 0) (8 + 120) mx := by simpa using hr
    obtain ⟨v0, m0, m1, hu0, hd0, c0, r1⟩ := step8 (off := 0) (n2 := 120) (by decide) hr0
    have c0' : cell64 st v0 m0 := by simpa using c0
    obtain ⟨v8, m8, m2, hu8, hd8, c8, r2⟩ := step8 (off := 8) (n2 := 112) (by decide) r1
    obtain ⟨v16, m16, m3, hu16, hd16, c16, r3⟩ := step8 (off := 16) (n2 := 104) (by decide) r2
    obtain ⟨v24, m24, m4, hu24, hd24, c24, r4⟩ := step8 (off := 24) (n2 := 96) (by decide) r3
    obtain ⟨v32, m32, m5, hu32, hd32, c32, r5⟩ := step8 (off := 32) (n2 := 88) (by decide) r4
    obtain ⟨v40, m40, m6, hu40, hd40, c40, r6⟩ := step8 (off := 40) (n2 := 80) (by decide) r5
    obtain ⟨m48, m7, hu48, hd48, r48, r7⟩ :=
      sep_iff.mp (sp (n1 := 24) (n2 := 56) rfl (by decide) r6)
    have r7' : region (st + BitVec.ofNat 64 72) (8 + 48) m7 := by
      have e : st + BitVec.ofNat 64 48 + BitVec.ofNat 64 24 = st + BitVec.ofNat 64 72 := by
        bv_omega
      exact e ▸ r7
    obtain ⟨v72, m72, m8', hu72, hd72, c72, r8'⟩ := step8 (off := 72) (n2 := 48) (by decide) r7'
    obtain ⟨v80, m80, m9, hu80, hd80, c80, r9⟩ := step8 (off := 80) (n2 := 40) (by decide) r8'
    obtain ⟨v88, m88, m10, hu88, hd88, c88, r10⟩ := step4 (off := 88) (n2 := 36) (by decide) r9
    obtain ⟨v92, m92, m11, hu92, hd92, c92, r11⟩ := step4 (off := 92) (n2 := 32) (by decide) r10
    obtain ⟨v96, m96, m12, hu96, hd96, c96, r12⟩ := step8 (off := 96) (n2 := 24) (by decide) r11
    obtain ⟨v104, m104, m13, hu104, hd104, c104, r13⟩ :=
      step8 (off := 104) (n2 := 16) (by decide) r12
    obtain ⟨v112, m112, m120, hu112, hd112, c112, r120⟩ :=
      step8 (off := 112) (n2 := 8) (by decide) r13
    obtain ⟨v120, c120⟩ := h8 r120
    refine ⟨v0, v8, v16, v24, v32, v40, v72, v80, v96, v104, v112, v120, v88, v92, ?_⟩
    have t : (cell64 st v0 ⋆ (cell64 (st + 8#64) v8 ⋆ (cell64 (st + 16#64) v16 ⋆
        (cell64 (st + 24#64) v24 ⋆ (cell64 (st + 32#64) v32 ⋆ (cell64 (st + 40#64) v40 ⋆
        (region (st + 48#64) 24 ⋆ (cell64 (st + 72#64) v72 ⋆ (cell64 (st + 80#64) v80 ⋆
        (cell (t := i32) (st + 88#64) v88 ⋆ (cell (t := i32) (st + 92#64) v92 ⋆
        (cell64 (st + 96#64) v96 ⋆ (cell64 (st + 104#64) v104 ⋆
        (cell64 (st + 112#64) v112 ⋆ cell64 (st + 120#64) v120)))))))))))))) mx :=
      sep_iff.mpr ⟨_, _, hu0, hd0, c0', sep_iff.mpr ⟨_, _, hu8, hd8, c8,
      sep_iff.mpr ⟨_, _, hu16, hd16, c16, sep_iff.mpr ⟨_, _, hu24, hd24, c24,
      sep_iff.mpr ⟨_, _, hu32, hd32, c32, sep_iff.mpr ⟨_, _, hu40, hd40, c40,
      sep_iff.mpr ⟨_, _, hu48, hd48, r48, sep_iff.mpr ⟨_, _, hu72, hd72, c72,
      sep_iff.mpr ⟨_, _, hu80, hd80, c80, sep_iff.mpr ⟨_, _, hu88, hd88, c88,
      sep_iff.mpr ⟨_, _, hu92, hd92, c92, sep_iff.mpr ⟨_, _, hu96, hd96, c96,
      sep_iff.mpr ⟨_, _, hu104, hd104, c104,
      sep_iff.mpr ⟨_, _, hu112, hd112, c112, c120⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    fperm t
  obtain ⟨mH, mV, huHV, hdHV, rH, rV⟩ := sep_iff.mp hHdrVecs
  obtain ⟨v0, v8, v16, v24, v32, v40, v72, v80, v96, v104, v112, v120, v88, v92, cH⟩ := hHdr rH
  refine ⟨v0, v8, v16, v24, v32, v40, v72, v80, v96, v104, v112, v120, v88, v92, ?_⟩
  have t := sep_iff.mpr ⟨mH, mV, huHV, hdHV, cH, hVecs rV⟩; fperm t

end

#assert_std3 sfPsetStk_init_pres
#assert_std3 lkNestedPushChildren_pres_stkInv
#assert_std3 lkNestedFindLoop_pres_stkInv
#assert_std3 lkIndCheckNoNestedAuxSpec_pres
#assert_std3 lkIndPre8_noNested_pres
#assert_std3 sfRegion320_to_nestedState

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7State
