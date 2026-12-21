/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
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
# Wave-E6 Inductive Stage 0 Compiled Walk (`SingleFile/UnivIndStagesInner7StateNew`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
complete compiled C0 discharge of Stage 0 (`lk_ind_state_new` inside `lkIndPreK 13 Γext Ψ ro`):

1. **`sfIndStateNewPinMem`**: exact `6`-word immutable header pin (`st+0=rt`, `st+8=pool`,
   `st+16=env`, `st+24=ops`, `st+72=lps`, `st+80=np`), directly entailing Stage 0's `pool`/`env`
   pin in `SfIndCoreStagesInner7`.
2. **`lkIndStateNew_init288_compiled`**: walks real compiled `lkIndStateNewSpec (lkIndPreK 13)`
   through `c0_mheap_malloc(rt, 288)` (`sfLiveExtCore_malloc_scratch`),
   `sfRegion288_to_indStateInit`, all `288` bytes of field initialization (`mWr64`, `lk_lctx_init`,
   `lk_decl_induct_lparams`, `lk_decl_induct_nparams`, `lk_unbox`, `lk_decl_is_unsafe_induct`,
   `mWr32`/`mRd32`, and `4 × lk_ind_objvec_init`), producing the exact clean `lkIndState288Mem` +
   `sfScratchOwn rt 288`!
3. **`lkIndMkAsciiName_frame_pres`**: unconditionally frames any disjoint `P` across
   `lkIndMkAsciiNameSpec bs` (both string allocation and `lkNameMkStrSpec`) via
   `multiHeapInv_det_split` + `hasFixedDom_lkRtMetaMem`.
4. **`lkIndStateNewZeroLoop_frame_pres`** & **`lkIndStateNewTail_pin_compiled`**: walks both the
   `sz = 0#64` and `sz ≠ 0#64` paths of `lkIndStateNewTail` (all `3 × c0_mheap_malloc` scratch
   arrays, OOM rollback, and `lkIndStateNewZeroLoop` induction), preserving
   `sfIndStateNewPinMem`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7StateNew

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2 (lkMkStringHdr)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters (lkNameMkStrSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (lkCps lkCps_mono SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesInner7StateNew leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)

/-! ## Private Pure Read-Only & Frame Helpers -/

private theorem cCall1_fieldGet_ro_s7 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {f : Sym} {idx : Nat} {d : BitVec 64} {P : Mem 64 → Prop} {k : BitVec 64 → Mem 64 → Prop}
    {m : Mem 64}
    (hUnw : ∀ Q, lkIndPreK 13 Γext Ψ ro f ty1 ty1 (d, ()) m Q (fun _ _ _ _ => False) →
      ∃ Q', lkFieldGetSpec idx (d, ()) m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m')
    (hEnt : ∀ Q, lkFieldGetSpec idx (d, ()) m Q (fun _ _ _ _ => False) →
      lkIndPreK 13 Γext Ψ ro f ty1 ty1 (d, ()) m Q (fun _ _ _ _ => False))
    (hP : P m) (hCall : cCall1 (lkIndPreK 13 Γext Ψ ro) f ty1 i64 (d, ()) k m) :
    cCall1 (lkIndPreK 13 Γext Ψ ro) f ty1 i64 (d, ()) (fun v m' => k v m' ∧ P m' ∧ m' = m) m := by
  rcases hCall with ⟨Q0, hc0, hQ0⟩
  obtain ⟨Q1, ⟨v, R, hm, hq1⟩, hQ1⟩ := hUnw Q0 hc0
  exact ⟨fun (x, ()) m' => Q1 (x, ()) m' ∧ P m' ∧ m' = m,
    hEnt _ ⟨v, R, hm, hq1, hP, rfl⟩,
    fun ⟨x, ⟨⟩⟩ m' ⟨hq, hp, heq⟩ => ⟨hQ0 (x, ()) m' (hQ1 (x, ()) m' hq), hp, heq⟩⟩

private theorem cCall1_unbox_ro_s7 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {x : BitVec 64} {P : Mem 64 → Prop} {k : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hP : P m) (hCall : cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_unbox" ty1 i64 (x, ()) k m) :
    cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_unbox" ty1 i64 (x, ())
      (fun v m' => k v m' ∧ v = lkUnbox x ∧ P m' ∧ m' = m) m := by
  rcases hCall with ⟨Q0, hc0, hQ0⟩
  obtain ⟨Q1, hq1, hQ1⟩ := lkIndPre13_unwrap_unbox hc0
  exact ⟨fun (v, ()) m' => Q1 (v, ()) m' ∧ v = lkUnbox x ∧ P m' ∧ m' = m,
    lkIndPre13_enter_unbox ⟨hq1, rfl, hP, rfl⟩,
    fun ⟨v, ⟨⟩⟩ m' ⟨hq, hv, hp, heq⟩ => ⟨hQ0 (v, ()) m' (hQ1 (v, ()) m' hq), hv, hp, heq⟩⟩

private theorem cCall1_isUnsafeInd_ro_s7 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {d : BitVec 64} {P : Mem 64 → Prop} {k : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (hP : P m)
    (hCall : cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_decl_is_unsafe_induct" ty1 i32 (d, ()) k m) :
    cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_decl_is_unsafe_induct" ty1 i32 (d, ())
      (fun v m' => k v m' ∧ P m' ∧ m' = m) m := by
  rcases hCall with ⟨Q0, hc0, hQ0⟩
  obtain ⟨Q1, hSpec, hQ1⟩ := lkIndPre13_unwrap_isUnsafeInduct hc0
  rcases hSpec with ⟨hns, hdr, R, hm, hbr⟩
  refine ⟨fun (v, ()) m' => Q1 (v, ()) m' ∧ P m' ∧ m' = m,
    lkIndPre13_enter_isUnsafeInduct ⟨hns, hdr, R, hm, ?_⟩,
    fun ⟨v, ⟨⟩⟩ m' ⟨hq, hp, heq⟩ => ⟨hQ0 (v, ()) m' (hQ1 (v, ()) m' hq), hp, heq⟩⟩
  by_cases ht : hdr.tag = 6#8
  · rw [ite_eq_left ht] at hbr ⊢
    rcases hbr with ⟨u, Ru, hmu, hq⟩
    exact ⟨u, Ru, hmu, hq, hP, rfl⟩
  · rw [ite_eq_right ht] at hbr ⊢
    exact ⟨hbr, hP, rfl⟩

private theorem cCall0_lctxInit_s7 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {lctx pool : BitVec 64} {P k : Mem 64 → Prop} {m : Mem 64}
    (hMem : (region lctx 24 ⋆ P) m)
    (hCall : cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_lctx_init" ty2 (lctx, pool, ()) k m) :
    cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_lctx_init" ty2 (lctx, pool, ())
      (fun m' => k m' ∧ (lkLocalCtxMem lctx 1#64 0#64 pool ⋆ P) m') m := by
  rcases hCall with ⟨Q0, hc0, hQ0⟩
  obtain ⟨Q1, hSpec, hQ1⟩ := lkIndPre13_unwrap_lctxInit hc0
  have hS := sfIndLctxInit_pres hMem hSpec
  exact ⟨_, lkIndPre13_enter_lctxInit hS,
    fun ⟨⟩ m' ⟨hq1, hm'⟩ => ⟨hQ0 () m' (hQ1 () m' hq1), hm'⟩⟩

private theorem cCall0_objvecInit_s7 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {v : BitVec 64} {P k : Mem 64 → Prop} {m : Mem 64}
    (hMem : (region v 24 ⋆ P) m)
    (hCall : cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ind_objvec_init" ty1 (v, ()) k m) :
    cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ind_objvec_init" ty1 (v, ())
      (fun m' => k m' ∧ (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ P) m') m := by
  rcases hCall with ⟨Q0, hc0, hQ0⟩
  obtain ⟨Q1, hSpec, hQ1⟩ := lkIndPre13_unwrap_objvecInit hc0
  have hS := sfIndObjVecInit_pres hMem hSpec
  exact ⟨_, lkIndPre13_enter_objvecInit hS,
    fun ⟨⟩ m' ⟨hq1, hm'⟩ => ⟨hQ0 () m' (hQ1 () m' hq1), hm'⟩⟩

private theorem mWr64_mono_s7 {a v : BitVec 64} {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : mWr64 a v K1 m) (hi : ∀ m', K1 m' → K2 m') : mWr64 a v K2 m := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => hi m' (hk m' hm')⟩

private theorem mWr32_mono_s7 {a : BitVec 64} {v : BitVec 32} {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : mWr32 a v K1 m) (hi : ∀ m', K1 m' → K2 m') : mWr32 a v K2 m := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => hi m' (hk m' hm')⟩

private theorem mRd32_mono_s7 {a : BitVec 64} {K1 K2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (h : mRd32 a K1 m) (hi : ∀ v m', K1 v m' → K2 v m') : mRd32 a K2 m := by
  rcases h with ⟨v, R, hm, hk⟩; exact ⟨v, R, hm, hi v m hk⟩

private theorem mRd64_mono_s7 {a : BitVec 64} {K1 K2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : mRd64 a K1 m) (hi : ∀ v m', K1 v m' → K2 v m') : mRd64 a K2 m := by
  rcases h with ⟨v, R, hm, hk⟩; exact ⟨v, R, hm, hi v m hk⟩

private theorem mWr8_mono_s7 {a : BitVec 64} {v : BitVec 8} {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : mWr8 a v K1 m) (hi : ∀ m', K1 m' → K2 m') : mWr8 a v K2 m := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => hi m' (hk m' hm')⟩

private theorem mGuard64_mono_eq_s7 {a : BitVec 64} {p : BitVec 64 → Prop} {K1 K2 : Mem 64 → Prop}
    {m : Mem 64} (h : mGuard64 a p K1 m) (hi : K1 m → K2 m) : mGuard64 a p K2 m := by
  rcases h with ⟨v, R, hm, hp, hk⟩; exact ⟨v, R, hm, hp, hi hk⟩

private theorem cCall_mono_s7 {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {k1 k2 : Post bs} {m : Mem 64} (h : cCall Γc f as bs xs k1 m)
    (hi : ∀ r m', k1 r m' → k2 r m') : cCall Γc f as bs xs k2 m := by
  rcases h with ⟨Q', hc, hQ⟩; exact ⟨Q', hc, fun r m' hq => hi r m' (hQ r m' hq)⟩

private theorem mWr64_step_s7 {a old val : BitVec 64} {P K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (hMem : (cell64 a old ⋆ P) m) (hWr : mWr64 a val K1 m)
    (hCont : ∀ m', K1 m' → (cell64 a val ⋆ P) m' → K2 m') : mWr64 a val K2 m :=
  mWr64_mono_s7 (sfIndMWr64_pres hMem hWr) (fun m' ⟨hk, hm'⟩ => hCont m' hk hm')

private theorem mWr32_step_s7 {a : BitVec 64} {old val : BitVec 32} {P K1 K2 : Mem 64 → Prop}
    {m : Mem 64} (hMem : (cell (t := i32) a old ⋆ P) m) (hWr : mWr32 a val K1 m)
    (hCont : ∀ m', K1 m' → (cell (t := i32) a val ⋆ P) m' → K2 m') : mWr32 a val K2 m :=
  mWr32_mono_s7 (sfIndMWr32_pres hMem hWr) (fun m' ⟨hk, hm'⟩ => hCont m' hk hm')

private theorem sep_cancel_mh_rm_s7 {rt : BitVec 64} {regs1 regs2 : List RegionEntry}
    {live1 live2 : AllocMap} {rm1 rm2 : LkRtMeta} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R1) m)
    (h2 : (MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2 ⋆ R2) m) :
    regs1 = regs2 ∧ live1 = live2 ∧
    ∃ mR, (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ Eq mR) m ∧ R1 mR ∧ R2 mR := by
  have h1' : (MultiHeapInv rt regs1 live1 ⋆ (lkRtMetaMem rt rm1 ⋆ R1)) m := by fperm h1
  have h2' : (MultiHeapInv rt regs2 live2 ⋆ (lkRtMetaMem rt rm2 ⋆ R2)) m := by fperm h2
  obtain ⟨mA1, hmA1, hA1⟩ := sep_tighten_r h1'
  obtain ⟨mA2, hmA2, hA2⟩ := sep_tighten_r h2'
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmA1 hmA2
  obtain ⟨mR1, hmR1, hR1⟩ := sep_tighten_r hA1
  obtain ⟨mR2, hmR2, hR2⟩ := sep_tighten_r hA2
  have hEq := sep_fixedDom_cancel (hasFixedDom_lkRtMetaMem rt rm1)
    (hasFixedDom_lkRtMetaMem rt rm2) hmR1 hmR2
  subst hEq
  refine ⟨rfl, rfl, mR1, ?_, hR1, hR2⟩
  rcases sep_iff.mp hmA1 with ⟨mMH, mA', hu1, hd1, hMH, hA'⟩
  have hAeq : mA' = mA1 := hA'.symm
  subst hAeq
  have t : (MultiHeapInv rt regs1 live1 ⋆ (lkRtMetaMem rt rm1 ⋆ Eq mR1)) m :=
    sep_iff.mpr ⟨mMH, mA', hu1, hd1, hMH, hmR1⟩
  fperm t

private theorem lkNameMkStrSpec_frame_pres_s7 {rt pre s : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post ty1}
    (hMH : ∃ regs live rm R0, (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ P ⋆ R0) m)
    (hSpec : lkNameMkStrSpec (rt, pre, s, ()) m Q (fun _ _ _ _ => False)) :
    lkNameMkStrSpec (rt, pre, s, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧ (p ≠ 0#64 → ∃ R', (P ⋆ R') m'))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨preH, bs, regs, live, rm, R, hNAt, hSAt, hm, hOom, hQ⟩
  rcases hMH with ⟨regs0, live0, rm0, R0, hm0⟩
  have hm0' : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ (P ⋆ R0)) m := by fperm hm0
  obtain ⟨hRg, hLv, mR, hmEq, hRmR, hPR0⟩ := sep_cancel_mh_rm_s7 hm hm0'
  clear hRg hLv
  refine ⟨preH, bs, regs, live, rm, Eq mR, hNAt, hSAt, hmEq, ?_, ?_⟩
  · intro m1 hmo hm1
    have h1 := hOom m1 hmo (sep_mono_r (fun _ h => h ▸ hRmR) hm1)
    have hDecMono : SpecMono lkDecCoreSpec := by
      rintro ⟨rt', o', ⟨⟩⟩ mx Qa Qb _ _ hd hi
      rcases hd with (hD | hU) | hNf
      · left; left; rcases hD with ⟨Hh, Hp, F, hI, hbr⟩; refine ⟨Hh, Hp, F, hI, ?_⟩
        rcases hbr with ⟨po, hp, hq⟩ | ⟨hc, hk⟩ | ⟨eo, H', ms, h1, h2, h3, h4, hk⟩
        · exact Or.inl ⟨po, hp, hi _ _ hq⟩
        · exact Or.inr (Or.inl ⟨hc, fun m' a b => hi _ _ (hk m' a b)⟩)
        · exact Or.inr (Or.inr ⟨eo, H', ms, h1, h2, h3, h4, fun m' a b => hi _ _ (hk m' a b)⟩)
      · left; right; rcases hU with ⟨Hh, Hp, F, hI, hbr⟩; refine ⟨Hh, Hp, F, hI, ?_⟩
        rcases hbr with ⟨po, hp, hq⟩ | ⟨hc, hk⟩ | ⟨eo, stp, PH, h1, h2, h3, hk⟩
        · exact Or.inl ⟨po, hp, hi _ _ hq⟩
        · exact Or.inr (Or.inl ⟨hc, fun m' a => hi _ _ (hk m' a)⟩)
        · exact Or.inr (Or.inr ⟨eo, stp, PH, h1, h2, h3, fun H' m' a b => hi _ _ (hk H' m' a b)⟩)
      · right; dsimp only [lkDecNonFreeSpec] at hNf ⊢
        by_cases h0 : o' = 0#64 ∨ isTaggedScalar o' = true
        · rw [ite_eq_left h0] at hNf ⊢; exact hi _ _ hNf
        · rw [ite_eq_right h0] at hNf ⊢
          rcases hNf with ⟨hdr, R', hnf, hm', hk⟩
          exact ⟨hdr, R', hnf, hm', fun m' hm'' => hi _ _ (hk m' hm'')⟩
    exact hDecMono _ _ _ _ _ _ h1 fun _ m2 h2 =>
      hDecMono _ _ _ _ _ _ h2 fun _ m3 h3 => ⟨h3, fun hne => absurd rfl hne⟩
  · intro p m' ⟨regs', cap, hgeom, hpNe, hpAl, hpNs, hle, hcap, hnone, hm'⟩
    have hq := hQ p m' ⟨regs', cap, hgeom, hpNe, hpAl, hpNs, hle, hcap, hnone,
      sep_mono_r (fun _ h => h ▸ hRmR) hm'⟩
    refine ⟨hq, fun _ => ?_⟩
    have hmP : (P ⋆ (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
        cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆
        cell64 (p + 24#64) (lkMixHash preH (lkHashStrBytes bs 11#64)) ⋆
        region (p + 32#64) (cap - 32) ⋆ R0)) m' := by
      have hm'' := sep_mono_r (fun _ h => h ▸ hPR0) hm'
      fperm hm''
    exact ⟨_, hmP⟩

private theorem lkNameMkStrSpec_mono_s7 : SpecMono lkNameMkStrSpec := by
  rintro ⟨rt, pre, s, ⟨⟩⟩ m Qa Qb _ _ ⟨preH, bs, regs, live, rm, R, hN, hS, hm, hOom, hQ⟩ hi
  have hDecMono : SpecMono lkDecCoreSpec := by
    rintro ⟨rt', o', ⟨⟩⟩ mx Q1 Q2 _ _ hd hi'
    rcases hd with (hD | hU) | hNf
    · left; left; rcases hD with ⟨Hh, Hp, F, hI, hbr⟩; refine ⟨Hh, Hp, F, hI, ?_⟩
      rcases hbr with ⟨po, hp, hq⟩ | ⟨hc, hk⟩ | ⟨eo, H', ms, h1, h2, h3, h4, hk⟩
      · exact Or.inl ⟨po, hp, hi' _ _ hq⟩
      · exact Or.inr (Or.inl ⟨hc, fun m' a b => hi' _ _ (hk m' a b)⟩)
      · exact Or.inr (Or.inr ⟨eo, H', ms, h1, h2, h3, h4, fun m' a b => hi' _ _ (hk m' a b)⟩)
    · left; right; rcases hU with ⟨Hh, Hp, F, hI, hbr⟩; refine ⟨Hh, Hp, F, hI, ?_⟩
      rcases hbr with ⟨po, hp, hq⟩ | ⟨hc, hk⟩ | ⟨eo, stp, PH, h1, h2, h3, hk⟩
      · exact Or.inl ⟨po, hp, hi' _ _ hq⟩
      · exact Or.inr (Or.inl ⟨hc, fun m' a => hi' _ _ (hk m' a)⟩)
      · exact Or.inr (Or.inr ⟨eo, stp, PH, h1, h2, h3, fun H' m' a b => hi' _ _ (hk H' m' a b)⟩)
    · right; dsimp only [lkDecNonFreeSpec] at hNf ⊢
      by_cases h0 : o' = 0#64 ∨ isTaggedScalar o' = true
      · rw [ite_eq_left h0] at hNf ⊢; exact hi' _ _ hNf
      · rw [ite_eq_right h0] at hNf ⊢
        rcases hNf with ⟨hdr, R', hnf, hm', hk⟩
        exact ⟨hdr, R', hnf, hm', fun m' hm'' => hi' _ _ (hk m' hm'')⟩
  exact ⟨preH, bs, regs, live, rm, R, hN, hS, hm,
    fun m1 hmo hm1 => hDecMono _ _ _ _ _ _ (hOom m1 hmo hm1) fun _ m2 h2 =>
      hDecMono _ _ _ _ _ _ h2 fun _ m3 h3 => hi _ _ h3,
    fun p m' hp => hi _ _ (hQ p m' hp)⟩

public section

/-! ## 1. Immutable Stage-0 Header Pin (`sfIndStateNewPinMem`) -/

/-- Exact `6`-word immutable header pin of `LkIndState` (`st+0=rt`, `st+8=pool`, `st+16=env`,
`st+24=ops`, `st+72=lps`, `st+80=np`), preserved verbatim after `lk_ind_state_new` header init. -/
@[expose] def sfIndStateNewPinMem (st rt pool env ops lps np : BitVec 64) : Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆ cell64 (st + 24#64) ops ⋆
  cell64 (st + 72#64) lps ⋆ cell64 (st + 80#64) np

/-- Extract Stage 0's `pool`/`env` pin from `sfIndStateNewPinMem`. -/
theorem sfIndStateNewPinMem_pool_env {st rt pool env ops lps np : BitVec 64} {m : Mem 64}
    (h : ∃ R, (sfIndStateNewPinMem st rt pool env ops lps np ⋆ R) m) :
    (∀ p R, (cell64 (st + 8#64) p ⋆ R) m → p = pool) ∧
    (∀ e R, (cell64 (st + 16#64) e ⋆ R) m → e = env) := by
  rcases h with ⟨R0, hm⟩
  have h8 : (cell64 (st + 8#64) pool ⋆ (cell64 st rt ⋆ cell64 (st + 16#64) env ⋆
      cell64 (st + 24#64) ops ⋆ cell64 (st + 72#64) lps ⋆ cell64 (st + 80#64) np ⋆ R0)) m := by
    dsimp only [sfIndStateNewPinMem] at hm; fperm hm
  have h16 : (cell64 (st + 16#64) env ⋆ (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 24#64) ops ⋆ cell64 (st + 72#64) lps ⋆ cell64 (st + 80#64) np ⋆ R0)) m := by
    dsimp only [sfIndStateNewPinMem] at hm; fperm hm
  exact ⟨fun p Rp hmp => sfCell64_agree hmp h8, fun e Re hme => sfCell64_agree hme h16⟩

/-- Extract `sfIndStateNewPinMem` from full `lkIndState288Mem`. -/
theorem sfIndState288_to_pin {st rt pool env ops ngPfx ngIdx lcHead lcNum lps np : BitVec 64}
    {isU saf : BitVec 32} {nnested mLvls mRes : BitVec 64} {isNotZ kTgt : BitVec 32}
    {mElim mLvl nindPtr recPtr recLen : BitVec 64}
    {v168 v192 v216 v240 : BitVec 64 × BitVec 64 × BitVec 64}
    {isImpred hasLE : BitVec 32} {projPtr etaPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (lkIndState288Mem st rt pool env ops ngPfx ngIdx lcHead lcNum lps np isU saf nnested
      mLvls mRes isNotZ kTgt mElim mLvl nindPtr recPtr recLen v168 v192 v216 v240 isImpred
      hasLE projPtr etaPtr ⋆ R) m) :
    ∃ R', (sfIndStateNewPinMem st rt pool env ops lps np ⋆ R') m := by
  dsimp only [lkIndState288Mem, lkIndStateHdr168Mem] at h
  exact ⟨_, by dsimp only [sfIndStateNewPinMem]; fperm h⟩

/-! ## 2. Complete Compiled `288`-Byte Struct Initialization Walk -/

/-- **Complete `288`-Byte `lk_ind_state_new` Struct-Init Walk (`lkIndStateNew_init288_compiled`)**:
walks real compiled `lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)` through `c0_mheap_malloc(rt, 288)`,
`sfRegion288_to_indStateInit`, ALL `288` bytes of `LkIndState` field writes, `lk_lctx_init`,
`lk_decl_induct_lparams`, `lk_decl_induct_nparams`, `lk_unbox`, `lk_decl_is_unsafe_induct`,
and all `4 × lk_ind_objvec_init`, producing exact `lkIndState288Mem` + `sfScratchOwn rt 288#64 st`
right before `lk_ind_mk_ind_fresh_name`! OOM (`st = 0#64`) is discharged unconditionally! -/
theorem lkIndStateNew_init288_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr decl' nnested opsPtr : BitVec 64} {H : LkHeapMap} {OpsEnv : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post ty1}
    {PostNN : BitVec 64 → Mem 64 → Prop}
    (hCore : (LkLiveHeapExtCore rt H ⋆ OpsEnv) m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hTail : ∀ (st lpsP npRaw : BitVec 64) (isU saf : BitVec 32) (m1 : Mem 64),
      st ≠ 0#64 →
      sfScratchOwn rt 288#64 st m1 →
      SfScratchOwned (sfScratchOwn rt) kept m1 →
      (∀ bp ∈ kept, st ≠ bp.2) →
      (LkLiveHeapExtCore rt H ⋆
        lkIndState288Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lpsP (lkUnbox npRaw)
          isU saf nnested 1#64 1#64 0#32 0#32 1#64 1#64 0#64 0#64 0#64
          (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
          0#32 0#32 0#64 0#64 ⋆
        sfScratchPad 288#64 st ⋆ OpsEnv) m1 →
      cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_ind_mk_ind_fresh_name" ty1 i64 (rt, ()) (fun pfx m2 =>
        if pfx = 0#64 then
          cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ind_state_destroy" [i64, i32] (st, 0#32, ())
            (fun m3 => Q (0#64, ()) m3) m2
        else
          cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ngen_init" ty2 (st + 32#64, pfx, ())
            (cDec (lkIndPreK 13 Γext Ψ ro) rt pfx <|
              cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_decl_induct_types" ty1 i64 (decl', ())
                fun ts0 m3 => ∃ fuelT : Nat,
                  lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st Q
                    (lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st Q) fuelT ts0 m3) m2) m1 →
      cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_ind_mk_ind_fresh_name" ty1 i64 (rt, ()) (fun pfx m2 =>
        if pfx = 0#64 then
          cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ind_state_destroy" [i64, i32] (st, 0#32, ())
            (fun m3 => Q (0#64, ()) m3 ∧ (0#64 ≠ 0#64 → PostNN 0#64 m3)) m2
        else
          cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ngen_init" ty2 (st + 32#64, pfx, ())
            (cDec (lkIndPreK 13 Γext Ψ ro) rt pfx <|
              cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_decl_induct_types" ty1 i64 (decl', ())
                fun ts0 m3 => ∃ fuelT : Nat,
                  lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st
                    (fun r mx => Q r mx ∧ (r.1 ≠ 0#64 → PostNN r.1 mx))
                    (lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st
                      (fun r mx => Q r mx ∧ (r.1 ≠ 0#64 → PostNN r.1 mx)))
                    fuelT ts0 m3) m2) m1)
    (hNew : lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
      (rt, pool, envPtr, decl', nnested, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
      (rt, pool, envPtr, decl', nnested, opsPtr, ()) m
      (fun (self, ()) m' => Q (self, ()) m' ∧ (self ≠ 0#64 → PostNN self m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkIndStateNewSpec] at hNew ⊢
  rcases hNew with ⟨Q0, hMal0, hQ0⟩
  obtain ⟨Q1, hMalS, hQ1⟩ := lkIndPre13_unwrap_malloc hMal0
  have hMalF := sfLiveExtCore_malloc_scratch (sz := 288#64) (by decide) hCore hOwn hMalS
  refine ⟨_, lkIndPre13_enter_malloc hMalF, fun ⟨st, ⟨⟩⟩ m0 ⟨hq1, hnn⟩ => ?_⟩
  have h0 := hQ0 (st, ()) m0 (hQ1 (st, ()) m0 hq1)
  dsimp only at h0 ⊢
  by_cases hst : st = 0#64
  · subst hst; rw [ite_eq_left rfl] at h0 ⊢
    exact ⟨h0, fun hne => absurd rfl hne⟩
  rw [ite_eq_right hst] at h0 ⊢
  obtain ⟨hMem0, hOwnSt, hOwnK, hNeK⟩ := hnn hst
  let F0All : Mem 64 → Prop := LkLiveHeapExtCore rt H ⋆ sfScratchPad 288#64 st ⋆ OpsEnv
  have hReg : (region st 288 ⋆ F0All) m0 := by dsimp only [F0All]; fperm hMem0
  obtain ⟨mR, mF, hu, hd, hR, hF⟩ := sep_iff.mp hReg
  let F0 : Mem 64 → Prop := Eq mF
  obtain ⟨v0, v8, v16, v24, v32, v40, v72, v80, v88, v92, v96, v104, v112, v120, v124,
    v128, v136, v144, v152, v160, v264, v268, v272, v280, hSp⟩ := sfRegion288_to_indStateInit hR
  -- Keep the 24 tail cells grouped in `Rest1` to keep every `fperm` step small (`<= 12` atoms).
  let TailInit : Mem 64 → Prop :=
    cell (t := i32) (st + 88#64) v88 ⋆ cell (t := i32) (st + 92#64) v92 ⋆
    cell64 (st + 96#64) v96 ⋆ cell64 (st + 104#64) v104 ⋆ cell64 (st + 112#64) v112 ⋆
    cell (t := i32) (st + 120#64) v120 ⋆ cell (t := i32) (st + 124#64) v124 ⋆
    cell64 (st + 128#64) v128 ⋆ cell64 (st + 136#64) v136 ⋆ cell64 (st + 144#64) v144 ⋆
    cell64 (st + 152#64) v152 ⋆ cell64 (st + 160#64) v160 ⋆
    region (st + 168#64) 24 ⋆ region (st + 192#64) 24 ⋆
    region (st + 216#64) 24 ⋆ region (st + 240#64) 24 ⋆
    cell (t := i32) (st + 264#64) v264 ⋆ cell (t := i32) (st + 268#64) v268 ⋆
    cell64 (st + 272#64) v272 ⋆ cell64 (st + 280#64) v280
  have hS0 : (cell64 st v0 ⋆ cell64 (st + 8#64) v8 ⋆ cell64 (st + 16#64) v16 ⋆
      cell64 (st + 24#64) v24 ⋆ cell64 (st + 32#64) v32 ⋆ cell64 (st + 40#64) v40 ⋆
      region (st + 48#64) 24 ⋆ cell64 (st + 72#64) v72 ⋆ cell64 (st + 80#64) v80 ⋆
      TailInit ⋆ F0) m0 := by
    have t := sep_iff.mpr ⟨mR, mF, hu, hd, hSp, (rfl : F0 mF)⟩
    dsimp only [TailInit]; fperm t
  -- Walk the first 6 `mWr64` writes (`st+0..40`).
  refine mWr64_step_s7 (by fperm hS0) h0 fun m1 h1 hm1 => ?_
  refine mWr64_step_s7 (by fperm hm1) h1 fun m2 h2 hm2 => ?_
  refine mWr64_step_s7 (by fperm hm2) h2 fun m3 h3 hm3 => ?_
  refine mWr64_step_s7 (by fperm hm3) h3 fun m4 h4 hm4 => ?_
  refine mWr64_step_s7 (by fperm hm4) h4 fun m5 h5 hm5 => ?_
  refine mWr64_step_s7 (by fperm hm5) h5 fun m6 h6 hm6 => ?_
  -- Walk `lk_lctx_init (st + 48, pool)`.
  have hm6L : (region (st + 48#64) 24 ⋆ (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envPtr ⋆ cell64 (st + 24#64) opsPtr ⋆ cell64 (st + 32#64) 1#64 ⋆
      cell64 (st + 40#64) 0#64 ⋆ cell64 (st + 72#64) v72 ⋆ cell64 (st + 80#64) v80 ⋆
      TailInit ⋆ F0)) m6 := by fperm hm6
  refine cCall_mono_s7 (cCall0_lctxInit_s7 hm6L h6) fun ⟨⟩ m7 ⟨h7, hm7⟩ => ?_
  -- Walk `lk_decl_induct_lparams` (read-only) + `mWr64 (st + 72) lpsP`.
  refine cCall_mono_s7 (cCall1_fieldGet_ro_s7 (fun _ => lkIndPre13_unwrap_lparams)
    (fun _ => lkIndPre13_enter_lparams) hm7 h7) fun ⟨lpsP, ⟨⟩⟩ m8 ⟨h8, hm8, _⟩ => ?_
  refine mWr64_step_s7 (by fperm hm8) h8 fun m9 h9 hm9 => ?_
  -- Walk `lk_decl_induct_nparams` (RO) + `lk_unbox` (pure) + `mWr64 (st + 80) (lkUnbox npRaw)`.
  refine cCall_mono_s7 (cCall1_fieldGet_ro_s7 (fun _ => lkIndPre13_unwrap_nparams)
    (fun _ => lkIndPre13_enter_nparams) hm9 h9) fun ⟨npRaw, ⟨⟩⟩ m10 ⟨h10, hm10, _⟩ => ?_
  refine cCall_mono_s7 (cCall1_unbox_ro_s7 hm10 h10) fun ⟨np, ⟨⟩⟩ m11 ⟨h11, hnp, hm11, _⟩ => by
    dsimp only at hnp; subst np
    refine mWr64_step_s7 (by fperm hm11) h11 fun m12 h12 hm12 => ?_
    -- Walk `lk_decl_is_unsafe_induct` (read-only).
    refine cCall_mono_s7 (cCall1_isUnsafeInd_ro_s7 hm12 h12) fun ⟨iu, ⟨⟩⟩ m13 ⟨h13, hm13, _⟩ => ?_
    -- Group already-initialized prefix `st+0..87` into `HdrPre88`.
    let HdrPre88 : Mem 64 → Prop :=
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆
      cell64 (st + 24#64) opsPtr ⋆ lkNameGenMem (st + 32#64) 1#64 0#64 ⋆
      lkLocalCtxMem (st + 48#64) 1#64 0#64 pool ⋆ cell64 (st + 72#64) lpsP ⋆
      cell64 (st + 80#64) (lkUnbox npRaw)
    let VecsInit : Mem 64 → Prop :=
      region (st + 168#64) 24 ⋆ region (st + 192#64) 24 ⋆
      region (st + 216#64) 24 ⋆ region (st + 240#64) 24 ⋆
      cell (t := i32) (st + 264#64) v264 ⋆ cell (t := i32) (st + 268#64) v268 ⋆
      cell64 (st + 272#64) v272 ⋆ cell64 (st + 280#64) v280
    have hS13 : (cell (t := i32) (st + 88#64) v88 ⋆ cell (t := i32) (st + 92#64) v92 ⋆
        cell64 (st + 96#64) v96 ⋆ cell64 (st + 104#64) v104 ⋆ cell64 (st + 112#64) v112 ⋆
        cell (t := i32) (st + 120#64) v120 ⋆ cell (t := i32) (st + 124#64) v124 ⋆
        cell64 (st + 128#64) v128 ⋆ cell64 (st + 136#64) v136 ⋆ cell64 (st + 144#64) v144 ⋆
        cell64 (st + 152#64) v152 ⋆ cell64 (st + 160#64) v160 ⋆
        HdrPre88 ⋆ VecsInit ⋆ F0) m13 := by
      have hng : (lkNameGenMem (st + 32#64) 1#64 0#64 ⋆
          (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆
           cell64 (st + 24#64) opsPtr ⋆ lkLocalCtxMem (st + 48#64) 1#64 0#64 pool ⋆
           cell64 (st + 72#64) lpsP ⋆ cell64 (st + 80#64) (lkUnbox npRaw) ⋆
           TailInit ⋆ F0)) m13 := by
        dsimp only [lkNameGenMem]
        have h32 : st + 32#64 + 8#64 = st + 40#64 := by bv_omega
        rw [h32]; fperm hm13
      have hsp1 : (HdrPre88 ⋆ (TailInit ⋆ F0)) m13 := by dsimp only [HdrPre88]; fperm hng
      obtain ⟨mH, mTF, huH, hdH, hHm, hTFm⟩ := sep_iff.mp hsp1
      obtain ⟨mT, mF', huT, hdT, hTm, hFm⟩ := sep_iff.mp hTFm
      have hTm' : (cell (t := i32) (st + 88#64) v88 ⋆ cell (t := i32) (st + 92#64) v92 ⋆
          cell64 (st + 96#64) v96 ⋆ cell64 (st + 104#64) v104 ⋆ cell64 (st + 112#64) v112 ⋆
          cell (t := i32) (st + 120#64) v120 ⋆ cell (t := i32) (st + 124#64) v124 ⋆
          cell64 (st + 128#64) v128 ⋆ cell64 (st + 136#64) v136 ⋆ cell64 (st + 144#64) v144 ⋆
          cell64 (st + 152#64) v152 ⋆ cell64 (st + 160#64) v160 ⋆ VecsInit) mT := by
        dsimp only [TailInit] at hTm; dsimp only [VecsInit]; fperm hTm
      have hAll := sep_iff.mpr ⟨mH, mTF, huH, hdH, hHm, sep_iff.mpr ⟨mT, mF', huT, hdT, hTm', hFm⟩⟩
      fperm hAll
    -- Walk `lkIndStateNewAfterIsU` (`mWr32 88`, `mRd32 88`) and `lkIndStateNewAfterSaf`.
    dsimp only [lkIndStateNewAfterIsU] at h13 ⊢
    let isU : BitVec 32 := if iu ≠ 0#32 then 1#32 else 0#32
    refine mWr32_step_s7 (by fperm hS13) h13 fun m14 h14 hm14 => ?_
    have hm14R : (cell (t := i32) (st + 88#64) isU ⋆ (cell (t := i32) (st + 92#64) v92 ⋆
        cell64 (st + 96#64) v96 ⋆ cell64 (st + 104#64) v104 ⋆ cell64 (st + 112#64) v112 ⋆
        cell (t := i32) (st + 120#64) v120 ⋆ cell (t := i32) (st + 124#64) v124 ⋆
        cell64 (st + 128#64) v128 ⋆ cell64 (st + 136#64) v136 ⋆ cell64 (st + 144#64) v144 ⋆
        cell64 (st + 152#64) v152 ⋆ cell64 (st + 160#64) v160 ⋆
        HdrPre88 ⋆ VecsInit ⋆ F0)) m14 := by fperm hm14
    refine mRd32_mono_s7 (sfIndMRd32_pres hm14R h14) fun uVal m15 ⟨h15, huVal, hm15⟩ => by
      subst uVal; subst hm15
      dsimp only [lkIndStateNewAfterSaf] at h15 ⊢
      let saf : BitVec 32 := if isU ≠ 0#32 then 0#32 else 1#32
      refine mWr32_step_s7 (by fperm hm14) h15 fun m16 h16 hm16 => ?_
      refine mWr64_step_s7 (by fperm hm16) h16 fun m17 h17 hm17 => ?_
      refine mWr64_step_s7 (by fperm hm17) h17 fun m18 h18 hm18 => ?_
      refine mWr64_step_s7 (by fperm hm18) h18 fun m19 h19 hm19 => ?_
      refine mWr32_step_s7 (by fperm hm19) h19 fun m20 h20 hm20 => ?_
      -- Group `st+88..120` into `Hdr124` and unpack `VecsInit` for `264/268/272/280`.
      let Hdr124 : Mem 64 → Prop :=
        HdrPre88 ⋆ cell (t := i32) (st + 88#64) isU ⋆ cell (t := i32) (st + 92#64) saf ⋆
        cell64 (st + 96#64) nnested ⋆ cell64 (st + 104#64) 1#64 ⋆ cell64 (st + 112#64) 1#64 ⋆
        cell (t := i32) (st + 120#64) 0#32
      have hS20 : (cell (t := i32) (st + 264#64) v264 ⋆ cell (t := i32) (st + 268#64) v268 ⋆
          cell (t := i32) (st + 124#64) v124 ⋆ cell64 (st + 128#64) v128 ⋆
          cell64 (st + 136#64) v136 ⋆ cell64 (st + 144#64) v144 ⋆
          cell64 (st + 272#64) v272 ⋆ cell64 (st + 280#64) v280 ⋆
          cell64 (st + 152#64) v152 ⋆ cell64 (st + 160#64) v160 ⋆
          region (st + 168#64) 24 ⋆ region (st + 192#64) 24 ⋆
          region (st + 216#64) 24 ⋆ region (st + 240#64) 24 ⋆ Hdr124 ⋆ F0) m20 := by
        have hA : (Hdr124 ⋆ VecsInit ⋆
            cell (t := i32) (st + 124#64) v124 ⋆ cell64 (st + 128#64) v128 ⋆
            cell64 (st + 136#64) v136 ⋆ cell64 (st + 144#64) v144 ⋆
            cell64 (st + 152#64) v152 ⋆ cell64 (st + 160#64) v160 ⋆ F0) m20 := by
          dsimp only [Hdr124]; fperm hm20
        dsimp only [VecsInit] at hA; fperm hA
      refine mWr32_step_s7 (by fperm hS20) h20 fun m21 h21 hm21 => ?_
      refine mWr32_step_s7 (by fperm hm21) h21 fun m22 h22 hm22 => ?_
      refine mWr32_step_s7 (by fperm hm22) h22 fun m23 h23 hm23 => ?_
      refine mWr64_step_s7 (by fperm hm23) h23 fun m24 h24 hm24 => ?_
      refine mWr64_step_s7 (by fperm hm24) h24 fun m25 h25 hm25 => ?_
      refine mWr64_step_s7 (by fperm hm25) h25 fun m26 h26 hm26 => ?_
      refine mWr64_step_s7 (by fperm hm26) h26 fun m27 h27 hm27 => ?_
      refine mWr64_step_s7 (by fperm hm27) h27 fun m28 h28 hm28 => ?_
      refine mWr64_step_s7 (by fperm hm28) h28 fun m29 h29 hm29 => ?_
      refine mWr64_step_s7 (by fperm hm29) h29 fun m30 h30 hm30 => ?_
      -- Walk `4 × lk_ind_objvec_init`.
      have hm30V : (region (st + 168#64) 24 ⋆ (cell (t := i32) (st + 264#64) 0#32 ⋆
          cell (t := i32) (st + 268#64) 0#32 ⋆ cell (t := i32) (st + 124#64) 0#32 ⋆
          cell64 (st + 128#64) 1#64 ⋆ cell64 (st + 136#64) 1#64 ⋆ cell64 (st + 144#64) 0#64 ⋆
          cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ cell64 (st + 152#64) 0#64 ⋆
          cell64 (st + 160#64) 0#64 ⋆ region (st + 192#64) 24 ⋆ region (st + 216#64) 24 ⋆
          region (st + 240#64) 24 ⋆ Hdr124 ⋆ F0)) m30 := by fperm hm30
      refine cCall_mono_s7 (cCall0_objvecInit_s7 hm30V h30) fun ⟨⟩ m31 ⟨h31, hm31⟩ => ?_
      have hm31V : (region (st + 192#64) 24 ⋆ (lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆
          cell (t := i32) (st + 264#64) 0#32 ⋆ cell (t := i32) (st + 268#64) 0#32 ⋆
          cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 128#64) 1#64 ⋆
          cell64 (st + 136#64) 1#64 ⋆ cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆
          cell64 (st + 280#64) 0#64 ⋆ cell64 (st + 152#64) 0#64 ⋆ cell64 (st + 160#64) 0#64 ⋆
          region (st + 216#64) 24 ⋆ region (st + 240#64) 24 ⋆ Hdr124 ⋆ F0)) m31 := by fperm hm31
      refine cCall_mono_s7 (cCall0_objvecInit_s7 hm31V h31) fun ⟨⟩ m32 ⟨h32, hm32⟩ => ?_
      have hm32V : (region (st + 216#64) 24 ⋆ (lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆
          lkIndObjVecMem (st + 192#64) 0#64 0#64 0#64 ⋆ cell (t := i32) (st + 264#64) 0#32 ⋆
          cell (t := i32) (st + 268#64) 0#32 ⋆ cell (t := i32) (st + 124#64) 0#32 ⋆
          cell64 (st + 128#64) 1#64 ⋆ cell64 (st + 136#64) 1#64 ⋆ cell64 (st + 144#64) 0#64 ⋆
          cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ cell64 (st + 152#64) 0#64 ⋆
          cell64 (st + 160#64) 0#64 ⋆ region (st + 240#64) 24 ⋆ Hdr124 ⋆ F0)) m32 := by fperm hm32
      refine cCall_mono_s7 (cCall0_objvecInit_s7 hm32V h32) fun ⟨⟩ m33 ⟨h33, hm33⟩ => ?_
      have hm33V : (region (st + 240#64) 24 ⋆ (lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆
          lkIndObjVecMem (st + 192#64) 0#64 0#64 0#64 ⋆
          lkIndObjVecMem (st + 216#64) 0#64 0#64 0#64 ⋆
          cell (t := i32) (st + 264#64) 0#32 ⋆ cell (t := i32) (st + 268#64) 0#32 ⋆
          cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 128#64) 1#64 ⋆
          cell64 (st + 136#64) 1#64 ⋆ cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆
          cell64 (st + 280#64) 0#64 ⋆ cell64 (st + 152#64) 0#64 ⋆ cell64 (st + 160#64) 0#64 ⋆
          Hdr124 ⋆ F0)) m33 := by fperm hm33
      refine cCall_mono_s7 (cCall0_objvecInit_s7 hm33V h33) fun ⟨⟩ m34 ⟨h34, hm34⟩ => ?_
      -- Reassemble exact `lkIndState288Mem ⋆ Eq mF` and hand off to `hTail`!
      have h288Eq : (lkIndState288Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lpsP
          (lkUnbox npRaw) isU saf nnested 1#64 1#64 0#32 0#32 1#64 1#64 0#64 0#64 0#64
          (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
          0#32 0#32 0#64 0#64 ⋆ Eq mF) m34 := by
        have hSplit : ((Hdr124 ⋆ cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 128#64) 1#64 ⋆
            cell64 (st + 136#64) 1#64 ⋆ cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 152#64) 0#64 ⋆
            cell64 (st + 160#64) 0#64) ⋆
            ((lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆
              lkIndObjVecMem (st + 192#64) 0#64 0#64 0#64 ⋆
              lkIndObjVecMem (st + 216#64) 0#64 0#64 0#64 ⋆
              lkIndObjVecMem (st + 240#64) 0#64 0#64 0#64 ⋆
              cell (t := i32) (st + 264#64) 0#32 ⋆ cell (t := i32) (st + 268#64) 0#32 ⋆
              cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64) ⋆ F0)) m34 := by
          fperm hm34
        obtain ⟨mHdr, mRest, hu1, hd1, hHdr, hRest⟩ := sep_iff.mp hSplit
        have hHdr168 : lkIndStateHdr168Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lpsP
            (lkUnbox npRaw) isU saf nnested 1#64 1#64 0#32 0#32 1#64 1#64 0#64 0#64 0#64 mHdr := by
          dsimp only [lkIndStateHdr168Mem]; dsimp only [Hdr124, HdrPre88] at hHdr; fperm hHdr
        have hAll := sep_iff.mpr ⟨mHdr, mRest, hu1, hd1, hHdr168, hRest⟩
        dsimp only [lkIndState288Mem, lkIndStateTail120Mem, F0] at hAll ⊢
        fperm hAll
      have h288 : (LkLiveHeapExtCore rt H ⋆
          lkIndState288Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lpsP (lkUnbox npRaw)
            isU saf nnested 1#64 1#64 0#32 0#32 1#64 1#64 0#64 0#64 0#64
            (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
            0#32 0#32 0#64 0#64 ⋆
          sfScratchPad 288#64 st ⋆ OpsEnv) m34 := by
        have h1 := sep_mono_r (fun _ heq => heq ▸ hF) h288Eq
        dsimp only [F0All] at h1; fperm h1
      -- Extract `MultiHeapInv` from `mF`, proving `sfScratchOwn` & `SfScratchOwned` in `m34`!
      have hF' : (LkLiveHeapExtCore rt H ⋆ (sfScratchPad 288#64 st ⋆ OpsEnv)) mF := by
        dsimp only [F0All] at hF; fperm hF
      obtain ⟨mCoreF, mPadOps, huF, hdF, hCoreF, hPadOps⟩ := sep_iff.mp hF'
      obtain ⟨regs0, live0, rm0, addrs0, ds0, dsc0, _, _, _, _, _, _, hmCoreF⟩ := hCoreF
      have hmF_mh : ∃ RF, (MultiHeapInv rt regs0 live0 ⋆ RF) mF := by
        refine ⟨lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] ds0 dsc0 ⋆ lkHeapObjsMem H addrs0 ⋆
          Eq mPadOps, ?_⟩
        have t := sep_iff.mpr ⟨mCoreF, mPadOps, huF, hdF, hmCoreF, rfl⟩; fperm t
      obtain ⟨RF, hRF⟩ := hmF_mh
      have hm0_mh : (MultiHeapInv rt regs0 live0 ⋆ (region st 288 ⋆ RF)) m0 := by
        have t := sep_iff.mpr ⟨mR, mF, hu, hd, hR, hRF⟩; fperm t
      have hm34_mh : ∃ R34, (MultiHeapInv rt regs0 live0 ⋆ R34) m34 := by
        have t := sep_mono_r (fun _ heq => heq ▸ hRF) h288Eq
        exact ⟨_, by fperm t⟩
      obtain ⟨_, hm0Eq, _⟩ := sep_tighten_r hm0_mh
      have hOwnLift : ∀ (sz' p' : BitVec 64),
          sfScratchOwn rt sz' p' m0 → sfScratchOwn rt sz' p' m34 := by
        intro sz' p' ⟨regsB, liveB, RB, hmB, hlvB⟩
        obtain ⟨_, hmBEq, _⟩ := sep_tighten_r hmB
        obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hm0Eq hmBEq
        obtain ⟨R34, hR34⟩ := hm34_mh
        exact ⟨regs0, live0, R34, hR34, by rwa [hlvEq]⟩
      exact hTail st lpsP npRaw isU saf m34 hst (hOwnLift 288#64 st hOwnSt)
        (fun bp hbp => hOwnLift bp.1 bp.2 (hOwnK bp hbp)) hNeK h288 h34

/-! ## 3. `lkIndMkAsciiNameSpec` & `lkIndStateNewTail` Unconditional Framing -/

/-- Unconditional disjoint-frame preservation across `lkIndMkAsciiNameSpec bs`: via
`multiHeapInv_det_split` + `hasFixedDom_lkRtMetaMem`, any predicate `P` separated from
`MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm` is preserved verbatim across both the string
allocation and `lkNameMkStrSpec` on every non-null return `pfx ≠ 0#64`! -/
theorem lkIndMkAsciiName_frame_pres {bs : List UInt8} {rt : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post ty1}
    (hMH : ∃ regs live rm R0, (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ P ⋆ R0) m)
    (hSpec : lkIndMkAsciiNameSpec bs (rt, ()) m Q (fun _ _ _ _ => False)) :
    lkIndMkAsciiNameSpec bs (rt, ()) m
      (fun (pfx, ()) m' => Q (pfx, ()) m' ∧ (pfx ≠ 0#64 → ∃ R', (P ⋆ R') m'))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨regs, live, rm, R, hm, hOom, hQ⟩
  rcases hMH with ⟨regs0, live0, rm0, R0, hm0⟩
  have hm0' : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ (P ⋆ R0)) m := by fperm hm0
  obtain ⟨hRg, hLv, mR, hmEq, hRmR, hPR0⟩ := sep_cancel_mh_rm_s7 hm hm0'
  clear hRg hLv
  refine ⟨regs, live, rm, Eq mR, hmEq,
    fun m1 hmo hm1 => ⟨hOom m1 hmo (sep_mono_r (fun _ h => h ▸ hRmR) hm1),
      fun hne => absurd rfl hne⟩,
    fun s m1 ⟨regs1, cap1, hgeom, hsNe, hsAl, hsNs, hle, hcap, hnone, hm1⟩ => ?_⟩
  have hNm := hQ s m1 ⟨regs1, cap1, hgeom, hsNe, hsAl, hsNs, hle, hcap, hnone,
    sep_mono_r (fun _ h => h ▸ hRmR) hm1⟩
  have hMH1 : ∃ regs' live' rm' R',
      (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ P ⋆ R') m1 := by
    let total := 32 + (bs.length + 1)
    let sz := BitVec.ofNat 64 (bs.length + 1)
    let ulen := BitVec.ofNat 64 bs.length
    refine ⟨regs1, live.insert s cap1,
      { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat },
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆ cell64 (s + 8#64) sz ⋆
        cell64 (s + 16#64) sz ⋆ cell64 (s + 24#64) ulen ⋆ bytes (s + 32#64) (bs ++ [0]) ⋆
        region (s + BitVec.ofNat 64 total) (cap1 - total) ⋆ R0, ?_⟩
    have hm1' := sep_mono_r (fun _ h => h ▸ hPR0) hm1
    fperm hm1'
  exact lkNameMkStrSpec_frame_pres_s7 hMH1 hNm

/-- Unconditional preservation of any disjoint frame `P` across `lkIndStateNewZeroLoop`
(for arbitrary `fuel` and starting index `i`), because the zero-init loop only writes into
the freshly allocated `nindices`, `m_has_projs`, and `m_has_eta` scratch arrays! -/
theorem lkIndStateNewZeroLoop_frame_pres {st nraw praw eraw sz : BitVec 64} {P K : Mem 64 → Prop} :
    ∀ (fuel : Nat) (i : BitVec 64) (m : Mem 64),
      i.toNat ≤ sz.toNat →
      sz.toNat * 8 < 2 ^ 64 →
      (cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
       cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
       region (nraw + i * 8#64) ((sz.toNat - i.toNat) * 8) ⋆
       region (praw + i) (sz.toNat - i.toNat) ⋆
       region (eraw + i) (sz.toNat - i.toNat) ⋆ P) m →
      lkIndStateNewZeroLoop st K fuel i m →
      lkIndStateNewZeroLoop st (fun m' => K m' ∧ ∃ R', (P ⋆ R') m') fuel i m
  | 0, i, m, _, _, hMem, hLoop => by
      dsimp only [lkIndStateNewZeroLoop] at hLoop ⊢
      have hP : (P ⋆ (cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
          cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
          region (nraw + i * 8#64) ((sz.toNat - i.toNat) * 8) ⋆
          region (praw + i) (sz.toNat - i.toNat) ⋆
          region (eraw + i) (sz.toNat - i.toNat))) m := by fperm hMem
      exact mGuard64_mono_eq_s7 hLoop fun hk => ⟨hk, _, hP⟩
  | fuel + 1, i, m, hle, hfit, hMem, hLoop => by
      dsimp only [lkIndStateNewZeroLoop] at hLoop ⊢
      rcases hLoop with ⟨szG, RG, hmG, hultG, h0⟩
      have hSzEq : szG = sz := sfCell64_agree hmG
        (by have t : (cell64 (st + 176#64) sz ⋆ (cell64 (st + 144#64) nraw ⋆
              cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
              region (nraw + i * 8#64) ((sz.toNat - i.toNat) * 8) ⋆
              region (praw + i) (sz.toNat - i.toNat) ⋆
              region (eraw + i) (sz.toNat - i.toNat) ⋆ P)) m := by fperm hMem
            exact t)
      subst szG
      have hilt : i.toNat < sz.toNat := by simpa [BitVec.ult] using hultG
      have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      -- Split head `8`-byte slot from `nraw` region and head `1`-byte slots from `praw`/`eraw`.
      have hRegN : ∀ mx, region (nraw + i * 8#64) ((sz.toNat - i.toNat) * 8) mx →
          ∃ vn, (cell64 (nraw + i * 8#64) vn ⋆
            region (nraw + (i + 1#64) * 8#64) ((sz.toNat - (i + 1#64).toNat) * 8)) mx := by
        intro mx hr
        have hsum : 8 + (sz.toNat - (i + 1#64).toNat) * 8 = (sz.toNat - i.toNat) * 8 := by omega
        have heq := region_merge_eq (a := nraw + i * 8#64) (n1 := 8)
          (n2 := (sz.toNat - (i + 1#64).toNat) * 8) (n := (sz.toNat - i.toNat) * 8) hsum (by omega)
        rw [← heq] at hr
        have hadd : nraw + i * 8#64 + 8#64 = nraw + (i + 1#64) * 8#64 := by bv_omega
        rw [hadd] at hr
        rcases sep_iff.mp hr with ⟨m1, m2, hu, hd, h1, h2⟩
        obtain ⟨vn, hvn⟩ := region_to_cell_bits (b := 8) h1
        exact ⟨vn, sep_iff.mpr ⟨m1, m2, hu, hd, hvn, h2⟩⟩
      have hReg1 : ∀ (base : BitVec 64) mx, region (base + i) (sz.toNat - i.toNat) mx →
          ∃ vb : BitVec 8, (cell (t := i8) (base + i) vb ⋆
            region (base + (i + 1#64)) (sz.toNat - (i + 1#64).toNat)) mx := by
        intro base mx hr
        have heq := region_merge_eq (a := base + i) (n1 := 1)
          (n2 := sz.toNat - (i + 1#64).toNat) (n := sz.toNat - i.toNat) (by omega) (by omega)
        rw [← heq] at hr
        have hadd : base + i + 1#64 = base + (i + 1#64) := by bv_omega
        rw [hadd] at hr
        rcases sep_iff.mp hr with ⟨m1, m2, hu, hd, h1, h2⟩
        obtain ⟨vb, hvb⟩ := region_to_cell_bits (b := 1) h1
        exact ⟨vb, sep_iff.mpr ⟨m1, m2, hu, hd, hvb, h2⟩⟩
      obtain ⟨mN, mR1, hu1, hd1, hN, hR1⟩ := sep_iff.mp
        (by fperm hMem : (region (nraw + i * 8#64) ((sz.toNat - i.toNat) * 8) ⋆
          (region (praw + i) (sz.toNat - i.toNat) ⋆
           (region (eraw + i) (sz.toNat - i.toNat) ⋆
            (cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
             cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆ P)))) m)
      obtain ⟨vn, hN'⟩ := hRegN mN hN
      obtain ⟨mP, mR2, hu2, hd2, hP1, hR2⟩ := sep_iff.mp hR1
      obtain ⟨vp, hP'⟩ := hReg1 praw mP hP1
      obtain ⟨mE, mR3, hu3, hd3, hE1, hR3⟩ := sep_iff.mp hR2
      obtain ⟨ve, hE'⟩ := hReg1 eraw mE hE1
      let TailP : Mem 64 → Prop :=
        cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
        cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
        region (nraw + (i + 1#64) * 8#64) ((sz.toNat - (i + 1#64).toNat) * 8) ⋆
        region (praw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆
        region (eraw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆ P
      have hSp : (cell64 (nraw + i * 8#64) vn ⋆ cell (t := i8) (praw + i) vp ⋆
          cell (t := i8) (eraw + i) ve ⋆ TailP) m := by
        have t := sep_iff.mpr ⟨mN, mR1, hu1, hd1, hN',
          sep_iff.mpr ⟨mP, mR2, hu2, hd2, hP', sep_iff.mpr ⟨mE, mR3, hu3, hd3, hE', hR3⟩⟩⟩
        dsimp only [TailP]; fperm t
      refine ⟨sz, RG, hmG, hultG, ?_⟩
      have hRdN : (cell64 (st + 144#64) nraw ⋆ (cell64 (nraw + i * 8#64) vn ⋆
          cell (t := i8) (praw + i) vp ⋆ cell (t := i8) (eraw + i) ve ⋆
          cell64 (st + 176#64) sz ⋆ cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
          region (nraw + (i + 1#64) * 8#64) ((sz.toNat - (i + 1#64).toNat) * 8) ⋆
          region (praw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆
          region (eraw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆ P)) m := by
        dsimp only [TailP] at hSp; fperm hSp
      refine mRd64_mono_s7 (sfIndMRd64_pres hRdN h0) fun ni m1 ⟨h1, hni, hm1⟩ => by
        subst ni; subst m1
        refine mWr64_step_s7 (by fperm hSp) h1 fun m2 h2 hm2 => ?_
        have hRdP : (cell64 (st + 272#64) praw ⋆ (cell64 (nraw + i * 8#64) 0#64 ⋆
            cell (t := i8) (praw + i) vp ⋆ cell (t := i8) (eraw + i) ve ⋆
            cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆ cell64 (st + 280#64) eraw ⋆
            region (nraw + (i + 1#64) * 8#64) ((sz.toNat - (i + 1#64).toNat) * 8) ⋆
            region (praw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆
            region (eraw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆ P)) m2 := by
          dsimp only [TailP] at hm2; fperm hm2
        refine mRd64_mono_s7 (sfIndMRd64_pres hRdP h2) fun hp m3 ⟨h3, hhp, hm3⟩ => by
          subst hp; subst m3
          have hmWr8 : ∀ {a : BitVec 64} {old val : BitVec 8} {Q1 Q2 F : Mem 64 → Prop}
              {mx : Mem 64}, (cell (t := i8) a old ⋆ F) mx → mWr8 a val Q1 mx →
              (∀ my, Q1 my → (cell (t := i8) a val ⋆ F) my → Q2 my) → mWr8 a val Q2 mx := by
            intro a old val Q1 Q2 F mx hM hW hC
            rcases hW with ⟨o0, R0, hm0, hk0⟩
            have hEq : o0 = old := Option.some.inj
              ((loadVal_cell (by decide) hm0).symm.trans (loadVal_cell (by decide) hM))
            subst o0
            obtain ⟨mF', hmF', hFmF⟩ := sep_tighten_r hM
            obtain ⟨mR0', hmR0', hR0m⟩ := sep_tighten_r hm0
            have hmEq := sep_fixedDom_cancel (hasFixedDom_cell (t := i8) a old)
              (hasFixedDom_cell (t := i8) a old) hmF' hmR0'
            refine ⟨old, Eq mF', hmF', fun my hmy => hC my
              (hk0 my (sep_mono_r (fun _ h => h ▸ (hmEq ▸ hR0m)) hmy))
              (sep_mono_r (fun _ h => h ▸ hFmF) hmy)⟩
          refine hmWr8 (by fperm hm2) h3 fun m4 h4 hm4 => ?_
          have hRdE : (cell64 (st + 280#64) eraw ⋆ (cell64 (nraw + i * 8#64) 0#64 ⋆
              cell (t := i8) (praw + i) 0#8 ⋆ cell (t := i8) (eraw + i) ve ⋆
              cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆ cell64 (st + 272#64) praw ⋆
              region (nraw + (i + 1#64) * 8#64) ((sz.toNat - (i + 1#64).toNat) * 8) ⋆
              region (praw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆
              region (eraw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆ P)) m4 := by
            dsimp only [TailP] at hm4; fperm hm4
          refine mRd64_mono_s7 (sfIndMRd64_pres hRdE h4) fun he m5 ⟨h5, hhe, hm5⟩ => by
            subst he; subst m5
            refine hmWr8 (by fperm hm4) h5 fun m6 h6 hm6 => ?_
            have hRec := lkIndStateNewZeroLoop_frame_pres
              (P := P ⋆ cell64 (nraw + i * 8#64) 0#64 ⋆ cell (t := i8) (praw + i) 0#8 ⋆
                cell (t := i8) (eraw + i) 0#8)
              fuel (i + 1#64) m6 (by omega) hfit (by dsimp only [TailP] at hm6; fperm hm6) h6
            have hMono : ∀ (f : Nat) (j : BitVec 64) (K1 K2 : Mem 64 → Prop) (mx : Mem 64),
                (∀ my, K1 my → K2 my) → lkIndStateNewZeroLoop st K1 f j mx →
                lkIndStateNewZeroLoop st K2 f j mx := by
              intro f; induction f with
              | zero => intro j K1 K2 mx hi hL; exact mGuard64_mono_eq_s7 hL (hi _)
              | succ f ih =>
                  intro j K1 K2 mx hi hL
                  exact mGuard64_mono_eq_s7 hL fun h1 => mRd64_mono_s7 h1 fun _ _ h2 =>
                    mWr64_mono_s7 h2 fun _ h3 => mRd64_mono_s7 h3 fun _ _ h4 =>
                      mWr8_mono_s7 h4 fun _ h5 => mRd64_mono_s7 h5 fun _ _ h6 =>
                        mWr8_mono_s7 h6 fun _ h7 => ih _ K1 K2 _ hi h7
            exact hMono fuel (i + 1#64) _ _ m6
              (fun my ⟨hk, R', hPR'⟩ => ⟨hk, cell64 (nraw + i * 8#64) 0#64 ⋆
                cell (t := i8) (praw + i) 0#8 ⋆ cell (t := i8) (eraw + i) 0#8 ⋆ R', by fperm hPR'⟩)
              hRec

/-- **Complete `lkIndStateNewTail` Pin-Preserving Walk (`lkIndStateNewTail_pin_compiled`)**:
walks BOTH the `sz = 0#64` fast path and the `sz ≠ 0#64` path (`3 × c0_mheap_malloc`, OOM rollback
returning `0#64`, `3 × mWr64`, and `lkIndStateNewZeroLoop_frame_pres`), unconditionally preserving
any disjoint frame `P` (in particular `sfIndStateNewPinMem`) on every non-null return `self ≠ 0#64`!
-/
theorem lkIndStateNewTail_pin_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st sz n0 p0 e0 : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post ty1}
    (hfit : sz.toNat * 8 < 2 ^ 64)
    (hMH : ∃ regs live R0, (MultiHeapInv rt regs live ⋆ cell64 (st + 176#64) sz ⋆
      cell64 (st + 144#64) n0 ⋆ cell64 (st + 272#64) p0 ⋆ cell64 (st + 280#64) e0 ⋆ P ⋆ R0) m)
    (hTail : lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st Q m) :
    lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st
      (fun (self, ()) m' => Q (self, ()) m' ∧ (self ≠ 0#64 → ∃ R', (P ⋆ R') m')) m := by
  have hMalPres : ∀ {n : BitVec 64} {F : Mem 64 → Prop} {mx : Mem 64}
      {K : BitVec 64 → Mem 64 → Prop},
      0 < n.toNat →
      (∃ regs live, (MultiHeapInv rt regs live ⋆ F) mx) →
      cMalloc (lkIndPreK 13 Γext Ψ ro) rt n K mx →
      cMalloc (lkIndPreK 13 Γext Ψ ro) rt n
        (fun p my => K p my ∧
          (∃ regs' live' R', (MultiHeapInv rt regs' live' ⋆ F ⋆ R') my) ∧
          (p ≠ 0#64 → ∃ regs' live' R',
            (MultiHeapInv rt regs' live' ⋆ region p n.toNat ⋆ F ⋆ R') my)) mx := by
    intro n F mx K hpos ⟨regs0, live0, hm0⟩ ⟨Q0, hc0, hQ0⟩
    obtain ⟨Q1, hMal1, hQ1⟩ := lkIndPre13_unwrap_malloc hc0
    rcases hMal1 with ⟨regs1, live1, R1, hm1, hres⟩
    obtain ⟨mF, hmF, hFmF⟩ := sep_tighten_r hm0
    obtain ⟨mR1, hmR1, hR1m⟩ := sep_tighten_r hm1
    obtain ⟨rfl, rfl, hEqM⟩ := multiHeapInv_det_split hmF hmR1
    refine ⟨fun (p, ()) my => Q1 (p, ()) my ∧
        (∃ regs' live' R', (MultiHeapInv rt regs' live' ⋆ F ⋆ R') my) ∧
        (p ≠ 0#64 → ∃ regs' live' R',
          (MultiHeapInv rt regs' live' ⋆ region p n.toNat ⋆ F ⋆ R') my),
      lkIndPre13_enter_malloc ⟨regs0, live0, Eq mF, hmF, fun p my hbr => by
        rcases hbr with ⟨rfl, hoom, hmy⟩ |
          ⟨regs', cap, hgeom, hpNe, hmod, hle, hcap, h64, hfitC, hlt, hnone, hmy⟩
        · have hmyF : (MultiHeapInv rt regs0 live0 ⋆ F) my := sep_mono_r (fun _ h => h ▸ hFmF) hmy
          refine ⟨hres 0#64 my (Or.inl ⟨rfl, hoom, sep_mono_r (fun _ h => h ▸ (hEqM ▸ hR1m)) hmy⟩),
            ⟨regs0, live0, emp, by rw [sep_emp]; exact hmyF⟩, fun hne => absurd rfl hne⟩
        · refine ⟨hres p my (Or.inr ⟨regs', cap, hgeom, hpNe, hmod, hle, hcap, h64, hfitC, hlt,
            hnone, sep_mono_r (fun _ h => h ▸ (hEqM ▸ hR1m)) hmy⟩), ?_, fun _ => ?_⟩
          · have hmyF : (MultiHeapInv rt regs' (live0.insert p cap) ⋆ region p cap ⋆ F) my :=
              sep_mono_r (fun _ h => h ▸ hFmF) hmy
            exact ⟨regs', live0.insert p cap, region p cap, by fperm hmyF⟩
          · have hmyF : (MultiHeapInv rt regs' (live0.insert p cap) ⋆ region p cap ⋆ F) my :=
              sep_mono_r (fun _ h => h ▸ hFmF) hmy
            have hsp := region_merge_eq (a := p) (n1 := n.toNat) (n2 := cap - n.toNat) (n := cap)
              (by omega) (by omega)
            have hmySp : (MultiHeapInv rt regs' (live0.insert p cap) ⋆
                (region p n.toNat ⋆
                  region (p + BitVec.ofNat 64 n.toNat) (cap - n.toNat)) ⋆ F) my := by
              rw [hsp]; exact hmyF
            exact ⟨regs', live0.insert p cap, region (p + BitVec.ofNat 64 n.toNat) (cap - n.toNat),
              by fperm hmySp⟩⟩,
      fun ⟨p, ⟨⟩⟩ my ⟨hq1, hpres, hnn⟩ => ⟨hQ0 (p, ()) my (hQ1 (p, ()) my hq1), hpres, hnn⟩⟩
  rcases hMH with ⟨regs0, live0, R0, hm0⟩
  dsimp only [lkIndStateNewTail] at hTail ⊢
  have hRd0 : (cell64 (st + 176#64) sz ⋆ (MultiHeapInv rt regs0 live0 ⋆
      cell64 (st + 144#64) n0 ⋆ cell64 (st + 272#64) p0 ⋆ cell64 (st + 280#64) e0 ⋆
      P ⋆ R0)) m := by fperm hm0
  refine mRd64_mono_s7 (sfIndMRd64_pres hRd0 hTail) fun szV m1 ⟨h1, hszEq, hm1⟩ => by
    subst szV; subst m1
    by_cases hsz0 : sz = 0#64
    · rw [ite_eq_left hsz0] at h1 ⊢
      exact ⟨h1, fun _ => ⟨MultiHeapInv rt regs0 live0 ⋆ cell64 (st + 176#64) sz ⋆
        cell64 (st + 144#64) n0 ⋆ cell64 (st + 272#64) p0 ⋆ cell64 (st + 280#64) e0 ⋆ R0,
        by fperm hm0⟩⟩
    rw [ite_eq_right hsz0] at h1 ⊢
    have hszPos : 0 < sz.toNat :=
      match Nat.eq_zero_or_pos sz.toNat with
      | Or.inl hz => absurd (BitVec.eq_of_toNat_eq hz) hsz0
      | Or.inr hp => hp
    have hshlEq : (sz <<< (3 : Nat)).toNat = sz.toNat * 8 := by
      rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
    have hshlPos : 0 < (sz <<< (3 : Nat)).toNat := by omega
    refine mRd64_mono_s7 (sfIndMRd64_pres hRd0 h1) fun sz1 m2 ⟨h2, hsz1, hm2⟩ => by
      subst sz1; subst m2
      let FCore : Mem 64 → Prop :=
        cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) n0 ⋆
        cell64 (st + 272#64) p0 ⋆ cell64 (st + 280#64) e0 ⋆ P ⋆ R0
      refine cCall_mono_s7 (hMalPres (F := FCore) hshlPos
          ⟨regs0, live0, by dsimp only [FCore]; fperm hm0⟩ h2)
        fun ⟨nraw, ⟨⟩⟩ m3 ⟨h3, ⟨regs1, live1, R1, hm3⟩, hnnN⟩ => ?_
      have hRd1 : (cell64 (st + 176#64) sz ⋆ (MultiHeapInv rt regs1 live1 ⋆
          cell64 (st + 144#64) n0 ⋆ cell64 (st + 272#64) p0 ⋆ cell64 (st + 280#64) e0 ⋆
          P ⋆ R0 ⋆ R1)) m3 := by dsimp only [FCore] at hm3; fperm hm3
      refine mRd64_mono_s7 (sfIndMRd64_pres hRd1 h3) fun sz2 m4 ⟨h4, hsz2, hm4⟩ => by
        subst sz2; subst m4
        by_cases hn0 : nraw = 0#64
        · refine cCall_mono_s7 (hMalPres (F := FCore ⋆ R1) hszPos ⟨regs1, live1, by fperm hm3⟩ h4)
            fun ⟨praw, ⟨⟩⟩ m5 ⟨h5, ⟨regs2, live2, R2, hm5⟩, _⟩ => ?_
          have hRd2 : (cell64 (st + 176#64) sz ⋆ (MultiHeapInv rt regs2 live2 ⋆
              cell64 (st + 144#64) n0 ⋆ cell64 (st + 272#64) p0 ⋆ cell64 (st + 280#64) e0 ⋆
              P ⋆ R0 ⋆ R1 ⋆ R2)) m5 := by dsimp only [FCore] at hm5; fperm hm5
          refine mRd64_mono_s7 (sfIndMRd64_pres hRd2 h5) fun sz3 m6 ⟨h6, hsz3, hm6⟩ => by
            subst sz3; subst m6
            refine cCall_mono_s7 (hMalPres (F := FCore ⋆ R1 ⋆ R2) hszPos
                ⟨regs2, live2, by fperm hm5⟩ h6)
              fun ⟨eraw, ⟨⟩⟩ m7 ⟨h7, _, _⟩ => ?_
            refine mWr64_mono_s7 h7 fun m8 h8 => mWr64_mono_s7 h8 fun m9 h9 =>
              mWr64_mono_s7 h9 fun m10 h10 => ?_
            rw [ite_eq_left (Or.inl hn0)] at h10 ⊢
            exact cCall_mono_s7 h10 fun ⟨⟩ m11 hq => ⟨hq, fun hne => absurd rfl hne⟩
        obtain ⟨regs1', live1', R1', hm3N⟩ := hnnN hn0
        refine cCall_mono_s7 (hMalPres (F := region nraw (sz <<< (3 : Nat)).toNat ⋆ FCore ⋆ R1')
            hszPos ⟨regs1', live1', by fperm hm3N⟩ h4)
          fun ⟨praw, ⟨⟩⟩ m5 ⟨h5, ⟨regs2, live2, R2, hm5⟩, hnnP⟩ => ?_
        have hRd2 : (cell64 (st + 176#64) sz ⋆ (MultiHeapInv rt regs2 live2 ⋆
            region nraw (sz <<< (3 : Nat)).toNat ⋆ cell64 (st + 144#64) n0 ⋆
            cell64 (st + 272#64) p0 ⋆ cell64 (st + 280#64) e0 ⋆ P ⋆ R0 ⋆ R1' ⋆ R2)) m5 := by
          dsimp only [FCore] at hm5; fperm hm5
        refine mRd64_mono_s7 (sfIndMRd64_pres hRd2 h5) fun sz3 m6 ⟨h6, hsz3, hm6⟩ => by
          subst sz3; subst m6
          by_cases hp0 : praw = 0#64
          · refine cCall_mono_s7 (hMalPres
                (F := region nraw (sz <<< (3 : Nat)).toNat ⋆ FCore ⋆ R1' ⋆ R2)
                hszPos ⟨regs2, live2, by fperm hm5⟩ h6)
              fun ⟨eraw, ⟨⟩⟩ m7 ⟨h7, _, _⟩ => ?_
            refine mWr64_mono_s7 h7 fun m8 h8 => mWr64_mono_s7 h8 fun m9 h9 =>
              mWr64_mono_s7 h9 fun m10 h10 => ?_
            rw [ite_eq_left (Or.inr (Or.inl hp0))] at h10 ⊢
            exact cCall_mono_s7 h10 fun ⟨⟩ m11 hq => ⟨hq, fun hne => absurd rfl hne⟩
          obtain ⟨regs2', live2', R2', hm5P⟩ := hnnP hp0
          refine cCall_mono_s7 (hMalPres
              (F := region praw sz.toNat ⋆ region nraw (sz <<< (3 : Nat)).toNat ⋆ FCore ⋆ R1' ⋆ R2')
              hszPos ⟨regs2', live2', by fperm hm5P⟩ h6)
            fun ⟨eraw, ⟨⟩⟩ m7 ⟨h7, _, hnnE⟩ => ?_
          by_cases he0 : eraw = 0#64
          · refine mWr64_mono_s7 h7 fun m8 h8 => mWr64_mono_s7 h8 fun m9 h9 =>
              mWr64_mono_s7 h9 fun m10 h10 => ?_
            rw [ite_eq_left (Or.inr (Or.inr he0))] at h10 ⊢
            exact cCall_mono_s7 h10 fun ⟨⟩ m11 hq => ⟨hq, fun hne => absurd rfl hne⟩
          obtain ⟨regs3', live3', R3', hm7E⟩ := hnnE he0
          have hAll7 : (cell64 (st + 144#64) n0 ⋆ cell64 (st + 272#64) p0 ⋆
              cell64 (st + 280#64) e0 ⋆ cell64 (st + 176#64) sz ⋆ region nraw (sz.toNat * 8) ⋆
              region praw sz.toNat ⋆ region eraw sz.toNat ⋆ P ⋆
              (MultiHeapInv rt regs3' live3' ⋆ R0 ⋆ R1' ⋆ R2' ⋆ R3')) m7 := by
            rw [hshlEq] at hm7E; dsimp only [FCore] at hm7E; fperm hm7E
          refine mWr64_step_s7 (by fperm hAll7) h7 fun m8 h8 hm8 => ?_
          refine mWr64_step_s7 (by fperm hm8) h8 fun m9 h9 hm9 => ?_
          refine mWr64_step_s7 (by fperm hm9) h9 fun m10 h10 hm10 => ?_
          have hNone : ¬ (nraw = 0#64 ∨ praw = 0#64 ∨ eraw = 0#64) := fun h => by
            rcases h with rfl | rfl | rfl <;> contradiction
          rw [ite_eq_right hNone] at h10 ⊢
          rcases h10 with ⟨fuel, hLoop⟩
          refine ⟨fuel, ?_⟩
          have hLoopMem : (cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
              cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
              region (nraw + 0#64 * 8#64) ((sz.toNat - (0#64 : BitVec 64).toNat) * 8) ⋆
              region (praw + 0#64) (sz.toNat - (0#64 : BitVec 64).toNat) ⋆
              region (eraw + 0#64) (sz.toNat - (0#64 : BitVec 64).toNat) ⋆
              (P ⋆ (MultiHeapInv rt regs3' live3' ⋆ R0 ⋆ R1' ⋆ R2' ⋆ R3'))) m10 := by
            simp only [BitVec.zero_mul, BitVec.add_zero, BitVec.toNat_ofNat, Nat.zero_mod,
              Nat.sub_zero]
            fperm hm10
          have hZ := lkIndStateNewZeroLoop_frame_pres fuel 0#64 m10 (by simp) hfit hLoopMem hLoop
          have hMono : ∀ (f : Nat) (j : BitVec 64) (K1 K2 : Mem 64 → Prop) (mx : Mem 64),
              (∀ my, K1 my → K2 my) → lkIndStateNewZeroLoop st K1 f j mx →
              lkIndStateNewZeroLoop st K2 f j mx := by
            intro f; induction f with
            | zero => intro j K1 K2 mx hi hL; exact mGuard64_mono_eq_s7 hL (hi _)
            | succ f ih =>
                intro j K1 K2 mx hi hL
                exact mGuard64_mono_eq_s7 hL fun h1 => mRd64_mono_s7 h1 fun _ _ h2 =>
                  mWr64_mono_s7 h2 fun _ h3 => mRd64_mono_s7 h3 fun _ _ h4 =>
                    mWr8_mono_s7 h4 fun _ h5 => mRd64_mono_s7 h5 fun _ _ h6 =>
                      mWr8_mono_s7 h6 fun _ h7 => ih _ K1 K2 _ hi h7
          exact hMono fuel 0#64 _ _ m10
            (fun my ⟨hq, R', hPR'⟩ => ⟨hq, fun _ =>
              ⟨(MultiHeapInv rt regs3' live3' ⋆ R0 ⋆ R1' ⋆ R2' ⋆ R3') ⋆ R', by fperm hPR'⟩⟩) hZ

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 sfIndStateNewPinMem
#assert_std3 sfIndStateNewPinMem_pool_env
#assert_std3 sfIndState288_to_pin
#assert_std3 lkIndStateNew_init288_compiled
#assert_std3 lkIndMkAsciiName_frame_pres
#assert_std3 lkIndStateNewZeroLoop_frame_pres
#assert_std3 lkIndStateNewTail_pin_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7StateNew
