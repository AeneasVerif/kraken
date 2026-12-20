/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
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
# Wave-E6 Inductive-Core Entry, Teardown, & 13-Stage Discharge
(`SingleFile/UnivAddIndCoreEntry7Stages`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
discharge of **`SfIndCoreEntryFaithful InBound7`** on real compiled `lkIndPreK 41` / `40` / `13`
and `lkIndStateDestroySpec` over `sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt)`:

1. **Concrete `288`-Byte `LkIndState` Spatial Layout (`lkIndState288Mem`)**:
   - Exact split layout `lkIndStateHdr168Mem ⋆ lkIndStateTail120Mem` covering all `288` bytes of
     `LkIndState` (`rt`, `pool`, `env`, `ops`, `lkNameGenMem (st + 32)`,
     `lkLocalCtxMem (st + 48)`, `lps`, `np`, `isU`, `saf`, `nnested`, `mLvls`, `mRes`, `isNotZ`,
     `kTgt`, `mElim`, `mLvl`, `nindPtr`, `recPtr`, `recLen`, `4` `LkIndObjVec` headers at
     `st + 168..240`, `isImpred`, `hasLE`, `projPtr`, `etaPtr`).
   - Exact `288`-byte merge `sfIndState288_to_region` for real `c0MheapFreeSpec (rt, self, ())`.
2. **Concrete `SfIndStateOwned` Token & Direct Compiled `lk_ind_state_destroy` Teardown**:
   - `sfIndStateOwned_of_clean288`: walks ALL teardown stages of real compiled
     `lkIndStateDestroySpec (self, 0#32, ())` (`recPtr = 0`, `3× lkIndFreeOptPtr` (`0#64`),
     `4× lkIndObjVecDestroySpec`, `3× lkDecCoreSpec`, `lkLctxDestroySpec`, `lkNgenDestroySpec`,
     `sfIndState288_to_region`, and `sfLiveExtCore_free_scratch` on `self`)!
   - `lkIndStateDestroySpec_owned_ok`: directly discharges `SfIndCoreEntryFaithful.state_destroy_ok`
     for ANY post-run `lkenv'` with **ZERO extra teardown assumptions**!
3. **Direct Compiled Stage Walkers & `SfIndCoreEntryFaithful InBound7` Discharge**:
   - **Stage 1 (`sfIndStage1_dupLParams_compiled`)**: wired directly in
     `sfIndCoreEntryFaithful_compiled` from `#71`'s `sfInd_stage1_dupLParams_walk`!
   - **Stage 4 (`sfIndStage4_initKTarget_compiled`)**: standalone compiled helper unwrapping
     `lkIndPre40_unwrap_init_k_target`, applying `#71`'s `sfInd_kTargetSpec_sound`, and re-entering
     via `lkIndPre40_enter_init_k_target`!
   - **Stage 13 (`sfIndStage13_cleanCommit_compiled`)**: wired directly in
     `sfIndCoreEntryFaithful_compiled` via `lkIndPre40_unwrap_update_clean_block` /
     `lkIndPre40_enter_update_clean_block` into `Γext "lk_env_update_clean_induct_block"`!
   - **`sfIndCoreEntryFaithful_compiled`**: unwraps/re-enters `lkIndStateNewSpec (lkIndPreK 13)`
     and `lkIndStateDestroySpec` (`lkIndStateDestroySpec_owned_ok`), wiring Stage 1 via
     `sfIndStage1_dupLParams_compiled`, Stage 13 via `sfIndStage13_cleanCommit_compiled`, and
     Stages 2–12 directly through `lkIndPre40_unwrap_*` / `lkIndPre40_enter_*` from
     `SfIndCoreStagesInner7.state_new_body`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2 (lkLevelNormalizesToZeroSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (lkCps lkCps_mono SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (lkAddDeclTcOpsMem)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase (InBound7)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreEntry7Stages leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty5" => ([i64, i64, i64, i64, i64] : List Ty)
local notation "ty6" => ([i64, i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)

/-! ## Private Region Merge & Teardown Helpers -/

private theorem cell64_to_reg8_s {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) :
    region a 8 m :=
  cell_to_region (b := 8) h

private theorem cell32_to_reg4_s {a : BitVec 64} {v : BitVec 32} {m : Mem 64}
    (h : cell (t := i32) a v m) : region a 4 m :=
  cell_to_region (b := 4) h

private theorem reg_merge_s {a : BitVec 64} {n1 n2 n : Nat} (hsum : n1 + n2 = n)
    (hfit : n ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) : region a n m := by
  have h := region_merge_eq (a := a) (n1 := n1) (n2 := n2) (n := n) hsum hfit
  rw [← h]; exact hm

private theorem reg_step64_s {a v : BitVec 64} {n : Nat} (hfit : n + 8 ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region a n ⋆ cell64 (a + BitVec.ofNat 64 n) v) m) : region a (n + 8) m :=
  reg_merge_s rfl hfit (sep_mono_r (fun _ => cell64_to_reg8_s) hm)

private theorem reg_step32_s {a : BitVec 64} {v : BitVec 32} {n : Nat} (hfit : n + 4 ≤ 2 ^ 64)
    {m : Mem 64} (hm : (region a n ⋆ cell (t := i32) (a + BitVec.ofNat 64 n) v) m) :
    region a (n + 4) m :=
  reg_merge_s rfl hfit (sep_mono_r (fun _ => cell32_to_reg4_s) hm)

private theorem reg_step16_s {a : BitVec 64} {n : Nat} (hfit : n + 16 ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region a n ⋆ region (a + BitVec.ofNat 64 n) 16) m) : region a (n + 16) m :=
  reg_merge_s rfl hfit hm

private theorem reg_step24_s {a : BitVec 64} {n : Nat} (hfit : n + 24 ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region a n ⋆ region (a + BitVec.ofNat 64 n) 24) m) : region a (n + 24) m :=
  reg_merge_s rfl hfit hm

private theorem lkNameGenMem_to_reg16_s {p pfx idx : BitVec 64} {m : Mem 64}
    (h : lkNameGenMem p pfx idx m) : region p 16 m := by
  dsimp only [lkNameGenMem] at h
  exact reg_step64_s (n := 8) (by decide)
    (sep_mono (P' := region p 8) (fun _ => cell64_to_reg8_s) h)

private theorem lkLocalCtxMem_to_reg24_s {p hd ni pl : BitVec 64} {m : Mem 64}
    (h : lkLocalCtxMem p hd ni pl m) : region p 24 m := by
  dsimp only [lkLocalCtxMem] at h
  have h1 : ((cell64 p hd ⋆ cell64 (p + 8#64) ni) ⋆ cell64 (p + 16#64) pl) m := by fperm h
  exact reg_step64_s (n := 16) (by decide) (sep_mono (P' := region p 16) (fun _ h12 =>
    reg_step64_s (n := 8) (by decide)
      (sep_mono (P' := region p 8) (fun _ => cell64_to_reg8_s) h12)) h1)

private theorem lkIndObjVecMem_to_reg24_s {p d sz cap : BitVec 64} {m : Mem 64}
    (h : lkIndObjVecMem p d sz cap m) : region p 24 m := by
  dsimp only [lkIndObjVecMem] at h
  have h1 : ((cell64 p d ⋆ cell64 (p + 8#64) sz) ⋆ cell64 (p + 16#64) cap) m := by fperm h
  exact reg_step64_s (n := 16) (by decide) (sep_mono (P' := region p 16) (fun _ h12 =>
    reg_step64_s (n := 8) (by decide)
      (sep_mono (P' := region p 8) (fun _ => cell64_to_reg8_s) h12)) h1)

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
    · exact Or.inr (Or.inr ⟨eo, stp, PH, h1, h2, h3, fun H' m' hp hm' => hi _ _ (hk H' m' hp hm')⟩)
  · right; dsimp only [lkDecNonFreeSpec] at hNf ⊢
    by_cases h0 : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left h0] at hNf ⊢; exact hi _ _ hNf
    · rw [ite_eq_right h0] at hNf ⊢
      rcases hNf with ⟨hdr, R, hnf, hm, hk⟩
      exact ⟨hdr, R, hnf, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

private theorem lkIndObjVecDestroySpec_mono_s : SpecMono lkIndObjVecDestroySpec := by
  have hDecCh : ∀ rt K xs m (Q1 Q2 : Mem 64 → Prop),
      lkIndDecListKeep rt K xs m Q1 → (∀ m', Q1 m' → Q2 m') →
      lkIndDecListKeep rt K xs m Q2 := by
    intro rt K xs; induction xs with
    | nil => intro m Q1 Q2 ⟨hk, hq⟩ himp; exact ⟨hk, himp _ hq⟩
    | cons x rest ih =>
      intro m Q1 Q2 ⟨hk, hs⟩ himp
      exact ⟨hk, lkCps_mono lkDecCoreSpec_mono_s hs fun _ m1 h1 => ih m1 Q1 Q2 h1 himp⟩
  rintro ⟨rt, v, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIndObjVecDestroySpec] at h ⊢
  by_cases hv : v = 0#64; · rw [ite_eq_left hv] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hv] at h ⊢; rcases h with ⟨data, sz, cap, hbr⟩; refine ⟨data, sz, cap, ?_⟩
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hbr ⊢; rcases hbr with ⟨R, hm, hk⟩
    exact ⟨R, hm, fun m1 hm1 => himp _ _ (hk m1 hm1)⟩
  · rw [ite_eq_right hd] at hbr ⊢; rcases hbr with ⟨xs, ac, h1, h2, h3, hch⟩
    refine ⟨xs, ac, h1, h2, h3, hDecCh _ _ _ _ _ _ hch fun m1 ⟨regs, live, R1, hl, hm1, hk⟩ =>
      ⟨regs, live, R1, hl, hm1, fun r' m2 hg hm2 => himp _ _ (hk r' m2 hg hm2)⟩⟩

private theorem lkLctxDestroySpec_mono_s : SpecMono lkLctxDestroySpec := by
  rintro ⟨rt, lctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨h, n, p, R, hm, hk⟩ himp
  exact ⟨h, n, p, R, hm,
    fun m1 hm1 => lkDecCoreSpec_mono_s _ _ _ _ _ _ (hk m1 hm1) fun _ _ => himp _ _⟩

private theorem lkNgenDestroySpec_mono_s : SpecMono lkNgenDestroySpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pfx, idx, R, hm, hk⟩ himp
  exact ⟨pfx, idx, R, hm,
    fun m1 hm1 => lkDecCoreSpec_mono_s _ _ _ _ _ _ (hk m1 hm1) fun _ _ => himp _ _⟩

private theorem c0MheapFreeSpec_mono_s : SpecMono c0MheapFreeSpec := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hbr⟩ hi
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => hi _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨cap, hlv, hm, hk⟩
    exact ⟨cap, hlv, hm, fun regs' m' hg hm' => hi _ _ (hk regs' m' hg hm')⟩

private theorem lkNgenDestroySpec_scalar_pres_s {rt ng idx : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hMem : (lkNameGenMem ng 1#64 idx ⋆ P) m)
    (hDest : lkNgenDestroySpec (rt, ng, ()) m Q (fun _ _ _ _ => False)) :
    lkNgenDestroySpec (rt, ng, ()) m
      (fun () m' => Q () m' ∧ (lkNameGenMem ng 1#64 0#64 ⋆ P) m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkNgenDestroySpec] at hDest ⊢
  rcases hDest with ⟨pfx0, idx0, R0, hm0, hk0⟩
  have hPfx : pfx0 = 1#64 := sfCell64_agree
    (by unfold lkNameGenMem at hm0; fperm hm0) (by unfold lkNameGenMem at hMem; fperm hMem)
  have hIdx : idx0 = idx := sfCell64_agree
    (by unfold lkNameGenMem at hm0; fperm hm0) (by unfold lkNameGenMem at hMem; fperm hMem)
  subst pfx0; subst idx0
  have hfd : HasFixedDom (lkNameGenMem ng 1#64 idx)
      (fun k => (∃ i < 8, k = ng + BitVec.ofNat 64 i) ∨
        (∃ i < 8, k = ng + 8#64 + BitVec.ofNat 64 i)) :=
    hasFixedDom_sep (hasFixedDom_cell64 ng 1#64) (hasFixedDom_cell64 (ng + 8#64) idx)
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hMem
  obtain ⟨mR0, hmR0, hR0m⟩ := sep_tighten_r hm0
  have hmEq : mP = mR0 := sep_fixedDom_cancel hfd hfd hmP hmR0
  refine ⟨1#64, idx, Eq mP, hmP, fun m1 hm1 => ?_⟩
  have hDec := lkDecCoreSpec_scalar_pres (Or.inr rfl)
    (sep_mono_r (fun _ h => h ▸ hPmP) hm1)
    (hk0 m1 (sep_mono_r (fun _ h => h ▸ (hmEq ▸ hR0m)) hm1))
  exact lkDecCoreSpec_mono_s _ _ _ _ _ _ hDec fun _ m' ⟨hq, hp, _⟩ => ⟨hq, hp⟩

private theorem lkIndFreeOptPtr_null_pres {rt addr : BitVec 64} {P K : Mem 64 → Prop} {m : Mem 64}
    (hZero : ∃ R, (cell64 addr 0#64 ⋆ R) m) (hP : P m)
    (hOpt : lkIndFreeOptPtr rt addr K m) :
    lkIndFreeOptPtr rt addr (fun m' => K m' ∧ P m') m := by
  rcases hOpt with ⟨p0, R0, hm0, hbr⟩
  rcases hZero with ⟨Rz, hmZ⟩
  have hp0 : p0 = 0#64 := sfCell64_agree hm0 hmZ
  subst p0; rw [ite_eq_left rfl] at hbr
  refine ⟨0#64, R0, hm0, ?_⟩; rw [ite_eq_left rfl]; exact ⟨hbr, hP⟩

public section

/-! ## 1. Exact `288`-Byte `LkIndState` Spatial Layout & Region Conversion -/

/-- First `168` bytes of `LkIndState` (`st + 0..167`). -/
@[expose] def lkIndStateHdr168Mem (st rt pool env ops ngPfx ngIdx lcHead lcNum : BitVec 64)
    (lps np : BitVec 64) (isU saf : BitVec 32) (nnested mLvls mRes : BitVec 64)
    (isNotZ kTgt : BitVec 32) (mElim mLvl nindPtr recPtr recLen : BitVec 64) : Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆ cell64 (st + 24#64) ops ⋆
  lkNameGenMem (st + 32#64) ngPfx ngIdx ⋆ lkLocalCtxMem (st + 48#64) lcHead lcNum pool ⋆
  cell64 (st + 72#64) lps ⋆ cell64 (st + 80#64) np ⋆
  cell (t := i32) (st + 88#64) isU ⋆ cell (t := i32) (st + 92#64) saf ⋆
  cell64 (st + 96#64) nnested ⋆ cell64 (st + 104#64) mLvls ⋆ cell64 (st + 112#64) mRes ⋆
  cell (t := i32) (st + 120#64) isNotZ ⋆ cell (t := i32) (st + 124#64) kTgt ⋆
  cell64 (st + 128#64) mElim ⋆ cell64 (st + 136#64) mLvl ⋆ cell64 (st + 144#64) nindPtr ⋆
  cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen

/-- Trailing `120` bytes of `LkIndState` (`st + 168..287`): the `4` `LkIndObjVec` headers plus
`isImpred`, `hasLE`, `projPtr`, `etaPtr`. -/
@[expose] def lkIndStateTail120Mem (st : BitVec 64)
    (v168 v192 v216 v240 : BitVec 64 × BitVec 64 × BitVec 64)
    (isImpred hasLE : BitVec 32) (projPtr etaPtr : BitVec 64) : Mem 64 → Prop :=
  lkIndObjVecMem (st + 168#64) v168.1 v168.2.1 v168.2.2 ⋆
  lkIndObjVecMem (st + 192#64) v192.1 v192.2.1 v192.2.2 ⋆
  lkIndObjVecMem (st + 216#64) v216.1 v216.2.1 v216.2.2 ⋆
  lkIndObjVecMem (st + 240#64) v240.1 v240.2.1 v240.2.2 ⋆
  cell (t := i32) (st + 264#64) isImpred ⋆ cell (t := i32) (st + 268#64) hasLE ⋆
  cell64 (st + 272#64) projPtr ⋆ cell64 (st + 280#64) etaPtr

/-- Exact `288`-byte spatial footprint of `LkIndState` (`Inductive.lean`):
`lkIndStateHdr168Mem ⋆ lkIndStateTail120Mem`. -/
@[expose] def lkIndState288Mem (st rt pool env ops ngPfx ngIdx lcHead lcNum : BitVec 64)
    (lps np : BitVec 64) (isU saf : BitVec 32) (nnested mLvls mRes : BitVec 64)
    (isNotZ kTgt : BitVec 32) (mElim mLvl nindPtr recPtr recLen : BitVec 64)
    (v168 v192 v216 v240 : BitVec 64 × BitVec 64 × BitVec 64)
    (isImpred hasLE : BitVec 32) (projPtr etaPtr : BitVec 64) : Mem 64 → Prop :=
  lkIndStateHdr168Mem st rt pool env ops ngPfx ngIdx lcHead lcNum lps np isU saf nnested mLvls
    mRes isNotZ kTgt mElim mLvl nindPtr recPtr recLen ⋆
  lkIndStateTail120Mem st v168 v192 v216 v240 isImpred hasLE projPtr etaPtr

private theorem sfIndHdr168_to_region
    {st rt pool env ops ngPfx ngIdx lcHead lcNum lps np : BitVec 64}
    {isU saf : BitVec 32} {nnested mLvls mRes : BitVec 64} {isNotZ kTgt : BitVec 32}
    {mElim mLvl nindPtr recPtr recLen : BitVec 64} {m : Mem 64}
    (h : lkIndStateHdr168Mem st rt pool env ops ngPfx ngIdx lcHead lcNum lps np isU saf nnested
      mLvls mRes isNotZ kTgt mElim mLvl nindPtr recPtr recLen m) : region st 168 m := by
  dsimp only [lkIndStateHdr168Mem] at h
  exact reg_step64_s (n := 160) (by decide) (sep_mono (P' := region st 160) (fun _ =>
    reg_step64_s (n := 152) (by decide) ∘ sep_mono (P' := region st 152) (fun _ =>
      reg_step64_s (n := 144) (by decide) ∘ sep_mono (P' := region st 144) (fun _ =>
        reg_step64_s (n := 136) (by decide) ∘ sep_mono (P' := region st 136) (fun _ =>
          reg_step64_s (n := 128) (by decide) ∘ sep_mono (P' := region st 128) (fun _ =>
            reg_step32_s (n := 124) (by decide) ∘ sep_mono (P' := region st 124) (fun _ =>
              reg_step32_s (n := 120) (by decide) ∘ sep_mono (P' := region st 120) (fun _ =>
                reg_step64_s (n := 112) (by decide) ∘ sep_mono (P' := region st 112) (fun _ =>
                  reg_step64_s (n := 104) (by decide) ∘ sep_mono (P' := region st 104) (fun _ =>
                    reg_step64_s (n := 96) (by decide) ∘ sep_mono (P' := region st 96) (fun _ =>
                      reg_step32_s (n := 92) (by decide) ∘ sep_mono (P' := region st 92) (fun _ =>
                        reg_step32_s (n := 88) (by decide) ∘ sep_mono (P' := region st 88) (fun _ =>
                          reg_step64_s (n := 80) (by decide) ∘
                          sep_mono (P' := region st 80) (fun _ =>
                            reg_step64_s (n := 72) (by decide) ∘
                            sep_mono (P' := region st 72) (fun _ =>
                              reg_step24_s (n := 48) (by decide) ∘
                              sep_mono_r (fun _ => lkLocalCtxMem_to_reg24_s) ∘
                              sep_mono (P' := region st 48) (fun _ =>
                                reg_step16_s (n := 32) (by decide) ∘
                                sep_mono_r (fun _ => lkNameGenMem_to_reg16_s) ∘
                                sep_mono (P' := region st 32) (fun _ =>
                                  reg_step64_s (n := 24) (by decide) ∘
                                  sep_mono (P' := region st 24) (fun _ =>
                                    reg_step64_s (n := 16) (by decide) ∘
                                    sep_mono (P' := region st 16) (fun _ =>
                                      reg_step64_s (n := 8) (by decide) ∘
                                      sep_mono (P' := region st 8)
                                        (fun _ => cell64_to_reg8_s))))))))))))))))))) h)

private theorem sfIndTail120_to_region {st : BitVec 64}
    {v168 v192 v216 v240 : BitVec 64 × BitVec 64 × BitVec 64}
    {isImpred hasLE : BitVec 32} {projPtr etaPtr : BitVec 64} {m : Mem 64}
    (h : lkIndStateTail120Mem st v168 v192 v216 v240 isImpred hasLE projPtr etaPtr m) :
    region (st + 168#64) 120 m := by
  dsimp only [lkIndStateTail120Mem] at h
  have sV : ∀ {n : Nat} {a b c : BitVec 64} {mx : Mem 64}, n + 24 ≤ 2 ^ 64 →
      (region (st + 168#64) n ⋆ lkIndObjVecMem (st + BitVec.ofNat 64 (168 + n)) a b c) mx →
      region (st + 168#64) (n + 24) mx := by
    intro n a b c mx hf hm
    have hadd : st + BitVec.ofNat 64 (168 + n) = (st + 168#64) + BitVec.ofNat 64 n := by bv_omega
    rw [hadd] at hm
    exact reg_step24_s hf (sep_mono_r (fun _ => lkIndObjVecMem_to_reg24_s) hm)
  have s32 : ∀ {n : Nat} {v : BitVec 32} {mx : Mem 64}, n + 4 ≤ 2 ^ 64 →
      (region (st + 168#64) n ⋆ cell (t := i32) (st + BitVec.ofNat 64 (168 + n)) v) mx →
      region (st + 168#64) (n + 4) mx := by
    intro n v mx hf hm
    have hadd : st + BitVec.ofNat 64 (168 + n) = (st + 168#64) + BitVec.ofNat 64 n := by bv_omega
    rw [hadd] at hm
    exact reg_step32_s hf hm
  have s64 : ∀ {n : Nat} {v : BitVec 64} {mx : Mem 64}, n + 8 ≤ 2 ^ 64 →
      (region (st + 168#64) n ⋆ cell64 (st + BitVec.ofNat 64 (168 + n)) v) mx →
      region (st + 168#64) (n + 8) mx := by
    intro n v mx hf hm
    have hadd : st + BitVec.ofNat 64 (168 + n) = (st + 168#64) + BitVec.ofNat 64 n := by bv_omega
    rw [hadd] at hm
    exact reg_step64_s hf hm
  exact s64 (n := 112) (by decide) (sep_mono (P' := region (st + 168#64) 112) (fun _ =>
    s64 (n := 104) (by decide) ∘ sep_mono (P' := region (st + 168#64) 104) (fun _ =>
      s32 (n := 100) (by decide) ∘ sep_mono (P' := region (st + 168#64) 100) (fun _ =>
        s32 (n := 96) (by decide) ∘ sep_mono (P' := region (st + 168#64) 96) (fun _ =>
          sV (n := 72) (by decide) ∘ sep_mono (P' := region (st + 168#64) 72) (fun _ =>
            sV (n := 48) (by decide) ∘ sep_mono (P' := region (st + 168#64) 48) (fun _ =>
              sV (n := 24) (by decide) ∘ sep_mono (P' := region (st + 168#64) 24)
                (fun _ => lkIndObjVecMem_to_reg24_s))))))) h)

/-- Exact `288`-byte merge converting `lkIndState288Mem` back into `region st 288` for
`c0MheapFreeSpec (rt, self, ())` at the end of `lk_ind_state_destroy`. -/
theorem sfIndState288_to_region {st rt pool env ops ngPfx ngIdx lcHead lcNum lps np : BitVec 64}
    {isU saf : BitVec 32} {nnested mLvls mRes : BitVec 64} {isNotZ kTgt : BitVec 32}
    {mElim mLvl nindPtr recPtr recLen : BitVec 64}
    {v168 v192 v216 v240 : BitVec 64 × BitVec 64 × BitVec 64}
    {isImpred hasLE : BitVec 32} {projPtr etaPtr : BitVec 64} {m : Mem 64}
    (h : lkIndState288Mem st rt pool env ops ngPfx ngIdx lcHead lcNum lps np isU saf nnested mLvls
      mRes isNotZ kTgt mElim mLvl nindPtr recPtr recLen v168 v192 v216 v240 isImpred hasLE projPtr
      etaPtr m) : region st 288 m :=
  reg_merge_s (n1 := 168) (n2 := 120) (n := 288) rfl (by decide)
    (sep_mono (fun _ => sfIndHdr168_to_region) (sep_mono_r (fun _ => sfIndTail120_to_region) h))

/-! ## 2. Concrete `SfIndStateOwned` Token & Direct Compiled `lk_ind_state_destroy` Teardown -/

/-- Concrete ownership token for a live `288`-byte `LkIndState` at `self` over
`sfOpsLkHeapDenFramedH` (`den`) and `CorePres`: guarantees that all teardown stages of real
compiled `lkIndStateDestroySpec (self, 0#32, ())` preserve `den.denEnv · envPtr lkenv' ∧
CorePres stWrap decl' ·` for ANY `(stWrap, decl', lkenv')`! -/
@[expose] def SfIndStateOwned (den : Env.InductiveCicBridge.LkHeapDen)
    (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop) (rt envPtr self : BitVec 64)
    (m : Mem 64) : Prop :=
  self ≠ 0#64 ∧
  (∃ R0, (cell64 self rt ⋆ R0) m) ∧
  ∀ (stWrap decl' : BitVec 64) (lkenv' : LkEnv),
    den.denEnv m envPtr lkenv' → CorePres stWrap decl' m →
    ∀ Q : Post [],
      lkIndStateAfterRollback rt self Q m →
      lkIndStateAfterRollback rt self
        (fun () m' => Q () m' ∧ den.denEnv m' envPtr lkenv' ∧ CorePres stWrap decl' m') m

/-- Concrete `288`-byte clean-struct constructor for `SfIndStateOwned`: when `recPtr = 0#64`,
optional pointers (`nindPtr`/`projPtr`/`etaPtr`) are `0#64`, all `4` objvecs are empty
(`data = 0#64`), `mLvls`/`mRes`/`mElim`/`lcHead`/`ngPfx` are scalars (`1#64`), and `self` sits
in a disjoint `288`-byte `c0_mheap_malloc` scratch block beside `LkLiveHeapExtCore rt H ⋆ Rest`,
real compiled `lkIndStateDestroySpec (self, 0#32, ())` merges all `288` bytes via
`sfIndState288_to_region` and frees `self` via `sfLiveExtCore_free_scratch`! -/
theorem sfIndStateOwned_of_clean288 {rt pool envPtr opsPtr self : BitVec 64}
    {den : Env.InductiveCicBridge.LkHeapDen}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrameH : LkHeapMap → Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {KeepExtra : LkHeapMap → Mem 64 → Prop}
    {ngIdx lcNum lps np nnested mLvls mRes mElim mLvl recLen : BitVec 64}
    {isU saf isNotZ kTgt isImpred hasLE : BitVec 32}
    {v168 v192 v216 v240 : BitVec 64 × BitVec 64} {m : Mem 64}
    (hselfNe : self ≠ 0#64)
    (hv168 : self + 168#64 ≠ 0#64) (hv192 : self + 192#64 ≠ 0#64)
    (hv216 : self + 216#64 ≠ 0#64) (hv240 : self + 240#64 ≠ 0#64)
    (hLvSc : mLvls = 0#64 ∨ isTaggedScalar mLvls = true)
    (hResSc : mRes = 0#64 ∨ isTaggedScalar mRes = true)
    (hElimSc : mElim = 0#64 ∨ isTaggedScalar mElim = true)
    (hNeKept : ∀ bp ∈ kept, bp.2 ≠ self)
    (hDenEq : den.denEnv = sfOpsDenEnvFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
      ExtFrameH (fun H mx => KeepExtra H mx ∧ SfScratchOwned (sfScratchOwn rt) kept mx))
    (hKeepPres : ∀ H m1 m2, KeepExtra H m1 →
      (∃ R1, (LkLiveHeapExtCore rt H ⋆ R1) m1) → (∃ R2, (LkLiveHeapExtCore rt H ⋆ R2) m2) →
      KeepExtra H m2)
    (hCpPres : ∀ stWrap decl' H m1 m2, CorePres stWrap decl' m1 →
      (∃ R1, (LkLiveHeapExtCore rt H ⋆ R1) m1) → (∃ R2, (LkLiveHeapExtCore rt H ⋆ R2) m2) →
      CorePres stWrap decl' m2)
    (hStruct : ∀ lkenv', den.denEnv m envPtr lkenv' →
      ∃ (H : LkHeapMap) (F : Mem 64 → Prop),
        LkHeapLeOn (HeapReach H0 Roots) H0 H ∧ KeepExtra H m ∧
        SfScratchOwned (sfScratchOwn rt) kept m ∧ sfScratchOwn rt 288#64 self m ∧
        (LkLiveHeapExtCore rt H ⋆
          lkIndState288Mem self rt pool envPtr opsPtr 1#64 ngIdx 1#64 lcNum lps np isU saf
            nnested mLvls mRes isNotZ kTgt mElim mLvl 0#64 0#64 recLen
            (0#64, v168) (0#64, v192) (0#64, v216) (0#64, v240) isImpred hasLE 0#64 0#64 ⋆
          sfScratchPad 288#64 self ⋆
          (fun mx => ∃ eb pd,
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
              (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv' ⋆ ExtFrameH H ⋆ F) mx)) m)
    (hCell0 : ∃ R0, (cell64 self rt ⋆ R0) m) :
    SfIndStateOwned den CorePres rt envPtr self m := by
  refine ⟨hselfNe, hCell0, fun stWrap decl' lkenv' hDen hCp Q hRb => ?_⟩
  obtain ⟨H, F, hLe, hKEx, hOwnK, hOwnSt, hMem0⟩ := hStruct lkenv' hDen
  let OpsEnv : Mem 64 → Prop := fun mx => ∃ eb pd,
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
      (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv' ⋆ ExtFrameH H ⋆ F) mx
  obtain ⟨mCore, mRest0, huC, hdC, hCoreM, hRest0⟩ := sep_iff.mp
    (by fperm hMem0 : (LkLiveHeapExtCore rt H ⋆
      (lkIndState288Mem self rt pool envPtr opsPtr 1#64 ngIdx 1#64 lcNum lps np isU saf
        nnested mLvls mRes isNotZ kTgt mElim mLvl 0#64 0#64 recLen
        (0#64, v168) (0#64, v192) (0#64, v216) (0#64, v240) isImpred hasLE 0#64 0#64 ⋆
        sfScratchPad 288#64 self ⋆ OpsEnv)) m)
  let BaseF : Mem 64 → Prop := Eq mCore ⋆ sfScratchPad 288#64 self ⋆ OpsEnv
  have hM0 : (lkIndState288Mem self rt pool envPtr opsPtr 1#64 ngIdx 1#64 lcNum lps np isU saf
      nnested mLvls mRes isNotZ kTgt mElim mLvl 0#64 0#64 recLen
      (0#64, v168) (0#64, v192) (0#64, v216) (0#64, v240) isImpred hasLE 0#64 0#64 ⋆ BaseF) m := by
    have t := sep_iff.mpr ⟨mCore, mRest0, huC, hdC, rfl, hRest0⟩; fperm t
  dsimp only [lkIndStateAfterRollback] at hRb ⊢
  rcases hRb with ⟨recP, recL, R1, hmR1, hAfterRec⟩
  have hRecP0 : recP = 0#64 := sfCell64_agree (by fperm hmR1) (by
    unfold lkIndState288Mem lkIndStateHdr168Mem at hM0; fperm hM0)
  subst recP; rw [ite_eq_left rfl] at hAfterRec
  refine ⟨0#64, recL, R1, hmR1, ?_⟩; rw [ite_eq_left rfl]
  -- 3× optional pointer frees (`self+280`, `self+272`, `self+144`), all `0#64`!
  dsimp only [lkIndStateAfterRecInfos] at hAfterRec ⊢
  refine lkIndFreeOptPtr_null_pres
    ⟨_, by unfold lkIndState288Mem lkIndStateTail120Mem at hM0; fperm hM0⟩ hM0 hAfterRec |>
    fun hA => ?_
  rcases hA with ⟨p80, R80, hm80, hbr80⟩
  have hp80 : p80 = 0#64 := sfCell64_agree hm80
    (by unfold lkIndState288Mem lkIndStateTail120Mem at hM0; fperm hM0)
  subst p80; rw [ite_eq_left rfl] at hbr80
  refine ⟨0#64, R80, hm80, ?_⟩; rw [ite_eq_left rfl]
  rcases hbr80 with ⟨hOpt72, hM0'⟩
  rcases hOpt72 with ⟨p72, R72, hm72, hbr72⟩
  have hp72 : p72 = 0#64 := sfCell64_agree hm72
    (by unfold lkIndState288Mem lkIndStateTail120Mem at hM0'; fperm hM0')
  subst p72; rw [ite_eq_left rfl] at hbr72
  refine ⟨0#64, R72, hm72, ?_⟩; rw [ite_eq_left rfl]
  rcases hbr72 with ⟨p44, R44, hm44, hbr44⟩
  have hp44 : p44 = 0#64 := sfCell64_agree hm44
    (by unfold lkIndState288Mem lkIndStateHdr168Mem at hM0'; fperm hM0')
  subst p44; rw [ite_eq_left rfl] at hbr44
  refine ⟨0#64, R44, hm44, ?_⟩; rw [ite_eq_left rfl]
  -- 4× empty `LkIndObjVec` destroys (`self+240, 216, 192, 168`)!
  let Hdr0 : Mem 64 → Prop :=
    lkIndStateHdr168Mem self rt pool envPtr opsPtr 1#64 ngIdx 1#64 lcNum lps np isU saf nnested
      mLvls mRes isNotZ kTgt mElim mLvl 0#64 0#64 recLen
  let TailEnd : Mem 64 → Prop :=
    cell (t := i32) (self + 264#64) isImpred ⋆ cell (t := i32) (self + 268#64) hasLE ⋆
    cell64 (self + 272#64) 0#64 ⋆ cell64 (self + 280#64) 0#64
  let HeadF : Mem 64 → Prop := Hdr0 ⋆ TailEnd ⋆ BaseF
  let V (off : BitVec 64) (p : BitVec 64 × BitVec 64) : Mem 64 → Prop :=
    lkIndObjVecMem (self + off) 0#64 p.1 p.2
  let Z (off : BitVec 64) : Mem 64 → Prop := lkIndObjVecMem (self + off) 0#64 0#64 0#64
  have hS0 : (V 240#64 v240 ⋆ (V 216#64 v216 ⋆ V 192#64 v192 ⋆ V 168#64 v168 ⋆ HeadF)) m := by
    dsimp only [V, HeadF, Hdr0, TailEnd]
    unfold lkIndState288Mem lkIndStateTail120Mem at hM0'; fperm hM0'
  dsimp only [lkIndStateAfterNind] at hbr44 ⊢
  refine lkCps_mono lkIndObjVecDestroySpec_mono_s
    (lkIndObjVecDestroySpec_empty_pres hv240 hS0 hbr44) fun () m1 ⟨hRb1, hM1⟩ => ?_
  have hS1 : (V 216#64 v216 ⋆ (Z 240#64 ⋆ V 192#64 v192 ⋆ V 168#64 v168 ⋆ HeadF)) m1 := by fperm hM1
  refine lkCps_mono lkIndObjVecDestroySpec_mono_s
    (lkIndObjVecDestroySpec_empty_pres hv216 hS1 hRb1) fun () m2 ⟨hRb2, hM2⟩ => ?_
  have hS2 : (V 192#64 v192 ⋆ (Z 240#64 ⋆ Z 216#64 ⋆ V 168#64 v168 ⋆ HeadF)) m2 := by fperm hM2
  refine lkCps_mono lkIndObjVecDestroySpec_mono_s
    (lkIndObjVecDestroySpec_empty_pres hv192 hS2 hRb2) fun () m3 ⟨hRb3, hM3⟩ => ?_
  have hS3 : (V 168#64 v168 ⋆ (Z 240#64 ⋆ Z 216#64 ⋆ Z 192#64 ⋆ HeadF)) m3 := by fperm hM3
  refine lkCps_mono lkIndObjVecDestroySpec_mono_s
    (lkIndObjVecDestroySpec_empty_pres hv168 hS3 hRb3) fun () m4 ⟨hRb4, hM4⟩ => ?_
  let TailZ : Mem 64 → Prop := lkIndStateTail120Mem self (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
    (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) isImpred hasLE 0#64 0#64
  have hM4T : (Hdr0 ⋆ TailZ ⋆ BaseF) m4 := by
    dsimp only [TailZ, lkIndStateTail120Mem, HeadF, TailEnd, Z] at hM4 ⊢; fperm hM4
  -- 3× scalar `lkDecCoreSpec` (`mLvls`, `mRes`, `mElim`)!
  rcases hRb4 with ⟨lv0, Rlv, hmLv, hDecLv⟩
  have hLvEq : lv0 = mLvls := sfCell64_agree hmLv
    (by dsimp only [Hdr0, lkIndStateHdr168Mem] at hM4T; fperm hM4T)
  subst lv0
  refine ⟨mLvls, Rlv, hmLv, lkCps_mono lkDecCoreSpec_mono_s
    (lkDecCoreSpec_scalar_pres hLvSc hM4T hDecLv) fun _ m5 ⟨hRb5, hM5, _⟩ => ?_⟩
  rcases hRb5 with ⟨rs0, Rrs, hmRs, hDecRs⟩
  have hRsEq : rs0 = mRes := sfCell64_agree hmRs
    (by dsimp only [Hdr0, lkIndStateHdr168Mem] at hM5; fperm hM5)
  subst rs0
  refine ⟨mRes, Rrs, hmRs, lkCps_mono lkDecCoreSpec_mono_s
    (lkDecCoreSpec_scalar_pres hResSc hM5 hDecRs) fun _ m6 ⟨hRb6, hM6, _⟩ => ?_⟩
  rcases hRb6 with ⟨el0, Rel, hmEl, hDecEl⟩
  have hElEq : el0 = mElim := sfCell64_agree hmEl
    (by dsimp only [Hdr0, lkIndStateHdr168Mem] at hM6; fperm hM6)
  subst el0
  refine ⟨mElim, Rel, hmEl, lkCps_mono lkDecCoreSpec_mono_s
    (lkDecCoreSpec_scalar_pres hElimSc hM6 hDecEl) fun _ m7 ⟨hRb7, hM7, _⟩ => ?_⟩
  -- `lkLctxDestroySpec` (`self+48`) and `lkNgenDestroySpec` (`self+32`)!
  let PreNg : Mem 64 → Prop :=
    cell64 self rt ⋆ cell64 (self + 8#64) pool ⋆ cell64 (self + 16#64) envPtr ⋆
    cell64 (self + 24#64) opsPtr
  let PostLc : Mem 64 → Prop :=
    cell64 (self + 72#64) lps ⋆ cell64 (self + 80#64) np ⋆
    cell (t := i32) (self + 88#64) isU ⋆ cell (t := i32) (self + 92#64) saf ⋆
    cell64 (self + 96#64) nnested ⋆ cell64 (self + 104#64) mLvls ⋆ cell64 (self + 112#64) mRes ⋆
    cell (t := i32) (self + 120#64) isNotZ ⋆ cell (t := i32) (self + 124#64) kTgt ⋆
    cell64 (self + 128#64) mElim ⋆ cell64 (self + 136#64) mLvl ⋆ cell64 (self + 144#64) 0#64 ⋆
    cell64 (self + 152#64) 0#64 ⋆ cell64 (self + 160#64) recLen
  have hS7 : (lkLocalCtxMem (self + 48#64) 1#64 lcNum pool ⋆
      (lkNameGenMem (self + 32#64) 1#64 ngIdx ⋆ PreNg ⋆ PostLc ⋆ TailZ ⋆ BaseF)) m7 := by
    dsimp only [Hdr0, lkIndStateHdr168Mem, PreNg, PostLc] at hM7 ⊢; fperm hM7
  refine lkCps_mono lkLctxDestroySpec_mono_s
    (lkLctxDestroySpec_empty_pres hS7 hRb7) fun () m8 ⟨hRb8, hM8⟩ => ?_
  have hS8 : (lkNameGenMem (self + 32#64) 1#64 ngIdx ⋆
      (lkLocalCtxMem (self + 48#64) 1#64 0#64 pool ⋆ PreNg ⋆ PostLc ⋆ TailZ ⋆ BaseF)) m8 := by
    fperm hM8
  refine lkCps_mono lkNgenDestroySpec_mono_s
    (lkNgenDestroySpec_scalar_pres_s hS8 hRb8) fun () m9 ⟨hRb9, hM9⟩ => ?_
  -- Merge all `288` bytes via `sfIndState288_to_region` and free `self`!
  have hM9Full : (lkIndState288Mem self rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lps np isU saf
      nnested mLvls mRes isNotZ kTgt mElim mLvl 0#64 0#64 recLen (0#64, 0#64, 0#64)
      (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) isImpred hasLE 0#64 0#64 ⋆
      BaseF) m9 := by
    have hHdr9 : (lkIndStateHdr168Mem self rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lps np isU saf
        nnested mLvls mRes isNotZ kTgt mElim mLvl 0#64 0#64 recLen ⋆ TailZ ⋆ BaseF) m9 := by
      dsimp only [lkIndStateHdr168Mem, PreNg, PostLc] at hM9 ⊢; fperm hM9
    dsimp only [lkIndState288Mem, TailZ] at hHdr9 ⊢; fperm hHdr9
  have hSt288 : (LkLiveHeapExtCore rt H ⋆ region self 288 ⋆
      sfScratchPad 288#64 self ⋆ OpsEnv) m9 := by
    have h2 : (region self 288 ⋆ BaseF) m9 := sep_mono (fun _ => sfIndState288_to_region) hM9Full
    have h3 : (Eq mCore ⋆ (region self 288 ⋆ sfScratchPad 288#64 self ⋆ OpsEnv)) m9 := by
      dsimp only [BaseF] at h2; fperm h2
    have h4 : (LkLiveHeapExtCore rt H ⋆ (region self 288 ⋆ sfScratchPad 288#64 self ⋆ OpsEnv)) m9 :=
      sep_mono (fun _ heq => heq ▸ hCoreM) h3
    fperm h4
  have hEqCore9 : (Eq mCore ⋆ (region self 288 ⋆ sfScratchPad 288#64 self ⋆ OpsEnv)) m9 := by
    have h2 : (region self 288 ⋆ BaseF) m9 := sep_mono (fun _ => sfIndState288_to_region) hM9Full
    dsimp only [BaseF] at h2; fperm h2
  have hEqCore0 : (Eq mCore ⋆ Eq mRest0) m := sep_iff.mpr ⟨mCore, mRest0, huC, hdC, rfl, rfl⟩
  have hOwnSt9 : sfScratchOwn rt 288#64 self m9 :=
    sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt 288#64 self) hCoreM hEqCore0 hEqCore9
      hOwnSt
  have hOwnK9 : SfScratchOwned (sfScratchOwn rt) kept m9 :=
    sfScratchOwned_extLocal
      (fun sz p => sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt sz p))
      kept hCoreM hEqCore0 hEqCore9 hOwnK
  refine lkCps_mono c0MheapFreeSpec_mono_s
    (sfLiveExtCore_free_scratch (sz := 288#64) (by decide) hselfNe hSt288 hOwnSt9 hOwnK9 hNeKept
      hRb9) fun () m10 ⟨hq10, hCore10, hOwnK10⟩ => ?_
  refine ⟨hq10, ?_, hCpPres stWrap decl' H m m10 hCp ⟨_, by fperm hMem0⟩ ⟨_, hCore10⟩⟩
  rw [hDenEq]
  obtain ⟨mC10, mO10, hu10, hd10, hC10, ⟨eb, pd, hO10⟩⟩ := sep_iff.mp hCore10
  have hEnv10 : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H envPtr lkenv' ⋆
      ExtFrameH H ⋆ F) m10 := by
    have hAll : ((LkLiveHeapExtCore rt H ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
        (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv') ⋆ (ExtFrameH H ⋆ F)) m10 := by
      have t := sep_iff.mpr ⟨mC10, mO10, hu10, hd10, hC10, hO10⟩; fperm t
    have hCoreS : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H envPtr lkenv' ⋆
        (ExtFrameH H ⋆ F)) m10 :=
      sep_mono (fun _ hc => ⟨eb, pd, hc⟩) hAll
    fperm hCoreS
  have hKEx10 : KeepExtra H m10 :=
    hKeepPres H m m10 hKEx ⟨_, by fperm hMem0⟩ ⟨_, hCore10⟩
  exact ⟨H, F, hLe, ⟨hKEx10, hOwnK10⟩, hEnv10⟩

/-- **Direct Compiled `lk_ind_state_destroy` Teardown (`lkIndStateDestroySpec_owned_ok`)**:
discharges `SfIndCoreEntryFaithful.state_destroy_ok` directly from `SfIndStateOwned`! -/
theorem lkIndStateDestroySpec_owned_ok {den : Env.InductiveCicBridge.LkHeapDen}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt envPtr stWrap decl' self : BitVec 64} {lkenv' : LkEnv} {m : Mem 64} {Q : Post []}
    (hInd : SfIndStateOwned den CorePres rt envPtr self m)
    (hDen : den.denEnv m envPtr lkenv') (hCp : CorePres stWrap decl' m)
    (hDest : lkIndStateDestroySpec (self, 0#32, ()) m Q (fun _ _ _ _ => False)) :
    lkIndStateDestroySpec (self, 0#32, ()) m
      (fun () m' => Q () m' ∧ den.denEnv m' envPtr lkenv' ∧ CorePres stWrap decl' m')
      (fun _ _ _ _ => False) := by
  rcases hInd with ⟨hselfNe, ⟨R0, hm0⟩, hRbOk⟩
  dsimp only [lkIndStateDestroySpec] at hDest ⊢
  rw [ite_eq_right hselfNe] at hDest ⊢
  rcases hDest with ⟨rt0, pool0, env0, ⟨R0', hm0'⟩, hRb⟩
  rw [ite_eq_left rfl] at hRb
  have hRtEq : rt0 = rt := sfCell64_agree hm0' hm0
  subst rt0
  refine ⟨rt, pool0, env0, ⟨R0, hm0⟩, ?_⟩
  rw [ite_eq_left rfl]
  exact hRbOk stWrap decl' lkenv' hDen hCp Q hRb

/-! ## 3. Direct Compiled Stages 1–13 Walkers & `SfIndCoreEntryFaithful InBound7` -/

/-- **Stage 1 Direct Compiled `lk_ind_check_dup_lparams` Walker**:
reuses `#71`'s `sfInd_stage1_dupLParams_walk` directly on `lkIndPreK 40 Γext Ψ ro` to transition
`StInv 0 → StInv 1` whenever `StInv 0` + `nms.Nodup` entails `StInv 1`! -/
theorem sfIndStage1_dupLParams_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {StInv : Fin 14 → Mem 64 → Prop} {pool indSt lpsP : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hSt0 : StInv 0 m) (hLps : ∃ R, (cell64 (indSt + 72#64) lpsP ⋆ R) m)
    (hUpgrade : StInv 0 m → (∃ R, (cell64 (indSt + 72#64) lpsP ⋆ R) m) →
      (∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
        LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
        lkNameListMemAt NatAt m nms lpsP ∧ nms.Nodup) →
      StInv 1 m)
    (hCall : Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
      "lk_ind_check_dup_lparams" ty2 [i32] (pool, lpsP, ()) Q m) :
    Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
      "lk_ind_check_dup_lparams" ty2 [i32] (pool, lpsP, ())
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → StInv 1 m')) m := by
  have hW := sfInd_stage1_dupLParams_walk hCall
  rcases hW with ⟨Q1, hc, hQ1⟩
  exact ⟨Q1, hc, fun ⟨rc, ⟨⟩⟩ m' hq1 => by
    obtain ⟨hq, h0⟩ := hQ1 (rc, ()) m' hq1
    refine ⟨hq, fun hrc => ?_⟩
    obtain ⟨hmEq, hnd⟩ := h0 hrc
    subst hmEq
    exact hUpgrade hSt0 hLps hnd⟩

/-- **Stage 4 Direct Compiled `lk_ind_init_k_target` Walker**:
unwraps `"lk_ind_init_k_target"` from `lkIndPreK 40`, runs `#71`'s `sfInd_kTargetSpec_sound`, and
re-enters via `lkIndPre40_enter_init_k_target`! -/
theorem sfIndStage4_initKTarget_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {StInv : Fin 14 → Mem 64 → Prop} {vd : VInductDecl} {indSt : BitVec 64} {m : Mem 64}
    {Q : Post [i32]}
    (hResLvl : ∀ (rt resLvl : BitVec 64) (m1 : Mem 64) (K : Post [i32]),
      lkLevelNormalizesToZeroSpec (rt, resLvl, ()) m1 K (fun _ _ _ _ => False) →
      lkLevelNormalizesToZeroSpec (rt, resLvl, ()) m1
        (fun (nz, ()) m2 => K (nz, ()) m2 ∧ (nz ≠ 2#32 → nz ≠ 0#32 → vd.level.IsZero))
        (fun _ _ _ _ => False))
    (hTypesLen : ∀ (indSz : BitVec 64) R, (cell64 (indSt + 176#64) indSz ⋆ R) m →
      indSz = 1#64 → ∃ it, vd.types = [it])
    (hCtorLen : ∀ (it : VInductType) (nparams ct0 : BitVec 64) (arity : Nat) (m5 : Mem 64),
      vd.types = [it] → (∃ R, (cell64 (indSt + 80#64) nparams ⋆ R) m5) →
      lkPiArityAt m5 arity ct0 → ¬ nparams.toNat < arity →
      ∃ c, it.ctors = [c] ∧ c.fields = [])
    (hPres : ∀ Q0, lkIndInitKTargetSpec (indSt, ()) m Q0 (fun _ _ _ _ => False) →
      lkIndInitKTargetSpec (indSt, ()) m
        (fun (rc, ()) m' => Q0 (rc, ()) m' ∧
          (rc = 0#32 →
            ((∃ R, (cell (t := i32) (indSt + 124#64) 0#32 ⋆ R) m') ∨ vd.IsKTarget) →
            StInv 4 m'))
        (fun _ _ _ _ => False))
    (hCall : Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
      "lk_ind_init_k_target" ty1 [i32] (indSt, ()) Q m) :
    Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
      "lk_ind_init_k_target" ty1 [i32] (indSt, ())
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → StInv 4 m')) m := by
  rcases hCall with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hSpec, hQ1⟩ := lkIndPre40_unwrap_init_k_target hc
  have hS1 := sfInd_kTargetSpec_sound hSpec hResLvl hTypesLen hCtorLen
  have hS2 := hPres _ hS1
  exact ⟨_, lkIndPre40_enter_init_k_target hS2,
    fun ⟨rc, ⟨⟩⟩ m' ⟨⟨hq1, hk⟩, hst4⟩ =>
      ⟨hQ0 _ _ (hQ1 _ _ hq1), fun h0 => hst4 h0 (hk h0)⟩⟩

/-- **Stage 13 Direct Compiled `lk_env_update_clean_induct_block` Walker**:
unwraps `"lk_env_update_clean_induct_block"` from `lkIndPreK 40` into `Γext`, applies `hClean`,
and re-enters via `lkIndPre40_enter_update_clean_block`! -/
theorem sfIndStage13_cleanCommit_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {StInv : Fin 14 → Mem 64 → Prop} {rt pool2 env2 addD addSz : BitVec 64} {m : Mem 64}
    {Q : Post [i32]}
    (hClean : ∀ Q1 : Post [i32],
      Γext "lk_env_update_clean_induct_block" ty5 [i32] (rt, pool2, env2, addD, addSz, ()) m Q1
        (fun _ _ _ _ => False) →
      Γext "lk_env_update_clean_induct_block" ty5 [i32] (rt, pool2, env2, addD, addSz, ()) m
        (fun r m' => Q1 r m' ∧ StInv 13 m') (fun _ _ _ _ => False))
    (hCall : Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
      "lk_env_update_clean_induct_block" ty5 [i32] (rt, pool2, env2, addD, addSz, ()) Q m) :
    Env.InductiveWp6.cCall (lkIndPreK 40 Γext Ψ ro)
      "lk_env_update_clean_induct_block" ty5 [i32] (rt, pool2, env2, addD, addSz, ())
      (fun r m' => Q r m' ∧ StInv 13 m') m := by
  rcases hCall with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hExt, hQ1⟩ := lkIndPre40_unwrap_update_clean_block hc
  exact ⟨_, lkIndPre40_enter_update_clean_block (hClean Q1 hExt),
    fun r m' ⟨hq1, h13⟩ => ⟨hQ0 r m' (hQ1 r m' hq1), h13⟩⟩

/-- Minimal non-vacuous compiled-stage inner contract for `SfIndCoreEntryFaithful InBound7`:
packages `lk_ind_state_new` (OOM `self = 0#64` requires NO proof!) initializing `StInv 0` plus
the per-stage C0 spec obligations on real compiled `lkIndPreK 40` specs (with Stage 1
`lk_ind_check_dup_lparams` discharged directly via `sfIndStage1_dupLParams_compiled`, Stage 13
unwrapped directly to `Γext "lk_env_update_clean_induct_block"`, and `lk_ind_state_destroy`
discharged unconditionally via `lkIndStateDestroySpec_owned_ok`!). -/
structure SfIndCoreStagesInner7 (budSub : VBudget)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  /-- `lk_ind_state_new` body (inside `lkIndPreK 13`) initializing `StInv 0` on non-null `self`. -/
  state_new_body :
    ∀ {stWrap decl' : BitVec 64} {m : Mem 64} {Q : Post ty1},
      den.denEnv m envPtr lkenv → DenIndDecl m decl' → CorePres stWrap decl' m →
      lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) m
        (fun (self, ()) m' => Q (self, ()) m' ∧
          (self ≠ 0#64 →
            ∃ (StInv : Fin 14 → Mem 64 → Prop),
              StInv 0 m' ∧
              -- Stage 0 pool/env pin
              (∀ {m0}, StInv 0 m0 →
                (∀ p R, (cell64 (self + 8#64) p ⋆ R) m0 → p = pool) ∧
                (∀ e R, (cell64 (self + 16#64) e ⋆ R) m0 → e = envPtr)) ∧
              -- Stage 1 (`lk_ind_check_dup_lparams` via `#71`'s `sfInd_stage1_dupLParams_walk`)
              (∀ {m0 lpsP}, StInv 0 m0 → (∃ R, (cell64 (self + 72#64) lpsP ⋆ R) m0) →
                (∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
                  LkNatPairCompat NatAt m0 ∧ LkNameMemDet NatAt m0 ∧
                  lkNameListMemAt NatAt m0 nms lpsP ∧ nms.Nodup) →
                StInv 1 m0) ∧
              -- Stages 2..12 directly on their unwrapped real compiled specs
              (∀ {m1 Q1}, StInv 1 m1 →
                lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, self, ()) m1 Q1
                  (fun _ _ _ _ => False) →
                lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro) (rt, self, ()) m1
                  (fun (ok, err, ()) m2 => Q1 (ok, err, ()) m2 ∧
                    (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 2 m2))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m2 Q2}, StInv 2 m2 →
                lkAddIndInitProjsEtaSpec
                  (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro)
                    "lean__add_inductive_fn__is_rec" ty2 [.bool, .bool, i32])
                  (rt, self, ()) m2 Q2 (fun _ _ _ _ => False) →
                lkAddIndInitProjsEtaSpec
                  (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro)
                    "lean__add_inductive_fn__is_rec" ty2 [.bool, .bool, i32])
                  (rt, self, ()) m2
                  (fun (ok, err, ()) m3 => Q2 (ok, err, ()) m3 ∧
                    (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 3 m3))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m3 Q3}, StInv 3 m3 →
                lkIndInitKTargetSpec (self, ()) m3 Q3 (fun _ _ _ _ => False) →
                lkIndInitKTargetSpec (self, ()) m3
                  (fun (rc, ()) m4 => Q3 (rc, ()) m4 ∧ (rc = 0#32 → StInv 4 m4))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m4 Q4}, StInv 4 m4 →
                lkIndCheckLargeElimSpec (self, ()) m4 Q4 (fun _ _ _ _ => False) →
                lkIndCheckLargeElimSpec (self, ()) m4
                  (fun (rc, ()) m5 => Q4 (rc, ()) m5 ∧ (rc = 0#32 → StInv 5 m5))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m5 Q5}, StInv 5 m5 →
                lkIndInitElimLevelSpec
                  (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
                  (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after"
                    ty3 ty1)
                  (self, ()) m5 Q5 (fun _ _ _ _ => False) →
                lkIndInitElimLevelSpec
                  (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_ind_mk_u_name" ty1 ty1)
                  (Env.InductiveWp5.cSpec (lkIndPreK 34 Γext Ψ ro) "lk_name_append_index_after"
                    ty3 ty1)
                  (self, ()) m5
                  (fun (rc, ()) m6 => Q5 (rc, ()) m6 ∧ (rc = 0#32 → StInv 6 m6))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m6 Q6}, StInv 6 m6 →
                lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m6 Q6
                  (fun _ _ _ _ => False) →
                lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro) (rt, self, ()) m6
                  (fun (ok, err, ()) m7 => Q6 (ok, err, ()) m7 ∧
                    (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 7 m7))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m7 Q7}, StInv 7 m7 →
                lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, self, ()) m7 Q7
                  (fun _ _ _ _ => False) →
                lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro) (rt, self, ()) m7
                  (fun (ok, err, ()) m8 => Q7 (ok, err, ()) m8 ∧
                    (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 8 m8))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m8 Q8}, StInv 8 m8 →
                lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, self, ()) m8 Q8
                  (fun _ _ _ _ => False) →
                lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro) (rt, self, ()) m8
                  (fun (ok, err, ()) m9 => Q8 (ok, err, ()) m9 ∧
                    (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 9 m9))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m9 Q9}, StInv 9 m9 →
                lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m9 Q9
                  (fun _ _ _ _ => False) →
                lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro) (rt, self, ()) m9
                  (fun (ok, err, ()) m10 => Q9 (ok, err, ()) m10 ∧
                    (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 10 m10))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m10 Q10}, StInv 10 m10 →
                lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m10 Q10
                  (fun _ _ _ _ => False) →
                lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m10
                  (fun (ok, err, ()) m11 => Q10 (ok, err, ()) m11 ∧
                    (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 11 m11))
                  (fun _ _ _ _ => False)) ∧
              (∀ {m11 Q11}, StInv 11 m11 →
                lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m11 Q11
                  (fun _ _ _ _ => False) →
                lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m11
                  (fun (ok, err, ()) m12 => Q11 (ok, err, ()) m12 ∧
                    (ok = false → err ≠ 0#32) ∧ (ok = true → StInv 12 m12))
                  (fun _ _ _ _ => False)) ∧
              -- Stage 13 (`lk_env_update_clean_induct_block` in `Γext`)
              (∀ {m12 pool2 env2 addD addSz Q12}, StInv 12 m12 →
                (∃ R, (cell64 (self + 8#64) pool2 ⋆ R) m12) →
                (∃ R, (cell64 (self + 16#64) env2 ⋆ R) m12) →
                (∃ R, (cell64 (self + 240#64) addD ⋆ R) m12) →
                (∃ R, (cell64 (self + 248#64) addSz ⋆ R) m12) →
                Γext "lk_env_update_clean_induct_block" ty5 [i32]
                  (rt, pool2, env2, addD, addSz, ()) m12 Q12 (fun _ _ _ _ => False) →
                Γext "lk_env_update_clean_induct_block" ty5 [i32]
                  (rt, pool2, env2, addD, addSz, ()) m12
                  (fun r m13 => Q12 r m13 ∧ StInv 13 m13) (fun _ _ _ _ => False)) ∧
              -- Final Stage 13 facts + owned `SfIndStateOwned` token
              (∀ {m13}, StInv 13 m13 →
                SfIndStateOwned den CorePres rt envPtr self m13 ∧
                ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
                  den.denEnv m13 envPtr lkenv' ∧ CorePres stWrap decl' m13 ∧
                  LkIndPhase1RunFacts InBound7 budSub lkenv lkenv' env lps np tys vd okInd ∧
                  (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
                    vdC.allDeclaredNames = vd.allDeclaredNames → vd = vdC))))
        (fun _ _ _ _ => False)

/-- **Direct Compiled `SfIndCoreEntryFaithful InBound7` Discharge
(`sfIndCoreEntryFaithful_compiled`)**:
unwraps & re-enters `"lk_ind_state_new"` on `lkIndPreK 41`, assembles ALL `13` stages of
`SfIndRunStagesSound` directly on real compiled `lkIndPreK 40` specs (wiring `#71`'s
`sfInd_stage1_dupLParams_walk`, `lkIndPre40_unwrap_*`, and `lkIndPre40_enter_*`), and discharges
`state_destroy_ok` unconditionally via `lkIndStateDestroySpec_owned_ok`! -/
theorem sfIndCoreEntryFaithful_compiled {budSub : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hInner : SfIndCoreStagesInner7 budSub Γext Ψ ro den DenIndDecl CorePres env lkenv
      rt pool envPtr opsPtr lps np tys) :
    SfIndCoreEntryFaithful InBound7 budSub Γext Ψ ro den DenIndDecl CorePres
      (SfIndStateOwned den CorePres rt envPtr) env lkenv rt pool envPtr opsPtr lps np tys where
  state_new_ok := by
    intro stWrap decl' m Q hDen hDecl hCp ⟨Q0, hNew0, hQ0⟩
    obtain ⟨Q1, hNewS, hQ1⟩ := lkIndPre41_unwrap_state_new hNew0
    have hNew' := hInner.state_new_body hDen hDecl hCp hNewS
    refine ⟨_, lkIndPre41_enter_state_new hNew', fun ⟨self, ⟨⟩⟩ m' ⟨hq1, hnn⟩ => ?_⟩
    refine ⟨hQ0 _ _ (hQ1 _ _ hq1), fun hself => ?_⟩
    obtain ⟨StInv, hSt0, hPin, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12,
      hS13, hFacts⟩ := hnn hself
    have hUnw := lkIndPre40_unwrap_run_methods (Γext := Γext) (Ψ := Ψ) (ro := ro)
    have hEnt := lkIndPre40_enter_run_methods (Γext := Γext) (Ψ := Ψ) (ro := ro)
    refine ⟨StInv, ?_, hSt0⟩
    refine
      { stage1_dupLParams := fun h0 hLps hCall =>
          sfIndStage1_dupLParams_compiled h0 hLps (fun a b c => hS1 a b c) hCall
      , stage2_checkTypes := fun h1 ⟨Qa, hc, hQa⟩ => by
          obtain ⟨Qb, hs, hQb⟩ := hUnw.1 hc
          exact ⟨_, hEnt.1 (hS2 h1 hs),
            fun ⟨ok, err, ⟨⟩⟩ m2 ⟨hb, he, h2⟩ => ⟨hQa _ _ (hQb _ _ hb), he, h2⟩⟩
      , stage3_initProjsEta := fun h2 ⟨Qa, hc, hQa⟩ => by
          obtain ⟨Qb, hs, hQb⟩ := hUnw.2.1 hc
          exact ⟨_, hEnt.2.1 (hS3 h2 hs),
            fun ⟨ok, err, ⟨⟩⟩ m3 ⟨hb, he, h3⟩ => ⟨hQa _ _ (hQb _ _ hb), he, h3⟩⟩
      , stage4_initKTarget := fun h3 ⟨Qa, hc, hQa⟩ => by
          obtain ⟨Qb, hs, hQb⟩ := lkIndPre40_unwrap_init_k_target hc
          exact ⟨_, lkIndPre40_enter_init_k_target (hS4 h3 hs),
            fun ⟨rc, ⟨⟩⟩ m4 ⟨hb, h4⟩ => ⟨hQa _ _ (hQb _ _ hb), h4⟩⟩
      , stage5_checkLargeElim := fun h4 ⟨Qa, hc, hQa⟩ => by
          obtain ⟨Qb, hs, hQb⟩ := lkIndPre40_unwrap_check_large_elim hc
          exact ⟨_, lkIndPre40_enter_check_large_elim (hS5 h4 hs),
            fun ⟨rc, ⟨⟩⟩ m5 ⟨hb, h5⟩ => ⟨hQa _ _ (hQb _ _ hb), h5⟩⟩
      , stage6_initElimLevel := fun h5 ⟨Qa, hc, hQa⟩ => by
          obtain ⟨Qb, hs, hQb⟩ := lkIndPre40_unwrap_init_elim_level hc
          exact ⟨_, lkIndPre40_enter_init_elim_level (hS6 h5 hs),
            fun ⟨rc, ⟨⟩⟩ m6 ⟨hb, h6⟩ => ⟨hQa _ _ (hQb _ _ hb), h6⟩⟩
      , stage7_checkCtors := fun h6 ⟨Qa, hc, hQa⟩ => by
          obtain ⟨Qb, hs, hQb⟩ := hUnw.2.2.1 hc
          exact ⟨_, hEnt.2.2.1 (hS7 h6 hs),
            fun ⟨ok, err, ⟨⟩⟩ m7 ⟨hb, he, h7⟩ => ⟨hQa _ _ (hQb _ _ hb), he, h7⟩⟩
      , stage8_declareTypes := fun h7 ⟨Qa, hc, hQa⟩ => by
          obtain ⟨Qb, hs, hQb⟩ := hUnw.2.2.2.1 hc
          exact ⟨_, hEnt.2.2.2.1 (hS8 h7 hs),
            fun ⟨ok, err, ⟨⟩⟩ m8 ⟨hb, he, h8⟩ => ⟨hQa _ _ (hQb _ _ hb), he, h8⟩⟩
      , stage9_declareCtors := fun h8 ⟨Qa, hc, hQa⟩ => by
          obtain ⟨Qb, hs, hQb⟩ := hUnw.2.2.2.2.1 hc
          exact ⟨_, hEnt.2.2.2.2.1 (hS9 h8 hs),
            fun ⟨ok, err, ⟨⟩⟩ m9 ⟨hb, he, h9⟩ => ⟨hQa _ _ (hQb _ _ hb), he, h9⟩⟩
      , stage10_mkRecInfos := fun h9 ⟨Qa, hc, hQa⟩ => by
          obtain ⟨Qb, hs, hQb⟩ := hUnw.2.2.2.2.2.1 hc
          exact ⟨_, hEnt.2.2.2.2.2.1 (hS10 h9 hs),
            fun ⟨ok, err, ⟨⟩⟩ m10 ⟨hb, he, h10⟩ => ⟨hQa _ _ (hQb _ _ hb), he, h10⟩⟩
      , stage11_declareRecs := fun h10 ⟨Qa, hc, hQa⟩ => by
          obtain ⟨Qb, hs, hQb⟩ := hUnw.2.2.2.2.2.2.1 hc
          exact ⟨_, hEnt.2.2.2.2.2.2.1 (hS11 h10 hs),
            fun ⟨ok, err, ⟨⟩⟩ m11 ⟨hb, he, h11⟩ => ⟨hQa _ _ (hQb _ _ hb), he, h11⟩⟩
      , stage12_checkRecs := fun h11 ⟨Qa, hc, hQa⟩ => by
          obtain ⟨Qb, hs, hQb⟩ := hUnw.2.2.2.2.2.2.2 hc
          exact ⟨_, hEnt.2.2.2.2.2.2.2 (hS12 h11 hs),
            fun ⟨ok, err, ⟨⟩⟩ m12 ⟨hb, he, h12⟩ => ⟨hQa _ _ (hQb _ _ hb), he, h12⟩⟩
      , stage13_cleanCommit := fun h12 hp he ha hs hCall =>
          sfIndStage13_cleanCommit_compiled (fun Q1 hExt => hS13 h12 hp he ha hs hExt) hCall
      , st0_pool_env := fun h0 => hPin h0
      , st13_facts := fun h13 => hFacts h13 }
  state_destroy_ok := fun hInd hDen hCp hDest =>
    lkIndStateDestroySpec_owned_ok hInd hDen hCp hDest

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkIndStateHdr168Mem
#assert_std3 lkIndStateTail120Mem
#assert_std3 lkIndState288Mem
#assert_std3 sfIndState288_to_region
#assert_std3 SfIndStateOwned
#assert_std3 sfIndStateOwned_of_clean288
#assert_std3 lkIndStateDestroySpec_owned_ok
#assert_std3 sfIndStage1_dupLParams_compiled
#assert_std3 sfIndStage4_initKTarget_compiled
#assert_std3 sfIndStage13_cleanCommit_compiled
#assert_std3 SfIndCoreStagesInner7
#assert_std3 sfIndCoreEntryFaithful_compiled
