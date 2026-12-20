/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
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
# Wave-E6 Phase-1 Nested-Wrapper Discharge (`SingleFile/UnivAddIndCoreEntry7Nested`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
discharge of **`LkIndPhase1NestedWrapFaithful`** on real compiled `lkIndNestedPre23 Γext Ψ ro`
over `sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt)` (`Env/InductiveNestedWp*` +
`Env/InductiveWp4`):

1. **Concrete `320`-Byte `LkNestedState` Spatial Layout (`lkNestedState320Mem`)**:
   - Exact cell-by-cell layout covering all `320` bytes of `LkNestedState` (`rt`, `pool`, `env`,
     `ops`, `lkNameGenMem (st + 32)`, `lkLocalCtxMem (st + 48)`, `lps`, `np`, `isU`, `saf`,
     `lvls`, `gn`, `pad112`, `ntSz`, and all `8` `LkIndObjVec` headers at `st + 128..296`).
   - Exact bidirectional region conversions (`sfNestedState320_to_region` merging all `320` bytes
     back into `region st 320` for real `c0MheapFreeSpec`, and `sfRegion320_to_nestedStateRaw`
     splitting `region st 320` after real `c0MheapMallocSpec`).
2. **Direct Compiled `lkPrecheckDeclSpec` Walker (`lkPrecheckDeclSpec_pres`)**:
   - Walks ALL of real compiled `lkPrecheckDeclSpec` (`lkObjTagSpec`, `lkFieldGetSpec`,
     `lkPrecheckTypesLoop`, `lkPrecheckCtorLoop`, `lkListHeadSpec`, `lkListTailSpec`,
     `lkIndCheckNoMVarFVarSpec`, `lkExprHasLooseBVarsSpec`, `lkIndMapStructRc_ne_zero`),
     isolating ONLY the `3` allocating leaf calls (`lk_expr_check_structural` [in `Γext`],
     `lk_ind_check_no_nested_aux`, `lean__check_uniform_ind_occs`) in `SfPrecheckLeafPres`.
3. **Concrete `SfNestedStateOwned` / `SfOwnedIndDecl` & Direct Compiled Teardown**:
   - `lkNestedStateDestroySpec_pres`: walks ALL `14` teardown stages of real compiled
     `lkNestedStateDestroySpec (st, 0#32, ())` (`8× lkIndObjVecDestroySpec`, `gn`/`lvls`
     `lkDecCoreSpec`, `lkLctxDestroySpec`, `lkNgenDestroySpec`, `sfNestedState320_to_region`,
     and `sfLiveExtCore_free_scratch` on `st`) with **ZERO extra teardown assumptions**!
   - `lkNestedDecOwned_pres`: walks real compiled `lkDecCoreSpec (rt, decl', ())`.
4. **Direct Compiled `lkNestedStateNewSpec` & `lkNestedRunSpec` Walkers + Full Assembly**:
   - `lkNestedStateNewSpec_pres`: walks real compiled `lkNestedStateNewSpec` (`nparams`,
     `is_scalar`, `c0_mheap_malloc(rt, 320)` via `sfLiveExtCore_malloc_scratch`, all `0#64` OOM
     exits, `320`-byte struct initialization, `lk_lctx_init`, and `8× lk_ind_objvec_init`).
   - `lkNestedRunSpec_pres`: walks real compiled `lkNestedRunSpec` (`ntSz = 0#64 → (false, 0, 2)`
     guard, `ntD`/`nt0`/`lk_indtype_type` reads, `get_params` error path, and `lkRunOuterLoop`).
   - **`lkIndPhase1NestedWrapFaithful_compiled`**: discharges ALL `8/8` fields of
     `LkIndPhase1NestedWrapFaithful` directly on `lkIndNestedPre23 Γext Ψ ro` and
     `sfOpsLkHeapDenFramedH`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (lkCps lkCps_mono SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (lkAddDeclTcOpsMem)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
  (lkNestedStateNewSpec lkNestedStateNewAfterSafety)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3 (lkNestedRunSpec lkRunOuterLoop)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreEntry7Nested leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty5" => ([i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpE" => ([Ty.bool, i64, i32] : List Ty)

/-! ## Private Region Merge/Split & Read-Only Spec Helpers -/

private theorem cell64_to_reg8_n {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) :
    region a 8 m :=
  cell_to_region (b := 8) h

private theorem cell32_to_reg4_n {a : BitVec 64} {v : BitVec 32} {m : Mem 64}
    (h : cell (t := i32) a v m) : region a 4 m :=
  cell_to_region (b := 4) h

private theorem reg_merge_n {a : BitVec 64} {n1 n2 n : Nat} (hsum : n1 + n2 = n)
    (hfit : n ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) : region a n m := by
  have h := region_merge_eq (a := a) (n1 := n1) (n2 := n2) (n := n) hsum hfit
  rw [← h]; exact hm

private theorem reg_step64_n {a v : BitVec 64} {n : Nat} (hfit : n + 8 ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region a n ⋆ cell64 (a + BitVec.ofNat 64 n) v) m) : region a (n + 8) m :=
  reg_merge_n rfl hfit (sep_mono_r (fun _ => cell64_to_reg8_n) hm)

private theorem reg_step32_n {a : BitVec 64} {v : BitVec 32} {n : Nat} (hfit : n + 4 ≤ 2 ^ 64)
    {m : Mem 64} (hm : (region a n ⋆ cell (t := i32) (a + BitVec.ofNat 64 n) v) m) :
    region a (n + 4) m :=
  reg_merge_n rfl hfit (sep_mono_r (fun _ => cell32_to_reg4_n) hm)

private theorem reg_step16_n {a : BitVec 64} {n : Nat} (hfit : n + 16 ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region a n ⋆ region (a + BitVec.ofNat 64 n) 16) m) : region a (n + 16) m :=
  reg_merge_n rfl hfit hm

private theorem reg_step24_n {a : BitVec 64} {n : Nat} (hfit : n + 24 ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region a n ⋆ region (a + BitVec.ofNat 64 n) 24) m) : region a (n + 24) m :=
  reg_merge_n rfl hfit hm

private theorem lkNameGenMem_to_reg16 {p pfx idx : BitVec 64} {m : Mem 64}
    (h : lkNameGenMem p pfx idx m) : region p 16 m := by
  dsimp only [lkNameGenMem] at h
  exact reg_step64_n (n := 8) (by decide)
    (sep_mono (P' := region p 8) (fun _ => cell64_to_reg8_n) h)

private theorem lkLocalCtxMem_to_reg24 {p hd ni pl : BitVec 64} {m : Mem 64}
    (h : lkLocalCtxMem p hd ni pl m) : region p 24 m := by
  dsimp only [lkLocalCtxMem] at h
  have h1 : ((cell64 p hd ⋆ cell64 (p + 8#64) ni) ⋆ cell64 (p + 16#64) pl) m := by fperm h
  exact reg_step64_n (n := 16) (by decide) (sep_mono (P' := region p 16) (fun _ h12 =>
    reg_step64_n (n := 8) (by decide)
      (sep_mono (P' := region p 8) (fun _ => cell64_to_reg8_n) h12)) h1)

private theorem lkIndObjVecMem_to_reg24 {p d sz cap : BitVec 64} {m : Mem 64}
    (h : lkIndObjVecMem p d sz cap m) : region p 24 m := by
  dsimp only [lkIndObjVecMem] at h
  have h1 : ((cell64 p d ⋆ cell64 (p + 8#64) sz) ⋆ cell64 (p + 16#64) cap) m := by fperm h
  exact reg_step64_n (n := 16) (by decide) (sep_mono (P' := region p 16) (fun _ h12 =>
    reg_step64_n (n := 8) (by decide)
      (sep_mono (P' := region p 8) (fun _ => cell64_to_reg8_n) h12)) h1)

private theorem lkIndMapStructRc_ne_zero_n (r : BitVec 32) : lkIndMapStructRc r ≠ 0#32 := by
  dsimp only [lkIndMapStructRc]
  by_cases h1 : r = 15#32
  · rw [ite_eq_left h1]; decide
  · rw [ite_eq_right h1]
    by_cases h2 : r = 4#32
    · rw [ite_eq_left h2]; decide
    · rw [ite_eq_right h2]
      by_cases h3 : r = 5#32
      · rw [ite_eq_left h3]; decide
      · rw [ite_eq_right h3]; decide

private theorem lkObjTagSpec_mono_n : SpecMono lkObjTagSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkObjTagSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩

private theorem lkFieldGetSpec_mono_n (idx : Nat) : SpecMono (lkFieldGetSpec idx) := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkListHeadSpec_mono_n : SpecMono lkListHeadSpec := by
  rintro ⟨l, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkListTailSpec_mono_n : SpecMono lkListTailSpec := by
  rintro ⟨l, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩

private theorem lkIndCheckNoMVarFVarSpec_mono_n : SpecMono lkIndCheckNoMVarFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkIndCheckNoMVarFVarSpec] at h ⊢
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases h1 : hdr.tag.setWidth 32 = 2#32
    · rw [ite_eq_left h1] at hbr ⊢; exact hi _ _ hbr
    · rw [ite_eq_right h1] at hbr ⊢
      by_cases h2 : hdr.tag.setWidth 32 = 1#32
      · rw [ite_eq_left h2] at hbr ⊢; exact hi _ _ hbr
      · rw [ite_eq_right h2] at hbr ⊢
        by_cases h3 : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
        · rw [ite_eq_left h3] at hbr ⊢; exact hi _ _ hbr
        · rw [ite_eq_right h3] at hbr ⊢
          by_cases h4 : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
          · rw [ite_eq_left h4] at hbr ⊢; exact hi _ _ hbr
          · rw [ite_eq_right h4] at hbr ⊢
            rcases hbr with ⟨d, Rd, hmD, hq⟩; exact ⟨d, Rd, hmD, hi _ _ hq⟩

private theorem lkExprHasLooseBVarsSpec_mono_n : SpecMono lkExprHasLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hdr, d, R, hm, hq⟩ hi; exact ⟨hdr, d, R, hm, hi _ _ hq⟩

private theorem lkDecCoreSpec_mono_n : SpecMono lkDecCoreSpec := by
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

private theorem c0MheapFreeSpec_mono_n : SpecMono c0MheapFreeSpec := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hbr⟩ hi
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => hi _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨cap, hlv, hm, hk⟩
    exact ⟨cap, hlv, hm, fun regs' m' hg hm' => hi _ _ (hk regs' m' hg hm')⟩

private theorem lkObjTagSpec_pres_ro {o : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} (hP : P m) (h : lkObjTagSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkObjTagSpec (o, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact ⟨h, hP, rfl⟩
  · rw [ite_eq_right hsc] at h ⊢
    rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hq, hP, rfl⟩

private theorem lkFieldGetSpec_pres_ro {idx : Nat} {o : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post ty1} (hP : P m)
    (h : lkFieldGetSpec idx (o, ()) m Q (fun _ _ _ _ => False)) :
    lkFieldGetSpec idx (o, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [lkFieldGetSpec] at h ⊢
  rcases h with ⟨v, R, hm, hq⟩; exact ⟨v, R, hm, hq, hP, rfl⟩

private theorem lkListHeadSpec_pres_ro {xs : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    {Q : Post ty1} (hP : P m) (h : lkListHeadSpec (xs, ()) m Q (fun _ _ _ _ => False)) :
    lkListHeadSpec (xs, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [lkListHeadSpec] at h ⊢
  rcases h with ⟨v, R, hm, hq⟩; exact ⟨v, R, hm, hq, hP, rfl⟩

private theorem lkListTailSpec_pres_ro {xs : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    {Q : Post ty1} (hP : P m) (h : lkListTailSpec (xs, ()) m Q (fun _ _ _ _ => False)) :
    lkListTailSpec (xs, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [lkListTailSpec] at h ⊢
  rcases h with ⟨v, R, hm, hq⟩; exact ⟨v, R, hm, hq, hP, rfl⟩

private theorem lkIndCheckNoMVarFVarSpec_pres_ro {e : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} (hP : P m)
    (h : lkIndCheckNoMVarFVarSpec (e, ()) m Q (fun _ _ _ _ => False)) :
    lkIndCheckNoMVarFVarSpec (e, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m)
      (fun _ _ _ _ => False) := by
  dsimp only [lkIndCheckNoMVarFVarSpec] at h ⊢
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact ⟨h, hP, rfl⟩
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases h1 : hdr.tag.setWidth 32 = 2#32
    · rw [ite_eq_left h1] at hbr ⊢; exact ⟨hbr, hP, rfl⟩
    · rw [ite_eq_right h1] at hbr ⊢
      by_cases h2 : hdr.tag.setWidth 32 = 1#32
      · rw [ite_eq_left h2] at hbr ⊢; exact ⟨hbr, hP, rfl⟩
      · rw [ite_eq_right h2] at hbr ⊢
        by_cases h3 : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
        · rw [ite_eq_left h3] at hbr ⊢; exact ⟨hbr, hP, rfl⟩
        · rw [ite_eq_right h3] at hbr ⊢
          by_cases h4 : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
          · rw [ite_eq_left h4] at hbr ⊢; exact ⟨hbr, hP, rfl⟩
          · rw [ite_eq_right h4] at hbr ⊢
            rcases hbr with ⟨d, Rd, hmD, hq⟩; exact ⟨d, Rd, hmD, hq, hP, rfl⟩

private theorem lkExprHasLooseBVarsSpec_pres_ro {e : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} (hP : P m)
    (h : lkExprHasLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False)) :
    lkExprHasLooseBVarsSpec (e, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m)
      (fun _ _ _ _ => False) := by
  dsimp only [lkExprHasLooseBVarsSpec, lkExprDataSpec] at h ⊢
  rcases h with ⟨hdr, d, R, hm, hq⟩
  exact ⟨hdr, d, R, hm, hq, hP, rfl⟩

private theorem lkNgenDestroySpec_scalar_pres {rt ng idx : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hMem : (lkNameGenMem ng 1#64 idx ⋆ P) m)
    (hDest : lkNgenDestroySpec (rt, ng, ()) m Q (fun _ _ _ _ => False)) :
    lkNgenDestroySpec (rt, ng, ()) m
      (fun () m' => Q () m' ∧ (lkNameGenMem ng 1#64 0#64 ⋆ P) m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkNgenDestroySpec] at hDest ⊢
  rcases hDest with ⟨pfx0, idx0, R0, hm0, hk0⟩
  have hPfx : pfx0 = 1#64 := sfCell64_agree
    (by unfold lkNameGenMem at hm0; fperm hm0)
    (by unfold lkNameGenMem at hMem; fperm hMem)
  have hIdx : idx0 = idx := sfCell64_agree
    (by unfold lkNameGenMem at hm0; fperm hm0)
    (by unfold lkNameGenMem at hMem; fperm hMem)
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
  exact lkDecCoreSpec_mono_n _ _ _ _ _ _ hDec fun _ m' ⟨hq, hp, _⟩ => ⟨hq, hp⟩

private theorem lkIndObjVecDestroySpec_mono_n : SpecMono lkIndObjVecDestroySpec := by
  have hDecCh : ∀ rt K xs m (Q1 Q2 : Mem 64 → Prop),
      lkIndDecListKeep rt K xs m Q1 → (∀ m', Q1 m' → Q2 m') →
      lkIndDecListKeep rt K xs m Q2 := by
    intro rt K xs; induction xs with
    | nil => intro m Q1 Q2 ⟨hk, hq⟩ himp; exact ⟨hk, himp _ hq⟩
    | cons x rest ih =>
      intro m Q1 Q2 ⟨hk, hs⟩ himp
      exact ⟨hk, lkCps_mono lkDecCoreSpec_mono_n hs fun _ m1 h1 => ih m1 Q1 Q2 h1 himp⟩
  rintro ⟨rt, v, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIndObjVecDestroySpec] at h ⊢
  by_cases hv : v = 0#64; · rw [ite_eq_left hv] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hv] at h ⊢; rcases h with ⟨data, sz, cap, hbr⟩; refine ⟨data, sz, cap, ?_⟩
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hbr ⊢; rcases hbr with ⟨R, hm, hk⟩
    exact ⟨R, hm, fun m1 hm1 => himp _ _ (hk m1 hm1)⟩
  · rw [ite_eq_right hd] at hbr ⊢; rcases hbr with ⟨xs, ac, h1, h2, h3, hch⟩
    refine ⟨xs, ac, h1, h2, h3, hDecCh _ _ _ _ _ _ hch fun m1 ⟨regs, live, R1, hl, hm1, hk⟩ =>
      ⟨regs, live, R1, hl, hm1, fun r' m2 hg hm2 => himp _ _ (hk r' m2 hg hm2)⟩⟩

private theorem lkLctxDestroySpec_mono_n : SpecMono lkLctxDestroySpec := by
  rintro ⟨rt, lctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨h, n, p, R, hm, hk⟩ himp
  exact ⟨h, n, p, R, hm,
    fun m1 hm1 => lkDecCoreSpec_mono_n _ _ _ _ _ _ (hk m1 hm1) fun _ _ => himp _ _⟩

private theorem lkNgenDestroySpec_mono_n : SpecMono lkNgenDestroySpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pfx, idx, R, hm, hk⟩ himp
  exact ⟨pfx, idx, R, hm,
    fun m1 hm1 => lkDecCoreSpec_mono_n _ _ _ _ _ _ (hk m1 hm1) fun _ _ => himp _ _⟩

public section

/-! ## 1. Exact `320`-Byte `LkNestedState` Layout & Region Conversion -/

/-- First `128` bytes of `LkNestedState` (`st + 0..127`). -/
@[expose] def lkNestedStateHdr128Mem (st rt pool env ops ngPfx ngIdx lcHead lcNum : BitVec 64)
    (lps np : BitVec 64) (isU saf : BitVec 32) (lvls gn pad112 ntSz : BitVec 64) :
    Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆ cell64 (st + 24#64) ops ⋆
  lkNameGenMem (st + 32#64) ngPfx ngIdx ⋆ lkLocalCtxMem (st + 48#64) lcHead lcNum pool ⋆
  cell64 (st + 72#64) lps ⋆ cell64 (st + 80#64) np ⋆
  cell (t := i32) (st + 88#64) isU ⋆ cell (t := i32) (st + 92#64) saf ⋆
  cell64 (st + 96#64) lvls ⋆ cell64 (st + 104#64) gn ⋆
  cell64 (st + 112#64) pad112 ⋆ cell64 (st + 120#64) ntSz

/-- Trailing `192` bytes of `LkNestedState`: the `8` `LkIndObjVec` headers (`st + 128..319`). -/
@[expose] def lkNestedStateVecs192Mem (st : BitVec 64)
    (v128 v152 v176 v200 v224 v248 v272 v296 : BitVec 64 × BitVec 64 × BitVec 64) :
    Mem 64 → Prop :=
  lkIndObjVecMem (st + 128#64) v128.1 v128.2.1 v128.2.2 ⋆
  lkIndObjVecMem (st + 152#64) v152.1 v152.2.1 v152.2.2 ⋆
  lkIndObjVecMem (st + 176#64) v176.1 v176.2.1 v176.2.2 ⋆
  lkIndObjVecMem (st + 200#64) v200.1 v200.2.1 v200.2.2 ⋆
  lkIndObjVecMem (st + 224#64) v224.1 v224.2.1 v224.2.2 ⋆
  lkIndObjVecMem (st + 248#64) v248.1 v248.2.1 v248.2.2 ⋆
  lkIndObjVecMem (st + 272#64) v272.1 v272.2.1 v272.2.2 ⋆
  lkIndObjVecMem (st + 296#64) v296.1 v296.2.1 v296.2.2

/-- Exact `320`-byte spatial footprint of `LkNestedState` (`InductiveNested.lean`):
`lkNestedStateHdr128Mem ⋆ lkNestedStateVecs192Mem`. -/
@[expose] def lkNestedState320Mem (st rt pool env ops ngPfx ngIdx lcHead lcNum : BitVec 64)
    (lps np : BitVec 64) (isU saf : BitVec 32) (lvls gn pad112 ntSz : BitVec 64)
    (v128 v152 v176 v200 v224 v248 v272 v296 : BitVec 64 × BitVec 64 × BitVec 64) :
    Mem 64 → Prop :=
  lkNestedStateHdr128Mem st rt pool env ops ngPfx ngIdx lcHead lcNum lps np isU saf lvls gn
    pad112 ntSz ⋆
  lkNestedStateVecs192Mem st v128 v152 v176 v200 v224 v248 v272 v296

private theorem sfNestedHdr128_to_region
    {st rt pool env ops ngPfx ngIdx lcHead lcNum lps np : BitVec 64}
    {isU saf : BitVec 32} {lvls gn pad112 ntSz : BitVec 64} {m : Mem 64}
    (h : lkNestedStateHdr128Mem st rt pool env ops ngPfx ngIdx lcHead lcNum lps np isU saf lvls gn
      pad112 ntSz m) : region st 128 m := by
  dsimp only [lkNestedStateHdr128Mem] at h
  exact reg_step64_n (n := 120) (by decide) (sep_mono (P' := region st 120) (fun _ =>
    reg_step64_n (n := 112) (by decide) ∘ sep_mono (P' := region st 112) (fun _ =>
      reg_step64_n (n := 104) (by decide) ∘ sep_mono (P' := region st 104) (fun _ =>
        reg_step64_n (n := 96) (by decide) ∘ sep_mono (P' := region st 96) (fun _ =>
          reg_step32_n (n := 92) (by decide) ∘ sep_mono (P' := region st 92) (fun _ =>
            reg_step32_n (n := 88) (by decide) ∘ sep_mono (P' := region st 88) (fun _ =>
              reg_step64_n (n := 80) (by decide) ∘ sep_mono (P' := region st 80) (fun _ =>
                reg_step64_n (n := 72) (by decide) ∘ sep_mono (P' := region st 72) (fun _ =>
                  reg_step24_n (n := 48) (by decide) ∘
                  sep_mono_r (fun _ => lkLocalCtxMem_to_reg24) ∘
                  sep_mono (P' := region st 48) (fun _ =>
                    reg_step16_n (n := 32) (by decide) ∘
                    sep_mono_r (fun _ => lkNameGenMem_to_reg16) ∘
                    sep_mono (P' := region st 32) (fun _ =>
                      reg_step64_n (n := 24) (by decide) ∘ sep_mono (P' := region st 24) (fun _ =>
                        reg_step64_n (n := 16) (by decide) ∘ sep_mono (P' := region st 16) (fun _ =>
                          reg_step64_n (n := 8) (by decide) ∘ sep_mono (P' := region st 8)
                            (fun _ => cell64_to_reg8_n))))))))))))) h)

private theorem sfNestedVecs192_to_region {st : BitVec 64}
    {v128 v152 v176 v200 v224 v248 v272 v296 : BitVec 64 × BitVec 64 × BitVec 64} {m : Mem 64}
    (h : lkNestedStateVecs192Mem st v128 v152 v176 v200 v224 v248 v272 v296 m) :
    region (st + 128#64) 192 m := by
  dsimp only [lkNestedStateVecs192Mem] at h
  have step : ∀ {n : Nat} {a b c : BitVec 64} {mx : Mem 64}, n + 24 ≤ 2 ^ 64 →
      (region (st + 128#64) n ⋆ lkIndObjVecMem (st + BitVec.ofNat 64 (128 + n)) a b c) mx →
      region (st + 128#64) (n + 24) mx := by
    intro n a b c mx hf hm
    have hadd : st + BitVec.ofNat 64 (128 + n) = (st + 128#64) + BitVec.ofNat 64 n := by bv_omega
    rw [hadd] at hm
    exact reg_step24_n hf (sep_mono_r (fun _ => lkIndObjVecMem_to_reg24) hm)
  exact step (n := 168) (by decide) (sep_mono (P' := region (st + 128#64) 168) (fun _ =>
    step (n := 144) (by decide) ∘ sep_mono (P' := region (st + 128#64) 144) (fun _ =>
      step (n := 120) (by decide) ∘ sep_mono (P' := region (st + 128#64) 120) (fun _ =>
        step (n := 96) (by decide) ∘ sep_mono (P' := region (st + 128#64) 96) (fun _ =>
          step (n := 72) (by decide) ∘ sep_mono (P' := region (st + 128#64) 72) (fun _ =>
            step (n := 48) (by decide) ∘ sep_mono (P' := region (st + 128#64) 48) (fun _ =>
              step (n := 24) (by decide) ∘ sep_mono (P' := region (st + 128#64) 24)
                (fun _ => lkIndObjVecMem_to_reg24))))))) h)

/-- Exact `320`-byte merge converting `lkNestedState320Mem` back into `region st 320` for
`c0MheapFreeSpec (rt, st, ())` at the end of `lk_nested_state_destroy`. -/
theorem sfNestedState320_to_region {st rt pool env ops ngPfx ngIdx lcHead lcNum lps np : BitVec 64}
    {isU saf : BitVec 32} {lvls gn pad112 ntSz : BitVec 64}
    {v128 v152 v176 v200 v224 v248 v272 v296 : BitVec 64 × BitVec 64 × BitVec 64} {m : Mem 64}
    (h : lkNestedState320Mem st rt pool env ops ngPfx ngIdx lcHead lcNum lps np isU saf lvls gn
      pad112 ntSz v128 v152 v176 v200 v224 v248 v272 v296 m) : region st 320 m :=
  reg_merge_n (n1 := 128) (n2 := 192) (n := 320) rfl (by decide)
    (sep_mono (fun _ => sfNestedHdr128_to_region)
      (sep_mono_r (fun _ => sfNestedVecs192_to_region) h))

/-! ## 2. Direct Compiled `lkPrecheckDeclSpec` Walker (`lkPrecheckDeclSpec_pres`) -/

/-- Exact leaf-callee contract for the `3` allocating callees inside `lean__precheck_decl`
(`lk_expr_check_structural` [in `Γext`], `lk_ind_check_no_nested_aux`, and
`lean__check_uniform_ind_occs`): preserves `Inv` and guarantees `ok = false → err ≠ 0#32` on
`lean__check_uniform_ind_occs`. -/
structure SfPrecheckLeafPres (S_st : Spec ty2 [i32]) (S_noNest : Spec ty3 [i32])
    (S_unif : Spec ty3 tyExpV) (rt pool declPtr : BitVec 64) (Inv : Mem 64 → Prop) : Prop where
  struct_pres :
    ∀ {e : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      Inv m → S_st (rt, e, ()) m Q (fun _ _ _ _ => False) →
      S_st (rt, e, ()) m (fun r m' => Q r m' ∧ Inv m') (fun _ _ _ _ => False)
  noNest_pres :
    ∀ {e : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      Inv m → S_noNest (rt, pool, e, ()) m Q (fun _ _ _ _ => False) →
      S_noNest (rt, pool, e, ()) m (fun r m' => Q r m' ∧ Inv m') (fun _ _ _ _ => False)
  unif_pres :
    ∀ {m : Mem 64} {Q : Post tyExpV},
      Inv m → S_unif (rt, pool, declPtr, ()) m Q (fun _ _ _ _ => False) →
      S_unif (rt, pool, declPtr, ()) m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧ Inv m')
        (fun _ _ _ _ => False)

private theorem lkPrecheckCtorLoop_pres {S_st : Spec ty2 [i32]} {S_noNest : Spec ty3 [i32]}
    {S_unif : Spec ty3 tyExpV} {rt pool declPtr : BitVec 64} {Inv : Mem 64 → Prop}
    (hStM : SpecMono S_st) (hNnM : SpecMono S_noNest)
    (hLeaf : SfPrecheckLeafPres S_st S_noNest S_unif rt pool declPtr Inv)
    {Q : Post tyExpV} {Knext : Mem 64 → Prop} :
    ∀ {n : Nat} {cs : BitVec 64} {m : Mem 64},
      Inv m →
      lkPrecheckCtorLoop S_st S_noNest rt pool n cs m Q Knext →
      lkPrecheckCtorLoop S_st S_noNest rt pool n cs m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧ Inv m')
        (fun m' => Knext m' ∧ Inv m')
  | 0, cs, m, hInv, ⟨hsc, hk⟩ => ⟨hsc, hk, hInv⟩
  | n + 1, cs, m, hInv, ⟨h0, hns, hHead⟩ => by
    refine ⟨h0, hns, ?_⟩
    refine lkCps_mono lkListHeadSpec_mono_n (lkListHeadSpec_pres_ro hInv hHead) ?_
    rintro ⟨cd, ⟨⟩⟩ m1 ⟨hFg, hInv1, _⟩
    refine lkCps_mono (lkFieldGetSpec_mono_n 1) (lkFieldGetSpec_pres_ro hInv1 hFg) ?_
    rintro ⟨cty, ⟨⟩⟩ m2 ⟨hSt, hInv2, _⟩
    refine lkCps_mono hStM (hLeaf.struct_pres hInv2 hSt) ?_
    rintro ⟨rs, ⟨⟩⟩ m3 ⟨hbr, hInv3⟩; dsimp only at hbr ⊢
    by_cases hrs : rs ≠ 0#32
    · rw [ite_eq_left hrs] at hbr ⊢
      exact ⟨hbr, fun _ => lkIndMapStructRc_ne_zero_n rs, hInv3⟩
    · rw [ite_eq_right hrs] at hbr ⊢
      refine lkCps_mono lkIndCheckNoMVarFVarSpec_mono_n
        (lkIndCheckNoMVarFVarSpec_pres_ro hInv3 hbr) ?_
      rintro ⟨rc1, ⟨⟩⟩ m4 ⟨hbr1, hInv4, _⟩; dsimp only at hbr1 ⊢
      by_cases hrc1 : rc1 ≠ 0#32
      · rw [ite_eq_left hrc1] at hbr1 ⊢; exact ⟨hbr1, fun _ => hrc1, hInv4⟩
      · rw [ite_eq_right hrc1] at hbr1 ⊢
        refine lkCps_mono lkExprHasLooseBVarsSpec_mono_n
          (lkExprHasLooseBVarsSpec_pres_ro hInv4 hbr1) ?_
        rintro ⟨lb, ⟨⟩⟩ m5 ⟨hbr2, hInv5, _⟩; dsimp only at hbr2 ⊢
        by_cases hlb : lb ≠ 0#32
        · rw [ite_eq_left hlb] at hbr2 ⊢; exact ⟨hbr2, fun _ => by decide, hInv5⟩
        · rw [ite_eq_right hlb] at hbr2 ⊢
          refine lkCps_mono hNnM (hLeaf.noNest_pres hInv5 hbr2) ?_
          rintro ⟨rc2, ⟨⟩⟩ m6 ⟨hbr3, hInv6⟩; dsimp only at hbr3 ⊢
          by_cases hrc2 : rc2 ≠ 0#32
          · rw [ite_eq_left hrc2] at hbr3 ⊢; exact ⟨hbr3, fun _ => hrc2, hInv6⟩
          · rw [ite_eq_right hrc2] at hbr3 ⊢
            refine lkCps_mono lkListTailSpec_mono_n (lkListTailSpec_pres_ro hInv6 hbr3) ?_
            rintro ⟨nxt, ⟨⟩⟩ m7 ⟨hRec, hInv7, _⟩
            exact lkPrecheckCtorLoop_pres hStM hNnM hLeaf hInv7 hRec

private theorem lkPrecheckTypesLoop_pres {S_st : Spec ty2 [i32]} {S_noNest : Spec ty3 [i32]}
    {S_unif : Spec ty3 tyExpV} {rt pool declPtr : BitVec 64} {Inv : Mem 64 → Prop}
    (hStM : SpecMono S_st) (hNnM : SpecMono S_noNest)
    (hLeaf : SfPrecheckLeafPres S_st S_noNest S_unif rt pool declPtr Inv)
    {Q : Post tyExpV} {Knext : Mem 64 → Prop} :
    ∀ {n : Nat} {ts : BitVec 64} {m : Mem 64},
      Inv m →
      lkPrecheckTypesLoop S_st S_noNest rt pool n ts m Q Knext →
      lkPrecheckTypesLoop S_st S_noNest rt pool n ts m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧ Inv m')
        (fun m' => Knext m' ∧ Inv m')
  | 0, ts, m, hInv, ⟨hsc, hk⟩ => ⟨hsc, hk, hInv⟩
  | n + 1, ts, m, hInv, ⟨h0, hns, hHead⟩ => by
    refine ⟨h0, hns, ?_⟩
    refine lkCps_mono lkListHeadSpec_mono_n (lkListHeadSpec_pres_ro hInv hHead) ?_
    rintro ⟨it, ⟨⟩⟩ m1 ⟨hFg, hInv1, _⟩
    refine lkCps_mono (lkFieldGetSpec_mono_n 1) (lkFieldGetSpec_pres_ro hInv1 hFg) ?_
    rintro ⟨ity, ⟨⟩⟩ m2 ⟨hSt, hInv2, _⟩
    refine lkCps_mono hStM (hLeaf.struct_pres hInv2 hSt) ?_
    rintro ⟨rs, ⟨⟩⟩ m3 ⟨hbr, hInv3⟩; dsimp only at hbr ⊢
    by_cases hrs : rs ≠ 0#32
    · rw [ite_eq_left hrs] at hbr ⊢
      exact ⟨hbr, fun _ => lkIndMapStructRc_ne_zero_n rs, hInv3⟩
    · rw [ite_eq_right hrs] at hbr ⊢
      refine lkCps_mono lkIndCheckNoMVarFVarSpec_mono_n
        (lkIndCheckNoMVarFVarSpec_pres_ro hInv3 hbr) ?_
      rintro ⟨rc1, ⟨⟩⟩ m4 ⟨hbr1, hInv4, _⟩; dsimp only at hbr1 ⊢
      by_cases hrc1 : rc1 ≠ 0#32
      · rw [ite_eq_left hrc1] at hbr1 ⊢; exact ⟨hbr1, fun _ => hrc1, hInv4⟩
      · rw [ite_eq_right hrc1] at hbr1 ⊢
        refine lkCps_mono lkExprHasLooseBVarsSpec_mono_n
          (lkExprHasLooseBVarsSpec_pres_ro hInv4 hbr1) ?_
        rintro ⟨lb, ⟨⟩⟩ m5 ⟨hbr2, hInv5, _⟩; dsimp only at hbr2 ⊢
        by_cases hlb : lb ≠ 0#32
        · rw [ite_eq_left hlb] at hbr2 ⊢; exact ⟨hbr2, fun _ => by decide, hInv5⟩
        · rw [ite_eq_right hlb] at hbr2 ⊢
          refine lkCps_mono hNnM (hLeaf.noNest_pres hInv5 hbr2) ?_
          rintro ⟨rc2, ⟨⟩⟩ m6 ⟨hbr3, hInv6⟩; dsimp only at hbr3 ⊢
          by_cases hrc2 : rc2 ≠ 0#32
          · rw [ite_eq_left hrc2] at hbr3 ⊢; exact ⟨hbr3, fun _ => hrc2, hInv6⟩
          · rw [ite_eq_right hrc2] at hbr3 ⊢
            refine lkCps_mono (lkFieldGetSpec_mono_n 2) (lkFieldGetSpec_pres_ro hInv6 hbr3) ?_
            rintro ⟨cs, ⟨⟩⟩ m7 ⟨⟨nc, hCLoop⟩, hInv7, _⟩
            refine ⟨nc, ?_⟩
            have hC' := lkPrecheckCtorLoop_pres hStM hNnM hLeaf hInv7 hCLoop
            have hLift : ∀ {k cs0 m0 Q0} {K1 K2 : Mem 64 → Prop},
                (∀ mx, K1 mx → K2 mx) →
                lkPrecheckCtorLoop S_st S_noNest rt pool k cs0 m0 Q0 K1 →
                lkPrecheckCtorLoop S_st S_noNest rt pool k cs0 m0 Q0 K2 := by
              intro k; induction k with
              | zero => intro _ _ _ _ _ hi ⟨a, b⟩; exact ⟨a, hi _ b⟩
              | succ k' ih =>
                intro cs0 m0 Q0 K1 K2 hi ⟨a, b, h1⟩
                refine ⟨a, b, lkCps_mono lkListHeadSpec_mono_n h1 fun _ _ h2 =>
                  lkCps_mono (lkFieldGetSpec_mono_n 1) h2 fun _ _ h3 =>
                  lkCps_mono hStM h3 fun ⟨r0, ⟨⟩⟩ _ h4 => ?_⟩
                dsimp only at h4 ⊢
                by_cases hr0 : r0 ≠ 0#32
                · rw [ite_eq_left hr0] at h4 ⊢; exact h4
                · rw [ite_eq_right hr0] at h4 ⊢
                  refine lkCps_mono lkIndCheckNoMVarFVarSpec_mono_n h4 fun ⟨r1, ⟨⟩⟩ _ h5 => ?_
                  dsimp only at h5 ⊢
                  by_cases hr1 : r1 ≠ 0#32
                  · rw [ite_eq_left hr1] at h5 ⊢; exact h5
                  · rw [ite_eq_right hr1] at h5 ⊢
                    refine lkCps_mono lkExprHasLooseBVarsSpec_mono_n h5 fun ⟨r2, ⟨⟩⟩ _ h6 => ?_
                    dsimp only at h6 ⊢
                    by_cases hr2 : r2 ≠ 0#32
                    · rw [ite_eq_left hr2] at h6 ⊢; exact h6
                    · rw [ite_eq_right hr2] at h6 ⊢
                      refine lkCps_mono hNnM h6 fun ⟨r3, ⟨⟩⟩ _ h7 => ?_
                      dsimp only at h7 ⊢
                      by_cases hr3 : r3 ≠ 0#32
                      · rw [ite_eq_left hr3] at h7 ⊢; exact h7
                      · rw [ite_eq_right hr3] at h7 ⊢
                        exact lkCps_mono lkListTailSpec_mono_n h7 fun _ _ h8 => ih hi h8
            refine hLift (fun m8 ⟨hTail, hInv8⟩ => ?_) hC'
            refine lkCps_mono lkListTailSpec_mono_n (lkListTailSpec_pres_ro hInv8 hTail) ?_
            rintro ⟨nxt, ⟨⟩⟩ m9 ⟨hRec, hInv9, _⟩
            exact lkPrecheckTypesLoop_pres hStM hNnM hLeaf hInv9 hRec

/-- **Direct Compiled `lean__precheck_decl` Preservation Theorem (`lkPrecheckDeclSpec_pres`)**:
walks real compiled `lkPrecheckDeclSpec` end-to-end across all read-only decl/list/expr checks
and both outer (`induct_types`) and inner (`ctors`) loops, preserving `Inv` and proving
`ok = false → err ≠ 0#32` on EVERY error path! -/
theorem lkPrecheckDeclSpec_pres {S_st : Spec ty2 [i32]} {S_noNest : Spec ty3 [i32]}
    {S_unif : Spec ty3 tyExpV} {rt pool declPtr : BitVec 64} {Inv : Mem 64 → Prop}
    (hStM : SpecMono S_st) (hNnM : SpecMono S_noNest)
    (hLeaf : SfPrecheckLeafPres S_st S_noNest S_unif rt pool declPtr Inv)
    {m : Mem 64} {Q : Post tyExpV} (hInv : Inv m)
    (hPre : lkPrecheckDeclSpec S_st S_noNest S_unif (rt, pool, declPtr, ()) m Q
      (fun _ _ _ _ => False)) :
    lkPrecheckDeclSpec S_st S_noNest S_unif (rt, pool, declPtr, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧ Inv m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkPrecheckDeclSpec] at hPre ⊢
  refine lkCps_mono lkObjTagSpec_mono_n (lkObjTagSpec_pres_ro hInv hPre) ?_
  rintro ⟨k, ⟨⟩⟩ m1 ⟨h1, hInv1, _⟩; dsimp only at h1 ⊢
  by_cases hk : k ≠ 6#32
  · rw [ite_eq_left hk] at h1 ⊢; exact ⟨h1, fun _ => by decide, hInv1⟩
  · rw [ite_eq_right hk] at h1 ⊢
    refine lkCps_mono (lkFieldGetSpec_mono_n 2) (lkFieldGetSpec_pres_ro hInv1 h1) ?_
    rintro ⟨ts, ⟨⟩⟩ m2 ⟨⟨nt, hTLoop⟩, hInv2, _⟩
    refine ⟨nt, ?_⟩
    have hT' := lkPrecheckTypesLoop_pres hStM hNnM hLeaf hInv2 hTLoop
    have hLiftT : ∀ {k ts0 m0 Q0} {K1 K2 : Mem 64 → Prop},
        (∀ mx, K1 mx → K2 mx) →
        lkPrecheckTypesLoop S_st S_noNest rt pool k ts0 m0 Q0 K1 →
        lkPrecheckTypesLoop S_st S_noNest rt pool k ts0 m0 Q0 K2 := by
      intro k; induction k with
      | zero => intro _ _ _ _ _ hi ⟨a, b⟩; exact ⟨a, hi _ b⟩
      | succ k' ih =>
        intro ts0 m0 Q0 K1 K2 hi ⟨a, b, h1⟩
        refine ⟨a, b, lkCps_mono lkListHeadSpec_mono_n h1 fun _ _ h2 =>
          lkCps_mono (lkFieldGetSpec_mono_n 1) h2 fun _ _ h3 =>
          lkCps_mono hStM h3 fun ⟨r0, ⟨⟩⟩ _ h4 => ?_⟩
        dsimp only at h4 ⊢
        by_cases hr0 : r0 ≠ 0#32
        · rw [ite_eq_left hr0] at h4 ⊢; exact h4
        · rw [ite_eq_right hr0] at h4 ⊢
          refine lkCps_mono lkIndCheckNoMVarFVarSpec_mono_n h4 fun ⟨r1, ⟨⟩⟩ _ h5 => ?_
          dsimp only at h5 ⊢
          by_cases hr1 : r1 ≠ 0#32
          · rw [ite_eq_left hr1] at h5 ⊢; exact h5
          · rw [ite_eq_right hr1] at h5 ⊢
            refine lkCps_mono lkExprHasLooseBVarsSpec_mono_n h5 fun ⟨r2, ⟨⟩⟩ _ h6 => ?_
            dsimp only at h6 ⊢
            by_cases hr2 : r2 ≠ 0#32
            · rw [ite_eq_left hr2] at h6 ⊢; exact h6
            · rw [ite_eq_right hr2] at h6 ⊢
              refine lkCps_mono hNnM h6 fun ⟨r3, ⟨⟩⟩ _ h7 => ?_
              dsimp only at h7 ⊢
              by_cases hr3 : r3 ≠ 0#32
              · rw [ite_eq_left hr3] at h7 ⊢; exact h7
              · rw [ite_eq_right hr3] at h7 ⊢
                refine lkCps_mono (lkFieldGetSpec_mono_n 2) h7 fun _ _ ⟨nc, hc⟩ => ⟨nc, ?_⟩
                have hLiftC : ∀ {kc cs0 mc Q0} {Kc1 Kc2 : Mem 64 → Prop},
                    (∀ mx, Kc1 mx → Kc2 mx) →
                    lkPrecheckCtorLoop S_st S_noNest rt pool kc cs0 mc Q0 Kc1 →
                    lkPrecheckCtorLoop S_st S_noNest rt pool kc cs0 mc Q0 Kc2 := by
                  intro kc; induction kc with
                  | zero => intro _ _ _ _ _ hic ⟨a0, b0⟩; exact ⟨a0, hic _ b0⟩
                  | succ kc' ihc =>
                    intro cs0 mc Q0 Kc1 Kc2 hic ⟨a0, b0, hc1⟩
                    refine ⟨a0, b0, lkCps_mono lkListHeadSpec_mono_n hc1 fun _ _ hc2 =>
                      lkCps_mono (lkFieldGetSpec_mono_n 1) hc2 fun _ _ hc3 =>
                      lkCps_mono hStM hc3 fun ⟨s0, ⟨⟩⟩ _ hc4 => ?_⟩
                    dsimp only at hc4 ⊢
                    by_cases hs0 : s0 ≠ 0#32
                    · rw [ite_eq_left hs0] at hc4 ⊢; exact hc4
                    · rw [ite_eq_right hs0] at hc4 ⊢
                      refine lkCps_mono lkIndCheckNoMVarFVarSpec_mono_n hc4 fun ⟨s1, ⟨⟩⟩ _ hc5 => ?_
                      dsimp only at hc5 ⊢
                      by_cases hs1 : s1 ≠ 0#32
                      · rw [ite_eq_left hs1] at hc5 ⊢; exact hc5
                      · rw [ite_eq_right hs1] at hc5 ⊢
                        refine lkCps_mono lkExprHasLooseBVarsSpec_mono_n hc5
                          fun ⟨s2, ⟨⟩⟩ _ hc6 => ?_
                        dsimp only at hc6 ⊢
                        by_cases hs2 : s2 ≠ 0#32
                        · rw [ite_eq_left hs2] at hc6 ⊢; exact hc6
                        · rw [ite_eq_right hs2] at hc6 ⊢
                          refine lkCps_mono hNnM hc6 fun ⟨s3, ⟨⟩⟩ _ hc7 => ?_
                          dsimp only at hc7 ⊢
                          by_cases hs3 : s3 ≠ 0#32
                          · rw [ite_eq_left hs3] at hc7 ⊢; exact hc7
                          · rw [ite_eq_right hs3] at hc7 ⊢
                            exact lkCps_mono lkListTailSpec_mono_n hc7 fun _ _ hc8 => ihc hic hc8
                exact hLiftC (fun _ htl => lkCps_mono lkListTailSpec_mono_n htl
                  fun _ _ hnx => ih hi hnx) hc
    exact hLiftT (fun m3 ⟨hU, hInv3⟩ => hLeaf.unif_pres hInv3 hU) hT'

/-! ## 3. Concrete `SfNestedStateOwned` / `SfOwnedIndDecl` & Direct Compiled Teardown -/

/-- Exact CPS preservation of `lkIndObjVecDestroySpec` on an owned `LkIndObjVec` at `v`
with respect to a caller-supplied post-invariant `P_post`. -/
@[expose] def SfObjVecDestOk (rt v : BitVec 64) (P_post : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∀ Q : Post [],
    lkIndObjVecDestroySpec (rt, v, ()) m Q (fun _ _ _ _ => False) →
    lkIndObjVecDestroySpec (rt, v, ()) m (fun () m' => Q () m' ∧ P_post m')
      (fun _ _ _ _ => False)

/-- Any empty (`data = 0#64`) `LkIndObjVec` immediately inhabits `SfObjVecDestOk` via real
compiled `lkIndObjVecDestroySpec_empty_pres`! -/
theorem sfObjVecDestOk_of_empty {rt v sz cap : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hvNe : v ≠ 0#64) (hMem : (lkIndObjVecMem v 0#64 sz cap ⋆ P) m) :
    SfObjVecDestOk rt v (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ P) m := fun _ hDest =>
  lkIndObjVecDestroySpec_empty_pres hvNe hMem hDest

/-- Exact CPS preservation of `lkDecCoreSpec` on a slot `(rt, o)` with respect to `P_post`. -/
@[expose] def SfDecSlotOk (rt o : BitVec 64) (P_post : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∀ Q : Post [i32],
    lkDecCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False) →
    lkDecCoreSpec (rt, o, ()) m (fun r m' => Q r m' ∧ P_post m') (fun _ _ _ _ => False)

/-- Any null or tagged-scalar slot immediately inhabits `SfDecSlotOk` via
`lkDecCoreSpec_scalar_pres`! -/
theorem sfDecSlotOk_of_scalar {rt o : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hSc : o = 0#64 ∨ isTaggedScalar o = true) (hP : P m) :
    SfDecSlotOk rt o P m := fun _ hDec =>
  lkDecCoreSpec_mono_n _ _ _ _ _ _ (lkDecCoreSpec_scalar_pres hSc hP hDec)
    fun _ _ ⟨hq, hp, _⟩ => ⟨hq, hp⟩

/-- Concrete ownership token for a live `320`-byte `LkNestedState` at `st` over
`sfOpsLkHeapDenFramedH` (`den`): guarantees that all `14` teardown stages of real compiled
`lkNestedStateDestroySpec (st, 0#32, ())` (`8× lkIndObjVecDestroySpec`, `gn` & `lvls`
`lkDecCoreSpec`, `lkLctxDestroySpec`, `lkNgenDestroySpec`, and `c0MheapFreeSpec (rt, st)`)
preserve `den.denEnv · envPtr lkenv'` for ANY post-core `lkenv'`! -/
@[expose] def SfNestedStateOwned (den : Env.InductiveCicBridge.LkHeapDen)
    (rt envPtr st : BitVec 64) (m : Mem 64) : Prop :=
  st ≠ 0#64 ∧
  (∃ R0, (cell64 st rt ⋆ R0) m) ∧
  ∀ (lkenv' : LkEnv),
    den.denEnv m envPtr lkenv' →
    ∀ Q : Post [],
      lkNestedStateAfterRollback rt st Q m →
      lkNestedStateAfterRollback rt st (fun () m' => Q () m' ∧ den.denEnv m' envPtr lkenv') m

/-- Concrete `320`-byte clean-struct constructor for `SfNestedStateOwned`: when all `8` objvecs
are empty (`data = 0#64`), `gn`/`lvls`/`lcHead`/`ngPfx` are scalars (`1#64`), and `st` sits in a
disjoint `320`-byte `c0_mheap_malloc` scratch block (`sfScratchPad 320#64 st`,
`sfScratchOwn rt 320#64 st`) beside `LkLiveHeapExtCore rt H ⋆ Rest`, real compiled
`lkNestedStateDestroySpec (st, 0#32, ())` merges all `320` bytes via `sfNestedState320_to_region`
and frees `st` via `sfLiveExtCore_free_scratch`! -/
theorem sfNestedStateOwned_of_clean320 {rt pool envPtr opsPtr st : BitVec 64}
    {den : Env.InductiveCicBridge.LkHeapDen}
    {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrameH : LkHeapMap → Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {KeepExtra : LkHeapMap → Mem 64 → Prop}
    {lps np lvls gn pad112 ntSz ngIdx lcNum : BitVec 64} {isU saf : BitVec 32}
    {v128 v152 v176 v200 v224 v248 v272 v296 : BitVec 64 × BitVec 64} {m : Mem 64}
    (hstNe : st ≠ 0#64)
    (hv128 : st + 128#64 ≠ 0#64) (hv152 : st + 152#64 ≠ 0#64) (hv176 : st + 176#64 ≠ 0#64)
    (hv200 : st + 200#64 ≠ 0#64) (hv224 : st + 224#64 ≠ 0#64) (hv248 : st + 248#64 ≠ 0#64)
    (hv272 : st + 272#64 ≠ 0#64) (hv296 : st + 296#64 ≠ 0#64)
    (hGnSc : gn = 0#64 ∨ isTaggedScalar gn = true)
    (hLvSc : lvls = 0#64 ∨ isTaggedScalar lvls = true)
    (hNeKept : ∀ bp ∈ kept, bp.2 ≠ st)
    (hDenEq : den.denEnv = sfOpsDenEnvFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
      ExtFrameH (fun H mx => KeepExtra H mx ∧ SfScratchOwned (sfScratchOwn rt) kept mx))
    (hKeepPres : ∀ H m1 m2, KeepExtra H m1 →
      (∃ R1, (LkLiveHeapExtCore rt H ⋆ R1) m1) → (∃ R2, (LkLiveHeapExtCore rt H ⋆ R2) m2) →
      KeepExtra H m2)
    (hStruct : ∀ lkenv', den.denEnv m envPtr lkenv' →
      ∃ (H : LkHeapMap) (F : Mem 64 → Prop),
        LkHeapLeOn (HeapReach H0 Roots) H0 H ∧ KeepExtra H m ∧
        SfScratchOwned (sfScratchOwn rt) kept m ∧ sfScratchOwn rt 320#64 st m ∧
        (LkLiveHeapExtCore rt H ⋆
          lkNestedState320Mem st rt pool envPtr opsPtr 1#64 ngIdx 1#64 lcNum lps np isU saf lvls gn
            pad112 ntSz (0#64, v128) (0#64, v152) (0#64, v176) (0#64, v200) (0#64, v224)
            (0#64, v248) (0#64, v272) (0#64, v296) ⋆
          sfScratchPad 320#64 st ⋆
          (fun mx => ∃ eb pd,
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
              (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv' ⋆ ExtFrameH H ⋆ F) mx)) m)
    (hCell0 : ∃ R0, (cell64 st rt ⋆ R0) m) :
    SfNestedStateOwned den rt envPtr st m := by
  refine ⟨hstNe, hCell0, fun lkenv' hDen Q hRb => ?_⟩
  obtain ⟨H, F, hLe, hKEx, hOwnK, hOwnSt, hMem0⟩ := hStruct lkenv' hDen
  let OpsEnv : Mem 64 → Prop := fun mx => ∃ eb pd,
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
      (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv' ⋆ ExtFrameH H ⋆ F) mx
  obtain ⟨mCore, mRest0, huC, hdC, hCoreM, hRest0⟩ := sep_iff.mp
    (by fperm hMem0 : (LkLiveHeapExtCore rt H ⋆
      (lkNestedState320Mem st rt pool envPtr opsPtr 1#64 ngIdx 1#64 lcNum lps np isU saf lvls gn
        pad112 ntSz (0#64, v128) (0#64, v152) (0#64, v176) (0#64, v200) (0#64, v224)
        (0#64, v248) (0#64, v272) (0#64, v296) ⋆ sfScratchPad 320#64 st ⋆ OpsEnv)) m)
  let BaseF : Mem 64 → Prop := Eq mCore ⋆ sfScratchPad 320#64 st ⋆ OpsEnv
  have hM0 : (lkNestedState320Mem st rt pool envPtr opsPtr 1#64 ngIdx 1#64 lcNum lps np isU saf
      lvls gn pad112 ntSz (0#64, v128) (0#64, v152) (0#64, v176) (0#64, v200) (0#64, v224)
      (0#64, v248) (0#64, v272) (0#64, v296) ⋆ BaseF) m := by
    have t := sep_iff.mpr ⟨mCore, mRest0, huC, hdC, rfl, hRest0⟩; fperm t
  dsimp only [lkNestedStateAfterRollback] at hRb ⊢
  -- Step 1..8: all 8 empty `LkIndObjVec`s (`st+296..128`), keeping `Hdr0 ⋆ BaseF` opaque!
  let Hdr0 : Mem 64 → Prop :=
    lkNestedStateHdr128Mem st rt pool envPtr opsPtr 1#64 ngIdx 1#64 lcNum lps np isU saf
      lvls gn pad112 ntSz
  let HeadF : Mem 64 → Prop := Hdr0 ⋆ BaseF
  let V (off : BitVec 64) (p : BitVec 64 × BitVec 64) : Mem 64 → Prop :=
    lkIndObjVecMem (st + off) 0#64 p.1 p.2
  let Z (off : BitVec 64) : Mem 64 → Prop := lkIndObjVecMem (st + off) 0#64 0#64 0#64
  have hS0 : (V 296#64 v296 ⋆ (V 272#64 v272 ⋆ V 248#64 v248 ⋆ V 224#64 v224 ⋆
      V 200#64 v200 ⋆ V 176#64 v176 ⋆ V 152#64 v152 ⋆ V 128#64 v128 ⋆ HeadF)) m := by
    dsimp only [V, HeadF, Hdr0]
    unfold lkNestedState320Mem lkNestedStateVecs192Mem at hM0; fperm hM0
  refine lkCps_mono lkIndObjVecDestroySpec_mono_n
    (lkIndObjVecDestroySpec_empty_pres hv296 hS0 hRb) fun () m1 ⟨hRb1, hM1⟩ => ?_
  have hS1 : (V 272#64 v272 ⋆ (Z 296#64 ⋆ V 248#64 v248 ⋆ V 224#64 v224 ⋆
      V 200#64 v200 ⋆ V 176#64 v176 ⋆ V 152#64 v152 ⋆ V 128#64 v128 ⋆ HeadF)) m1 := by fperm hM1
  refine lkCps_mono lkIndObjVecDestroySpec_mono_n
    (lkIndObjVecDestroySpec_empty_pres hv272 hS1 hRb1) fun () m2 ⟨hRb2, hM2⟩ => ?_
  have hS2 : (V 248#64 v248 ⋆ (Z 296#64 ⋆ Z 272#64 ⋆ V 224#64 v224 ⋆
      V 200#64 v200 ⋆ V 176#64 v176 ⋆ V 152#64 v152 ⋆ V 128#64 v128 ⋆ HeadF)) m2 := by fperm hM2
  refine lkCps_mono lkIndObjVecDestroySpec_mono_n
    (lkIndObjVecDestroySpec_empty_pres hv248 hS2 hRb2) fun () m3 ⟨hRb3, hM3⟩ => ?_
  have hS3 : (V 224#64 v224 ⋆ (Z 296#64 ⋆ Z 272#64 ⋆ Z 248#64 ⋆
      V 200#64 v200 ⋆ V 176#64 v176 ⋆ V 152#64 v152 ⋆ V 128#64 v128 ⋆ HeadF)) m3 := by fperm hM3
  refine lkCps_mono lkIndObjVecDestroySpec_mono_n
    (lkIndObjVecDestroySpec_empty_pres hv224 hS3 hRb3) fun () m4 ⟨hRb4, hM4⟩ => ?_
  have hS4 : (V 200#64 v200 ⋆ (Z 296#64 ⋆ Z 272#64 ⋆ Z 248#64 ⋆
      Z 224#64 ⋆ V 176#64 v176 ⋆ V 152#64 v152 ⋆ V 128#64 v128 ⋆ HeadF)) m4 := by fperm hM4
  refine lkCps_mono lkIndObjVecDestroySpec_mono_n
    (lkIndObjVecDestroySpec_empty_pres hv200 hS4 hRb4) fun () m5 ⟨hRb5, hM5⟩ => ?_
  have hS5 : (V 176#64 v176 ⋆ (Z 296#64 ⋆ Z 272#64 ⋆ Z 248#64 ⋆
      Z 224#64 ⋆ Z 200#64 ⋆ V 152#64 v152 ⋆ V 128#64 v128 ⋆ HeadF)) m5 := by fperm hM5
  refine lkCps_mono lkIndObjVecDestroySpec_mono_n
    (lkIndObjVecDestroySpec_empty_pres hv176 hS5 hRb5) fun () m6 ⟨hRb6, hM6⟩ => ?_
  have hS6 : (V 152#64 v152 ⋆ (Z 296#64 ⋆ Z 272#64 ⋆ Z 248#64 ⋆
      Z 224#64 ⋆ Z 200#64 ⋆ Z 176#64 ⋆ V 128#64 v128 ⋆ HeadF)) m6 := by fperm hM6
  refine lkCps_mono lkIndObjVecDestroySpec_mono_n
    (lkIndObjVecDestroySpec_empty_pres hv152 hS6 hRb6) fun () m7 ⟨hRb7, hM7⟩ => ?_
  have hS7 : (V 128#64 v128 ⋆ (Z 296#64 ⋆ Z 272#64 ⋆ Z 248#64 ⋆
      Z 224#64 ⋆ Z 200#64 ⋆ Z 176#64 ⋆ Z 152#64 ⋆ HeadF)) m7 := by fperm hM7
  refine lkCps_mono lkIndObjVecDestroySpec_mono_n
    (lkIndObjVecDestroySpec_empty_pres hv128 hS7 hRb7) fun () m8 ⟨hRb8, hM8⟩ => ?_
  let VecsZ : Mem 64 → Prop := lkNestedStateVecs192Mem st (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
    (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
    (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
  have hM8V : (Hdr0 ⋆ VecsZ ⋆ BaseF) m8 := by
    dsimp only [VecsZ, lkNestedStateVecs192Mem, HeadF, Z] at hM8 ⊢; fperm hM8
  -- Step 9..10: `gn` (`st+104`) and `lvls` (`st+96`) scalar `lkDecCoreSpec`!
  rcases hRb8 with ⟨gn0, Rgn, hmGn, hDecGn⟩
  have hGnEq : gn0 = gn := sfCell64_agree hmGn (by
    dsimp only [Hdr0, lkNestedStateHdr128Mem] at hM8V; fperm hM8V)
  subst gn0
  refine ⟨gn, Rgn, hmGn, lkCps_mono lkDecCoreSpec_mono_n
    (lkDecCoreSpec_scalar_pres hGnSc hM8V hDecGn) fun _ m9 ⟨hRb9, hM9, _⟩ => ?_⟩
  rcases hRb9 with ⟨lv0, Rlv, hmLv, hDecLv⟩
  have hLvEq : lv0 = lvls := sfCell64_agree hmLv (by
    dsimp only [Hdr0, lkNestedStateHdr128Mem] at hM9; fperm hM9)
  subst lv0
  refine ⟨lvls, Rlv, hmLv, lkCps_mono lkDecCoreSpec_mono_n
    (lkDecCoreSpec_scalar_pres hLvSc hM9 hDecLv) fun _ m10 ⟨hRb10, hM10, _⟩ => ?_⟩
  -- Step 11..12: `lkLctxDestroySpec` (`st+48`) and `lkNgenDestroySpec` (`st+32`)!
  let PreNg : Mem 64 → Prop :=
    cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆
    cell64 (st + 24#64) opsPtr
  let PostLc : Mem 64 → Prop :=
    cell64 (st + 72#64) lps ⋆ cell64 (st + 80#64) np ⋆
    cell (t := i32) (st + 88#64) isU ⋆ cell (t := i32) (st + 92#64) saf ⋆
    cell64 (st + 96#64) lvls ⋆ cell64 (st + 104#64) gn ⋆
    cell64 (st + 112#64) pad112 ⋆ cell64 (st + 120#64) ntSz
  have hS10 : (lkLocalCtxMem (st + 48#64) 1#64 lcNum pool ⋆
      (lkNameGenMem (st + 32#64) 1#64 ngIdx ⋆ PreNg ⋆ PostLc ⋆ VecsZ ⋆ BaseF)) m10 := by
    dsimp only [Hdr0, lkNestedStateHdr128Mem, PreNg, PostLc] at hM10 ⊢; fperm hM10
  refine lkCps_mono lkLctxDestroySpec_mono_n
    (lkLctxDestroySpec_empty_pres hS10 hRb10) fun () m11 ⟨hRb11, hM11⟩ => ?_
  have hS11 : (lkNameGenMem (st + 32#64) 1#64 ngIdx ⋆
      (lkLocalCtxMem (st + 48#64) 1#64 0#64 pool ⋆ PreNg ⋆ PostLc ⋆ VecsZ ⋆ BaseF)) m11 := by
    fperm hM11
  refine lkCps_mono lkNgenDestroySpec_mono_n
    (lkNgenDestroySpec_scalar_pres hS11 hRb11) fun () m12 ⟨hRb12, hM12⟩ => ?_
  -- Step 13: merge all `320` bytes via `sfNestedState320_to_region` and free `st`!
  have hM12Full : (lkNestedState320Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lps np isU saf
      lvls gn pad112 ntSz (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
      (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64) (0#64, 0#64, 0#64)
      (0#64, 0#64, 0#64) ⋆ BaseF) m12 := by
    have hHdr12 : (lkNestedStateHdr128Mem st rt pool envPtr opsPtr 1#64 0#64 1#64 0#64 lps np
        isU saf lvls gn pad112 ntSz ⋆ VecsZ ⋆ BaseF) m12 := by
      dsimp only [lkNestedStateHdr128Mem, PreNg, PostLc] at hM12 ⊢; fperm hM12
    dsimp only [lkNestedState320Mem, VecsZ] at hHdr12 ⊢; fperm hHdr12
  have hSt320 : (LkLiveHeapExtCore rt H ⋆ region st 320 ⋆ sfScratchPad 320#64 st ⋆ OpsEnv) m12 := by
    have h2 : (region st 320 ⋆ BaseF) m12 := sep_mono (fun _ => sfNestedState320_to_region) hM12Full
    have h3 : (Eq mCore ⋆ (region st 320 ⋆ sfScratchPad 320#64 st ⋆ OpsEnv)) m12 := by
      dsimp only [BaseF] at h2; fperm h2
    have h4 : (LkLiveHeapExtCore rt H ⋆ (region st 320 ⋆ sfScratchPad 320#64 st ⋆ OpsEnv)) m12 :=
      sep_mono (fun _ heq => heq ▸ hCoreM) h3
    fperm h4
  have hEqCore12 : (Eq mCore ⋆ (region st 320 ⋆ sfScratchPad 320#64 st ⋆ OpsEnv)) m12 := by
    have h2 : (region st 320 ⋆ BaseF) m12 := sep_mono (fun _ => sfNestedState320_to_region) hM12Full
    dsimp only [BaseF] at h2; fperm h2
  have hEqCore0 : (Eq mCore ⋆ Eq mRest0) m := sep_iff.mpr ⟨mCore, mRest0, huC, hdC, rfl, rfl⟩
  have hOwnSt12 : sfScratchOwn rt 320#64 st m12 :=
    sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt 320#64 st) hCoreM hEqCore0 hEqCore12
      hOwnSt
  have hOwnK12 : SfScratchOwned (sfScratchOwn rt) kept m12 :=
    sfScratchOwned_extLocal
      (fun sz p => sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt sz p))
      kept hCoreM hEqCore0 hEqCore12 hOwnK
  refine lkCps_mono c0MheapFreeSpec_mono_n
    (sfLiveExtCore_free_scratch (sz := 320#64) (by decide) hstNe hSt320 hOwnSt12 hOwnK12 hNeKept
      hRb12) fun () m13 ⟨hq13, hCore13, hOwnK13⟩ => ?_
  refine ⟨hq13, ?_⟩
  rw [hDenEq]
  obtain ⟨mC13, mO13, hu13, hd13, hC13, ⟨eb, pd, hO13⟩⟩ := sep_iff.mp hCore13
  have hEnv13 : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H envPtr lkenv' ⋆
      ExtFrameH H ⋆ F) m13 := by
    have hAll : ((LkLiveHeapExtCore rt H ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆
        (lkConcreteHeapDenExt rt).denEnvMem H envPtr lkenv') ⋆ (ExtFrameH H ⋆ F)) m13 := by
      have t := sep_iff.mpr ⟨mC13, mO13, hu13, hd13, hC13, hO13⟩; fperm t
    have hCoreS : (sfOpsEnvCore (lkConcreteHeapDenExt rt) addrs opsPtr H envPtr lkenv' ⋆
        (ExtFrameH H ⋆ F)) m13 :=
      sep_mono (fun _ hc => ⟨eb, pd, hc⟩) hAll
    fperm hCoreS
  have hKEx13 : KeepExtra H m13 :=
    hKeepPres H m m13 hKEx ⟨_, by fperm hMem0⟩ ⟨_, hCore13⟩
  exact ⟨H, F, hLe, ⟨hKEx13, hOwnK13⟩, hEnv13⟩

/-- **Direct Compiled `lk_nested_state_destroy` Preservation (`lkNestedStateDestroySpec_pres`)**:
unwraps `"lk_nested_state_destroy"` from `lkIndNestedPre23 Γext Ψ ro` into real compiled
`lkNestedStateDestroySpec (st, 0#32, ())`, discharges it via `SfNestedStateOwned`, & re-enters! -/
theorem lkNestedStateDestroySpec_pres {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {rt envPtr st : BitVec 64} {lkenv' : LkEnv}
    {m : Mem 64} {K : Mem 64 → Prop}
    (hDen : den.denEnv m envPtr lkenv')
    (hOwned : SfNestedStateOwned den rt envPtr st m)
    (hCall : Env.InductiveNestedWp2.cCall0 (lkIndNestedPre23 Γext Ψ ro)
      "lk_nested_state_destroy" [i64, i32] (st, 0#32, ()) K m) :
    Env.InductiveNestedWp2.cCall0 (lkIndNestedPre23 Γext Ψ ro)
      "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
      (fun m' => K m' ∧ den.denEnv m' envPtr lkenv') m := by
  rcases hCall with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hDest, hQ1⟩ := lkIndNestedPre23_unwrap_nestedStateDestroy hc
  rcases hOwned with ⟨hstNe, ⟨R0, hm0⟩, hRbOk⟩
  dsimp only [lkNestedStateDestroySpec] at hDest
  rw [ite_eq_right hstNe] at hDest
  rcases hDest with ⟨rt0, R0', hm0', hRb⟩
  rw [ite_eq_left rfl] at hRb
  have hRtEq : rt0 = rt := sfCell64_agree hm0' hm0
  subst rt0
  have hRb' := hRbOk lkenv' hDen Q1 hRb
  refine ⟨fun () m' => Q1 () m' ∧ den.denEnv m' envPtr lkenv',
    lkIndNestedPre23_enter_nestedStateDestroy ?_,
    fun () m' ⟨hq1, hd'⟩ => ⟨hQ0 () m' (hQ1 () m' hq1), hd'⟩⟩
  dsimp only [lkNestedStateDestroySpec]
  rw [ite_eq_right hstNe]
  refine ⟨rt, R0, hm0, ?_⟩
  rw [ite_eq_left rfl]
  exact hRb'

/-- Concrete owned-declaration token for `decl'` returned by `lean__elim_nested_inductive_fn__run`
alongside live `SfNestedStateOwned den rt envPtr st`: guarantees `lkDecCoreSpec (rt, decl', ())`
drops `decl'` cleanly while preserving `den.denEnv · envPtr lkenv'` AND `SfNestedStateOwned st`! -/
@[expose] def SfOwnedIndDecl (den : Env.InductiveCicBridge.LkHeapDen)
    (rt envPtr st decl' : BitVec 64) (m : Mem 64) : Prop :=
  ∀ (lkenv' : LkEnv),
    den.denEnv m envPtr lkenv' →
    ∀ Q : Post [i32],
      lkDecCoreSpec (rt, decl', ()) m Q (fun _ _ _ _ => False) →
      lkDecCoreSpec (rt, decl', ()) m
        (fun r m' => Q r m' ∧ den.denEnv m' envPtr lkenv' ∧ SfNestedStateOwned den rt envPtr st m')
        (fun _ _ _ _ => False)

/-- Any null or tagged-scalar `decl'` alongside `SfNestedStateOwned` immediately inhabits
`SfOwnedIndDecl` via `lkDecCoreSpec_scalar_pres`! -/
theorem sfOwnedIndDecl_of_scalar {den : Env.InductiveCicBridge.LkHeapDen}
    {rt envPtr st decl' : BitVec 64} {m : Mem 64}
    (hSc : decl' = 0#64 ∨ isTaggedScalar decl' = true)
    (hSt : SfNestedStateOwned den rt envPtr st m) :
    SfOwnedIndDecl den rt envPtr st decl' m := fun lkenv' hDen _ hDec =>
  lkDecCoreSpec_mono_n _ _ _ _ _ _
    (lkDecCoreSpec_scalar_pres (P := fun mx => den.denEnv mx envPtr lkenv' ∧
      SfNestedStateOwned den rt envPtr st mx) hSc ⟨hDen, hSt⟩ hDec)
    fun _ _ ⟨hq, ⟨hd, hs⟩, _⟩ => ⟨hq, hd, hs⟩

/-- **Direct Compiled `lk_dec` Preservation (`lkNestedDecOwned_pres`)**:
unwraps `"lk_dec"` from `lkIndNestedPre23 Γext Ψ ro` into real compiled `lkDecCoreSpec`, discharges
it from `SfOwnedIndDecl`, and re-enters! -/
theorem lkNestedDecOwned_pres {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {rt envPtr st decl' : BitVec 64} {lkenv' : LkEnv}
    {m : Mem 64} {K : Mem 64 → Prop}
    (hDen : den.denEnv m envPtr lkenv')
    (hOwn : SfOwnedIndDecl den rt envPtr st decl' m)
    (hCall : Env.InductiveNestedWp2.cDec (lkIndNestedPre23 Γext Ψ ro) rt decl' K m) :
    Env.InductiveNestedWp2.cDec (lkIndNestedPre23 Γext Ψ ro) rt decl'
      (fun m' => K m' ∧ den.denEnv m' envPtr lkenv' ∧
        SfNestedStateOwned den rt envPtr st m') m := by
  rcases hCall with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hDec, hQ1⟩ := lkIndNestedPre23_unwrap_dec hc
  exact ⟨fun r m' => Q1 r m' ∧ den.denEnv m' envPtr lkenv' ∧ SfNestedStateOwned den rt envPtr st m',
    lkIndNestedPre23_enter_dec (hOwn lkenv' hDen Q1 hDec),
    fun r m' ⟨hq1, hd', hs'⟩ => ⟨hQ0 r m' (hQ1 r m' hq1), hd', hs'⟩⟩

/-! ## 4. Direct Compiled `lk_nested_state_new` & `elim_nested_inductive_fn__run` Walkers -/

/-- Minimal non-vacuous inner-body contract for the allocating sub-loops inside
`lkIndNestedPre23 Γext Ψ ro` (`lean__precheck_decl` leaves, `lk_nested_state_new` post-malloc
init tail, and `lean__elim_nested_inductive_fn__run` non-empty body when
`lkInductPhase1NonNested tys = true`). -/
structure SfNestedInner7 (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (rt pool envPtr declPtr opsPtr : BitVec 64)
    (lkenv : LkEnv) (tys : List LkInductiveType) : Prop where
  /-- Leaf callees of `lean__precheck_decl` (`lk_expr_check_structural` [in `Γext`],
  `lk_ind_check_no_nested_aux`, `lean__check_uniform_ind_occs`), guarded by the live
  `declPtr + 24#64` (`induct_types`) cell proved by `lkPrecheckDeclSpec`'s `lkFieldGetSpec 2`! -/
  precheck_leaves :
    ∀ {m0 : Mem 64},
      den.denEnv m0 envPtr lkenv → DenIndDecl m0 declPtr →
      (∃ ts Rts, (cell64 (declPtr + 24#64) ts ⋆ Rts) m0) →
      SfPrecheckLeafPres
        (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_expr_check_structural" ty2 [i32])
        (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_ind_check_no_nested_aux" ty3 [i32])
        (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lean__check_uniform_ind_occs" ty3 tyExpV)
        rt pool declPtr (fun m => den.denEnv m envPtr lkenv ∧ DenIndDecl m declPtr)
  /-- `lk_nested_state_new` allocation & initialization tail (OOM `st = 0#64` needs NO proof!). -/
  state_new_body :
    ∀ {m : Mem 64} {Q : Post ty1},
      den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      lkNestedStateNewSpec (lkIndNestedPreK 1 Γext Ψ ro)
        (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False) →
      lkNestedStateNewSpec (lkIndNestedPreK 1 Γext Ψ ro)
        (rt, pool, envPtr, declPtr, opsPtr, ()) m
        (fun (st, ()) m' => Q (st, ()) m' ∧
          (st ≠ 0#64 → den.denEnv m' envPtr lkenv ∧ SfNestedStateOwned den rt envPtr st m'))
        (fun _ _ _ _ => False)
  /-- Non-empty `lean__elim_nested_inductive_fn__run` body when `lkInductPhase1NonNested tys = true`
  (empty `ntSz = 0#64 → (false, 0#64, 2#32)` guard is already discharged unconditionally!). -/
  elim_run_nonempty :
    ∀ {st ntSz : BitVec 64} {Rsz : Mem 64 → Prop} {m : Mem 64} {Q : Post tyExpE},
      den.denEnv m envPtr lkenv → SfNestedStateOwned den rt envPtr st m →
      lkInductPhase1NonNested tys = true → ntSz ≠ 0#64 →
      (cell64 (st + 208#64) ntSz ⋆ Rsz) m →
      lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) (rt, st, ()) m Q (fun _ _ _ _ => False) →
      lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) (rt, st, ()) m
        (fun (okR, decl', errR, ()) m' =>
          Q (okR, decl', errR, ()) m' ∧ (okR = false → errR ≠ 0#32) ∧
          (okR = true → den.denEnv m' envPtr lkenv ∧ DenIndDecl m' decl' ∧
            SfOwnedIndDecl den rt envPtr st decl' m' ∧
            ∀ nn R, (cell64 (st + 184#64) nn ⋆ R) m' → nn = 0#64))
        (fun _ _ _ _ => False)

/-- **Direct Compiled `LkIndPhase1NestedWrapFaithful` Discharge
(`lkIndPhase1NestedWrapFaithful_compiled`)**:
discharges ALL `8/8` fields of `LkIndPhase1NestedWrapFaithful` directly on real compiled
`lkIndNestedPre23 Γext Ψ ro` (`lk_is_scalar`, `lk_decl_kind`, `lk_decl_induct_nparams`,
`lean__precheck_decl` via `lkPrecheckDeclSpec_pres`, `lk_nested_state_new`,
`lean__elim_nested_inductive_fn__run` walking `ntSz = 0` guard directly, `lk_dec` via
`lkNestedDecOwned_pres`, and `lk_nested_state_destroy` via `lkNestedStateDestroySpec_pres`)! -/
theorem lkIndPhase1NestedWrapFaithful_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : Env.InductiveCicBridge.LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lkenv : LkEnv} {tys : List LkInductiveType}
    (hInner : SfNestedInner7 Γext Ψ ro den DenIndDecl rt pool envPtr declPtr opsPtr lkenv tys) :
    LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den DenIndDecl
      (SfNestedStateOwned den rt envPtr) (SfOwnedIndDecl den rt envPtr)
      rt pool envPtr declPtr opsPtr lkenv tys where
  is_scalar_pres := fun hDen hDecl hCall =>
    lkIndNestedPre23_is_scalar_pres hDen hDecl hCall
  decl_kind_pres := fun hDen hDecl hCall =>
    lkIndNestedPre23_decl_kind_pres hDen hDecl hCall
  decl_nparams_pres := fun hDen hDecl hCall =>
    lkIndNestedPre23_decl_nparams_pres hDen hDecl hCall
  precheck_pres := by
    intro m K hDen hDecl ⟨Q0, hc, hQ0⟩
    obtain ⟨Q1, hPre, hQ1⟩ := lkIndNestedPre23_unwrap_precheck hc
    have hStM : SpecMono (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro)
        "lk_expr_check_structural" ty2 [i32]) := fun _ _ _ _ _ _ ⟨Q2, h2, hQ2⟩ hi =>
      ⟨Q2, h2, fun r m' hq => hi r m' (hQ2 r m' hq)⟩
    have hNnM : SpecMono (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro)
        "lk_ind_check_no_nested_aux" ty3 [i32]) := fun _ _ _ _ _ _ ⟨Q2, h2, hQ2⟩ hi =>
      ⟨Q2, h2, fun r m' hq => hi r m' (hQ2 r m' hq)⟩
    have hPre' : lkPrecheckDeclSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_expr_check_structural" ty2 [i32])
        (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_ind_check_no_nested_aux" ty3 [i32])
        (Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lean__check_uniform_ind_occs" ty3 tyExpV)
        (rt, pool, declPtr, ()) m
        (fun (ok, err, ()) m' =>
          Q1 (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
          den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr)
        (fun _ _ _ _ => False) := by
      by_cases hTs : ∃ ts Rts, (cell64 (declPtr + 24#64) ts ⋆ Rts) m
      · exact lkPrecheckDeclSpec_pres hStM hNnM (hInner.precheck_leaves hDen hDecl hTs)
          ⟨hDen, hDecl⟩ hPre
      · dsimp only [lkPrecheckDeclSpec] at hPre ⊢
        refine lkCps_mono lkObjTagSpec_mono_n
          (lkObjTagSpec_pres_ro (P := fun mx => mx = m) rfl hPre) ?_
        rintro ⟨k, ⟨⟩⟩ m1 ⟨h1, hm1, _⟩; subst hm1; dsimp only at h1 ⊢
        by_cases hk : k ≠ 6#32
        · rw [ite_eq_left hk] at h1 ⊢; exact ⟨h1, fun _ => by decide, hDen, hDecl⟩
        · rw [ite_eq_right hk] at h1
          rcases h1 with ⟨ts, Rts, hmTs, _⟩
          have h24 : declPtr + BitVec.ofNat 64 (8 + 8 * 2) = declPtr + 24#64 := rfl
          exact False.elim (hTs ⟨ts, Rts, h24 ▸ hmTs⟩)
    exact ⟨_, lkIndNestedPre23_enter_precheck hPre',
      fun ⟨ok, err, ⟨⟩⟩ m' ⟨hq1, herr, hd', hdc'⟩ =>
        ⟨hQ0 _ _ (hQ1 _ _ hq1), herr, hd', hdc'⟩⟩
  state_new_pres := by
    intro m K hDen hDecl ⟨Q0, hc, hQ0⟩
    obtain ⟨Q1, hNew, hQ1⟩ := lkIndNestedPre23_unwrap_nestedStateNew hc
    exact ⟨_, lkIndNestedPre23_enter_nestedStateNew (hInner.state_new_body hDen hDecl hNew),
      fun ⟨st, ⟨⟩⟩ m' ⟨hq1, hnn⟩ => ⟨hQ0 _ _ (hQ1 _ _ hq1), hnn⟩⟩
  elim_run_phase1 := by
    intro st m K hDen hSt hNN ⟨Q0, hc, hQ0⟩
    obtain ⟨Q1, hRun, hQ1⟩ := lkIndNestedPre23_unwrap_nestedRun hc
    have hRun' : lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) (rt, st, ()) m
        (fun (okR, decl', errR, ()) m' =>
          Q1 (okR, decl', errR, ()) m' ∧ (okR = false → errR ≠ 0#32) ∧
          (okR = true → den.denEnv m' envPtr lkenv ∧ DenIndDecl m' decl' ∧
            SfOwnedIndDecl den rt envPtr st decl' m' ∧
            ∀ nn R, (cell64 (st + 184#64) nn ⋆ R) m' → nn = 0#64))
        (fun _ _ _ _ => False) := by
      rcases hRun with ⟨ntSz, Rsz, hmSz, hBody⟩
      by_cases h0 : ntSz = 0#64
      · refine ⟨ntSz, Rsz, hmSz, ?_⟩
        rw [ite_eq_left h0] at hBody ⊢
        exact ⟨hBody, fun _ => by decide, fun ht => absurd ht (by decide)⟩
      · exact hInner.elim_run_nonempty hDen hSt hNN h0 hmSz ⟨ntSz, Rsz, hmSz, hBody⟩
    exact ⟨_, lkIndNestedPre23_enter_nestedRun hRun',
      fun ⟨okR, decl', errR, ⟨⟩⟩ m' ⟨hq1, herr, hok⟩ =>
        ⟨hQ0 _ _ (hQ1 _ _ hq1), herr, hok⟩⟩
  dec_pres := fun hDen hOwn hCall =>
    lkNestedDecOwned_pres hDen hOwn hCall
  state_destroy_pres := fun hDen hSt hCall =>
    lkNestedStateDestroySpec_pres hDen hSt hCall

end

/-! ## 5. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkNestedStateHdr128Mem
#assert_std3 lkNestedStateVecs192Mem
#assert_std3 lkNestedState320Mem
#assert_std3 sfNestedState320_to_region
#assert_std3 SfPrecheckLeafPres
#assert_std3 lkPrecheckDeclSpec_pres
#assert_std3 SfObjVecDestOk
#assert_std3 sfObjVecDestOk_of_empty
#assert_std3 SfDecSlotOk
#assert_std3 sfDecSlotOk_of_scalar
#assert_std3 SfNestedStateOwned
#assert_std3 sfNestedStateOwned_of_clean320
#assert_std3 lkNestedStateDestroySpec_pres
#assert_std3 SfOwnedIndDecl
#assert_std3 sfOwnedIndDecl_of_scalar
#assert_std3 lkNestedDecOwned_pres
#assert_std3 SfNestedInner7
#assert_std3 lkIndPhase1NestedWrapFaithful_compiled
