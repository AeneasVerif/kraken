/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Decode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Positive Acceptance WP for `def P0 : Sort 1 := Sort 0` (`SingleFile/FullWpDefP0`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` / `0` `Env.Cert` imports,
`set_option framecalc.check true`, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):

Executes `sfStreamDefP0` (`71` B flat `LKSF` stream encoding `def P0 : Sort 1 := Sort 0`) through
ALL 5 stages of the real canonical `sfCanonΓ` environment (`L1` → `L1b` → `L2` SCC → `L3a` → `L3b`)
for BOTH standard `lkSfRtLiveMod` (x86-64) and SWAR `lkSfRtLiveSwarMod` (AArch64), and BOTH
Plain (`modeV = false`) and Mode-V (`modeV = true`), proving:
- **Phase C (`sf_check_file_defP0`)**: `lk_env_init` → `lk_tc_state_init` →
`lean__check_constant_val`
  (`lk_tc_check(Sort 1) = Sort 2`, `lk_tc_ensure_sort`) → `lean__check_val_has_type`
  (`lk_tc_check(Sort 0) = Sort 1'`, `lk_tc_is_def_eq(Sort 1', Sort 1) = 1`) → `lk_env_add_const` →
  `lk_tc_state_destroy` (grows `del_stack: 0 → 16`, clears 2-slot `infer_type_chk` + 1-slot
  `defeq_success`) → `lk_env_destroy` (clears 1-slot `env`, returning all 8 `SfDefP0Objs` to `rc =
  1`).
- **Phase D (`sf_check_arena_native_defP0`)**: combines `sf_decode_defP0` + `sf_check_file_defP0` +
  `sfDecGen_free_defP0_decl` (`liveObjs: 8 → 0`) + `lk_rt_destroy` (frees `del_stack`) to prove
  **exact `rc = 0#64`** (when `slabPtr ≠ 0 ∧ filePtr ≠ 0`, and fail-closed `15#64`/`13#64` if null)
  with **zero leaked objects**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Check

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Helpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Decode
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpDefP0Check leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ

/-! ## 1. Decidable Data-Word, Hash, & `AllocMap` Helpers -/

@[expose] def sfLv2Data : BitVec 64 := lkLevelSuccData sfLv1Data
@[expose] def sfSort2Data : BitVec 64 := lkExprSortData sfLv2Data

@[expose] def sfSlotI1 : Nat :=
  (Runtime.ProofsContainers.lkHashU64 ((lkDataHash sfSort1Data).setWidth 64) &&& 15#64).toNat

@[expose] def sfSlotJ : Nat :=
  (Runtime.ProofsContainers.lkHashPair ((lkDataHash sfSort1Data).setWidth 64)
    ((lkDataHash sfSort1Data).setWidth 64) &&& 15#64).toNat

theorem sfSlotI1_lt : sfSlotI1 < 16 := by decide
theorem sfSlotJ_lt : sfSlotJ < 16 := by decide
theorem sfSort1_hash_ne_sort0 : lkDataHash sfSort1Data ≠ lkDataHash sfSort0Data := by decide
theorem sfSort1_hash_ule_self :
    (lkDataHash sfSort1Data).ule (lkDataHash sfSort1Data) = true := by decide

theorem sf_noWrap_add_ne_zero {p : BitVec 64} {off cap : Nat}
    (hoff : 0 < off) (hlt : off < cap) (hnw : p.toNat + cap ≤ 2 ^ 64) :
    p + BitVec.ofNat 64 off ≠ 0#64 := fun hz => by
  have htn := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
  omega

theorem sf_sep_top {P R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ R) m) :
    (P ⋆ fun _ => True) m :=
  sep_mono_r (fun _ _ => trivial) h

theorem sf_noOom {mh : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {k sz : Nat} (m : Mem 64) (hb : SfHeapBudget1 regs live k) (hk : 1 ≤ k) (hsz : sz ≤ 2048)
    (hm : ∃ R, (MultiHeapInv mh regs live ⋆ R) m) : ¬ MultiMayOom regs sz :=
  let ⟨_, h⟩ := hm
  sfHeapBudget1_not_multiMayOom h (sfHeapBudget1_mono (k1 := 1) hk hb) hsz

theorem sf_noOom_assoc {mh : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {P R : Mem 64 → Prop} {m : Mem 64} {k sz : Nat} (hb : SfHeapBudget1 regs live k) (hk : 1 ≤ k)
    (hsz : sz ≤ 2048) (hm : (MultiHeapInv mh regs live ⋆ P ⋆ R) m) : ¬ MultiMayOom regs sz := by
  rw [Std.ExtHashMap.sep_assoc] at hm
  exact sfHeapBudget1_not_multiMayOom hm (sfHeapBudget1_mono (k1 := 1) hk hb) hsz

theorem sf_defP0_lv1_ne_s1 {o : SfDefP0Objs} {live : AllocMap} (hl : o.LiveIn live) :
    o.lv1 ≠ o.s1 := fun heq => by
  have h := hl.2.2.2.2.2.1
  rw [heq] at h
  unfold AllocMap.erase at h; simp at h

theorem sf_allocMap_erase_insert_eq {A : AllocMap} {p : BitVec 64} {c : Nat}
    (hnone : A p = none) : AllocMap.erase (AllocMap.insert A p c) p = A :=
  sf_allocMap_erase_insert_self A c hnone

theorem sf_allocMap_none_of_insert {A : AllocMap} {p q : BitVec 64} {c : Nat}
    (h : (AllocMap.insert A p c) q = none) : A q = none ∧ q ≠ p := by
  dsimp only [AllocMap.insert] at h
  by_cases hqp : q = p
  · subst hqp; simp at h
  · simp only [hqp, ↓reduceIte] at h; exact ⟨h, hqp⟩

theorem sf_allocMap_erase_insert_ne {L : AllocMap} {a b : BitVec 64} {c : Nat} (hne : a ≠
  b) :
    AllocMap.erase (AllocMap.insert L a c) b = AllocMap.insert (AllocMap.erase L b) a c := by
  funext q; dsimp only [AllocMap.erase, AllocMap.insert]
  by_cases h1 : q = b
  · subst h1; simp only [↓reduceIte, hne.symm]
  · simp only [h1, ↓reduceIte]

theorem sf_hdr_rc_eq_inc2 :
    lkIncRcN (lkIncRcN (lkMkCtorHdr 3 1 8) 1) 1 = { lkMkCtorHdr 3 1 8 with rc := 3#32 } := by
  decide

theorem sf_hdr_rc_dec3 :
    lkDecRc1 { lkMkCtorHdr 3 1 8 with rc := 3#32 } = lkIncRcN (lkMkCtorHdr 3 1 8) 1 := by
  decide

theorem sf_hdr_rc_dec2 :
    lkDecRc1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) = lkMkCtorHdr 3 1 8 := by
  decide

theorem sf_hdr_lv1_dec2 :
    lkDecRc1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) = lkMkCtorHdr 1 1 8 := by
  decide

theorem sf_hdr_nm_dec2 :
    lkDecRc1 (lkIncRcN (lkMkCtorHdr 1 2 8) 1) = lkMkCtorHdr 1 2 8 := by
  decide

theorem sf_hdr_decl_dec2 :
    lkDecRc1 (lkIncRcN (lkMkCtorHdr 1 1 0) 1) = lkMkCtorHdr 1 1 0 := by
  decide

theorem sf_cval_other_shift :
    ((lkIncRcN (lkMkCtorHdr 3 1 8) 1).other.setWidth 64 <<< 3 : BitVec 64) = 8#64 := by decide

theorem sf_sort_other_shift :
    ((lkMkCtorHdr 3 1 8).other.setWidth 64 <<< 3 : BitVec 64) = 8#64 := by decide

theorem sf_lv_other_shift :
    ((lkIncRcN (lkMkCtorHdr 1 1 8) 1).other.setWidth 64 <<< 3 : BitVec 64) = 8#64 := by decide

theorem sf_lv1_other_shift :
    ((lkMkCtorHdr 1 1 8).other.setWidth 64 <<< 3 : BitVec 64) = 8#64 := by decide

theorem sf_em_empty_slots_set_mem {i : Nat} {e : LkExprMapEntryVal}
    {x : LkExprMapEntryVal} (hx : x ∈ (List.replicate 16 LkExprMapEntryVal.empty).set i e) :
    x = LkExprMapEntryVal.empty ∨ x = e := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  by_cases hki : k = i
  · subst hki; rw [List.getElem_set_self (by simp; simp at hk; exact hk)]; exact Or.inr rfl
  · rw [List.getElem_set_ne (Ne.symm hki), List.getElem_replicate]; exact Or.inl rfl

/-! ## 2. Phase C1: `lean__check_constant_val` on `P0 : Sort 1` -/

theorem sf_check_cval_defP0 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB)
    {rt env st ctx ops pChk pEs pProp pDeq pInd ngPfx : BitVec 64}
    {o : SfDefP0Objs} {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i32]}
    (hrt : rt ≠ 0#64) (henv : env ≠ 0#64) (hst : st ≠ 0#64) (hctx : ctx ≠ 0#64) (hops : ops ≠ 0#64)
    (hops48 : ops + 48#64 ≠ 0#64) (hpChk : pChk ≠ 0#64) (hpEs : pEs ≠ 0#64)
    (hChkA : ro.codeAddr "lk_sf_ad_check" = some pChk)
    (hEsA : ro.codeAddr "lk_sf_ad_ensure_sort" = some pEs)
    (hwfO : o.Wf) (hlv1NeS1 : o.lv1 ≠ o.s1)
    (hlo10 : rm.liveObjs = 10) (hbud : SfHeapBudget1 regs live 40)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
           lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
           sfTcStateMem st rt 0#64 env ngPfx 0#64
             0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
             0#64 0#64 0#64 0#64 0#64 0#64 (sfEnvVerTag env 0#64) ⋆
           sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆
           sfAdOpsMem ops pChk pEs pProp pDeq pInd ctx 0#32 0#32 ⋆
           LeanObjHdr.bytesRep.atPtr o.cval (lkMkCtorHdr 0 3 0) ⋆
           cell64 (o.cval + 8#64) o.nm ⋆ cell64 (o.cval + 16#64) 1#64 ⋆
             cell64 (o.cval + 24#64) o.s1 ⋆
           LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
           cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
           LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆
           cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆ R) m)
    (hK : ∀ (lv2 s2 chkEs : BitVec 64) (lv2Cap s2Cap chkAlloc : Nat)
            (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom regs regs' →
      lv2 ≠ 0#64 → isTaggedScalar lv2 = false → 24 ≤ lv2Cap → lv2Cap = allocCap 24 →
        live lv2 = none →
      s2 ≠ 0#64 → isTaggedScalar s2 = false → 24 ≤ s2Cap → s2Cap = allocCap 24 →
        (live.insert lv2 lv2Cap) s2 = none →
      chkEs ≠ 0#64 → chkEs.toNat % 16 = 0 → 384 ≤ chkAlloc → chkAlloc = allocCap 384 →
      ((live.insert lv2 lv2Cap).insert s2 s2Cap) chkEs = none →
      let live' := ((live.insert lv2 lv2Cap).insert s2 s2Cap).insert chkEs chkAlloc
      let es1 := (List.replicate 16 LkExprMapEntryVal.empty).set sfSlotI1
        ⟨o.s1, s2, lkDataHash sfSort1Data, 1#32⟩
      SfHeapBudget1 regs' live' 36 →
      (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt { rm with liveObjs := 12 } ⋆
       lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
       sfTcStateMem st rt 0#64 env ngPfx 0#64
         chkEs 16#64 1#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         0#64 0#64 0#64 0#64 0#64 0#64 (sfEnvVerTag env 0#64) ⋆
       lkExprMapBufFoot chkEs 16#64 es1 chkAlloc ⋆
       sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆
       sfAdOpsMem ops pChk pEs pProp pDeq pInd ctx 0#32 0#32 ⋆
       LeanObjHdr.bytesRep.atPtr o.cval (lkMkCtorHdr 0 3 0) ⋆
       cell64 (o.cval + 8#64) o.nm ⋆ cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆
       LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
       cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
       LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆
       LeanObjHdr.bytesRep.atPtr lv2 (lkMkCtorHdr 1 1 8) ⋆
       cell64 (lv2 + 8#64) o.lv1 ⋆ cell64 (lv2 + 16#64) sfLv2Data ⋆
         region (lv2 + 24#64) (lv2Cap - 24) ⋆
       LeanObjHdr.bytesRep.atPtr s2 (lkMkCtorHdr 3 1 8) ⋆
       cell64 (s2 + 8#64) lv2 ⋆ cell64 (s2 + 16#64) sfSort2Data ⋆ region (s2 + 24#64) (s2Cap - 24) ⋆
       R) m' →
      Q (true, 0#32, ()) m') :
    let Ψ3b := sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
    sfCheckConstantValSortSpec Ψ3b (rt, 0#64, env, o.cval, 1#32, ops,
      ()) m Q (fun _ _ _ _ => False) := by
  intro Ψ3b
  rcases hwfO with ⟨_, _, _, _, _, _, _, _, hcvNe, hnsCv, _, _, hnmNe, _, _, _, _, _, _, _,
    hlv1Ne, hnsLv1, _, _, hs1Ne, hnsS1, _, _, _, _, _, _⟩
  let Frest : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.cval (lkMkCtorHdr 0 3 0) ⋆
    cell64 (o.cval + 8#64) o.nm ⋆ cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆ R
  let StRest : Mem 64 → Prop :=
    sfNameGenMem (st + 24#64) ngPfx 0#64 ⋆
    lkExprMapHdrMem (st + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (st + 112#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (st + 160#64) 0#64 0#64 0#64 ⋆ lkExprPsetHdrMem (st + 184#64) 0#64 0#64 0#64
  refine ⟨hrt, henv, hcvNe, hnsCv, hops, pChk, pEs, o.nm, o.s1, _, hpChk, hpEs,
    by unfold sfAdOpsMem at hm; framecalc using hm, ?_⟩
  -- 1. `lk_check_name` (empty env)
  refine ⟨henv, hnmNe, 0#64, 0#64, 0#64, 256#32, 0#32, 0#64, 0#64, 0#64, _,
    by framecalc using hm, rfl, rfl, ?_⟩
  -- 2. `lk_expr_check_structural` on `o.s1` (`Sort lv1`, `lv1 = Succ 0`)
  refine ⟨hrt, hs1Ne, hnsS1, regs, live, lkMkCtorHdr 3 1 8, o.lv1, sfSort1Data,
    lkRtMetaMem rt rm ⋆ lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
    sfTcStateMem st rt 0#64 env ngPfx 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 (sfEnvVerTag env 0#64) ⋆
    sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆
    sfAdOpsMem ops pChk pEs pProp pDeq pInd ctx 0#32 0#32 ⋆ Frest,
    sfHeapBudget1_mono (k1 := 4) (by decide) hbud, by decide, by decide, by decide, by decide,
      by decide, ?_⟩
  rw [ite_eq_right (fun h => by rw [h] at hnsLv1; simp [isTaggedScalar] at hnsLv1)]
  refine ⟨hlv1Ne, hlv1NeS1, hnsLv1, lkMkCtorHdr 1 1 8, sfLv1Data,
    by decide, by decide, by decide, by decide, by decide,
    by dsimp only [Frest]; framecalc using hm, fun regs1 m1 hg1 hm1 => ?_⟩
  -- 3. `lk_check_no_mvar_no_fvar` + `lk_check_no_loose_bvars` on `o.s1`
  refine ⟨rfl, hs1Ne, hnsS1, lkMkCtorHdr 3 1 8, sfSort1Data, _, by decide, by decide, by decide,
    by decide, by framecalc using hm1, rfl,
    hs1Ne, hnsS1, lkMkCtorHdr 3 1 8, sfSort1Data, _, by decide, by decide, by decide,
    by decide, by framecalc using hm1, rfl, ?_⟩
  have hbud1 : SfHeapBudget1 regs1 live 40 := sfHeapBudget1_same hbud hg1
  -- 4. `lean__add_decl_tc_check` (`lk_sf_ad_check` on `o.s1`)
  refine ⟨pChk, ctx, 0#32, _, by unfold sfAdOpsMem at hm1; framecalc using hm1, fun mw1 hmw1 => ?_⟩
  refine sfAdCodeSpec_of_cb modeV ro (f := lk_sf_ad_check) (by simp [lkSfAdCbSrc_fns]) hChkA
    (sfCanonΓ3bPre_has_ad_check deps api hL2Sub modeV ro hL1Le hndRt hfl hsc) ?_
  have hno120 : ¬ MultiMayOom regs1 120 :=
    sf_noOom mw1 hbud1 (by decide) (by decide) ⟨_, by framecalc using hmw1⟩
  let Fops1 : Mem 64 → Prop :=
    cell64 ops pChk ⋆ cell64 (ops + 8#64) pEs ⋆ cell64 (ops + 16#64) pProp ⋆
    cell64 (ops + 24#64) pDeq ⋆ cell64 (ops + 32#64) pInd ⋆ cell64 (ops + 40#64) ctx ⋆
    cell (t := i32) (ops + 52#64) 0#32
  let EnvRest : Mem 64 → Prop :=
    lkEnvStructMem env 0#64 0#64 0#64 0#64 256#32 0#32 ⋆ cell64 (env + 48#64) 0#64 ⋆
      cell64 (env + 56#64) 0#64
  refine ⟨hctx, henv, hops48, st, 0#64, 0#64, 0#64, 0#32, 0#32, rt, 0#64, 0#64, regs1, live, 0#32,
    lkRtMetaMem rt rm ⋆ EnvRest ⋆ StRest ⋆ lkExprMapHdrMem (st + 40#64) 0#64 0#64 0#64 ⋆ Fops1 ⋆
    LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆ cell64 (o.s1 + 8#64) o.lv1 ⋆
      cell64 (o.s1 + 16#64) sfSort1Data ⋆
    LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆ cell64 (o.lv1 + 8#64) 1#64 ⋆
      cell64 (o.lv1 + 16#64) sfLv1Data ⋆ Frest,
    hst, hno120,
    by
      unfold sfTcStateMem lkEnvFullMem at hmw1; dsimp only [EnvRest, StRest, Fops1,
        Frest] at hmw1 ⊢; framecalc using hmw1,
    fun tc regs2 tcCap m2 hg2 htcNe htcGe htcCap hnoneTc hm2 => ?_⟩
  have hbud2 : SfHeapBudget1 regs2 (live.insert tc tcCap) 39 :=
    sfHeapBudget1_alloc_small (p := tc) hbud1 hg2 (htcCap ▸ sf_allocCap_le_2048 (by decide))
  simp only [↓reduceIte] at hm2
  -- Inside `sfTcCheckSortSpec`: `o.s1` (`Sort lv1`)
  refine ⟨hnsS1, by decide, st, rt, 0#64, env, 0#64, 0#64, 0#64, 4096#64, 100000000#64,
    lkMkCtorHdr 3 1 8, o.lv1, sfSort1Data,
    sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆ MultiHeapInv rt regs2 (live.insert tc tcCap) ⋆
    sfLocalCtxMem (tc + 8#64) 1#64 0#64 0#64 ⋆ cell (t := i32) (tc + 32#64) 1#32 ⋆
      cell (t := i32) (tc + 36#64) 0#32 ⋆
    cell (t := i32) (tc + 76#64) 0#32 ⋆ cell64 (tc + 80#64) 0#64 ⋆ cell64 (tc + 88#64) 0#64 ⋆
      cell64 (tc + 96#64) 0#64 ⋆
    cell64 (tc + 104#64) 0#64 ⋆ cell64 (tc + 112#64) (128#64 * 1024#64 * 1024#64) ⋆
    region (tc + 120#64) (tcCap - 120) ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆
    lkRtMetaMem rt rm ⋆ EnvRest ⋆ StRest ⋆ lkExprMapHdrMem (st + 40#64) 0#64 0#64 0#64 ⋆ Fops1 ⋆
    LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆ cell64 (o.lv1 + 8#64) 1#64 ⋆
      cell64 (o.lv1 + 16#64) sfLv1Data ⋆ Frest,
    henv, by decide, by decide, by decide, by decide, by decide,
    by
      unfold sfTcMem sfKernelDiagMem at hm2; simp only [BitVec.add_assoc] at hm2; framecalc using
        hm2,
    fun m2a hm2a => ?_⟩
  -- `sfExprMapFindMissSpec`: empty map (`cap = 0`)
  refine ⟨0#64, 0#64, 0#64, _, by framecalc using hm2a, ?_⟩
  rw [ite_eq_left (Or.inl rfl)]
  refine ⟨rfl, ?_⟩
  -- `sfLevelCheckStructuralSimpleSpec` on `o.lv1` (`Succ 0`)
  dsimp only [sfLevelCheckStructuralSimpleSpec]
  rw [ite_eq_right (fun h => by rw [h] at hnsLv1; simp [isTaggedScalar] at hnsLv1)]
  refine ⟨hrt, hlv1Ne, hnsLv1, regs2, live.insert tc tcCap, lkMkCtorHdr 1 1 8, sfLv1Data, _,
    sfHeapBudget1_mono (k1 := 3) (by decide) hbud2, by decide, by decide, by decide, by decide,
      by decide,
    by framecalc using hm2a, fun regs3 m3 hg3 hm3 => ?_⟩
  have hbud3 : SfHeapBudget1 regs3 (live.insert tc tcCap) 39 := sfHeapBudget1_same hbud2 hg3
  refine ⟨rfl, ?_⟩
  -- `lkIncSpec` on `o.lv1` (`rc: 1 → 2`)
  dsimp only [lkIncSpec]; rw [ite_eq_right (by simp [hlv1Ne, hnsLv1])]
  refine ⟨lkMkCtorHdr 1 1 8, _, by framecalc using hm3, fun m3a hm3a => ?_⟩
  -- `lkLevelMkSuccSpec` on `o.lv1` -> allocates `lv2`
  have hlv1At : lkLevelDataAt o.lv1 sfLv1Data m3a := by
    dsimp [lkLevelDataAt]; rw [ite_eq_right (by simp [hnsLv1])]
    exact ⟨lkIncRcN (lkMkCtorHdr 1 1 8) 1, _, by
      rw [sf_lv_other_shift,
        BitVec.add_assoc]; framecalc using hm3a⟩
  refine ⟨sfLv1Data, hlv1At, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨regs3, live.insert tc tcCap, rm, _, by framecalc using hm3a,
    fun m1 hoom hm1 => absurd hoom (sf_noOom_assoc hbud3 (by decide) (by decide) hm1),
    fun lv2 m4 hlv2 => by
      rcases hlv2 with ⟨regs4, lv2Cap, hg4, hlv2Ne, _, hnsLv2, hlv2Ge, hlv2Cap, hnoneLv2, hm4⟩
      have hbud4 : SfHeapBudget1 regs4 ((live.insert tc tcCap).insert lv2 lv2Cap) 38 :=
        sfHeapBudget1_alloc_small (p := lv2) hbud3 hg4 (hlv2Cap ▸ sf_allocCap_le_2048 (by decide))
      rw [sf_liveObjs_add1 (by omega), hlo10] at hm4
      -- `lkExprMkSortSpec` on `lv2` -> allocates `s2`
      have hlv2At : lkLevelDataAt lv2 sfLv2Data m4 := by
        dsimp [lkLevelDataAt]; rw [ite_eq_right (by simp [hnsLv2])]
        exact ⟨lkMkCtorHdr 1 1 8, _, by
          unfold sfLv2Data; rw [sf_lv1_other_shift,
            BitVec.add_assoc]; framecalc using hm4⟩
      refine ⟨hlv2Ne, sfLv2Data, regs4, (live.insert tc tcCap).insert lv2 lv2Cap,
        { rm with liveObjs := 11 }, _,
        hlv2At, by framecalc using hm4,
        fun m1 hoom hm1 => absurd hoom (sf_noOom_assoc hbud4 (by decide) (by decide) hm1),
        fun s2 m5 hs2 => by
          rcases hs2 with ⟨regs5, s2Cap, hg5, hs2Ne, _, hnsS2, hs2Ge, hs2Cap, hnoneS2, hm5⟩
          have hbud5 : SfHeapBudget1 regs5 (((live.insert tc tcCap).insert lv2 lv2Cap).insert s2
            s2Cap) 37 :=
            sfHeapBudget1_alloc_small (p := s2) hbud4 hg5 (hs2Cap ▸ sf_allocCap_le_2048 (by decide))
          rw [sf_liveObjs_add1 (by dsimp only; omega)] at hm5
          -- `Or.inl` (`sfExprMapInsert0Spec`): allocates `chkEs` (`384 B`), incs `o.s1` (`1→2`) and
          -- `s2` (`1→2`)
          refine ⟨hs2Ne, Or.inl ⟨regs5, ((live.insert tc tcCap).insert lv2 lv2Cap).insert s2 s2Cap,
            _,
            lkMkCtorHdr 3 1 8, sfSort1Data, fun _ => True,
            sf_noOom m5 hbud5 (by decide) (by decide) ⟨_, by framecalc using hm5⟩,
            by framecalc using hm5,
            sf_sep_top (by rw [sf_sort_other_shift, BitVec.add_assoc]; framecalc using hm5),
            fun chkEs regs6 chkAlloc m6 hg6 hchkNe hchkAl hchkGe hchkCap hchkFit hnoneChk hm6 =>
              ?_⟩⟩
          have hbud6 : SfHeapBudget1 regs6 ((((live.insert tc tcCap).insert lv2 lv2Cap).insert s2
            s2Cap).insert chkEs chkAlloc) 36 :=
            sfHeapBudget1_alloc_small (p :=
              chkEs) hbud5 hg6 (hchkCap ▸ sf_allocCap_le_2048 (by decide))
          refine ⟨sf_sep_top (by rw [sf_sort_other_shift, BitVec.add_assoc]; framecalc using hm6),
            ?_⟩
          unfold lkIncSpec; dsimp only; rw [ite_eq_right (by simp [hs1Ne, hnsS1])]
          refine ⟨lkMkCtorHdr 3 1 8, _, by framecalc using hm6, fun m6a hm6a => ?_⟩
          rw [ite_eq_right (by simp [hs2Ne, hnsS2])]
          refine ⟨lkMkCtorHdr 3 1 8, _, by framecalc using hm6a, fun m6b hm6b => ?_⟩
          refine ⟨_, by framecalc using hm6b, fun m7 hm7 => ?_⟩
          refine ⟨by decide, _, by framecalc using hm7, fun m7a hm7a => ?_⟩
          -- Exit `sfAdCheckSortSpec`: free `tc` and restore `live'`
          have ⟨hlv2_none, hlv2_tc⟩ := sf_allocMap_none_of_insert hnoneLv2
          have ⟨hs2_none1, hs2_lv2⟩ := sf_allocMap_none_of_insert hnoneS2
          have ⟨hs2_none, hs2_tc⟩ := sf_allocMap_none_of_insert hs2_none1
          have ⟨hck_none2, hck_s2⟩ := sf_allocMap_none_of_insert hnoneChk
          have ⟨hck_none1, hck_lv2⟩ := sf_allocMap_none_of_insert hck_none2
          have ⟨hck_none, hck_tc⟩ := sf_allocMap_none_of_insert hck_none1
          have hliveTc : ((((live.insert tc tcCap).insert lv2 lv2Cap).insert s2 s2Cap).insert chkEs
            chkAlloc) tc = some tcCap := by
            simp only [AllocMap.insert, hck_tc.symm, hs2_tc.symm, hlv2_tc.symm, ↓reduceIte]
          have herTc : AllocMap.erase ((((live.insert tc tcCap).insert lv2 lv2Cap).insert s2
            s2Cap).insert chkEs chkAlloc) tc =
              ((live.insert lv2 lv2Cap).insert s2 s2Cap).insert chkEs chkAlloc := by
            rw [sf_allocMap_erase_insert_ne hck_tc, sf_allocMap_erase_insert_ne hs2_tc,
                sf_allocMap_erase_insert_ne hlv2_tc, sf_allocMap_erase_insert_eq hnoneTc]
          refine ⟨hs2Ne, 0#64, 0#64, 0#64, 0#64, 4096#64, 100000000#64 - 1#64, 1#32, 0#32, 0#32,
            0#64, 128#64 * 1024#64 * 1024#64, regs6,
            (((live.insert tc tcCap).insert lv2 lv2Cap).insert s2 s2Cap).insert chkEs chkAlloc, _,
              hliveTc,
            by unfold sfTcMem sfKernelDiagMem; simp only [BitVec.add_assoc]; framecalc using hm7a,
            fun regs7 m8 hg7 hm8 => ?_⟩
          rw [herTc] at hm8
          have hbud7 : SfHeapBudget1 regs7 (((live.insert lv2 lv2Cap).insert s2 s2Cap).insert chkEs
            chkAlloc) 36 :=
            herTc ▸ sfHeapBudget1_erase hbud6 hg7
          refine ⟨hs2Ne, _, by framecalc using hm8, rfl, ?_⟩
          -- 5. `lean__add_decl_tc_ensure_sort` (`lk_sf_ad_ensure_sort` on `s2`: `rc: 2 → 3`)
          refine ⟨pEs, ctx, 0#32, _, by dsimp only [Fops1] at hm8; framecalc using hm8,
            fun mw2 hmw2 => ?_⟩
          refine sfAdCodeSpec_of_cb modeV ro (f :=
            lk_sf_ad_ensure_sort) (by simp [lkSfAdCbSrc_fns]) hEsA
            (sfCanonΓ3bPre_has_ad_ensure_sort deps api hL2Sub modeV ro hL1Le hndRt (by omega) (by
              omega)) ?_
          refine ⟨hctx, henv, hops48, hs2Ne, hnsS2, st, 0#64, 0#64, 0#64, 0#32, 0#32, rt, 0#64,
            0#64,
            regs7, ((live.insert lv2 lv2Cap).insert s2 s2Cap).insert chkEs chkAlloc,
            lkIncRcN (lkMkCtorHdr 3 1 8) 1, 0#32, _, hst,
            sf_noOom mw2 hbud7 (by decide) (by decide) ⟨_, by framecalc using hmw2⟩,
            by decide, by framecalc using hmw2, fun regs8 m9 hg8 hm9 => ?_⟩
          have hbud8 := sfHeapBudget1_same hbud7 hg8
          rw [sf_hdr_rc_eq_inc2] at hm9
          refine ⟨hs2Ne, _, by framecalc using hm9, rfl, ?_⟩
          -- 6. Two `lk_dec(s2)` non-freeing: `rc: 3 → 2 → 1`
          refine show lkDecCoreSpec (rt, s2, ()) m9 _ (fun _ _ _ _ => False) from Or.inr (by
            dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right (by simp [hs2Ne, hnsS2])]
            refine ⟨{ lkMkCtorHdr 3 1 8 with rc := 3#32 }, _, by decide, by framecalc using hm9,
              fun m9a hm9a => ?_⟩
            rw [sf_hdr_rc_dec3] at hm9a
            refine show lkDecCoreSpec (rt, s2, ()) m9a _ (fun _ _ _ _ => False) from Or.inr (by
              dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right (by simp [hs2Ne, hnsS2])]
              refine ⟨lkIncRcN (lkMkCtorHdr 3 1 8) 1, _, by decide, by framecalc using hm9a,
                fun m10 hm10 => ?_⟩
              rw [sf_hdr_rc_dec2] at hm10
              have hnoneS2' : (live.insert lv2 lv2Cap) s2 = none := by
                rw [sf_allocMap_insert_ne _ _ hs2_lv2]; exact hs2_none
              have hnoneChk' : ((live.insert lv2 lv2Cap).insert s2 s2Cap) chkEs = none := by
                rw [sf_allocMap_insert_ne _ _ hck_s2,
                  sf_allocMap_insert_ne _ _ hck_lv2]; exact hck_none
              refine hK lv2 s2 chkEs lv2Cap s2Cap chkAlloc regs8 m10
                (sf_geom_trans hg1 (sf_geom_trans hg2 (sf_geom_trans hg3 (sf_geom_trans hg4
                  (sf_geom_trans hg5 (sf_geom_trans hg6 (sf_geom_trans hg7 hg8)))))))
                hlv2Ne hnsLv2 hlv2Ge hlv2Cap hlv2_none
                hs2Ne hnsS2 hs2Ge hs2Cap hnoneS2'
                hchkNe hchkAl hchkGe hchkCap hnoneChk' hbud8 ?_
              unfold sfTcStateMem lkEnvFullMem sfAdOpsMem
              unfold sfLv2Data sfSort2Data sfSlotI1
              framecalc using hm10))⟩⟩

/-! ## 3. Phase C2: `lean__check_val_has_type` on `Sort 0 : Sort 1` -/

theorem sf_check_val_has_type_defP0_step2 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB)
    {rt env st ctx ops pChk pEs pProp pDeq pInd ngPfx chkEs s2 lv1' s1' : BitVec 64}
    {chkAlloc lv1'Cap s1'Cap i2 : Nat} {o : SfDefP0Objs}
    {regs6 : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {R : Mem 64 → Prop} {m7 : Mem 64} {Q : Post [.bool, i32]}
    (henv : env ≠ 0#64) (hst : st ≠ 0#64) (hctx : ctx ≠ 0#64) (hops48 : ops + 48#64 ≠ 0#64)
    (hDeqA : ro.codeAddr "lk_sf_ad_is_def_eq" = some pDeq)
    (hnsLv1 : isTaggedScalar o.lv1 = false)
    (hs1Ne : o.s1 ≠ 0#64) (hnsS1 : isTaggedScalar o.s1 = false)
    (hnsLv1' : isTaggedScalar lv1' = false)
    (hs1'Ne : s1' ≠ 0#64) (hnsS1' : isTaggedScalar s1' = false)
    (hbud6 : SfHeapBudget1 regs6 ((live.insert lv1' lv1'Cap).insert s1' s1'Cap) 33)
    (hm7 :
      let es2 := ((List.replicate 16 LkExprMapEntryVal.empty).set sfSlotI1
        ⟨o.s1, s2, lkDataHash sfSort1Data, 1#32⟩).set i2
        ⟨o.s0, s1', lkDataHash sfSort0Data, 1#32⟩
      (MultiHeapInv rt regs6 ((live.insert lv1' lv1'Cap).insert s1' s1'Cap) ⋆
       lkRtMetaMem rt { rm with liveObjs := 14 } ⋆
       lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
       sfTcStateMem st rt 0#64 env ngPfx 0#64
         chkEs 16#64 (1#64 + 1#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         0#64 0#64 0#64 0#64 0#64 0#64 (sfEnvVerTag env 0#64) ⋆
       lkExprMapBufFoot chkEs 16#64 es2 chkAlloc ⋆
       sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆
       sfAdOpsMem ops pChk pEs pProp pDeq pInd ctx 0#32 0#32 ⋆
       cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆
       LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
       cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
       LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆
       LeanObjHdr.bytesRep.atPtr o.s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       cell64 (o.s0 + 8#64) 1#64 ⋆ cell64 (o.s0 + 16#64) sfSort0Data ⋆
       LeanObjHdr.bytesRep.atPtr lv1' (lkMkCtorHdr 1 1 8) ⋆
       cell64 (lv1' + 8#64) 1#64 ⋆ cell64 (lv1' + 16#64) (lkLevelSuccData 2221#64) ⋆
       region (lv1' + 24#64) (lv1'Cap - 24) ⋆
       LeanObjHdr.bytesRep.atPtr s1' (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       cell64 (s1' + 8#64) lv1' ⋆ cell64 (s1' + 16#64) (lkExprSortData sfLv1Data) ⋆
       region (s1' + 24#64) (s1'Cap - 24) ⋆ R) m7)
    (hK : ∀ (dsEs : BitVec 64) (dsAlloc : Nat) (regs9 : List RegionEntry) (m12 : Mem 64),
      SameRegionsGeom regs6 regs9 →
      dsEs ≠ 0#64 → dsEs.toNat % 16 = 0 → 512 ≤ dsAlloc → dsAlloc = allocCap 512 →
      ((live.insert lv1' lv1'Cap).insert s1' s1'Cap) dsEs = none →
      let live' := ((live.insert lv1' lv1'Cap).insert s1' s1'Cap).insert dsEs dsAlloc
      let es2 := ((List.replicate 16 LkExprMapEntryVal.empty).set sfSlotI1
        ⟨o.s1, s2, lkDataHash sfSort1Data, 1#32⟩).set i2
        ⟨o.s0, s1', lkDataHash sfSort0Data, 1#32⟩
      let ps1 := (List.replicate 16 LkExprPairEntryVal.empty).set sfSlotJ
        ⟨s1', o.s1, lkDataHash sfSort1Data, lkDataHash sfSort1Data, 1#64⟩
      SfHeapBudget1 regs9 live' 31 →
      (MultiHeapInv rt regs9 live' ⋆ lkRtMetaMem rt { rm with liveObjs := 14 } ⋆
       lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
       sfTcStateMem st rt 0#64 env ngPfx 0#64
         chkEs 16#64 2#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         dsEs 16#64 1#64 0#64 0#64 0#64 (sfEnvVerTag env 0#64) ⋆
       lkExprMapBufFoot chkEs 16#64 es2 chkAlloc ⋆
       lkExprPsetBufFoot dsEs 16#64 ps1 dsAlloc ⋆
       sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆
       sfAdOpsMem ops pChk pEs pProp pDeq pInd ctx 0#32 0#32 ⋆
       cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆
       LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
       cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
       LeanObjHdr.bytesRep.atPtr o.s1 { lkMkCtorHdr 3 1 8 with rc := 3#32 } ⋆
       cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆
       LeanObjHdr.bytesRep.atPtr o.s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       cell64 (o.s0 + 8#64) 1#64 ⋆ cell64 (o.s0 + 16#64) sfSort0Data ⋆
       LeanObjHdr.bytesRep.atPtr lv1' (lkMkCtorHdr 1 1 8) ⋆
       cell64 (lv1' + 8#64) 1#64 ⋆ cell64 (lv1' + 16#64) sfLv1Data ⋆
         region (lv1' + 24#64) (lv1'Cap - 24) ⋆
       LeanObjHdr.bytesRep.atPtr s1' (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       cell64 (s1' + 8#64) lv1' ⋆ cell64 (s1' + 16#64) sfSort1Data ⋆
         region (s1' + 24#64) (s1'Cap - 24) ⋆
       R) m12 →
      Q (true, 0#32, ()) m12) :
    let Ψ3b := sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
    sfAddDeclTcIsDefEqCleanSpec Ψ3b (rt, ops, env, 1#32, s1', o.s1, ()) m7
      (fun (ok5, deq, _, ()) m11 =>
        ok5 = true ∧
        lkDecCoreSpec (rt, s1', ()) m11 (fun _ m12 =>
          if deq = true then Q (true, 0#32, ()) m12
          else Q (false, 3#32, ()) m12) (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  intro Ψ3b
  let es2 : List LkExprMapEntryVal :=
    ((List.replicate 16 LkExprMapEntryVal.empty).set sfSlotI1
      ⟨o.s1, s2, lkDataHash sfSort1Data, 1#32⟩).set i2
      ⟨o.s0, s1', lkDataHash sfSort0Data, 1#32⟩
  let StRest : Mem 64 → Prop :=
    sfNameGenMem (st + 24#64) ngPfx 0#64 ⋆
    lkExprMapHdrMem (st + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (st + 112#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (st + 184#64) 0#64 0#64 0#64
  let EnvRest : Mem 64 → Prop :=
    lkEnvStructMem env 0#64 0#64 0#64 0#64 256#32 0#32 ⋆ cell64 (env + 48#64) 0#64 ⋆
      cell64 (env + 56#64) 0#64
  let Fops : Mem 64 → Prop :=
    cell64 ops pChk ⋆ cell64 (ops + 8#64) pEs ⋆ cell64 (ops + 16#64) pProp ⋆
    cell64 (ops + 32#64) pInd ⋆ cell (t := i32) (ops + 52#64) 0#32
  let Ftail : Mem 64 → Prop :=
    lkRtMetaMem rt { rm with liveObjs := 14 } ⋆ EnvRest ⋆ StRest ⋆
    lkExprMapHdrMem (st + 40#64) chkEs 16#64 (1#64 + 1#64) ⋆
    lkExprMapBufFoot chkEs 16#64 es2 chkAlloc ⋆ Fops ⋆
    cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆
    LeanObjHdr.bytesRep.atPtr o.s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    cell64 (o.s0 + 8#64) 1#64 ⋆ cell64 (o.s0 + 16#64) sfSort0Data ⋆
    region (lv1' + 24#64) (lv1'Cap - 24) ⋆ region (s1' + 24#64) (s1'Cap - 24) ⋆ R
  let Fobjs : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
    cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
    LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆
    LeanObjHdr.bytesRep.atPtr lv1' (lkMkCtorHdr 1 1 8) ⋆
    cell64 (lv1' + 8#64) 1#64 ⋆ cell64 (lv1' + 16#64) (lkLevelSuccData 2221#64) ⋆
    LeanObjHdr.bytesRep.atPtr s1' (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    cell64 (s1' + 8#64) lv1' ⋆ cell64 (s1' + 16#64) (lkExprSortData sfLv1Data)
  have hm7' : (MultiHeapInv rt regs6 ((live.insert lv1' lv1'Cap).insert s1' s1'Cap) ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) env ⋆
      cell64 (env + 40#64) 0#64 ⋆ cell64 (st + 208#64) (sfEnvVerTag env 0#64) ⋆
      lkExprPsetHdrMem (st + 160#64) 0#64 0#64 0#64 ⋆
      sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆
      cell64 (ops + 24#64) pDeq ⋆ cell64 (ops + 40#64) ctx ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆
      Fobjs ⋆ Ftail) m7 := by
    dsimp only at hm7
    unfold sfTcStateMem lkEnvFullMem sfAdOpsMem at hm7
    dsimp only [Fobjs, Ftail, EnvRest, StRest, Fops, es2]
    framecalc using hm7
  refine ⟨pDeq, ctx, 0#32, _, by framecalc using hm7', fun mw2 hmw2 => ?_⟩
  refine sfAdCodeSpec_of_cb modeV ro (f := lk_sf_ad_is_def_eq) (by simp [lkSfAdCbSrc_fns]) hDeqA
    (sfCanonΓ3bPre_has_ad_is_def_eq deps api hL2Sub modeV ro hL1Le hndRt hfl hsc) ?_
  refine ⟨hctx, henv, hops48, st, 0#64, 0#64, 0#64, 0#32, 0#32, rt, 0#64, 0#64, regs6,
    (live.insert lv1' lv1'Cap).insert s1' s1'Cap, 0#32, _, hst,
    sf_noOom mw2 hbud6 (by decide) (by decide) ⟨_, by framecalc using hmw2⟩,
    by framecalc using hmw2, fun tc2 regs7 tc2Cap m8 hg7 htc2Ne htc2Ge htc2Cap hnoneTc2 hm8 => ?_⟩
  have hbud7 : SfHeapBudget1 regs7 (((live.insert lv1' lv1'Cap).insert s1' s1'Cap).insert tc2
    tc2Cap) 32 :=
    sfHeapBudget1_alloc_small (p := tc2) hbud6 hg7 (htc2Cap ▸ sf_allocCap_le_2048 (by decide))
  simp only [↓reduceIte] at hm8
  let Ftc2Rest : Mem 64 → Prop :=
    sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆
    MultiHeapInv rt regs7 (((live.insert lv1' lv1'Cap).insert s1' s1'Cap).insert tc2 tc2Cap) ⋆
    sfLocalCtxMem (tc2 + 8#64) 1#64 0#64 0#64 ⋆ cell (t := i32) (tc2 + 32#64) 1#32 ⋆
    cell (t := i32) (tc2 + 36#64) 0#32 ⋆ cell64 (tc2 + 40#64) 0#64 ⋆
    cell (t := i32) (tc2 + 76#64) 0#32 ⋆
    cell64 (tc2 + 80#64) 0#64 ⋆ cell64 (tc2 + 88#64) 0#64 ⋆ cell64 (tc2 + 96#64) 0#64 ⋆
    cell64 (tc2 + 104#64) 0#64 ⋆ cell64 (tc2 + 112#64) (128#64 * 1024#64 * 1024#64) ⋆
    region (tc2 + 120#64) (tc2Cap - 120) ⋆
    cell64 (ops + 24#64) pDeq ⋆ cell64 (ops + 40#64) ctx ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆
    lkExprPsetHdrMem (st + 160#64) 0#64 0#64 0#64 ⋆ Fobjs ⋆ Ftail
  refine ⟨st, rt, 0#64, env, 0#64, 0#64, 4096#64, 100000000#64, Ftc2Rest, henv, by decide,
    by decide,
    by unfold sfTcMem sfKernelDiagMem at hm8; simp only [BitVec.add_assoc] at hm8
       dsimp only [Ftc2Rest, Fobjs, Ftail, EnvRest, StRest, Fops, es2]; framecalc using hm8,
    fun m8a hm8a => ?_⟩
  have hPostEq : ∀ m9,
      (cell64 tc2 st ⋆ cell64 (tc2 + 48#64) 0#64 ⋆ cell64 (tc2 + 56#64) 4096#64 ⋆
       cell64 (tc2 + 64#64) (100000000#64 - 1#64) ⋆ cell (t := i32) (tc2 + 72#64) 0#32 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) env ⋆
       cell64 (env + 40#64) 0#64 ⋆ cell64 (st + 208#64) (sfEnvVerTag env 0#64) ⋆ Ftc2Rest) m9 →
      sfExprPsetInsert0Spec (rt, 0#64, st + 160#64, s1', o.s1, ()) m9
        (fun (ins, ()) m10 => ins ≠ 2#32 ∧
          (1#32 : BitVec 32) = 1#32 ∧
          ∃ (ln lp' lps' rd' mrd2 fuel2 : BitVec 64) (ds2 er2 pad2 : BitVec 32)
            (hooks2 nms2 : BitVec 64) (regs2 : List RegionEntry) (live2 : AllocMap)
            (R2 : Mem 64 → Prop),
            live2 tc2 = some tc2Cap ∧
            (sfTcMem tc2 st 1#64 ln lp' ds2 er2 lps' rd' mrd2 fuel2
              0#32 pad2 0#64 0#64 0#64 hooks2 nms2 ⋆
             region (tc2 + 120#64) (tc2Cap - 120) ⋆ cell64 st rt ⋆
             MultiHeapInv rt regs2 live2 ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆ R2) m10 ∧
            ∀ regs3 m11, SameRegionsGeom regs2 regs3 →
              (cell64 st rt ⋆ MultiHeapInv rt regs3 (AllocMap.erase live2 tc2) ⋆
               cell (t := i32) (ops + 48#64) 0#32 ⋆ R2) m11 →
              ∃ (R2' : Mem 64 → Prop),
                (cell (t := i32) (ops + 48#64) 0#32 ⋆ R2') m11 ∧
                (true = true ∧
                 lkDecCoreSpec (rt, s1', ()) m11 (fun _ m12 =>
                   if decide ((1#32 : BitVec 32) ≠ 0#32) = true then Q (true, 0#32, ()) m12
                   else Q (false, 3#32, ()) m12) (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) := by
    intro m9 hm9
    dsimp only [Ftc2Rest, Fobjs] at hm9
    refine ⟨regs7, ((live.insert lv1' lv1'Cap).insert s1' s1'Cap).insert tc2 tc2Cap, _,
      lkIncRcN (lkMkCtorHdr 3 1 8) 1, lkIncRcN (lkMkCtorHdr 3 1 8) 1, sfSort1Data, sfSort1Data,
      fun _ => True, fun _ => True,
      sf_noOom m9 hbud7 (by decide) (by decide) ⟨_, by framecalc using hm9⟩,
      sfSort1_hash_ule_self, by framecalc using hm9,
      sf_sep_top (by
        unfold sfSort1Data; rw [sf_cval_other_shift,
          BitVec.add_assoc]; framecalc using hm9),
      sf_sep_top (by rw [sf_cval_other_shift, BitVec.add_assoc]; framecalc using hm9),
      fun dsEs regs8 dsAlloc m10 hg8 hdsNe hdsAl hdsGe hdsCap hdsFit hnoneDs hm10 => ?_⟩
    have hbud8 : SfHeapBudget1 regs8 ((((live.insert lv1' lv1'Cap).insert s1' s1'Cap).insert tc2
      tc2Cap).insert dsEs dsAlloc) 31 :=
      sfHeapBudget1_alloc_small (p := dsEs) hbud7 hg8 (hdsCap ▸ sf_allocCap_le_2048 (by decide))
    refine ⟨sf_sep_top (by
      unfold sfSort1Data; rw [sf_cval_other_shift,
        BitVec.add_assoc]; framecalc using hm10),
      sf_sep_top (by rw [sf_cval_other_shift, BitVec.add_assoc]; framecalc using hm10), ?_⟩
    unfold lkIncSpec; dsimp only; rw [ite_eq_right (by simp [hs1'Ne, hnsS1'])]
    refine ⟨lkIncRcN (lkMkCtorHdr 3 1 8) 1, _, by framecalc using hm10, fun m10a hm10a => ?_⟩
    rw [sf_hdr_rc_eq_inc2] at hm10a
    rw [ite_eq_right (by simp [hs1Ne, hnsS1])]
    refine ⟨lkIncRcN (lkMkCtorHdr 3 1 8) 1, _, by framecalc using hm10a, fun m10b hm10b => ?_⟩
    rw [sf_hdr_rc_eq_inc2] at hm10b
    refine ⟨_, by framecalc using hm10b, fun m10c hm10c => ?_⟩
    have ⟨hds_none, hds_tc2⟩ := sf_allocMap_none_of_insert hnoneDs
    have hliveTc2 : ((((live.insert lv1' lv1'Cap).insert s1' s1'Cap).insert tc2 tc2Cap).insert dsEs
      dsAlloc) tc2 = some tc2Cap := by
      simp only [AllocMap.insert, hds_tc2.symm, ↓reduceIte]
    have herTc2 : AllocMap.erase ((((live.insert lv1' lv1'Cap).insert s1' s1'Cap).insert tc2
      tc2Cap).insert dsEs dsAlloc) tc2 =
        ((live.insert lv1' lv1'Cap).insert s1' s1'Cap).insert dsEs dsAlloc := by
      rw [sf_allocMap_erase_insert_ne hds_tc2, sf_allocMap_erase_insert_eq hnoneTc2]
    refine ⟨by decide, rfl, 0#64, 0#64, 0#64, 0#64, 4096#64, 100000000#64 - 1#64, 1#32, 0#32, 0#32,
      0#64, 128#64 * 1024#64 * 1024#64, regs8,
      (((live.insert lv1' lv1'Cap).insert s1' s1'Cap).insert tc2 tc2Cap).insert dsEs dsAlloc, _,
        hliveTc2,
      by unfold sfTcMem sfKernelDiagMem; simp only [BitVec.add_assoc]; framecalc using hm10c,
      fun regs9 m11 hg9 hm11 => ?_⟩
    rw [herTc2] at hm11
    have hbud9 : SfHeapBudget1 regs9 (((live.insert lv1' lv1'Cap).insert s1' s1'Cap).insert dsEs
      dsAlloc) 31 :=
      herTc2 ▸ sfHeapBudget1_erase hbud8 hg9
    refine ⟨_, by framecalc using hm11, rfl, ?_⟩
    refine show lkDecCoreSpec (rt, s1', ()) m11 _ (fun _ _ _ _ => False) from Or.inr (by
      dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right (by simp [hs1'Ne, hnsS1'])]
      refine ⟨{ lkMkCtorHdr 3 1 8 with rc := 3#32 }, _, by decide, by framecalc using hm11,
        fun m12 hm12 => ?_⟩
      rw [sf_hdr_rc_dec3] at hm12
      rw [ite_eq_left (by decide)]
      refine hK dsEs dsAlloc regs9 m12 (sf_geom_trans hg7 (sf_geom_trans hg8 hg9))
        hdsNe hdsAl hdsGe hdsCap hds_none hbud9 ?_
      unfold sfTcStateMem lkEnvFullMem sfAdOpsMem LkExprPairEntryVal.empty sfSlotJ
      unfold sfSort1Data at hm12 ⊢
      unfold sfLv1Data at hm12 ⊢
      rw [show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl] at hm12
      framecalc using hm12)
  by_cases hEqS : s1' = o.s1
  · exact Or.inl ⟨hEqS, rfl, hPostEq⟩
  · dsimp only [Ftc2Rest, Fobjs] at hm8a
    refine Or.inr ⟨hEqS, hnsS1', hnsS1, lkIncRcN (lkMkCtorHdr 3 1 8) 1,
      lkIncRcN (lkMkCtorHdr 3 1 8) 1,
      sfSort1Data, sfSort1Data, lv1', o.lv1, _, _,
      by unfold sfSort1Data; rw [sf_cval_other_shift, BitVec.add_assoc]; framecalc using hm8a,
      by rw [sf_cval_other_shift, BitVec.add_assoc]; framecalc using hm8a, ?_⟩
    rw [ite_eq_right (fun h => h rfl)]
    refine ⟨by decide, by decide, ?_⟩
    by_cases hEqLv : lv1' = o.lv1
    · exact Or.inl ⟨hEqLv, rfl, hPostEq⟩
    · have hlv1'A : lkLevelDataAt lv1' sfLv1Data m8a := by
        dsimp [lkLevelDataAt]; rw [ite_eq_right (by simp [hnsLv1'])]
        exact ⟨lkMkCtorHdr 1 1 8, _, by
          unfold sfLv1Data; rw [sf_lv1_other_shift,
            BitVec.add_assoc]; framecalc using hm8a⟩
      have hlv1A : lkLevelDataAt o.lv1 sfLv1Data m8a := by
        dsimp [lkLevelDataAt]; rw [ite_eq_right (by simp [hnsLv1])]
        exact ⟨lkIncRcN (lkMkCtorHdr 1 1 8) 1, _, by
          rw [sf_lv_other_shift,
            BitVec.add_assoc]; framecalc using hm8a⟩
      exact Or.inr ⟨hEqLv, sfLv1Data, sfLv1Data, hlv1'A, hlv1A,
        Or.inr ⟨rfl, hnsLv1', hnsLv1, lkMkCtorHdr 1 1 8, lkIncRcN (lkMkCtorHdr 1 1 8) 1, _, _,
          by decide, by decide, by framecalc using hm8a,
          by framecalc using hm8a, rfl, hPostEq⟩⟩

theorem sf_check_val_has_type_defP0 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 :
  Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB)
    {rt env st ctx ops pChk pEs pProp pDeq pInd ngPfx chkEs s2 : BitVec 64}
    {chkAlloc : Nat} {o : SfDefP0Objs} {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i32]}
    (hrt : rt ≠ 0#64) (henv : env ≠ 0#64) (hst : st ≠ 0#64) (hctx : ctx ≠ 0#64) (hops : ops ≠ 0#64)
    (hops48 : ops + 48#64 ≠ 0#64) (hpChk : pChk ≠ 0#64) (hpDeq : pDeq ≠ 0#64)
    (hchkNe : chkEs ≠ 0#64)
    (hChkA : ro.codeAddr "lk_sf_ad_check" = some pChk)
    (hDeqA : ro.codeAddr "lk_sf_ad_is_def_eq" = some pDeq)
    (hwfO : o.Wf) (hlo12 : rm.liveObjs = 12) (hbud : SfHeapBudget1 regs live 36)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
           lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
           sfTcStateMem st rt 0#64 env ngPfx 0#64
             chkEs 16#64 1#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
             0#64 0#64 0#64 0#64 0#64 0#64 (sfEnvVerTag env 0#64) ⋆
           lkExprMapBufFoot chkEs 16#64
             ((List.replicate 16 LkExprMapEntryVal.empty).set sfSlotI1
               ⟨o.s1, s2, lkDataHash sfSort1Data, 1#32⟩) chkAlloc ⋆
           sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆
           sfAdOpsMem ops pChk pEs pProp pDeq pInd ctx 0#32 0#32 ⋆
           cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆
           LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
           cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
           LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
           cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆
           LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
           cell64 (o.s0 + 8#64) 1#64 ⋆ cell64 (o.s0 + 16#64) sfSort0Data ⋆ R) m)
    (hK : ∀ (lv1' s1' dsEs : BitVec 64) (lv1'Cap s1'Cap dsAlloc i2 : Nat)
            (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom regs regs' →
      lv1' ≠ 0#64 → isTaggedScalar lv1' = false → 24 ≤ lv1'Cap → lv1'Cap = allocCap 24 →
        live lv1' = none →
      s1' ≠ 0#64 → isTaggedScalar s1' = false → 24 ≤ s1'Cap → s1'Cap = allocCap 24 →
        (live.insert lv1' lv1'Cap) s1' = none →
      dsEs ≠ 0#64 → dsEs.toNat % 16 = 0 → 512 ≤ dsAlloc → dsAlloc = allocCap 512 →
      ((live.insert lv1' lv1'Cap).insert s1' s1'Cap) dsEs = none →
      i2 < 16 → i2 ≠ sfSlotI1 →
      let live' := ((live.insert lv1' lv1'Cap).insert s1' s1'Cap).insert dsEs dsAlloc
      let es2 := ((List.replicate 16 LkExprMapEntryVal.empty).set sfSlotI1
        ⟨o.s1, s2, lkDataHash sfSort1Data, 1#32⟩).set i2
        ⟨o.s0, s1', lkDataHash sfSort0Data, 1#32⟩
      let ps1 := (List.replicate 16 LkExprPairEntryVal.empty).set sfSlotJ
        ⟨s1', o.s1, lkDataHash sfSort1Data, lkDataHash sfSort1Data, 1#64⟩
      SfHeapBudget1 regs' live' 31 →
      (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt { rm with liveObjs := 14 } ⋆
       lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
       sfTcStateMem st rt 0#64 env ngPfx 0#64
         chkEs 16#64 2#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         dsEs 16#64 1#64 0#64 0#64 0#64 (sfEnvVerTag env 0#64) ⋆
       lkExprMapBufFoot chkEs 16#64 es2 chkAlloc ⋆
       lkExprPsetBufFoot dsEs 16#64 ps1 dsAlloc ⋆
       sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆
       sfAdOpsMem ops pChk pEs pProp pDeq pInd ctx 0#32 0#32 ⋆
       cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆
       LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
       cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
       LeanObjHdr.bytesRep.atPtr o.s1 { lkMkCtorHdr 3 1 8 with rc := 3#32 } ⋆
       cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆
       LeanObjHdr.bytesRep.atPtr o.s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       cell64 (o.s0 + 8#64) 1#64 ⋆ cell64 (o.s0 + 16#64) sfSort0Data ⋆
       LeanObjHdr.bytesRep.atPtr lv1' (lkMkCtorHdr 1 1 8) ⋆
       cell64 (lv1' + 8#64) 1#64 ⋆ cell64 (lv1' + 16#64) sfLv1Data ⋆
         region (lv1' + 24#64) (lv1'Cap - 24) ⋆
       LeanObjHdr.bytesRep.atPtr s1' (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       cell64 (s1' + 8#64) lv1' ⋆ cell64 (s1' + 16#64) sfSort1Data ⋆
         region (s1' + 24#64) (s1'Cap - 24) ⋆
       R) m' →
      Q (true, 0#32, ()) m') :
    let Ψ3b := sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
    sfCheckValHasTypeSortSpec Ψ3b (rt, env, o.cval, o.s0, 1#32, ops,
      ()) m Q (fun _ _ _ _ => False) := by
  intro Ψ3b
  rcases hwfO with ⟨_, _, _, _, _, _, _, _, hcvNe, hnsCv, _, _, _, _, _, _, _, _, _, _,
    hlv1Ne, hnsLv1, _, _, hs1Ne, hnsS1, _, _, hs0Ne, hnsS0, _, _⟩
  let es1 : List LkExprMapEntryVal :=
    (List.replicate 16 LkExprMapEntryVal.empty).set sfSlotI1 ⟨o.s1, s2, lkDataHash sfSort1Data,
      1#32⟩
  let Frest : Mem 64 → Prop :=
    cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆
    LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
    cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
    LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆ R
  let StRest : Mem 64 → Prop :=
    sfNameGenMem (st + 24#64) ngPfx 0#64 ⋆
    lkExprMapHdrMem (st + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (st + 112#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (st + 184#64) 0#64 0#64 0#64
  let EnvRest : Mem 64 → Prop :=
    lkEnvStructMem env 0#64 0#64 0#64 0#64 256#32 0#32 ⋆ cell64 (env + 48#64) 0#64 ⋆
      cell64 (env + 56#64) 0#64
  let Fops : Mem 64 → Prop :=
    cell64 ops pChk ⋆ cell64 (ops + 8#64) pEs ⋆ cell64 (ops + 16#64) pProp ⋆
    cell64 (ops + 24#64) pDeq ⋆ cell64 (ops + 32#64) pInd ⋆ cell64 (ops + 40#64) ctx ⋆
    cell (t := i32) (ops + 52#64) 0#32
  refine ⟨hrt, henv, hcvNe, hnsCv, hops, pChk, pDeq, _, hpChk, hpDeq,
    by unfold sfAdOpsMem at hm; framecalc using hm, ?_⟩
  -- 1. `lk_expr_check_structural` on `o.s0` (`Sort 0`, scalar level `1#64`)
  refine ⟨hrt, hs0Ne, hnsS0, regs, live, lkMkCtorHdr 3 1 8, 1#64, sfSort0Data,
    lkRtMetaMem rt rm ⋆ lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
    sfTcStateMem st rt 0#64 env ngPfx 0#64
      chkEs 16#64 1#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 (sfEnvVerTag env 0#64) ⋆
    lkExprMapBufFoot chkEs 16#64 es1 chkAlloc ⋆
    sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆
    sfAdOpsMem ops pChk pEs pProp pDeq pInd ctx 0#32 0#32 ⋆ Frest,
    sfHeapBudget1_mono (k1 := 4) (by decide) hbud, by decide, by decide, by decide, by decide,
      by decide, ?_⟩
  rw [ite_eq_left rfl]
  refine ⟨by dsimp only [Frest, es1]; framecalc using hm, fun regs1 m1 hg1 hm1 => ?_⟩
  have hbud1 := sfHeapBudget1_same hbud hg1
  -- 2. `lk_check_no_mvar_no_fvar` + `lk_check_no_loose_bvars` on `o.s0`
  refine ⟨rfl, hs0Ne, hnsS0, lkMkCtorHdr 3 1 8, sfSort0Data, _, by decide, by decide, by decide,
    by decide, by framecalc using hm1, rfl,
    hs0Ne, hnsS0, lkMkCtorHdr 3 1 8, sfSort0Data, _, by decide, by decide, by decide,
    by decide, by framecalc using hm1, rfl, o.s1, _,
      by dsimp only [Frest] at hm1; framecalc using hm1, ?_⟩
  -- 3. `lean__add_decl_tc_check` (`lk_sf_ad_check` on `o.s0`)
  refine ⟨pChk, ctx, 0#32, _, by unfold sfAdOpsMem at hm1; framecalc using hm1, fun mw1 hmw1 => ?_⟩
  refine sfAdCodeSpec_of_cb modeV ro (f := lk_sf_ad_check) (by simp [lkSfAdCbSrc_fns]) hChkA
    (sfCanonΓ3bPre_has_ad_check deps api hL2Sub modeV ro hL1Le hndRt hfl hsc) ?_
  refine ⟨hctx, henv, hops48, st, 0#64, 0#64, 0#64, 0#32, 0#32, rt, 0#64, 0#64, regs1, live, 0#32,
    lkRtMetaMem rt rm ⋆ EnvRest ⋆ StRest ⋆ lkExprMapHdrMem (st + 40#64) chkEs 16#64 1#64 ⋆
    lkExprMapBufFoot chkEs 16#64 es1 chkAlloc ⋆ lkExprPsetHdrMem (st + 160#64) 0#64 0#64 0#64 ⋆
      Fops ⋆
    LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆ cell64 (o.s0 + 8#64) 1#64 ⋆
      cell64 (o.s0 + 16#64) sfSort0Data ⋆ Frest,
    hst, sf_noOom mw1 hbud1 (by decide) (by decide) ⟨_, by framecalc using hmw1⟩,
    by
      unfold sfTcStateMem lkEnvFullMem at hmw1; dsimp only [EnvRest, StRest, Fops,
        Frest] at hmw1 ⊢; framecalc using hmw1,
    fun tc regs2 tcCap m2 hg2 htcNe htcGe htcCap hnoneTc hm2 => ?_⟩
  have hbud2 : SfHeapBudget1 regs2 (live.insert tc tcCap) 35 :=
    sfHeapBudget1_alloc_small (p := tc) hbud1 hg2 (htcCap ▸ sf_allocCap_le_2048 (by decide))
  simp only [↓reduceIte] at hm2
  -- Inside `sfTcCheckSortSpec`: `o.s0` (`Sort 0`)
  refine ⟨hnsS0, by decide, st, rt, 0#64, env, 0#64, 0#64, 0#64, 4096#64, 100000000#64,
    lkMkCtorHdr 3 1 8, 1#64, sfSort0Data,
    sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆ MultiHeapInv rt regs2 (live.insert tc tcCap) ⋆
    sfLocalCtxMem (tc + 8#64) 1#64 0#64 0#64 ⋆ cell (t := i32) (tc + 32#64) 1#32 ⋆
      cell (t := i32) (tc + 36#64) 0#32 ⋆
    cell (t := i32) (tc + 76#64) 0#32 ⋆ cell64 (tc + 80#64) 0#64 ⋆ cell64 (tc + 88#64) 0#64 ⋆
      cell64 (tc + 96#64) 0#64 ⋆
    cell64 (tc + 104#64) 0#64 ⋆ cell64 (tc + 112#64) (128#64 * 1024#64 * 1024#64) ⋆
    region (tc + 120#64) (tcCap - 120) ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆
    lkRtMetaMem rt rm ⋆ EnvRest ⋆ StRest ⋆ lkExprMapHdrMem (st + 40#64) chkEs 16#64 1#64 ⋆
    lkExprMapBufFoot chkEs 16#64 es1 chkAlloc ⋆ lkExprPsetHdrMem (st + 160#64) 0#64 0#64 0#64 ⋆
      Fops ⋆ Frest,
    henv, by decide, by decide, by decide, by decide, by decide,
    by
      unfold sfTcMem sfKernelDiagMem at hm2; simp only [BitVec.add_assoc] at hm2; framecalc using
        hm2,
    fun m2a hm2a => ?_⟩
  -- `sfExprMapFindMissSpec`: hash of `Sort 0` ≠ hash of `Sort 1`!
  have hes1Fresh : ∀ e ∈ es1,
    e.state ≠ 0#32 → e.keyHash ≠ lkDataHash sfSort0Data := fun e he hne => by
    rcases sf_em_empty_slots_set_mem he with rfl | rfl
    · exact absurd rfl hne
    · exact sfSort1_hash_ne_sort0
  refine ⟨chkEs, 16#64, 1#64, _, by framecalc using hm2a, ?_⟩
  rw [ite_eq_right (by simp [hchkNe])]
  let RbMiss : Mem 64 → Prop :=
    cell64 tc st ⋆ cell64 (tc + 40#64) 1#64 ⋆ cell64 (tc + 48#64) (0#64 + 1#64) ⋆
    cell64 (tc + 56#64) 4096#64 ⋆ cell64 (tc + 64#64) (100000000#64 - 1#64) ⋆
    cell (t := i32) (tc + 72#64) 0#32 ⋆ cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆
    cell64 (st + 16#64) env ⋆ cell64 (env + 40#64) 0#64 ⋆
      cell64 (st + 208#64) (sfEnvVerTag env 0#64) ⋆
    LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆ cell64 (o.s0 + 8#64) 1#64 ⋆
    cell64 (o.s0 + 16#64) sfSort0Data ⋆ sfCtxMem ctx st 0#64 0#64 0#64 0#32 0#32 ⋆
    MultiHeapInv rt regs2 (live.insert tc tcCap) ⋆ sfLocalCtxMem (tc + 8#64) 1#64 0#64 0#64 ⋆
    cell (t := i32) (tc + 32#64) 1#32 ⋆ cell (t := i32) (tc + 36#64) 0#32 ⋆
    cell (t := i32) (tc + 76#64) 0#32 ⋆ cell64 (tc + 80#64) 0#64 ⋆ cell64 (tc + 88#64) 0#64 ⋆
    cell64 (tc + 96#64) 0#64 ⋆ cell64 (tc + 104#64) 0#64 ⋆
    cell64 (tc + 112#64) (128#64 * 1024#64 * 1024#64) ⋆ region (tc + 120#64) (tcCap - 120) ⋆
    cell (t := i32) (ops + 48#64) 0#32 ⋆ lkRtMetaMem rt rm ⋆ EnvRest ⋆ StRest ⋆
    lkExprMapHdrMem (st + 40#64) chkEs 16#64 1#64 ⋆
    region (chkEs + BitVec.ofNat 64 (16 * 24)) (chkAlloc - 16 * 24) ⋆
    lkExprPsetHdrMem (st + 160#64) 0#64 0#64 0#64 ⋆ Fops ⋆ Frest
  refine ⟨lkMkCtorHdr 3 1 8, sfSort0Data, _, es1, RbMiss,
    by rw [sf_sort_other_shift, BitVec.add_assoc]; framecalc using hm2a,
    by simp [es1], by decide,
    by
      unfold lkExprMapBufFoot at hm2a; rw [ite_eq_right hchkNe] at hm2a
      dsimp only [RbMiss]; framecalc using hm2a,
    hes1Fresh, rfl, ?_⟩
  -- `sfLevelCheckStructuralSimpleSpec` on `1#64` (scalar `Level.zero`)
  dsimp only [sfLevelCheckStructuralSimpleSpec]; rw [ite_eq_left rfl]
  refine ⟨rfl, ?_⟩
  -- `lkIncSpec` on `1#64` (scalar no-op)
  dsimp only [lkIncSpec]; rw [ite_eq_left (Or.inr (by decide))]
  -- `lkLevelMkSuccSpec` on `1#64` -> allocates `lv1'`
  refine ⟨2221#64, by dsimp [lkLevelDataAt]; rw [ite_eq_left (by decide)], ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨regs2, live.insert tc tcCap, rm, _, by framecalc using hm2a,
    fun m1 hoom hm1 => absurd hoom (sf_noOom_assoc hbud2 (by decide) (by decide) hm1),
    fun lv1' m3 hlv1' => by
      rcases hlv1' with ⟨regs3, lv1'Cap, hg3, hlv1'Ne, _, hnsLv1', hlv1'Ge, hlv1'Cap, hnoneLv1',
        hm3⟩
      have hbud3 : SfHeapBudget1 regs3 ((live.insert tc tcCap).insert lv1' lv1'Cap) 34 :=
        sfHeapBudget1_alloc_small (p := lv1') hbud2 hg3 (hlv1'Cap ▸ sf_allocCap_le_2048 (by decide))
      rw [sf_liveObjs_add1 (by omega), hlo12] at hm3
      -- `lkExprMkSortSpec` on `lv1'` -> allocates `s1'`
      have hlv1'At : lkLevelDataAt lv1' sfLv1Data m3 := by
        dsimp [lkLevelDataAt]; rw [ite_eq_right (by simp [hnsLv1'])]
        exact ⟨lkMkCtorHdr 1 1 8, _, by
          unfold sfLv1Data; rw [sf_lv1_other_shift,
            BitVec.add_assoc]; framecalc using hm3⟩
      refine ⟨hlv1'Ne, sfLv1Data, regs3, (live.insert tc tcCap).insert lv1' lv1'Cap,
        { rm with liveObjs := 13 }, _,
        hlv1'At, by framecalc using hm3,
        fun m1 hoom hm1 => absurd hoom (sf_noOom_assoc hbud3 (by decide) (by decide) hm1),
        fun s1' m4 hs1' => by
          rcases hs1' with ⟨regs4, s1'Cap, hg4, hs1'Ne, _, hnsS1', hs1'Ge, hs1'Cap, hnoneS1', hm4⟩
          have hbud4 : SfHeapBudget1 regs4 (((live.insert tc tcCap).insert lv1' lv1'Cap).insert s1'
            s1'Cap) 33 :=
            sfHeapBudget1_alloc_small (p :=
              s1') hbud3 hg4 (hs1'Cap ▸ sf_allocCap_le_2048 (by decide))
          rw [sf_liveObjs_add1 (by dsimp only; omega)] at hm4
          -- `Or.inr` (`sfExprMapInsertFreshSpec`): in-place into `chkEs` (`cap = 16, len = 1 < 8`,
          -- hash-fresh!)
          have hexEmpty : ∃ e ∈ es1, e.state = 0#32 := by
            let k0 : Nat := if sfSlotI1 = 0 then 1 else 0
            have hk0 : k0 < es1.length := by dsimp only [k0, es1]; split <;> simp
            have hne0 : k0 ≠ sfSlotI1 := by dsimp only [k0]; split <;> omega
            refine ⟨es1[k0]'hk0, List.getElem_mem hk0, ?_⟩
            dsimp only [es1]; rw [List.getElem_set_ne (Ne.symm hne0), List.getElem_replicate]; rfl
          refine ⟨hs1'Ne, Or.inr ⟨regs4,
            ((live.insert tc tcCap).insert lv1' lv1'Cap).insert s1' s1'Cap,
            chkEs, 16#64, 1#64, es1, chkAlloc, _, lkMkCtorHdr 3 1 8, sfSort0Data, _,
            Or.inr ⟨hchkNe, rfl, by simp [es1], by decide, hexEmpty, hes1Fresh⟩,
            by framecalc using hm4,
            by rw [sf_sort_other_shift, BitVec.add_assoc]; framecalc using hm4,
            fun regs5 live5 ne5 nes5 nAlloc5 m5 _ hbr hm5 => ?_⟩⟩
          rcases hbr with ⟨h0, _⟩ | ⟨_, hrg5, hlv5, hne5, hna5, hnes5⟩
          · exact absurd h0 hchkNe
          · subst regs5 live5 ne5 nAlloc5 nes5
            refine ⟨by rw [sf_sort_other_shift, BitVec.add_assoc]; framecalc using hm5,
              fun i2 hi2 hst2 => ?_⟩
            have hi2Lt : i2 < 16 := by simp [es1] at hi2; exact hi2
            have hi2Ne : i2 ≠ sfSlotI1 := fun heq => by
              subst heq; dsimp only [es1] at hst2
              rw [List.getElem_set_self (by simp [sfSlotI1_lt])] at hst2; cases hst2
            unfold sfCps lkIncSpec; dsimp only; rw [ite_eq_right (by simp [hs0Ne, hnsS0])]
            refine ⟨lkMkCtorHdr 3 1 8, _, by framecalc using hm5, fun m5a hm5a => ?_⟩
            rw [ite_eq_right (by simp [hs1'Ne, hnsS1'])]
            refine ⟨lkMkCtorHdr 3 1 8, _, by framecalc using hm5a, fun m5b hm5b => ?_⟩
            refine ⟨_, by framecalc using hm5b, fun m6 hm6 => ?_⟩
            refine ⟨by decide, _, by framecalc using hm6, fun m6a hm6a => ?_⟩
            -- Exit `sfAdCheckSortSpec`: free `tc`
            have ⟨hlv1'_none, hlv1'_tc⟩ := sf_allocMap_none_of_insert hnoneLv1'
            have ⟨hs1'_none1, hs1'_lv1'⟩ := sf_allocMap_none_of_insert hnoneS1'
            have ⟨hs1'_none, hs1'_tc⟩ := sf_allocMap_none_of_insert hs1'_none1
            have hliveTc : (((live.insert tc tcCap).insert lv1' lv1'Cap).insert s1' s1'Cap) tc =
              some tcCap := by
              simp only [AllocMap.insert, hs1'_tc.symm, hlv1'_tc.symm, ↓reduceIte]
            have herTc : AllocMap.erase (((live.insert tc tcCap).insert lv1' lv1'Cap).insert s1'
              s1'Cap) tc =
                (live.insert lv1' lv1'Cap).insert s1' s1'Cap := by
              rw [sf_allocMap_erase_insert_ne hs1'_tc, sf_allocMap_erase_insert_ne hlv1'_tc,
                  sf_allocMap_erase_insert_eq hnoneTc]
            refine ⟨hs1'Ne, 0#64, 0#64, 0#64, 0#64, 4096#64, 100000000#64 - 1#64, 1#32, 0#32, 0#32,
              0#64, 128#64 * 1024#64 * 1024#64, regs4,
              ((live.insert tc tcCap).insert lv1' lv1'Cap).insert s1' s1'Cap, _, hliveTc,
              by unfold sfTcMem sfKernelDiagMem; simp only [BitVec.add_assoc]; framecalc using hm6a,
              fun regs6 m7 hg6 hm7 => ?_⟩
            rw [herTc] at hm7
            have hbud6 : SfHeapBudget1 regs6 ((live.insert lv1' lv1'Cap).insert s1' s1'Cap) 33 :=
              herTc ▸ sfHeapBudget1_erase hbud4 hg6
            refine ⟨hs1'Ne, _, by framecalc using hm7, rfl, ?_⟩
            -- 4. `lean__add_decl_tc_is_def_eq` (`lk_sf_ad_is_def_eq` on `(s1', o.s1)`)
            have hnoneS1'' : (live.insert lv1' lv1'Cap) s1' = none := by
              rw [sf_allocMap_insert_ne _ _ hs1'_lv1']; exact hs1'_none
            refine sf_check_val_has_type_defP0_step2 deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
              henv hst hctx hops48 hDeqA hnsLv1 hs1Ne hnsS1 hnsLv1' hs1'Ne hnsS1' hbud6
              (by dsimp only
                  unfold sfTcStateMem lkEnvFullMem sfAdOpsMem
                  dsimp only [Frest, EnvRest, StRest, Fops, es1] at hm7
                  framecalc using hm7)
              (fun dsEs dsAlloc regs9 m12 hg79 hdsNe hdsAl hdsGe hdsCap hds_none hbud9 hm12 =>
                hK lv1' s1' dsEs lv1'Cap s1'Cap dsAlloc i2 regs9 m12
                  (sf_geom_trans hg1 (sf_geom_trans hg2 (sf_geom_trans hg3 (sf_geom_trans hg4
                    (sf_geom_trans hg6 hg79)))))
                  hlv1'Ne hnsLv1' hlv1'Ge hlv1'Cap hlv1'_none
                  hs1'Ne hnsS1' hs1'Ge hs1'Cap hnoneS1''
                  hdsNe hdsAl hdsGe hdsCap hds_none hi2Lt hi2Ne hbud9 hm12)⟩⟩


end

private theorem lkSfFullWpDefP0Check_std3_bundle : True := by
  let _ := @sf_check_cval_defP0
  let _ := @sf_check_val_has_type_defP0
  trivial

#assert_std3 lkSfFullWpDefP0Check_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Check
