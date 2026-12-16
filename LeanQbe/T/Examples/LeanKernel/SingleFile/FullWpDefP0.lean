/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Decode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Check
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Helpers hiding sfLv2Data sfSort2Data
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Check
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpDefP0 leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ

/-! ## 1. Decidable Data-Word, Hash, & `AllocMap` Helpers -/

/-! ## 4. Phase C3: `lk_tc_state_destroy` (Grows `del_stack: 0 → 16`,
  Frees All Caches & Temp Objs) -/

private theorem sf_destroy_tc_state_defP0_tail
    {rt st env dsEs lv1' s1' dsPtr : BitVec 64}
    {dsAlloc lv1'Cap s1'Cap dsCap : Nat} {o : SfDefP0Objs}
    {regs3 : List RegionEntry} {L3 : AllocMap} {rm12 : LkRtMeta} {ds1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m10 : Mem 64} {Q : Post []}
    (hlv1'Ne : lv1' ≠ 0#64) (hnsLv1' : isTaggedScalar lv1' = false)
    (hlv1'Ge : 24 ≤ lv1'Cap) (hlv1'Fit : lv1'Cap ≤ 2 ^ 64)
    (hs1'Ne : s1' ≠ 0#64) (hnsS1' : isTaggedScalar s1' = false)
    (hs1'Ge : 24 ≤ s1'Cap) (hs1'Fit : s1'Cap ≤ 2 ^ 64)
    (hdsNe : dsEs ≠ 0#64) (hdsGe : 512 ≤ dsAlloc) (hdsFit : dsAlloc ≤ 2 ^ 64)
    (hs1Ne : o.s1 ≠ 0#64) (hnsS1 : isTaggedScalar o.s1 = false)
    (hrmDs : rm12.delStack = dsPtr) (hrmDl : rm12.delLen = 0) (hrmDc : rm12.delCap = 16)
    (hds1Len : ds1.length = 16)
    (hL3_s1' : L3 s1' = some s1'Cap)
    (hL3_lv1' : (L3.erase s1') lv1' = some lv1'Cap)
    (hL3_ds : ((L3.erase s1').erase lv1') dsEs = some dsAlloc)
    (hm10 :
      let ps1 := (List.replicate 16 LkExprPairEntryVal.empty).set sfSlotJ
        ⟨s1', o.s1, lkDataHash sfSort1Data, lkDataHash sfSort1Data, 1#64⟩
      (MultiHeapInv rt regs3 L3 ⋆ lkRtMetaMem rt { rm12 with liveObjs := 10 } ⋆
       array64 dsPtr ds1 ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
       sfNameGenMem (st + 24#64) 1#64 0#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) env ⋆
       lkExprMapHdrMem (st + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapHdrMem (st + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 88#64) 0#64 0#64 0#64 ⋆
       lkExprMapHdrMem (st + 112#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 136#64) 0#64 0#64 0#64 ⋆
       lkExprPsetHdrMem (st + 160#64) dsEs 16#64 1#64 ⋆
       lkExprPsetBufFoot dsEs 16#64 ps1 dsAlloc ⋆
       lkExprPsetHdrMem (st + 184#64) 0#64 0#64 0#64 ⋆
       cell64 (st + 208#64) (sfEnvVerTag env 0#64) ⋆
       LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
       LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
       LeanObjHdr.bytesRep.atPtr s1' (lkMkCtorHdr 3 1 8) ⋆
       cell64 (s1' + 8#64) lv1' ⋆ cell64 (s1' + 16#64) sfSort1Data ⋆
       region (s1' + 24#64) (s1'Cap - 24) ⋆
       LeanObjHdr.bytesRep.atPtr lv1' (lkMkCtorHdr 1 1 8) ⋆
       cell64 (lv1' + 8#64) 1#64 ⋆ cell64 (lv1' + 16#64) sfLv1Data ⋆
       region (lv1' + 24#64) (lv1'Cap - 24) ⋆ R) m10)
    (hK : ∀ regs6 m13, SameRegionsGeom regs3 regs6 →
      (region st 216 ⋆
       MultiHeapInv rt regs6 (((L3.erase s1').erase lv1').erase dsEs) ⋆
       lkRtMetaMem rt { rm12 with liveObjs := 8 } ⋆ array64 dsPtr (ds1.set 0 lv1') ⋆
       region (dsPtr + 128#64) (dsCap - 128) ⋆
       LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
       LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆
       LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆ R) m13 →
      Q () m13) :
    sfExprPsetDestroyGenSpec (rt, st + 160#64, ()) m10 (fun () m11a =>
      sfExprPsetDestroyGenSpec (rt, st + 184#64, ()) m11a (fun () m12 =>
        ∃ (e0 v0 : BitVec 64) (R2 : Mem 64 → Prop),
          (cell64 (st + 16#64) e0 ⋆ cell64 (st + 208#64) v0 ⋆ R2) m12 ∧
          ∀ m13, (cell64 (st + 16#64) 0#64 ⋆ cell64 (st + 208#64) 0#64 ⋆ R2) m13 →
            Q () m13)
        (fun _ _ _ _ => False)) (fun _ _ _ _ => False) := by
  dsimp only at hm10
  let ps1 : List LkExprPairEntryVal :=
    (List.replicate 16 LkExprPairEntryVal.empty).set sfSlotJ
      ⟨s1', o.s1, lkDataHash sfSort1Data, lkDataHash sfSort1Data, 1#64⟩
  let Mlv1' : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr lv1' (lkMkCtorHdr 1 1 8) ⋆
    cell64 (lv1' + 8#64) 1#64 ⋆ cell64 (lv1' + 16#64) sfLv1Data ⋆
    region (lv1' + 24#64) (lv1'Cap - 24)
  let Ms1'Rest : Mem 64 → Prop :=
    cell64 (s1' + 8#64) lv1' ⋆ cell64 (s1' + 16#64) sfSort1Data ⋆
    region (s1' + 24#64) (s1'Cap - 24)
  let FdsKeep : Mem 64 → Prop :=
    region (dsEs + BitVec.ofNat 64 (16 * 32)) (dsAlloc - 16 * 32) ⋆
    region (dsPtr + 128#64) (dsCap - 128) ⋆
    LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
    LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
    sfNameGenMem (st + 24#64) 1#64 0#64 ⋆
    cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) env ⋆
    lkExprMapHdrMem (st + 40#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (st + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (st + 112#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (st + 184#64) 0#64 0#64 0#64 ⋆ cell64 (st + 208#64) (sfEnvVerTag env 0#64) ⋆ R
  refine ⟨dsEs, 16#64, 1#64,
    MultiHeapInv rt regs3 L3 ⋆ lkRtMetaMem rt { rm12 with liveObjs := 10 } ⋆ array64 dsPtr ds1 ⋆
    LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr s1' (lkMkCtorHdr 3 1 8) ⋆ Mlv1' ⋆ Ms1'Rest ⋆ FdsKeep, ?_⟩
  rw [ite_eq_right hdsNe]
  refine ⟨ps1, by simp [ps1], by simp [ps1],
    by dsimp only [FdsKeep, Mlv1', Ms1'Rest, ps1] at hm10 ⊢
       unfold lkExprPsetBufFoot at hm10; rw [ite_eq_right hdsNe] at hm10
       framecalc using hm10, ?_⟩
  refine sf_exprPset_clear_1slot rt dsEs (lkExprPsetHdrMem (st + 160#64) dsEs 16#64 1#64)
    (List.replicate 16 LkExprPairEntryVal.empty) sfSlotJ (by simp [sfSlotJ_lt])
    ⟨s1', o.s1, lkDataHash sfSort1Data, lkDataHash sfSort1Data, 1#64⟩ rfl
    (fun idx hi _ => by rw [List.getElem_replicate]; decide) m10 _ ?_
  dsimp only
  let Rds1 : Mem 64 → Prop :=
    lkExprPsetHdrMem (st + 160#64) dsEs 16#64 1#64 ⋆ lkExprPsetEntriesMem dsEs ps1 ⋆
    LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆ FdsKeep
  refine sfDecGen_free_sortSucc_fast16 (u := 1#64) (ed := sfSort1Data) (ld := sfLv1Data)
    (regs := regs3) (rm := { rm12 with liveObjs := 10 }) (ds := ds1) (R := Rds1)
    hs1'Ne hnsS1' hlv1'Ne hnsLv1' hs1'Ge hs1'Fit hlv1'Ge hlv1'Fit hL3_s1' hL3_lv1'
    (by dsimp; omega) (by dsimp; omega) hrmDl hrmDc hds1Len
    (by dsimp only [Mlv1', Ms1'Rest, Rds1, FdsKeep, ps1] at hm10 ⊢
        unfold lkExprPsetBufFoot at hm10; rw [ite_eq_right hdsNe] at hm10
        rw [hrmDs]; framecalc using hm10)
    fun regs4 m10a hg4 hm10a =>
      sfDecChild_scalar rt m10a _ ⟨rfl, Rds1, hm10a, fun regs5 m10b hg5 hm10b => ?_⟩
  have hrm8 : ({ rm12 with delLen := 0, liveObjs := 10 - 2 } : LkRtMeta) =
      { rm12 with liveObjs := 8 } := by cases rm12; simp_all
  rw [hrm8, hrmDs] at hm10b
  refine ⟨MultiHeapInv rt regs5 ((L3.erase s1').erase lv1') ⋆
    lkRtMetaMem rt { rm12 with liveObjs := 8 } ⋆ array64 dsPtr (ds1.set 0 lv1') ⋆
    LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆ FdsKeep,
    by dsimp only [Rds1, ps1] at hm10b; framecalc using hm10b,
    sfDecGen_nonFree_shared (hdr := lkIncRcN (lkMkCtorHdr 3 1 8) 1) hnsS1 hs1Ne
      (by decide) (by decide)
    (by dsimp only [Rds1] at hm10b; framecalc using hm10b) fun m10c hm10c => ?_⟩
  rw [show ({ lkIncRcN (lkMkCtorHdr 3 1 8) 1 with rc :=
    (lkIncRcN (lkMkCtorHdr 3 1 8) 1).rc - 1#32 } : LeanObjHdr) =
    lkMkCtorHdr 3 1 8 by decide] at hm10c
  let FdsDone : Mem 64 → Prop :=
    MultiHeapInv rt regs5 ((L3.erase s1').erase lv1') ⋆
    lkRtMetaMem rt { rm12 with liveObjs := 8 } ⋆ array64 dsPtr (ds1.set 0 lv1') ⋆
    LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆ FdsKeep
  refine ⟨FdsDone, by dsimp only [FdsDone, FdsKeep, ps1] at hm10c ⊢; framecalc using hm10c,
    fun m10d hm10d => ?_⟩
  refine ⟨lkExprPsetEntriesMem dsEs ((List.replicate 16 LkExprPairEntryVal.empty).set sfSlotJ
    LkExprPairEntryVal.empty) ⋆ FdsDone, by framecalc using hm10d, fun m10e hm10e => ?_⟩
  let RdsFree : Mem 64 → Prop :=
    lkExprPsetHdrMem (st + 160#64) dsEs 16#64 0#64 ⋆
    lkRtMetaMem rt { rm12 with liveObjs := 8 } ⋆ array64 dsPtr (ds1.set 0 lv1') ⋆
    region (dsPtr + 128#64) (dsCap - 128) ⋆
    LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
    LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆
    LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
    sfNameGenMem (st + 24#64) 1#64 0#64 ⋆
    cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) env ⋆
    lkExprMapHdrMem (st + 40#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (st + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (st + 112#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (st + 184#64) 0#64 0#64 0#64 ⋆ cell64 (st + 208#64) (sfEnvVerTag env 0#64) ⋆ R
  have hdsReg : (region dsEs dsAlloc ⋆
      (MultiHeapInv rt regs5 ((L3.erase s1').erase lv1') ⋆ RdsFree)) m10e := by
    have hfoot : (lkExprPsetBufFoot dsEs 16#64
        ((List.replicate 16 LkExprPairEntryVal.empty).set sfSlotJ LkExprPairEntryVal.empty)
          dsAlloc ⋆
        (MultiHeapInv rt regs5 ((L3.erase s1').erase lv1') ⋆ RdsFree)) m10e := by
      unfold lkExprPsetBufFoot; rw [ite_eq_right hdsNe]
      dsimp only [FdsDone, FdsKeep, RdsFree] at hm10e ⊢; framecalc using hm10e
    exact lkExprPsetBuf_to_region hdsNe (by simp) (by simpa using hdsGe) hdsFit hfoot
  refine ⟨regs5, (L3.erase s1').erase lv1', RdsFree, ?_⟩
  rw [ite_eq_right hdsNe]
  refine ⟨dsAlloc, hL3_ds, by framecalc using hdsReg, fun regs6 m11 hg6 hm11 => ?_⟩
  refine ⟨_, by dsimp only [RdsFree] at hm11; framecalc using hm11, fun m11a hm11a => ?_⟩
  refine ⟨0#64, 0#64, 0#64, _, by framecalc using hm11a, fun m12 hm12 => ?_⟩
  refine ⟨env, sfEnvVerTag env 0#64, _, by framecalc using hm12, fun m13 hm13 => ?_⟩
  let RstDone : Mem 64 → Prop :=
    MultiHeapInv rt regs6 (((L3.erase s1').erase lv1').erase dsEs) ⋆
    lkRtMetaMem rt { rm12 with liveObjs := 8 } ⋆ array64 dsPtr (ds1.set 0 lv1') ⋆
    region (dsPtr + 128#64) (dsCap - 128) ⋆
    LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
    LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆
    LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆ R
  have hstReg : (region st 216 ⋆ RstDone) m13 :=
    sf_tcState_to_region216 (st := st) (m := m13)
      (by unfold sfTcStateMem; dsimp only [RstDone]; framecalc using hm13)
  exact hK regs6 m13 (sf_geom_trans hg4 (sf_geom_trans hg5 hg6))
    (by dsimp only [RstDone] at hstReg; framecalc using hstReg)

private theorem sf_destroy_tc_state_defP0
    {rt st env sKf ngPfx chkEs dsEs lv2 s2 lv1' s1' : BitVec 64}
    {sKfCap ngCap chkAlloc dsAlloc lv2Cap s2Cap lv1'Cap s1'Cap i2 : Nat}
    {o : SfDefP0Objs} {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hskNe : sKf ≠ 0#64) (hnsSk : isTaggedScalar sKf =
      false) (hskGe : 46 ≤ sKfCap) (hskFit : sKfCap ≤ 2 ^ 64)
    (hngNe : ngPfx ≠ 0#64) (hnsNg : isTaggedScalar ngPfx =
      false) (hngGe : 32 ≤ ngCap) (hngFit : ngCap ≤ 2 ^ 64)
    (hlv2Ne : lv2 ≠ 0#64) (hnsLv2 : isTaggedScalar lv2 =
      false) (hlv2Ge : 24 ≤ lv2Cap) (hlv2Fit : lv2Cap ≤ 2 ^ 64)
    (hs2Ne : s2 ≠ 0#64) (hnsS2 : isTaggedScalar s2 =
      false) (hs2Ge : 24 ≤ s2Cap) (hs2Fit : s2Cap ≤ 2 ^ 64)
    (hlv1'Ne : lv1' ≠ 0#64) (hnsLv1' : isTaggedScalar lv1' =
      false) (hlv1'Ge : 24 ≤ lv1'Cap) (hlv1'Fit : lv1'Cap ≤ 2 ^ 64)
    (hs1'Ne : s1' ≠ 0#64) (hnsS1' : isTaggedScalar s1' =
      false) (hs1'Ge : 24 ≤ s1'Cap) (hs1'Fit : s1'Cap ≤ 2 ^ 64)
    (hchkNe : chkEs ≠ 0#64) (hchkGe : 384 ≤ chkAlloc) (hchkFit : chkAlloc ≤ 2 ^ 64)
    (hdsNe : dsEs ≠ 0#64) (hdsGe : 512 ≤ dsAlloc) (hdsFit : dsAlloc ≤ 2 ^ 64)
    (hi2Lt : i2 < 16) (hi2Ne : i2 ≠ sfSlotI1)
    (hwfO : o.Wf) (hlo14 : rm.liveObjs = 14) (hds0 : rm.delStack = 0#64) (hdl0 : rm.delLen =
      0) (hdc0 : rm.delCap = 0)
    -- Exact liveness of all 8 temporary allocations (erased in destroy order: ngPfx, sKf, s2, lv2,
    -- chkEs, s1', lv1', dsEs)
    (hlvNg : live ngPfx = some ngCap)
    (hlvSk : (live.erase ngPfx) sKf = some sKfCap)
    (hlvS2 : ((live.erase ngPfx).erase sKf) s2 = some s2Cap)
    (hlvLv2 : (((live.erase ngPfx).erase sKf).erase s2) lv2 = some lv2Cap)
    (hlvChk : ((((live.erase ngPfx).erase sKf).erase s2).erase lv2) chkEs = some chkAlloc)
    (hlvS1' : (((((live.erase ngPfx).erase sKf).erase s2).erase lv2).erase chkEs) s1' = some s1'Cap)
    (hlvLv1' : ((((((live.erase ngPfx).erase sKf).erase s2).erase lv2).erase chkEs).erase s1') lv1'
      = some lv1'Cap)
    (hlvDs : (((((((live.erase ngPfx).erase sKf).erase s2).erase lv2).erase chkEs).erase s1').erase
      lv1') dsEs = some dsAlloc)
    (hbud : SfHeapBudget1 regs live 20)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
           sfTcStateMem st rt 0#64 env ngPfx 0#64
             chkEs 16#64 2#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
             dsEs 16#64 1#64 0#64 0#64 0#64 (sfEnvVerTag env 0#64) ⋆
           lkExprMapBufFoot chkEs 16#64
             (((List.replicate 16 LkExprMapEntryVal.empty).set sfSlotI1
               ⟨o.s1, s2, lkDataHash sfSort1Data, 1#32⟩).set i2
               ⟨o.s0, s1', lkDataHash sfSort0Data, 1#32⟩) chkAlloc ⋆
           lkExprPsetBufFoot dsEs 16#64
             ((List.replicate 16 LkExprPairEntryVal.empty).set sfSlotJ
               ⟨s1', o.s1, lkDataHash sfSort1Data, lkDataHash sfSort1Data, 1#64⟩) dsAlloc ⋆
           LeanObjHdr.bytesRep.atPtr sKf lkStrHdr ⋆
           cell64 (sKf + 8#64) 14#64 ⋆ cell64 (sKf + 16#64) 14#64 ⋆ cell64 (sKf + 24#64) 13#64 ⋆
           bytes (sKf + 32#64) (sfKernelFreshBytes ++ [0]) ⋆ region (sKf + 46#64) (sKfCap - 46) ⋆
           LeanObjHdr.bytesRep.atPtr ngPfx (lkMkCtorHdr 1 2 8) ⋆
           cell64 (ngPfx + 8#64) 1#64 ⋆ cell64 (ngPfx + 16#64) sKf ⋆
           cell64 (ngPfx + 24#64) sfNameKfHash ⋆ region (ngPfx + 32#64) (ngCap - 32) ⋆
           LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
           LeanObjHdr.bytesRep.atPtr o.s1 { lkMkCtorHdr 3 1 8 with rc := 3#32 } ⋆
           LeanObjHdr.bytesRep.atPtr o.s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
           LeanObjHdr.bytesRep.atPtr lv2 (lkMkCtorHdr 1 1 8) ⋆
           cell64 (lv2 + 8#64) o.lv1 ⋆ cell64 (lv2 + 16#64) sfLv2Data ⋆
             region (lv2 + 24#64) (lv2Cap - 24) ⋆
           LeanObjHdr.bytesRep.atPtr s2 (lkMkCtorHdr 3 1 8) ⋆
           cell64 (s2 + 8#64) lv2 ⋆ cell64 (s2 + 16#64) sfSort2Data ⋆
             region (s2 + 24#64) (s2Cap - 24) ⋆
           LeanObjHdr.bytesRep.atPtr lv1' (lkMkCtorHdr 1 1 8) ⋆
           cell64 (lv1' + 8#64) 1#64 ⋆ cell64 (lv1' + 16#64) sfLv1Data ⋆
             region (lv1' + 24#64) (lv1'Cap - 24) ⋆
           LeanObjHdr.bytesRep.atPtr s1' (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
           cell64 (s1' + 8#64) lv1' ⋆ cell64 (s1' + 16#64) sfSort1Data ⋆
             region (s1' + 24#64) (s1'Cap - 24) ⋆
           R) m)
    (hK : ∀ (dsPtr : BitVec 64) (dsCap : Nat) (ds : List (BitVec 64))
            (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom regs regs' →
      dsPtr ≠ 0#64 → dsPtr.toNat % 16 = 0 → 128 ≤ dsCap → dsCap = allocCap 128 → dsCap ≤ 2 ^ 64 →
      live dsPtr = none → ds.length = 16 →
      let liveEnd :=
        ((((((((live.insert dsPtr dsCap).erase ngPfx).erase sKf).erase s2).erase lv2).erase
          chkEs).erase s1').erase lv1').erase dsEs
      (MultiHeapInv rt regs' liveEnd ⋆
       lkRtMetaMem rt { rm with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 8 } ⋆
       array64 dsPtr ds ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
       region st 216 ⋆
       LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
       LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆
       LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆ R) m' →
      Q () m') :
    sfTcStateDestroyGenSpec (st, ()) m Q (fun _ _ _ _ => False) := by
  rcases hwfO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hlv1Ne, hnsLv1, _, _, hs1Ne, hnsS1, _, _, hs0Ne, hnsS0, _, _⟩
  let es2 := ((List.replicate 16 LkExprMapEntryVal.empty).set sfSlotI1
    ⟨o.s1, s2, lkDataHash sfSort1Data, 1#32⟩).set i2 ⟨o.s0, s1', lkDataHash sfSort0Data, 1#32⟩
  let ps1 := (List.replicate 16 LkExprPairEntryVal.empty).set sfSlotJ
    ⟨s1', o.s1, lkDataHash sfSort1Data, lkDataHash sfSort1Data, 1#64⟩
  let StFixed : Mem 64 → Prop :=
    cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) env ⋆
    lkExprMapHdrMem (st + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapHdrMem (st + 112#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetHdrMem (st + 184#64) 0#64 0#64 0#64 ⋆ cell64 (st + 208#64) (sfEnvVerTag env 0#64)
  let Mds : Mem 64 → Prop :=
    lkExprPsetHdrMem (st + 160#64) dsEs 16#64 1#64 ⋆ lkExprPsetBufFoot dsEs 16#64 ps1 dsAlloc
  let Mlv1' : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr lv1' (lkMkCtorHdr 1 1 8) ⋆
    cell64 (lv1' + 8#64) 1#64 ⋆ cell64 (lv1' + 16#64) sfLv1Data ⋆
      region (lv1' + 24#64) (lv1'Cap - 24)
  let Ms1'Rest : Mem 64 → Prop :=
    cell64 (s1' + 8#64) lv1' ⋆ cell64 (s1' + 16#64) sfSort1Data ⋆ region (s1' + 24#64) (s1'Cap - 24)
  let Ms2Full : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr lv2 (lkMkCtorHdr 1 1 8) ⋆
    cell64 (lv2 + 8#64) o.lv1 ⋆ cell64 (lv2 + 16#64) sfLv2Data ⋆
      region (lv2 + 24#64) (lv2Cap - 24) ⋆
    LeanObjHdr.bytesRep.atPtr s2 (lkMkCtorHdr 3 1 8) ⋆
    cell64 (s2 + 8#64) lv2 ⋆ cell64 (s2 + 16#64) sfSort2Data ⋆ region (s2 + 24#64) (s2Cap - 24)
  -- Helper: `live.insert dsPtr dsCap` preserves erasure order since `live dsPtr = none`
  have hInsErase : ∀ (A : AllocMap) (x p : BitVec 64) (c : Nat),
    A x = some c → A p = none → x ≠ p :=
    fun A x p c hx hp heq => by subst heq; rw [hp] at hx; cases hx
  refine ⟨rt, _, by unfold sfTcStateMem at hm; framecalc using hm, ?_⟩
  -- 1. `lk_ngen_destroy`: `sfDecGen_free_nameStr_grow0` frees `ngPfx → sKf`, growing `del_stack: 0
  -- → 16`!
  refine ⟨ngPfx, 0#64, _, by unfold sfTcStateMem at hm; framecalc using hm, fun m1 hm1 => ?_⟩
  refine sfDecGen_free_nameStr_grow0 (bs := sfKernelFreshBytes) hngNe hnsNg hskNe hnsSk rfl
    hngGe hngFit (by simp [sfKernelFreshBytes]; omega) hskFit hlvNg hlvSk
    (by omega) (by omega) hds0 hdl0 hdc0
    (sf_noOom m1 hbud (by decide) (by decide) ⟨_, by framecalc using hm1⟩)
    (m := m1) (by
      have h46 : (32 + sfKernelFreshBytes.length + 1) = 46 := by decide
      rw [h46]; framecalc using hm1)
    fun dsPtr dsCap ds0 regs1 m2 hg1 hdsPtrNe hdsPtrAl hdsCapGe hdsCapEq hdsCapFit hnoneDsPtr
      hds0Len hm2 => ?_
  rw [hlo14] at hm2
  -- Derive `dsPtr` is distinct from every remaining temp alloc (`s2, lv2, chkEs, s1', lv1', dsEs`)
  have hNeFromErase : ∀ (A : AllocMap) (x y : BitVec 64) (cx : Nat),
    (A.erase y) x = some cx → A x = some cx := by
    intro A x y cx h; unfold AllocMap.erase at h; split at h
    · cases h
    · exact h
  have hlive0_s2 : live s2 = some s2Cap := hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ hlvS2)
  have hlive0_lv2 : live lv2 = some lv2Cap :=
    hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ hlvLv2))
  have hlive0_chk : live chkEs = some chkAlloc :=
    hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ hlvChk)))
  have hlive0_s1' : live s1' = some s1'Cap :=
    hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _
      (hNeFromErase _ _ _ _ hlvS1'))))
  have hlive0_lv1' : live lv1' = some lv1'Cap :=
    hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _
      (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ hlvLv1')))))
  have hlive0_ds : live dsEs = some dsAlloc :=
    hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _
      (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ (hNeFromErase _ _ _ _ hlvDs))))))
  have hdsP_s2 := (hInsErase _ _ _ _ hlive0_s2 hnoneDsPtr).symm
  have hdsP_lv2 := (hInsErase _ _ _ _ hlive0_lv2 hnoneDsPtr).symm
  have hdsP_chk := (hInsErase _ _ _ _ hlive0_chk hnoneDsPtr).symm
  have hdsP_s1' := (hInsErase _ _ _ _ hlive0_s1' hnoneDsPtr).symm
  have hdsP_lv1' := (hInsErase _ _ _ _ hlive0_lv1' hnoneDsPtr).symm
  have hdsP_ds := (hInsErase _ _ _ _ hlive0_ds hnoneDsPtr).symm
  have hL2_eq : ∀ (A : AllocMap) (x : BitVec 64) (cx : Nat),
      (A.erase ngPfx).erase sKf = (A.erase ngPfx).erase sKf := fun _ _ _ => rfl
  let L2 := ((live.insert dsPtr dsCap).erase ngPfx).erase sKf
  have hL2_s2 : L2 s2 = some s2Cap := by
    dsimp only [L2]; rw [sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ hlvNg hnoneDsPtr).symm,
      sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ (hNeFromErase _ _ _ _ hlvSk) hnoneDsPtr).symm,
      sf_allocMap_insert_ne _ _ hdsP_s2.symm, hlvS2]
  have hL2_lv2 : (L2.erase s2) lv2 = some lv2Cap := by
    dsimp only [L2]; rw [sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ hlvNg hnoneDsPtr).symm,
      sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ (hNeFromErase _ _ _ _ hlvSk) hnoneDsPtr).symm,
      sf_allocMap_erase_insert_ne hdsP_s2, sf_allocMap_insert_ne _ _ hdsP_lv2.symm, hlvLv2]
  have hL2_chk : ((L2.erase s2).erase lv2) chkEs = some chkAlloc := by
    dsimp only [L2]; rw [sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ hlvNg hnoneDsPtr).symm,
      sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ (hNeFromErase _ _ _ _ hlvSk) hnoneDsPtr).symm,
      sf_allocMap_erase_insert_ne hdsP_s2, sf_allocMap_erase_insert_ne hdsP_lv2,
      sf_allocMap_insert_ne _ _ hdsP_chk.symm, hlvChk]
  have hL2_s1' : (((L2.erase s2).erase lv2).erase chkEs) s1' = some s1'Cap := by
    dsimp only [L2]; rw [sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ hlvNg hnoneDsPtr).symm,
      sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ (hNeFromErase _ _ _ _ hlvSk) hnoneDsPtr).symm,
      sf_allocMap_erase_insert_ne hdsP_s2, sf_allocMap_erase_insert_ne hdsP_lv2,
      sf_allocMap_erase_insert_ne hdsP_chk, sf_allocMap_insert_ne _ _ hdsP_s1'.symm, hlvS1']
  have hL2_lv1' : ((((L2.erase s2).erase lv2).erase chkEs).erase s1') lv1' = some lv1'Cap := by
    dsimp only [L2]; rw [sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ hlvNg hnoneDsPtr).symm,
      sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ (hNeFromErase _ _ _ _ hlvSk) hnoneDsPtr).symm,
      sf_allocMap_erase_insert_ne hdsP_s2, sf_allocMap_erase_insert_ne hdsP_lv2,
      sf_allocMap_erase_insert_ne hdsP_chk, sf_allocMap_erase_insert_ne hdsP_s1',
      sf_allocMap_insert_ne _ _ hdsP_lv1'.symm, hlvLv1']
  have hL2_ds : (((((L2.erase s2).erase lv2).erase chkEs).erase s1').erase lv1') dsEs =
    some dsAlloc := by
    dsimp only [L2]; rw [sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ hlvNg hnoneDsPtr).symm,
      sf_allocMap_erase_insert_ne (hInsErase _ _ _ _ (hNeFromErase _ _ _ _ hlvSk) hnoneDsPtr).symm,
      sf_allocMap_erase_insert_ne hdsP_s2, sf_allocMap_erase_insert_ne hdsP_lv2,
      sf_allocMap_erase_insert_ne hdsP_chk, sf_allocMap_erase_insert_ne hdsP_s1',
      sf_allocMap_erase_insert_ne hdsP_lv1', sf_allocMap_insert_ne _ _ hdsP_ds.symm, hlvDs]
  -- 2. `infer_type_chk` (`st + 40#64`): 2-slot clear via `sf_exprMap_clear_2slots` + free `chkEs`!
  let rm12 : LkRtMeta := { rm with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 12 }
  let Fmap : Mem 64 → Prop :=
    sfNameGenMem (st + 24#64) 1#64 0#64 ⋆ StFixed ⋆ Mds ⋆
    region (chkEs + BitVec.ofNat 64 (16 * 24)) (chkAlloc - 16 * 24) ⋆
    region (dsPtr + 128#64) (dsCap - 128) ⋆ Mlv1' ⋆ Ms1'Rest ⋆ R
  have hm2Pack : (lkExprMapHdrMem (st + 40#64) chkEs 16#64 2#64 ⋆
      lkExprMapEntriesMem chkEs es2 ⋆
      MultiHeapInv rt regs1 L2 ⋆ lkRtMetaMem rt rm12 ⋆ array64 dsPtr ds0 ⋆
      LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr o.s1 { lkMkCtorHdr 3 1 8 with rc := 3#32 } ⋆
      LeanObjHdr.bytesRep.atPtr o.s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr s1' (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
      Ms2Full ⋆ Fmap) m2 := by
    unfold lkExprMapBufFoot at hm2; rw [ite_eq_right hchkNe] at hm2
    dsimp only [L2, rm12, Fmap, StFixed, Mds, Mlv1', Ms1'Rest, Ms2Full, es2, ps1] at hm2 ⊢
    framecalc using hm2
  refine ⟨chkEs, 16#64, 2#64,
    MultiHeapInv rt regs1 L2 ⋆ lkRtMetaMem rt rm12 ⋆ array64 dsPtr ds0 ⋆
    LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr o.s1 { lkMkCtorHdr 3 1 8 with rc := 3#32 } ⋆
    LeanObjHdr.bytesRep.atPtr o.s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr s1' (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆ Ms2Full ⋆ Fmap, ?_⟩
  rw [ite_eq_right hchkNe]
  refine ⟨es2, by simp [es2], by simp [es2], by framecalc using hm2Pack, ?_⟩
  -- Continuation after `sf_exprMap_clear_2slots` (works identically for both slot orderings!)
  have hAfterChkClear : ∀ (regs2 : List RegionEntry) (ds1 : List (BitVec 64)) (m3 : Mem 64)
      (cur2 : List LkExprMapEntryVal),
      SameRegionsGeom regs1 regs2 → ds1.length = 16 → cur2.length = 16 →
      (lkExprMapHdrMem (st + 40#64) chkEs 16#64 2#64 ⋆
       lkExprMapEntriesMem chkEs cur2 ⋆
       MultiHeapInv rt regs2 ((L2.erase s2).erase lv2) ⋆
       lkRtMetaMem rt { rm12 with liveObjs := 10 } ⋆ array64 dsPtr ds1 ⋆
       LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
       LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
       LeanObjHdr.bytesRep.atPtr s1' (lkMkCtorHdr 3 1 8) ⋆ Fmap) m3 →
      ∃ R1, (lkExprMapHdrMem (st + 40#64) chkEs 16#64 2#64 ⋆ R1) m3 ∧
        ∀ m4, (lkExprMapHdrMem (st + 40#64) chkEs 16#64 0#64 ⋆ R1) m4 →
          c0MheapFreeSpec (rt, chkEs, ()) m4 (fun _ m5 =>
            ∃ R2, (lkExprMapHdrMem (st + 40#64) chkEs 16#64 0#64 ⋆ R2) m5 ∧
            ∀ m6, (lkExprMapHdrMem (st + 40#64) 0#64 0#64 0#64 ⋆ R2) m6 →
              sfExprMapDestroyGenSpec (rt, st + 64#64, ()) m6 (fun () m7 =>
                sfExprMapDestroyGenSpec (rt, st + 88#64, ()) m7 (fun () m8 =>
                  sfExprMapDestroyGenSpec (rt, st + 112#64, ()) m8 (fun () m9 =>
                    sfExprMapDestroyGenSpec (rt, st + 136#64, ()) m9 (fun () m10 =>
                      sfExprPsetDestroyGenSpec (rt, st + 160#64, ()) m10 (fun () m11 =>
                        sfExprPsetDestroyGenSpec (rt, st + 184#64, ()) m11 (fun () m12 =>
                          ∃ (e0 v0 : BitVec 64) (R8 : Mem 64 → Prop),
                            (cell64 (st + 16#64) e0 ⋆ cell64 (st + 208#64) v0 ⋆ R8) m12 ∧
                            ∀ m13, (cell64 (st + 16#64) 0#64 ⋆ cell64 (st + 208#64) 0#64 ⋆ R8) m13 →
                              Q () m13) (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
                (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) (fun _ _ _ _ => False) := by
    intro regs2 ds1 m3 cur2 hg2 hds1Len hcur2Len hm3
    refine ⟨_, by framecalc using hm3, fun m4 hm4 => ?_⟩
    -- Free `chkEs` (`chkAlloc`)
    let Rchk4 : Mem 64 → Prop :=
      lkExprMapHdrMem (st + 40#64) chkEs 16#64 0#64 ⋆
      MultiHeapInv rt regs2 ((L2.erase s2).erase lv2) ⋆
      lkRtMetaMem rt { rm12 with liveObjs := 10 } ⋆ array64 dsPtr ds1 ⋆
      LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
      LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
      LeanObjHdr.bytesRep.atPtr s1' (lkMkCtorHdr 3 1 8) ⋆
      sfNameGenMem (st + 24#64) 1#64 0#64 ⋆ StFixed ⋆ Mds ⋆
      region (dsPtr + 128#64) (dsCap - 128) ⋆ Mlv1' ⋆ Ms1'Rest ⋆ R
    have hchkReg : (region chkEs chkAlloc ⋆ Rchk4) m4 := by
      have hfoot : (lkExprMapBufFoot chkEs 16#64 cur2 chkAlloc ⋆ Rchk4) m4 := by
        unfold lkExprMapBufFoot; rw [ite_eq_right hchkNe]
        dsimp only [Fmap, Rchk4, StFixed, Mds, Mlv1', Ms1'Rest] at hm4 ⊢; framecalc using hm4
      exact lkExprMapBuf_to_region hchkNe (by simpa using hcur2Len) (by simpa using hchkGe) hchkFit
        hfoot
    refine ⟨regs2, (L2.erase s2).erase lv2,
      lkExprMapHdrMem (st + 40#64) chkEs 16#64 0#64 ⋆
      lkRtMetaMem rt { rm12 with liveObjs := 10 } ⋆ array64 dsPtr ds1 ⋆
      LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
      LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
      LeanObjHdr.bytesRep.atPtr s1' (lkMkCtorHdr 3 1 8) ⋆
      sfNameGenMem (st + 24#64) 1#64 0#64 ⋆ StFixed ⋆ Mds ⋆
      region (dsPtr + 128#64) (dsCap - 128) ⋆ Mlv1' ⋆ Ms1'Rest ⋆ R, ?_⟩
    rw [ite_eq_right hchkNe]
    refine ⟨chkAlloc, hL2_chk, by dsimp only [Rchk4] at hchkReg; framecalc using hchkReg,
      fun regs3 m5 hg3 hm5 => ?_⟩
    refine ⟨_, by framecalc using hm5, fun m6 hm6 => ?_⟩
    -- 3..6. 4 empty `ExprMap`s (`st + 64, 88, 112, 136`): all `es = 0#64`!
    refine ⟨0#64, 0#64, 0#64, _, by dsimp only [StFixed] at hm6; framecalc using hm6,
      fun m7 hm7 => ?_⟩
    refine ⟨0#64, 0#64, 0#64, _, by framecalc using hm7, fun m8 hm8 => ?_⟩
    refine ⟨0#64, 0#64, 0#64, _, by framecalc using hm8, fun m9 hm9 => ?_⟩
    refine ⟨0#64, 0#64, 0#64, _, by framecalc using hm9, fun m10 hm10 => ?_⟩
    -- 7..9. `defeq_success`, `defeq_failure`, zero `st`, pack `region st 216`!
    refine sf_destroy_tc_state_defP0_tail (env := env) (dsPtr := dsPtr) (dsCap := dsCap)
      (rm12 := rm12) (R := R) hlv1'Ne hnsLv1' hlv1'Ge hlv1'Fit
      hs1'Ne hnsS1' hs1'Ge hs1'Fit hdsNe hdsGe hdsFit hs1Ne hnsS1 rfl rfl rfl hds1Len
      hL2_s1' hL2_lv1' hL2_ds
      (by dsimp only [Mds, Mlv1', Ms1'Rest, ps1] at hm10 ⊢; framecalc using hm10)
      fun regs6 m13 hg46 hm13 =>
        hK dsPtr dsCap (ds1.set 0 lv1') regs6 m13
          (sf_geom_trans hg1 (sf_geom_trans hg2 (sf_geom_trans hg3 hg46)))
          hdsPtrNe hdsPtrAl hdsCapGe hdsCapEq hdsCapFit hnoneDsPtr (by simp [hds1Len])
          (by dsimp only [L2, rm12] at hm13; framecalc using hm13)
  -- Run `sf_exprMap_clear_2slots` on `(sfSlotI1, i2)` (handling BOTH orderings cleanly!)
  refine sf_exprMap_clear_2slots rt chkEs (lkExprMapHdrMem (st + 40#64) chkEs 16#64 2#64)
    (List.replicate 16 LkExprMapEntryVal.empty) sfSlotI1 i2 (by simp [sfSlotI1_lt]) (by
      simp
        [hi2Lt])
    hi2Ne.symm ⟨o.s1, s2, lkDataHash sfSort1Data, 1#32⟩ ⟨o.s0, s1', lkDataHash sfSort0Data, 1#32⟩
    rfl rfl (fun idx hi _ _ => by rw [List.getElem_replicate]; decide) m2 _ fun a b ea eb hord => ?_
  rcases hord with ⟨ha, hb, hea, heb⟩ | ⟨ha, hb, hea, heb⟩
  · -- Order 1: slot `(o.s1, s2)` first, then `(o.s0, s1')`
    rw [ha, hb, hea, heb]; dsimp only
    refine sfDecGen_nonFree_shared (hdr := { lkMkCtorHdr 3 1 8 with rc :=
      3#32 }) hnsS1 hs1Ne (by decide) (by decide)
      (by framecalc using hm2Pack) fun m2a hm2a => ?_
    rw [show ({ ({ lkMkCtorHdr 3 1 8 with rc := 3#32 } : LeanObjHdr) with rc :=
      3#32 - 1#32 } : LeanObjHdr) =
      lkIncRcN (lkMkCtorHdr 3 1 8) 1 by decide] at hm2a
    let Rord1 : Mem 64 → Prop :=
      lkExprMapHdrMem (st + 40#64) chkEs 16#64 2#64 ⋆ lkExprMapEntriesMem chkEs es2 ⋆
      LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr o.s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr s1' (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆ Fmap
    refine ⟨_, by framecalc using hm2a,
      sfDecGen_free_sortSucc_fast16 (u := o.lv1) (ed := sfSort2Data) (ld := sfLv2Data)
      (rm := rm12) (ds := ds0) (R := Rord1)
      hs2Ne hnsS2 hlv2Ne hnsLv2 hs2Ge hs2Fit hlv2Ge hlv2Fit hL2_s2 hL2_lv2
      (by dsimp only [rm12]; omega) (by dsimp only [rm12]; omega) rfl rfl hds0Len
      (by
        dsimp only [Ms2Full, Rord1, Fmap, StFixed, Mds, Mlv1', Ms1'Rest,
          es2] at hm2a ⊢; framecalc using hm2a) fun regs2 m2b hg2 hm2b => ?_⟩
    refine sfDecChild_shared (hdr :=
      lkIncRcN (lkMkCtorHdr 1 1 8) 1) hnsLv1 hlv1Ne (by decide) (by decide)
      (by dsimp only [Rord1] at hm2b; framecalc using hm2b) fun m2c hm2c => ?_
    rw [show ({ lkIncRcN (lkMkCtorHdr 1 1 8) 1 with rc :=
      (lkIncRcN (lkMkCtorHdr 1 1 8) 1).rc - 1#32 } : LeanObjHdr) =
      lkMkCtorHdr 1 1 8 by decide] at hm2c
    refine ⟨rfl, _, by framecalc using hm2c, fun regs3 m2d hg3 hm2d => ?_⟩
    rw [show rm12.liveObjs - 2 = 10 from rfl] at hm2d
    refine ⟨_, by framecalc using hm2d, fun m2e hm2e => ?_⟩
    refine sfDecGen_nonFree_shared (hdr :=
      lkIncRcN (lkMkCtorHdr 3 1 8) 1) hnsS0 hs0Ne (by decide) (by decide)
      (by framecalc using hm2e) fun m2f hm2f => ?_
    rw [show ({ lkIncRcN (lkMkCtorHdr 3 1 8) 1 with rc :=
      (lkIncRcN (lkMkCtorHdr 3 1 8) 1).rc - 1#32 } : LeanObjHdr) =
      lkMkCtorHdr 3 1 8 by decide] at hm2f
    refine ⟨_, by framecalc using hm2f,
      sfDecGen_nonFree_shared (hdr :=
        lkIncRcN (lkMkCtorHdr 3 1 8) 1) hnsS1' hs1'Ne (by decide) (by decide)
      (by framecalc using hm2f) fun m2g hm2g => ?_⟩
    rw [show ({ lkIncRcN (lkMkCtorHdr 3 1 8) 1 with rc :=
      (lkIncRcN (lkMkCtorHdr 3 1 8) 1).rc - 1#32 } : LeanObjHdr) =
      lkMkCtorHdr 3 1 8 by decide] at hm2g
    refine ⟨_, by framecalc using hm2g, fun m3 hm3 =>
      hAfterChkClear regs3 (ds0.set 0 lv2) m3
        (((List.replicate 16 LkExprMapEntryVal.empty).set sfSlotI1 LkExprMapEntryVal.empty).set i2
          LkExprMapEntryVal.empty)
        (sf_geom_trans hg2 hg3) (by simp [hds0Len]) (by simp)
        (by dsimp only [Fmap, StFixed, Mds, Mlv1', Ms1'Rest]; framecalc using hm3)⟩
  · -- Order 2: slot `(o.s0, s1')` first, then `(o.s1, s2)`
    rw [ha, hb, hea, heb]; dsimp only
    have hcomm : ((List.replicate 16 LkExprMapEntryVal.empty).set i2
        ⟨o.s0, s1', lkDataHash sfSort0Data, 1#32⟩).set sfSlotI1
        ⟨o.s1, s2, lkDataHash sfSort1Data, 1#32⟩ = es2 :=
      List.set_comm _ _ hi2Ne
    rw [hcomm]
    refine sfDecGen_nonFree_shared (hdr :=
      lkIncRcN (lkMkCtorHdr 3 1 8) 1) hnsS0 hs0Ne (by decide) (by decide)
      (by framecalc using hm2Pack) fun m2a hm2a => ?_
    rw [show ({ lkIncRcN (lkMkCtorHdr 3 1 8) 1 with rc :=
      (lkIncRcN (lkMkCtorHdr 3 1 8) 1).rc - 1#32 } : LeanObjHdr) =
      lkMkCtorHdr 3 1 8 by decide] at hm2a
    refine ⟨_, by framecalc using hm2a,
      sfDecGen_nonFree_shared (hdr :=
        lkIncRcN (lkMkCtorHdr 3 1 8) 1) hnsS1' hs1'Ne (by decide) (by decide)
      (by framecalc using hm2a) fun m2b hm2b => ?_⟩
    rw [show ({ lkIncRcN (lkMkCtorHdr 3 1 8) 1 with rc :=
      (lkIncRcN (lkMkCtorHdr 3 1 8) 1).rc - 1#32 } : LeanObjHdr) =
      lkMkCtorHdr 3 1 8 by decide] at hm2b
    refine ⟨_, by framecalc using hm2b, fun m2c hm2c => ?_⟩
    refine sfDecGen_nonFree_shared (hdr := { lkMkCtorHdr 3 1 8 with rc :=
      3#32 }) hnsS1 hs1Ne (by decide) (by decide)
      (by framecalc using hm2c) fun m2d hm2d => ?_
    rw [show ({ ({ lkMkCtorHdr 3 1 8 with rc := 3#32 } : LeanObjHdr) with rc :=
      3#32 - 1#32 } : LeanObjHdr) =
      lkIncRcN (lkMkCtorHdr 3 1 8) 1 by decide] at hm2d
    let Rord2 : Mem 64 → Prop :=
      lkExprMapHdrMem (st + 40#64) chkEs 16#64 2#64 ⋆
      lkExprMapEntriesMem chkEs (((List.replicate 16 LkExprMapEntryVal.empty).set i2
        LkExprMapEntryVal.empty).set sfSlotI1
        ⟨o.s1, s2, lkDataHash sfSort1Data, 1#32⟩) ⋆
      LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr o.s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
      LeanObjHdr.bytesRep.atPtr s1' (lkMkCtorHdr 3 1 8) ⋆ Fmap
    refine ⟨_, by framecalc using hm2d,
      sfDecGen_free_sortSucc_fast16 (u := o.lv1) (ed := sfSort2Data) (ld := sfLv2Data)
      (rm := rm12) (ds := ds0) (R := Rord2)
      hs2Ne hnsS2 hlv2Ne hnsLv2 hs2Ge hs2Fit hlv2Ge hlv2Fit hL2_s2 hL2_lv2
      (by dsimp only [rm12]; omega) (by dsimp only [rm12]; omega) rfl rfl hds0Len
      (by
        dsimp only [Ms2Full, Rord2, Fmap, StFixed, Mds, Mlv1',
          Ms1'Rest] at hm2d ⊢; framecalc using hm2d) fun regs2 m2e hg2 hm2e => ?_⟩
    refine sfDecChild_shared (hdr :=
      lkIncRcN (lkMkCtorHdr 1 1 8) 1) hnsLv1 hlv1Ne (by decide) (by decide)
      (by dsimp only [Rord2] at hm2e; framecalc using hm2e) fun m2f hm2f => ?_
    rw [show ({ lkIncRcN (lkMkCtorHdr 1 1 8) 1 with rc :=
      (lkIncRcN (lkMkCtorHdr 1 1 8) 1).rc - 1#32 } : LeanObjHdr) =
      lkMkCtorHdr 1 1 8 by decide] at hm2f
    refine ⟨rfl, _, by framecalc using hm2f, fun regs3 m2g hg3 hm2g => ?_⟩
    rw [show rm12.liveObjs - 2 = 10 from rfl] at hm2g
    refine ⟨_, by framecalc using hm2g, fun m3 hm3 =>
      hAfterChkClear regs3 (ds0.set 0 lv2) m3
        (((List.replicate 16 LkExprMapEntryVal.empty).set i2 LkExprMapEntryVal.empty).set sfSlotI1
          LkExprMapEntryVal.empty)
        (sf_geom_trans hg2 hg3) (by simp [hds0Len]) (by simp)
        (by dsimp only [Fmap, StFixed, Mds, Mlv1', Ms1'Rest]; framecalc using hm3)⟩

/-! ## 5. Complete Phase C (`sf_check_file_defP0`) -/

/-- Complete Phase C (`lk_sf_check_file_from_empty`) on decoded `SfDefP0Objs`:
returns **`0#32`**, frees ALL temporary buffers (`env`, `st`, `s_kf`, `ngPfx`, `ctx`, `ops`,
`tc`s, `lv2`, `s2`, `chkEs`, `lv1'`, `s1'`, `dsEs`, `envEs`), grows `del_stack: 0 → 16` (`dsPtr`),
and restores all 8 `SfDefP0Objs` to exact `rc = 1` with `liveObjs = 8`! -/
private theorem sf_check_file_defP0_envDestroy
    {rt env envEs dsPtr decls : BitVec 64} {eCap envAlloc dsCap : Nat}
    {o : SfDefP0Objs} {regs12 : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {ds : List (BitVec 64)} {R : Mem 64 → Prop} {m13 : Mem 64} {Q : Post [i32]}
    (hnmNe : o.nm ≠ 0#64) (hnsNm : isTaggedScalar o.nm = false)
    (hdNe : o.decl ≠ 0#64) (hnsD : isTaggedScalar o.decl = false)
    (henvEsNe : envEs ≠ 0#64) (henvEsGe : 512 ≤ envAlloc) (henvEsFit : envAlloc ≤ 2 ^ 64)
    (hnoneEnv : live env = none) (hev_env : envEs ≠ env) (hev12 : live envEs = none)
    (hdsp_ev : dsPtr ≠ envEs) (hdsp_env : dsPtr ≠ env)
    (hm13 :
      let L13 := ((live.insert env eCap).insert envEs envAlloc).insert dsPtr dsCap
      let slotP0 : LkEnvSlot := ⟨o.nm, sfNameP0Hash, o.decl, 1#64 ||| 0x100000000#64⟩
      let envSlots1 := (List.replicate 16 LkEnvSlot.empty).set (sfNameP0Hash &&& 15#64).toNat slotP0
      (MultiHeapInv rt regs12 L13 ⋆
       lkRtMetaMem rt { rm with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 8 } ⋆
       array64 dsPtr ds ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
       lkEnvFullMem env envEs 16#64 1#64 0#64 256#32 0#32 (0#64 + 2#64) 0#64 0#64 ⋆
       lkEnvSlots envEs envSlots1 ⋆ region (envEs + 512#64) (envAlloc - 512) ⋆
       region (env + 64#64) (eCap - 64) ⋆ cell64 decls o.decl ⋆
       LeanObjHdr.bytesRep.atPtr o.decl (lkIncRcN (lkMkCtorHdr 1 1 0) 1) ⋆
       cell64 (o.decl + 8#64) o.dv ⋆ region (o.decl + 16#64) (o.declCap - 16) ⋆
       LeanObjHdr.bytesRep.atPtr o.dv (lkMkCtorHdr 0 4 1) ⋆
       cell64 (o.dv + 8#64) o.cval ⋆ cell64 (o.dv + 16#64) o.s0 ⋆
       cell64 (o.dv + 24#64) 1#64 ⋆ cell64 (o.dv + 32#64) 1#64 ⋆
       cell (t := i8) (o.dv + 40#64) 1#8 ⋆ region (o.dv + 41#64) (o.dvCap - 41) ⋆
       LeanObjHdr.bytesRep.atPtr o.cval (lkMkCtorHdr 0 3 0) ⋆
       cell64 (o.cval + 8#64) o.nm ⋆ cell64 (o.cval + 16#64) 1#64 ⋆
       cell64 (o.cval + 24#64) o.s1 ⋆ region (o.cval + 32#64) (o.cvalCap - 32) ⋆
       LeanObjHdr.bytesRep.atPtr o.nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
       cell64 (o.nm + 8#64) 1#64 ⋆ cell64 (o.nm + 16#64) o.strP0 ⋆
       cell64 (o.nm + 24#64) sfNameP0Hash ⋆ region (o.nm + 32#64) (o.nmCap - 32) ⋆
       LeanObjHdr.bytesRep.atPtr o.strP0 lkStrHdr ⋆
       cell64 (o.strP0 + 8#64) 3#64 ⋆ cell64 (o.strP0 + 16#64) 3#64 ⋆
       cell64 (o.strP0 + 24#64) 2#64 ⋆ bytes (o.strP0 + 32#64) ([0x50, 0x30] ++ [0]) ⋆
       region (o.strP0 + 35#64) (o.strCap - 35) ⋆
       LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
       cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
       region (o.lv1 + 24#64) (o.lv1Cap - 24) ⋆
       LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆
       cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆
       region (o.s1 + 24#64) (o.s1Cap - 24) ⋆
       LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
       cell64 (o.s0 + 8#64) 1#64 ⋆ cell64 (o.s0 + 16#64) sfSort0Data ⋆
       region (o.s0 + 24#64) (o.s0Cap - 24) ⋆ R) m13)
    (hK : ∀ regs14 m15, SameRegionsGeom regs12 regs14 →
      (MultiHeapInv rt regs14 (live.insert dsPtr dsCap) ⋆
       lkRtMetaMem rt { rm with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 8 } ⋆
       array64 dsPtr ds ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
       cell64 decls o.decl ⋆ o.mem ⋆ R) m15 → Q (0#32, ()) m15) :
    lkEnvDestroySpec (rt, env, ()) m13 (fun () m14 =>
      ∃ regsF liveF RF, liveF env = some eCap ∧
        (MultiHeapInv rt regsF liveF ⋆ region env 64 ⋆ region (env + 64#64) (eCap - 64) ⋆ RF) m14 ∧
        ∀ regsF' m15, SameRegionsGeom regsF regsF' →
          (MultiHeapInv rt regsF' (liveF.erase env) ⋆ RF) m15 → Q (0#32, ()) m15)
      (fun _ _ _ _ => False) := by
  dsimp only at hm13
  let L13 := ((live.insert env eCap).insert envEs envAlloc).insert dsPtr dsCap
  let slotP0 : LkEnvSlot := ⟨o.nm, sfNameP0Hash, o.decl, 1#64 ||| 0x100000000#64⟩
  let envSlots1 := (List.replicate 16 LkEnvSlot.empty).set (sfNameP0Hash &&& 15#64).toNat slotP0
  refine ⟨envEs, 16#64, 1#64, 0#64, 256#32, 0#32, 0#64 + 2#64, 0#64, 0#64, emp, ?_⟩
  rw [ite_eq_right henvEsNe]
  refine ⟨envSlots1, envAlloc, by simp [envSlots1], by simpa using henvEsGe, henvEsFit, ?_⟩
  refine sf_env_destroy_1slot rt _ (sfNameP0Hash &&& 15#64).toNat
    (by rw [sf_bv64_and15_toNat]; omega) slotP0 (by dsimp only [slotP0]; decide) m13 _
    ⟨_, by framecalc using hm13⟩ ?_
  dsimp only [slotP0]
  refine show lkDecCoreSpec (rt, o.nm, ()) m13 _ (fun _ _ _ _ => False) from Or.inr (by
    dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right (by simp [hnmNe, hnsNm])]
    refine ⟨lkIncRcN (lkMkCtorHdr 1 2 8) 1, _, by decide, by framecalc using hm13,
      fun m13a hm13a => ?_⟩
    rw [sf_hdr_nm_dec2] at hm13a
    refine ⟨⟨_, by framecalc using hm13a⟩,
      show lkDecCoreSpec (rt, o.decl, ()) m13a _ (fun _ _ _ _ => False) from Or.inr (by
        dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right (by simp [hdNe, hnsD])]
        refine ⟨lkIncRcN (lkMkCtorHdr 1 1 0) 1, _, by decide, by framecalc using hm13a,
          fun m13b hm13b => ?_⟩
        rw [sf_hdr_decl_dec2] at hm13b
        have hL13_ev : L13 envEs = some envAlloc := by
          simp only [L13, AllocMap.insert, hdsp_ev.symm, ↓reduceIte]
        have hErEv : L13.erase envEs = (live.insert env eCap).insert dsPtr dsCap := by
          dsimp only [L13]
          rw [sf_allocMap_erase_insert_ne hdsp_ev,
              sf_allocMap_erase_insert_eq (by rw [sf_allocMap_insert_ne _ _ hev_env]; exact hev12)]
        refine ⟨⟨_, by framecalc using hm13b⟩, regs12, L13, _, hL13_ev,
          by framecalc using hm13b, fun regs13 m14 hg13 hm14 => ?_⟩
        rw [hErEv] at hm14
        let L14 := (live.insert env eCap).insert dsPtr dsCap
        have hL14_env : L14 env = some eCap := by
          simp only [L14, AllocMap.insert, hdsp_env.symm, ↓reduceIte]
        have hErEnv : L14.erase env = live.insert dsPtr dsCap := by
          dsimp only [L14]; rw [sf_allocMap_erase_insert_ne hdsp_env,
            sf_allocMap_erase_insert_eq hnoneEnv]
        let Renv14 : Mem 64 → Prop :=
          MultiHeapInv rt regs13 L14 ⋆
          lkRtMetaMem rt { rm with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 8 } ⋆
          array64 dsPtr ds ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
          region (env + 64#64) (eCap - 64) ⋆ cell64 decls o.decl ⋆ o.mem ⋆ R
        have henvReg : (region env 64 ⋆ Renv14) m14 :=
          sf_env_to_region64 (env := env) (m := m14) (by
            dsimp only [Renv14,
              L14]; unfold SfDefP0Objs.mem; framecalc using hm14)
        refine ⟨regs13, L14,
          lkRtMetaMem rt { rm with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 8 } ⋆
          array64 dsPtr ds ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
          cell64 decls o.decl ⋆ o.mem ⋆ R, hL14_env,
          by dsimp only [Renv14] at henvReg; framecalc using henvReg,
            fun regs14 m15 hg14 hm15 => ?_⟩
        rw [hErEnv] at hm15
        exact hK regs14 m15 (sf_geom_trans hg13 hg14) (by framecalc using hm15))⟩)

private theorem sf_check_file_erEnd {live : AllocMap}
    {env st sKf ngPfx lv2 s2 chkEs lv1' s1' dsEs envEs dsPtr : BitVec 64}
    {eCap stCap sKfCap ngCap lv2Cap s2Cap chkAlloc lv1'Cap s1'Cap dsAlloc envAlloc dsCap : Nat}
    (hnoneNg : (((live.insert env eCap).insert st stCap).insert sKf sKfCap) ngPfx = none)
    (hnoneSk : ((live.insert env eCap).insert st stCap) sKf = none)
    (hl2_6 : live lv2 = none) (hl2_st : lv2 ≠ st) (hl2_env : lv2 ≠ env)
    (hs2_7 : live s2 = none) (hs2_l2 : s2 ≠ lv2) (hs2_st : s2 ≠ st) (hs2_env : s2 ≠ env)
    (hck8 : live chkEs = none) (hck_st : chkEs ≠ st) (hck_env : chkEs ≠ env)
    (hl1_9 : live lv1' = none) (hl1_st : lv1' ≠ st) (hl1_env : lv1' ≠ env)
    (hs1_10 : live s1' = none) (hs1_l1 : s1' ≠ lv1') (hs1_st : s1' ≠ st) (hs1_env : s1' ≠ env)
    (hds11 : live dsEs = none) (hds_st : dsEs ≠ st) (hds_env : dsEs ≠ env)
    (hl2_ng : lv2 ≠ ngPfx) (hl2_sk : lv2 ≠ sKf)
    (hs2_ng : s2 ≠ ngPfx) (hs2_sk : s2 ≠ sKf)
    (hck_s2 : chkEs ≠ s2) (hck_l2 : chkEs ≠ lv2) (hck_ng : chkEs ≠ ngPfx) (hck_sk : chkEs ≠ sKf)
    (hl1_ck : lv1' ≠ chkEs) (hl1_s2 : lv1' ≠ s2) (hl1_l2 : lv1' ≠ lv2)
    (hl1_ng : lv1' ≠ ngPfx) (hl1_sk : lv1' ≠ sKf)
    (hs1_ck : s1' ≠ chkEs) (hs1_s2 : s1' ≠ s2) (hs1_l2 : s1' ≠ lv2)
    (hs1_ng : s1' ≠ ngPfx) (hs1_sk : s1' ≠ sKf)
    (hds_s1 : dsEs ≠ s1') (hds_l1 : dsEs ≠ lv1') (hds_ck : dsEs ≠ chkEs) (hds_s2 : dsEs ≠ s2)
    (hds_l2 : dsEs ≠ lv2) (hds_ng : dsEs ≠ ngPfx) (hds_sk : dsEs ≠ sKf)
    (hev_ds : envEs ≠ dsEs) (hev_s1 : envEs ≠ s1') (hev_l1 : envEs ≠ lv1')
    (hev_ck : envEs ≠ chkEs) (hev_s2 : envEs ≠ s2) (hev_l2 : envEs ≠ lv2)
    (hev_ng : envEs ≠ ngPfx) (hev_sk : envEs ≠ sKf)
    (hdsp_ds : dsPtr ≠ dsEs) (hdsp_s1 : dsPtr ≠ s1') (hdsp_l1 : dsPtr ≠ lv1')
    (hdsp_ck : dsPtr ≠ chkEs) (hdsp_s2 : dsPtr ≠ s2) (hdsp_l2 : dsPtr ≠ lv2)
    (hdsp_ng : dsPtr ≠ ngPfx) (hdsp_sk : dsPtr ≠ sKf) :
    let L10 :=
      ((((((((live.insert env eCap).insert st stCap).insert sKf sKfCap).insert ngPfx ngCap).insert
        lv2 lv2Cap).insert s2 s2Cap).insert chkEs chkAlloc).insert lv1' lv1'Cap).insert s1' s1'Cap
          |>.insert dsEs dsAlloc |>.insert envEs envAlloc
    ((((((((L10.insert dsPtr dsCap).erase ngPfx).erase sKf).erase s2).erase lv2).erase
      chkEs).erase s1').erase lv1').erase dsEs =
      (((live.insert env eCap).insert st stCap).insert envEs envAlloc).insert dsPtr dsCap := by
  dsimp only
  rw [sf_allocMap_erase_insert_ne hdsp_ng, sf_allocMap_erase_insert_ne hev_ng,
      sf_allocMap_erase_insert_ne hds_ng, sf_allocMap_erase_insert_ne hs1_ng,
      sf_allocMap_erase_insert_ne hl1_ng, sf_allocMap_erase_insert_ne hck_ng,
      sf_allocMap_erase_insert_ne hs2_ng, sf_allocMap_erase_insert_ne hl2_ng,
      sf_allocMap_erase_insert_eq hnoneNg]
  rw [sf_allocMap_erase_insert_ne hdsp_sk, sf_allocMap_erase_insert_ne hev_sk,
      sf_allocMap_erase_insert_ne hds_sk, sf_allocMap_erase_insert_ne hs1_sk,
      sf_allocMap_erase_insert_ne hl1_sk, sf_allocMap_erase_insert_ne hck_sk,
      sf_allocMap_erase_insert_ne hs2_sk, sf_allocMap_erase_insert_ne hl2_sk,
      sf_allocMap_erase_insert_eq hnoneSk]
  rw [sf_allocMap_erase_insert_ne hdsp_s2, sf_allocMap_erase_insert_ne hev_s2,
      sf_allocMap_erase_insert_ne hds_s2, sf_allocMap_erase_insert_ne hs1_s2,
      sf_allocMap_erase_insert_ne hl1_s2, sf_allocMap_erase_insert_ne hck_s2,
      sf_allocMap_erase_insert_eq (by
        rw [sf_allocMap_insert_ne _ _ hs2_l2, sf_allocMap_insert_ne _ _ hs2_st,
          sf_allocMap_insert_ne _ _ hs2_env]; exact hs2_7)]
  rw [sf_allocMap_erase_insert_ne hdsp_l2, sf_allocMap_erase_insert_ne hev_l2,
      sf_allocMap_erase_insert_ne hds_l2, sf_allocMap_erase_insert_ne hs1_l2,
      sf_allocMap_erase_insert_ne hl1_l2, sf_allocMap_erase_insert_ne hck_l2,
      sf_allocMap_erase_insert_eq (by
        rw [sf_allocMap_insert_ne _ _ hl2_st,
          sf_allocMap_insert_ne _ _ hl2_env]; exact hl2_6)]
  rw [sf_allocMap_erase_insert_ne hdsp_ck, sf_allocMap_erase_insert_ne hev_ck,
      sf_allocMap_erase_insert_ne hds_ck, sf_allocMap_erase_insert_ne hs1_ck,
      sf_allocMap_erase_insert_ne hl1_ck,
      sf_allocMap_erase_insert_eq (by
        rw [sf_allocMap_insert_ne _ _ hck_st,
          sf_allocMap_insert_ne _ _ hck_env]; exact hck8)]
  rw [sf_allocMap_erase_insert_ne hdsp_s1, sf_allocMap_erase_insert_ne hev_s1,
      sf_allocMap_erase_insert_ne hds_s1,
      sf_allocMap_erase_insert_eq (by
        rw [sf_allocMap_insert_ne _ _ hs1_l1,
          sf_allocMap_insert_ne _ _ hs1_st, sf_allocMap_insert_ne _ _ hs1_env]; exact hs1_10)]
  rw [sf_allocMap_erase_insert_ne hdsp_l1, sf_allocMap_erase_insert_ne hev_l1,
      sf_allocMap_erase_insert_ne hds_l1,
      sf_allocMap_erase_insert_eq (by
        rw [sf_allocMap_insert_ne _ _ hl1_st,
          sf_allocMap_insert_ne _ _ hl1_env]; exact hl1_9)]
  rw [sf_allocMap_erase_insert_ne hdsp_ds, sf_allocMap_erase_insert_ne hev_ds,
      sf_allocMap_erase_insert_eq (by
        rw [sf_allocMap_insert_ne _ _ hds_st,
          sf_allocMap_insert_ne _ _ hds_env]; exact hds11)]

private theorem sf_check_file_defP0_clean
    {rt env envEs : BitVec 64} {o : SfDefP0Objs}
    {regs9 : List RegionEntry} {L9 : AllocMap} {R : Mem 64 → Prop} {m10a : Mem 64} {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (henvNe : env ≠ 0#64) (henvEsNe : envEs ≠ 0#64)
    (hwfO : o.Wf) (hbud9 : SfHeapBudget1 regs9 L9 30)
    (hm10a :
      let slot0 : LkEnvSlot := ⟨o.nm, sfNameP0Hash, o.decl, 1#64⟩
      let slots0 := (List.replicate 16 LkEnvSlot.empty).set (sfNameP0Hash &&& 15#64).toNat slot0
      (MultiHeapInv rt regs9 L9 ⋆
       lkEnvFullMem env envEs 16#64 1#64 0#64 256#32 0#32 (0#64 + 2#64) 0#64 0#64 ⋆
       lkEnvSlots envEs slots0 ⋆
       LeanObjHdr.bytesRep.atPtr o.decl (lkIncRcN (lkMkCtorHdr 1 1 0) 1) ⋆
       cell64 (o.decl + 8#64) o.dv ⋆
       cell64 (o.dv + 8#64) o.cval ⋆ cell64 (o.dv + 16#64) o.s0 ⋆
       cell64 (o.dv + 32#64) 1#64 ⋆ cell (t := i8) (o.dv + 40#64) 1#8 ⋆
       cell64 (o.cval + 8#64) o.nm ⋆ cell64 (o.cval + 16#64) 1#64 ⋆
       cell64 (o.cval + 24#64) o.s1 ⋆
       LeanObjHdr.bytesRep.atPtr o.nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
       cell64 (o.nm + 8#64) 1#64 ⋆ cell64 (o.nm + 16#64) o.strP0 ⋆
       cell64 (o.nm + 24#64) sfNameP0Hash ⋆
       LeanObjHdr.bytesRep.atPtr o.strP0 lkStrHdr ⋆ cell64 (o.strP0 + 8#64) 3#64 ⋆
       LeanObjHdr.bytesRep.atPtr o.s1 { lkMkCtorHdr 3 1 8 with rc := 3#32 } ⋆
       cell64 (o.s1 + 8#64) o.lv1 ⋆
       LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
       cell64 (o.lv1 + 8#64) 1#64 ⋆
       LeanObjHdr.bytesRep.atPtr o.s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       cell64 (o.s0 + 8#64) 1#64 ⋆ R) m10a)
    (hK : ∀ regs9b m10, SameRegionsGeom regs9 regs9b →
      (MultiHeapInv rt regs9b L9 ⋆
       lkEnvFullMem env envEs 16#64 1#64 0#64 256#32 0#32 (0#64 + 2#64) 0#64 0#64 ⋆
       lkEnvSlots envEs ((List.replicate 16 LkEnvSlot.empty).set (sfNameP0Hash &&& 15#64).toNat
         ⟨o.nm, sfNameP0Hash, o.decl, 1#64 ||| 0x100000000#64⟩) ⋆
       LeanObjHdr.bytesRep.atPtr o.decl (lkIncRcN (lkMkCtorHdr 1 1 0) 1) ⋆
       cell64 (o.decl + 8#64) o.dv ⋆
       cell64 (o.dv + 8#64) o.cval ⋆ cell64 (o.dv + 16#64) o.s0 ⋆
       cell64 (o.dv + 32#64) 1#64 ⋆ cell (t := i8) (o.dv + 40#64) 1#8 ⋆
       cell64 (o.cval + 8#64) o.nm ⋆ cell64 (o.cval + 16#64) 1#64 ⋆
       cell64 (o.cval + 24#64) o.s1 ⋆
       LeanObjHdr.bytesRep.atPtr o.nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
       cell64 (o.nm + 8#64) 1#64 ⋆ cell64 (o.nm + 16#64) o.strP0 ⋆
       cell64 (o.nm + 24#64) sfNameP0Hash ⋆
       LeanObjHdr.bytesRep.atPtr o.strP0 lkStrHdr ⋆ cell64 (o.strP0 + 8#64) 3#64 ⋆
       LeanObjHdr.bytesRep.atPtr o.s1 { lkMkCtorHdr 3 1 8 with rc := 3#32 } ⋆
       cell64 (o.s1 + 8#64) o.lv1 ⋆
       LeanObjHdr.bytesRep.atPtr o.lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
       cell64 (o.lv1 + 8#64) 1#64 ⋆
       LeanObjHdr.bytesRep.atPtr o.s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       cell64 (o.s0 + 8#64) 1#64 ⋆ R) m10 → Q (1#32, ()) m10) :
    sfEnvUpdateCleanSingleDefnSort01Spec (rt, 0#64, env, o.decl, ()) m10a Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hdNe, hnsD, _, _, hdvNe, hnsDv, _, _, hcvNe, hnsCv, _, _, hnmNe, hnsNm, _, _,
    hstrNe, hnsStr, _, _, hlv1Ne, hnsLv1, _, _, hs1Ne, hnsS1, _, _, hs0Ne, hnsS0, _, _⟩ := hwfO
  have hlv1Ne1 : o.lv1 ≠ 1#64 := fun h => by rw [h] at hnsLv1; exact absurd hnsLv1 (by decide)
  have hlt : (sfNameP0Hash &&& 15#64).toNat < 16 := by rw [sf_bv64_and15_toNat]; omega
  have hslotP0Get :
      ((List.replicate 16 LkEnvSlot.empty).set (sfNameP0Hash &&& 15#64).toNat
        ⟨o.nm, sfNameP0Hash, o.decl, 1#64⟩).getD (sfNameP0Hash &&& 15#64).toNat LkEnvSlot.empty =
      ⟨o.nm, sfNameP0Hash, o.decl, 1#64⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt),
      Option.getD_some, List.getElem_set_self (by simp; exact hlt)]
  refine ⟨hrt, henvNe, hdNe, hnsD, regs9, L9, envEs,
    (List.replicate 16 LkEnvSlot.empty).set (sfNameP0Hash &&& 15#64).toNat
      ⟨o.nm, sfNameP0Hash, o.decl, 1#64⟩,
    1#64, 0#64, 0#64 + 2#64, 0#64, 256#32, 0#32,
    lkIncRcN (lkMkCtorHdr 1 1 0) 1, lkIncRcN (lkMkCtorHdr 1 2 8) 1, lkStrHdr,
    { lkMkCtorHdr 3 1 8 with rc := 3#32 }, lkIncRcN (lkMkCtorHdr 3 1 8) 1,
    lkIncRcN (lkMkCtorHdr 1 1 8) 1,
    o.dv, o.cval, o.nm, o.strP0, 3#64, sfNameP0Hash, 1#64, o.s1, o.s0, o.lv1, R,
    henvEsNe, by decide, by simp, by decide, hslotP0Get,
    by decide, hdvNe, hnsDv, hcvNe, hnsCv, hnmNe, hnsNm, by decide,
    by decide, hstrNe, hnsStr, by decide, hs1Ne, hnsS1, by decide,
    fun _ => ⟨hlv1Ne, hnsLv1, by decide⟩, hs0Ne, hnsS0, by decide,
    sfHeapBudget1_mono (k1 := 3) (by decide) hbud9,
    by dsimp only [sfScLv01Mem] at hm10a ⊢; rw [ite_eq_right hlv1Ne1]; framecalc using hm10a,
    fun regs9b m10 hg9b hm10 => ?_⟩
  rw [List.set_set] at hm10
  dsimp only [sfScLv01Mem] at hm10; rw [ite_eq_right hlv1Ne1] at hm10
  exact hK regs9b m10 hg9b (by framecalc using hm10)

theorem sf_check_file_defP0 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB)
    {rt decls : BitVec 64} {o : SfDefP0Objs}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (hdecls : decls ≠ 0#64)
    (hAddrs : ∀ s ∈ ["lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop",
      "lk_sf_ad_is_def_eq", "lk_sf_ad_add_inductive"], ∃ p : BitVec 64,
        ro.codeAddr s = some p ∧ p ≠ 0#64)
    (hwfO : o.Wf) (hLiveO : o.LiveIn live)
    (hlo8 : rm.liveObjs = 8) (hds0 : rm.delStack = 0#64) (hdl0 : rm.delLen = 0) (hdc0 : rm.delCap =
      0)
    (hbud : SfHeapBudget1 regs live 48)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ cell64 decls o.decl ⋆ o.mem ⋆ R) m)
    (hK : ∀ (dsPtr : BitVec 64) (dsCap : Nat) (ds : List (BitVec 64))
            (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom regs regs' →
      dsPtr ≠ 0#64 → dsPtr.toNat % 16 = 0 → 128 ≤ dsCap → dsCap = allocCap 128 → dsCap ≤ 2 ^ 64 →
      live dsPtr = none → ds.length = 16 →
      (MultiHeapInv rt regs' (live.insert dsPtr dsCap) ⋆
       lkRtMetaMem rt { rm with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 8 } ⋆
       array64 dsPtr ds ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
       cell64 decls o.decl ⋆ o.mem ⋆ R) m' →
      Q (0#32, ()) m') :
    let Ψ3b := sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
    sfCheckFileFromEmpty1Spec ro Ψ3b sfTcStateDestroyGenSpec (rt, 0#64, decls, 1#64, 0#64, ()) m Q
      (fun _ _ _ _ => False) := by
  intro Ψ3b
  obtain ⟨pChk, hChkA, hpChk⟩ := hAddrs "lk_sf_ad_check" (by simp)
  obtain ⟨pEs, hEsA, hpEs⟩ := hAddrs "lk_sf_ad_ensure_sort" (by simp)
  obtain ⟨pProp, hPropA, _⟩ := hAddrs "lk_sf_ad_is_prop" (by simp)
  obtain ⟨pDeq, hDeqA, hpDeq⟩ := hAddrs "lk_sf_ad_is_def_eq" (by simp)
  obtain ⟨pInd, hIndA, _⟩ := hAddrs "lk_sf_ad_add_inductive" (by simp)
  have hlv1NeS1 : o.lv1 ≠ o.s1 := sf_defP0_lv1_ne_s1 hLiveO
  have ⟨hdNe, hnsD, _, _, _, _, _, _, _, _, _, _, hnmNe, hnsNm, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _⟩ := hwfO
  -- 1. Allocate `env` (64 B, budget 48 → 47)
  refine ⟨hrt, hdecls, rfl, regs, live, _,
    sf_noOom m hbud (by decide) (by decide) ⟨_, by framecalc using hm⟩,
    by framecalc using hm, fun env regs1 eCap m1 hg1 henvNe heGe heCap hnoneEnv hm1 => ?_⟩
  have hbud1 : SfHeapBudget1 regs1 (live.insert env eCap) 47 :=
    sfHeapBudget1_alloc_small (p := env) hbud hg1 (heCap ▸ sf_allocCap_le_2048 (by decide))
  -- 2. Allocate `st` (216 B, budget 47 → 46)
  refine ⟨hrt, henvNe, hdecls, rfl, regs1, live.insert env eCap, _,
    sf_noOom m1 hbud1 (by decide) (by decide) ⟨_, by framecalc using hm1⟩,
    by unfold lkEnvFullMem at hm1; framecalc using hm1,
    fun st regs2 stCap m2 hg2 hstNe hstGe hstCap hnoneSt hm2 => ?_⟩
  have hbud2 : SfHeapBudget1 regs2 ((live.insert env eCap).insert st stCap) 46 :=
    sfHeapBudget1_alloc_small (p := st) hbud1 hg2 (hstCap ▸ sf_allocCap_le_2048 (by decide))
  -- 3. `lk_tc_state_init(st, rt, 0, env)` -> allocates `sKf` + `ngPfx` (`liveObjs: 8 → 10`, budget
  -- 46 → 44)
  obtain ⟨rt0, pool0, env0, ngP0, ngN0, chkE0, chkC0, chkL0, infE0, infC0, infL0, wcE0, wcC0, wcL0,
    wE0, wC0, wL0, uE0, uC0, uL0, dsE0, dsC0, dsL0, dfE0, dfC0, dfL0, ev0, hm2St⟩ :=
    sf_region216_to_tcState (st := st) (m := m2) (by framecalc using hm2)
  refine ⟨henvNe, rt0, pool0, env0, ngP0, ngN0, chkE0, chkC0, chkL0, infE0, infC0, infL0, wcE0,
    wcC0, wcL0,
    wE0, wC0, wL0, uE0, uC0, uL0, dsE0, dsC0, dsL0, dfE0, dfC0, dfL0, ev0, 0#64, regs2,
    (live.insert env eCap).insert st stCap, rm, _,
    sf_noOom m2 hbud2 (by decide) (by decide) ⟨_, by framecalc using hm2St⟩,
    by framecalc using hm2St,
    fun sKf regs3 sKfCap m3 hg3 hskNe hskAl hnsSk hskGe hskCap hskFit hnoneSk hm3 => ?_⟩
  have hbud3 : SfHeapBudget1 regs3 (((live.insert env eCap).insert st stCap).insert sKf sKfCap) 45
    :=
    sfHeapBudget1_alloc_small (p := sKf) hbud2 hg3 (hskCap ▸ sf_allocCap_le_2048 (by decide))
  rw [sf_liveObjs_add1 (by omega), hlo8] at hm3
  -- Combine `bytes (sKf + 32) sfKernelFreshBytes ⋆ cell (sKf + 45) 0#8` into `bytes (sKf + 32)
  -- (sfKernelFreshBytes ++ [0])`
  have hm3Str : (bytes (sKf + 32#64) (sfKernelFreshBytes ++ [0]) ⋆
      (MultiHeapInv rt regs3 (((live.insert env eCap).insert st stCap).insert sKf sKfCap) ⋆
       lkRtMetaMem rt { rm with liveObjs := 9 } ⋆
       LeanObjHdr.bytesRep.atPtr sKf lkStrHdr ⋆
       cell64 (sKf + 8#64) 14#64 ⋆ cell64 (sKf + 16#64) 14#64 ⋆ cell64 (sKf + 24#64) 13#64 ⋆
       region (sKf + 46#64) (sKfCap - 46) ⋆
       lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
       region (env + 64#64) (eCap - 64) ⋆
       sfTcStateMem st rt 0#64 env ngP0 ngN0 0#64 0#64 0#64 0#64 0#64 0#64
         0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
         (sfEnvVerTag env 0#64) ⋆ region (st + 216#64) (stCap - 216) ⋆
       cell64 decls o.decl ⋆ o.mem ⋆ R)) m3 := by
    have hsp :=
      sf_bytes_split_at (sKf + 32#64) (sfKernelFreshBytes ++ [0]) 13 (by decide) (by decide)
    have htake : (sfKernelFreshBytes ++ [0]).take 13 = sfKernelFreshBytes := by decide
    have hdrop : (sfKernelFreshBytes ++ [0]).drop 13 = [0] := by decide
    rw [htake, hdrop, BitVec.add_assoc,
      show (32#64 : BitVec 64) + BitVec.ofNat 64 13 = 45#64 from rfl] at hsp
    rw [hsp, sf_bytes_singleton_eq_cell (a := sKf + 45#64) (u := 0)]
    unfold lkEnvFullMem; framecalc using hm3
  -- `sfNameMkStrSpec` allocates `ngPfx` (`liveObjs: 9 → 10`, budget 45 → 44)
  refine ⟨1723#64, sfKernelFreshBytes, emp, _, rfl, by decide,
    by
      rw [show BitVec.ofNat 64 (sfKernelFreshBytes.length + 1) =
        14#64 by decide]; framecalc using hm3, ?_⟩
  dsimp only [sfCps, lkAllocCtorRegionSpec]; rw [ite_eq_right (by decide)]
  let FmkNg : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr sKf lkStrHdr ⋆
    cell64 (sKf + 8#64) 14#64 ⋆ cell64 (sKf + 16#64) 14#64 ⋆ cell64 (sKf + 24#64) 13#64 ⋆
    bytes (sKf + 32#64) (sfKernelFreshBytes ++ [0]) ⋆ region (sKf + 46#64) (sKfCap - 46) ⋆
    lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
    region (env + 64#64) (eCap - 64) ⋆
    sfTcStateMem st rt 0#64 env ngP0 ngN0 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      (sfEnvVerTag env 0#64) ⋆ region (st + 216#64) (stCap - 216) ⋆
    cell64 decls o.decl ⋆ o.mem ⋆ R
  refine ⟨regs3, ((live.insert env eCap).insert st stCap).insert sKf sKfCap,
    { rm with liveObjs := 9 }, FmkNg,
    by dsimp only [FmkNg]; framecalc using hm3Str, fun ngPfx m4 hng => ?_⟩
  rcases hng with ⟨rfl, hoom, _⟩ |
    ⟨regs4, ngCap, hg4, hngNe, _, hnsNg, hngGe, hngCap, _, _, _, hnoneNg, hm4⟩
  · exact absurd hoom (sf_noOom m3 hbud3 (by decide) (by decide) ⟨_, by framecalc using hm3Str⟩)
  have hngGe' : 32 ≤ ngCap := hngGe
  have hngCap' : ngCap = allocCap 32 := hngCap
  have hbud4 : SfHeapBudget1 regs4 ((((live.insert env eCap).insert st stCap).insert sKf
    sKfCap).insert ngPfx ngCap) 44 :=
    sfHeapBudget1_alloc_small (p := ngPfx) hbud3 hg4 (hngCap' ▸ sf_allocCap_le_2048 (by decide))
  rw [sf_liveObjs_add1 (by dsimp only; omega)] at hm4
  rw [ite_eq_right hngNe]
  have hngSp := sf_region_split (a := ngPfx + 24#64) (n₁ := 8) (n₂ := ngCap - 32)
    (by have := sf_allocCap_le_2048 (n := 32) (by decide); omega) (m := m4)
    (by rw [show 8 + (ngCap - 32) = ngCap - 24 by omega]; framecalc using hm4)
  obtain ⟨f2, hf2Len,
    hf2⟩ := sf_region_split_u64s (base := ngPfx + 24#64) (n := 1) (by decide) (m := m4)
    (by framecalc using hngSp)
  rcases f2 with _ | ⟨v2, _ | _⟩ <;> try (simp at hf2Len)
  rw [show List.replicate (2#32).toNat (1#64 : BitVec 64) = [1#64, 1#64] from rfl] at hf2
  refine ⟨1#64, 1#64, v2,
    LeanObjHdr.bytesRep.atPtr ngPfx (lkMkCtorHdr 1 2 8) ⋆ region (ngPfx + 32#64) (ngCap - 32) ⋆
    MultiHeapInv rt regs4 ((((live.insert env eCap).insert st stCap).insert sKf sKfCap).insert
      ngPfx ngCap) ⋆
    lkRtMetaMem rt { rm with liveObjs := 10 } ⋆ FmkNg,
    by dsimp only [FmkNg]; simp only [array64, BitVec.add_assoc] at hf2 ⊢; framecalc using hf2,
      fun m4' hm4' => ?_⟩
  refine ⟨hngNe, ngP0, ngN0, _,
    by dsimp only [FmkNg] at hm4'; unfold sfTcStateMem at hm4'; framecalc using hm4',
      fun m4a hm4a => ?_⟩
  have hngGe := hngGe'; have hngCap := hngCap'
  have hm4a' : (sfNameGenMem (st + 24#64) ngPfx 0#64 ⋆
      cell64 (ngPfx + 24#64) sfNameKfHash ⋆
      LeanObjHdr.bytesRep.atPtr ngPfx (lkMkCtorHdr 1 2 8) ⋆
      cell64 (ngPfx + 8#64) 1#64 ⋆ cell64 (ngPfx + 16#64) sKf ⋆
      region (ngPfx + 32#64) (ngCap - 32) ⋆
      MultiHeapInv rt regs4 ((((live.insert env eCap).insert st stCap).insert sKf sKfCap).insert
        ngPfx ngCap) ⋆
      lkRtMetaMem rt { rm with liveObjs := 10 } ⋆
      LeanObjHdr.bytesRep.atPtr sKf lkStrHdr ⋆
      cell64 (sKf + 8#64) 14#64 ⋆ cell64 (sKf + 16#64) 14#64 ⋆ cell64 (sKf + 24#64) 13#64 ⋆
      bytes (sKf + 32#64) (sfKernelFreshBytes ++ [0]) ⋆ region (sKf + 46#64) (sKfCap - 46) ⋆
      lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
      region (env + 64#64) (eCap - 64) ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) env ⋆
      lkExprMapHdrMem (st + 40#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 64#64) 0#64 0#64 0#64 ⋆
      lkExprMapHdrMem (st + 88#64) 0#64 0#64 0#64 ⋆ lkExprMapHdrMem (st + 112#64) 0#64 0#64 0#64 ⋆
      lkExprMapHdrMem (st + 136#64) 0#64 0#64 0#64 ⋆ lkExprPsetHdrMem (st + 160#64) 0#64 0#64 0#64 ⋆
      lkExprPsetHdrMem (st + 184#64) 0#64 0#64 0#64 ⋆ cell64 (st + 208#64) (sfEnvVerTag env 0#64) ⋆
      region (st + 216#64) (stCap - 216) ⋆ cell64 decls o.decl ⋆ o.mem ⋆ R) m4a := by
    unfold sfNameKfHash; framecalc using hm4a
  have hm4a := hm4a'; clear hm4a'
  refine ⟨rfl, o.decl, _, by framecalc using hm4a, ?_⟩
  -- 4. `lk_sf_check_decl_hooks`: allocates `ctx` (40 B) + `ops` (56 B) (budget 44 → 42)
  let L4 := (((live.insert env eCap).insert st stCap).insert sKf sKfCap).insert ngPfx ngCap
  refine ⟨hrt, hstNe, hdNe, rfl, env, pChk, pEs, pProp, pDeq, pInd, regs4, L4, _,
    henvNe, hChkA, hEsA, hPropA, hDeqA, hIndA,
    sf_noOom m4a hbud4 (by decide) (by decide) ⟨_, by framecalc using hm4a⟩,
    by unfold lkEnvFullMem at hm4a; framecalc using hm4a,
    fun ctx regs5 cCap m5 hg5 hctxNe hcGe hcCap hnoneCtx hm5 => ?_⟩
  have hbud5 : SfHeapBudget1 regs5 (L4.insert ctx cCap) 43 :=
    sfHeapBudget1_alloc_small (p := ctx) hbud4 hg5 (hcCap ▸ sf_allocCap_le_2048 (by decide))
  refine ⟨sf_noOom m5 hbud5 (by decide) (by decide) ⟨_, by framecalc using hm5⟩,
    fun ops regs6 oCap m6 hg6 hopsNe hoGe hoCap hnwOps hnoneOps hm6 => ?_⟩
  have hbud6 : SfHeapBudget1 regs6 ((L4.insert ctx cCap).insert ops oCap) 42 :=
    sfHeapBudget1_alloc_small (p := ops) hbud5 hg6 (hoCap ▸ sf_allocCap_le_2048 (by decide))
  have hops48 : ops + 48#64 ≠ 0#64 := sf_noWrap_add_ne_zero (off := 48) (cap :=
    oCap) (by decide) (by omega) (Nat.le_of_lt hnwOps)
  -- 5. `lk_env_add_decl` -> `lean__add_defn`
  let L6 := (L4.insert ctx cCap).insert ops oCap
  let MdeclRest : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.decl (lkMkCtorHdr 1 1 0) ⋆
    cell64 (o.decl + 8#64) o.dv ⋆ region (o.decl + 16#64) (o.declCap - 16) ⋆
    LeanObjHdr.bytesRep.atPtr o.dv (lkMkCtorHdr 0 4 1) ⋆
    cell64 (o.dv + 8#64) o.cval ⋆ cell64 (o.dv + 16#64) o.s0 ⋆
    cell64 (o.dv + 24#64) 1#64 ⋆ cell64 (o.dv + 32#64) 1#64 ⋆
    cell (t := i8) (o.dv + 40#64) 1#8 ⋆ region (o.dv + 41#64) (o.dvCap - 41) ⋆
    region (o.cval + 32#64) (o.cvalCap - 32) ⋆
    LeanObjHdr.bytesRep.atPtr o.nm (lkMkCtorHdr 1 2 8) ⋆
    cell64 (o.nm + 8#64) 1#64 ⋆ cell64 (o.nm + 16#64) o.strP0 ⋆
    cell64 (o.nm + 24#64) sfNameP0Hash ⋆ region (o.nm + 32#64) (o.nmCap - 32) ⋆
    LeanObjHdr.bytesRep.atPtr o.strP0 lkStrHdr ⋆
    cell64 (o.strP0 + 8#64) 3#64 ⋆ cell64 (o.strP0 + 16#64) 3#64 ⋆ cell64 (o.strP0 + 24#64) 2#64 ⋆
    bytes (o.strP0 + 32#64) ([0x50, 0x30] ++ [0]) ⋆ region (o.strP0 + 35#64) (o.strCap - 35) ⋆
    region (o.lv1 + 24#64) (o.lv1Cap - 24) ⋆ region (o.s1 + 24#64) (o.s1Cap - 24) ⋆
    region (o.s0 + 24#64) (o.s0Cap - 24)
  let Mtemp6 : Mem 64 → Prop :=
    region (env + 64#64) (eCap - 64) ⋆ region (st + 216#64) (stCap - 216) ⋆
    region (ctx + 40#64) (cCap - 40) ⋆ region (ops + 56#64) (oCap - 56) ⋆
    LeanObjHdr.bytesRep.atPtr sKf lkStrHdr ⋆
    cell64 (sKf + 8#64) 14#64 ⋆ cell64 (sKf + 16#64) 14#64 ⋆ cell64 (sKf + 24#64) 13#64 ⋆
    bytes (sKf + 32#64) (sfKernelFreshBytes ++ [0]) ⋆ region (sKf + 46#64) (sKfCap - 46) ⋆
    LeanObjHdr.bytesRep.atPtr ngPfx (lkMkCtorHdr 1 2 8) ⋆
    cell64 (ngPfx + 8#64) 1#64 ⋆ cell64 (ngPfx + 16#64) sKf ⋆
    cell64 (ngPfx + 24#64) sfNameKfHash ⋆ region (ngPfx + 32#64) (ngCap - 32) ⋆
    cell64 decls o.decl ⋆ R
  refine ⟨hrt, henvNe, hdNe, hnsD, rfl, lkMkCtorHdr 1 1 0, o.dv, o.cval, o.s0, _, by decide,
    by unfold SfDefP0Objs.mem at hm6; framecalc using hm6, ?_⟩
  -- Phase C1 (`lean__check_constant_val`)
  refine sf_check_cval_defP0 deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    (rm := { rm with liveObjs := 10 })
    hrt henvNe hstNe hctxNe hopsNe hops48 hpChk hpEs hChkA hEsA hwfO hlv1NeS1
    rfl (sfHeapBudget1_mono (k1 := 40) (by decide) hbud6)
    (m := m6) (R := LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
      cell64 (o.s0 + 8#64) 1#64 ⋆ cell64 (o.s0 + 16#64) sfSort0Data ⋆ MdeclRest ⋆ Mtemp6)
    (by unfold SfDefP0Objs.mem at hm6; unfold sfTcStateMem lkEnvFullMem
        dsimp only [L6, MdeclRest, Mtemp6]; framecalc using hm6)
    fun lv2 s2 chkEs lv2Cap s2Cap chkAlloc regs7 m7 hg7 hlv2Ne hnsLv2 hlv2Ge hlv2Cap hnoneLv2
        hs2Ne hnsS2 hs2Ge hs2Cap hnoneS2 hchkNe hchkAl hchkGe hchkCap hnoneChk hbud7 hm7 => ?_
  refine ⟨rfl, ?_⟩
  -- Phase C2 (`lean__check_val_has_type`)
  let L7 := ((L6.insert lv2 lv2Cap).insert s2 s2Cap).insert chkEs chkAlloc
  let Mtemp7 : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.cval (lkMkCtorHdr 0 3 0) ⋆ cell64 (o.cval + 8#64) o.nm ⋆
    LeanObjHdr.bytesRep.atPtr lv2 (lkMkCtorHdr 1 1 8) ⋆
    cell64 (lv2 + 8#64) o.lv1 ⋆ cell64 (lv2 + 16#64) sfLv2Data ⋆
      region (lv2 + 24#64) (lv2Cap - 24) ⋆
    LeanObjHdr.bytesRep.atPtr s2 (lkMkCtorHdr 3 1 8) ⋆
    cell64 (s2 + 8#64) lv2 ⋆ cell64 (s2 + 16#64) sfSort2Data ⋆ region (s2 + 24#64) (s2Cap - 24) ⋆
    MdeclRest ⋆ Mtemp6
  refine sf_check_val_has_type_defP0 deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
    hrt henvNe hstNe hctxNe hopsNe hops48 hpChk hpDeq hchkNe hChkA hDeqA hwfO rfl hbud7
    (m := m7) (R := Mtemp7) (by dsimp only [L7, Mtemp7]; framecalc using hm7)
    fun lv1' s1' dsEs lv1'Cap s1'Cap dsAlloc i2 regs8 m8 hg8 hlv1'Ne hnsLv1' hlv1'Ge hlv1'Cap
      hnoneLv1'
        hs1'Ne hnsS1' hs1'Ge hs1'Cap hnoneS1' hdsNe hdsAl hdsGe hdsCap hnoneDs hi2Lt hi2Ne hbud8
          hm8 => ?_
  simp only [↓reduceIte]
  -- Phase C2b (`lk_env_add_const` on `o.decl` into empty `env`: allocates `envEs` 512 B, incs
  -- `o.nm` & `o.decl`)
  let L8 := ((L7.insert lv1' lv1'Cap).insert s1' s1'Cap).insert dsEs dsAlloc
  refine ⟨hrt, henvNe, hdNe, hnsD, rfl, regs8, L8, 256#32, 0#32, 0#64, 0#64, 0#64, _,
    lkMkCtorHdr 1 1 0, o.dv, lkMkCtorHdr 0 4 1, o.cval, o.nm, lkMkCtorHdr 1 2 8, sfNameP0Hash,
    _, _, _, _,
    sf_noOom m8 hbud8 (by decide) (by decide) ⟨_, by framecalc using hm8⟩,
    rfl, hnmNe, hnsNm,
    by framecalc using hm8,
    by dsimp only [Mtemp7, MdeclRest] at hm8; framecalc using hm8,
    by dsimp only [Mtemp7, MdeclRest] at hm8; framecalc using hm8,
    by dsimp only [Mtemp7] at hm8; framecalc using hm8,
    by dsimp only [Mtemp7, MdeclRest] at hm8; framecalc using hm8,
    fun envEs regs9 envAlloc m9 hg9 henvEsNe henvEsAl henvEsGe henvEsCap henvEsFit hnoneEnvEs hm9
      => ?_⟩
  have hbud9 : SfHeapBudget1 regs9 (L8.insert envEs envAlloc) 30 :=
    sfHeapBudget1_alloc_small (p := envEs) hbud8 hg9 (henvEsCap ▸ sf_allocCap_le_2048 (by decide))
  dsimp only [lkIncSpec]; rw [ite_eq_right (by simp [hnmNe, hnsNm])]
  refine ⟨lkMkCtorHdr 1 2 8, _, by dsimp only [Mtemp7, MdeclRest] at hm9; framecalc using hm9,
    fun m9a hm9a => ?_⟩
  rw [ite_eq_right (by simp [hdNe, hnsD])]
  refine ⟨lkMkCtorHdr 1 1 0, _, by framecalc using hm9a, fun m9b hm9b => ?_⟩
  refine ⟨_, by framecalc using hm9b, fun m10a hm10a => ?_⟩
  -- Phase C2c (`lk_env_update_clean_single` on `def P0 : Sort 1 := Sort 0`)
  refine ⟨rfl, sf_check_file_defP0_clean hrt henvNe henvEsNe hwfO hbud9
    (by dsimp only; framecalc using hm10a)
    fun regs9b m10 hg9b hm10 => ?_⟩
  have hbud9b : SfHeapBudget1 regs9b (L8.insert envEs envAlloc) 30 :=
    sfHeapBudget1_same hbud9 hg9b
  -- Exit `lk_sf_check_decl_hooks`: free `ops` and `ctx`!
  -- First derive pairwise distinctness of all allocations in `L8.insert envEs envAlloc`
  have hND : ∀ {A : AllocMap} {p q : BitVec 64} {c : Nat},
      (A.insert p c) q = none → A q = none ∧ q ≠ p := fun h => sf_allocMap_none_of_insert h
  have ⟨hs0_1, hst_env⟩ := hND hnoneSt
  have ⟨hsk1, hsk_st⟩ := hND hnoneSk; have ⟨hsk2, hsk_env⟩ := hND hsk1
  have ⟨hng1, hng_sk⟩ := hND hnoneNg; have ⟨hng2, hng_st⟩ := hND hng1; have ⟨hng3,
    hng_env⟩ := hND hng2
  have ⟨hct1, hct_ng⟩ := hND hnoneCtx; have ⟨hct2, hct_sk⟩ := hND hct1; have ⟨hct3,
    hct_st⟩ := hND hct2; have ⟨hct4, hct_env⟩ := hND hct3
  have ⟨hop1, hop_ct⟩ := hND hnoneOps; have ⟨hop2, hop_ng⟩ := hND hop1; have ⟨hop3,
    hop_sk⟩ := hND hop2; have ⟨hop4, hop_st⟩ := hND hop3; have ⟨hop5, hop_env⟩ := hND hop4
  have ⟨hl2_1, hl2_op⟩ := hND hnoneLv2; have ⟨hl2_2, hl2_ct⟩ := hND hl2_1; have ⟨hl2_3,
    hl2_ng⟩ := hND hl2_2; have ⟨hl2_4, hl2_sk⟩ := hND hl2_3; have ⟨hl2_5,
      hl2_st⟩ := hND hl2_4; have ⟨hl2_6, hl2_env⟩ := hND hl2_5
  have ⟨hs2_1, hs2_l2⟩ := hND hnoneS2; have ⟨hs2_2, hs2_op⟩ := hND hs2_1; have ⟨hs2_3,
    hs2_ct⟩ := hND hs2_2; have ⟨hs2_4, hs2_ng⟩ := hND hs2_3; have ⟨hs2_5,
      hs2_sk⟩ := hND hs2_4; have ⟨hs2_6, hs2_st⟩ := hND hs2_5; have ⟨hs2_7, hs2_env⟩ := hND hs2_6
  have ⟨hck1, hck_s2⟩ := hND hnoneChk; have ⟨hck2, hck_l2⟩ := hND hck1; have ⟨hck3,
    hck_op⟩ := hND hck2; have ⟨hck4, hck_ct⟩ := hND hck3; have ⟨hck5,
      hck_ng⟩ := hND hck4; have ⟨hck6, hck_sk⟩ := hND hck5; have ⟨hck7,
        hck_st⟩ := hND hck6; have ⟨hck8, hck_env⟩ := hND hck7
  have ⟨hl1_1, hl1_ck⟩ := hND hnoneLv1'; have ⟨hl1_2, hl1_s2⟩ := hND hl1_1; have ⟨hl1_3,
    hl1_l2⟩ := hND hl1_2; have ⟨hl1_4, hl1_op⟩ := hND hl1_3; have ⟨hl1_5,
      hl1_ct⟩ := hND hl1_4; have ⟨hl1_6, hl1_ng⟩ := hND hl1_5; have ⟨hl1_7,
        hl1_sk⟩ := hND hl1_6; have ⟨hl1_8, hl1_st⟩ := hND hl1_7; have ⟨hl1_9, hl1_env⟩ := hND hl1_8
  have ⟨hs1_1, hs1_l1⟩ := hND hnoneS1'; have ⟨hs1_2, hs1_ck⟩ := hND hs1_1; have ⟨hs1_3,
    hs1_s2⟩ := hND hs1_2; have ⟨hs1_4, hs1_l2⟩ := hND hs1_3; have ⟨hs1_5,
      hs1_op⟩ := hND hs1_4; have ⟨hs1_6, hs1_ct⟩ := hND hs1_5; have ⟨hs1_7,
        hs1_ng⟩ := hND hs1_6; have ⟨hs1_8, hs1_sk⟩ := hND hs1_7; have ⟨hs1_9,
          hs1_st⟩ := hND hs1_8; have ⟨hs1_10, hs1_env⟩ := hND hs1_9
  have ⟨hds1, hds_s1⟩ := hND hnoneDs; have ⟨hds2, hds_l1⟩ := hND hds1; have ⟨hds3,
    hds_ck⟩ := hND hds2; have ⟨hds4, hds_s2⟩ := hND hds3; have ⟨hds5,
      hds_l2⟩ := hND hds4; have ⟨hds6, hds_op⟩ := hND hds5; have ⟨hds7,
        hds_ct⟩ := hND hds6; have ⟨hds8, hds_ng⟩ := hND hds7; have ⟨hds9,
          hds_sk⟩ := hND hds8; have ⟨hds10, hds_st⟩ := hND hds9; have ⟨hds11, hds_env⟩ := hND hds10
  have ⟨hev1, hev_ds⟩ := hND hnoneEnvEs; have ⟨hev2, hev_s1⟩ := hND hev1; have ⟨hev3,
    hev_l1⟩ := hND hev2; have ⟨hev4, hev_ck⟩ := hND hev3; have ⟨hev5,
      hev_s2⟩ := hND hev4; have ⟨hev6, hev_l2⟩ := hND hev5; have ⟨hev7,
        hev_op⟩ := hND hev6; have ⟨hev8, hev_ct⟩ := hND hev7; have ⟨hev9,
          hev_ng⟩ := hND hev8; have ⟨hev10, hev_sk⟩ := hND hev9; have ⟨hev11,
            hev_st⟩ := hND hev10; have ⟨hev12, hev_env⟩ := hND hev11
  let L9 := L8.insert envEs envAlloc
  have hL9_ops : L9 ops = some oCap := by
    simp only [L9, L8, L7, L6, AllocMap.insert, hev_op.symm, hds_op.symm, hs1_op.symm,
      hl1_op.symm, hck_op.symm, hs2_op.symm, hl2_op.symm, ↓reduceIte]
  have hL9_ctx : (L9.erase ops) ctx = some cCap := by
    simp only [L9, L8, L7, L6, AllocMap.erase, AllocMap.insert, hop_ct.symm, hev_ct.symm,
      hds_ct.symm, hs1_ct.symm, hl1_ct.symm, hck_ct.symm, hs2_ct.symm, hl2_ct.symm, ↓reduceIte]
  let L10 :=
    ((((((((live.insert env eCap).insert st stCap).insert sKf sKfCap).insert ngPfx ngCap).insert
      lv2 lv2Cap).insert s2 s2Cap).insert chkEs chkAlloc).insert lv1' lv1'Cap).insert s1' s1'Cap
        |>.insert dsEs dsAlloc |>.insert envEs envAlloc
  have hErOpsCtx : (L9.erase ops).erase ctx = L10 := by
    dsimp only [L9, L8, L7, L6, L4, L10]
    rw [sf_allocMap_erase_insert_ne hev_op, sf_allocMap_erase_insert_ne hds_op,
        sf_allocMap_erase_insert_ne hs1_op, sf_allocMap_erase_insert_ne hl1_op,
        sf_allocMap_erase_insert_ne hck_op, sf_allocMap_erase_insert_ne hs2_op,
        sf_allocMap_erase_insert_ne hl2_op, sf_allocMap_erase_insert_eq hnoneOps]
    rw [sf_allocMap_erase_insert_ne hev_ct, sf_allocMap_erase_insert_ne hds_ct,
        sf_allocMap_erase_insert_ne hs1_ct, sf_allocMap_erase_insert_ne hl1_ct,
        sf_allocMap_erase_insert_ne hck_ct, sf_allocMap_erase_insert_ne hs2_ct,
        sf_allocMap_erase_insert_ne hl2_ct, sf_allocMap_erase_insert_eq hnoneCtx]
  refine ⟨regs9b, L9, st, 0#64, 0#64, 0#64, 0#32, 0#32, pChk, pEs, pProp, pDeq, pInd, ctx, 0#32,
    0#32, _,
    hL9_ops, hL9_ctx, by framecalc using hm10, fun regs10 m11 hg10 hm11 => ?_⟩
  rw [hErOpsCtx] at hm11
  have hbud10 : SfHeapBudget1 regs10 L10 30 :=
    hErOpsCtx ▸ sfHeapBudget1_erase (sfHeapBudget1_erase hbud9b hg10) (sf_geom_refl _)
  -- 6. Phase C3 (`lk_tc_state_destroy` via `sf_destroy_tc_state_defP0`):
  -- frees `ngPfx, sKf, s2, lv2, chkEs, s1', lv1', dsEs` and grows `del_stack: 0 → 16`!
  have hL10_ng : L10 ngPfx = some ngCap := by
    simp only [L10, AllocMap.insert, hev_ng.symm, hds_ng.symm, hs1_ng.symm, hl1_ng.symm,
      hck_ng.symm, hs2_ng.symm, hl2_ng.symm, ↓reduceIte]
  have hL10_sk : (L10.erase ngPfx) sKf = some sKfCap := by
    simp only [L10, AllocMap.erase, AllocMap.insert, hng_sk.symm, hev_sk.symm, hds_sk.symm,
      hs1_sk.symm, hl1_sk.symm, hck_sk.symm, hs2_sk.symm, hl2_sk.symm, ↓reduceIte]
  have hL10_s2 : ((L10.erase ngPfx).erase sKf) s2 = some s2Cap := by
    simp only [L10, AllocMap.erase, AllocMap.insert, hs2_ng, hs2_sk, hev_s2.symm, hds_s2.symm,
      hs1_s2.symm, hl1_s2.symm, hck_s2.symm, ↓reduceIte]
  have hL10_lv2 : (((L10.erase ngPfx).erase sKf).erase s2) lv2 = some lv2Cap := by
    simp only [L10, AllocMap.erase, AllocMap.insert, hl2_ng, hl2_sk, hs2_l2.symm, hev_l2.symm,
      hds_l2.symm, hs1_l2.symm, hl1_l2.symm, hck_l2.symm, ↓reduceIte]
  have hL10_chk : ((((L10.erase ngPfx).erase sKf).erase s2).erase lv2) chkEs = some chkAlloc := by
    simp only [L10, AllocMap.erase, AllocMap.insert, hck_ng, hck_sk, hck_s2, hck_l2, hev_ck.symm,
      hds_ck.symm, hs1_ck.symm, hl1_ck.symm, ↓reduceIte]
  have hL10_s1' : (((((L10.erase ngPfx).erase sKf).erase s2).erase lv2).erase chkEs) s1' =
    some s1'Cap := by
    simp only [L10, AllocMap.erase, AllocMap.insert, hs1_ng, hs1_sk, hs1_s2, hs1_l2, hs1_ck,
      hev_s1.symm, hds_s1.symm, ↓reduceIte]
  have hL10_lv1' : ((((((L10.erase ngPfx).erase sKf).erase s2).erase lv2).erase chkEs).erase s1')
    lv1' = some lv1'Cap := by
    simp only [L10, AllocMap.erase, AllocMap.insert, hl1_ng, hl1_sk, hl1_s2, hl1_l2, hl1_ck,
      hs1_l1.symm, hev_l1.symm, hds_l1.symm, ↓reduceIte]
  have hL10_ds : (((((((L10.erase ngPfx).erase sKf).erase s2).erase lv2).erase chkEs).erase
    s1').erase lv1') dsEs = some dsAlloc := by
    simp only [L10, AllocMap.erase, AllocMap.insert, hds_ng, hds_sk, hds_s2, hds_l2, hds_ck,
      hds_s1, hds_l1, hev_ds.symm, ↓reduceIte]
  have hCapFit24 : ∀ {c : Nat}, c = allocCap 24 → c ≤ 2 ^ 64 := fun h => by rw [h]; decide
  have hCapFit32 : ∀ {c : Nat}, c = allocCap 32 → c ≤ 2 ^ 64 := fun h => by rw [h]; decide
  have hCapFit384 : ∀ {c : Nat}, c = allocCap 384 → c ≤ 2 ^ 64 := fun h => by rw [h]; decide
  have hCapFit512 : ∀ {c : Nat}, c = allocCap 512 → c ≤ 2 ^ 64 := fun h => by rw [h]; decide
  refine sf_destroy_tc_state_defP0 (rt := rt) (env := env) (rm := { rm with liveObjs := 14 })
    hskNe hnsSk hskGe (by omega) hngNe hnsNg hngGe (hCapFit32 hngCap)
    hlv2Ne hnsLv2 hlv2Ge (hCapFit24 hlv2Cap) hs2Ne hnsS2 hs2Ge (hCapFit24 hs2Cap)
    hlv1'Ne hnsLv1' hlv1'Ge (hCapFit24 hlv1'Cap) hs1'Ne hnsS1' hs1'Ge (hCapFit24 hs1'Cap)
    hchkNe hchkGe (hCapFit384 hchkCap) hdsNe hdsGe (hCapFit512 hdsCap) hi2Lt hi2Ne hwfO
    rfl hds0 hdl0 hdc0 hL10_ng hL10_sk hL10_s2 hL10_lv2 hL10_chk hL10_s1' hL10_lv1' hL10_ds
    (sfHeapBudget1_mono (k1 := 20) (by decide) hbud10) (m := m11) (by framecalc using hm11)
    fun dsPtr dsCap ds regs11 m12 hg11 hdsPtrNe hdsPtrAl hdsCapGe hdsCapEq hdsCapFit hnoneDsPtr
      hdsLen hm12 => ?_
  -- Collapse `liveEnd` to `(((live.insert env eCap).insert st stCap).insert envEs envAlloc).insert
  -- dsPtr dsCap`!
  have ⟨hdsp1, hdsp_ev⟩ := hND hnoneDsPtr
  have ⟨hdsp2, hdsp_ds⟩ := hND hdsp1; have ⟨hdsp3, hdsp_s1⟩ := hND hdsp2
  have ⟨hdsp4, hdsp_l1⟩ := hND hdsp3; have ⟨hdsp5, hdsp_ck⟩ := hND hdsp4
  have ⟨hdsp6, hdsp_s2⟩ := hND hdsp5; have ⟨hdsp7, hdsp_l2⟩ := hND hdsp6
  have ⟨hdsp8, hdsp_ng⟩ := hND hdsp7; have ⟨hdsp9, hdsp_sk⟩ := hND hdsp8
  have ⟨hdsp10, hdsp_st⟩ := hND hdsp9; have ⟨hdsp11, hdsp_env⟩ := hND hdsp10
  rw [sf_check_file_erEnd hnoneNg hnoneSk hl2_6 hl2_st hl2_env hs2_7 hs2_l2 hs2_st
    hs2_env hck8 hck_st hck_env hl1_9 hl1_st hl1_env hs1_10 hs1_l1 hs1_st hs1_env hds11 hds_st
    hds_env hl2_ng hl2_sk hs2_ng hs2_sk hck_s2 hck_l2 hck_ng hck_sk hl1_ck hl1_s2 hl1_l2 hl1_ng
    hl1_sk hs1_ck hs1_s2 hs1_l2 hs1_ng hs1_sk hds_s1 hds_l1 hds_ck hds_s2 hds_l2 hds_ng hds_sk
    hev_ds hev_s1 hev_l1 hev_ck hev_s2 hev_l2 hev_ng hev_sk hdsp_ds hdsp_s1 hdsp_l1 hdsp_ck
    hdsp_s2 hdsp_l2 hdsp_ng hdsp_sk] at hm12
  -- 7. Free `st` (`stCap`), returning from `lk_sf_check_decls_hooks`!
  let L12 := (((live.insert env eCap).insert st stCap).insert envEs envAlloc).insert dsPtr dsCap
  have hL12_st : L12 st = some stCap := by
    simp only [L12, AllocMap.insert, hdsp_st.symm, hev_st.symm, ↓reduceIte]
  have hErSt : L12.erase st = ((live.insert env eCap).insert envEs envAlloc).insert dsPtr dsCap :=
    by
    dsimp only [L12]
    rw [sf_allocMap_erase_insert_ne hdsp_st, sf_allocMap_erase_insert_ne hev_st,
        sf_allocMap_erase_insert_eq hnoneSt]
  refine ⟨regs11, L12, _, hL12_st, by framecalc using hm12, fun regs12 m13 hg12 hm13 => ?_⟩
  rw [hErSt] at hm13
  -- 8..9. `lk_env_destroy(rt, env)` + free `env` (`eCap`), returning `0#32`!
  refine sf_check_file_defP0_envDestroy hnmNe hnsNm hdNe hnsD henvEsNe henvEsGe henvEsFit
    hnoneEnv hev_env hev12 hdsp_ev hdsp_env
    (by dsimp only [MdeclRest] at hm13 ⊢; framecalc using hm13)
    fun regs14 m15 hg1314 hm15 =>
      hK dsPtr dsCap ds regs14 m15
        (sf_geom_trans hg1 (sf_geom_trans hg2 (sf_geom_trans hg3 (sf_geom_trans hg4
          (sf_geom_trans hg5 (sf_geom_trans hg6 (sf_geom_trans hg7 (sf_geom_trans hg8
            (sf_geom_trans (sf_geom_trans hg9 hg9b) (sf_geom_trans hg10 (sf_geom_trans hg11
              (sf_geom_trans hg12 hg1314))))))))))))
        hdsPtrNe hdsPtrAl hdsCapGe hdsCapEq hdsCapFit hdsp11 hdsLen hm15

/-! ## 6. Complete Phase D (`lk_sf_check_arena_native` on `sfStreamDefP0` → Exact `rc = 0#64`!) -/

/-- **Complete End-to-End Positive Acceptance Theorem for `sfStreamDefP0` (`def P0 : Sort 1 := Sort
0`)**
inside the REAL canonical 5-stage `sfCanonΓ` (`<= std3`, `0` ISA imports, works for BOTH
`lkSfRtLiveMod` (x86-64) and `lkSfRtLiveSwarMod` (AArch64), and BOTH `modeV = false` & `true`)!

When `slabPtr ≠ 0 ∧ filePtr ≠ 0`, returns **EXACT `rc = 0#64`** with **zero leaked objects**;
when `slabPtr = 0` or `filePtr = 0`, fails closed with `15#64` / `13#64`! -/
private theorem sfCanonΓ_check_arena_native_defP0_null {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {slabPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hSlabNoWrap : slabPtr.toNat + sfSlabLen < 2 ^ 64)
    (hm : (region slabPtr sfSlabLen ⋆ bytes 0#64 sfStreamDefP0 ⋆ R) m) :
    let Γplain := sfCanonΓplain L1Mod L2PlainMod semL2Plain
    let Γ := sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV
    Func.wpRoInd ro (Γ ro) (sfAdCodeSpec Γplain Γ ro)
      lk_sf_check_arena_native.body
      (slabPtr, BitVec.ofNat 64 sfSlabLen, 0#64, BitVec.ofNat 64 sfStreamDefP0.length, 0#64,
        0#64, ()) m
      (fun (rc, ()) m' =>
        (slabPtr ≠ 0#64 → (0#64 : BitVec 64) ≠ 0#64 → rc = 0#64) ∧
        (slabPtr = 0#64 → rc = 15#64) ∧
        (slabPtr ≠ 0#64 → (0#64 : BitVec 64) = 0#64 → rc = 13#64) ∧
        ∃ R', (R ⋆ R') m')
      (fun _ _ _ _ => False) := by
  intro Γplain Γ
  have hL1toG : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (Γ ro) :=
    fun f a b x m' P E h => sfCanonΓ_of_L1 deps modeV ro f a b x m' P E (hL1Le f a b x m' P E h)
  have hRtI : (Γ ro).Has "lk_rt_init" lkRtInitSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_rt_init ro hndRt xs m' Q X hs)
  have hAddR : (Γ ro).Has "lk_rt_add_region" lkRtAddRegionSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_rt_add_region ro hndRt xs m' Q X hs)
  have hRtD : (Γ ro).Has "lk_rt_destroy" lkRtDestroySpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_rt_destroy ro hndRt xs m' Q X hs)
  have hMal : (Γ ro).Has "c0_mheap_malloc" c0MheapMallocSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_mheap_malloc ro hndRt xs m' Q X hs)
  have hFree : (Γ ro).Has "c0_mheap_free" c0MheapFreeSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_mheap_free ro hndRt xs m' Q X hs)
  have hDecShort : (Γ ro).Has "lk_sf_decode_file" sfDecodeFileShortSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_decode_file_short ro hndRt xs m' Q X hs)
  have hRtInitMono : SfSpecMono lkRtInitSpec := fun _ _ _ _ _ _ ⟨Rm, hm0, hk⟩ imp =>
    ⟨Rm, hm0, fun m' hm' => imp _ _ (hk m' hm')⟩
  have hAddRegMono : SfSpecMono lkRtAddRegionSpec := fun _ _ _ _ _ _ ⟨regs, live, Rm, hm0,
    hk⟩ imp => ⟨regs, live, Rm, hm0, fun ok m' hok => imp _ _ (hk ok m' hok)⟩
  have hRtDestMono : SfSpecMono lkRtDestroySpec := fun _ _ _ _ _ _ ⟨regs, live, rm, Rm,
    hb⟩ imp => by
    refine ⟨regs, live, rm, Rm, ?_⟩
    by_cases hds : rm.delStack = 0#64
    · rw [ite_eq_left hds] at hb ⊢; exact ⟨hb.1, fun m' hm' => imp _ _ (hb.2 m' hm')⟩
    · rw [ite_eq_right hds] at hb ⊢
      rcases hb with ⟨cap, hl, hm0, hk⟩
      exact ⟨cap, hl, hm0, fun r' m' hg hm' => imp _ _ (hk r' m' hg hm')⟩
  have hMalMono : SfSpecMono c0MheapMallocSpec := fun _ _ _ _ _ _ ⟨regs, live, Rm, hm0, hk⟩ imp =>
    ⟨regs, live, Rm, hm0, fun p m' hp => imp _ _ (hk p m' hp)⟩
  have hFreeMono : SfSpecMono c0MheapFreeSpec := fun ⟨mh, p, ⟨⟩⟩ _ _ _ _ _ ⟨regs, live, Rm,
    hb⟩ imp => by
    refine ⟨regs, live, Rm, ?_⟩
    by_cases hp : p = 0#64
    · rw [ite_eq_left hp] at hb ⊢; exact ⟨hb.1, fun m' hm' => imp _ _ (hb.2 m' hm')⟩
    · rw [ite_eq_right hp] at hb ⊢
      rcases hb with ⟨cap, hl, hm0, hk⟩
      exact ⟨cap, hl, hm0, fun r' m' hg hm' => imp _ _ (hk r' m' hg hm')⟩
  have hCan := sf5StageCanonOk_of_deps deps modeV
  have hRunMem : lk_sf_run_arena_decoded ∈ lkSfAdLayerMod.fns := by
    simp [lkSfAdLayerMod, lkSfAdLayer_fns, lkSfEntrySrc_fns]
  have hConfAd : RoConformsAt lkSfAdLayerMod ro :=
    ⟨List.nodup_nil, fun m' => m' = ro.mem, by simp [lkSfAdLayerMod, rodataMemAt, emp_sep]⟩
  let S_runS : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (rt, fp, fl, mp, hp, ()) m' Q _ =>
      sfCps c0MheapMallocSpec (rt, 88#64, ()) (fun (ab, ()) m1 =>
        if ab = 0#64 then Q (15#64, ()) m1
        else ∃ (a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64) (e0 e1 : BitVec 32)
            (Ra : Mem 64 → Prop),
          (sfArenaBufMem ab a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 e0 e1 ⋆ Ra) m1 ∧
          ∀ m2, (sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
            Ra) m2 →
            sfCps sfDecodeFileShortSpec (rt, fp, fl, ab, ab + 8#64, ()) (fun (drc, ()) m3 =>
              drc ≠ 0#32 ∧
              sfCps c0MheapFreeSpec (rt, ab, ()) (fun () m4 => Q (drc.setWidth 64, ()) m4) m3)
              m2) m'
  have hRunSMono : SfSpecMono S_runS := fun ⟨rt, fp, fl, mp, hp, ⟨⟩⟩ m' Q1 Q2 _ _ h imp =>
    sfCps_mono hMalMono h fun ⟨ab, ⟨⟩⟩ m1 h1 => by
      dsimp only at h1 ⊢
      by_cases hab : ab = 0#64
      · rw [ite_eq_left hab] at h1 ⊢; exact imp _ _ h1
      · rw [ite_eq_right hab] at h1 ⊢
        rcases h1 with ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, Ra, hm1, hk2⟩
        exact ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, Ra, hm1, fun m2 hm2 =>
          sfCps_mono sfDecodeFileShortSpec_mono (hk2 m2 hm2) fun ⟨drc, ⟨⟩⟩ m3 ⟨hdrc, hfr⟩ =>
            ⟨hdrc, sfCps_mono hFreeMono hfr fun () m4 hq => imp _ _ hq⟩⟩
  have hRunErr : (Γ ro).Has "lk_sf_run_arena_decoded" S_runS := fun ⟨rt, fp, fl, mp, hp,
    ⟨⟩⟩ m' Q X hs =>
    hCan.hnoex ro _ _ _ _ _ _ _ X
      (hCan.hbody (fn := "lk_sf_run_arena_decoded")
        (as := [i64, i64, i64, i64, i64]) (body := lk_sf_run_arena_decoded.body)
        hRunMem ro hConfAd (rt, fp, fl, mp, hp, ()) m' Q
        (lk_sf_run_arena_decoded_decErr_wp ro (Γ ro) (sfAdCodeSpec Γplain Γ ro)
          hMalMono hFreeMono sfDecodeFileShortSpec_mono hMal hFree hDecShort
          rt fp fl mp hp m' Q _ hs))
  refine lk_sf_check_arena_native_wp_clean ro (Γ ro) (sfAdCodeSpec Γplain Γ ro)
    hRtInitMono hAddRegMono hRunSMono hRtDestMono hRtI hAddR hRunErr hRtD _ m _ _ ?_
  dsimp only [sfCheckArenaNativeSpec]; rw [ite_eq_left rfl]
  by_cases hslab : slabPtr = 0#64
  · rw [ite_eq_left (Or.inl hslab)]
    exact ⟨fun h => absurd hslab h, fun _ => rfl, fun h => absurd hslab h, _,
      by framecalc using hm⟩
  · have hlt4096 : (BitVec.ofNat 64 sfSlabLen).ult 4096#64 = false := by decide
    rw [ite_eq_right (by simp [hslab, hlt4096])]
    have hsp := sf_region_split (a := slabPtr) (n₁ := 1600) (n₂ := sfSlabLen - 1600)
      (by unfold sfSlabLen; omega) (m := m)
      (by rw [show 1600 + (sfSlabLen - 1600) = sfSlabLen by decide]; framecalc using hm)
    have hSlot : (lkRtSlot slabPtr ⋆ (region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆
      bytes 0#64 sfStreamDefP0 ⋆ R)) m :=
      sep_mono (P := region slabPtr 1600) (P' := lkRtSlot slabPtr) (fun _ hr =>
        region_to_lkRtSlot hr) (by framecalc using hsp)
    have hSubLen : (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat = sfSlabLen - 1600 := by decide
    have hBase1600 : (slabPtr + 1600#64).toNat = slabPtr.toNat + 1600 := by
      rw [BitVec.toNat_add, show (1600#64 : BitVec 64).toNat = 1600 from rfl,
        Nat.mod_eq_of_lt (by unfold sfSlabLen at hSlabNoWrap; omega)]
    refine ⟨region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆ bytes 0#64 sfStreamDefP0 ⋆
      R, hSlot, fun m1 hm1 => ?_⟩
    let rm0 : LkRtMeta :=
      { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0,
        liveMpzLimbs := 0, oomDrops := 0 }
    refine ⟨[], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ bytes 0#64 sfStreamDefP0 ⋆ R,
      by rw [hSubLen]; framecalc using hm1, fun ok m2 hok => ?_⟩
    rcases hok with ⟨rfl, hfail, _⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
    · exfalso; rcases hfail with h1 | h2 | h3 | h4 | ⟨r, hr, _⟩
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
      · rw [hBase1600, hSubLen] at h3; unfold sfSlabLen at hSlabNoWrap h3; omega
      · rw [hSubLen] at h4; exact absurd (sfArenaSlab_size_ok (slabPtr + 1600#64)) (by omega)
      · cases hr
    · dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
      let r0 : RegionEntry :=
        { h := (slabPtr + 1600#64) + BitVec.ofNat 64 (initPad (slabPtr + 1600#64))
          base := slabPtr + 1600#64, cap := (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat,
          live := AllocMap.empty }
      have hbud0 : SfHeapBudget1 [r0] AllocMap.empty 62 :=
        ⟨r0, [], rfl, fun _ _ h => by simp [AllocMap.empty] at h,
         by dsimp only [r0]; rw [hSubLen]; exact sfArenaSlab_calcNumPages_ge _⟩
      refine ⟨[r0], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ bytes 0#64 sfStreamDefP0 ⋆ R,
        by simpa [r0] using hm2, fun ab m3 hab => ?_⟩
      rcases hab with ⟨rfl, hoom, _⟩ | ⟨regs1, abCap, hg1, habNe, _, hge88, hcapAb, _, _, hnwAb,
        _, hm3⟩
      · exact absurd hoom (sf_noOom m2 hbud0 (by decide) (by decide) ⟨_, by simpa [r0] using hm2⟩)
      · dsimp only; rw [ite_eq_right habNe]
        have h88 : 88 + (abCap - 88) = abCap := by change 88 ≤ abCap at hge88; omega
        have hfitAb : 88 + (abCap - 88) ≤ 2 ^ 64 := by rw [hcapAb]; decide
        have hspAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) hfitAb (m := m3)
          (by rw [h88]; framecalc using hm3)
        obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Buf⟩ :=
          region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hspAb)
        refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, _, by framecalc using hm3Buf,
          fun m4 hm4 => ?_⟩
        have hab8Ne : ab + 8#64 ≠ 0#64 := sf_noWrap_add_ne_zero (off := 8) (cap := abCap)
          (by decide) (by omega) (Nat.le_of_lt hnwAb)
        refine ⟨habNe, hab8Ne, Or.inl rfl, 0#64, 0#64, _,
          by unfold sfArenaBufMem at hm4; framecalc using hm4, fun m5 hm5 => ?_⟩
        refine ⟨by decide, ?_⟩
        have hm5Reg : (region ab 88 ⋆
            (region (ab + 88#64) (abCap - 88) ⋆
             MultiHeapInv slabPtr regs1 (AllocMap.empty.insert ab abCap) ⋆
             lkRtMetaMem slabPtr rm0 ⋆ bytes 0#64 sfStreamDefP0 ⋆ R)) m5 :=
          sfArenaBufMem_to_region (m := m5) (by unfold sfArenaBufMem; framecalc using hm5)
        have hm5Cap : (region ab abCap ⋆
            (MultiHeapInv slabPtr regs1 (AllocMap.empty.insert ab abCap) ⋆
             lkRtMetaMem slabPtr rm0 ⋆ bytes 0#64 sfStreamDefP0 ⋆ R)) m5 := by
          have hmg := sf_region_merge (a := ab) (n₁ := 88) (n₂ := abCap - 88) hfitAb (m := m5)
            (by framecalc using hm5Reg)
          rw [h88] at hmg; framecalc using hmg
        refine ⟨regs1, AllocMap.empty.insert ab abCap, lkRtMetaMem slabPtr rm0 ⋆
          bytes 0#64 sfStreamDefP0 ⋆ R, ?_⟩
        rw [ite_eq_right habNe]
        refine ⟨abCap, by simp [AllocMap.insert], by framecalc using hm5Cap,
          fun regs2 m6 _ hm6 => ?_⟩
        refine ⟨0#64, _,
          by unfold lkRtMetaMem at hm6; dsimp only [rm0] at hm6; framecalc using hm6,
          regs2, (AllocMap.empty.insert ab abCap).erase ab, rm0, bytes 0#64 sfStreamDefP0 ⋆ R, ?_⟩
        rw [ite_eq_left rfl]
        refine ⟨by framecalc using hm6, fun m7 hm7 =>
          ⟨fun _ h => absurd rfl h, fun h => absurd h hslab, fun _ _ => rfl,
           MultiHeapInv slabPtr regs2 ((AllocMap.empty.insert ab abCap).erase ab) ⋆
             lkRtMetaMem slabPtr rm0 ⋆ bytes 0#64 sfStreamDefP0, by framecalc using hm7⟩⟩

theorem sfCanonΓ_check_arena_native_defP0 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB)
    (hAddrs : ∀ s ∈ ["lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop",
      "lk_sf_ad_is_def_eq", "lk_sf_ad_add_inductive"], ∃ p : BitVec 64,
        ro.codeAddr s = some p ∧ p ≠ 0#64)
    {slabPtr filePtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hSlabNoWrap : slabPtr.toNat + sfSlabLen < 2 ^ 64)
    (hFileNoWrap : filePtr.toNat + sfStreamDefP0.length < 2 ^ 64)
    (hm : (region slabPtr sfSlabLen ⋆ bytes filePtr sfStreamDefP0 ⋆ R) m) :
    let Γplain := sfCanonΓplain L1Mod L2PlainMod semL2Plain
    let Γ := sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV
    Func.wpRoInd ro (Γ ro) (sfAdCodeSpec Γplain Γ ro)
      lk_sf_check_arena_native.body
      (slabPtr, BitVec.ofNat 64 sfSlabLen, filePtr, BitVec.ofNat 64 sfStreamDefP0.length, 0#64,
        0#64, ()) m
      (fun (rc, ()) m' =>
        (slabPtr ≠ 0#64 → filePtr ≠ 0#64 → rc = 0#64) ∧
        (slabPtr = 0#64 → rc = 15#64) ∧
        (slabPtr ≠ 0#64 → filePtr = 0#64 → rc = 13#64) ∧
        ∃ R', (R ⋆ R') m')
      (fun _ _ _ _ => False) := by
  intro Γplain Γ
  let Ψ3b := sfAdCodeSpec Γplain (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
  have hL1toG : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (Γ ro) :=
    fun f a b x m' P E h => sfCanonΓ_of_L1 deps modeV ro f a b x m' P E (hL1Le f a b x m' P E h)
  have hRtI : (Γ ro).Has "lk_rt_init" lkRtInitSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_rt_init ro hndRt xs m' Q X hs)
  have hAddR : (Γ ro).Has "lk_rt_add_region" lkRtAddRegionSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_rt_add_region ro hndRt xs m' Q X hs)
  have hRtD : (Γ ro).Has "lk_rt_destroy" lkRtDestroySpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_rt_destroy ro hndRt xs m' Q X hs)
  have hRtInitMono : SfSpecMono lkRtInitSpec := fun _ _ _ _ _ _ ⟨Rm, hm0, hk⟩ imp =>
    ⟨Rm, hm0, fun m' hm' => imp _ _ (hk m' hm')⟩
  have hAddRegMono : SfSpecMono lkRtAddRegionSpec := fun _ _ _ _ _ _ ⟨regs, live, Rm, hm0,
    hk⟩ imp =>
    ⟨regs, live, Rm, hm0, fun ok m' hok => imp _ _ (hk ok m' hok)⟩
  have hRtDestMono : SfSpecMono lkRtDestroySpec := fun _ _ _ _ _ _ ⟨regs, live, rm, Rm,
    hb⟩ imp => by
    refine ⟨regs, live, rm, Rm, ?_⟩
    by_cases hds : rm.delStack = 0#64
    · rw [ite_eq_left hds] at hb ⊢; exact ⟨hb.1, fun m' hm' => imp _ _ (hb.2 m' hm')⟩
    · rw [ite_eq_right hds] at hb ⊢
      rcases hb with ⟨cap, hl, hm0, hk⟩
      exact ⟨cap, hl, hm0, fun r' m' hg hm' => imp _ _ (hk r' m' hg hm')⟩
  have hCan := sf5StageCanonOk_of_deps deps modeV
  have hRunMem : lk_sf_run_arena_decoded ∈ lkSfAdLayerMod.fns := by
    simp [lkSfAdLayerMod, lkSfAdLayer_fns, lkSfEntrySrc_fns]
  have hConfAd : RoConformsAt lkSfAdLayerMod ro :=
    ⟨List.nodup_nil, fun m' => m' = ro.mem, by simp [lkSfAdLayerMod, rodataMemAt, emp_sep]⟩
  by_cases hfp0 : filePtr = 0#64
  · subst hfp0
    exact sfCanonΓ_check_arena_native_defP0_null deps modeV ro hL1Le hndRt hSlabNoWrap hm
  -- Non-null `filePtr ≠ 0#64`: FULL positive execution via
  -- `sfCanonΓ_has_run_arena_decoded_plain1_gen`!
  ·
    have hRunRaw := sfCanonΓ_has_run_arena_decoded_plain1_gen deps api hL2Sub modeV ro hL1Le hndRt
      sfTcStateDestroyGenSpec
      (sfL2_has_tc_state_destroy_gen api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
        (by omega) (by omega) (Nat.le_refl _))
      (fun _ _ _ _ _ h => h)
      sfDecGenSpec (sfCanonΓL1_has_free_obj_array_gen ro hndRt)
      (sfDecodeFileOkDefnGenSpec lkDecCoreSpec)
      (sfCanonΓL1_has_decode_file_ok_defn_gen ro hndRt lkDecCoreSpec
        (fun _ _ _ _ _ _ h i => Core.ProofsNameLevel.lkDecCoreSpec_mono h i)
        (sfCanonΓL1_has_free_obj_array ro hndRt))
      hfl hsc
    let S_runW : Spec [i64, i64, i64, i64, i64] [i64] :=
      fun xs m' Q _ => ∃ Q0, (∀ r m1, Q0 r m1 → Q r m1) ∧
        sfRunArenaDecodedPlain1Spec ro Ψ3b sfTcStateDestroyGenSpec sfDecGenSpec
          (sfDecodeFileOkDefnGenSpec lkDecCoreSpec) xs m' Q0 (fun _ _ _ _ => False)
    have hRunMono : SfSpecMono S_runW := fun _ _ _ _ _ _ ⟨Q0, himp, hs⟩ i =>
      ⟨Q0, fun r m1 h => i r m1 (himp r m1 h), hs⟩
    have hRun : (Γ ro).Has "lk_sf_run_arena_decoded" S_runW := fun xs m' Q X ⟨Q0, himp, hs⟩ => by
      have h3b := (hCan.hL3bPost ro hConfAd lk_sf_run_arena_decoded
        (by simp [lkSfEntrySrc_fns])).2 xs m' Q0 (fun _ _ _ _ => False) (hRunRaw xs m' Q0 _ hs)
      exact hCan.hnoex ro _ _ _ _ _ _ _ X
        (hCan.hbody hRunMem ro hConfAd xs m' Q
          (wpRoInd_mono himp (fun _ _ _ _ hx => hx) _ m' h3b))
    refine lk_sf_check_arena_native_wp_clean ro (Γ ro) (sfAdCodeSpec Γplain Γ ro)
      hRtInitMono hAddRegMono hRunMono hRtDestMono hRtI hAddR hRun hRtD _ m _ _ ?_
    dsimp only [sfCheckArenaNativeSpec]; rw [ite_eq_left rfl]
    by_cases hslab : slabPtr = 0#64
    · rw [ite_eq_left (Or.inl hslab)]
      exact ⟨fun h => absurd hslab h, fun _ => rfl, fun h => absurd hslab h, _,
        by framecalc using hm⟩
    · have hlt4096 : (BitVec.ofNat 64 sfSlabLen).ult 4096#64 = false := by decide
      rw [ite_eq_right (by simp [hslab, hlt4096])]
      have hsp := sf_region_split (a := slabPtr) (n₁ := 1600) (n₂ := sfSlabLen - 1600)
        (by unfold sfSlabLen; omega) (m :=
          m) (by rw [show 1600 + (sfSlabLen - 1600) = sfSlabLen by decide]; framecalc using hm)
      have hSlot : (lkRtSlot slabPtr ⋆ (region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆
        bytes filePtr sfStreamDefP0 ⋆ R)) m :=
        sep_mono (P := region slabPtr 1600) (P' := lkRtSlot slabPtr) (fun _ hr =>
          region_to_lkRtSlot hr) (by framecalc using hsp)
      have hSubLen : (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat = sfSlabLen - 1600 := by decide
      have hBase1600 : (slabPtr + 1600#64).toNat = slabPtr.toNat + 1600 := by
        rw [BitVec.toNat_add, show (1600#64 : BitVec 64).toNat = 1600 from rfl,
          Nat.mod_eq_of_lt (by unfold sfSlabLen at hSlabNoWrap; omega)]
      refine ⟨region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆ bytes filePtr sfStreamDefP0 ⋆
        R, hSlot, fun m1 hm1 => ?_⟩
      let rm0 : LkRtMeta :=
        { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0,
          liveMpzLimbs := 0, oomDrops := 0 }
      refine ⟨[], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr sfStreamDefP0 ⋆ R,
        by rw [hSubLen]; framecalc using hm1, fun ok m2 hok => ?_⟩
      rcases hok with ⟨rfl, hfail, _⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
      · exfalso; rcases hfail with h1 | h2 | h3 | h4 | ⟨r, hr, _⟩
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · rw [hBase1600, hSubLen] at h3; unfold sfSlabLen at hSlabNoWrap h3; omega
        · rw [hSubLen] at h4; exact absurd (sfArenaSlab_size_ok (slabPtr + 1600#64)) (by omega)
        · cases hr
      · dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
        let r0 : RegionEntry :=
          { h := (slabPtr + 1600#64) + BitVec.ofNat 64 (initPad (slabPtr + 1600#64))
            base := slabPtr + 1600#64, cap := (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat,
              live := AllocMap.empty }
        have hbud0 : SfHeapBudget1 [r0] AllocMap.empty 62 :=
          ⟨r0, [], rfl, fun _ _ h => by simp [AllocMap.empty] at h,
           by dsimp only [r0]; rw [hSubLen]; exact sfArenaSlab_calcNumPages_ge _⟩
        -- Enter `S_runW` (`sfRunArenaDecodedPlain1Spec`, allocates `ab` 88 B, budget 62 → 61)
        refine ⟨_, fun _ _ h => h, rfl, [r0], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆
          bytes filePtr sfStreamDefP0 ⋆ R,
          sf_noOom m2 hbud0 (by decide) (by decide) ⟨_, by simpa [r0] using hm2⟩,
          by simpa [r0] using hm2,
            fun ab regs1 abCap m3 hg1 habNe hge88 hcapAb hnwAb hnoneAb hm3 => ?_⟩
        have hbud1 : SfHeapBudget1 regs1 (AllocMap.empty.insert ab abCap) 61 :=
          sfHeapBudget1_alloc_small (p := ab) hbud0 hg1 (hcapAb ▸ sf_allocCap_le_2048 (by decide))
        have hab8Ne : ab + 8#64 ≠ 0#64 := sf_noWrap_add_ne_zero (off := 8) (cap :=
          abCap) (by decide) (by omega) (Nat.le_of_lt hnwAb)
        -- Phase B (`sf_decode_defP0`): decodes `sfStreamDefP0` -> `decls`, `o : SfDefP0Objs`,
        -- `liveObjs = 8`!
        refine sf_decode_defP0 hslab hfp0 habNe hab8Ne rfl hbud1 (m := m3)
          (R := sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                region (ab + 88#64) (abCap - 88) ⋆ R)
          (by unfold sfArenaBufMem at hm3; framecalc using hm3)
          fun decls dCap o regs2 live2 m4 hg2 hdcNe hdcGe hdcCap hwfO hLiveO hEraseDc hEraseAllLive
            hbud2 hm4 => ?_
        refine ⟨rfl, decls, _, by framecalc using hm4, ?_⟩
        -- Phase C (`sf_check_file_defP0`): checks `def P0 : Sort 1 := Sort 0` -> `rc = 0#32`, grows
        -- `del_stack: 0 → 16`!
        refine sf_check_file_defP0 deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
          hslab hdcNe hAddrs hwfO hLiveO rfl rfl rfl rfl hbud2 (m := m4) (by framecalc using hm4)
          fun dsPtr dsCap ds regs3 m5 hg3 hdsPtrNe hdsPtrAl hdsCapGe hdsCapEq hdsCapFit hnoneDsPtr
            hdsLen hm5 => ?_
        -- `lk_sf_free_mode_v_spec` (all zeros, no-op)
        have hab16Ne : ab + 16#64 ≠ 0#64 := sf_noWrap_add_ne_zero (off := 16) (cap :=
          abCap) (by decide) (by omega) (Nat.le_of_lt hnwAb)
        let Fmv5 : Mem 64 → Prop :=
          MultiHeapInv slabPtr regs3 (live2.insert dsPtr dsCap) ⋆
          lkRtMetaMem slabPtr
            { rm0 with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 8 } ⋆
          array64 dsPtr ds ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
          cell64 decls o.decl ⋆ o.mem ⋆ region (decls + 8#64) (dCap - 8) ⋆
          bytes filePtr sfStreamDefP0 ⋆ region (ab + 88#64) (abCap - 88) ⋆ R
        refine ⟨hslab, hab16Ne, 0#32, cell64 ab decls ⋆ cell64 (ab + 8#64) 1#64 ⋆ Fmv5,
          by dsimp only [Fmv5]; framecalc using hm5, fun m5a hm5a =>
          ⟨decls, sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
            Fmv5,
            by framecalc using hm5a, ?_⟩⟩
        dsimp only [Fmv5] at hm5a
        -- `lk_sf_free_obj_array(slabPtr, decls, 1)`: frees all 8 `SfDefP0Objs` (`liveObjs: 8 → 0`)
        -- + frees `decls`!
        dsimp only [lkSfFreeObjArraySpec]; rw [ite_eq_right (by simp [hslab, hdcNe])]
        refine ⟨[o.decl], rfl, by decide, ?_⟩
        refine ⟨⟨_,
          by rw [show decls + BitVec.ofNat 64 (0 * 8) = decls by simp]; framecalc using hm5a⟩, ?_⟩
        rw [ite_eq_right hwfO.1]
        have hLiveOIns : o.LiveIn (live2.insert dsPtr dsCap) :=
          sf_defP0_liveIn_of_insert hLiveO hnoneDsPtr
        refine sfDecGen_free_defP0_decl
          (rm := { rm0 with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 8 })
          hwfO hLiveOIns rfl rfl rfl hdsLen (m := m5a) (by framecalc using hm5a)
          fun regs4 ds' m6 hg4 hds'Len hm6 => ?_
        -- Free `decls` (`dCap`)
        let Rdc6 : Mem 64 → Prop :=
          MultiHeapInv slabPtr regs4 (o.eraseAll (live2.insert dsPtr dsCap)) ⋆
          lkRtMetaMem slabPtr
            { rm0 with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 0 } ⋆
          array64 dsPtr ds' ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
          cell64 ab decls ⋆ cell64 (ab + 8#64) 1#64 ⋆
          sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
          region (ab + 88#64) (abCap - 88) ⋆ bytes filePtr sfStreamDefP0 ⋆ R
        have hdcReg : (region decls dCap ⋆ Rdc6) m6 := by
          have h1 : (region decls 8 ⋆ (region (decls + 8#64) (dCap - 8) ⋆ Rdc6)) m6 :=
            sf_array64_to_region (base := decls) (vs := [o.decl]) (by simp) (m := m6)
              (by simp only [array64]; dsimp only [Rdc6]; framecalc using hm6)
          have hleD : dCap ≤ 2048 := hdcCap ▸ sf_allocCap_le_2048 (by decide)
          have hmg := sf_region_merge (a := decls) (n₁ := 8) (n₂ := dCap - 8) (by omega) (m :=
            m6) (by framecalc using h1)
          rwa [show 8 + (dCap - 8) = dCap by omega] at hmg
        have hErIns : o.eraseAll (live2.insert dsPtr dsCap) =
          (o.eraseAll live2).insert dsPtr dsCap := by
          have hND8 : ∀ (x : BitVec 64) (cx : Nat), live2 x = some cx → dsPtr ≠ x :=
            fun x cx hx heq => by subst heq; rw [hnoneDsPtr] at hx; cases hx
          have hEx : ∀ (A : AllocMap) (x y : BitVec 64) (cx : Nat),
            (A.erase y) x = some cx → A x = some cx := by
            intro A x y cx h; unfold AllocMap.erase at h; split at h
            · cases h
            · exact h
          rcases hLiveO with ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩
          have p1 := hND8 _ _ l1
          have p2 := hND8 _ _ (hEx _ _ _ _ l2)
          have p3 := hND8 _ _ (hEx _ _ _ _ (hEx _ _ _ _ l3))
          have p4 := hND8 _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ l4)))
          have p5 := hND8 _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ l5))))
          have p6 :=
            hND8 _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ l6)))))
          have p7 :=
            hND8 _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _
              l7))))))
          have p8 :=
            hND8 _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _
              (hEx _ _ _ _ l8)))))))
          dsimp only [SfDefP0Objs.eraseAll]
          rw [sf_allocMap_erase_insert_ne p1, sf_allocMap_erase_insert_ne p2,
            sf_allocMap_erase_insert_ne p3,
              sf_allocMap_erase_insert_ne p4, sf_allocMap_erase_insert_ne p5,
                sf_allocMap_erase_insert_ne p6,
              sf_allocMap_erase_insert_ne p7, sf_allocMap_erase_insert_ne p8]
        have hdsNeDc : decls ≠ dsPtr := fun heq => by
          subst heq
          have h1 : live2 decls = some dCap := by
            have hEx : ∀ (A : AllocMap) (x y : BitVec 64) (cx : Nat),
              (A.erase y) x = some cx → A x = some cx := by
              intro A x y cx h; unfold AllocMap.erase at h; split at h
              · cases h
              · exact h
            exact hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx
              _ _ _ _ (hEx _ _ _ _ hEraseDc)))))))
          rw [hnoneDsPtr] at h1; cases h1
        have hLiveDc : ((o.eraseAll live2).insert dsPtr dsCap) decls = some dCap := by
          rw [sf_allocMap_insert_ne _ _ hdsNeDc, hEraseDc]
        dsimp only [Rdc6] at hdcReg
        rw [hErIns] at hm6 hdcReg
        dsimp only [lkSfFreeObjArrayLoopSpec, c0MheapFreeSpec]
        refine ⟨regs4, (o.eraseAll live2).insert dsPtr dsCap,
          lkRtMetaMem slabPtr
            { rm0 with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 0 } ⋆
          array64 dsPtr ds' ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
          cell64 ab decls ⋆ cell64 (ab + 8#64) 1#64 ⋆
          sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
          region (ab + 88#64) (abCap - 88) ⋆ bytes filePtr sfStreamDefP0 ⋆ R, ?_⟩
        rw [ite_eq_right hdcNe]
        refine ⟨dCap, hLiveDc, by framecalc using hdcReg, fun regs5 m7 hg5 hm7 => ?_⟩
        -- Free `ab` (`abCap`) using `hEraseAllLive : (o.eraseAll live2).erase decls =
        -- AllocMap.empty.insert ab abCap`!
        have hErAbMap : ((o.eraseAll live2).insert dsPtr dsCap).erase decls =
            (AllocMap.empty.insert ab abCap).insert dsPtr dsCap := by
          rw [sf_allocMap_erase_insert_ne hdsNeDc.symm, hEraseAllLive]
        have hdsNeAb : ab ≠ dsPtr := fun heq => by
          subst heq
          have hEx : ∀ (A : AllocMap) (x y : BitVec 64) (cx : Nat),
            (A.erase y) x = some cx → A x = some cx := by
            intro A x y cx h; unfold AllocMap.erase at h; split at h
            · cases h
            · exact h
          have hAbIn : ((o.eraseAll live2).erase decls) ab = some abCap := by
            rw [hEraseAllLive]; simp [AllocMap.insert]
          have hAbLive2 : live2 ab = some abCap :=
            hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _
              (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ (hEx _ _ _ _ hAbIn))))))))
          rw [hnoneDsPtr] at hAbLive2; cases hAbLive2
        rw [hErAbMap] at hm7
        have hL7Ab : ((AllocMap.empty.insert ab abCap).insert dsPtr dsCap) ab = some abCap := by
          simp only [AllocMap.insert, hdsNeAb, ↓reduceIte]
        let Rab7 : Mem 64 → Prop :=
          MultiHeapInv slabPtr regs5 ((AllocMap.empty.insert ab abCap).insert dsPtr dsCap) ⋆
          lkRtMetaMem slabPtr
            { rm0 with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 0 } ⋆
          array64 dsPtr ds' ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
          region (ab + 88#64) (abCap - 88) ⋆ bytes filePtr sfStreamDefP0 ⋆ R
        have habReg : (region ab 88 ⋆ Rab7) m7 :=
          sfArenaBufMem_to_region (ab := ab) (m :=
            m7) (by unfold sfArenaBufMem; dsimp only [Rab7]; framecalc using hm7)
        refine ⟨regs5, (AllocMap.empty.insert ab abCap).insert dsPtr dsCap,
          lkRtMetaMem slabPtr
            { rm0 with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 0 } ⋆
          array64 dsPtr ds' ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
          bytes filePtr sfStreamDefP0 ⋆ R, hL7Ab,
          by dsimp only [Rab7] at habReg; framecalc using habReg, fun regs6 m8 hg6 hm8 => ?_⟩
        -- Leak check (`rt->live_objs = 0#64`) + `lk_rt_destroy` (frees `dsPtr`!) -> returns **EXACT
        -- `0#64`**!
        have hErAb : ((AllocMap.empty.insert ab abCap).insert dsPtr dsCap).erase ab =
            AllocMap.empty.insert dsPtr dsCap := by
          rw [sf_allocMap_erase_insert_ne hdsNeAb.symm, sf_allocMap_erase_insert_eq rfl]
        rw [hErAb] at hm8
        have hdsReg : (region dsPtr dsCap ⋆
            (MultiHeapInv slabPtr regs6 (AllocMap.empty.insert dsPtr dsCap) ⋆
             lkRtMetaMem slabPtr
               { rm0 with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 0 } ⋆
             bytes filePtr sfStreamDefP0 ⋆ R)) m8 := by
          have h1 : (region dsPtr (ds'.length * 8) ⋆ (region (dsPtr + 128#64) (dsCap - 128) ⋆
              (MultiHeapInv slabPtr regs6 (AllocMap.empty.insert dsPtr dsCap) ⋆
               lkRtMetaMem slabPtr
                 { rm0 with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 0 } ⋆
               bytes filePtr sfStreamDefP0 ⋆ R))) m8 :=
            sf_array64_to_region (base := dsPtr) (vs := ds') (by simp [hds'Len]) (m := m8)
              (by framecalc using hm8)
          rw [show ds'.length * 8 = 128 by omega] at h1
          have hmg := sf_region_merge (a := dsPtr) (n₁ := 128) (n₂ := dsCap - 128)
            (by omega) (m := m8) (by framecalc using h1)
          rw [show 128 + (dsCap - 128) = dsCap by omega] at hmg; framecalc using hmg
        refine ⟨0#64, _, by unfold lkRtMetaMem at hm8; dsimp only [rm0] at hm8; framecalc using hm8,
          regs6, AllocMap.empty.insert dsPtr dsCap,
          { rm0 with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := 0 },
          bytes filePtr sfStreamDefP0 ⋆ R, ?_⟩
        rw [ite_eq_right hdsPtrNe]
        refine ⟨dsCap, by simp [AllocMap.insert], by framecalc using hdsReg,
          fun regs7 m9 _ hm9 => ?_⟩
        simp only [show (0#32 : BitVec 32).setWidth 64 = 0#64 from rfl, ne_eq, not_true_eq_false,
          and_false, ↓reduceIte]
        exact ⟨fun _ _ => trivial, fun h => absurd h hslab, fun _ h => absurd h hfp0,
          MultiHeapInv slabPtr regs7 ((AllocMap.empty.insert dsPtr dsCap).erase dsPtr) ⋆
            lkRtMetaMem slabPtr
              { rm0 with delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0 } ⋆
            bytes filePtr sfStreamDefP0, by framecalc using hm9⟩

end

private theorem lkSfFullWpDefP0_std3_bundle : True := by
  let _ := @sf_check_file_defP0
  let _ := @sfCanonΓ_check_arena_native_defP0
  trivial

#assert_std3 lkSfFullWpDefP0_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0
