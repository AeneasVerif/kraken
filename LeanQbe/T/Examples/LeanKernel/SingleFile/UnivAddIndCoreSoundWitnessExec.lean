/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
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
# Wave-E6 Concrete Mapped `Mem 64` Executions for `UnivAddIndCoreSoundWitness`
(`SingleFile/UnivAddIndCoreSoundWitnessExec`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, `0` mocks, `0` `Env.override`
shadowing) concrete mapped `Mem 64` executions supporting `UnivAddIndCoreSoundWitness`:

1. **Concrete `1,600`-B `LkTwoZoneExtInv` Runtime & Populated-Cache / Non-Null `lctx` Executions:**
   - `nvExec_exprMapClearLoop_populated`: directly executes `sfInd_exprMapClearLoop_populated` on
     real mapped `nvMemMapPop` (`s.st = 1#32` `LkExprMapSlot`), clearing every slot to `empty`.
   - `nvExec_exprPsetClearLoop_populated`: directly executes `sfInd_exprPsetClearLoop_populated` on
     real mapped `nvMemPsetPop` (`s.st = 1#64` `LkExprPsetSlot`), clearing it to `empty`.
   - `nvExec_alloc_tc_nonnull_lctx_populated`: directly executes
     `sfInd_alloc_tc_nonnull_lctx_twoZoneExt` on real mapped `2,024`-B `nvMemAllocPop` with non-null
     `ctx`, `st`, `envP`, non-null `lctx = 0x10780#64 ≠ 0#64`, populated `SfIndTcCaches7` (`s.st =
     1#32` & `1#64`), and version mismatch (`curVer = 0#64 ≠ lkTcEnvVerTag envP 0#64`).
   - `nvExec_sfIndCbClosedEnv_all6_and_whnf`: instantiates BOTH
     `sfIndCbClosedEnv_has_all6_ind_callbacks` (`6/6` `lk_sf_ind_*` `.Has` judgments) AND
     `sfIndCbClosedEnv_sound` on real compiled `lk_sf_ind_whnf.body` inside `730`-fn zero-mock
     `sfIndCbClosedEnv` over `nvMemAllocPop`, clearing the populated caches, updating `st->env_ver`,
     writing `15#32` (`OOM`) to `ctx->last_err`, and returning `0#64`.
2. **Concrete Non-Vacuous `SfIndCore6CbSound` & `sfInd_6cb_tcOps_sound` (`[P0-1]`):**
   - `nvExec_6cb_sound_and_wrappers`: constructs a concrete non-vacuous `SfIndCore6CbSound InBound7`
     instance over real mapped `nvMem6Cb` with non-null `&m_s.lctx = 0x5030#64 ≠ 0#64` where ALL
     `6/6` callbacks (`whnf`, `infer`, `check`, `ensure_sort`, `ensure_type`, `is_def_eq`) execute
     and return non-null expression pointers (`0x6000#64`, `0x6010#64`) / `1#32`, and fires ALL
     `6/6` compiled wrapper contracts via `sfInd_6cb_tcOps_sound`.
3. **Concrete `False : Prop` 0-Ctor Large-Elim Execution (`nvExec_largeElim_false`):**
   - Directly executes `sfInd_largeElimSpec_sound` on real mapped `nvMemLargeFalse` through the
     `isNotZ = 0#32`, `nCt = 0#64` 0-constructor `Prop` path for `vFalseDecl`, proving
     `rc = 0#32 ∧ vFalseDecl.CanLargeElim`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel (lkListLenSpec)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl (lk_decl_kind lk_decl_induct_nparams)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs (lkIndObjVecNewSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2 (lkIndCheckLargeElimSpec lkIndInitElimLevelSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3 (lkIndInitKTargetSpec lkIndStateDestroySpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4 (lkAddInductiveCoreSpec lkIndWp4CertEnv
  lkIndWp4CertSpecs lkAddIndInitProjsEtaSpec lkAddIndIsRecSpec lkPrecheckDeclSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5 (lkIndStateNewSpec lkAddIndCheckTypesSpec
  lkAddIndDeclareTypesSpec lkAddIndDeclareCtorsSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6 (lkAddIndRunSpec lkAddIndChkCtorsSpec
  lkAddIndMkRecInfosSpec lkAddIndDeclRecsSpec lkAddIndChkRecsSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7 (lkIndOwnNames lkIndSteps lkIndBaseEnv
  lkIndFullEnv lkIndDecl6_fns lkIndRem37_fns)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested (lk_env_add_inductive lkIndNested_fns)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp (lkEnvAddInductiveSpec
  lkNestedStateDestroySpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2 (lkNestedStateNewSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3 (lkNestedRunSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4 (lkLeanEnvAddInductiveSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5 (lkIndNestedAllSteps)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
  (LkExprMapSlot LkExprPsetSlot lkExprMapMem lkExprPsetMem lkExprMapClearLoop lkExprPsetClearLoop
   lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (lkSfCtxMem lkSfIndUnarySpec lkSfIndCheckSpec
  lkSfIndEnsureSortSpec lkSfIndIsDefEqSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon (sfIndCbFns)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkLiveObjAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (envOr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreSoundWitnessExec leaked arch imports: {arch.toList}"

/-! ## 0. Shared Contiguous Memory & `MultiHeapInv []` Helpers -/

public section

theorem at_append_sep {a : BitVec 64} {bs1 bs2 : List UInt8}
    {P1 P2 : Mem 64 → Prop} {n1 n2 : Nat}
    (hl1 : bs1.length = n1) (hl2 : bs2.length = n2) (hfit : n1 + n2 < 2 ^ 64)
    (h1 : P1 (bs1.At a)) (h2 : P2 (bs2.At (a + BitVec.ofNat 64 n1))) :
    (P1 ⋆ P2) ((bs1 ++ bs2).At a) := by
  have hEq : Eq ((bs1 ++ bs2).At a) ((bs1 ++ bs2).At a) := rfl
  rw [eq_append_At a bs1 bs2 (by omega), hl1] at hEq
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hEq
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1 ▸ h1, hm2 ▸ h2⟩

theorem cell64_at (a v : BitVec 64) :
    cell64 a v ((bytes64 [v]).At a) := by
  have h : array64 a [v] ((bytes64 [v]).At a) := array64_bytes a [v] (by simp)
  rw [array64_cons, array64_nil, sep_emp] at h; exact h

theorem cell32_at (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v ((Int.toBytes 4 v.toInt).At a) := rfl

theorem array64_2_at (a v0 v1 : BitVec 64) :
    (cell64 a v0 ⋆ cell64 (a + 8#64) v1) ((bytes64 [v0, v1]).At a) := by
  have h := array64_bytes a [v0, v1] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h; exact h

theorem mem_of_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : a ∈ m := by
  obtain ⟨m1, m2, hu, _, hm1, _⟩ := sep_iff.mp h
  have ha1 : a ∈ m1 := by
    change (Int.toBytes 8 v.toInt).At a = m1 at hm1
    rw [← hm1]; exact (mem_At_iff _ _ _).mpr ⟨0, by rw [Int.toBytes_length]; omega, by simp⟩
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl ha1

theorem mem_of_cell32 {a : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) a v ⋆ R) m) : a ∈ m := by
  obtain ⟨m1, m2, hu, _, hm1, _⟩ := sep_iff.mp h
  have ha1 : a ∈ m1 := by
    change (Int.toBytes 4 v.toInt).At a = m1 at hm1
    rw [← hm1]; exact (mem_At_iff _ _ _).mpr ⟨0, by rw [Int.toBytes_length]; omega, by simp⟩
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl ha1

theorem no_mem_At_of_range {base a : BitVec 64} {bs : List UInt8}
    (hRange : a.toNat < base.toNat ∨ base.toNat + bs.length ≤ a.toNat)
    (hNoWrap : base.toNat + bs.length < 2 ^ 64) (hm : a ∈ bs.At base) : False := by
  obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp hm
  have hTo : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha : a.toNat = base.toNat + i := by rw [heq, hTo]
  omega

theorem inter_empty_of_disj {m1 m2 : Mem 64} (h : ∀ a, a ∈ m1 → a ∉ m2) : m1.inter m2 = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [Std.ExtHashMap.getElem?_empty]
  refine Std.ExtHashMap.getElem?_eq_none fun hm => ?_
  have ⟨h1, h2⟩ := Std.ExtHashMap.mem_inter_iff.mp hm
  exact h k h1 h2

theorem c0MheapMalloc_emptyRegs_oom {rt sz : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (MultiHeapInv rt [] AllocMap.empty ⋆ F) m)
    (hQ : ∀ m', (MultiHeapInv rt [] AllocMap.empty ⋆ F) m' → Q (0#64, ()) m') :
    c0MheapMallocSpec (rt, sz, ()) m Q X := by
  refine ⟨[], AllocMap.empty, F, hm, fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ | ⟨regs', cap, hGeom, _, _, _, _, _, _, _, _, hm'⟩
  · exact hQ m' hm'
  · obtain ⟨_, _, _, _, hm1, _⟩ := sep_iff.mp hm'
    obtain ⟨_, _, _, _, ⟨_, _, _, hstLive, _⟩, _⟩ := sep_iff.mp hm1
    have hNil : regs' = [] := List.eq_nil_of_length_eq_zero hGeom.1
    subst hNil
    have hEq := congrFun hstLive p
    simp [multiLive, AllocMap.empty, AllocMap.insert] at hEq

end

private theorem array64_3_at (a v0 v1 v2 : BitVec 64) :
    (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2)
      ((bytes64 [v0, v1, v2]).At a) := by
  have h := array64_bytes a [v0, v1, v2] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  have e8 : a + 8 = a + 8#64 := rfl
  have e16 : a + 8#64 + 8 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [e8, e16] at h; fperm h

private theorem array64_6_at (a v0 v1 v2 v3 v4 v5 : BitVec 64) :
    (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2 ⋆
     cell64 (a + 24#64) v3 ⋆ cell64 (a + 32#64) v4 ⋆ cell64 (a + 40#64) v5)
      ((bytes64 [v0, v1, v2, v3, v4, v5]).At a) := by
  have h := array64_bytes a [v0, v1, v2, v3, v4, v5] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
    array64_cons, array64_nil, sep_emp] at h
  have e8 : a + 8 = a + 8#64 := rfl
  have e16 : a + 8#64 + 8 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : a + 16#64 + 8 = a + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e32 : a + 24#64 + 8 = a + 32#64 := by rw [BitVec.add_assoc]; rfl
  have e40 : a + 32#64 + 8 = a + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [e8, e16, e24, e32, e40] at h; fperm h

private theorem decCore_scalar {rt o : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hsc : isTaggedScalar o = true) (hq : Q (0#32, ()) m) :
    lkDecCoreSpec (rt, o, ()) m Q X :=
  Or.inr (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr hsc)]; exact hq)

public section

/-! ## 1. Concrete `1,600`-B `LkTwoZoneExtInv`, Populated Cache Clearing, Non-Null `lctx`, &
`730`-Fn `sfIndCbClosedEnv_sound` -/

/-- Concrete `0`-mock `RoState`, `Γext := ⊥`, and `Ψ := ⊥`. -/
@[expose] def nvExRo : RoState where
  addr := fun _ => none
  mem := ∅
  codeAddr := fun _ => none

@[expose] def nvExBotEnv : Env := fun _ _ _ _ _ _ _ => False
@[expose] def nvExBotPsi : RoState → CodeSpecEnv := fun _ _ _ _ _ _ _ _ => False

/-- Concrete base addresses for the `1,600`-B `LkTwoZoneExtInv` runtime and contiguous auxiliary
structs (`st`, `ctx`, `env`, `lctx`, `mapBuf`, `psetBuf`, `decl`). -/
@[expose] def nvRtAddr      : BitVec 64 := 0x10000#64
@[expose] def nvStAddr      : BitVec 64 := 0x10640#64
@[expose] def nvCtxAddr     : BitVec 64 := 0x10718#64
@[expose] def nvEnvAddr     : BitVec 64 := 0x10740#64
@[expose] def nvLctxAddr    : BitVec 64 := 0x10780#64
@[expose] def nvMapBufAddr  : BitVec 64 := 0x10798#64
@[expose] def nvPsetBufAddr : BitVec 64 := 0x107C8#64
@[expose] def nvDeclAddr    : BitVec 64 := 0x10640#64

/-- Concrete `1,600`-byte `MultiHeapInv [] AllocMap.empty ⋆ lkRtMetaMem` image at `nvRtAddr`. -/
@[expose] def nvRtBytes : List UInt8 :=
  bytes64 [0#64, 0#64] ++
  bytes64 (List.replicate mheapMaxRegions 0#64) ++
  bytes64 (List.replicate mheapMaxRegions 0#64) ++
  bytes64 (List.replicate mheapMaxRegions 0#64) ++
  bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64]

/-- Concrete populated `LkExprMapSlot` array (`s.st = 1#32`!) and `LkExprPsetSlot` array
(`s.st = 1#64`!). -/
@[expose] def nvPopMapSlots : List LkExprMapSlot :=
  [⟨1#64, 3#64, 0x1234#32, 1#32⟩, LkExprMapSlot.empty]

@[expose] def nvPopPsetSlots : List LkExprPsetSlot :=
  [⟨1#64, 3#64, 0x11#32, 0x22#32, 1#64⟩]

/-- Concrete `SfIndTcCaches7` containing BOTH a populated `LkExprMap` (`s.st = 1#32`) AND a
populated `LkExprPairSet` (`s.st = 1#64`). -/
@[expose] def nvPopCaches7 : SfIndTcCaches7 where
  m0 := ⟨nvMapBufAddr, 2#64, 1#64, nvPopMapSlots⟩
  m1 := ⟨0#64, 0#64, 0#64, []⟩
  m2 := ⟨0#64, 0#64, 0#64, []⟩
  m3 := ⟨0#64, 0#64, 0#64, []⟩
  m4 := ⟨0#64, 0#64, 0#64, []⟩
  p0 := ⟨nvPsetBufAddr, 1#64, 1#64, nvPopPsetSlots⟩
  p1 := ⟨0#64, 0#64, 0#64, []⟩

@[expose] def nvPopMapSlotBytes (s : LkExprMapSlot) : List UInt8 :=
  bytes64 [s.key, s.val] ++ Int.toBytes 4 s.kh.toInt ++ Int.toBytes 4 s.st.toInt

@[expose] def nvPopPsetSlotBytes (s : LkExprPsetSlot) : List UInt8 :=
  bytes64 [s.a, s.b] ++ Int.toBytes 4 s.ha.toInt ++ Int.toBytes 4 s.hb.toInt ++ bytes64 [s.st]

@[expose] def nvPopMapBufBytes : List UInt8 :=
  nvPopMapSlotBytes ⟨1#64, 3#64, 0x1234#32, 1#32⟩ ++ nvPopMapSlotBytes LkExprMapSlot.empty

@[expose] def nvPopPsetBufBytes : List UInt8 :=
  nvPopPsetSlotBytes ⟨1#64, 3#64, 0x11#32, 0x22#32, 1#64⟩

/-- Concrete mapped `Mem 64` for `sfInd_exprMapClearLoop_populated`: `1,600`-B `LkTwoZoneExtInv` +
`48`-B populated `LkExprMapSlot` array (`s.st = 1#32`). -/
@[expose] def nvMemMapPop : Mem 64 :=
  (nvRtBytes ++ nvPopMapBufBytes).At nvRtAddr

/-- Concrete mapped `Mem 64` for `sfInd_exprPsetClearLoop_populated`: `1,600`-B `LkTwoZoneExtInv` +
`32`-B populated `LkExprPsetSlot` array (`s.st = 1#64`). -/
@[expose] def nvMemPsetPop : Mem 64 :=
  (nvRtBytes ++ nvPopPsetBufBytes).At nvRtAddr

/-- Concrete `216`-B `LkTcState` (`st`) with populated `m0`/`p0` headers and version mismatch
(`curVer = 0#64 ≠ lkTcEnvVerTag nvEnvAddr 0#64`). -/
@[expose] def nvStPopBytes : List UInt8 :=
  bytes64 [nvRtAddr, 0#64, nvEnvAddr] ++
  bytes64 [0#64, 0#64] ++
  bytes64 [nvMapBufAddr, 2#64, 1#64] ++
  bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [0#64, 0#64, 0#64] ++ bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [nvPsetBufAddr, 1#64, 1#64] ++
  bytes64 [0#64, 0#64, 0#64] ++
  bytes64 [0#64]

@[expose] def nvCtxBytes : List UInt8 :=
  bytes64 [nvStAddr, 0#64, 100#64, 100#64] ++ Int.toBytes 4 (0#32 : BitVec 32).toInt ++
  Int.toBytes 4 (0#32 : BitVec 32).toInt

@[expose] def nvEnvBytes : List UInt8 :=
  bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]

@[expose] def nvLctxBytes : List UInt8 :=
  bytes64 [1#64, 0#64, 0#64]

@[expose] def nvAllocTailBytes : List UInt8 :=
  nvStPopBytes ++ nvCtxBytes ++ nvEnvBytes ++ nvLctxBytes ++
  nvPopMapBufBytes ++ nvPopPsetBufBytes

/-- Concrete mapped `2,024`-B `Mem 64` for `sfInd_alloc_tc_nonnull_lctx_twoZoneExt` and
`sfIndCbClosedEnv_sound` on `lk_sf_ind_whnf.body`. -/
@[expose] def nvMemAllocPop : Mem 64 :=
  (nvRtBytes ++ nvAllocTailBytes).At nvRtAddr

end

public theorem nvRtBytes_len : nvRtBytes.length = 1600 := by
  simp [nvRtBytes, bytes64_length, mheapMaxRegions]

private theorem nvPopMapSlotBytes_len (s : LkExprMapSlot) :
    (nvPopMapSlotBytes s).length = 24 := by
  simp [nvPopMapSlotBytes, bytes64_length, Int.toBytes_length]

private theorem nvPopPsetSlotBytes_len (s : LkExprPsetSlot) :
    (nvPopPsetSlotBytes s).length = 32 := by
  simp [nvPopPsetSlotBytes, bytes64_length, Int.toBytes_length]

private theorem nvAllocTailBytes_len : nvAllocTailBytes.length = 424 := by
  simp [nvAllocTailBytes, nvStPopBytes, nvCtxBytes, nvEnvBytes, nvLctxBytes,
    nvPopMapBufBytes, nvPopPsetBufBytes, bytes64_length, Int.toBytes_length,
    nvPopMapSlotBytes_len, nvPopPsetSlotBytes_len]

private theorem nvPopMapSlot_at (a : BitVec 64) (s : LkExprMapSlot) :
    s.atPtr a ((nvPopMapSlotBytes s).At a) := by
  have h1 := array64_2_at a s.key s.val
  have h2 := cell32_at (a + 16#64) s.kh
  have h3 := cell32_at (a + 20#64) s.st
  have e20 : a + 16#64 + BitVec.ofNat 64 4 = a + 20#64 := by rw [BitVec.add_assoc]; rfl
  have h23 := at_append_sep (n1 := 4) (n2 := 4) (Int.toBytes_length 4 _) (Int.toBytes_length 4 _)
    (by decide) h2 (e20.symm ▸ h3)
  have h123 := at_append_sep (n1 := 16) (n2 := 8) (by simp [bytes64_length])
    (by simp [Int.toBytes_length]) (by decide) h1 h23
  unfold LkExprMapSlot.atPtr nvPopMapSlotBytes
  rw [List.append_assoc]; rw [e20] at h123; fperm h123

private theorem nvPopPsetSlot_at (a : BitVec 64) (s : LkExprPsetSlot) :
    s.atPtr a ((nvPopPsetSlotBytes s).At a) := by
  have h1 := array64_2_at a s.a s.b
  have h2 := cell32_at (a + 16#64) s.ha
  have h3 := cell32_at (a + 20#64) s.hb
  have h4 := cell64_at (a + 24#64) s.st
  have e24 : a + 20#64 + BitVec.ofNat 64 4 = a + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e20 : a + 16#64 + BitVec.ofNat 64 4 = a + 20#64 := by rw [BitVec.add_assoc]; rfl
  have lSt : (bytes64 [s.st]).length = 8 := by simp [bytes64, Int.toBytes_length]
  have lHb : (Int.toBytes 4 s.hb.toInt).length = 4 := Int.toBytes_length 4 _
  have lHa : (Int.toBytes 4 s.ha.toInt).length = 4 := Int.toBytes_length 4 _
  have h34 := at_append_sep (n1 := 4) (n2 := 8) lHb lSt (by decide) h3 (e24.symm ▸ h4)
  have h234 := at_append_sep (n1 := 4) (n2 := 12) lHa
    (by rw [List.length_append, lHb, lSt]) (by decide) h2 (e20.symm ▸ h34)
  have h1234 := at_append_sep (n1 := 16) (n2 := 16) (by simp [bytes64_length])
    (by rw [List.length_append, List.length_append, lHa, lHb, lSt]) (by decide) h1 h234
  unfold LkExprPsetSlot.atPtr nvPopPsetSlotBytes
  have hEq : bytes64 [s.a, s.b] ++ Int.toBytes 4 s.ha.toInt ++ Int.toBytes 4 s.hb.toInt ++
      bytes64 [s.st] =
      bytes64 [s.a, s.b] ++ (Int.toBytes 4 s.ha.toInt ++
        (Int.toBytes 4 s.hb.toInt ++ bytes64 [s.st])) := by
    simp only [List.append_assoc]
  rw [hEq]; rw [e20, e24] at h1234; fperm h1234

private theorem nvPopMapBuf_at (a : BitVec 64) :
    lkExprMapSlotsMem a 0 nvPopMapSlots (nvPopMapBufBytes.At a) := by
  have h0 := nvPopMapSlot_at a ⟨1#64, 3#64, 0x1234#32, 1#32⟩
  have h1 := nvPopMapSlot_at (a + 24#64) LkExprMapSlot.empty
  have h01 := at_append_sep (n1 := 24) (n2 := 24) (nvPopMapSlotBytes_len _)
    (nvPopMapSlotBytes_len _) (by decide) h0 h1
  unfold nvPopMapSlots nvPopMapBufBytes
  simp only [lkExprMapSlotsMem, Nat.zero_mul, Nat.zero_add, Nat.one_mul, BitVec.add_zero, sep_emp]
  exact h01

private theorem nvPopPsetBuf_at (a : BitVec 64) :
    lkExprPsetSlotsMem a 0 nvPopPsetSlots (nvPopPsetBufBytes.At a) := by
  have h0 := nvPopPsetSlot_at a ⟨1#64, 3#64, 0x11#32, 0x22#32, 1#64⟩
  unfold nvPopPsetSlots nvPopPsetBufBytes
  simp only [lkExprPsetSlotsMem, Nat.zero_mul, BitVec.add_zero, sep_emp]
  exact h0

public theorem nvRt_mheap_ok :
    (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
      lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                             liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 })
      (nvRtBytes.At nvRtAddr) := by
  have h1 := array64_2_at nvRtAddr 0#64 0#64
  have h2 := array64_bytes (nvRtAddr + 16#64) (List.replicate mheapMaxRegions 0#64) (by decide)
  have h3 := array64_bytes (nvRtAddr + 528#64) (List.replicate mheapMaxRegions 0#64) (by decide)
  have h4 := array64_bytes (nvRtAddr + 1040#64) (List.replicate mheapMaxRegions 0#64) (by decide)
  have h5 := array64_6_at (nvRtAddr + 1552#64) 0#64 0#64 0#64 0#64 0#64 0#64
  have h45 := at_append_sep (n1 := 512) (n2 := 48) (by simp [bytes64_length, mheapMaxRegions])
    (by simp [bytes64_length]) (by decide) h4 h5
  have h345 := at_append_sep (n1 := 512) (n2 := 560) (by simp [bytes64_length, mheapMaxRegions])
    (by simp [bytes64_length, mheapMaxRegions]) (by decide) h3 h45
  have h2345 := at_append_sep (n1 := 512) (n2 := 1072) (by simp [bytes64_length, mheapMaxRegions])
    (by simp [bytes64_length, mheapMaxRegions]) (by decide) h2 h345
  have hAll := at_append_sep (n1 := 16) (n2 := 1584) (by simp [bytes64_length])
    (by simp [bytes64_length, mheapMaxRegions]) (by decide) h1 h2345
  let st0 : MultiHeapState :=
    { regs := [], active := 0
      heaps := List.replicate mheapMaxRegions 0#64
      bases := List.replicate mheapMaxRegions 0#64
      ends := List.replicate mheapMaxRegions 0#64 }
  have hWf0 : st0.Wf :=
    ⟨by decide, by simp [st0], by simp [st0], by simp [st0], fun _ => rfl,
     fun h => by simp [st0] at h, fun _ _ hi => by simp [st0] at hi,
     fun _ hi => by simp [st0] at hi⟩
  have hCore : (mheapMem nvRtAddr st0 ⋆
      lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                             liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 })
      (nvRtBytes.At nvRtAddr) := by
    unfold mheapMem lkRtMetaMem; dsimp only [st0, regionsMem]
    rw [sep_emp]; dsimp only [nvRtBytes]; simp only [List.append_assoc]; fperm hAll
  exact sep_mono (fun _ hm => ⟨st0, hWf0, rfl, rfl, hm⟩) hCore

private theorem nvRt_twoZoneExt_ok :
    LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty
      (nvRtBytes.At nvRtAddr) := by
  have htz := lkRtInit_to_twoZone (R := emp) (by rw [sep_emp]; exact nvRt_mheap_ok)
  rw [sep_emp] at htz
  have hext := lkTwoZoneInv_to_extEmpty (F := emp) (by rw [sep_emp]; exact htz)
  rw [sep_emp] at hext; exact hext

private theorem nvPopCaches7_wf : nvPopCaches7.wf :=
  ⟨fun _ => ⟨rfl, by decide⟩, fun h => absurd rfl h, fun h => absurd rfl h,
   fun h => absurd rfl h, fun h => absurd rfl h,
   fun _ => ⟨rfl, by decide⟩, fun h => absurd rfl h⟩

private theorem nvPopMap_clearSafe :
    SfExprMapClearSafe LkHeapMap.empty LkHeapMap.empty nvPopMapSlots :=
  .consPop rfl (Or.inl ⟨Or.inr (by decide), rfl⟩) (Or.inl ⟨Or.inr (by decide), rfl⟩)
    (.consEmpty (by decide) (.nil _))

private theorem nvPopPset_clearSafe :
    SfExprPsetClearSafe LkHeapMap.empty LkHeapMap.empty nvPopPsetSlots :=
  .consPop rfl (Or.inl ⟨Or.inr (by decide), rfl⟩) (Or.inl ⟨Or.inr (by decide), rfl⟩) (.nil _)

private theorem nvPopCaches7_clearSafe :
    nvPopCaches7.clearSafe LkHeapMap.empty LkHeapMap.empty :=
  ⟨LkHeapMap.empty, LkHeapMap.empty, LkHeapMap.empty, LkHeapMap.empty, LkHeapMap.empty,
   LkHeapMap.empty,
   by dsimp only [SfIndMapState.clearSafe, nvPopCaches7]; rw [ite_eq_right (by decide)]
      exact nvPopMap_clearSafe,
   by dsimp only [SfIndMapState.clearSafe, nvPopCaches7]; rw [ite_eq_left rfl],
   by dsimp only [SfIndMapState.clearSafe, nvPopCaches7]; rw [ite_eq_left rfl],
   by dsimp only [SfIndMapState.clearSafe, nvPopCaches7]; rw [ite_eq_left rfl],
   by dsimp only [SfIndMapState.clearSafe, nvPopCaches7]; rw [ite_eq_left rfl],
   by dsimp only [SfIndPsetState.clearSafe, nvPopCaches7]; rw [ite_eq_right (by decide)]
      exact nvPopPset_clearSafe,
   by dsimp only [SfIndPsetState.clearSafe, nvPopCaches7]; rw [ite_eq_left rfl]⟩

private theorem nvAllocTail_sep :
    (lkSfCtxMem nvCtxAddr nvStAddr 0#64 100#64 100#64 0#32 0#32 ⋆
     cell64 nvStAddr nvRtAddr ⋆ cell64 (nvStAddr + 8#64) 0#64 ⋆
     cell64 (nvStAddr + 16#64) nvEnvAddr ⋆ cell64 (nvStAddr + 208#64) 0#64 ⋆
     cell64 (nvEnvAddr + 40#64) 0#64 ⋆
     nvPopCaches7.mem nvStAddr ⋆ lkLocalCtxMem nvLctxAddr 1#64 0#64 0#64 ⋆
     (Eq ((bytes64 [0#64, 0#64]).At (nvStAddr + 24#64)) ⋆
      Eq ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]).At nvEnvAddr) ⋆
      Eq ((bytes64 [0#64, 0#64]).At (nvEnvAddr + 48#64))))
      (nvAllocTailBytes.At nvStAddr) := by
  have hSt0 := array64_3_at nvStAddr nvRtAddr 0#64 nvEnvAddr
  have hPad : Eq ((bytes64 [0#64, 0#64]).At (nvStAddr + 24#64))
      ((bytes64 [0#64, 0#64]).At (nvStAddr + 24#64)) := rfl
  have hM0 : lkExprMapMem (nvStAddr + 40#64) nvMapBufAddr 2#64 1#64
      ((bytes64 [nvMapBufAddr, 2#64, 1#64]).At (nvStAddr + 40#64)) :=
    array64_3_at (nvStAddr + 40#64) nvMapBufAddr 2#64 1#64
  have hEmpM : ∀ p : BitVec 64, lkExprMapMem p 0#64 0#64 0#64 ((bytes64 [0#64, 0#64, 0#64]).At p) :=
    fun p => array64_3_at p 0#64 0#64 0#64
  have hP0 : lkExprPsetMem (nvStAddr + 160#64) nvPsetBufAddr 1#64 1#64
      ((bytes64 [nvPsetBufAddr, 1#64, 1#64]).At (nvStAddr + 160#64)) :=
    array64_3_at (nvStAddr + 160#64) nvPsetBufAddr 1#64 1#64
  have hP1 : lkExprPsetMem (nvStAddr + 184#64) 0#64 0#64 0#64
      ((bytes64 [0#64, 0#64, 0#64]).At (nvStAddr + 184#64)) :=
    array64_3_at (nvStAddr + 184#64) 0#64 0#64 0#64
  have hVer := cell64_at (nvStAddr + 208#64) 0#64
  have s8 := at_append_sep (n1 := 24) (n2 := 8) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) hP1 hVer
  have s7 := at_append_sep (n1 := 24) (n2 := 32) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) hP0 s8
  have s6 := at_append_sep (n1 := 24) (n2 := 56) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (hEmpM (nvStAddr + 136#64)) s7
  have s5 := at_append_sep (n1 := 24) (n2 := 80) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (hEmpM (nvStAddr + 112#64)) s6
  have s4 := at_append_sep (n1 := 24) (n2 := 104) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (hEmpM (nvStAddr + 88#64)) s5
  have s3 := at_append_sep (n1 := 24) (n2 := 128) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (hEmpM (nvStAddr + 64#64)) s4
  have s2 := at_append_sep (n1 := 24) (n2 := 152) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) hM0 s3
  have s1 := at_append_sep (n1 := 16) (n2 := 176) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) hPad s2
  have hSt := at_append_sep (n1 := 24) (n2 := 192) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) hSt0 s1
  have hCtx4 : (cell64 nvCtxAddr nvStAddr ⋆ cell64 (nvCtxAddr + 8#64) 0#64 ⋆
      cell64 (nvCtxAddr + 16#64) 100#64 ⋆ cell64 (nvCtxAddr + 24#64) 100#64)
      ((bytes64 [nvStAddr, 0#64, 100#64, 100#64]).At nvCtxAddr) := by
    have h := array64_bytes nvCtxAddr [nvStAddr, 0#64, 100#64, 100#64] (by simp)
    rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
    have e8 : nvCtxAddr + 8 = nvCtxAddr + 8#64 := rfl
    have e16 : nvCtxAddr + 8#64 + 8 = nvCtxAddr + 16#64 := rfl
    have e24 : nvCtxAddr + 16#64 + 8 = nvCtxAddr + 24#64 := rfl
    rw [e8, e16, e24] at h; fperm h
  have hCtxE := at_append_sep (n1 := 4) (n2 := 4) (Int.toBytes_length 4 _) (Int.toBytes_length 4 _)
    (by decide) (cell32_at (nvCtxAddr + 32#64) 0#32) (cell32_at (nvCtxAddr + 36#64) 0#32)
  have hCtx : lkSfCtxMem nvCtxAddr nvStAddr 0#64 100#64 100#64 0#32 0#32
      (nvCtxBytes.At nvCtxAddr) := by
    have h := at_append_sep (n1 := 32) (n2 := 8) (by simp [bytes64_length])
      (by simp [Int.toBytes_length]) (by decide) hCtx4 hCtxE
    unfold lkSfCtxMem nvCtxBytes; rw [List.append_assoc]; fperm h
  have hEnv : (Eq ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]).At nvEnvAddr) ⋆
      cell64 (nvEnvAddr + 40#64) 0#64 ⋆ Eq ((bytes64 [0#64, 0#64]).At (nvEnvAddr + 48#64)))
      (nvEnvBytes.At nvEnvAddr) := by
    have e1 := at_append_sep (n1 := 8) (n2 := 16) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (cell64_at (nvEnvAddr + 40#64) 0#64)
      (rfl : Eq ((bytes64 [0#64, 0#64]).At (nvEnvAddr + 48#64)) _)
    have e0 := at_append_sep (n1 := 40) (n2 := 24) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide)
      (rfl : Eq ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]).At nvEnvAddr) _) e1
    have hEq : bytes64 [0#64, 0#64, 0#64, 0#64, 0#64] ++
        (bytes64 [0#64] ++ bytes64 [0#64, 0#64]) = nvEnvBytes := by
      simp [nvEnvBytes, bytes64]
    rw [hEq] at e0; fperm e0
  have hLctx : lkLocalCtxMem nvLctxAddr 1#64 0#64 0#64 (nvLctxBytes.At nvLctxAddr) :=
    array64_3_at nvLctxAddr 1#64 0#64 0#64
  have hBufs := at_append_sep (n1 := 48) (n2 := 32)
    (by simp [nvPopMapBufBytes, nvPopMapSlotBytes_len])
    (by simp [nvPopPsetBufBytes, nvPopPsetSlotBytes_len]) (by decide)
    (nvPopMapBuf_at nvMapBufAddr) (nvPopPsetBuf_at nvPsetBufAddr)
  have h5 := at_append_sep (n1 := 24) (n2 := 80) (by simp [nvLctxBytes, bytes64_length])
    (by simp [nvPopMapBufBytes, nvPopPsetBufBytes, nvPopMapSlotBytes_len, nvPopPsetSlotBytes_len])
    (by decide) hLctx hBufs
  have h4 := at_append_sep (n1 := 64) (n2 := 104) (by simp [nvEnvBytes, bytes64_length])
    (by simp [nvLctxBytes, nvPopMapBufBytes, nvPopPsetBufBytes, bytes64_length,
      nvPopMapSlotBytes_len, nvPopPsetSlotBytes_len])
    (by decide) hEnv h5
  have h3 := at_append_sep (n1 := 40) (n2 := 168)
    (by simp [nvCtxBytes, bytes64_length, Int.toBytes_length])
    (by simp [nvEnvBytes, nvLctxBytes, nvPopMapBufBytes, nvPopPsetBufBytes, bytes64_length,
      nvPopMapSlotBytes_len, nvPopPsetSlotBytes_len])
    (by decide) hCtx h4
  have h2 := at_append_sep (n1 := 216) (n2 := 208) (by simp [bytes64_length])
    (by simp [nvCtxBytes, nvEnvBytes, nvLctxBytes, nvPopMapBufBytes, nvPopPsetBufBytes,
      bytes64_length, Int.toBytes_length, nvPopMapSlotBytes_len, nvPopPsetSlotBytes_len])
    (by decide) hSt h3
  unfold SfIndTcCaches7.mem SfIndMapState.mem SfIndPsetState.mem nvPopCaches7
  simp only [show (nvMapBufAddr : BitVec 64) ≠ 0#64 by decide,
    show (nvPsetBufAddr : BitVec 64) ≠ 0#64 by decide, ↓reduceIte, sep_emp]
  dsimp only [nvAllocTailBytes, nvStPopBytes] at h2 ⊢
  simp only [List.append_assoc] at h2 ⊢
  fperm h2

private theorem nvMemAllocPop_sep :
    (LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
     lkSfCtxMem nvCtxAddr nvStAddr 0#64 100#64 100#64 0#32 0#32 ⋆
     cell64 nvStAddr nvRtAddr ⋆ cell64 (nvStAddr + 8#64) 0#64 ⋆
     cell64 (nvStAddr + 16#64) nvEnvAddr ⋆ cell64 (nvStAddr + 208#64) 0#64 ⋆
     cell64 (nvEnvAddr + 40#64) 0#64 ⋆
     nvPopCaches7.mem nvStAddr ⋆ lkLocalCtxMem nvLctxAddr 1#64 0#64 0#64 ⋆
     (Eq ((bytes64 [0#64, 0#64]).At (nvStAddr + 24#64)) ⋆
      Eq ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]).At nvEnvAddr) ⋆
      Eq ((bytes64 [0#64, 0#64]).At (nvEnvAddr + 48#64)))) nvMemAllocPop := by
  have h := at_append_sep (n1 := 1600) (n2 := 424) nvRtBytes_len nvAllocTailBytes_len (by decide)
    nvRt_twoZoneExt_ok nvAllocTail_sep
  unfold nvMemAllocPop; fperm h

public section

/-- **Genuine Mapped `Mem 64` Execution 1 (`nvExec_exprMapClearLoop_populated`)**:
directly executes `sfInd_exprMapClearLoop_populated` on real mapped `nvMemMapPop` (`1,600`-B
`LkTwoZoneExtInv` + populated `s.st = 1#32` `LkExprMapSlot`), clearing every slot to `empty`. -/
theorem nvExec_exprMapClearLoop_populated :
    lkExprMapClearLoop nvRtAddr nvStAddr 0 nvPopMapSlots
      (fun m' =>
        (LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
         lkExprMapSlotsMem nvStAddr 0 [LkExprMapSlot.empty, LkExprMapSlot.empty] ⋆ emp) m')
      nvMemMapPop := by
  have hm := at_append_sep (n1 := 1600) (n2 := 48) nvRtBytes_len
    (by simp [nvPopMapBufBytes, nvPopMapSlotBytes_len]) (by decide)
    nvRt_twoZoneExt_ok (nvPopMapBuf_at nvStAddr)
  refine sfInd_exprMapClearLoop_populated 0 nvPopMapSlots nvPopMap_clearSafe
    (F := emp) (by rw [sep_emp]; exact hm) fun m' hm' => ?_
  have hClr : clearMapSlots nvPopMapSlots = [LkExprMapSlot.empty, LkExprMapSlot.empty] := by
    simp [clearMapSlots, nvPopMapSlots, LkExprMapSlot.empty]
  rwa [hClr] at hm'

/-- **Genuine Mapped `Mem 64` Execution 2 (`nvExec_exprPsetClearLoop_populated`)**:
directly executes `sfInd_exprPsetClearLoop_populated` on real mapped `nvMemPsetPop` (`1,600`-B
`LkTwoZoneExtInv` + populated `s.st = 1#64` `LkExprPsetSlot`), clearing it to `empty`. -/
theorem nvExec_exprPsetClearLoop_populated :
    lkExprPsetClearLoop nvRtAddr nvStAddr 0 nvPopPsetSlots
      (fun m' =>
        (LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
         lkExprPsetSlotsMem nvStAddr 0 [LkExprPsetSlot.empty] ⋆ emp) m')
      nvMemPsetPop := by
  have hm := at_append_sep (n1 := 1600) (n2 := 32) nvRtBytes_len
    (by simp [nvPopPsetBufBytes, nvPopPsetSlotBytes_len]) (by decide)
    nvRt_twoZoneExt_ok (nvPopPsetBuf_at nvStAddr)
  refine sfInd_exprPsetClearLoop_populated 0 nvPopPsetSlots nvPopPset_clearSafe
    (F := emp) (by rw [sep_emp]; exact hm) fun m' hm' => ?_
  have hClr : clearPsetSlots nvPopPsetSlots = [LkExprPsetSlot.empty] := by
    simp [clearPsetSlots, nvPopPsetSlots, LkExprPsetSlot.empty]
  rwa [hClr] at hm'

/-- **Genuine Mapped `Mem 64` Execution 3 (`nvExec_alloc_tc_nonnull_lctx_populated`)**:
directly executes `sfInd_alloc_tc_nonnull_lctx_twoZoneExt` on real mapped `2,024`-B `nvMemAllocPop`
with non-null `ctx`, `st`, `envP`, non-null `lctx = 0x10780#64 ≠ 0#64` (`lh = 1#64`), populated
`SfIndTcCaches7` (`s.st = 1#32` & `1#64`), and version mismatch (`curVer = 0#64 ≠
lkTcEnvVerTag nvEnvAddr 0#64`). -/
theorem nvExec_alloc_tc_nonnull_lctx_populated :
    sfCbAllocTcSpec (nvCtxAddr, nvEnvAddr, nvLctxAddr, 1#32, ()) nvMemAllocPop
      (fun (tc, ()) m' =>
        ∃ cs1 : SfIndTcCaches7,
          (cs1 = nvPopCaches7 ∨ cs1 = nvPopCaches7.cleared) ∧
          (tc = 0#64 ∧
            (LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
              lkSfCtxMem nvCtxAddr nvStAddr 0#64 100#64 100#64 0#32 0#32 ⋆
              cell64 nvStAddr nvRtAddr ⋆ cell64 (nvStAddr + 8#64) 0#64 ⋆
              cell64 (nvStAddr + 16#64) nvEnvAddr ⋆
              cell64 (nvStAddr + 208#64) (lkTcEnvVerTag nvEnvAddr 0#64) ⋆
              cell64 (nvEnvAddr + 40#64) 0#64 ⋆
              cs1.mem nvStAddr ⋆ lkLocalCtxMem nvLctxAddr 1#64 0#64 0#64 ⋆
              (Eq ((bytes64 [0#64, 0#64]).At (nvStAddr + 24#64)) ⋆
               Eq ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]).At nvEnvAddr) ⋆
               Eq ((bytes64 [0#64, 0#64]).At (nvEnvAddr + 48#64)))) m' ∨
           tc ≠ 0#64))
      (fun _ _ _ _ => False) := by
  have hLh : LkLiveObjAt LkHeapMap.empty 1#64 := Or.inr (Or.inl (by decide))
  refine sfInd_alloc_tc_nonnull_lctx_twoZoneExt (by decide) (by decide) (by decide) (by decide)
    nvPopCaches7_wf nvPopCaches7_clearSafe ⟨hLh, hLh⟩ nvMemAllocPop_sep
    fun tc H1 cs1 m' _ hCase hRes => ?_
  have hH1 : H1 = LkHeapMap.empty := by rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  subst hH1
  refine ⟨cs1, by rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact Or.inl rfl; exact Or.inr rfl, ?_⟩
  rcases hRes with ⟨rfl, hm'⟩ | ⟨_, hne, _⟩
  · exact Or.inl ⟨rfl, hm'⟩
  · exact Or.inr hne

/-- **Genuine Mapped `Mem 64` Execution 4 (`nvExec_sfIndCbClosedEnv_all6_and_whnf`)**:
directly instantiates BOTH `sfIndCbClosedEnv_has_all6_ind_callbacks` (ALL `6/6` compiled
`lk_sf_ind_*` `.Has` contracts in `730`-fn `sfIndCbClosedEnv`, `0` mocks!) AND
`sfIndCbClosedEnv_sound` on real compiled `lk_sf_ind_whnf.body` over `nvMemAllocPop` (non-null
`ctx`, `st`, `envP`, non-null `lctx ≠ 0`, populated caches, version mismatch): clears the populated
caches, updates `st->env_ver`, writes `15#32` (`LK_ERR_OOM`) to `ctx->last_err`, and returns
`0#64`. -/
theorem nvExec_sfIndCbClosedEnv_all6_and_whnf :
    let Γ := sfIndCbClosedEnv nvExRo (nvExBotPsi nvExRo)
    let Γalg := UnivTcCicEnvWpCompiled.envOr (sfAlgAllCompiledEnv (nvExBotPsi nvExRo))
      sfMasterBotRemEnv
    (Γ.Has "lk_sf_ind_whnf"
      (lkSfIndUnarySpec sfCbAllocTcSpec
        (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_whnf" [i64, i64] [i64])
        sfCbFreeTcSpec) ∧
     Γ.Has "lk_sf_ind_infer"
      (lkSfIndUnarySpec sfCbAllocTcSpec
        (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_infer" [i64, i64] [i64])
        sfCbFreeTcSpec) ∧
     Γ.Has "lk_sf_ind_check"
      (lkSfIndCheckSpec sfCbAllocTcSpec
        (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_check" [i64, i64, i64] [i64])
        sfCbFreeTcSpec) ∧
     Γ.Has "lk_sf_ind_ensure_sort"
      (lkSfIndEnsureSortSpec sfCbAllocTcSpec
        (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_ensure_sort" [i64, i64, i64] [i64])
        sfCbFreeTcSpec) ∧
     Γ.Has "lk_sf_ind_ensure_type"
      (lkSfIndUnarySpec sfCbAllocTcSpec
        (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_ensure_type" [i64, i64] [i64])
        sfCbFreeTcSpec) ∧
     Γ.Has "lk_sf_ind_is_def_eq"
      (lkSfIndIsDefEqSpec sfCbAllocTcSpec
        (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_is_def_eq" [i64, i64, i64] [i32])
        sfCbFreeTcSpec)) ∧
    ∃ f ∈ sfIndCbFullMod.fns, f.name = "lk_sf_ind_whnf" ∧
      ∃ (has : f.as = [i64, i64, i64, i32, i64]) (hrs : f.rs = [i64]),
        Func.wpRoInd nvExRo Γ (nvExBotPsi nvExRo) f.body
          (has ▸ (nvCtxAddr, nvEnvAddr, nvLctxAddr, 1#32, 1#64, ())) nvMemAllocPop
          (fun r m' =>
            (hrs ▸ r).1 = 0#64 ∧
            (LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
              lkSfCtxMem nvCtxAddr nvStAddr 0#64 100#64 100#64 15#32 0#32 ⋆
              cell64 nvStAddr nvRtAddr ⋆ cell64 (nvStAddr + 8#64) 0#64 ⋆
              cell64 (nvStAddr + 16#64) nvEnvAddr ⋆
              cell64 (nvStAddr + 208#64) (lkTcEnvVerTag nvEnvAddr 0#64) ⋆
              cell64 (nvEnvAddr + 40#64) 0#64 ⋆
              nvPopCaches7.cleared.mem nvStAddr ⋆ lkLocalCtxMem nvLctxAddr 1#64 0#64 0#64 ⋆
              (Eq ((bytes64 [0#64, 0#64]).At (nvStAddr + 24#64)) ⋆
               Eq ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]).At nvEnvAddr) ⋆
               Eq ((bytes64 [0#64, 0#64]).At (nvEnvAddr + 48#64)))) m')
          (fun _ _ _ _ => False) := by
  have hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (nvExBotPsi nvExRo p as bs) :=
    fun _ _ _ _ _ _ _ _ _ h _ => False.elim h
  have hAll6 := sfIndCbClosedEnv_has_all6_ind_callbacks nvExRo (nvExBotPsi nvExRo) hΨM
  refine ⟨hAll6, ?_⟩
  let FrTail : Mem 64 → Prop :=
    Eq ((bytes64 [0#64, 0#64]).At (nvStAddr + 24#64)) ⋆
    Eq ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]).At nvEnvAddr) ⋆
    Eq ((bytes64 [0#64, 0#64]).At (nvEnvAddr + 48#64))
  let Qend : Post [i64] := fun (r, ()) m' =>
    r = 0#64 ∧
    (LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
      lkSfCtxMem nvCtxAddr nvStAddr 0#64 100#64 100#64 15#32 0#32 ⋆
      cell64 nvStAddr nvRtAddr ⋆ cell64 (nvStAddr + 8#64) 0#64 ⋆
      cell64 (nvStAddr + 16#64) nvEnvAddr ⋆
      cell64 (nvStAddr + 208#64) (lkTcEnvVerTag nvEnvAddr 0#64) ⋆
      cell64 (nvEnvAddr + 40#64) 0#64 ⋆
      nvPopCaches7.cleared.mem nvStAddr ⋆ lkLocalCtxMem nvLctxAddr 1#64 0#64 0#64 ⋆ FrTail) m'
  have hCall : sfIndCbClosedEnv nvExRo (nvExBotPsi nvExRo) "lk_sf_ind_whnf"
      [i64, i64, i64, i32, i64] [i64] (nvCtxAddr, nvEnvAddr, nvLctxAddr, 1#32, 1#64, ())
      nvMemAllocPop Qend (fun _ _ _ _ => False) := by
    refine hAll6.1 (nvCtxAddr, nvEnvAddr, nvLctxAddr, 1#32, 1#64, ()) nvMemAllocPop Qend
      (fun _ _ _ _ => False) ?_
    have hm0 : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
        lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                               liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
        lkSfCtxMem nvCtxAddr nvStAddr 0#64 100#64 100#64 0#32 0#32 ⋆
        cell64 nvStAddr nvRtAddr ⋆ cell64 (nvStAddr + 8#64) 0#64 ⋆
        cell64 (nvStAddr + 16#64) nvEnvAddr ⋆ cell64 (nvStAddr + 208#64) 0#64 ⋆
        cell64 (nvEnvAddr + 40#64) 0#64 ⋆
        nvPopCaches7.mem nvStAddr ⋆ lkLocalCtxMem nvLctxAddr 1#64 0#64 0#64 ⋆ FrTail)
        nvMemAllocPop := by
      have h := at_append_sep (n1 := 1600) (n2 := 424) nvRtBytes_len nvAllocTailBytes_len
        (by decide) nvRt_mheap_ok nvAllocTail_sep
      unfold nvMemAllocPop; fperm h
    dsimp only [lkSfIndUnarySpec, sfCbAllocTcSpec, SingleFile.Wp.lkSfAllocTcSpec,
      TypeChecker.EngineWpState.lkCps, Env.QuotProofs.lkCps]
    rw [ite_eq_right (by decide : nvCtxAddr ≠ 0#64)]
    refine ⟨nvStAddr, _, by unfold lkSfCtxMem at hm0; fperm hm0, ?_⟩
    rw [ite_eq_right (by decide : nvStAddr ≠ 0#64)]
    dsimp only [SingleFile.Wp.lkSfSyncCtxEnvSpec, Env.QuotProofs.lkCps]
    refine ⟨nvEnvAddr, 0#64, 0#64, _,
      by rw [ite_eq_right (by decide : nvEnvAddr ≠ 0#64)]; fperm hm0, ?_⟩
    rw [ite_eq_right (by decide : ¬(nvEnvAddr ≠ nvEnvAddr))]
    have hVerNe : (0#64 : BitVec 64) ≠ SingleFile.Wp.lkSfMixEnvVer nvEnvAddr 0#64 := by decide
    rw [ite_eq_left hVerNe]
    -- Clear all 7 caches using tagged-scalar `lkDecCoreSpec` (preserving `MultiHeapInv []`!).
    have hClearMap0 : ∀ {F : Mem 64 → Prop} {m0 : Mem 64} {k : Post []},
        (nvPopCaches7.m0.mem (nvStAddr + 40#64) ⋆ F) m0 →
        (∀ m1, (nvPopCaches7.m0.cleared.mem (nvStAddr + 40#64) ⋆ F) m1 → k () m1) →
        TypeChecker.EngineWpState.lkExprMapClearSpec (nvRtAddr, nvStAddr + 40#64, ()) m0 k
          (fun _ _ _ _ => False) := by
      intro F m0 k hm hk
      unfold SfIndMapState.mem nvPopCaches7 at hm
      simp only [show (nvMapBufAddr : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at hm
      dsimp only [TypeChecker.EngineWpState.lkExprMapClearSpec, Env.QuotProofs.lkCps]
      refine ⟨nvMapBufAddr, 2#64, 1#64, _, by fperm hm, ?_⟩
      rw [ite_eq_right (by decide : nvMapBufAddr ≠ 0#64)]
      refine ⟨nvPopMapSlots, rfl, by decide, ?_⟩
      dsimp only [lkExprMapClearLoop, nvPopMapSlots, lkExprMapSlotsMem] at hm ⊢
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, BitVec.add_zero, sep_emp, ↓reduceIte]
        at hm ⊢
      refine ⟨⟨_, by fperm hm⟩, decCore_scalar (by decide) ⟨⟨_, by fperm hm⟩,
        decCore_scalar (by decide) ⟨_, by fperm hm, fun m1 hm1 => ?_⟩⟩⟩
      have hEmpSt : LkExprMapSlot.empty.st = 0#32 := rfl
      rw [hEmpSt, ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 1#32)]
      refine ⟨⟨_, by fperm hm1⟩, ⟨1#64, _, by unfold lkExprMapMem at hm1; fperm hm1,
        fun m2 hm2 => hk m2 ?_⟩⟩
      unfold SfIndMapState.mem SfIndMapState.cleared nvPopCaches7
      simp only [show (nvMapBufAddr : BitVec 64) ≠ 0#64 by decide, ↓reduceIte,
        clearMapSlots, nvPopMapSlots, LkExprMapSlot.empty, lkExprMapSlotsMem, lkExprMapMem,
        Nat.zero_mul, Nat.zero_add, Nat.one_mul, BitVec.add_zero, sep_emp]
      fperm hm2
    have hClearEmpM : ∀ (off : BitVec 64) {F : Mem 64 → Prop} {m0 : Mem 64} {k : Post []},
        (lkExprMapMem (nvStAddr + off) 0#64 0#64 0#64 ⋆ F) m0 →
        (∀ m1, (lkExprMapMem (nvStAddr + off) 0#64 0#64 0#64 ⋆ F) m1 → k () m1) →
        TypeChecker.EngineWpState.lkExprMapClearSpec (nvRtAddr, nvStAddr + off, ()) m0 k
          (fun _ _ _ _ => False) := by
      intro off F m0 k hm hk
      dsimp only [TypeChecker.EngineWpState.lkExprMapClearSpec]
      refine ⟨0#64, 0#64, 0#64, F, hm, ?_⟩
      rw [ite_eq_left rfl]; exact hk
    have hClearP0 : ∀ {F : Mem 64 → Prop} {m0 : Mem 64} {k : Post []},
        (nvPopCaches7.p0.mem (nvStAddr + 160#64) ⋆ F) m0 →
        (∀ m1, (nvPopCaches7.p0.cleared.mem (nvStAddr + 160#64) ⋆ F) m1 → k () m1) →
        TypeChecker.EngineWpState.lkExprPsetClearSpec (nvRtAddr, nvStAddr + 160#64, ()) m0 k
          (fun _ _ _ _ => False) := by
      intro F m0 k hm hk
      unfold SfIndPsetState.mem nvPopCaches7 at hm
      simp only [show (nvPsetBufAddr : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at hm
      dsimp only [TypeChecker.EngineWpState.lkExprPsetClearSpec, Env.QuotProofs.lkCps]
      refine ⟨nvPsetBufAddr, 1#64, 1#64, _, by fperm hm, ?_⟩
      rw [ite_eq_right (by decide : nvPsetBufAddr ≠ 0#64)]
      refine ⟨nvPopPsetSlots, rfl, by decide, ?_⟩
      dsimp only [lkExprPsetClearLoop, nvPopPsetSlots, lkExprPsetSlotsMem] at hm ⊢
      simp only [Nat.zero_mul, BitVec.add_zero, sep_emp, ↓reduceIte] at hm ⊢
      refine ⟨⟨_, by fperm hm⟩, decCore_scalar (by decide) ⟨⟨_, by fperm hm⟩,
        decCore_scalar (by decide) ⟨_, by fperm hm, fun m1 hm1 => ?_⟩⟩⟩
      refine ⟨1#64, _, by unfold lkExprPsetMem at hm1; fperm hm1, fun m2 hm2 => hk m2 ?_⟩
      unfold SfIndPsetState.mem SfIndPsetState.cleared nvPopCaches7
      simp only [show (nvPsetBufAddr : BitVec 64) ≠ 0#64 by decide, ↓reduceIte,
        clearPsetSlots, nvPopPsetSlots, LkExprPsetSlot.empty, lkExprPsetSlotsMem, lkExprPsetMem,
        Nat.zero_mul, BitVec.add_zero, sep_emp]
      fperm hm2
    have hClearEmpP : ∀ (off : BitVec 64) {F : Mem 64 → Prop} {m0 : Mem 64} {k : Post []},
        (lkExprPsetMem (nvStAddr + off) 0#64 0#64 0#64 ⋆ F) m0 →
        (∀ m1, (lkExprPsetMem (nvStAddr + off) 0#64 0#64 0#64 ⋆ F) m1 → k () m1) →
        TypeChecker.EngineWpState.lkExprPsetClearSpec (nvRtAddr, nvStAddr + off, ()) m0 k
          (fun _ _ _ _ => False) := by
      intro off F m0 k hm hk
      refine ⟨0#64, 0#64, 0#64, F, hm, ?_⟩
      rw [ite_eq_left rfl]; exact hk
    dsimp only [TypeChecker.EngineWpState.lkTcStateClearCachesSpec, TypeChecker.EngineWpState.lkCps]
    refine ⟨nvRtAddr, _, by fperm hm0, ?_⟩
    unfold SfIndTcCaches7.mem at hm0
    refine hClearMap0 (by fperm hm0) fun m1 hm1 => ?_
    unfold SfIndMapState.mem nvPopCaches7 at hm1
    simp only [↓reduceIte, sep_emp] at hm1
    refine hClearEmpM 64#64 (by fperm hm1) fun m2 hm2 => ?_
    refine hClearEmpM 88#64 (by fperm hm2) fun m3 hm3 => ?_
    refine hClearEmpM 112#64 (by fperm hm3) fun m4 hm4 => ?_
    refine hClearEmpM 136#64 (by fperm hm4) fun m5 hm5 => ?_
    refine hClearP0 (by fperm hm5) fun m6 hm6 => ?_
    unfold SfIndPsetState.mem nvPopCaches7 at hm6
    simp only [↓reduceIte, sep_emp] at hm6
    refine hClearEmpP 184#64 (by fperm hm6) fun m7 hm7 => ?_
    refine ⟨0#64, _, by fperm hm7, fun m8 hm8 => ?_⟩
    refine ⟨nvRtAddr, _, by fperm hm8, ?_⟩
    refine c0MheapMalloc_emptyRegs_oom (by fperm hm8) fun m9 hm9 => ?_
    rw [ite_eq_left rfl, ite_eq_right (by decide : nvCtxAddr ≠ 0#64)]
    refine ⟨0#32, _, by unfold lkSfCtxMem at hm9; fperm hm9, fun m10 hm10 => ?_⟩
    have hMixEq : SingleFile.Wp.lkSfMixEnvVer nvEnvAddr 0#64 = lkTcEnvVerTag nvEnvAddr 0#64 := rfl
    rw [hMixEq] at hm10
    have h2z : (LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
        (lkSfCtxMem nvCtxAddr nvStAddr 0#64 100#64 100#64 15#32 0#32 ⋆
         cell64 nvStAddr nvRtAddr ⋆ cell64 (nvStAddr + 8#64) 0#64 ⋆
         cell64 (nvStAddr + 16#64) nvEnvAddr ⋆
         cell64 (nvStAddr + 208#64) (lkTcEnvVerTag nvEnvAddr 0#64) ⋆
         cell64 (nvEnvAddr + 40#64) 0#64 ⋆
         nvPopCaches7.cleared.mem nvStAddr ⋆ lkLocalCtxMem nvLctxAddr 1#64 0#64 0#64 ⋆ FrTail))
        m10 := by
      have hm10' : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
          lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                                 liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
          (lkSfCtxMem nvCtxAddr nvStAddr 0#64 100#64 100#64 15#32 0#32 ⋆
           cell64 nvStAddr nvRtAddr ⋆ cell64 (nvStAddr + 8#64) 0#64 ⋆
           cell64 (nvStAddr + 16#64) nvEnvAddr ⋆
           cell64 (nvStAddr + 208#64) (lkTcEnvVerTag nvEnvAddr 0#64) ⋆
           cell64 (nvEnvAddr + 40#64) 0#64 ⋆
           nvPopCaches7.cleared.mem nvStAddr ⋆ lkLocalCtxMem nvLctxAddr 1#64 0#64 0#64 ⋆ FrTail))
          m10 := by
        unfold SfIndTcCaches7.mem SfIndTcCaches7.cleared SfIndMapState.mem SfIndMapState.cleared
          SfIndPsetState.mem SfIndPsetState.cleared nvPopCaches7 lkSfCtxMem
        simp only [↓reduceIte, sep_emp]
        fperm hm10
      exact lkTwoZoneInv_to_extEmpty (lkRtInit_to_twoZone hm10')
    exact ⟨rfl, by fperm h2z⟩
  exact sfIndCbClosedEnv_sound nvExRo (nvExBotPsi nvExRo) hΨM "lk_sf_ind_whnf"
    [i64, i64, i64, i32, i64] [i64] (nvCtxAddr, nvEnvAddr, nvLctxAddr, 1#32, 1#64, ())
    nvMemAllocPop Qend (fun _ _ _ _ => False) hCall

/-! ## 2. Concrete Non-Vacuous `SfIndCore6CbSound` & `sfInd_6cb_tcOps_sound` (`[P0-1]`) -/

/-- Concrete `6`-callback addresses & expression pointers for `[P0-1]` non-vacuous
`SfIndCore6CbSound` + `sfInd_6cb_tcOps_sound` certification. -/
@[expose] def nv6St   : BitVec 64 := 0x5000#64
@[expose] def nv6Ops  : BitVec 64 := 0x5200#64
@[expose] def nv6Ctx  : BitVec 64 := 0x4000#64
@[expose] def nv6Env  : BitVec 64 := 0x4100#64
@[expose] def nv6E0   : BitVec 64 := 0x6000#64
@[expose] def nv6Ty0  : BitVec 64 := 0x6010#64
@[expose] def nv6PW   : BitVec 64 := 0x7000#64
@[expose] def nv6PI   : BitVec 64 := 0x7010#64
@[expose] def nv6PC   : BitVec 64 := 0x7020#64
@[expose] def nv6PS   : BitVec 64 := 0x7030#64
@[expose] def nv6PT   : BitVec 64 := 0x7040#64
@[expose] def nv6PD   : BitVec 64 := 0x7050#64

/-- Concrete mapped `Mem 64` for `[P0-1]`: maps `st + 16, st + 24, st + 92` and the `56`-B
`LkIndTcOps` table (`pW, pI, pC, pS, pT, pD, tcCtx`) at `nv6Ops`. -/
@[expose] def nvMem6Cb : Mem 64 :=
  ((bytes64 [nv6Env, nv6Ops] ++ List.replicate 60 0 ++ Int.toBytes 4 (1#32 : BitVec 32).toInt).At
      (nv6St + 16#64)) ∪
  ((bytes64 [nv6PW, nv6PI, nv6PC, nv6PS, nv6PT, nv6PD, nv6Ctx]).At nv6Ops)

/-- Concrete non-vacuous `LkHeapDen` realizing `Prop` (`nv6E0`) and `Type 0` (`nv6Ty0`) under empty
env `{}` and non-null `&m_s.lctx = 0x5030#64 ≠ 0#64`. -/
@[expose] def nv6CbDen : LkHeapDen where
  denEnv := fun m p le => p = nv6Env ∧ le = {} ∧ m = nvMem6Cb
  denLctx := fun m p Δ => p = nv6St + 48#64 ∧ Δ = ⟨[]⟩ ∧ m = nvMem6Cb
  denLps := fun m p lps => p = 1#64 ∧ lps = [] ∧ m = nvMem6Cb
  denName := fun _ _ _ => True
  denExpr := fun m p e => m = nvMem6Cb ∧ ((p = nv6E0 ∧ e = .sort .zero) ∨
    (p = nv6Ty0 ∧ e = .sort (.succ .zero)))
  denVExpr := fun m p e => m = nvMem6Cb ∧ ((p = nv6E0 ∧ e = .sort .zero) ∨
    (p = nv6Ty0 ∧ e = .sort (.succ .zero)))

/-- Concrete non-vacuous `StateInv` for `SfIndCore6CbSound`. -/
@[expose] def nv6CbStateInv :
    VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      Spec.VEnv → LkEnv → List LkName → (Nat → Nat) → BitVec 64 → VLCtx → Mem 64 → Prop :=
  fun budSub bud _ env lkenv lps _ lcPtr Δ m =>
    budSub = VBudget.empty ∧ bud = VBudget.empty ∧ env = Spec.VEnv.empty ∧ lkenv = {} ∧
    lps = [] ∧ lcPtr = nv6St + 48#64 ∧ Δ = ⟨[]⟩ ∧ m = nvMem6Cb

/-- Concrete non-vacuous `CodeSpecEnv` where ALL `6/6` `LkIndTcOps` callbacks execute on `nvMem6Cb`
and return non-null expression pointers (`nv6E0`, `nv6Ty0`) / `1#32`! -/
@[expose] def nv6CbPsi : CodeSpecEnv :=
  fun p as bs xs m Q _ =>
    if h1 : p = nv6PW ∧ as = [i64, i64, i64, i32, i64] ∧ bs = [i64] then
      let xs' : Tup Val [i64, i64, i64, i32, i64] := h1.2.1 ▸ xs
      xs'.1 = nv6Ctx ∧ xs'.2.1 = nv6Env ∧ xs'.2.2.1 = nv6St + 48#64 ∧
      xs'.2.2.2.2.1 = nv6E0 ∧ m = nvMem6Cb ∧ Q (h1.2.2 ▸ (nv6E0, ())) nvMem6Cb
    else if h2 : p = nv6PI ∧ as = [i64, i64, i64, i32, i64] ∧ bs = [i64] then
      let xs' : Tup Val [i64, i64, i64, i32, i64] := h2.2.1 ▸ xs
      xs'.1 = nv6Ctx ∧ xs'.2.1 = nv6Env ∧ xs'.2.2.1 = nv6St + 48#64 ∧
      xs'.2.2.2.2.1 = nv6E0 ∧ m = nvMem6Cb ∧ Q (h2.2.2 ▸ (nv6Ty0, ())) nvMem6Cb
    else if h3 : p = nv6PC ∧ as = [i64, i64, i64, i32, i64, i64] ∧ bs = [i64] then
      let xs' : Tup Val [i64, i64, i64, i32, i64, i64] := h3.2.1 ▸ xs
      xs'.1 = nv6Ctx ∧ xs'.2.1 = nv6Env ∧ xs'.2.2.1 = nv6St + 48#64 ∧
      xs'.2.2.2.2.1 = nv6E0 ∧ xs'.2.2.2.2.2.1 = 1#64 ∧ m = nvMem6Cb ∧
      Q (h3.2.2 ▸ (nv6Ty0, ())) nvMem6Cb
    else if h4 : p = nv6PS ∧ as = [i64, i64, i64, i32, i64] ∧ bs = [i64] then
      let xs' : Tup Val [i64, i64, i64, i32, i64] := h4.2.1 ▸ xs
      xs'.1 = nv6Ctx ∧ xs'.2.1 = nv6Env ∧ xs'.2.2.1 = nv6St + 48#64 ∧
      xs'.2.2.2.2.1 = nv6E0 ∧ m = nvMem6Cb ∧ Q (h4.2.2 ▸ (nv6E0, ())) nvMem6Cb
    else if h5 : p = nv6PT ∧ as = [i64, i64, i64, i32, i64] ∧ bs = [i64] then
      let xs' : Tup Val [i64, i64, i64, i32, i64] := h5.2.1 ▸ xs
      xs'.1 = nv6Ctx ∧ xs'.2.1 = nv6Env ∧ xs'.2.2.1 = nv6St + 48#64 ∧
      xs'.2.2.2.2.1 = nv6E0 ∧ m = nvMem6Cb ∧ Q (h5.2.2 ▸ (nv6Ty0, ())) nvMem6Cb
    else if h6 : p = nv6PD ∧ as = [i64, i64, i64, i32, i64, i64] ∧ bs = [i32] then
      let xs' : Tup Val [i64, i64, i64, i32, i64, i64] := h6.2.1 ▸ xs
      xs'.1 = nv6Ctx ∧ xs'.2.1 = nv6Env ∧ xs'.2.2.1 = nv6St + 48#64 ∧
      xs'.2.2.2.2.1 = nv6E0 ∧ xs'.2.2.2.2.2.1 = nv6E0 ∧ m = nvMem6Cb ∧
      Q (h6.2.2 ▸ (1#32, ())) nvMem6Cb
    else False

end

private theorem nvMem6Cb_sep :
    (cell64 (nv6St + 16#64) nv6Env ⋆ cell64 (nv6St + 24#64) nv6Ops ⋆
     cell (t := i32) (nv6St + 92#64) 1#32 ⋆
     cell64 (nv6Ops + 0#64) nv6PW ⋆ cell64 (nv6Ops + 8#64) nv6PI ⋆
     cell64 (nv6Ops + 16#64) nv6PC ⋆ cell64 (nv6Ops + 24#64) nv6PS ⋆
     cell64 (nv6Ops + 32#64) nv6PT ⋆ cell64 (nv6Ops + 40#64) nv6PD ⋆
     cell64 (nv6Ops + 48#64) nv6Ctx ⋆
     Eq ((List.replicate 60 (0 : UInt8)).At (nv6St + 32#64))) nvMem6Cb := by
  have hSt0 := array64_2_at (nv6St + 16#64) nv6Env nv6Ops
  have hStP : Eq ((List.replicate 60 (0 : UInt8)).At (nv6St + 32#64))
      ((List.replicate 60 (0 : UInt8)).At (nv6St + 32#64)) := rfl
  have hSt1 := at_append_sep (n1 := 60) (n2 := 4) List.length_replicate (Int.toBytes_length 4 _)
    (by decide) hStP (cell32_at (nv6St + 92#64) 1#32)
  have hSt := at_append_sep (n1 := 16) (n2 := 64) (by simp [bytes64_length])
    (by simp [Int.toBytes_length]) (by decide) hSt0 hSt1
  have hOps6 := array64_6_at nv6Ops nv6PW nv6PI nv6PC nv6PS nv6PT nv6PD
  have hOps := at_append_sep (n1 := 48) (n2 := 8) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) hOps6 (cell64_at (nv6Ops + 48#64) nv6Ctx)
  have hOpsEq : bytes64 [nv6PW, nv6PI, nv6PC, nv6PS, nv6PT, nv6PD] ++ bytes64 [nv6Ctx] =
      bytes64 [nv6PW, nv6PI, nv6PC, nv6PS, nv6PT, nv6PD, nv6Ctx] := by simp [bytes64]
  rw [hOpsEq] at hOps
  have hDisj : ∀ a,
      a ∈ ((bytes64 [nv6Env, nv6Ops] ++ List.replicate 60 0 ++
        Int.toBytes 4 (1#32 : BitVec 32).toInt).At (nv6St + 16#64)) →
      a ∉ ((bytes64 [nv6PW, nv6PI, nv6PC, nv6PS, nv6PT, nv6PD, nv6Ctx]).At nv6Ops) := by
    intro a h1 h2
    obtain ⟨i1, hi1, he1⟩ := (mem_At_iff _ _ _).mp h1
    obtain ⟨i2, hi2, he2⟩ := (mem_At_iff _ _ _).mp h2
    have l1 : (bytes64 [nv6Env, nv6Ops] ++ List.replicate 60 0 ++
        Int.toBytes 4 (1#32 : BitVec 32).toInt).length = 80 := by
      simp [bytes64_length, Int.toBytes_length]
    have l2 : (bytes64 [nv6PW, nv6PI, nv6PC, nv6PS, nv6PT, nv6PD, nv6Ctx]).length = 56 := by
      simp [bytes64_length]
    rw [l1] at hi1; rw [l2] at hi2
    have hEq := he1.symm.trans he2
    have hNat := congrArg BitVec.toNat hEq
    simp only [nv6St, nv6Ops, BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
    omega
  have hU : ((cell64 (nv6St + 16#64) nv6Env ⋆ cell64 (nv6St + 24#64) nv6Ops ⋆
      (Eq ((List.replicate 60 (0 : UInt8)).At (nv6St + 32#64)) ⋆
       cell (t := i32) (nv6St + 92#64) 1#32)) ⋆
      ((cell64 nv6Ops nv6PW ⋆ cell64 (nv6Ops + 8#64) nv6PI ⋆ cell64 (nv6Ops + 16#64) nv6PC ⋆
        cell64 (nv6Ops + 24#64) nv6PS ⋆ cell64 (nv6Ops + 32#64) nv6PT ⋆
        cell64 (nv6Ops + 40#64) nv6PD) ⋆ cell64 (nv6Ops + 48#64) nv6Ctx)) nvMem6Cb := by
    refine sep_iff.mpr ⟨_, _, Std.ExtHashMap.union_eq, inter_empty_of_disj hDisj, ?_, hOps⟩
    rw [List.append_assoc]
    have e24 : nv6St + 16#64 + 8#64 = nv6St + 24#64 := rfl
    rw [e24] at hSt; fperm hSt
  have e0 : nv6Ops + 0#64 = nv6Ops := rfl
  rw [e0]; fperm hU

private theorem trExprS_sort0_eq {env : Spec.VEnv} {lkenv : LkEnv} {e' : VExpr}
    (h : TrExprS env lkenv [] ⟨[]⟩ (.sort .zero) e') : e' = .sort .zero := by
  cases h with
  | sort hl => simp [lkLevelToVLevel] at hl; subst hl; rfl

private theorem nv6CbSound_inst :
    SfIndCore6CbSound InBound7 nv6CbPsi nv6CbDen nv6Ctx
      nv6PW nv6PI nv6PC nv6PS nv6PT nv6PD nv6Env nv6CbStateInv := by
  refine ⟨inBoundWf_le7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `codeSpec_mono`
    intro p as bs xs m Q1 Q2 h hQ
    dsimp only [nv6CbPsi] at h ⊢
    by_cases h1 : p = nv6PW ∧ as = [i64, i64, i64, i32, i64] ∧ bs = [i64]
    · rw [dite_eq_left h1] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hQ _ _ h.2.2.2.2.2⟩
    rw [dite_eq_right h1] at h ⊢
    by_cases h2 : p = nv6PI ∧ as = [i64, i64, i64, i32, i64] ∧ bs = [i64]
    · rw [dite_eq_left h2] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hQ _ _ h.2.2.2.2.2⟩
    rw [dite_eq_right h2] at h ⊢
    by_cases h3 : p = nv6PC ∧ as = [i64, i64, i64, i32, i64, i64] ∧ bs = [i64]
    · rw [dite_eq_left h3] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hQ _ _ h.2.2.2.2.2.2⟩
    rw [dite_eq_right h3] at h ⊢
    by_cases h4 : p = nv6PS ∧ as = [i64, i64, i64, i32, i64] ∧ bs = [i64]
    · rw [dite_eq_left h4] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hQ _ _ h.2.2.2.2.2⟩
    rw [dite_eq_right h4] at h ⊢
    by_cases h5 : p = nv6PT ∧ as = [i64, i64, i64, i32, i64] ∧ bs = [i64]
    · rw [dite_eq_left h5] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hQ _ _ h.2.2.2.2.2⟩
    rw [dite_eq_right h5] at h ⊢
    by_cases h6 : p = nv6PD ∧ as = [i64, i64, i64, i32, i64, i64] ∧ bs = [i32]
    · rw [dite_eq_left h6] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hQ _ _ h.2.2.2.2.2.2⟩
    rw [dite_eq_right h6] at h ⊢; exact False.elim h
  · -- `whnf_sound`
    intro budSub bud oc env lkenv lps v Δ lctxPtr ePtr safety eE e' T w m Q
      _ hSt _ _ hEnv _ hExpr _ hTr hTy _ _ hCall
    dsimp only [nv6CbPsi] at hCall ⊢
    rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hCall ⊢
    obtain ⟨h1, h2, h3, h4, hmEq, hq⟩ := hCall
    subst hmEq
    rcases hSt with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
    refine ⟨h1, h2, h3, h4, rfl, hq, fun _ =>
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hEnv, eE, e',
       by rwa [h4] at hExpr, hTr, hTy⟩⟩
  · -- `infer_sound`
    intro budSub bud oc env lkenv lps v Δ lctxPtr ePtr safety eE e' m Q
      _ hSt _ _ hEnv _ hExpr _ hTr _ hCall
    dsimp only [nv6CbPsi] at hCall ⊢
    rw [dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩] at hCall ⊢
    obtain ⟨h1, h2, h3, h4, hmEq, hq⟩ := hCall
    subst hmEq
    rcases hSt with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
    have hE0 : eE = .sort .zero := by
      rcases hExpr.2 with ⟨_, rfl⟩ | ⟨hEq, _⟩
      · rfl
      · exact absurd (h4.symm.trans hEq) (by decide)
    subst hE0
    have he' : e' = .sort .zero := trExprS_sort0_eq hTr
    subst he'
    refine ⟨h1, h2, h3, h4, rfl, hq, fun _ =>
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hEnv,
       .sort (.succ .zero), .sort (.succ .zero), .succ (.succ .zero),
       ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, .sort (by simp [lkLevelToVLevel]),
       .sortDF trivial trivial (VLevel.equiv_refl _) (by simp [InBound7, VLevel.eval]),
       by simp [InBound7, VLevel.eval],
       .sortDF trivial trivial (VLevel.equiv_refl _) (by simp [InBound7, VLevel.eval])⟩⟩
  · -- `check_sound`
    intro budSub bud oc env lkenv lps v Δ lctxPtr ePtr lpsPtr safety eE m Q
      _ hSt _ _ hEnv _ _ hExpr _ _ _ hCall
    dsimp only [nv6CbPsi] at hCall ⊢
    rw [dite_eq_right (by decide), dite_eq_right (by decide),
      dite_eq_left ⟨rfl, rfl, rfl⟩] at hCall ⊢
    obtain ⟨h1, h2, h3, h4, h5, hmEq, hq⟩ := hCall
    subst hmEq
    rcases hSt with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
    have hE0 : eE = .sort .zero := by
      rcases hExpr.2 with ⟨_, rfl⟩ | ⟨hEq, _⟩
      · rfl
      · exact absurd (h4.symm.trans hEq) (by decide)
    subst hE0
    refine ⟨h1, h2, h3, h4, h5, rfl, hq, fun _ =>
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hEnv,
       .sort .zero, .sort (.succ .zero), .sort (.succ .zero), .succ (.succ .zero),
       .sort (by simp [lkLevelToVLevel]),
       ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, .sort (by simp [lkLevelToVLevel]),
       ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
       .sortDF trivial trivial (VLevel.equiv_refl _) (by simp [InBound7, VLevel.eval]),
       by simp [InBound7, VLevel.eval],
       .sortDF trivial trivial (VLevel.equiv_refl _) (by simp [InBound7, VLevel.eval])⟩⟩
  · -- `ensure_sort_sound`
    intro budSub bud oc env lkenv lps v Δ lctxPtr ePtr safety eE e' w m Q
      _ hSt _ _ hEnv _ hExpr _ hTr _ hTy hCall
    dsimp only [nv6CbPsi] at hCall ⊢
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
      dite_eq_left ⟨rfl, rfl, rfl⟩] at hCall ⊢
    obtain ⟨h1, h2, h3, h4, hmEq, hq⟩ := hCall
    subst hmEq
    rcases hSt with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
    have hE0 : eE = .sort .zero := by
      rcases hExpr.2 with ⟨_, rfl⟩ | ⟨hEq, _⟩
      · rfl
      · exact absurd (h4.symm.trans hEq) (by decide)
    subst hE0
    have he' : e' = .sort .zero := trExprS_sort0_eq hTr
    subst he'
    refine ⟨h1, h2, h3, h4, rfl, hq, fun _ =>
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hEnv, .zero, .zero,
       ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, by simp [lkLevelToVLevel], trivial,
       by simp [InBound7, VLevel.eval], hTy⟩⟩
  · -- `ensure_type_sound`
    intro budSub bud oc env lkenv lps v Δ lctxPtr ePtr safety eE e' m Q
      _ hSt _ _ hEnv _ hExpr _ hTr _ hCall
    dsimp only [nv6CbPsi] at hCall ⊢
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
      dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩] at hCall ⊢
    obtain ⟨h1, h2, h3, h4, hmEq, hq⟩ := hCall
    subst hmEq
    rcases hSt with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
    have hE0 : eE = .sort .zero := by
      rcases hExpr.2 with ⟨_, rfl⟩ | ⟨hEq, _⟩
      · rfl
      · exact absurd (h4.symm.trans hEq) (by decide)
    subst hE0
    have he' : e' = .sort .zero := trExprS_sort0_eq hTr
    subst he'
    refine ⟨h1, h2, h3, h4, rfl, hq, fun _ =>
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hEnv, .succ .zero, .succ .zero,
       ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, by simp [lkLevelToVLevel], trivial,
       by simp [InBound7, VLevel.eval],
       .sortDF trivial trivial (VLevel.equiv_refl _) (by simp [InBound7, VLevel.eval])⟩⟩
  · -- `is_def_eq_sound`
    intro budSub bud oc env lkenv lps v Δ lctxPtr aPtr bPtr safety aE bE a' b' T w m Q
      _ hSt _ _ hEnv _ hA hB _ _ hTrA hTrB hTyA _ _ _ hCall
    dsimp only [nv6CbPsi] at hCall ⊢
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
      dite_eq_right (by decide), dite_eq_right (by decide),
      dite_eq_left ⟨rfl, rfl, rfl⟩] at hCall ⊢
    obtain ⟨h1, h2, h3, h4, h5, hmEq, hq⟩ := hCall
    subst hmEq
    rcases hSt with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
    have hA0 : aE = .sort .zero := by
      rcases hA.2 with ⟨_, rfl⟩ | ⟨hEq, _⟩
      · rfl
      · exact absurd (h4.symm.trans hEq) (by decide)
    have hB0 : bE = .sort .zero := by
      rcases hB.2 with ⟨_, rfl⟩ | ⟨hEq, _⟩
      · rfl
      · exact absurd (h5.symm.trans hEq) (by decide)
    subst hA0; subst hB0
    have ha' : a' = .sort .zero := trExprS_sort0_eq hTrA
    have hb' : b' = .sort .zero := trExprS_sort0_eq hTrB
    subst ha'; subst hb'
    exact ⟨h1, h2, h3, h4, h5, rfl, hq, fun _ =>
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hEnv, hTyA⟩⟩

public section

/-- **Concrete Non-Vacuous `[P0-1]` Witness (`nvExec_6cb_sound_and_wrappers`)**:
inhabits `SfIndCore6CbSound InBound7` over concrete mapped `nvMem6Cb` with non-null
`&m_s.lctx = nv6St + 48#64 ≠ 0#64` AND executes ALL `6/6` compiled wrapper contracts via
`sfInd_6cb_tcOps_sound`, returning non-null expression pointers (`nv6E0`, `nv6Ty0`) and `true`
(`1#32`) with proved `IsDefEqCastB` / `HasTypeCastB`! -/
theorem nvExec_6cb_sound_and_wrappers :
    SfIndCore6CbSound InBound7 nv6CbPsi nv6CbDen nv6Ctx
      nv6PW nv6PI nv6PC nv6PS nv6PT nv6PD nv6Env nv6CbStateInv ∧
    Env.InductiveWp4.lkIndTcExpr5Spec nv6CbPsi 0#64 14#32 (nvRtAddr, nv6St, nv6E0, ()) nvMem6Cb
      (fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6E0 ∧ m1 = nvMem6Cb ∧
        IsDefEqCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
          0 (fun _ => 0) [] (.sort .zero) (.sort .zero) (.sort (.succ .zero)))
      (fun _ _ _ _ => False) ∧
    Env.InductiveWp4.lkIndTcExpr5Spec nv6CbPsi 8#64 14#32 (nvRtAddr, nv6St, nv6E0, ()) nvMem6Cb
      (fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6Ty0 ∧ m1 = nvMem6Cb ∧
        HasTypeCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
          0 (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)))
      (fun _ _ _ _ => False) ∧
    Env.InductiveWp4.lkIndTcCheckSpec nv6CbPsi (nvRtAddr, nv6St, nv6E0, 1#64, ()) nvMem6Cb
      (fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6Ty0 ∧ m1 = nvMem6Cb ∧
        HasTypeCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
          0 (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)))
      (fun _ _ _ _ => False) ∧
    Env.InductiveWp4.lkIndTcExpr5Spec nv6CbPsi 24#64 17#32 (nvRtAddr, nv6St, nv6E0, ()) nvMem6Cb
      (fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6E0 ∧ m1 = nvMem6Cb ∧
        IsDefEqCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
          0 (fun _ => 0) [] (.sort .zero) (.sort .zero) (.sort (.succ .zero)))
      (fun _ _ _ _ => False) ∧
    Env.InductiveWp4.lkIndTcExpr5Spec nv6CbPsi 32#64 17#32 (nvRtAddr, nv6St, nv6E0, ()) nvMem6Cb
      (fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6Ty0 ∧ m1 = nvMem6Cb ∧
        HasTypeCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
          0 (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)))
      (fun _ _ _ _ => False) ∧
    Env.InductiveWp4.lkIndTcIsDefEqSpec nv6CbPsi (nvRtAddr, nv6St, nv6E0, nv6E0, ()) nvMem6Cb
      (fun (ok, eq, _, ()) m1 => ok = true ∧ eq = true ∧ m1 = nvMem6Cb ∧
        IsDefEqCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
          0 (fun _ => 0) [] (.sort .zero) (.sort .zero) (.sort (.succ .zero)))
      (fun _ _ _ _ => False) := by
  have hS := nv6CbSound_inst
  have hWraps := sfInd_6cb_tcOps_sound (opsPtr := nv6Ops) (st := nv6St) (by decide) hS
  have hTrE : TrEnvCastB InBound7 VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hTy0 : HasTypeCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial (VLevel.equiv_refl _) (by simp [InBound7, VLevel.eval])
  have hTy1 : HasTypeCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
    .sortDF trivial trivial (VLevel.equiv_refl _) (by simp [InBound7, VLevel.eval])
  have hTr0 : TrExprS Spec.VEnv.empty {} [] ⟨[]⟩ (.sort .zero) (.sort .zero) :=
    .sort (by simp [lkLevelToVLevel])
  have hPreInf : TcInferPreCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      {} [] (fun _ => 0) ⟨[]⟩ true (.sort .zero) := by
    refine ⟨(fun h => by cases h), fun _ =>
      ⟨⟨.sort .zero, .sort (.succ .zero), hTr0, hTy0⟩,
       fun uE u' hS hl => by
         simp [lkStripMData] at hS; subst hS
         simp [lkLevelToVLevel] at hl; subst hl
         simp [InBound7, VLevel.eval]⟩⟩
  have hLvlB : LkExprLevelsBound InBound7 VBudget.empty Spec.VEnv.empty [] (fun _ => 0)
      (.sort .zero) :=
    fun u' hu => by simp [lkLevelToVLevel] at hu; subst hu; simp [InBound7, VLevel.eval]
  have hSt0 : nv6CbStateInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      Spec.VEnv.empty {} [] (fun _ => 0) (nv6St + 48#64) ⟨[]⟩ nvMem6Cb :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hDenE : nv6CbDen.denEnv nvMem6Cb nv6Env {} := ⟨rfl, rfl, rfl⟩
  have hDenL : nv6CbDen.denLctx nvMem6Cb (nv6St + 48#64) ⟨[]⟩ := ⟨rfl, rfl, rfl⟩
  have hDenP : nv6CbDen.denLps nvMem6Cb 1#64 [] := ⟨rfl, rfl, rfl⟩
  have hDen0 : nv6CbDen.denExpr nvMem6Cb nv6E0 (.sort .zero) := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hLc0 : lkExprLC (.sort .zero) := rfl
  have hMem := nvMem6Cb_sep
  refine ⟨hS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `whnf`
    have h0 := hWraps.1 (rt := nvRtAddr)
      (Q := fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6E0 ∧ m1 = nvMem6Cb)
      hSt0 hTrE .nil hDenE hDenL hDen0 hLc0 hTr0 hTy0
      (by simp [InBound7, VLevel.eval]) hTy1 ⟨_, by fperm hMem⟩
      ⟨nv6Ops, nv6PW, nv6Ctx, nv6Env, 1#32, _, by fperm hMem, by
        dsimp only [nv6CbPsi]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [ite_eq_right (by decide : nv6E0 ≠ 0#64)]
        exact ⟨rfl, rfl, rfl⟩⟩
    rcases h0 with ⟨ops, fn, ctx, env, saf, R, hm, hb⟩
    refine ⟨ops, fn, ctx, env, saf, R, hm,
      hS.codeSpec_mono _ _ _ _ _ _ _ hb fun ⟨r, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr] at h1; exact False.elim (by cases h1.1.1)
    rw [ite_eq_right hr] at h1 ⊢
    obtain ⟨⟨_, rfl, rfl⟩, _, hOk⟩ := h1
    obtain ⟨_, _, _, e2E, e2', hD2, hTr2, hDeq⟩ := hOk rfl
    have he2E : e2E = .sort .zero := by
      rcases hD2.2 with ⟨_, rfl⟩ | ⟨hC, _⟩
      · rfl
      · exact absurd hC (by decide)
    subst he2E
    have he2 : e2' = .sort .zero := trExprS_sort0_eq hTr2
    subst he2; exact ⟨rfl, rfl, rfl, hDeq⟩
  · -- (2) `infer`
    have h0 := hWraps.2.1 (rt := nvRtAddr)
      (Q := fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6Ty0 ∧ m1 = nvMem6Cb)
      hSt0 hTrE .nil hDenE hDenL hDen0 hLc0 hTr0 hPreInf
      ⟨_, by fperm hMem⟩
      ⟨nv6Ops, nv6PI, nv6Ctx, nv6Env, 1#32, _, by fperm hMem, by
        dsimp only [nv6CbPsi]; rw [dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [ite_eq_right (by decide : nv6Ty0 ≠ 0#64)]
        exact ⟨rfl, rfl, rfl⟩⟩
    rcases h0 with ⟨ops, fn, ctx, env, saf, R, hm, hb⟩
    refine ⟨ops, fn, ctx, env, saf, R, hm,
      hS.codeSpec_mono _ _ _ _ _ _ _ hb fun ⟨r, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr] at h1; exact False.elim (by cases h1.1.1)
    rw [ite_eq_right hr] at h1 ⊢
    obtain ⟨⟨_, rfl, rfl⟩, _, hOk⟩ := h1
    obtain ⟨_, _, _, tyE, ty', _, hDT, hTrT, hHT, _, _⟩ := hOk rfl
    have hTyE : tyE = .sort (.succ .zero) := by
      rcases hDT.2 with ⟨hC, _⟩ | ⟨_, rfl⟩
      · exact absurd hC (by decide)
      · rfl
    subst hTyE
    have hTy' : ty' = .sort (.succ .zero) := by
      cases hTrT with | sort hl => simp [lkLevelToVLevel] at hl; subst hl; rfl
    subst hTy'; exact ⟨rfl, rfl, rfl, hHT⟩
  · -- (3) `check`
    have h0 := hWraps.2.2.1 (rt := nvRtAddr)
      (Q := fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6Ty0 ∧ m1 = nvMem6Cb)
      hSt0 hTrE .nil hDenE hDenL hDenP hDen0 List.nodup_nil hLc0 hLvlB
      ⟨_, by fperm hMem⟩
      ⟨nv6Ops, nv6PC, nv6Ctx, nv6Env, 1#32, _, by fperm hMem, by
        dsimp only [nv6CbPsi]
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [ite_eq_right (by decide : nv6Ty0 ≠ 0#64)]
        exact ⟨rfl, rfl, rfl⟩⟩
    rcases h0 with ⟨ops, fn, ctx, env, saf, R, hm, hb⟩
    refine ⟨ops, fn, ctx, env, saf, R, hm,
      hS.codeSpec_mono _ _ _ _ _ _ _ hb fun ⟨r, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr] at h1; exact False.elim (by cases h1.1.1)
    rw [ite_eq_right hr] at h1 ⊢
    obtain ⟨⟨_, rfl, rfl⟩, _, hOk⟩ := h1
    obtain ⟨_, _, _, e', tyE, ty', _, hTrE', hDT, hTrT, _, _, hHT, _, _⟩ := hOk rfl
    have he' : e' = .sort .zero := trExprS_sort0_eq hTrE'
    subst he'
    have hTyE : tyE = .sort (.succ .zero) := by
      rcases hDT.2 with ⟨hC, _⟩ | ⟨_, rfl⟩
      · exact absurd hC (by decide)
      · rfl
    subst hTyE
    have hTy' : ty' = .sort (.succ .zero) := by
      cases hTrT with | sort hl => simp [lkLevelToVLevel] at hl; subst hl; rfl
    subst hTy'; exact ⟨rfl, rfl, rfl, hHT⟩
  · -- (4) `ensure_sort`
    have h0 := hWraps.2.2.2.1 (rt := nvRtAddr)
      (Q := fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6E0 ∧ m1 = nvMem6Cb)
      hSt0 hTrE .nil hDenE hDenL hDen0 hLc0 hTr0
      (by simp [InBound7, VLevel.eval]) hTy0 ⟨_, by fperm hMem⟩
      ⟨nv6Ops, nv6PS, nv6Ctx, nv6Env, 1#32, _, by fperm hMem, by
        dsimp only [nv6CbPsi]
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_left ⟨rfl, rfl, rfl⟩]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [ite_eq_right (by decide : nv6E0 ≠ 0#64)]
        exact ⟨rfl, rfl, rfl⟩⟩
    rcases h0 with ⟨ops, fn, ctx, env, saf, R, hm, hb⟩
    refine ⟨ops, fn, ctx, env, saf, R, hm,
      hS.codeSpec_mono _ _ _ _ _ _ _ hb fun ⟨r, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr] at h1; exact False.elim (by cases h1.1.1)
    rw [ite_eq_right hr] at h1 ⊢
    obtain ⟨⟨_, rfl, rfl⟩, _, hOk⟩ := h1
    obtain ⟨_, _, _, uE, u, hDU, hlU, _, _, hDeq⟩ := hOk rfl
    have huE : uE = .zero := by
      rcases hDU.2 with ⟨_, hEq⟩ | ⟨hC, _⟩
      · cases hEq; rfl
      · exact absurd hC (by decide)
    subst huE; simp [lkLevelToVLevel] at hlU; subst hlU
    exact ⟨rfl, rfl, rfl, hDeq⟩
  · -- (5) `ensure_type`
    have h0 := hWraps.2.2.2.2.1 (rt := nvRtAddr)
      (Q := fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6Ty0 ∧ m1 = nvMem6Cb)
      hSt0 hTrE .nil hDenE hDenL hDen0 hLc0 hTr0 hPreInf
      ⟨_, by fperm hMem⟩
      ⟨nv6Ops, nv6PT, nv6Ctx, nv6Env, 1#32, _, by fperm hMem, by
        dsimp only [nv6CbPsi]
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [ite_eq_right (by decide : nv6Ty0 ≠ 0#64)]
        exact ⟨rfl, rfl, rfl⟩⟩
    rcases h0 with ⟨ops, fn, ctx, env, saf, R, hm, hb⟩
    refine ⟨ops, fn, ctx, env, saf, R, hm,
      hS.codeSpec_mono _ _ _ _ _ _ _ hb fun ⟨r, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr] at h1; exact False.elim (by cases h1.1.1)
    rw [ite_eq_right hr] at h1 ⊢
    obtain ⟨⟨_, rfl, rfl⟩, _, hOk⟩ := h1
    obtain ⟨_, _, _, uE, u, hDU, hlU, _, _, hHT⟩ := hOk rfl
    have huE : uE = .succ .zero := by
      rcases hDU.2 with ⟨hC, _⟩ | ⟨_, hEq⟩
      · exact absurd hC (by decide)
      · cases hEq; rfl
    subst huE; simp [lkLevelToVLevel] at hlU; subst hlU
    exact ⟨rfl, rfl, rfl, hHT⟩
  · -- (6) `is_def_eq`
    have h0 := hWraps.2.2.2.2.2 (rt := nvRtAddr)
      (Q := fun (ok, eq, _, ()) m1 => ok = true ∧ eq = true ∧ m1 = nvMem6Cb)
      hSt0 hTrE .nil hDenE hDenL hDen0 hDen0 hLc0 hLc0 hTr0 hTr0
      hTy0 hTy0 (by simp [InBound7, VLevel.eval]) hTy1 ⟨_, by fperm hMem⟩
      ⟨nv6Ops, nv6PD, nv6Ctx, nv6Env, 1#32, _, by fperm hMem, by
        dsimp only [nv6CbPsi]
        rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 2#32)]
        exact ⟨rfl, by decide, rfl⟩⟩
    rcases h0 with ⟨ops, fn, ctx, env, saf, R, hm, hb⟩
    refine ⟨ops, fn, ctx, env, saf, R, hm,
      hS.codeSpec_mono _ _ _ _ _ _ _ hb fun ⟨r, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hr2 : r = 2#32
    · rw [ite_eq_left hr2] at h1; exact False.elim (by cases h1.1.1)
    rw [ite_eq_right hr2] at h1 ⊢
    obtain ⟨⟨_, hDec, rfl⟩, _, hOk⟩ := h1
    obtain ⟨_, _, hDeq⟩ := hOk rfl hDec
    exact ⟨rfl, hDec, rfl, hDeq⟩

/-! ## 3. Concrete `False : Prop` 0-Ctor Large-Elim Execution (`sfInd_largeElimSpec_sound`) -/

/-- Concrete mapped `Mem 64` for `False : Prop` (`isNotZ = 0#32`, `indSz = 1#64`,
`indData → it0 → ctors = 1#64` empty list → `nCt = 0#64` 0-ctor `Prop` path!). -/
@[expose] def nvMemLargeFalse : Mem 64 :=
  let st : BitVec 64 := 0x5000#64
  let indData : BitVec 64 := 0x5200#64
  let it0 : BitVec 64 := 0x5300#64
  ((Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 44 0 ++
    bytes64 [indData, 1#64] ++ List.replicate 80 0 ++
    Int.toBytes 4 (0#32 : BitVec 32).toInt ++
    Int.toBytes 4 (1#32 : BitVec 32).toInt).At (st + 120#64)) ∪
  ((bytes64 [it0]).At indData) ∪
  ((bytes64 [1#64]).At (it0 + 24#64))

/-- **Concrete `False : Prop` `sfInd_largeElimSpec_sound` Execution (`nvExec_largeElim_false`)**:
exercises the `isNotZ = 0#32, nCt = 0#64` 0-constructor `Prop` path on real mapped
`nvMemLargeFalse`, proving `rc = 0#32 ∧ vFalseDecl.CanLargeElim`! -/
theorem nvExec_largeElim_false :
    lkIndCheckLargeElimSpec (0x5000#64, ()) nvMemLargeFalse
      (fun (rc, ()) m' => (rc = 0#32 ∧ m' = nvMemLargeFalse) ∧
        (rc = 0#32 → vFalseDecl.CanLargeElim))
      (fun _ _ _ _ => False) := by
  let st : BitVec 64 := 0x5000#64
  let indData : BitVec 64 := 0x5200#64
  let it0 : BitVec 64 := 0x5300#64
  have hmSt : (cell (t := i32) (st + 120#64) 0#32 ⋆
      Eq ((List.replicate 44 (0 : UInt8)).At (st + 124#64)) ⋆
      cell64 (st + 168#64) indData ⋆ cell64 (st + 176#64) 1#64 ⋆
      Eq ((List.replicate 80 (0 : UInt8)).At (st + 184#64)) ⋆
      cell (t := i32) (st + 264#64) 0#32 ⋆ cell (t := i32) (st + 268#64) 1#32)
      ((Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 44 0 ++
        bytes64 [indData, 1#64] ++ List.replicate 80 0 ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt ++
        Int.toBytes 4 (1#32 : BitVec 32).toInt).At (st + 120#64)) := by
    have a5 := at_append_sep (n1 := 4) (n2 := 4) (Int.toBytes_length 4 _) (Int.toBytes_length 4 _)
      (by decide) (cell32_at (st + 264#64) 0#32) (cell32_at (st + 268#64) 1#32)
    have a4 := at_append_sep (n1 := 80) (n2 := 8) List.length_replicate
      (by simp [Int.toBytes_length])
      (by decide) (rfl : Eq ((List.replicate 80 (0 : UInt8)).At (st + 184#64)) _) a5
    have a3 := at_append_sep (n1 := 16) (n2 := 88) (by simp [bytes64_length])
      (by simp [Int.toBytes_length]) (by decide) (array64_2_at (st + 168#64) indData 1#64) a4
    have a2 := at_append_sep (n1 := 44) (n2 := 104) List.length_replicate
      (by simp [bytes64_length, Int.toBytes_length]) (by decide)
      (rfl : Eq ((List.replicate 44 (0 : UInt8)).At (st + 124#64)) _) a3
    have a1 := at_append_sep (n1 := 4) (n2 := 148) (Int.toBytes_length 4 _)
      (by simp [bytes64_length, Int.toBytes_length]) (by decide)
      (cell32_at (st + 120#64) 0#32) a2
    have e176 : st + 168#64 + 8#64 = st + 176#64 := rfl
    rw [e176] at a1
    simp only [List.append_assoc] at a1 ⊢; fperm a1
  have hD12 : ∀ a,
      a ∈ ((Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 44 0 ++
        bytes64 [indData, 1#64] ++ List.replicate 80 0 ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt ++
        Int.toBytes 4 (1#32 : BitVec 32).toInt).At (st + 120#64)) →
      a ∉ ((bytes64 [it0]).At indData) := by
    intro a h1 h2
    obtain ⟨i1, hi1, he1⟩ := (mem_At_iff _ _ _).mp h1
    obtain ⟨i2, hi2, he2⟩ := (mem_At_iff _ _ _).mp h2
    have l1 : (Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 44 0 ++
        bytes64 [indData, 1#64] ++ List.replicate 80 0 ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt ++
        Int.toBytes 4 (1#32 : BitVec 32).toInt).length = 152 := by
      simp [bytes64_length, Int.toBytes_length]
    have l2 : (bytes64 [it0]).length = 8 := by simp [bytes64_length]
    rw [l1] at hi1; rw [l2] at hi2
    have hNat := congrArg BitVec.toNat (he1.symm.trans he2)
    simp only [st, indData, BitVec.toNat_add, BitVec.toNat_ofNat] at hNat; omega
  have hD12_3 : ∀ a,
      a ∈ (((Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 44 0 ++
         bytes64 [indData, 1#64] ++ List.replicate 80 0 ++
         Int.toBytes 4 (0#32 : BitVec 32).toInt ++
         Int.toBytes 4 (1#32 : BitVec 32).toInt).At (st + 120#64)) ∪
       ((bytes64 [it0]).At indData)) →
      a ∉ ((bytes64 [1#64]).At (it0 + 24#64)) := by
    intro a h1 h2
    rw [Std.ExtHashMap.mem_union_iff] at h1
    obtain ⟨i2, hi2, he2⟩ := (mem_At_iff _ _ _).mp h2
    have l2 : (bytes64 [1#64]).length = 8 := by simp [bytes64_length]
    rw [l2] at hi2
    rcases h1 with h1a | h1b
    · obtain ⟨i1, hi1, he1⟩ := (mem_At_iff _ _ _).mp h1a
      have l1 : (Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 44 0 ++
          bytes64 [indData, 1#64] ++ List.replicate 80 0 ++
          Int.toBytes 4 (0#32 : BitVec 32).toInt ++
          Int.toBytes 4 (1#32 : BitVec 32).toInt).length = 152 := by
        simp [bytes64_length, Int.toBytes_length]
      rw [l1] at hi1
      have hNat := congrArg BitVec.toNat (he1.symm.trans he2)
      simp only [st, it0, BitVec.toNat_add, BitVec.toNat_ofNat] at hNat; omega
    · obtain ⟨i1, hi1, he1⟩ := (mem_At_iff _ _ _).mp h1b
      have l1 : (bytes64 [it0]).length = 8 := by simp [bytes64_length]
      rw [l1] at hi1
      have hNat := congrArg BitVec.toNat (he1.symm.trans he2)
      simp only [indData, it0, BitVec.toNat_add, BitVec.toNat_ofNat] at hNat; omega
  have hmAll : (cell (t := i32) (st + 268#64) 1#32 ⋆ cell (t := i32) (st + 264#64) 0#32 ⋆
      cell (t := i32) (st + 120#64) 0#32 ⋆ cell64 (st + 176#64) 1#64 ⋆
      cell64 (st + 168#64) indData ⋆ cell64 indData it0 ⋆ cell64 (it0 + 24#64) 1#64 ⋆
      (Eq ((List.replicate 44 (0 : UInt8)).At (st + 124#64)) ⋆
       Eq ((List.replicate 80 (0 : UInt8)).At (st + 184#64)))) nvMemLargeFalse := by
    have h12 : (_ ⋆ cell64 indData it0) _ :=
      sep_iff.mpr ⟨_, _, Std.ExtHashMap.union_eq, inter_empty_of_disj hD12,
        hmSt, cell64_at indData it0⟩
    have h123 : ((_ ⋆ cell64 indData it0) ⋆ cell64 (it0 + 24#64) 1#64) nvMemLargeFalse :=
      sep_iff.mpr ⟨_, _, Std.ExtHashMap.union_eq, inter_empty_of_disj hD12_3,
        h12, cell64_at (it0 + 24#64) 1#64⟩
    fperm h123
  have hRaw := sfInd_largeElimSpec_sound (st := st) (vd := vFalseDecl)
    (Q := fun (rc, ()) m' => rc = 0#32 ∧ m' = nvMemLargeFalse)
    (hasLE := 1#32) (isImpred := 0#32) (isNotZ := 0#32) (indSz := 1#64)
    (by fperm hmAll) (fun h => absurd rfl h) rfl (by simp [vFalseDecl]) (by
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide)]
      refine ⟨indData, it0, _, by fperm hmAll, ?_⟩
      dsimp only [Env.QuotProofs.lkCps, lkFieldGetSpec]
      have h24 : it0 + BitVec.ofNat 64 (8 + 8 * 2) = it0 + 24#64 := rfl
      rw [h24]
      refine ⟨1#64, _, by fperm hmAll, ?_⟩
      dsimp only [lkListLenSpec]
      refine ⟨Unit, fun _ _ => True, [], by decide, rfl, ?_⟩
      refine ⟨fun it hEq => by simp [vFalseDecl] at hEq; subst hEq; rfl, ?_⟩
      simp only [List.length_nil, ↓reduceIte]; exact ⟨trivial, trivial⟩)
  -- Drop `1#32 ≠ 0#32` from `rc = 0#32 → 1#32 ≠ 0#32 → vFalseDecl.CanLargeElim`:
  rcases hRaw with ⟨a, b, c, d, R, hm, hb⟩
  refine ⟨a, b, c, d, R, hm, ?_⟩
  by_cases h1 : a = 0#32
  · rw [ite_eq_left h1] at hb ⊢; exact ⟨hb.1, fun h0 => hb.2 h0 (by decide)⟩
  rw [ite_eq_right h1] at hb ⊢
  by_cases h2 : b ≠ 0#32
  · rw [ite_eq_left h2] at hb ⊢; exact ⟨hb.1, fun h0 => hb.2 h0 (by decide)⟩
  rw [ite_eq_right h2] at hb ⊢
  by_cases h3 : c ≠ 0#32
  · rw [ite_eq_left h3] at hb ⊢; exact ⟨hb.1, fun h0 => hb.2 h0 (by decide)⟩
  rw [ite_eq_right h3] at hb ⊢
  by_cases h4 : (1#64 : BitVec 64).ult d = true
  · rw [ite_eq_left h4] at hb ⊢; exact ⟨hb.1, fun h0 => hb.2 h0 (by decide)⟩
  rw [ite_eq_right h4] at hb ⊢
  rcases hb with ⟨id0, it1, R1, hm1, hc⟩
  refine ⟨id0, it1, R1, hm1,
    Env.QuotProofs.lkCps_mono (Env.QuotProofs.lkFieldGetSpec_mono 2) hc fun _ _ h5 =>
      Env.QuotProofs.lkCps_mono Env.InductiveWp.lkListLenSpec_mono h5 fun ⟨nCt, ⟨⟩⟩ _ h6 => ?_⟩
  dsimp only at h6 ⊢
  by_cases h7 : nCt = 0#64
  · rw [ite_eq_left h7] at h6 ⊢; exact ⟨h6.1, fun h0 => h6.2 h0 (by decide)⟩
  rw [ite_eq_right h7] at h6 ⊢
  by_cases h8 : nCt = 1#64
  · rw [ite_eq_left h8] at h6 ⊢
    rcases h6 with ⟨ep, e0, kt, R2, hm2, hq⟩
    exact ⟨ep, e0, kt, R2, hm2, ⟨hq.1, fun h0 => hq.2 h0 (by decide)⟩⟩
  rw [ite_eq_right h8] at h6 ⊢; exact ⟨h6.1, fun h0 => h6.2 h0 (by decide)⟩


end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 at_append_sep
#assert_std3 cell64_at
#assert_std3 cell32_at
#assert_std3 array64_2_at
#assert_std3 mem_of_cell64
#assert_std3 mem_of_cell32
#assert_std3 no_mem_At_of_range
#assert_std3 inter_empty_of_disj
#assert_std3 c0MheapMalloc_emptyRegs_oom
#assert_std3 nvExRo
#assert_std3 nvExBotEnv
#assert_std3 nvExBotPsi
#assert_std3 nvRtAddr
#assert_std3 nvStAddr
#assert_std3 nvCtxAddr
#assert_std3 nvEnvAddr
#assert_std3 nvLctxAddr
#assert_std3 nvMapBufAddr
#assert_std3 nvPsetBufAddr
#assert_std3 nvDeclAddr
#assert_std3 nvRtBytes
#assert_std3 nvPopMapSlots
#assert_std3 nvPopPsetSlots
#assert_std3 nvPopCaches7
#assert_std3 nvPopMapSlotBytes
#assert_std3 nvPopPsetSlotBytes
#assert_std3 nvPopMapBufBytes
#assert_std3 nvPopPsetBufBytes
#assert_std3 nvMemMapPop
#assert_std3 nvMemPsetPop
#assert_std3 nvStPopBytes
#assert_std3 nvCtxBytes
#assert_std3 nvEnvBytes
#assert_std3 nvLctxBytes
#assert_std3 nvAllocTailBytes
#assert_std3 nvMemAllocPop
#assert_std3 nvRtBytes_len
#assert_std3 nvRt_mheap_ok
#assert_std3 nvExec_exprMapClearLoop_populated
#assert_std3 nvExec_exprPsetClearLoop_populated
#assert_std3 nvExec_alloc_tc_nonnull_lctx_populated
#assert_std3 nvExec_sfIndCbClosedEnv_all6_and_whnf
#assert_std3 nv6St
#assert_std3 nv6Ops
#assert_std3 nv6Ctx
#assert_std3 nv6Env
#assert_std3 nv6E0
#assert_std3 nv6Ty0
#assert_std3 nv6PW
#assert_std3 nv6PI
#assert_std3 nv6PC
#assert_std3 nv6PS
#assert_std3 nv6PT
#assert_std3 nv6PD
#assert_std3 nvMem6Cb
#assert_std3 nv6CbDen
#assert_std3 nv6CbStateInv
#assert_std3 nv6CbPsi
#assert_std3 nvExec_6cb_sound_and_wrappers
#assert_std3 nvMemLargeFalse
#assert_std3 nvExec_largeElim_false

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec
