/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `0`-Hypothesis Witness Base & `6/6` Compiled `lk_sf_ind_*` Execution
(`SingleFile/UnivAddIndSnapWpWitnessBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`, `0` mocks, `0` `Env.override` shadowing)
Wave-E5 `hTc-C` Part-4a concrete finite-`Mem 64` non-vacuity witness base:

1. **`sfIndWitAddrs`, `sfIndWitRo`, `sfIndWitRo_{adMatch,indMatch}`**: concrete `11`-symbol
   `RoState` mapping all `5` `lk_sf_ad_*` + all `6/6` `lk_sf_ind_*` compiled SingleFile symbols
   to pairwise-distinct code pointers `0x91000..0x910A0`.
2. **Headline Witness 1 (`sfAddIndWit_real_6_ind_callbacks_exec`, `0` hyps, `isForall = false`)**:
   Executes ALL `6/6` real compiled `lk_sf_ind_*` callbacks (`whnf`, `infer`, `check`,
   `ensure_sort`, `ensure_type`, `is_def_eq`) + `lk_sf_resolve_ind_err` inside zero-shadowing
   `sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv` (`Γalg := False`, `0` mocks!) on real `9`-region
   `c0MultiHeapMod` concrete finite `Mem 64` (`witCb_9reg_state`).
3. **`WitDel16Zone` & `witInd_9reg_state_del16` (`0` hyps)**:
   Concrete `9`-region `c0MultiHeapMod` state pre-equipped with a `128`-byte `del_stack`
   (`delCap = 16`, `delLen = 0`, `liveObjs = 5`) for unconditional OOM-free `sfDelPushFast16Spec`
   freeing of `rc = 1` `"_kernel_fresh"` `(nm, s)` in `UnivAddIndSnapWpWitness`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitnessBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (LkZoneCoreData lkZoneCore_unpack lkZoneCore_pack)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
  (lkExprMapHdrMem lkExprMapBufFoot LkExprMapEntryVal
   lkExprPsetHdrMem lkExprPsetBufFoot LkExprPairEntryVal)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check (sf_region_split_u64s)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
  (multiHeapInv_det_split sep_tighten_r)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessAux
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndSnapWpWitnessBase leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)

local macro "mlistW" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## 1. Concrete `sfIndWitAddrs`, `sfIndWitRo`, & `6/6` Compiled `lk_sf_ind_*` Execution -/

public section

/-- Concrete `LkTcCallbackAddrs` assigning `11` pairwise-distinct code pointers (`0x91000..0x910A0`)
to all `5` `LkAddDeclTcOps` callbacks and all `6` `LkIndTcOps` callbacks! -/
@[expose] def sfIndWitAddrs : LkTcCallbackAddrs :=
  { sfCbWitAddrs with
    indWhnfFn := 0x91060#64
    indInferFn := 0x91070#64
    indCheckFn := 0x91080#64
    indEnsSortFn := 0x91090#64
    indEnsTypeFn := 0x910A0#64
    indIsDefEqFn := 0x91050#64 }

/-- Concrete `RoState` mapping all `11` compiled SingleFile callback & inductive wrapper symbols
(`lk_sf_ad_{check,ensure_sort,is_prop,is_def_eq,add_inductive}` + all `6/6` `lk_sf_ind_*`) to
`sfIndWitAddrs`! -/
@[expose] def sfIndWitRo : RoState :=
  { mem := ∅
    addr := fun _ => none
    codeAddr := fun s =>
      if s = "lk_sf_ad_check" then some sfIndWitAddrs.checkFn
      else if s = "lk_sf_ad_ensure_sort" then some sfIndWitAddrs.ensureSortFn
      else if s = "lk_sf_ad_is_prop" then some sfIndWitAddrs.isPropFn
      else if s = "lk_sf_ad_is_def_eq" then some sfIndWitAddrs.isDefEqFn
      else if s = "lk_sf_ad_add_inductive" then some sfIndWitAddrs.addIndFn
      else if s = "lk_sf_ind_whnf" then some sfIndWitAddrs.indWhnfFn
      else if s = "lk_sf_ind_infer" then some sfIndWitAddrs.indInferFn
      else if s = "lk_sf_ind_check" then some sfIndWitAddrs.indCheckFn
      else if s = "lk_sf_ind_ensure_sort" then some sfIndWitAddrs.indEnsSortFn
      else if s = "lk_sf_ind_ensure_type" then some sfIndWitAddrs.indEnsTypeFn
      else if s = "lk_sf_ind_is_def_eq" then some sfIndWitAddrs.indIsDefEqFn
      else none }

theorem sfIndWitRo_adMatch :
    SfAdOpsRoMatch sfIndWitRo sfIndWitAddrs.checkFn sfIndWitAddrs.ensureSortFn
      sfIndWitAddrs.isPropFn sfIndWitAddrs.isDefEqFn sfIndWitAddrs.addIndFn := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sfIndWitRo_indMatch :
    SfIndOpsRoMatch sfIndWitRo sfIndWitAddrs.indWhnfFn sfIndWitAddrs.indInferFn
      sfIndWitAddrs.indCheckFn sfIndWitAddrs.indEnsSortFn sfIndWitAddrs.indEnsTypeFn
      sfIndWitAddrs.indIsDefEqFn := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end

private theorem witInd_heap_props {pStr pNm pLp pSort pPi pPsetBuf : BitVec 64} {H : LkHeapMap}
    (hH_pPi : H pPi = some (witCbPropPiObj pSort)) (hH_pSort : H pSort = some witCbSort0Obj)
    (hH_pLp : H pLp = some (witCbLpObj pNm)) (hH_pNm : H pNm = some (witCbNmObj pStr))
    (hH_pStr : H pStr = some witCbStrObj)
    (hH_cases : ∀ q o, H q = some o →
      (q = pPi ∧ o = witCbPropPiObj pSort) ∨ (q = pSort ∧ o = witCbSort0Obj) ∨
      (q = pLp ∧ o = witCbLpObj pNm) ∨ (q = pNm ∧ o = witCbNmObj pStr) ∨
      (q = pStr ∧ o = witCbStrObj))
    (hQS : pPsetBuf ≠ pStr) (hQN : pPsetBuf ≠ pNm)
    (hQL : pPsetBuf ≠ pLp) (hQE : pPsetBuf ≠ pSort) (hQP : pPsetBuf ≠ pPi) :
    LkHeapTcWf 16 H ∧
    (∀ q o, H q = some o → LkObjCsSzWf o) ∧
    (∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100) ∧
    (∀ q o, H q = some o → o.hdr.tag ≠ 10#8) ∧
    LkBufDisjH H pPsetBuf := by
  have hscNm : (scalarToBytes i64 (LkName.str .anonymous [117]).hash).length = 8 :=
    scalarToBytes_length i64 _
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hscPi : (scalarToBytes i64 sfAsmPropPiExpr.data).length = 8 :=
    scalarToBytes_length i64 _
  have hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8 := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj, lkTagString]
  have hnd : LkHeapNoDanglingH H := fun q o hq c hc => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [witCbPropPiObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
      · exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
    · simp only [witCbSort0Obj, LkObjPayload.children, List.mem_singleton] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    · simp only [witCbLpObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨_, hH_pNm⟩)
      · exact Or.inr (Or.inl (by decide))
    · simp only [witCbNmObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_pStr⟩)
    · simp [witCbStrObj, LkObjPayload.children] at hc
  have htc : LkHeapTcWf 16 H := by
    refine ⟨(fun q o _ _ _ _ _ hq hpy => by
        rcases hH_cases q o hq with
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
      hnd, fun q e he => ?_⟩
    have hgo : ∀ (e : LkExpr) (q : BitVec 64), LiveExprIn H q e →
        TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ 16 ∧ LkExprEmptyMData e := by
      intro e; induction e with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
        intro _ _; exact ⟨Nat.zero_le _, trivial⟩
      | app _ _ ihf iha =>
        intro _ ⟨fp, ap, _, hf, ha⟩; exact ⟨Nat.zero_le _, ⟨(ihf fp hf).2, (iha ap ha).2⟩⟩
      | lam _ _ _ _ ihd ihb | forallE _ _ _ _ ihd ihb =>
        intro _ ⟨_, dp, bp, _, _, hd, hb⟩
        exact ⟨Nat.zero_le _, ⟨(ihd dp hd).2, (ihb bp hb).2⟩⟩
      | letE _ _ _ _ _ iht ihv ihb =>
        intro _ ⟨_, tp, vp, bp, _, _, ht', hv', hb'⟩
        exact ⟨Nat.zero_le _, ⟨(iht tp ht').2, (ihv vp hv').2, (ihb bp hb').2⟩⟩
      | proj _ _ _ ih =>
        intro _ ⟨_, _, ep, _, _, _, he'⟩; exact ⟨Nat.zero_le _, (ih ep he').2⟩
      | mdata _ _ _ =>
        intro q ⟨_, _, hc, _, _⟩; exfalso
        rcases hc with ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp, _⟩⟩
        · exact hNoMData q o ho (by apply BitVec.eq_of_toNat_eq; simpa [lkExprTag] using htag)
        · cases hp
    exact hgo e q he
  have hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o := fun q o hq objs sc hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · injection hpy with h1 h2; subst h1; subst h2
      simp only [witCbPropPiObj, List.length_cons, List.length_nil]; decide
    · injection hpy with h1 h2; subst h1; subst h2
      simp only [witCbSort0Obj, List.length_cons, List.length_nil, hscSort]; decide
    · injection hpy with h1 h2; subst h1; subst h2
      simp only [witCbLpObj, List.length_cons, List.length_nil]; decide
    · injection hpy with h1 h2; subst h1; subst h2
      simp only [witCbNmObj, List.length_cons, List.length_nil, hscNm]; decide
    · cases hpy
  have hRcBnd : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100 := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj]
  have hQDisj : LkBufDisjH H pPsetBuf := fun _ => by
    cases ho : H pPsetBuf with
    | none =>
      refine ⟨rfl, fun q o hq lcap => ?_⟩
      rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj,
          LkObjPayload.mpzBuf?]
    | some o =>
      rcases hH_cases pPsetBuf o ho with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h hQP
      · exact absurd h hQE
      · exact absurd h hQL
      · exact absurd h hQN
      · exact absurd h hQS
  exact ⟨htc, hcs0, hRcBnd, hNoMData, hQDisj⟩

private theorem witInd_liveSort0 {pSort : BitVec 64} {H : LkHeapMap}
    (hE0 : pSort ≠ 0#64) (hEns : isTaggedScalar pSort = false)
    (hH_pSort : H pSort = some witCbSort0Obj) : LiveExprIn H pSort (.sort .zero) :=
  ⟨1#64, ⟨hE0, hEns, Or.inl ⟨witCbSort0Obj, hH_pSort, by rfl, by rfl, rfl⟩⟩,
    rfl, by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩

private theorem witInd_liveSort1 {pSort su tOk : BitVec 64} {capS capT : Nat} {H : LkHeapMap}
    (hH_pSort : H pSort = some witCbSort0Obj)
    (hsu0 : su ≠ 0#64) (hsuNs : isTaggedScalar su = false) (hHsuN : H su = none)
    (ht0 : tOk ≠ 0#64) (htNs : isTaggedScalar tOk = false) (htNeSu : tOk ≠ su)
    (hHtN : H tOk = none) :
    let oS : LkHeapObj :=
      ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
    let oT : LkHeapObj :=
      ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
    LiveExprIn ((((H.insert su oS).insert tOk oT).incAtN pSort 1).incAtN tOk 1) tOk
      (.sort (.succ .zero)) := by
  intro oS oT
  have hsuNeS : su ≠ pSort := fun h => by rw [h, hH_pSort] at hHsuN; cases hHsuN
  have htNeS : tOk ≠ pSort := fun h => by rw [h, hH_pSort] at hHtN; cases hHtN
  let H2 := (H.insert su oS).insert tOk oT
  have hH2t : H2 tOk = some oT := by simp [H2, LkHeapMap.insert]
  have hH2su : H2 su = some oS := by simp [H2, LkHeapMap.insert, Ne.symm htNeSu]
  have hH2s : H2 pSort = some witCbSort0Obj := by
    simp [H2, LkHeapMap.insert, Ne.symm hsuNeS, Ne.symm htNeS, hH_pSort]
  have hIncEq : ∀ (M : LkHeapMap) (p : BitVec 64) (o : LkHeapObj), M p = some o →
      M.incAtN p 1 = M.insert p { o with hdr := lkIncRcN o.hdr 1 } := fun M p o h => by
    unfold LkHeapMap.incAtN; rw [h]
  have hH2p_t : (H2.incAtN pSort 1) tOk = some oT := by
    rw [hIncEq H2 pSort witCbSort0Obj hH2s]; simp [LkHeapMap.insert, htNeS, hH2t]
  have hH3t : ((H2.incAtN pSort 1).incAtN tOk 1) tOk =
      some { oT with hdr := lkIncRcN oT.hdr 1 } := by
    rw [hIncEq _ tOk oT hH2p_t]; simp [LkHeapMap.insert]
  have hH3su : ((H2.incAtN pSort 1).incAtN tOk 1) su = some oS := by
    rw [hIncEq _ tOk oT hH2p_t]; simp only [LkHeapMap.insert, Ne.symm htNeSu, ↓reduceIte]
    rw [hIncEq H2 pSort witCbSort0Obj hH2s]
    simp only [LkHeapMap.insert, hsuNeS, ↓reduceIte, hH2su]
  exact ⟨su, ⟨ht0, htNs, Or.inl ⟨_, hH3t, by rfl, by rfl, rfl⟩⟩,
    ⟨1#64, ⟨hsu0, hsuNs, Or.inl ⟨oS, hH3su, by rfl, by rfl, rfl⟩⟩, rfl⟩,
    by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩

private theorem witInd_sort0_map_insert4 {Ψ Γalg} {io : Bool}
    {rt st envP envVer hooks tc lpV mrd fuel pSort pBuf su tOk : BitVec 64}
    {capS capT : Nat} {safety : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {oSort : LkHeapObj}
    {F : Mem 64 → Prop} {m7 : Mem 64} {kErr : BitVec 32 → Mem 64 → Prop} {kOk : Mem 64 → Prop}
    (hB0 : pBuf ≠ 0#64) (htcH : LkHeapTcWf 16 H)
    (hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hpSort : H pSort = some oSort) (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hsu0 : su ≠ 0#64) (hsuNs : isTaggedScalar su = false) (hHsuN : H su = none)
    (htNeSu : tOk ≠ su) (hHtN : H tOk = none)
    (hCsS : LkObjCsSzWf
      ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩)
    (hCsT : LkObjCsSzWf
      ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩)
    (hFrTc15 : LkExtFramed ext
      (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
         15#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) pBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F))
    (hm7Ext :
      let oS : LkHeapObj :=
        ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
      let oT : LkHeapObj :=
        ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
      let H2 := (H.insert su oS).insert tOk oT
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
          0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) pBuf 4#64 0#64 ⋆
        lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)) m7)
    (hOomIns : ∀ (H' : LkHeapMap) mE,
      let oS : LkHeapObj :=
        ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
      (H' = H ∨ H' = H.insert su { oS with hdr := { oS.hdr with rc := lkRcStuckSt } }) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 0#64 mrd (fuel - 1#64)
          15#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) pBuf 4#64 0#64 ⋆
        lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)) mE →
      kErr 15#32 mE)
    (hOkIns : ∀ (esM' : List LkExprMapEntryVal) m12,
      let oS : LkHeapObj :=
        ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
      let oT : LkHeapObj :=
        ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
      let H2 := (H.insert su oS).insert tOk oT
      let H3 := (H2.incAtN pSort 1).incAtN tOk 1
      esM'.length = 4 →
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 0#64 mrd (fuel - 1#64)
          0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) pBuf 4#64 1#64 ⋆
        lkExprMapBufFoot pBuf 4#64 esM' 96 ⋆ F)) m12 →
      kOk m12) :
    cCall1 (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 0) "lk_expr_map_insert"
      [i64, i64, i64, i64, i64] i32
      (rt, 0#64, if io = true then st + 64#64 else st + 40#64, pSort, tOk, ())
      (fun ins m5 =>
        if ins = 2#32 then
          mTcFailOom (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 0) tc
            (fun ec => cDec (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 0) rt tOk
              (scopedRecDepthExit tc (fun m'' => kErr ec m''))) m5
        else scopedRecDepthExit tc (fun m'' => kOk m'') m5) m7 := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hExDec : Extern.mk "lk_dec" ty2 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  have hExIns : Extern.mk "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32] ∈
      lkTcFullRecMod.externs := by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  let cacheP := if io = true then st + 64#64 else st + 40#64
  let oS : LkHeapObj :=
    ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
  let oT : LkHeapObj :=
    ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
  let H2 := (H.insert su oS).insert tOk oT
  have hH2t : H2 tOk = some oT := by simp [H2, LkHeapMap.insert]
  have hH2su : H2 su = some oS := by simp [H2, LkHeapMap.insert, Ne.symm htNeSu]
  have hH2sort : H2 pSort = some oSort := by
    have h1 : pSort ≠ su := fun h => by rw [h, hHsuN] at hpSort; cases hpSort
    have h2 : pSort ≠ tOk := fun h => by rw [h, hHtN] at hpSort; cases hpSort
    simp [H2, LkHeapMap.insert, h1, h2, hpSort]
  obtain ⟨hLeH2, htcH2⟩ := sfCb_sort0_htcH2 htcH hNoMData hHsuN hHtN htNeSu
  have hcsH2 : ∀ q o, H2 q = some o → LkObjCsSzWf o := fun q o hq => by
    by_cases hqt : q = tOk
    · subst q; rw [hH2t] at hq; injection hq with e; subst e; exact hCsT
    · by_cases hqs : q = su
      · subst q; rw [hH2su] at hq; injection hq with e; subst e; exact hCsS
      · simp only [H2, LkHeapMap.insert, hqt, hqs, ↓reduceIte] at hq; exact hcs0 q o hq
  refine cCall_fullRec_ext hExIns ?_
  apply sfAssemblyCore_lift_ext hC.hMapInsRc
  dsimp only [lkExprMapInsertRcLiveSpec]; dsimp only at hm7Ext
  refine ⟨pBuf, 4#64, 0#64, _, by fperm hm7Ext, ?_⟩
  rw [ite_eq_right (by decide : (4#64 : BitVec 64) ≠ 0#64),
    ite_eq_right (by decide : ¬ ((4#64 : BitVec 64).ult ((0#64 + 1#64) * 2#64) = true))]
  dsimp only [lkExprMapInsertAfterRcLiveSpec]
  rcases sep_pure_l.mp hm7Ext with ⟨hDisjP2, hm7Core⟩
  obtain ⟨w2, hmW2⟩ := lkZoneCore_unpack (by fperm hm7Core :
    (LkZoneCoreInv rt H2 [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆
       lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem cacheP pBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)) m7)
  have hwfM2 : LkMapHeapRcWf 16 w2.live H2 w2.addrs :=
    ⟨w2.nd, w2.domH, htcH2, fun p o hp =>
      let hw := w2.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsH2 p o hp,
       hw.2.2.2.2.2.2⟩⟩
  obtain ⟨mMH2, mR2, hu2, hd2, hmMH2, hmR2⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW2; fperm hmW2 :
    (MultiHeapInv rt w2.regs w2.live ⋆
     (lkRtMetaMem rt w2.rm ⋆ lkHeapObjsMem H2 w2.addrs ⋆
      lkExprMapHdrMem cacheP pBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      (lkDelStackMem w2.rm [] w2.dsRest w2.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆
       lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F))) m7)
  have hRepack2 : ∀ regs' m', SameRegionsGeom w2.regs regs' →
      (MultiHeapInv rt regs' w2.live ⋆ Eq mR2) m' →
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
          0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem cacheP pBuf 4#64 0#64 ⋆
        lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)) m' :=
    fun regs' m' _ hm' => by
      have h1 := sep_mono (fun _ hx => hx ▸ hmR2) (by fperm hm' : (Eq mR2 ⋆ _) m')
      have hCore : (LkZoneCoreInv rt H2 [] LkHeapMap.empty 0 ext 0 ⋆
          (LkPersistMem LkPersistMap.empty ⋆
           lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
             0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
           cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
           cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
           lkExprMapHdrMem cacheP pBuf 4#64 0#64 ⋆
           lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)) m' :=
        lkZoneCore_pack { w2 with regs := regs' } (by dsimp only [LkZoneCoreData.mem]; fperm h1)
      exact sep_pure_l.mpr ⟨hDisjP2, by fperm hCore⟩
  refine ⟨16, H2, fun _ => .sort .zero, .sort .zero, w2.regs, w2.live, w2.rm, w2.addrs,
    pBuf, 4#64, 0#64, List.replicate 4 LkExprMapEntryVal.empty, 96, _, mR2,
    hwfM2, by decide, hB0, by simp, by decide,
    sep_iff.mpr ⟨mMH2, mR2, hu2, hd2, hmMH2, rfl⟩, hmR2, liveExprIn_mono hLeH2 hLiveSort,
    fun e he hne => by simp [LkExprMapEntryVal.empty] at he; subst he; exact absurd rfl hne,
    fun regs' m8 hgeom hm8 => ?_, fun dst hdst regs' m8 _ hgeom hm8 => ?_,
    fun dst hdst _ _ hstE => by
      have hmem := List.getElem_mem hdst; simp only [List.mem_replicate] at hmem
      exact absurd (congrArg LkExprMapEntryVal.state hmem.2) hstE⟩
  · have hm8Tc := hRepack2 regs' m8 hgeom hm8
    rw [ite_eq_left rfl]
    refine sfCb_tc_set_err_oom (by unfold lkTypeCheckerMem at hm8Tc; fperm hm8Tc) fun m8e hm8e => ?_
    dsimp only [cDec]; refine cCall_fullRec_ext hExDec ?_
    apply sfAssemblyCore_lift_ext hC.hDecExt
    exact sfCb_drop_sort1_oom hFrTc15 hH2t hH2su (Ne.symm htNeSu) hsu0 hsuNs
      (by simp [oT, lkMkCtorHdr, lkRcIsLastRef]) (by simp [oS, lkMkCtorHdr, lkRcIsLastRef])
      (by simp [oT, LkObjPayload.children]) (by simp [oS, LkObjPayload.children])
      (by dsimp only [cacheP] at hm8e; unfold lkTypeCheckerMem; fperm hm8e)
      fun H' m8d hH' hm8d => by
        dsimp only [scopedRecDepthExit, mUpd64]
        refine ⟨1#64, _, by unfold lkTypeCheckerMem at hm8d; fperm hm8d, fun m8x hm8x => ?_⟩
        rw [show (1#64 : BitVec 64) - 1#64 = 0#64 from rfl] at hm8x
        have hEr2 : H2.erase tOk = H.insert su oS := by
          funext q; by_cases hqt : q = tOk
          · subst q; simp [LkHeapMap.erase, LkHeapMap.insert, htNeSu, hHtN]
          · simp [H2, LkHeapMap.erase, LkHeapMap.insert, hqt]
        have hH'Eq :
            H' = H ∨ H' = H.insert su { oS with hdr := { oS.hdr with rc := lkRcStuckSt } } := by
          rw [hEr2] at hH'
          rcases hH' with rfl | rfl
          · left; funext q; by_cases hqs : q = su
            · subst q; simp [LkHeapMap.erase, hHsuN]
            · simp [LkHeapMap.erase, LkHeapMap.insert, hqs]
          · right; funext q; by_cases hqs : q = su
            · subst q; simp [LkHeapMap.insert]
            · simp [LkHeapMap.insert, hqs]
        exact hOomIns H' m8x hH'Eq (by unfold lkTypeCheckerMem; fperm hm8x)
  · have hm8Tc := hRepack2 regs' m8 hgeom hm8
    dsimp only [lkCps]
    refine lkTwoZoneExt_inc_step hm8Tc (Or.inr (Or.inr ⟨oSort, hH2sort⟩)) fun m9 hm9 => ?_
    refine ⟨_, by fperm hm9, ?_⟩
    have hH2t' : (H2.incAtN pSort 1) tOk = some oT := by
      have hne : tOk ≠ pSort := fun h => by rw [h, hpSort] at hHtN; cases hHtN
      simp [LkHeapMap.incAtN, hH2sort, LkHeapMap.insert, hne, hH2t]
    refine lkTwoZoneExt_inc_step hm9 (Or.inr (Or.inr ⟨oT, hH2t'⟩)) fun m10 hm10 => ?_
    refine ⟨_, by fperm hm10, fun m11 hm11 => ?_⟩
    rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 2#32)]
    dsimp only [scopedRecDepthExit, mUpd64]
    refine ⟨1#64, _, by unfold lkTypeCheckerMem at hm11; fperm hm11, fun m12 hm12 => ?_⟩
    rw [show (1#64 : BitVec 64) - 1#64 = 0#64 from rfl] at hm12
    let esM' := (List.replicate 4 LkExprMapEntryVal.empty).set dst
      ⟨pSort, tOk, lkDataHash (LkExpr.sort .zero).data, 1#32⟩
    exact hOkIns esM' m12 (by simp [esM']) (by unfold lkTypeCheckerMem; fperm hm12)

private theorem witInd_post_u64_clean
    {rt st envP envVer ctx hooks mrd fuelTc fuelCtx tc r : BitVec 64}
    {le pad safety : BitVec 32} {cap : Nat} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post ty1}
    (htc0 : tc ≠ 0#64) (h120 : 120 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hExtSome : (ext.insert tc cap) tc = some cap)
    (hFr : LkExtFramed ((ext.insert tc cap).erase tc)
      (cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkSfCtxMem ctx st hooks mrd fuelCtx le pad ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert tc cap) ⋆
      lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuelTc
        0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
      region (tc + 120#64) (cap - 120) ⋆
      lkSfCtxMem ctx st hooks mrd fuelCtx le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m)
    (hQ : ∀ m4, (LkTwoZoneExtInv rt H LkPersistMap.empty ((ext.insert tc cap).erase tc) ⋆
      lkSfCtxMem ctx st hooks mrd fuelCtx le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m4 →
      Q (r, ()) m4) :
    lkSfIndPostU64Spec sfCbFreeTcSpec ctx tc r m Q := by
  refine ⟨0#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  refine sfCb_free_tc_twoZoneExt (rt := rt) (st := st) (X := fun _ _ _ _ => False)
    (F := lkSfCtxMem ctx st hooks mrd fuelCtx le pad ⋆ cell64 (st + 8#64) 0#64 ⋆
      cell64 (st + 16#64) envP ⋆ cell64 (envP + 40#64) envVer ⋆
      cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F)
    htc0 h120 hfit hExtSome (fun q c hq mF hmF => hFr q c hq mF (by fperm hmF))
    (by fperm hm) fun m4 hm4 => hQ m4 (by fperm hm4)

private theorem witInd_post_u64_err
    {rt st envP envVer ctx hooks mrd fuelTc fuelCtx tc dn r : BitVec 64}
    {errC le pad safety : BitVec 32} {cap : Nat} {H H0 : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post ty1}
    (htc0 : tc ≠ 0#64) (h120 : 120 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hec : errC ≠ 0#32)
    (hExtSome : (ext.insert tc cap) tc = some cap)
    (hdn : ((dn = 0#64 ∨ isTaggedScalar dn = true) ∧ H = H0) ∨
      (∃ oU, H0 dn = some oU ∧ H = H0.incAtN dn 1 ∧ 0 < oU.hdr.rc.toNat ∧ oU.hdr.rc.toNat < 100))
    (hFr : ∀ leW, LkExtFramed ((ext.insert tc cap).erase tc)
      (cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkSfCtxMem ctx st hooks mrd fuelCtx leW pad ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert tc cap) ⋆
      lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuelTc
        errC 0#32 0#64 0#64 dn hooks 134217728#64 ⋆
      region (tc + 120#64) (cap - 120) ⋆
      lkSfCtxMem ctx st hooks mrd fuelCtx le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m)
    (hQ : ∀ m4, Q (r, ()) m4) :
    lkSfIndPostU64Spec sfCbFreeTcSpec ctx tc r m Q := by
  refine ⟨errC, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm, ?_⟩
  rw [ite_eq_left hec]
  refine ⟨le, _, by unfold lkSfCtxMem at hm; fperm hm, ?_⟩
  by_cases hcond : lkSfTcErrToAdErr errC = 15#32 ∨ le = 0#32
  · rw [ite_eq_left hcond]; intro m3 hm3
    refine sfCb_free_tc_with_dn (rt := rt) (st := st) (X := fun _ _ _ _ => False)
      (F := lkSfCtxMem ctx st hooks mrd fuelCtx (lkSfTcErrToAdErr errC) pad ⋆
        cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆ cell64 (envP + 40#64) envVer ⋆
        cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F)
      htc0 h120 hfit hExtSome
      (fun q c hq mF hmF => hFr (lkSfTcErrToAdErr errC) q c hq mF (by fperm hmF))
      hdn (by unfold lkSfCtxMem; fperm hm3) fun m4 _ => hQ m4
  · rw [ite_eq_right hcond]
    refine sfCb_free_tc_with_dn (rt := rt) (st := st) (X := fun _ _ _ _ => False)
      (F := lkSfCtxMem ctx st hooks mrd fuelCtx le pad ⋆
        cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆ cell64 (envP + 40#64) envVer ⋆
        cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F)
      htc0 h120 hfit hExtSome (fun q c hq mF hmF => hFr le q c hq mF (by fperm hmF))
      hdn (by fperm hm) fun m4 _ => hQ m4

public section

abbrev witIndBaseTail (pNm : BitVec 64) : Mem 64 → Prop :=
  cell (t := i32) sfCbWitErr 0#32 ⋆
  lkEnvStructMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
  cell64 (sfuWitEnvP + 48#64) 0#64 ⋆ cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
  lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
    sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
    sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
  lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
    0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
  lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
  sfuWitEmptyMap.mem (sfuWitSt + 88#64) ⋆ sfuWitEmptyMap.mem (sfuWitSt + 112#64) ⋆
  sfuWitEmptyMap.mem (sfuWitSt + 136#64) ⋆ sfuWitEmptyPset.mem (sfuWitSt + 184#64) ⋆
  lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64

end

private theorem witInd_extFr_3buf {pNm pMapBuf pIoBuf pPsetBuf : BitVec 64}
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    {lenM lenI lenP : BitVec 64} {leW : BitVec 32}
    {esM esI : List LkExprMapEntryVal} {esP : List LkExprPairEntryVal}
    (hlM : esM.length = 4) (hlI : esI.length = 4) (hlP : esP.length = 4) :
    LkExtFramed (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128)
      (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 leW 0#32 ⋆
       lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 lenM ⋆ lkExprMapBufFoot pMapBuf 4#64 esM 96 ⋆
       lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 lenI ⋆ lkExprMapBufFoot pIoBuf 4#64 esI 96 ⋆
       lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 lenP ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 esP 128 ⋆ witIndBaseTail pNm) := by
  intro q c hq mF hmF
  exact sfCb_extFramed_of_bufFoot3
    (F := cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 leW 0#32 ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 lenM ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 lenI ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 lenP ⋆ witIndBaseTail pNm)
    hM0 hI0 hQ0 hlM hlI hlP q c hq mF (by fperm hmF)


public section

abbrev witIndBuf3Mem (pNm pMapBuf pIoBuf pPsetBuf : BitVec 64) : Mem 64 → Prop :=
  lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
  lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
  lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
  lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
  lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
  lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
  witIndBaseTail pNm

abbrev witIndExt0 (pMapBuf pIoBuf pPsetBuf : BitVec 64) : AllocMap :=
  ((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128

end


private theorem witInd_exec_whnf (Ψ0 : CodeSpecEnv)
    {pNm pSort pMapBuf pIoBuf pPsetBuf : BitVec 64} {H : LkHeapMap} {m0 : Mem 64}
    (hEns : isTaggedScalar pSort = false) (hM0 : pMapBuf ≠ 0#64)
    (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64) (hH_pSort : H pSort = some witCbSort0Obj)
    (hUnp : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf) m0) :
    sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv "lk_sf_ind_whnf" [i64, i64, i64, i32, i64] [i64]
      (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
      (fun (r, ()) _ => r = 0#64 ∨ r = pSort) (fun _ _ _ _ => False) := by
  let ext0 := witIndExt0 pMapBuf pIoBuf pPsetBuf
  let buf3Mem := witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  have hAll := sfIndCbEnv_has_all_6_ind_callbacks sfIndWitRo Ψ0 witCbBotAlgEnv
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ0
  have hExTag : Extern.mk "lk_obj_tag" ty1 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  have hExInc : Extern.mk "lk_inc" ty1 [] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  have hExDec : Extern.mk "lk_dec" ty2 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  apply hAll.2.1; dsimp only [lkSfIndUnarySpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt)
    (envP := sfuWitEnvP) (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks)
    (mrd := 100#64) (fuel := 100#64) (le := 0#32) (pad := 0#32) (F := buf3Mem)
    (by decide) (by decide) (by decide) hUnp fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl, ite_eq_right (by decide : sfCbWitCtx ≠ 0#64)]
    exact ⟨0#32, _, by unfold lkSfCtxMem at hm1; fperm hm1, fun _ _ => Or.inl rfl⟩
  · rw [ite_eq_right htc0]
    simp only [show (100#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at hm1
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hEr := sfCb_erase_ins_eq ext0 (cap := cap) hExtN
    have hmemLk : lk_tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistW
    have hmemLn : lean__tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistW
    dsimp only [sfAsmCallSpec]
    refine sfAssemblyFullEnv_of_fullRec Ψ0 witCbBotAlgEnv (k := 2) (fn := lk_tc_whnf)
      (lkTcFullRecMod_mem_core hmemLk) ?_
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_whnf) hmemLk ?_
    dsimp only [lkTcCoreStepEnv, lkTcWhnfSpec, cWrapExpE]
    refine ⟨sfuWitSt, _, by unfold lkTypeCheckerMem at hm1; fperm hm1,
      sfuWitRt, _, by fperm hm1, ?_⟩
    refine cCall_fullRec_fn (j := 1) (Nat.le_refl 1) (lkTcFullRecMod_mem_core hmemLn) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf) hmemLn ?_
    dsimp only [lkTcCoreStepEnv, leanTcWhnfSpec, mRd32, cTag, cInc]
    refine ⟨0#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm1; fperm hm1, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine cCall_fullRec_ext hExTag ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.tag_has
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hEns]; decide)]
    obtain ⟨Ro, hRo⟩ := sfCb_twoZoneExt_extract_obj hH_pSort (by fperm hm1)
    unfold LkHeapObj.atPtr at hRo
    refine ⟨witCbSort0Obj.hdr, _, by fperm hRo, ?_⟩
    rw [show witCbSort0Obj.hdr.tag.setWidth 32 = 3#32 by decide,
      ite_eq_left (Or.inr (Or.inl rfl))]
    refine cCall_fullRec_ext hExInc ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.inc_has
    refine lkTwoZoneExt_inc_step (by fperm hm1) (Or.inr (Or.inr ⟨witCbSort0Obj, hH_pSort⟩))
      fun m2 hm2 => ?_
    simp only [Bool.true_eq_false, ↓reduceIte]
    refine cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ0 witCbBotAlgEnv ?_)
    exact witInd_post_u64_clean (le := 0#32) (pad := 0#32) (F := buf3Mem) htc0 h120 hfit
      (AllocMap.insert_self _ _ _)
      (by
        rw [hEr]
        exact fun q c hq mF hmF => witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate
          List.length_replicate List.length_replicate q c hq mF
          (by dsimp only [buf3Mem, witIndBuf3Mem] at hmF; fperm hmF))
      (by fperm hm2) fun _ _ => Or.inr rfl

private theorem witInd_exec_infer (Ψ0 : CodeSpecEnv)
    {pNm pSort pMapBuf pIoBuf pPsetBuf : BitVec 64} {H : LkHeapMap} {m0 : Mem 64}
    (hEns : isTaggedScalar pSort = false) (hM0 : pMapBuf ≠ 0#64)
    (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64) (hH_pSort : H pSort = some witCbSort0Obj)
    (htcH : LkHeapTcWf 16 H) (hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hRcBnd : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hUnp : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf) m0) :
    sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv "lk_sf_ind_infer" [i64, i64, i64, i32, i64] [i64]
      (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
      (fun (r, ()) _ => r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H', LiveExprIn H' r (.sort (.succ .zero))))
      (fun _ _ _ _ => False) := by
  let ext0 := witIndExt0 pMapBuf pIoBuf pPsetBuf
  let buf3Mem := witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  have hAll := sfIndCbEnv_has_all_6_ind_callbacks sfIndWitRo Ψ0 witCbBotAlgEnv
  have hExDec : Extern.mk "lk_dec" ty2 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  apply hAll.2.2.1; dsimp only [lkSfIndUnarySpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt)
    (envP := sfuWitEnvP) (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks)
    (mrd := 100#64) (fuel := 100#64) (le := 0#32) (pad := 0#32) (F := buf3Mem)
    (by decide) (by decide) (by decide) hUnp fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl, ite_eq_right (by decide : sfCbWitCtx ≠ 0#64)]
    exact ⟨0#32, _, by unfold lkSfCtxMem at hm1; fperm hm1, fun _ _ => Or.inl rfl⟩
  · rw [ite_eq_right htc0]
    simp only [show (100#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at hm1
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hEr := sfCb_erase_ins_eq ext0 (cap := cap) hExtN
    let Fio : Mem 64 → Prop :=
      region (tc + 120#64) (cap - 120) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      witIndBaseTail pNm
    have hFrTc : ∀ (ec : BitVec 32), LkExtFramed (ext0.insert tc cap)
        (lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 1#64 100#64 99#64
           ec 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 ⋆
         cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
         cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
         lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ Fio) := by
      intro ec q c hq mF hmF
      by_cases hqt : q = tc
      · subst q
        exact sep_mem_of_left (by unfold lkTypeCheckerMem at hmF; fperm hmF :
          (cell64 tc sfuWitSt ⋆ _) mF) (fun _ => cell64_mem_base)
      · simp only [AllocMap.insert, hqt, ↓reduceIte] at hq
        exact sep_mem_of_left (by dsimp only [Fio] at hmF; fperm hmF :
          ((cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
            cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
            cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
            lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
            lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
            lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
            lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
            lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
            witIndBaseTail pNm) ⋆ _) mF)
          (witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate
            List.length_replicate q c hq)
    have hmemLkI : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistW
    have hmemLnI : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistW
    have hmemInf : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]; mlistW
    dsimp only [sfAsmCallSpec]
    refine sfAssemblyFullEnv_of_fullRec Ψ0 witCbBotAlgEnv (k := 3) (fn := lk_tc_infer)
      (lkTcFullRecMod_mem_core hmemLkI) ?_
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_infer) hmemLkI ?_
    dsimp only [lkTcCoreStepEnv, lkTcInferSpec, cWrapExpE]
    refine ⟨sfuWitSt, _, by unfold lkTypeCheckerMem at hm1; fperm hm1,
      sfuWitRt, _, by fperm hm1, ?_⟩
    refine cCall_fullRec_fn (j := 2) (Nat.le_refl 2) (lkTcFullRecMod_mem_core hmemLnI) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer) hmemLnI ?_
    dsimp only [lkTcCoreStepEnv, leanTcInferSpec]
    refine cCall_fullRec_fn (j := 1) (Nat.le_refl 1) (lkTcFullRecMod_mem_core hmemInf) ?_
    refine sfCb_infer_sort0_step1 (io := true) (rt := sfuWitRt) (st := sfuWitSt)
      (envP := sfuWitEnvP) (mrd := 100#64) (fuel := 100#64)
      (entries := pIoBuf) (cap := 4#64)
      (es := List.replicate 4 LkExprMapEntryVal.empty) (allocCap := 96) (F := Fio)
      (by decide) (by decide) (by decide) (by decide) (fun h => by cases h)
      htcH hcs0H hRcBnd hH_pSort hEns ⟨rfl, rfl⟩ rfl hLiveSort
      (fun _ _ => ⟨by simp, by decide⟩)
      (fun e he => by simp [LkExprMapEntryVal.empty] at he; subst he; rfl)
      (by rw [ite_eq_left rfl]; exact hFrTc 0#32)
      (by rw [ite_eq_left rfl]; dsimp only [Fio, buf3Mem, witIndBuf3Mem] at hm1 ⊢; fperm hm1)
      (fun errC dn H' mE hec hdn hmE => by
        rw [ite_eq_left rfl] at hmE; simp only [↓reduceIte]
        dsimp only [mTcEnsureErr, mRd32]
        refine ⟨errC, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmE; fperm hmE, ?_⟩
        rw [ite_eq_right (fun h => hec h.1)]
        exact witInd_post_u64_err (F := buf3Mem) htc0 h120 hfit hec (AllocMap.insert_self _ _ _) hdn
          (fun leW => by
            rw [hEr]; exact fun q c hq mF hmF =>
              witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate
                List.length_replicate q c hq mF
                (by dsimp only [buf3Mem, witIndBuf3Mem] at hmF; fperm hmF))
          (by dsimp only [Fio, buf3Mem, witIndBuf3Mem] at hmE ⊢; fperm hmE) fun _ => Or.inl rfl)
      (fun mE hmE => by
        rw [ite_eq_left rfl] at hmE; simp only [↓reduceIte]
        dsimp only [mTcEnsureErr, mRd32]
        refine ⟨15#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmE; fperm hmE, ?_⟩
        rw [ite_eq_right (by decide :
          ¬ ((15#32 : BitVec 32) = 0#32 ∧ (15#32 : BitVec 32) ≠ 0#32))]
        exact witInd_post_u64_err (errC := 15#32) (le := 0#32) (pad := 0#32) (F := buf3Mem)
          htc0 h120 hfit (by decide)
          (AllocMap.insert_self _ _ _) (Or.inl ⟨Or.inl rfl, rfl⟩)
          (fun leW => by
            rw [hEr]; exact fun q c hq mF hmF =>
              witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate
                List.length_replicate q c hq mF
                (by dsimp only [buf3Mem, witIndBuf3Mem] at hmF; fperm hmF))
          (by dsimp only [Fio, buf3Mem, witIndBuf3Mem] at hmE ⊢; fperm hmE) fun _ => Or.inl rfl)
      (fun su tOk capS capT m7 hsu0 hsuNs hsuNe1 hHsuN
        ht0 htNs htNeSu hHtN hCsS hCsT hm7Ext => ?_)
    refine witInd_sort0_map_insert4 (io := true) hI0 htcH hNoMData hcs0H hH_pSort hLiveSort
      hsu0 hsuNs hHsuN htNeSu hHtN hCsS hCsT
      (by rw [ite_eq_left rfl]; exact hFrTc 15#32) hm7Ext
      (fun H' mE _ hmE => by
        rw [ite_eq_left rfl] at hmE; simp only [↓reduceIte]
        dsimp only [mTcEnsureErr, mRd32]
        refine ⟨15#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmE; fperm hmE, ?_⟩
        rw [ite_eq_right (by decide :
          ¬ ((15#32 : BitVec 32) = 0#32 ∧ (15#32 : BitVec 32) ≠ 0#32))]
        exact witInd_post_u64_err (errC := 15#32) (le := 0#32) (pad := 0#32) (F := buf3Mem)
          htc0 h120 hfit (by decide)
          (AllocMap.insert_self _ _ _) (Or.inl ⟨Or.inl rfl, rfl⟩)
          (fun leW => by
            rw [hEr]; exact fun q c hq mF hmF =>
              witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate
                List.length_replicate q c hq mF
                (by dsimp only [buf3Mem, witIndBuf3Mem] at hmF; fperm hmF))
          (by dsimp only [Fio, buf3Mem, witIndBuf3Mem] at hmE ⊢; fperm hmE) fun _ => Or.inl rfl)
      (fun esI' m12 hLenI hm12 => by
        rw [ite_eq_left rfl] at hm12; simp only [Bool.true_eq_false, ↓reduceIte]
        refine cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ0 witCbBotAlgEnv ?_)
        exact witInd_post_u64_clean (le := 0#32)
          (F := lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
            lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 1#64 ⋆
            lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆
            lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
            lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
            witIndBaseTail pNm)
          htc0 h120 hfit (AllocMap.insert_self _ _ _)
          (by rw [hEr]; exact fun q c hq mF hmF =>
              witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate hLenI List.length_replicate
                q c hq mF (by fperm hmF))
          (by dsimp only [Fio] at hm12; fperm hm12)
          fun _ _ => Or.inr ⟨ht0, _,
            witInd_liveSort1 (capS := capS) (capT := capT)
              hH_pSort hsu0 hsuNs hHsuN ht0 htNs htNeSu hHtN⟩)

private theorem witInd_exec_check (Ψ0 : CodeSpecEnv)
    {pNm pSort pMapBuf pIoBuf pPsetBuf : BitVec 64} {H : LkHeapMap} {m0 : Mem 64}
    (hEns : isTaggedScalar pSort = false) (hM0 : pMapBuf ≠ 0#64)
    (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64) (hH_pSort : H pSort = some witCbSort0Obj)
    (htcH : LkHeapTcWf 16 H) (hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hRcBnd : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hUnp : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf) m0) :
    sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv "lk_sf_ind_check" [i64, i64, i64, i32, i64, i64] [i64]
      (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, 1#64, ()) m0
      (fun (r, ()) _ => r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H', LiveExprIn H' r (.sort (.succ .zero))))
      (fun _ _ _ _ => False) := by
  let ext0 := witIndExt0 pMapBuf pIoBuf pPsetBuf
  let buf3Mem := witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  have hAll := sfIndCbEnv_has_all_6_ind_callbacks sfIndWitRo Ψ0 witCbBotAlgEnv
  apply hAll.2.2.2.1; dsimp only [lkSfIndCheckSpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt)
    (envP := sfuWitEnvP) (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks)
    (mrd := 100#64) (fuel := 100#64) (le := 0#32) (pad := 0#32) (F := buf3Mem)
    (by decide) (by decide) (by decide) hUnp fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl, ite_eq_right (by decide : sfCbWitCtx ≠ 0#64)]
    exact ⟨0#32, _, by unfold lkSfCtxMem at hm1; fperm hm1, fun _ _ => Or.inl rfl⟩
  · rw [ite_eq_right htc0]
    simp only [show (100#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at hm1
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hEr := sfCb_erase_ins_eq ext0 (cap := cap) hExtN
    let Fchk : Mem 64 → Prop :=
      region (tc + 120#64) (cap - 120) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      witIndBaseTail pNm
    refine sfCb_exec_tc_check_sort0 (rt := sfuWitRt) (st := sfuWitSt)
      (envP := sfuWitEnvP) (envVer := 0#64) (tc := tc) (hooks := sfuWitHooks) (safety := 1#32)
      (mrd := 100#64) (fuel := 100#64) (ext := ext0.insert tc cap)
      (F := Fchk) (X := fun _ _ _ _ => False)
      (by decide) (by decide) hM0 (by decide) (by decide)
      htcH hcs0H hRcBnd hNoMData hH_pSort hEns ⟨rfl, rfl⟩ rfl hLiveSort
      (fun errW recW mrdW fuelW lpW dnW q c hq mF hmF => by
        by_cases hqt : q = tc
        · subst q
          exact sep_mem_of_left (by unfold lkTypeCheckerMem at hmF; fperm hmF :
            (cell64 tc sfuWitSt ⋆ _) mF) (fun _ => cell64_mem_base)
        · simp only [AllocMap.insert, hqt, ↓reduceIte] at hq
          exact sep_mem_of_left (by dsimp only [Fchk] at hmF; fperm hmF :
            ((cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
              cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
              cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
              lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
              lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
              lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
              lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
              lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
              lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
              lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
              witIndBaseTail pNm) ⋆ _) mF)
            (witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate
              List.length_replicate q c hq))
      (by dsimp only [Fchk, buf3Mem, witIndBuf3Mem] at hm1 ⊢; fperm hm1)
      (fun errC dn H' mE hec hdn hmE => by
        have hFrE : ∀ leW, LkExtFramed ((ext0.insert tc cap).erase tc)
            (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
             cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
             cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
             lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 leW 0#32 ⋆ buf3Mem) :=
          fun leW => by
            rw [hEr]; exact fun q c hq mF hmF =>
              witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate
                List.length_replicate q c hq mF
                (by dsimp only [buf3Mem, witIndBuf3Mem] at hmF; fperm hmF)
        rcases hdn with ⟨h1, _⟩ | h2
        · exact witInd_post_u64_err (H0 := H') (F := buf3Mem) htc0 h120 hfit hec
            (AllocMap.insert_self _ _ _) (Or.inl ⟨h1, rfl⟩) hFrE
            (by dsimp only [Fchk, buf3Mem, witIndBuf3Mem] at hmE ⊢; fperm hmE) fun _ => Or.inl rfl
        · exact witInd_post_u64_err (H0 := H) (F := buf3Mem) htc0 h120 hfit hec
            (AllocMap.insert_self _ _ _) (Or.inr h2) hFrE
            (by dsimp only [Fchk, buf3Mem, witIndBuf3Mem] at hmE ⊢; fperm hmE) fun _ => Or.inl rfl)
      (fun su tOk capS capT dst esM' mE hsu0 hsuNs _ hHsuN ht0 htNs htNeSu hHtN _ _ _ hesM hmE =>
        let hLenM : esM'.length = 4 := by rw [hesM, List.length_set, List.length_replicate]
        witInd_post_u64_clean (le := 0#32)
          (F := lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
            lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆
            lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
            lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
            lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
            witIndBaseTail pNm)
          htc0 h120 hfit (AllocMap.insert_self _ _ _)
          (by rw [hEr]; exact fun q c hq mF hmF =>
              witInd_extFr_3buf hM0 hI0 hQ0 hLenM
                List.length_replicate List.length_replicate q c hq mF (by fperm hmF))
          (by dsimp only [Fchk] at hmE; fperm hmE)
          fun _ _ => Or.inr ⟨ht0, _,
            witInd_liveSort1 (capS := capS) (capT := capT)
              hH_pSort hsu0 hsuNs hHsuN ht0 htNs htNeSu hHtN⟩)

private theorem witInd_exec_ensure_sort (Ψ0 : CodeSpecEnv)
    {pNm pSort pMapBuf pIoBuf pPsetBuf : BitVec 64} {H : LkHeapMap} {m0 : Mem 64}
    (hEns : isTaggedScalar pSort = false) (hM0 : pMapBuf ≠ 0#64)
    (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64) (hH_pSort : H pSort = some witCbSort0Obj)
    (hUnp : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf) m0) :
    sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv "lk_sf_ind_ensure_sort" [i64, i64, i64, i32, i64] [i64]
      (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
      (fun (r, ()) _ => r = 0#64 ∨ r = pSort) (fun _ _ _ _ => False) := by
  let ext0 := witIndExt0 pMapBuf pIoBuf pPsetBuf
  let buf3Mem := witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  have hAll := sfIndCbEnv_has_all_6_ind_callbacks sfIndWitRo Ψ0 witCbBotAlgEnv
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ0
  have hExTag : Extern.mk "lk_obj_tag" ty1 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  have hExInc : Extern.mk "lk_inc" ty1 [] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  have hExDec : Extern.mk "lk_dec" ty2 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  apply hAll.2.2.2.2.1; dsimp only [lkSfIndEnsureSortSpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt)
    (envP := sfuWitEnvP) (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks)
    (mrd := 100#64) (fuel := 100#64) (le := 0#32) (pad := 0#32) (F := buf3Mem)
    (by decide) (by decide) (by decide) hUnp fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl, ite_eq_right (by decide : sfCbWitCtx ≠ 0#64)]
    exact ⟨0#32, _, by unfold lkSfCtxMem at hm1; fperm hm1, fun _ _ => Or.inl rfl⟩
  · rw [ite_eq_right htc0]
    simp only [show (100#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at hm1
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hEr := sfCb_erase_ins_eq ext0 (cap := cap) hExtN
    have hmemLk : lk_tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistW
    have hmemS : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistW
    have hmemLn : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]; mlistW
    dsimp only [sfAsmCallSpec]
    refine sfAssemblyFullEnv_of_fullRec Ψ0 witCbBotAlgEnv (k := 3) (fn := lk_tc_ensure_sort)
      (lkTcFullRecMod_mem_core hmemLk) ?_
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort) hmemLk ?_
    dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec, cWrapExpE]
    refine ⟨sfuWitSt, _, by unfold lkTypeCheckerMem at hm1; fperm hm1,
      sfuWitRt, _, by fperm hm1, ?_⟩
    refine cCall_fullRec_fn (j := 2) (Nat.le_refl 2) (lkTcFullRecMod_mem_core hmemS) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort) hmemS ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
    refine cCall_fullRec_fn (j := 1) (Nat.le_refl 1) (lkTcFullRecMod_mem_core hmemLn) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort_core) hmemLn ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureSortCoreSpec, cTag, cInc]
    refine cCall_fullRec_ext hExTag ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.tag_has
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hEns]; decide)]
    obtain ⟨Ro, hRo⟩ := sfCb_twoZoneExt_extract_obj hH_pSort (by fperm hm1)
    unfold LkHeapObj.atPtr at hRo
    refine ⟨witCbSort0Obj.hdr, _, by fperm hRo, ?_⟩
    rw [show witCbSort0Obj.hdr.tag.setWidth 32 = 3#32 by decide, ite_eq_left rfl]
    refine cCall_fullRec_ext hExInc ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.inc_has
    refine lkTwoZoneExt_inc_step (by fperm hm1) (Or.inr (Or.inr ⟨witCbSort0Obj, hH_pSort⟩))
      fun m2 hm2 => ?_
    simp only [Bool.true_eq_false, ↓reduceIte]
    refine cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ0 witCbBotAlgEnv ?_)
    exact witInd_post_u64_clean (le := 0#32) (pad := 0#32) (F := buf3Mem) htc0 h120 hfit
      (AllocMap.insert_self _ _ _)
      (by
        rw [hEr]
        exact fun q c hq mF hmF => witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate
          List.length_replicate List.length_replicate q c hq mF
          (by dsimp only [buf3Mem, witIndBuf3Mem] at hmF; fperm hmF))
      (by fperm hm2) fun _ _ => Or.inr rfl

private theorem witInd_exec_ensure_type (Ψ0 : CodeSpecEnv)
    {pNm pSort pMapBuf pIoBuf pPsetBuf : BitVec 64} {H : LkHeapMap} {m0 : Mem 64}
    (hEns : isTaggedScalar pSort = false) (hM0 : pMapBuf ≠ 0#64)
    (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64) (hH_pSort : H pSort = some witCbSort0Obj)
    (htcH : LkHeapTcWf 16 H) (hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hRcBnd : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hUnp : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf) m0) :
    sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv "lk_sf_ind_ensure_type" [i64, i64, i64, i32, i64] [i64]
      (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
      (fun (r, ()) _ => r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H', LiveExprIn H' r (.sort (.succ .zero))))
      (fun _ _ _ _ => False) := by
  let ext0 := witIndExt0 pMapBuf pIoBuf pPsetBuf
  let buf3Mem := witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  have hAll := sfIndCbEnv_has_all_6_ind_callbacks sfIndWitRo Ψ0 witCbBotAlgEnv
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ0
  have hExTag : Extern.mk "lk_obj_tag" ty1 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  have hExInc : Extern.mk "lk_inc" ty1 [] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  have hExDec : Extern.mk "lk_dec" ty2 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistW
  apply hAll.2.2.2.2.2.1; dsimp only [lkSfIndUnarySpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt)
    (envP := sfuWitEnvP) (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks)
    (mrd := 100#64) (fuel := 100#64) (le := 0#32) (pad := 0#32) (F := buf3Mem)
    (by decide) (by decide) (by decide) hUnp fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl, ite_eq_right (by decide : sfCbWitCtx ≠ 0#64)]
    exact ⟨0#32, _, by unfold lkSfCtxMem at hm1; fperm hm1, fun _ _ => Or.inl rfl⟩
  · rw [ite_eq_right htc0]
    simp only [show (100#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at hm1
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hEr := sfCb_erase_ins_eq ext0 (cap := cap) hExtN
    let Fio : Mem 64 → Prop :=
      region (tc + 120#64) (cap - 120) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      witIndBaseTail pNm
    have hFrTc : ∀ (ec : BitVec 32), LkExtFramed (ext0.insert tc cap)
        (lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 1#64 100#64 99#64
           ec 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 ⋆
         cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
         cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
         lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ Fio) := by
      intro ec q c hq mF hmF
      by_cases hqt : q = tc
      · subst q
        exact sep_mem_of_left (by unfold lkTypeCheckerMem at hmF; fperm hmF :
          (cell64 tc sfuWitSt ⋆ _) mF) (fun _ => cell64_mem_base)
      · simp only [AllocMap.insert, hqt, ↓reduceIte] at hq
        exact sep_mem_of_left (by dsimp only [Fio] at hmF; fperm hmF :
          ((cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
            cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
            cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
            lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
            lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
            lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
            lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
            lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
            witIndBaseTail pNm) ⋆ _) mF)
          (witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate
            List.length_replicate q c hq)
    have hmemLkET : lk_tc_ensure_type ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistW
    have hmemLnET : lean__tc_ensure_type ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]; mlistW
    have hmemLkI : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistW
    have hmemLnI : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistW
    have hmemInf : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]; mlistW
    have hmemEsC : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]; mlistW
    have hUnw : ∀ {onOk : BitVec 64 → Mem 64 → Prop} {errC : BitVec 32} {dn : BitVec 64}
        {H' H0 : LkHeapMap} {mE : Mem 64},
        errC ≠ 0#32 →
        (((dn = 0#64 ∨ isTaggedScalar dn = true) ∧ H' = H0) ∨
         (∃ oU, H0 dn = some oU ∧ H' = H0.incAtN dn 1 ∧
            0 < oU.hdr.rc.toNat ∧ oU.hdr.rc.toNat < 100)) →
        (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty (ext0.insert tc cap) ⋆
         (lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 99#64
            errC 0#32 0#64 0#64 dn sfuWitHooks 134217728#64 ⋆
          cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
          cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
          cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
          lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ Fio)) mE →
        mTcEnsureErr (lkTcFullStepPrev (sfAssemblyExtEnv Ψ0 witCbBotAlgEnv) 2) tc errC
          (fun mE1 => mAdoptTcRes (lkTcFullStepPrev (sfAssemblyExtEnv Ψ0 witCbBotAlgEnv) 3)
            sfuWitRt tc 0#64
            (fun ec mE2 => mTcEnsureErr (lkTcFullStepPrev (sfAssemblyExtEnv Ψ0 witCbBotAlgEnv) 4)
              tc ec (fun mE3 => lkSfIndPostU64Spec sfCbFreeTcSpec sfCbWitCtx tc 0#64 mE3
                (fun (r, ()) _ => r = 0#64 ∨
                  (r ≠ 0#64 ∧ ∃ H', LiveExprIn H' r (.sort (.succ .zero))))) mE2)
            onOk mE1) mE := fun {_ errC _ _ _ _} hec hdn hmE => by
      dsimp only [mTcEnsureErr, mAdoptTcRes, mRd32]
      refine ⟨errC, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmE; fperm hmE, ?_⟩
      rw [ite_eq_right (fun h => hec h.1)]
      refine ⟨errC, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmE; fperm hmE, ?_⟩
      simp only [ne_eq, hec, not_false_eq_true, ↓reduceIte]
      refine ⟨errC, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmE; fperm hmE, ?_⟩
      rw [ite_eq_right (fun h => hec h.1)]
      exact witInd_post_u64_err (F := buf3Mem) htc0 h120 hfit hec (AllocMap.insert_self _ _ _) hdn
        (fun leW => by
          rw [hEr]; exact fun q c hq mF hmF =>
            witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate
              List.length_replicate q c hq mF
              (by dsimp only [buf3Mem, witIndBuf3Mem] at hmF; fperm hmF))
        (by dsimp only [Fio, buf3Mem, witIndBuf3Mem] at hmE ⊢; fperm hmE) fun _ => Or.inl rfl
    dsimp only [sfAsmCallSpec]
    refine sfAssemblyFullEnv_of_fullRec Ψ0 witCbBotAlgEnv (k := 5) (fn := lk_tc_ensure_type)
      (lkTcFullRecMod_mem_core hmemLkET) ?_
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_type) hmemLkET ?_
    dsimp only [lkTcCoreStepEnv, lkTcEnsureTypeSpec, cWrapExpE]
    refine ⟨sfuWitSt, _, by unfold lkTypeCheckerMem at hm1; fperm hm1,
      sfuWitRt, _, by fperm hm1, ?_⟩
    refine cCall_fullRec_fn (j := 4) (Nat.le_refl 4) (lkTcFullRecMod_mem_core hmemLnET) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_type) hmemLnET ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureTypeSpec]
    refine cCall_fullRec_fn (j := 3) (Nat.le_refl 3) (lkTcFullRecMod_mem_core hmemLkI) ?_
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_infer) hmemLkI ?_
    dsimp only [lkTcCoreStepEnv, lkTcInferSpec, cWrapExpE]
    refine ⟨sfuWitSt, _, by unfold lkTypeCheckerMem at hm1; fperm hm1,
      sfuWitRt, _, by fperm hm1, ?_⟩
    refine cCall_fullRec_fn (j := 2) (Nat.le_refl 2) (lkTcFullRecMod_mem_core hmemLnI) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer) hmemLnI ?_
    dsimp only [lkTcCoreStepEnv, leanTcInferSpec]
    refine cCall_fullRec_fn (j := 1) (Nat.le_refl 1) (lkTcFullRecMod_mem_core hmemInf) ?_
    refine sfCb_infer_sort0_step1 (io := true) (rt := sfuWitRt) (st := sfuWitSt)
      (envP := sfuWitEnvP) (mrd := 100#64) (fuel := 100#64)
      (entries := pIoBuf) (cap := 4#64)
      (es := List.replicate 4 LkExprMapEntryVal.empty) (allocCap := 96) (F := Fio)
      (by decide) (by decide) (by decide) (by decide) (fun h => by cases h)
      htcH hcs0H hRcBnd hH_pSort hEns ⟨rfl, rfl⟩ rfl hLiveSort
      (fun _ _ => ⟨by simp, by decide⟩)
      (fun e he => by simp [LkExprMapEntryVal.empty] at he; subst he; rfl)
      (by rw [ite_eq_left rfl]; exact hFrTc 0#32)
      (by rw [ite_eq_left rfl]; dsimp only [Fio, buf3Mem, witIndBuf3Mem] at hm1 ⊢; fperm hm1)
      (fun errC dn H' mE hec hdn hmE => by
        rw [ite_eq_left rfl] at hmE; simp only [↓reduceIte]; exact hUnw hec hdn hmE)
      (fun mE hmE => by
        rw [ite_eq_left rfl] at hmE; simp only [↓reduceIte]
        exact hUnw (by decide) (Or.inl ⟨Or.inl rfl, rfl⟩) hmE)
      (fun su tOk capS capT m7 hsu0 hsuNs hsuNe1 hHsuN
        ht0 htNs htNeSu hHtN hCsS hCsT hm7Ext => ?_)
    refine witInd_sort0_map_insert4 (io := true) hI0 htcH hNoMData hcs0H hH_pSort hLiveSort
      hsu0 hsuNs hHsuN htNeSu hHtN hCsS hCsT
      (by rw [ite_eq_left rfl]; exact hFrTc 15#32) hm7Ext
      (fun H' mE _ hmE => by
        rw [ite_eq_left rfl] at hmE; simp only [↓reduceIte]
        exact hUnw (by decide) (Or.inl ⟨Or.inl rfl, rfl⟩) hmE)
      (fun esI' m12 hLenI hm12 => ?_)
    rw [ite_eq_left rfl] at hm12; simp only [Bool.true_eq_false, ↓reduceIte]
    refine cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ0 witCbBotAlgEnv ?_)
    dsimp only [mAdoptTcRes, mRd32]
    refine ⟨0#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm12; fperm hm12, ?_⟩
    rw [ite_eq_right (fun h => h rfl), ite_eq_right ht0]
    let oS : LkHeapObj :=
      ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
    let oT : LkHeapObj :=
      ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
    let H2 := (H.insert su oS).insert tOk oT
    let H3 := (H2.incAtN pSort 1).incAtN tOk 1
    have htNeSort : tOk ≠ pSort := fun h => by rw [h, hH_pSort] at hHtN; cases hHtN
    have hsuNeSort : su ≠ pSort := fun h => by rw [h, hH_pSort] at hHsuN; cases hHsuN
    have hH2t : H2 tOk = some oT := by simp [H2, LkHeapMap.insert]
    have hH2sort : H2 pSort = some witCbSort0Obj := by
      simp [H2, LkHeapMap.insert, Ne.symm hsuNeSort, Ne.symm htNeSort, hH_pSort]
    have hIncEq : ∀ (M : LkHeapMap) (p : BitVec 64) (o : LkHeapObj), M p = some o →
        M.incAtN p 1 = M.insert p { o with hdr := lkIncRcN o.hdr 1 } := fun M p o h => by
      unfold LkHeapMap.incAtN; rw [h]
    have hH2p_t : (H2.incAtN pSort 1) tOk = some oT := by
      rw [hIncEq H2 pSort witCbSort0Obj hH2sort]; simp [LkHeapMap.insert, htNeSort, hH2t]
    have hH3t : H3 tOk = some { oT with hdr := lkIncRcN oT.hdr 1 } := by
      dsimp only [H3]; rw [hIncEq _ tOk oT hH2p_t]; simp [LkHeapMap.insert]
    refine cCall_fullRec_fn (j := 1) (by decide) (lkTcFullRecMod_mem_core hmemEsC) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort_core) hmemEsC ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureSortCoreSpec, cTag, cInc]
    obtain ⟨Rt12, hRt12⟩ := sfCb_twoZoneExt_extract_obj hH3t hm12
    unfold LkHeapObj.atPtr at hRt12
    refine cCall_fullRec_ext hExTag ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.tag_has
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [htNs]; decide)]
    refine ⟨lkIncRcN oT.hdr 1, _, by fperm hRt12, ?_⟩
    have hTag3 : (lkIncRcN oT.hdr 1).tag.setWidth 32 = 3#32 := by
      simp [oT, lkIncRcN, lkMkCtorHdr]
    rw [hTag3, ite_eq_left rfl]
    refine cCall_fullRec_ext hExInc ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.inc_has
    refine lkTwoZoneExt_inc_step hm12 (Or.inr (Or.inr ⟨_, hH3t⟩)) fun m13 hm13 => ?_
    dsimp only [cDec]
    refine cCall_fullRec_ext hExDec ?_
    apply sfAssemblyCore_lift_ext hC.hDecExt
    have hH4t : (H3.incAtN tOk 1) tOk =
        some { oT with hdr := lkIncRcN (lkIncRcN oT.hdr 1) 1 } := by
      rw [hIncEq H3 tOk _ hH3t]; simp [LkHeapMap.insert]
    let F13 : Mem 64 → Prop :=
      lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 99#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 1#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆ Fio
    refine Or.inr ⟨H3.incAtN tOk 1, LkPersistMap.empty, ext0.insert tc cap, F13,
      (fun q c hq mF hmF => by
        by_cases hqt : q = tc
        · subst q
          exact sep_mem_of_left (by dsimp only [F13] at hmF; unfold lkTypeCheckerMem at hmF
                                    fperm hmF : (cell64 tc sfuWitSt ⋆ _) mF)
            (fun _ => cell64_mem_base)
        · simp only [AllocMap.insert, hqt, ↓reduceIte] at hq
          exact sep_mem_of_left (by dsimp only [F13, Fio] at hmF; fperm hmF :
            ((cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
              cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
              cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
              lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
              lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
              lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
              lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 1#64 ⋆
              lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆
              lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
              lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
              witIndBaseTail pNm) ⋆ _) mF)
            (witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate hLenI
              List.length_replicate q c hq)),
      hm13, Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨_, hH4t,
        by simp [oT, lkIncRcN, lkMkCtorHdr, lkRcIsLastRef]; decide⟩), fun m14 hm14 => ?_⟩)⟩
    simp only [Bool.true_eq_false, ↓reduceIte]
    refine cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ0 witCbBotAlgEnv ?_)
    exact witInd_post_u64_clean (le := 0#32)
      (F := lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
        lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
        lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 1#64 ⋆
        lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆
        lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
        lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
        witIndBaseTail pNm)
      htc0 h120 hfit (AllocMap.insert_self _ _ _)
      (by rw [hEr]; exact fun q c hq mF hmF =>
          witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate hLenI List.length_replicate
            q c hq mF (by fperm hmF))
      (by dsimp only [F13, Fio] at hm14; fperm hm14)
      fun _ _ => Or.inr ⟨ht0, _,
        witInd_liveSort1 (capS := capS) (capT := capT)
          hH_pSort hsu0 hsuNs hHsuN ht0 htNs htNeSu hHtN⟩

private theorem witInd_exec_is_def_eq (Ψ0 : CodeSpecEnv)
    {pNm pSort pMapBuf pIoBuf pPsetBuf : BitVec 64} {H : LkHeapMap} {m0 : Mem 64}
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (htcH : LkHeapTcWf 16 H) (hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hQDisj : LkBufDisjH H pPsetBuf) (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hUnp : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf) m0) :
    sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv "lk_sf_ind_is_def_eq"
      [i64, i64, i64, i32, i64, i64] [i32]
      (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, pSort, ()) m0
      (fun (r, ()) _ => r = 1#32 ∨ r = 2#32) (fun _ _ _ _ => False) := by
  let ext0 := witIndExt0 pMapBuf pIoBuf pPsetBuf
  let buf3Mem := witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  have hAll := sfIndCbEnv_has_all_6_ind_callbacks sfIndWitRo Ψ0 witCbBotAlgEnv
  apply hAll.2.2.2.2.2.2; dsimp only [lkSfIndIsDefEqSpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt)
    (envP := sfuWitEnvP) (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks)
    (mrd := 100#64) (fuel := 100#64) (le := 0#32) (pad := 0#32) (F := buf3Mem)
    (by decide) (by decide) (by decide) hUnp fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl, ite_eq_right (by decide : sfCbWitCtx ≠ 0#64)]
    exact ⟨0#32, _, by unfold lkSfCtxMem at hm1; fperm hm1, fun _ _ => Or.inr rfl⟩
  · rw [ite_eq_right htc0]
    simp only [show (100#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at hm1
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hEr := sfCb_erase_ins_eq ext0 (cap := cap) hExtN
    let Fdeq : Mem 64 → Prop :=
      region (tc + 120#64) (cap - 120) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      witIndBaseTail pNm
    have hExtQ : (ext0.insert tc cap) pPsetBuf = some 128 := by
      have hne : pPsetBuf ≠ tc := fun h => by
        subst h; simp at hExtN
      rw [AllocMap.insert_ne _ hne]; simp [ext0]
    refine sfCb_exec_isDefEq_refl_pset4 (rt := sfuWitRt) (st := sfuWitSt)
      (envP := sfuWitEnvP) (mrd := 100#64) (fuel := 100#64) (F := Fdeq)
      (by decide) hQ0 (by decide) (by decide) htcH hcs0H hLiveSort hQDisj hExtQ
      (by dsimp only [Fdeq, buf3Mem, witIndBuf3Mem] at hm1 ⊢; fperm hm1)
      (fun m2 hm2 => by
        refine ⟨15#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm2; fperm hm2, ?_⟩
        rw [ite_eq_left (by decide : (15#32 : BitVec 32) ≠ 0#32)]
        refine ⟨0#32, _, by dsimp only [Fdeq] at hm2; unfold lkSfCtxMem at hm2; fperm hm2, ?_⟩
        rw [ite_eq_left (Or.inr rfl)]; intro m3 hm3
        exact sfCb_free_tc_twoZoneExt (rt := sfuWitRt) (st := sfuWitSt)
          (X := fun _ _ _ _ => False)
          (F := lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64
              (lkSfTcErrToAdErr 15#32) 0#32 ⋆
            cell64 (sfuWitSt + 8#64) 0#64 ⋆ cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆
            cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
            cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
            lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
            lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
            lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
            lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
            witIndBaseTail pNm)
          htc0 h120 hfit (AllocMap.insert_self _ _ _)
          (by rw [hEr]; exact fun q c hq mF hmF =>
              witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate
                List.length_replicate q c hq mF (by fperm hmF))
          (by unfold lkSfCtxMem; fperm hm3) fun _ _ => Or.inr rfl)
      (fun len' esP' _ m2 _ hLenP _ hm2 => by
        refine ⟨0#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm2; fperm hm2, ?_⟩
        rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
        exact sfCb_free_tc_twoZoneExt (rt := sfuWitRt) (st := sfuWitSt)
          (X := fun _ _ _ _ => False)
          (F := lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
            cell64 (sfuWitSt + 8#64) 0#64 ⋆ cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆
            cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
            cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
            lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
            lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
            lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 len' ⋆
            lkExprPsetBufFoot pPsetBuf 4#64 esP' 128 ⋆ witIndBaseTail pNm)
          htc0 h120 hfit (AllocMap.insert_self _ _ _)
          (by rw [hEr]; exact fun q c hq mF hmF =>
              witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate List.length_replicate hLenP
                q c hq mF (by fperm hmF))
          (by dsimp only [Fdeq] at hm2; fperm hm2) fun _ _ => Or.inl rfl)


public section

/-- **Headline `0`-Hypothesis Concrete Witness 1 (`sfAddIndWit_real_6_ind_callbacks_exec`,
`isForall = false`)**:
On real `9`-region `c0MultiHeapMod` concrete finite `Mem 64` (`witCb_9reg_state`), executes ALL
`6/6` real compiled `lk_sf_ind_*` callbacks (`whnf`, `infer`, `check`, `ensure_sort`,
`ensure_type`, `is_def_eq`) + `lk_sf_resolve_ind_err` inside zero-shadowing
`sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv` (`Γalg := False`, `0` mocks!) on `pSort = Sort 0`! -/
theorem sfAddIndWit_real_6_ind_callbacks_exec :
    ∃ (pSort : BitVec 64) (m0 : Mem 64),
      ∀ Ψ0 : CodeSpecEnv,
        let Γ := sfIndCbEnv sfIndWitRo Ψ0 witCbBotAlgEnv
        Γ "lk_sf_resolve_ind_err" [i32, i32] [i32] (0#32, 0#32, ()) m0
          (fun (r, ()) m' => r = 0#32 ∧ m' = m0) (fun _ _ _ _ => False) ∧
        Γ "lk_sf_resolve_ind_err" [i32, i32] [i32] (14#32, 15#32, ()) m0
          (fun (r, ()) m' => r = 15#32 ∧ m' = m0) (fun _ _ _ _ => False) ∧
        Γ "lk_sf_ind_whnf" [i64, i64, i64, i32, i64] [i64]
          (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
          (fun (r, ()) _ => r = 0#64 ∨ r = pSort) (fun _ _ _ _ => False) ∧
        Γ "lk_sf_ind_infer" [i64, i64, i64, i32, i64] [i64]
          (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
          (fun (r, ()) _ => r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H', LiveExprIn H' r (.sort (.succ .zero))))
          (fun _ _ _ _ => False) ∧
        Γ "lk_sf_ind_check" [i64, i64, i64, i32, i64, i64] [i64]
          (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, 1#64, ()) m0
          (fun (r, ()) _ => r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H', LiveExprIn H' r (.sort (.succ .zero))))
          (fun _ _ _ _ => False) ∧
        Γ "lk_sf_ind_ensure_sort" [i64, i64, i64, i32, i64] [i64]
          (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
          (fun (r, ()) _ => r = 0#64 ∨ r = pSort) (fun _ _ _ _ => False) ∧
        Γ "lk_sf_ind_ensure_type" [i64, i64, i64, i32, i64] [i64]
          (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
          (fun (r, ()) _ => r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H', LiveExprIn H' r (.sort (.succ .zero))))
          (fun _ _ _ _ => False) ∧
        Γ "lk_sf_ind_is_def_eq" [i64, i64, i64, i32, i64, i64] [i32]
          (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, pSort, ()) m0
          (fun (r, ()) _ => r = 1#32 ∨ r = 2#32) (fun _ _ _ _ => False) := by
  obtain ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, H, _, m0,
    _, _, _, _, _, _, _, _, _, hE0, hEns, _, _, _, _, _, _, _, _, _, _,
    hM0, _, _, _, _, _, hI0, _, _, _, _, _, _,
    hQ0, hQS, hQN, hQL, hQE, hQP, _, _, _, hH_pPi, hH_pSort, hH_pLp, hH_pNm, hH_pStr,
    hH_cases, _, _, hPack⟩ := witCb_9reg_state
  obtain ⟨htcH, hcs0H, hRcBnd, hNoMData, hQDisj⟩ :=
    witInd_heap_props hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases hQS hQN hQL hQE hQP
  have hLiveSort : LiveExprIn H pSort (.sort .zero) := witInd_liveSort0 hE0 hEns hH_pSort
  have hUnp : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (witIndExt0 pMapBuf pIoBuf pPsetBuf) ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf) m0 := by
    dsimp only [witIndExt0, witIndBuf3Mem, witIndBaseTail, lkEnvFullMem, witCbInitCaches,
      witCbInitMap, witCbInitPset, SfTcCaches.mem, SfMapState.mem, SfPsetState.mem] at hPack ⊢
    fperm hPack
  refine ⟨pSort, m0, fun Ψ0 => ?_⟩
  have hAll := sfIndCbEnv_has_all_6_ind_callbacks sfIndWitRo Ψ0 witCbBotAlgEnv
  exact ⟨hAll.1 _ _ _ _ ⟨by decide, rfl⟩, hAll.1 _ _ _ _ ⟨by decide, rfl⟩,
    witInd_exec_whnf Ψ0 hEns hM0 hI0 hQ0 hH_pSort hUnp,
    witInd_exec_infer Ψ0 hEns hM0 hI0 hQ0 hH_pSort htcH hcs0H hRcBnd hNoMData hLiveSort hUnp,
    witInd_exec_check Ψ0 hEns hM0 hI0 hQ0 hH_pSort htcH hcs0H hRcBnd hNoMData hLiveSort hUnp,
    witInd_exec_ensure_sort Ψ0 hEns hM0 hI0 hQ0 hH_pSort hUnp,
    witInd_exec_ensure_type Ψ0 hEns hM0 hI0 hQ0 hH_pSort htcH hcs0H hRcBnd hNoMData hLiveSort hUnp,
    witInd_exec_is_def_eq Ψ0 hM0 hI0 hQ0 htcH hcs0H hQDisj hLiveSort hUnp⟩

/-! ## 2. Concrete `delCap = 16` `9`-Region `c0MultiHeapMod` State (`WitDel16Zone`) -/

/-- `LkZoneCoreData` state specialized to a `delCap = 16`, `delLen = 0`, `liveObjs < 2^62` heap
carrying `LkObjCsSzWf` for every live object in `H` — enables unconditional OOM-free
`sfDelPushFast16Spec` freeing of `rc = 1` `(nm, s)` inside `FullWpL1Dec.sfTcStateDestroyGenSpec`! -/
@[expose] def WitDel16Zone (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) : Mem 64 → Prop :=
  fun m =>
    ∃ (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0),
      w.rm.delCap = 16 ∧ w.rm.delLen = 0 ∧ w.rm.liveObjs < 2 ^ 62 ∧
      (∀ q o, H q = some o → LkObjCsSzWf o) ∧ w.mem m

theorem witDel16Zone_to_twoZoneExt {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} (h : (WitDel16Zone rt H ext ⋆ F) m) :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, _, hm1⟩, hF⟩ := sep_iff.mp h
  have hC : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ F)) m :=
    lkZoneCore_pack w (by
      have t : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
      have he : LkPersistMem LkPersistMap.empty = emp := by
        funext x; apply propext; constructor
        · rintro ⟨ps, _, hdom, _, hmem⟩
          cases ps with
          | nil => exact hmem
          | cons a _ =>
            obtain ⟨_, hp⟩ := (hdom a).mpr List.mem_cons_self; cases hp
        · intro hx
          exact ⟨[], List.nodup_nil,
            fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩,
            (fun _ _ h => by cases h), hx⟩
      rw [he, emp_sep]; exact t)
  exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hC⟩

theorem witDel16Zone_to_liveHeapExtCore {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} (h : (WitDel16Zone rt H ext ⋆ F) m) :
    (LkLiveHeapExtCore rt H ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hcs, hm1⟩, hF⟩ := sep_iff.mp h
  have h2z : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m :=
    witDel16Zone_to_twoZoneExt (sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, by omega, by omega, by omega,
      hcs, hm1⟩, hF⟩)
  exact lkTwoZoneExt_to_liveHeapExtCore h2z hcs

/-- Concrete `0`-hypothesis `9`-region `c0MultiHeapMod` state pre-equipped with a `128`-byte
`del_stack` (`rm.delCap = 16`, `rm.delLen = 0`) and `LkExtFramed` `3`-buffer cache layout! -/
theorem witInd_9reg_state_del16 :
    ∃ (pNm pMapBuf pIoBuf pPsetBuf : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      pMapBuf ≠ 0#64 ∧ pIoBuf ≠ 0#64 ∧ pPsetBuf ≠ 0#64 ∧
      (∀ q o, H q = some o → LkObjCsSzWf o) ∧
      LkExtFramed (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128)
        (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
         cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
         witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf) ∧
      (WitDel16Zone sfuWitRt H
         (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf) m0 := by
  obtain ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, H, regs0, m0,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hM0, _, _, _, _, _, hI0, _, _, _, _, _, _,
    hQ0, hQS, hQN, hQL, hQE, hQP, _, _, hNoOom, hH_pPi, hH_pSort, hH_pLp, hH_pNm, hH_pStr,
    hH_cases, _, hDel0, hMh0, hPack⟩ := witCb_9reg_state_with_mh
  obtain ⟨_, hcs0H, _, _, _⟩ :=
    witInd_heap_props hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases hQS hQN hQL hQE hQP
  let ext0 := ((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128
  let Tail : Mem 64 → Prop :=
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    witIndBuf3Mem pNm pMapBuf pIoBuf pPsetBuf
  have hUnp0 : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty ext0 ⋆ Tail) m0 := by
    dsimp only [ext0, Tail, witIndBuf3Mem, witIndBaseTail, lkEnvFullMem, witCbInitCaches,
      witCbInitMap, witCbInitPset, SfTcCaches.mem, SfMapState.mem, SfPsetState.mem] at hPack ⊢
    fperm hPack
  rcases sep_pure_l.mp hUnp0 with ⟨_, hCore0⟩
  obtain ⟨w, hmw⟩ := lkZoneCore_unpack (by fperm hCore0 :
    (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0 ext0 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ Tail)) m0)
  have hRegsEq : w.regs = regs0 := by
    obtain ⟨live0, Rmh0, hmMh0⟩ := hMh0
    obtain ⟨_, hmEq1, _⟩ := sep_tighten_r (by dsimp only [LkZoneCoreData.mem] at hmw; fperm hmw :
      (MultiHeapInv sfuWitRt w.regs w.live ⋆ _) m0)
    obtain ⟨_, hmEq2, _⟩ := sep_tighten_r hmMh0
    exact (multiHeapInv_det_split hmEq1 hmEq2).1
  have hNoOomW : ¬ MultiMayOom w.regs 120 := hRegsEq ▸ hNoOom
  have hDelCap0 : w.rm.delCap = 0 := by
    obtain ⟨Rd, hmRd⟩ := hDel0
    have hBv : BitVec.ofNat 64 w.rm.delCap = 0#64 :=
      sfCell64_agree (by dsimp only [LkZoneCoreData.mem] at hmw; unfold lkRtMetaMem at hmw
                         fperm hmw) hmRd
    by_cases h0 : w.rm.delCap = 0
    · exact h0
    · have ⟨_, _, h8, h64, _⟩ := w.capPos (Nat.pos_of_ne_zero h0)
      have htn := congrArg BitVec.toNat hBv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (0#64 : BitVec 64).toNat = 0 from rfl] at htn
      omega
  have hLoLt : w.rm.liveObjs < 2 ^ 62 := by
    have hSub : ∀ q ∈ w.addrs, q ∈ [pPi, pSort, pLp, pNm, pStr] := fun q hq => by
      obtain ⟨o, ho⟩ := (w.domH q).mpr hq
      rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp
    have hLen : w.addrs.length ≤ 5 := by
      have hcard : ∀ (xs ys : List (BitVec 64)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
          xs.length ≤ ys.length := by
        intro xs; induction xs with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons a tl ih =>
          intro ys hnd hsub
          have ha : a ∈ ys := hsub a List.mem_cons_self
          have htl := ih (ys.erase a) (List.nodup_cons.mp hnd).2 fun x hx =>
            (List.mem_erase_of_ne (by
              rintro rfl; exact (List.nodup_cons.mp hnd).1 hx)).mpr
              (hsub x (List.mem_cons_of_mem _ hx))
          have her : (ys.erase a).length + 1 = ys.length := by
            rw [List.length_erase_of_mem ha]; exact Nat.sub_add_cancel (List.length_pos_of_mem ha)
          simp only [List.length_cons]; omega
      exact hcard w.addrs [pPi, pSort, pLp, pNm, pStr] w.nd hSub
    have := w.liveObjs; simp only [List.length_nil, Nat.add_zero] at this; omega
  obtain ⟨dsPtr, regs1, m1, hds0, _, hdsNone, _, hm1⟩ :=
    witCb_malloc120_of_noOom hNoOomW (by dsimp only [LkZoneCoreData.mem] at hmw; fperm hmw :
      (MultiHeapInv sfuWitRt w.regs w.live ⋆
       (lkRtMetaMem sfuWitRt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ Tail)) m0)
  obtain ⟨ds, hdsLen, hm1Ds⟩ := sf_region_split_u64s (base := dsPtr) (n := 16) (m := m1)
    (by decide) (by fperm hm1)
  have hm1U1 := (store_cell64 (a := sfuWitRt + 1552#64) (v0 := w.rm.delStack) dsPtr
    (by unfold lkRtMetaMem at hm1Ds; fperm hm1Ds)).2
  let m2 := storeMem m1 i64 (sfuWitRt + 1552#64) dsPtr
  have hm2U2 := (store_cell64 (a := sfuWitRt + 1568#64) (v0 := BitVec.ofNat 64 w.rm.delCap) 16#64
    (by fperm hm1U1 : (cell64 (sfuWitRt + 1568#64) (BitVec.ofNat 64 w.rm.delCap) ⋆ _) m2)).2
  let m3 := storeMem m2 i64 (sfuWitRt + 1568#64) 16#64
  let rm1 : LkRtMeta := { w.rm with delStack := dsPtr, delCap := 16 }
  have hNeOld : ∀ q c, w.live q = some c → q ≠ dsPtr := fun q c hq heq => by
    subst heq; rw [hdsNone] at hq; cases hq
  let w1 : LkZoneCoreData sfuWitRt H [] LkHeapMap.empty 0 ext0 0 :=
    { regs := regs1
      live := w.live.insert dsPtr 128
      rm := rm1
      addrs := w.addrs
      dsRest := ds
      dsCapBytes := 128
      nd := w.nd
      qnd := List.nodup_nil
      disjHQ := w.disjHQ
      domH := w.domH
      domQ := w.domQ
      delLen := w.delLen
      delLe := by dsimp only [rm1]; have := w.delLen; simp at this; omega
      hMinCap := Nat.zero_le _
      liveObjs := w.liveObjs
      cap0 := fun h => by dsimp only [rm1] at h; omega
      capPos := fun _ =>
        ⟨hds0, AllocMap.insert_self _ _ _, by dsimp only [rm1]; omega, by omega,
         by simp [rm1, hdsLen]⟩
      extra := fun p c hp => by
        have hlv := w.extra p c hp
        rw [AllocMap.insert_ne _ (hNeOld p c hlv)]; exact hlv
      objWf := fun p o hp =>
        let hw := w.objWf p o hp
        ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
         by rw [AllocMap.insert_ne _ (hNeOld p o.cap hw.2.2.2.2.1)]; exact hw.2.2.2.2.1,
         hw.2.2.2.2.2.1,
         fun mpD lcap hm =>
           let hmp := hw.2.2.2.2.2.2 mpD lcap hm
           ⟨hmp.1, hmp.2.1,
            by rw [AllocMap.insert_ne _ (hNeOld mpD lcap hmp.2.2)]; exact hmp.2.2⟩⟩
      liveDom := fun p => by
        by_cases hpd : p = dsPtr
        · subst hpd
          exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨by dsimp only [rm1]; omega, rfl⟩)),
            fun _ => ⟨128, AllocMap.insert_self _ _ _⟩⟩
        · rw [AllocMap.insert_ne _ hpd, w.liveDom p]
          constructor
          · rintro (h | h | ⟨hpos, _⟩ | h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · omega
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · rintro (h | h | ⟨_, heq⟩ | h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact absurd heq hpd
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h))) }
  have hm3W1 : (w1.mem ⋆ Tail) m3 := by
    have hDsEmpty : lkDelStackMem w.rm [] w.dsRest w.dsCapBytes = emp := by
      unfold lkDelStackMem; rw [ite_eq_left hDelCap0]
    have hDsNew : lkDelStackMem rm1 [] ds 128 = array64 dsPtr ds := by
      unfold lkDelStackMem; rw [ite_eq_right (by dsimp only [rm1]; omega)]
      simp only [rm1, Nat.sub_self]
      have hrz : region (dsPtr + 128#64) 0 = emp := by
        funext x; apply propext; constructor
        · rintro ⟨bs, hl, rfl⟩; cases List.eq_nil_of_length_eq_zero hl
          rw [emp_iff, list_At_nil_eq_empty]
        · intro hx; rw [emp_iff] at hx; subst hx
          exact ⟨[], rfl, (list_At_nil_eq_empty (a := dsPtr + 128#64)).symm⟩
      change (array64 dsPtr ds ⋆ region (dsPtr + 128#64) 0) = array64 dsPtr ds
      rw [hrz, sep_emp]
    have hPers : LkPersistMem LkPersistMap.empty = emp := by
      funext x; apply propext; constructor
      · rintro ⟨ps, _, hdom, _, hmem⟩
        cases ps with
        | nil => exact hmem
        | cons a _ =>
          obtain ⟨_, hp⟩ := (hdom a).mpr List.mem_cons_self; cases hp
      · intro hx
        exact ⟨[], List.nodup_nil,
          fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩,
          (fun _ _ h => by cases h), hx⟩
    rw [hDsEmpty, hPers] at hm2U2
    dsimp only [LkZoneCoreData.mem, w1]
    rw [hDsNew]
    unfold lkRtMetaMem; dsimp only [rm1]
    fperm hm2U2
  obtain ⟨mW, mT, hu3, hd3, hmW, hmT⟩ := sep_iff.mp hm3W1
  have hWit3 : (WitDel16Zone sfuWitRt H ext0 ⋆ Tail) m3 :=
    sep_iff.mpr ⟨mW, mT, hu3, hd3,
      ⟨w1, rfl, by simpa [w1, rm1] using w.delLen, hLoLt, hcs0H, hmW⟩, hmT⟩
  exact ⟨pNm, pMapBuf, pIoBuf, pPsetBuf, H, m3, hM0, hI0, hQ0, hcs0H,
    (fun q c hq mF hmF => witInd_extFr_3buf hM0 hI0 hQ0 List.length_replicate
      List.length_replicate List.length_replicate q c hq mF
      (by dsimp only [witIndBuf3Mem] at hmF; fperm hmF)),
    by dsimp only [ext0, Tail] at hWit3; fperm hWit3⟩

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfIndWitAddrs
#assert_std3 sfIndWitRo
#assert_std3 sfIndWitRo_adMatch
#assert_std3 sfIndWitRo_indMatch
#assert_std3 witIndBaseTail
#assert_std3 witIndBuf3Mem
#assert_std3 witIndExt0
#assert_std3 sfAddIndWit_real_6_ind_callbacks_exec
#assert_std3 WitDel16Zone
#assert_std3 witDel16Zone_to_twoZoneExt
#assert_std3 witDel16Zone_to_liveHeapExtCore
#assert_std3 witInd_9reg_state_del16

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitnessBase
