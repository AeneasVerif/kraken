/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessAux
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 `0`-Hypothesis Concrete Finite-`Mem 64` Non-Vacuity Witnesses (`UnivCbBridgeWpWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on all public declarations, `0` `sorry`, `0` hypotheses!) concrete
finite-`Mem 64` non-vacuity witnesses for the Wave-E3 Real Compiled C0 Callback Bridge:

1. **Witness 1 (`sfCbWit_joint_sfOpsDen_and_assemblyInv`, `0` hypotheses!)**:
   On ONE real `9`-region `c0MultiHeapMod` concrete finite `m0 : Mem 64` (`pSort = Sort 0`,
   `pPropPi = Prop → Prop`, pre-allocated `4`-slot caches `pMapBuf`/`pIoBuf`/`pPsetBuf`,
   `sfCbWitCtx`, `sfCbWitOps`, `sfCbWitErr`, `sfuWitEnvP`, `sfuWitSt`, `sfuWitTc`, `sfuWitHooks`,
   `¬ MultiMayOom regs 120`), jointly inhabits `KeepMetaOnFrame`, `SF-3a`'s `sfOpsDenEnvFramedWf`,
   `sfOpsDenOwnFramedWf` (for `[]` and `[pSort]`), `denExpr`/`denVExpr`, AND `SF-E1`'s
   `SfAssemblyInvH` on the EXACT SAME `m0`!
2. **Witness 2 (`sfCbWit_real_compiled_wrappers_exec`, `0` hypotheses!)**:
   Directly executes ALL **`9/9`** real compiled C0 wrappers in `sfCbWrapperFns ⊆ lkSfFullMod.fns`
   (`lk_sf_tc_err_to_ad_err`, `lk_sf_sync_ctx_env`, `lk_sf_alloc_tc`, `lk_sf_free_tc`,
   `lk_sf_ad_check`, `lk_sf_ad_ensure_sort`, `lk_sf_ad_is_prop`, `lk_sf_ad_is_def_eq`, and
   `lk_sf_ind_is_def_eq`) inside zero-shadowing `sfCbFullEnv sfCbWitRo Ψ0 witCbBotAlgEnv`
   (`witCbBotAlgEnv := False`, `0` mocks, arbitrary `Ψ0`) on concrete `m0`!
3. **Witness 3 (`sfCbWit_bridges_and_tcSoundOpsBCast_inhabited`, `0` hypotheses!)**:
   With **ZERO mocks** (`witCbBotAlgEnv := False`) and **non-vacuous** `(Γcb, Ψ)` (`¬ Ψ 0xDEAD#64
   ... True False`, `¬ Ψ 0x90000#64 ... False False`, plus positive inhabitation of `Ψ` on all `4`
   real compiled callbacks!), jointly inhabits `CodeSpecMono Ψ`, `CodeSpecAll Ψ`,
   `CodeSpec.Conforms sfCbWitRo Γcb Ψ`, Track-1 `SfCompiledCbBridgeH` on `SF-3a`'s real
   `sfOpsLkHeapDenFramedWf`, fires `sfCb_tcSoundOpsBCast_of_compiled_wrappers` producing literal
   `TcSoundOpsBCast`, AND instantiates Obstruction 4 (`¬ SfAssemblyCallbackBridgeH ...`) on
   concrete memory!
4. **Witness 4 (`sfCbWit_real_ad_check_of_bundle_inhabited`, `0` hypotheses!)**:
   Machine-checks non-vacuity of `sfCb_real_ad_check_of_bundle` with **LIVE Mode-V**
   (`hooks = sfuWitHooks ≠ 0#64`, single-owned `HooksMem` disjoint from `F_base`!) and **ZERO
   mocks** (`witCbBotAlgEnv := False`): executes real `c0_mheap_malloc(sfuWitRt, 120)` +
   `lk_tc_init` to inhabit `hEnter`'s premise on an actual live post-`lk_sf_alloc_tc` state
   `(tc_live ≠ 0#64, cap = 128, m2_live)`, proves `SfAssemblyInvLp0Diag` on `m2_live`, instantiates
   Obstructions 1–3 on concrete `m2_live`/`m42`/`m0`, AND fires `sfCb_real_ad_check_of_bundle`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitness

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (lkZoneCore_unpack lkZoneCore_pack LkZoneCoreData)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2 (lkTcCheckLevelSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
  (multiHeapInv_det_split sep_cell64_replace)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcSupp rcFull lkInDeg LkHeapMpzWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcInv_inc)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc (lkHeapExt_of_incAtN)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf (liveCInfoIn_tag_d)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessAux
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivCbBridgeWpWitness leaked arch imports: {arch.toList}"

private theorem witCb_hdr_atPtr_eq_cell64_w (p : BitVec 64) (h : LeanObjHdr) :
    LeanObjHdr.bytesRep.atPtr p h = cell64 p h.toWord := rfl

private theorem witCb_liveSort0 {pSort : BitVec 64} {H : LkHeapMap}
    (hE0 : pSort ≠ 0#64) (hEns : isTaggedScalar pSort = false)
    (hH_pSort : H pSort = some witCbSort0Obj) : LiveExprIn H pSort (.sort .zero) :=
  ⟨1#64, ⟨hE0, hEns, Or.inl ⟨witCbSort0Obj, hH_pSort, rfl, rfl, rfl⟩⟩, rfl,
    by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩

private theorem witCb_invOfCval {He : LkHeapMap} {m : Mem 64}
    (hcv : (lkConcreteHeapDen sfuWitRt).cvalHeapOf sfCbWitOps m He) :
    LkLiveHeapInv sfuWitRt He m := by
  dsimp only [LkConcreteHeapDen.cvalHeapOf, lkConcreteHeapDen] at hcv
  rcases hcv with ⟨_, _, hm⟩; exact ⟨_, by fperm hm⟩

private theorem witCb_trSort0_inv {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : VExpr}
    (h : TrExprS env lkenv lps .empty (.sort .zero) v) : v = .sort .zero := by
  cases h with
  | sort hu => simp [lkLevelToVLevel] at hu; subst hu; rfl

private theorem witCb_trSort1_inv {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : VExpr}
    (h : TrExprS env lkenv lps .empty (.sort (.succ .zero)) v) : v = .sort (.succ .zero) := by
  cases h with
  | sort hu => simp [lkLevelToVLevel] at hu; subst hu; rfl

private theorem witCb_heap_props {pStr pNm pLp pSort pPi pPsetBuf : BitVec 64}
    {H : LkHeapMap}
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
    (∀ q o, H q = some o → o.pay.mpzBuf? = none) ∧
    UnivTcCicEnvWpMaps.LkBufDisjH H pPsetBuf := by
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
      exact ⟨by simp [witCbPropPiObj, hscPi], by simp [witCbPropPiObj]⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCbSort0Obj, hscSort], by decide⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCbLpObj], by simp [witCbLpObj]⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCbNmObj, hscNm], by simp [witCbNmObj]⟩
    · cases hpy
  have hRc : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100 := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨by simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj],
             by simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj]⟩
  have hNoMpz : ∀ q o, H q = some o → o.pay.mpzBuf? = none := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hQDisj : UnivTcCicEnvWpMaps.LkBufDisjH H pPsetBuf := fun _ => by
    have hH0 : H pPsetBuf = none := by
      cases hH : H pPsetBuf with
      | none => rfl
      | some o =>
        rcases hH_cases pPsetBuf o hH with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hQP
        · exact absurd h1 hQE
        · exact absurd h1 hQL
        · exact absurd h1 hQN
        · exact absurd h1 hQS
    exact ⟨hH0, fun p o hp lcap hmp => by rw [hNoMpz p o hp] at hmp; cases hmp⟩
  exact ⟨htc, hcs0, hRc, hNoMData, hNoMpz, hQDisj⟩

private theorem witCb_accel_mono_psi {Ψ1 Ψ2 : CodeSpecEnv}
    (hle : ∀ cb xs m Q X,
      Ψ1 cb [i64, i64, i64, i64] [i64] xs m Q X → Ψ2 cb [i64, i64, i64, i64] [i64] xs m Q X)
    {args m Q X}
    (h : lkCpp0TryReduceAccelGatedSpec Ψ1 args m Q X) :
    lkCpp0TryReduceAccelGatedSpec Ψ2 args m Q X := by
  rcases args with ⟨rt, ctx, hooks, e, flags, ⟨⟩⟩
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen] at h ⊢
  by_cases hfl : (flags &&& 1#32) = 0#32 ∨ (flags &&& 6#32) ≠ 0#32
  · rw [ite_eq_left hfl] at h ⊢; exact h
  rw [ite_eq_right hfl] at h ⊢
  by_cases hhk : hooks = 0#64
  · rw [ite_eq_left hhk] at h ⊢; exact h
  rw [ite_eq_right hhk] at h ⊢
  rcases h with ⟨cb, cbCtx, inH, wpM, hi, mi, rj, R, hm, h1⟩
  refine ⟨cb, cbCtx, inH, wpM, hi, mi, rj, R, hm, ?_⟩
  by_cases hdis : cb = 0#64 ∨ wpM = 0#32 ∨ inH ≠ 0#32
  · rw [ite_eq_left hdis] at h1 ⊢; exact h1
  rw [ite_eq_right hdis] at h1 ⊢
  by_cases hbadE : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hbadE] at h1 ⊢; exact h1
  rw [ite_eq_right hbadE] at h1 ⊢
  rcases h1 with ⟨eHdr, Re, heH, h2⟩
  refine ⟨eHdr, Re, heH, ?_⟩
  by_cases htag : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag] at h2 ⊢; exact h2
  rw [ite_eq_right htag] at h2 ⊢
  rcases h2 with ⟨eD, heD, h3⟩
  refine ⟨eD, heD, ?_⟩
  by_cases hgrE : lkDataIsGround eD = false
  · rw [ite_eq_left hgrE] at h3 ⊢; exact h3
  rw [ite_eq_right hgrE] at h3 ⊢
  rcases h3 with ⟨ap, Ra, hap, h4⟩
  refine ⟨ap, Ra, hap, ?_⟩
  by_cases hbadA : ap = 0#64 ∨ isTaggedScalar ap = true
  · rw [ite_eq_left hbadA] at h4 ⊢; exact h4
  rw [ite_eq_right hbadA] at h4 ⊢
  rcases h4 with ⟨aHdr, aD, haD, h5⟩
  refine ⟨aHdr, aD, haD, ?_⟩
  by_cases hgrA : lkDataIsGround aD = false
  · rw [ite_eq_left hgrA] at h5 ⊢; exact h5
  rw [ite_eq_right hgrA] at h5 ⊢
  exact fun m1 hm1 => hle _ _ _ _ _ (h5 m1 hm1)

private abbrev witCbTailCore (pNm : BitVec 64) : Mem 64 → Prop :=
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

private abbrev witCbFAlloc (pNm pMapBuf pIoBuf pPsetBuf : BitVec 64) : Mem 64 → Prop :=
  cell (t := i32) sfCbWitErr 0#32 ⋆
  lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
  lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
  lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
  lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
  lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
  lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
  witCbTailCore pNm

private abbrev witCbFCheck (pNm pIoBuf pPsetBuf : BitVec 64) : Mem 64 → Prop :=
  lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
  lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
  lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
  lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
  witCbTailCore pNm

private abbrev witCbFEnsure (pNm pMapBuf pIoBuf pPsetBuf : BitVec 64) : Mem 64 → Prop :=
  lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
  lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
  lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
  lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
  lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
  lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
  witCbTailCore pNm

private abbrev witCbFIsProp (pNm pMapBuf pPsetBuf : BitVec 64) : Mem 64 → Prop :=
  lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
  lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
  lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
  lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
  witCbTailCore pNm

private abbrev witCbFIsDefEq (pNm pMapBuf pIoBuf : BitVec 64) : Mem 64 → Prop :=
  lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
  lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
  lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
  lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
  witCbTailCore pNm

private abbrev witCbFIndDefEq (pNm pMapBuf pIoBuf : BitVec 64) : Mem 64 → Prop :=
  cell (t := i32) sfCbWitErr 0#32 ⋆ witCbFIsDefEq pNm pMapBuf pIoBuf

private abbrev witCbR3Buf (pNm pMapBuf pIoBuf pPsetBuf lenM lenI lenP : BitVec 64)
    (errW le : BitVec 32) : Mem 64 → Prop :=
  cell (t := i32) sfCbWitErr errW ⋆
  lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 le 0#32 ⋆
  cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
  cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
  cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
  lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 lenM ⋆
  lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 lenI ⋆
  lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 lenP ⋆
  witCbTailCore pNm

private theorem witCb_sep_left_ex {P A B : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (hA : ∀ m', A m' → ∃ R, (P ⋆ R) m') : ∃ R, (P ⋆ R) m := by
  obtain ⟨m1, m2, rfl, hd, h1, _⟩ := sep_iff.mp h
  obtain ⟨R, hR⟩ := hA m1 h1
  exact ⟨R ⋆ Eq m2, by have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hR, rfl⟩; fperm h0⟩

private theorem witCb_sep_right_ex {A B : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) : ∃ R, (B ⋆ R) m := ⟨A, by fperm h⟩

private theorem witCb_packPost {pNm pLp pSort pMapBuf pIoBuf pPsetBuf : BitVec 64}
    {H H' : LkHeapMap} {budC : VBudget} {Ψ : CodeSpecEnv} {m0 m1 : Mem 64}
    {errW : BitVec 32} {lenM lenI lenP : BitVec 64}
    {esM esI : List LkExprMapEntryVal} {esP : List LkExprPairEntryVal}
    (hELt : pSort.toNat < 2 ^ 56) (hM0 : pMapBuf ≠ 0#64)
    (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hLe : H ⊆_heap H') (hcs' : ∀ q o, H' q = some o → LkObjCsSzWf o)
    (hNoMpz' : ∀ q o, H' q = some o → o.pay.mpzBuf? = none)
    (hCov0 : ∀ He, (lkConcreteHeapDen sfuWitRt).cvalHeapOf sfCbWitOps m0 He →
      ∀ p eE, LiveExprIn He p eE → LiveExprIn H p eE ∧ True)
    (hlM : esM.length = 4) (hlI : esI.length = 4) (hlP : esP.length = 4)
    (hdM : (esM.headD LkExprMapEntryVal.empty).key = 0#64 ∨
      (esM.headD LkExprMapEntryVal.empty).key = pSort)
    (hdI : (esI.headD LkExprMapEntryVal.empty).key = 0#64 ∨
      (esI.headD LkExprMapEntryVal.empty).key = pSort)
    (hdP : (esP.headD LkExprPairEntryVal.empty).a = 0#64 ∨
      (esP.headD LkExprPairEntryVal.empty).a = pSort)
    (hHookPsi : ∀ mH, lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 mH →
      SfUnifiedHooksMem
        ({ base := { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64,
                     envP := sfuWitEnvP, envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks,
                     natMax := 1024#64, M := 16, rtNe := by decide, tc8Ne := by decide },
           R_env := rcUnit pLp, envPNe := by decide } :
          SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty (fun _ _ _ _ _ _ => False) lkEnvEmpty
            (fun _ => 0) (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
              (fun _ => 0) = fun i => us.getD i 0)) Ψ mH)
    (hm1 : (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty
         (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
       cell (t := i32) sfCbWitErr errW ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 lenM ⋆
       lkExprMapBufFoot pMapBuf 4#64 esM 96 ⋆
       lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 lenI ⋆
       lkExprMapBufFoot pIoBuf 4#64 esI 96 ⋆
       lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 lenP ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 esP 128 ⋆
       (lkEnvStructMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
        cell64 (sfuWitEnvP + 48#64) 0#64 ⋆ cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
        lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
          sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
          sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
        lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
          0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
        lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
        sfuWitEmptyMap.mem (sfuWitSt + 88#64) ⋆ sfuWitEmptyMap.mem (sfuWitSt + 112#64) ⋆
        sfuWitEmptyMap.mem (sfuWitSt + 136#64) ⋆ sfuWitEmptyPset.mem (sfuWitSt + 184#64) ⋆
        lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64)) m1) :
    let cfg0 : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty (fun _ _ _ _ _ _ => False) lkEnvEmpty
        (fun _ => 0) (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
          (fun _ => 0) = fun i => us.getD i 0) :=
      { base := { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                  envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64,
                  M := 16, rtNe := by decide, tc8Ne := by decide },
        R_env := rcUnit pLp, envPNe := by decide }
    let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
      sfuWitHooks 100#64 100#64 0#32 1024#64 (SfUnifiedHooksMem cfg0 Ψ) emp
    let den := sfOpsLkHeapDenFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
      ExtF sfCbKeepMeta VEnv.empty lkEnvEmpty [] false
    den.denEnv m1 sfuWitEnvP lkEnvEmpty ∧
    (lkConcreteHeapDen sfuWitRt).cvalHeapOf sfCbWitOps m1 H' ∧
    (∀ os', OwnedDropChain (fun _ => True) H' os' → den.denOwn m1 sfuWitEnvP lkEnvEmpty os') ∧
    (∀ p e, den.denExpr m0 p e → den.denExpr m1 p e) ∧
    (∀ p v, den.denVExpr m0 p v → den.denVExpr m1 p v) := by
  let cfg0 : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty (fun _ _ _ _ _ _ => False) lkEnvEmpty
      (fun _ => 0) (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
        (fun _ => 0) = fun i => us.getD i 0) :=
    { base := { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64,
                M := 16, rtNe := by decide, tc8Ne := by decide },
      R_env := rcUnit pLp, envPNe := by decide }
  let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
    sfuWitHooks 100#64 100#64 0#32 1024#64 (SfUnifiedHooksMem cfg0 Ψ) emp
  let cs' : SfTcCaches :=
    { mInfer := { entries := pMapBuf, cap := 4#64, len := lenM, es := esM, allocCap := 96 }
      mInferOnly := { entries := pIoBuf, cap := 4#64, len := lenI, es := esI, allocCap := 96 }
      mWhnf := sfuWitEmptyMap, mWhnfCore := sfuWitEmptyMap, mUnfold := sfuWitEmptyMap
      pDefEq := { entries := pPsetBuf, cap := 4#64, len := lenP, es := esP, allocCap := 128 }
      pFail := sfuWitEmptyPset }
  have hm1Hk := sep_mono (P' := SfUnifiedHooksMem cfg0 Ψ) hHookPsi
    (by fperm hm1 : (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) m1)
  have hCore1 : (SfEnvLiveCoreAt sfuWitRt H' sfuWitEnvP lkEnvEmpty 0#64 0#64 0#64 0#64 0#64 0#64
      0#32 0#32 [] ⋆
      (lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
         sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
         sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
       cell (t := i32) sfCbWitErr errW ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       cs'.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       SfUnifiedHooksMem cfg0 Ψ)) m1 :=
    sfCb_twoZoneExt_to_sfEnvLiveCoreAt (S := fun _ => True) (by decide) rfl rfl rfl
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) rfl lkEnvProbeWf_nil
      (fun _ h => by cases h) (fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h)
      (fun _ h => by cases h) (heapClosed_true H') (LkHeapLeOn.refl _ H')
      (fun _ h => by cases h) hcs' (by
        rw [ite_eq_left rfl, sep_emp]
        dsimp only [lkEnvFullMem, cs', SfTcCaches.mem, SfMapState.mem, SfPsetState.mem] at hm1Hk ⊢
        fperm hm1Hk)
  let dyn0 : SfTcDyn :=
    ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩
  have hSep1 : (SfEnvLiveCoreAt sfuWitRt H' sfuWitEnvP lkEnvEmpty 0#64 0#64 0#64 0#64 0#64 0#64
      0#32 0#32 [] ⋆
      lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
        sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
        sfCbWitAddrs.tcCtx 0#32 0#32 ⋆ ExtF ⋆ cell (t := i32) sfCbWitErr errW) m1 := by
    have h1 := sep_mono (P' := ExtF) (fun _ hmE => ⟨dyn0, sep_mono_r
      (fun _ hmC => ⟨0#32, 0#32, cs', pNm, 0#64, by rw [sep_emp]; fperm hmC⟩) hmE⟩)
      (by fperm hCore1 :
        ((lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
            0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
          (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
           cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
           cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
           cs'.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
           SfUnifiedHooksMem cfg0 Ψ)) ⋆
         (SfEnvLiveCoreAt sfuWitRt H' sfuWitEnvP lkEnvEmpty 0#64 0#64 0#64 0#64 0#64 0#64
            0#32 0#32 [] ⋆
          lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
            sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
            sfCbWitAddrs.tcCtx 0#32 0#32 ⋆ cell (t := i32) sfCbWitErr errW)) m1)
    fperm h1
  have hCval1 : (lkConcreteHeapDen sfuWitRt).cvalHeapOf sfCbWitOps m1 H' :=
    sfCb_cvalHeapOf_of_core (by fperm hSep1)
  have hCellM1 : ∃ RM, (cell64 pMapBuf (esM.headD LkExprMapEntryVal.empty).key ⋆ RM) m1 := by
    cases esM with
    | nil => cases hlM
    | cons eM _ =>
      unfold lkExprMapBufFoot at hm1; rw [ite_eq_right hM0] at hm1
      unfold lkExprMapEntriesMem LkExprMapEntryVal.atPtr at hm1
      exact ⟨_, by fperm hm1⟩
  have hCellI1 : ∃ RI, (cell64 pIoBuf (esI.headD LkExprMapEntryVal.empty).key ⋆ RI) m1 := by
    cases esI with
    | nil => cases hlI
    | cons eI _ =>
      unfold lkExprMapBufFoot at hm1; rw [ite_eq_right hI0] at hm1
      unfold lkExprMapEntriesMem LkExprMapEntryVal.atPtr at hm1
      exact ⟨_, by fperm hm1⟩
  have hCellP1 : ∃ RP, (cell64 pPsetBuf (esP.headD LkExprPairEntryVal.empty).a ⋆ RP) m1 := by
    cases esP with
    | nil => cases hlP
    | cons eP _ =>
      unfold lkExprPsetBufFoot at hm1; rw [ite_eq_right hQ0] at hm1
      unfold lkExprPsetEntriesMem LkExprPairEntryVal.atPtr at hm1
      exact ⟨_, by fperm hm1⟩
  have hW1 : (esM.headD LkExprMapEntryVal.empty).key = 0#64 ∨
      (esM.headD LkExprMapEntryVal.empty).key.toNat < 2 ^ 56 :=
    hdM.imp id (fun h => by rw [h]; exact hELt)
  have hW2 : (esI.headD LkExprMapEntryVal.empty).key = 0#64 ∨
      (esI.headD LkExprMapEntryVal.empty).key.toNat < 2 ^ 56 :=
    hdI.imp id (fun h => by rw [h]; exact hELt)
  have hW3 : (esP.headD LkExprPairEntryVal.empty).a = 0#64 ∨
      (esP.headD LkExprPairEntryVal.empty).a.toNat < 2 ^ 56 :=
    hdP.imp id (fun h => by rw [h]; exact hELt)
  let Rest1 : Mem 64 → Prop :=
    cell (t := i32) sfCbWitErr errW ⋆
    lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 lenM ⋆
    lkExprMapBufFoot pMapBuf 4#64 esM 96 ⋆
    lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 lenI ⋆
    lkExprMapBufFoot pIoBuf 4#64 esI 96 ⋆
    lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 lenP ⋆
    lkExprPsetBufFoot pPsetBuf 4#64 esP 128 ⋆
    (lkEnvStructMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
     cell64 (sfuWitEnvP + 48#64) 0#64 ⋆ cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
     lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
       sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
       sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
     lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
       0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
     lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
     sfuWitEmptyMap.mem (sfuWitSt + 88#64) ⋆ sfuWitEmptyMap.mem (sfuWitSt + 112#64) ⋆
     sfuWitEmptyMap.mem (sfuWitSt + 136#64) ⋆ sfuWitEmptyPset.mem (sfuWitSt + 184#64) ⋆
     lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64)
  have hZone1 : (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty
      (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆ Rest1) m1 := by
    dsimp only [Rest1]; fperm hm1
  have hPin1 := witCb_extraLive_pinSafe_3buf hW1 hW2 hW3 hNoMpz' hZone1 hCellM1 hCellI1 hCellP1
  refine ⟨⟨H', 0#32, 0#32, cell (t := i32) sfCbWitErr errW, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#32, 0#32, [], hLe.to_on, trivial, hSep1, fun h => absurd h (by decide)⟩,
    hCval1,
    fun os' hDrop => ⟨H', 0#32, 0#32, cell (t := i32) sfCbWitErr errW, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64, 0#32, 0#32, [], hLe.to_on, trivial, hSep1, fun h => absurd h (by decide),
      fun _ => hPin1, hDrop.mono_prot (fun _ _ => trivial)⟩,
    fun p e he => sfCb_denExpr_mono_of_cvalHeap (heapClosed_true H) hLe hCval1 hCov0 he,
    fun p v ⟨He, eE, hcv, hle, htr⟩ =>
      ⟨H', eE, hCval1, liveExprIn_mono_on hLe (heapClosed_true H) trivial (hCov0 He hcv p eE hle).1,
        htr⟩⟩

public section

/-! ## 1. `0`-Hyp Joint `SF-3a` `sfOpsLkHeapDenFramedWf` + `SF-E1` `SfAssemblyInvH` Witness -/

/-- **Witness 1 (`sfCbWit_joint_sfOpsDen_and_assemblyInv`, `0` hypotheses!)**:
On ONE real `9`-region `c0MultiHeapMod` concrete finite `m0 : Mem 64` (`pSort = Sort 0`,
`pPropPi = Prop → Prop`, pre-allocated `4`-slot caches `pMapBuf`/`pIoBuf`/`pPsetBuf`, `sfCbWitCtx`,
`sfCbWitOps`, `sfCbWitErr`, `sfuWitEnvP`, `sfuWitSt`, `sfuWitTc`, `sfuWitHooks`,
`¬ MultiMayOom regs 120`), jointly inhabits:
- `KeepMetaOnFrame sfuWitRt ExtF sfCbKeepMeta`,
- `SF-3a`'s `sfOpsDenEnvFramedWf` with concrete `sfCbStaticExtFrame` & `sfCbKeepMeta`,
- `SF-3a`'s `sfOpsDenOwnFramedWf` for `[]` AND `[pSort]` (with real `ExtraLivePinSafe`!),
- `denExpr` & `denVExpr` for BOTH `Sort 0` and `Prop → Prop`,
- AND `SF-E1`'s `SfAssemblyInvH` on the EXACT SAME `m0`! -/
theorem sfCbWit_joint_sfOpsDen_and_assemblyInv :
    ∃ (pLp pSort pPi : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty (fun _ => 0)
          (fun _ => True) :=
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
        sfuWitHooks 100#64 100#64 0#32 1024#64 (SfUnifiedHooksMem cfg sfMissCodeSpecEnv) emp
      let den := sfOpsLkHeapDenFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
        ExtF sfCbKeepMeta VEnv.empty lkEnvEmpty [] false
      KeepMetaOnFrame sfuWitRt ExtF sfCbKeepMeta ∧
      den.denEnv m0 sfuWitEnvP lkEnvEmpty ∧
      den.denOwn m0 sfuWitEnvP lkEnvEmpty [] ∧
      den.denOwn m0 sfuWitEnvP lkEnvEmpty [pSort] ∧
      den.denExpr m0 pSort (.sort .zero) ∧
      den.denExpr m0 pPi sfAsmPropPiExpr ∧
      den.denVExpr m0 pSort (.sort .zero) ∧
      den.denVExpr m0 pPi (.forallE (.sort .zero) (.sort .zero)) ∧
      SfAssemblyInvH cfg sfMissCodeSpecEnv H
        ⟨⟨AllocMap.empty,
          lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
            sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
            sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
          (cell (t := i32) sfCbWitErr 0#32 ⋆
           lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32)⟩, none⟩
        .empty [] 100 m0 := by
  obtain ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, H, _, m0,
    hS0, hSns, hN0, hNns, hNS, hL0, hLns, hLS, hLN, hE0, hEns, _, hES, hEN, hEL,
    hP0, hPns, hPS, hPN, hPL, hPE, hM0, hMS, hMN, hML, hME, hMP,
    hI0, hIS, hIN, hIL, hIE, hIP, hIM,
    hQ0, hQS, hQN, hQL, hQE, hQP, hQM, hQI, _, hH_pPi, hH_pSort, hH_pLp, hH_pNm, hH_pStr,
    hH_cases, hwfH, _, hPack⟩ := witCb_9reg_state
  obtain ⟨_, hcs0H, _, _, hNoMpz, _⟩ :=
    witCb_heap_props hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases hQS hQN hQL hQE hQP
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty (fun _ => 0)
      (fun _ => True) :=
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp
      envPNe := by decide }
  have hHooksNe : cfg.base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
  have hSound := sfUnifiedModeVAccelSound_miss_witness cfg hHooksNe
  have hPackHk := sep_mono (P' := SfUnifiedHooksMem cfg sfMissCodeSpecEnv)
    (fun _ hx => Or.inr ⟨hHooksNe, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, hx, hSound⟩)
    (by fperm hPack : (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) m0)
  have hCore0 : (SfEnvLiveCoreAt sfuWitRt H sfuWitEnvP lkEnvEmpty 0#64 0#64 0#64 0#64 0#64 0#64
      0#32 0#32 [] ⋆
      (lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
         sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
         sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
       cell (t := i32) sfCbWitErr 0#32 ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       SfUnifiedHooksMem cfg sfMissCodeSpecEnv)) m0 :=
    sfCb_twoZoneExt_to_sfEnvLiveCoreAt (S := fun _ => True) (by decide) rfl rfl rfl
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) rfl lkEnvProbeWf_nil
      (fun _ h => by cases h) (fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h)
      (fun _ h => by cases h) (heapClosed_true H) (LkHeapLeOn.refl _ H)
      (fun _ h => by cases h) hcs0H (by rw [ite_eq_left rfl, sep_emp]; fperm hPackHk)
  let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
    sfuWitHooks 100#64 100#64 0#32 1024#64 (SfUnifiedHooksMem cfg sfMissCodeSpecEnv) emp
  let dyn0 : SfTcDyn :=
    ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩
  have hSepOps : (SfEnvLiveCoreAt sfuWitRt H sfuWitEnvP lkEnvEmpty 0#64 0#64 0#64 0#64 0#64 0#64
      0#32 0#32 [] ⋆
      lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
        sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
        sfCbWitAddrs.tcCtx 0#32 0#32 ⋆ ExtF ⋆ cell (t := i32) sfCbWitErr 0#32) m0 := by
    have h1 := sep_mono (P' := ExtF) (fun _ hmE => ⟨dyn0, sep_mono_r
      (fun _ hmC => ⟨0#32, 0#32, witCbInitCaches pMapBuf pIoBuf pPsetBuf, pNm, 0#64,
        by rw [sep_emp]; fperm hmC⟩) hmE⟩)
      (by fperm hCore0 :
        ((lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
            0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
          (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
           cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
           cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
           (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
           cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
           SfUnifiedHooksMem cfg sfMissCodeSpecEnv)) ⋆
         (SfEnvLiveCoreAt sfuWitRt H sfuWitEnvP lkEnvEmpty 0#64 0#64 0#64 0#64 0#64 0#64
            0#32 0#32 [] ⋆
          lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
            sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
            sfCbWitAddrs.tcCtx 0#32 0#32 ⋆ cell (t := i32) sfCbWitErr 0#32)) m0)
    fperm h1
  have hDenEnv : sfOpsDenEnvFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
      ExtF sfCbKeepMeta false m0 sfuWitEnvP lkEnvEmpty :=
    ⟨H, 0#32, 0#32, cell (t := i32) sfCbWitErr 0#32, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32,
      0#32, [], LkHeapLeOn.refl _ H, trivial, hSepOps, fun h => absurd h (by decide)⟩
  have hCval : (lkConcreteHeapDen sfuWitRt).cvalHeapOf sfCbWitOps m0 H :=
    sfCb_cvalHeapOf_of_core (by fperm hSepOps)
  have hLiveSort : LiveExprIn H pSort (.sort .zero) := witCb_liveSort0 hE0 hEns hH_pSort
  have hLivePi : LiveExprIn H pPi sfAsmPropPiExpr :=
    ⟨1#64, pSort, pSort,
      ⟨hP0, hPns, Or.inl ⟨witCbPropPiObj pSort, hH_pPi, rfl, rfl, rfl⟩⟩,
      rfl, hLiveSort, hLiveSort⟩
  have hCellM0 : ∃ RM, (cell64 pMapBuf 0#64 ⋆ RM) m0 := by
    unfold witCbInitCaches witCbInitMap SfTcCaches.mem SfMapState.mem lkExprMapBufFoot at hPack
    rw [ite_eq_right hM0] at hPack
    simp only [List.replicate_succ, lkExprMapEntriesMem, LkExprMapEntryVal.atPtr,
      LkExprMapEntryVal.empty] at hPack
    exact ⟨_, by fperm hPack⟩
  have hCellI0 : ∃ RI, (cell64 pIoBuf 0#64 ⋆ RI) m0 := by
    unfold witCbInitCaches witCbInitMap SfTcCaches.mem SfMapState.mem lkExprMapBufFoot at hPack
    rw [ite_eq_right hI0] at hPack
    simp only [List.replicate_succ, lkExprMapEntriesMem, LkExprMapEntryVal.atPtr,
      LkExprMapEntryVal.empty] at hPack
    exact ⟨_, by fperm hPack⟩
  have hCellP0 : ∃ RP, (cell64 pPsetBuf 0#64 ⋆ RP) m0 := by
    unfold witCbInitCaches witCbInitPset SfTcCaches.mem SfPsetState.mem lkExprPsetBufFoot at hPack
    rw [ite_eq_right hQ0] at hPack
    simp only [List.replicate_succ, lkExprPsetEntriesMem, LkExprPairEntryVal.atPtr,
      LkExprPairEntryVal.empty] at hPack
    exact ⟨_, by fperm hPack⟩
  let RestPack : Mem 64 → Prop :=
    lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
    lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
      sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
      sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
    cell (t := i32) sfCbWitErr 0#32 ⋆
    lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
    lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
    (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
  have hZonePack : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
      (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
      RestPack) m0 := by dsimp only [RestPack]; fperm hPack
  have hOwnSort : sfOpsDenOwnFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
      ExtF sfCbKeepMeta false m0 sfuWitEnvP lkEnvEmpty [pSort] :=
    ⟨H, 0#32, 0#32, cell (t := i32) sfCbWitErr 0#32, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32,
      0#32, [], LkHeapLeOn.refl _ H, trivial, hSepOps, fun h => absurd h (by decide),
      fun _ => witCb_extraLive_pinSafe_3buf (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hNoMpz
        hZonePack hCellM0 hCellI0 hCellP0,
      ownedDropChain_cons_nonLast hH_pSort (by decide) .nil⟩
  have hInvA := witCb_assembly_inv_of_state hS0 hSns hN0 hNns hNS hL0 hLns hLS hLN hE0 hEns hES
    hEN hEL hP0 hPns hPS hPN hPL hPE hM0 hMS hMN hML hME hMP hI0 hIS hIN hIL hIE hIP hIM
    hQ0 hQS hQN hQL hQE hQP hQM hQI hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases hwfH
    (Ψ := sfMissCodeSpecEnv) (v := fun _ => 0) (okV := fun _ => True)
    (fun cfg' hhk _ hx => Or.inr ⟨by rw [hhk]; decide, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64,
      0#64, hhk ▸ hx, sfUnifiedModeVAccelSound_miss_witness cfg' (by rw [hhk]; decide)⟩)
    (by fperm hPack)
  exact ⟨pLp, pSort, pPi, H, m0, sfCbKeepMeta_onFrame sfuWitRt ExtF, hDenEnv,
    sfOpsDenEnvFramedWf_own_nil hDenEnv, hOwnSort, ⟨H, hCval, hLiveSort⟩, ⟨H, hCval, hLivePi⟩,
    ⟨H, .sort .zero, hCval, hLiveSort, .sort rfl⟩,
    ⟨H, sfAsmPropPiExpr, hCval, hLivePi, .forallE (.sort rfl) (.sort rfl)⟩, hInvA⟩

/-! ## 2. `0`-Hypothesis Real Compiled C0 Execution of ALL `9/9` Wrappers (`0` Mocks!) -/

/-- **Witness 2 (`sfCbWit_real_compiled_wrappers_exec`, `0` hypotheses!)**:
Directly executes ALL **`9/9`** real compiled C0 wrappers in `sfCbWrapperFns ⊆ lkSfFullMod.fns`
inside zero-shadowing `sfCbFullEnv sfCbWitRo Ψ0 witCbBotAlgEnv` (`witCbBotAlgEnv := False`, ZERO
mocks, arbitrary `Ψ0`) on ONE concrete `9`-region `c0MultiHeapMod` memory `m0`:
1. `lk_sf_tc_err_to_ad_err`: `0#32 ↦ 0#32`, `14#32 ↦ 16#32`, `15#32 ↦ 15#32`,
2. `lk_sf_sync_ctx_env`: zero-call same-`env_ver` fast path on `(sfuWitSt, sfuWitEnvP)`,
3. `lk_sf_alloc_tc` + `lk_sf_free_tc`: returns `tc = 0#64` (OOM) or allocates dynamic
   `tc ≠ 0#64` and frees it via `lk_sf_free_tc(tc)`,
4. `lk_sf_ad_check(ctx, envP, 1#32, pSort, 1#64, sfCbWitErr)`: returns `0#64` (OOM) or freshly
   allocated `tOk ≠ 0#64` realizing `Sort (succ 0)` with `*sfCbWitErr = 0#32`,
5. `lk_sf_ad_ensure_sort(ctx, envP, 1#32, pSort, pPi, sfCbWitErr)`: returns `0#64` (OOM) or `pSort`,
6. `lk_sf_ad_is_prop(ctx, envP, 1#32, pSort, sfCbWitErr)`: returns `0#32` (`false`) in EVERY branch,
7. `lk_sf_ad_is_def_eq(ctx, envP, 1#32, pSort, pSort, sfCbWitErr)`: returns `0#32` (OOM) or `1#32`,
8. `lk_sf_ind_is_def_eq(ctx, envP, 0#64, 1#32, pSort, pSort)` (`SF-3b`): returns `1#32`/`2#32`! -/
theorem sfCbWit_real_compiled_wrappers_exec :
    ∃ (pSort pPi : BitVec 64) (m0 : Mem 64),
      ∀ Ψ0 : CodeSpecEnv,
        let Γ := sfCbFullEnv sfCbWitRo Ψ0 witCbBotAlgEnv
        Γ "lk_sf_tc_err_to_ad_err" [i32] [i32] (0#32, ()) m0
          (fun (r, ()) m' => r = 0#32 ∧ m' = m0) (fun _ _ _ _ => False) ∧
        Γ "lk_sf_tc_err_to_ad_err" [i32] [i32] (14#32, ()) m0
          (fun (r, ()) m' => r = 16#32 ∧ m' = m0) (fun _ _ _ _ => False) ∧
        Γ "lk_sf_tc_err_to_ad_err" [i32] [i32] (15#32, ()) m0
          (fun (r, ()) m' => r = 15#32 ∧ m' = m0) (fun _ _ _ _ => False) ∧
        Γ "lk_sf_sync_ctx_env" [i64, i64] [] (sfuWitSt, sfuWitEnvP, ()) m0
          (fun () m' => m' = m0) (fun _ _ _ _ => False) ∧
        Γ "lk_sf_alloc_tc" [i64, i64, i64, i32] [i64] (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, ()) m0
          (fun (tc, ()) m1 =>
            tc = 0#64 ∨
            (tc ≠ 0#64 ∧
             Γ "lk_sf_free_tc" [i64] [] (tc, ()) m1 (fun () _ => True) (fun _ _ _ _ => False)))
          (fun _ _ _ _ => False) ∧
        Γ "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
          (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ()) m0
          (fun (r, ()) m1 =>
            r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H' R, LiveExprIn H' r (.sort (.succ .zero)) ∧
              (cell (t := i32) sfCbWitErr 0#32 ⋆ R) m1))
          (fun _ _ _ _ => False) ∧
        Γ "lk_sf_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
          (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pPi, sfCbWitErr, ()) m0
          (fun (r, ()) m1 =>
            r = 0#64 ∨ (r = pSort ∧ ∃ R, (cell (t := i32) sfCbWitErr 0#32 ⋆ R) m1))
          (fun _ _ _ _ => False) ∧
        Γ "lk_sf_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
          (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, sfCbWitErr, ()) m0
          (fun (r, ()) _ => r = 0#32) (fun _ _ _ _ => False) ∧
        Γ "lk_sf_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
          (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pSort, sfCbWitErr, ()) m0
          (fun (r, ()) m1 =>
            r = 0#32 ∨ (r = 1#32 ∧ ∃ R, (cell (t := i32) sfCbWitErr 0#32 ⋆ R) m1))
          (fun _ _ _ _ => False) ∧
        Γ "lk_sf_ind_is_def_eq" [i64, i64, i64, i32, i64, i64] [i32]
          (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, pSort, ()) m0
          (fun (r, ()) _ => r = 1#32 ∨ r = 2#32) (fun _ _ _ _ => False) := by
  obtain ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, H, _, m0,
    _, _, _, _, _, _, _, _, _, hE0, hEns, _, _, _, _, _, _, _, _, _, _,
    hM0, _, _, _, _, _, hI0, _, _, _, _, _, _,
    hQ0, hQS, hQN, hQL, hQE, hQP, _, _, _, hH_pPi, hH_pSort, hH_pLp, hH_pNm, hH_pStr,
    hH_cases, _, _, hPack⟩ := witCb_9reg_state
  obtain ⟨htcH, hcs0H, hRcBnd, hNoMData, _, hQDisj⟩ :=
    witCb_heap_props hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases hQS hQN hQL hQE hQP
  have hLiveSort : LiveExprIn H pSort (.sort .zero) := witCb_liveSort0 hE0 hEns hH_pSort
  have hUnp : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
      (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
      cell (t := i32) sfCbWitErr 0#32 ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      (lkEnvStructMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
       cell64 (sfuWitEnvP + 48#64) 0#64 ⋆ cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
       lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
         sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
         sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       sfuWitEmptyMap.mem (sfuWitSt + 88#64) ⋆ sfuWitEmptyMap.mem (sfuWitSt + 112#64) ⋆
       sfuWitEmptyMap.mem (sfuWitSt + 136#64) ⋆ sfuWitEmptyPset.mem (sfuWitSt + 184#64) ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64)) m0 := by
    dsimp only [lkEnvFullMem, witCbInitCaches, witCbInitMap, witCbInitPset,
      SfTcCaches.mem, SfMapState.mem, SfPsetState.mem] at hPack ⊢
    fperm hPack
  refine ⟨pSort, pPi, m0, fun Ψ0 => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply sfCbFullEnv_has_tc_err_to_ad_err; exact ⟨by decide, rfl⟩
  · apply sfCbFullEnv_has_tc_err_to_ad_err; exact ⟨by decide, rfl⟩
  · apply sfCbFullEnv_has_tc_err_to_ad_err; exact ⟨by decide, rfl⟩
  · apply sfCbFullEnv_has_sync_ctx_env
    dsimp only [lkSfSyncCtxEnvSpec]
    refine ⟨sfuWitEnvP, lkTcEnvVerTag sfuWitEnvP 0#64, 0#64, _,
      by rw [ite_eq_right (by decide : sfuWitEnvP ≠ 0#64)]; fperm hUnp, ?_⟩
    have hm : lkSfMixEnvVer sfuWitEnvP 0#64 = lkTcEnvVerTag sfuWitEnvP 0#64 := rfl
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, hm]
  · apply sfCbFullEnv_has_alloc_tc
    refine sfCb_alloc_tc_twoZoneExt (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt)
      (envP := sfuWitEnvP) (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks)
      (mrd := 100#64) (fuel := 100#64) (le := 0#32) (pad := 0#32)
      (F := witCbFAlloc pNm pMapBuf pIoBuf pPsetBuf)
      (by decide) (by decide) (by decide) (by fperm hUnp)
      fun tc m1 hres => ?_
    rcases hres with ⟨rfl, _⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
    · exact Or.inl rfl
    · right; refine ⟨htc0, ?_⟩
      apply sfCbFullEnv_has_free_tc
      have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
      have hEr := sfCb_erase_ins_eq _ (cap := cap) hExtN
      refine sfCb_free_tc_twoZoneExt (rt := sfuWitRt) (st := sfuWitSt)
        (F := lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
          cell64 (sfuWitSt + 8#64) 0#64 ⋆ cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆
          cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
          cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
          witCbFAlloc pNm pMapBuf pIoBuf pPsetBuf)
        htc0 h120 hfit (AllocMap.insert_self _ _ _)
        (by
          rw [hEr]
          exact fun q c hq mF hmF =>
            sfCb_extFramed_of_bufFoot3
              (esM := List.replicate 4 LkExprMapEntryVal.empty)
              (esI := List.replicate 4 LkExprMapEntryVal.empty)
              (esP := List.replicate 4 LkExprPairEntryVal.empty)
              (F := witCbR3Buf pNm pMapBuf pIoBuf pPsetBuf 0#64 0#64 0#64 0#32 0#32)
              hM0 hI0 hQ0 List.length_replicate List.length_replicate
              List.length_replicate q c hq mF (by fperm hmF))
        (by fperm hm1) fun _ _ => trivial
  · refine sfCb_exec_ad_check_sort0 (rt := sfuWitRt) (st := sfuWitSt) (envP := sfuWitEnvP)
      (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks) (mrd := 100#64) (fuel := 100#64)
      (le := 0#32) (pad := 0#32) (oldErr := 0#32) (F := witCbFCheck pNm pIoBuf pPsetBuf)
      (by decide) (by decide) (by decide) (by decide) (by decide) hM0
      (by decide) (by decide) htcH hcs0H hRcBnd hNoMData hH_pSort hEns ⟨rfl, rfl⟩ rfl hLiveSort
      (fun errW lenM esM' hlM q c hq mF hmF =>
        sfCb_extFramed_of_bufFoot3 (esM := esM')
          (esI := List.replicate 4 LkExprMapEntryVal.empty)
          (esP := List.replicate 4 LkExprPairEntryVal.empty)
          (F := witCbR3Buf pNm pMapBuf pIoBuf pPsetBuf lenM 0#64 0#64 errW 0#32)
          hM0 hI0 hQ0 hlM List.length_replicate List.length_replicate
          q c hq mF (by fperm hmF))
      (by fperm hUnp) (fun _ _ _ _ => Or.inl rfl)
      (fun su tOk capS capT _ m4 hsu0 hsuNs _ hHsuN ht0 htNs htNeSu hHtN _ _ _ _ hm4 => ?_)
    have hErr4 : ∃ R, (cell (t := i32) sfCbWitErr 0#32 ⋆ R) m4 :=
      witCb_sep_left_ex hm4 fun _ h1 => witCb_sep_left_ex h1 fun _ h2 =>
        witCb_sep_left_ex h2 fun _ h3 => witCb_sep_left_ex h3 fun _ h4 =>
          witCb_sep_left_ex h4 fun _ h5 => witCb_sep_left_ex h5 fun _ h6 =>
            witCb_sep_left_ex h6 fun _ h7 => witCb_sep_left_ex h7 fun _ h8 =>
              witCb_sep_left_ex h8 fun _ h9 => witCb_sep_right_ex h9
    obtain ⟨Re4, hRe4⟩ := hErr4
    have hsuNeS : su ≠ pSort := fun h => by rw [h, hH_pSort] at hHsuN; cases hHsuN
    have htNeS : tOk ≠ pSort := fun h => by rw [h, hH_pSort] at hHtN; cases hHtN
    let oS : LkHeapObj :=
      ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
    let oT : LkHeapObj :=
      ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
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
    right; refine ⟨ht0, (H2.incAtN pSort 1).incAtN tOk 1, Re4, ?_, hRe4⟩
    exact ⟨su, ⟨ht0, htNs, Or.inl ⟨_, hH3t, by rfl, by rfl, rfl⟩⟩,
      ⟨1#64, ⟨hsu0, hsuNs, Or.inl ⟨oS, hH3su, by rfl, by rfl, rfl⟩⟩,
        rfl⟩, by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  · refine sfCb_exec_ad_ensure_sort_sort (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt)
      (envP := sfuWitEnvP) (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks)
      (mrd := 100#64) (fuel := 100#64) (le := 0#32) (pad := 0#32) (oldErr := 0#32)
      (F := witCbFEnsure pNm pMapBuf pIoBuf pPsetBuf)
      (by decide) (by decide) (by decide) (by decide) hE0 hH_pSort hEns rfl
      (fun errW q c hq mF hmF =>
        sfCb_extFramed_of_bufFoot3
          (esM := List.replicate 4 LkExprMapEntryVal.empty)
          (esI := List.replicate 4 LkExprMapEntryVal.empty)
          (esP := List.replicate 4 LkExprPairEntryVal.empty)
          (F := witCbR3Buf pNm pMapBuf pIoBuf pPsetBuf 0#64 0#64 0#64 errW 0#32)
          hM0 hI0 hQ0 List.length_replicate List.length_replicate
          List.length_replicate q c hq mF (by fperm hmF))
      (by fperm hUnp) (fun _ _ => Or.inl rfl)
      (fun m4 hm4 => Or.inr ⟨rfl, witCb_sep_left_ex hm4 fun _ h1 =>
        witCb_sep_left_ex h1 fun _ h2 => witCb_sep_left_ex h2 fun _ h3 =>
          witCb_sep_left_ex h3 fun _ h4 => witCb_sep_left_ex h4 fun _ h5 =>
            witCb_sep_left_ex h5 fun _ h6 => witCb_sep_left_ex h6 fun _ h7 =>
              witCb_sep_right_ex h7⟩)
  · refine sfCb_exec_ad_is_prop_sort0 (rt := sfuWitRt) (st := sfuWitSt) (envP := sfuWitEnvP)
      (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks) (mrd := 100#64) (fuel := 100#64)
      (le := 0#32) (pad := 0#32) (oldErr := 0#32) (F := witCbFIsProp pNm pMapBuf pPsetBuf)
      (by decide) (by decide) (by decide) (by decide) (by decide) hI0
      (by decide) (by decide) htcH hcs0H hRcBnd hNoMData hH_pSort hEns ⟨rfl, rfl⟩ rfl hLiveSort
      (fun errW lenI esI' hlI q c hq mF hmF =>
        sfCb_extFramed_of_bufFoot3
          (esM := List.replicate 4 LkExprMapEntryVal.empty)
          (esI := esI')
          (esP := List.replicate 4 LkExprPairEntryVal.empty)
          (F := witCbR3Buf pNm pMapBuf pIoBuf pPsetBuf 0#64 lenI 0#64 errW 0#32)
          hM0 hI0 hQ0 List.length_replicate hlI List.length_replicate
          q c hq mF (by fperm hmF))
      (by fperm hUnp) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
  · refine sfCb_exec_ad_is_def_eq_refl (rt := sfuWitRt) (st := sfuWitSt) (envP := sfuWitEnvP)
      (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks) (mrd := 100#64) (fuel := 100#64)
      (le := 0#32) (pad := 0#32) (oldErr := 0#32) (F := witCbFIsDefEq pNm pMapBuf pIoBuf)
      (by decide) (by decide) (by decide) (by decide) hQ0
      (by decide) (by decide) htcH hcs0H hLiveSort hQDisj (AllocMap.insert_self _ _ _)
      (fun errW lenP esP' hlP q c hq mF hmF =>
        sfCb_extFramed_of_bufFoot3
          (esM := List.replicate 4 LkExprMapEntryVal.empty)
          (esI := List.replicate 4 LkExprMapEntryVal.empty)
          (esP := esP')
          (F := witCbR3Buf pNm pMapBuf pIoBuf pPsetBuf 0#64 0#64 lenP errW 0#32)
          hM0 hI0 hQ0 List.length_replicate List.length_replicate hlP
          q c hq mF (by fperm hmF))
      (by fperm hUnp) (fun _ _ => Or.inl rfl)
      (fun _ _ _ _ _ _ m4 hm4 => Or.inr ⟨rfl, witCb_sep_left_ex hm4 fun _ h1 =>
        witCb_sep_left_ex h1 fun _ h2 => witCb_sep_left_ex h2 fun _ h3 =>
          witCb_sep_left_ex h3 fun _ h4 => witCb_sep_left_ex h4 fun _ h5 =>
            witCb_sep_left_ex h5 fun _ h6 => witCb_sep_left_ex h6 fun _ h7 =>
              witCb_sep_left_ex h7 fun _ h8 => witCb_sep_left_ex h8 fun _ h9 =>
                witCb_sep_right_ex h9⟩)
  · refine sfCb_exec_ind_is_def_eq_refl (rt := sfuWitRt) (st := sfuWitSt) (envP := sfuWitEnvP)
      (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks) (mrd := 100#64) (fuel := 100#64)
      (le := 0#32) (pad := 0#32) (F := witCbFIndDefEq pNm pMapBuf pIoBuf)
      (by decide) (by decide) (by decide) hQ0
      (by decide) (by decide) htcH hcs0H hLiveSort hQDisj (AllocMap.insert_self _ _ _)
      (fun le' lenP esP' hlP q c hq mF hmF =>
        sfCb_extFramed_of_bufFoot3
          (esM := List.replicate 4 LkExprMapEntryVal.empty)
          (esI := List.replicate 4 LkExprMapEntryVal.empty)
          (esP := esP')
          (F := witCbR3Buf pNm pMapBuf pIoBuf pPsetBuf 0#64 0#64 lenP 0#32 le')
          hM0 hI0 hQ0 List.length_replicate List.length_replicate hlP
          q c hq mF (by fperm hmF))
      (by fperm hUnp) (fun _ _ _ _ _ _ hr _ _ => hr)

end

private def witCbBridgeGuard (pSort : BitVec 64) (m0 : Mem 64) :
    Sym → (as bs : List Ty) → Tup Val as → Mem 64 → Prop := fun f as bs xs m =>
  m = m0 ∧
  ((f = "lk_sf_ad_check" ∧ ∃ (heq : as = [i64, i64, i32, i64, i64, i64]), bs = [i64] ∧
      cast (congrArg (Tup Val) heq) xs =
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ())) ∨
   (f = "lk_sf_ad_ensure_sort" ∧ ∃ (heq : as = [i64, i64, i32, i64, i64, i64]) (tyP : BitVec 64),
      bs = [i64] ∧
      cast (congrArg (Tup Val) heq) xs =
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, tyP, sfCbWitErr, ())) ∨
   (f = "lk_sf_ad_is_prop" ∧ ∃ (heq : as = [i64, i64, i32, i64, i64]), bs = [i32] ∧
      cast (congrArg (Tup Val) heq) xs = (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, sfCbWitErr, ())) ∨
   (f = "lk_sf_ad_is_def_eq" ∧ ∃ (heq : as = [i64, i64, i32, i64, i64, i64]), bs = [i32] ∧
      cast (congrArg (Tup Val) heq) xs =
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pSort, sfCbWitErr, ())))

private theorem witCb_bridge_check {pNm pLp pSort pMapBuf pIoBuf pPsetBuf : BitVec 64}
    {H : LkHeapMap} {budC : VBudget} {m0 : Mem 64}
    (hE0 : pSort ≠ 0#64) (hEns : isTaggedScalar pSort = false) (hELt : pSort.toNat < 2 ^ 56)
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hH_pSort : H pSort = some witCbSort0Obj)
    (htcH : LkHeapTcWf 16 H) (hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hRcBnd : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hNoMpz : ∀ q o, H q = some o → o.pay.mpzBuf? = none)
    (hSortHdr0 : ∃ R, (cell64 pSort witCbSort0Obj.hdr.toWord ⋆ cell64 (pSort + 8#64) 1#64 ⋆ R) m0)
    (hCov0 : ∀ He, (lkConcreteHeapDen sfuWitRt).cvalHeapOf sfCbWitOps m0 He →
      ∀ p eE, LiveExprIn He p eE → LiveExprIn H p eE ∧ True)
    (hHookPsi : ∀ mH, lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 mH →
      SfUnifiedHooksMem
        ({ base := { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64,
                     envP := sfuWitEnvP, envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks,
                     natMax := 1024#64, M := 16, rtNe := by decide, tc8Ne := by decide },
           R_env := rcUnit pLp, envPNe := by decide } :
          SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty (fun _ _ _ _ _ _ => False) lkEnvEmpty
            (fun _ => 0) (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
              (fun _ => 0) = fun i => us.getD i 0)) (witCbRealPsi (witCbBridgeGuard pSort m0)) mH)
    (hDrop0 : ∀ {os},
      let cfg0 : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty
          (fun _ _ _ _ _ _ => False) lkEnvEmpty
          (fun _ => 0) (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
            (fun _ => 0) = fun i => us.getD i 0) :=
        { base := { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64,
                    envP := sfuWitEnvP, envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks,
                    natMax := 1024#64, M := 16, rtNe := by decide, tc8Ne := by decide },
          R_env := rcUnit pLp, envPNe := by decide }
      let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
        sfuWitHooks 100#64 100#64 0#32 1024#64
        (SfUnifiedHooksMem cfg0 (witCbRealPsi (witCbBridgeGuard pSort m0))) emp
      (sfOpsLkHeapDenFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
        ExtF sfCbKeepMeta VEnv.empty lkEnvEmpty [] false).denOwn m0 sfuWitEnvP lkEnvEmpty os →
      ∃ He, (∀ q o1, He q = some o1 → ∃ o2, H q = some o2 ∧ o1.hdr.rc.toNat = o2.hdr.rc.toNat ∧
        0 < o1.hdr.rc.toNat ∧ o1.hdr.rc.toNat < 100) ∧ OwnedDropChain (fun _ => True) He os)
    (hUnp : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
         (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
       cell (t := i32) sfCbWitErr 0#32 ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
       lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
       lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
       lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
       (lkEnvStructMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
        cell64 (sfuWitEnvP + 48#64) 0#64 ⋆ cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
        lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
          sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
          sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
        lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
          0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
        lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
        sfuWitEmptyMap.mem (sfuWitSt + 88#64) ⋆ sfuWitEmptyMap.mem (sfuWitSt + 112#64) ⋆
        sfuWitEmptyMap.mem (sfuWitSt + 136#64) ⋆ sfuWitEmptyPset.mem (sfuWitSt + 184#64) ⋆
        lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64)) m0)
    {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64}
    {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i64]} :
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    let Ψ := witCbRealPsi (witCbBridgeGuard pSort m0)
    let Γcb := witCbGuardedEnv (witCbBridgeGuard pSort m0)
    let cfg0 : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty (fun _ => 0)
        (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
          (fun _ => 0) = fun i => us.getD i 0) :=
      { base := { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                  envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64,
                  M := 16, rtNe := by decide, tc8Ne := by decide },
        R_env := rcUnit pLp, envPNe := by decide }
    let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
      sfuWitHooks 100#64 100#64 0#32 1024#64 (SfUnifiedHooksMem cfg0 Ψ) emp
    let den := sfOpsLkHeapDenFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
      ExtF sfCbKeepMeta VEnv.empty lkEnvEmpty [] false
    den.denEnv m sfuWitEnvP lkEnvEmpty → den.denOwn m sfuWitEnvP lkEnvEmpty os →
    den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
    lps.Nodup → lkCheckNoMVarNoFVarPure eE = 0 → lkCheckNoLooseBVarsPure eE = true →
    (∀ us : List Nat, us.length = lps.length → True →
      LkExprLevelsBound (fun k => k ≤ 8) budC VEnv.empty lps (fun i => us.getD i 0) eE) →
    Ψ sfCbWitAddrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
      (sfCbWitAddrs.tcCtx, sfuWitEnvP, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
    ∃ (H' : LkHeapMap) (S : BitVec 64 → Prop),
      LiveFootprint H' S ∧ S ePtr ∧ LiveExprIn H' ePtr eE ∧ LiveLpsIn H' lpsPtr lps ∧
      (∀ us : List Nat, us.length = lps.length → True →
        TrExprCohSub (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty lps (fun i => us.getD i 0)
          .empty eE) ∧
      ∀ us : List Nat, us.length = lps.length → True →
        Γcb "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
          (sfCbWitAddrs.tcCtx, sfuWitEnvP, 1#32, ePtr, lpsPtr, errPtr, ()) m
          (fun (raw, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
              ∃ H1 rE, BorrowStepH S H' H1 ∧ LiveExprIn H1 raw rE ∧
                (∀ H'' rE', BorrowStepH S H' H'' → LiveExprIn H'' raw rE' →
                  (lkConcreteHeapDen sfuWitRt).cvalHeapOf sfCbWitOps m1 H'' → rE' = rE) ∧
                (lkConcreteHeapDen sfuWitRt).cvalHeapOf sfCbWitOps m1 H1 ∧
                (∀ r', TrExprS VEnv.empty lkEnvEmpty lps .empty rE r' → den.denVExpr m1 raw r') ∧
                TcInferPostCastB (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty lps
                  (fun i => us.getD i 0) H1 .empty eE raw ∧
                den.denEnv m1 sfuWitEnvP lkEnvEmpty ∧
                den.denOwn m1 sfuWitEnvP lkEnvEmpty (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
          (fun _ _ _ _ => False) := by
  intro oc Ψ Γcb cfg0 ExtF den _ hOwn hLps hExpr _ _ _ _ hSpec
  have hLiveSort : LiveExprIn H pSort (.sort .zero) := witCb_liveSort0 hE0 hEns hH_pSort
  have hIncEq : ∀ (M : LkHeapMap) (p : BitVec 64) (o : LkHeapObj), M p = some o →
      M.incAtN p 1 = M.insert p { o with hdr := lkIncRcN o.hdr 1 } := fun M p o h => by
    unfold LkHeapMap.incAtN; rw [h]
  rcases hSpec with ⟨h4, _, _⟩ | ⟨_, f, hf, ⟨hmEq, hG⟩, _⟩
  · exact absurd h4 (by decide)
  · subst m
    have hfEq : f = "lk_sf_ad_check" := witCbRo_inj hf (by simp [sfCbWitRo])
    subst hfEq
    rcases hG with ⟨_, heq, _, hxs⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try (cases h)
    dsimp only [cast_eq] at hxs
    injection hxs with _ h2; injection h2 with _ h3; injection h3 with _ h4
    injection h4 with heP h5; injection h5 with hlP h6; injection h6 with hErP _
    subst ePtr; subst lpsPtr; subst errPtr
    have hlpsNil : lps = [] := by
      rcases hLps with ⟨_, _, hL⟩
      cases lps with
      | nil => rfl
      | cons _ _ => rcases hL with ⟨_, _, ⟨_, hns, _⟩, _⟩; exact absurd hns (by decide)
    subst hlpsNil
    have heSort : eE = .sort .zero := by
      rcases hExpr with ⟨He, hcv, hle⟩
      exact witCb_liveExpr_sort0_det (witCb_invOfCval hcv) rfl hSortHdr0 hle
    subst heSort
    have hFP : LiveFootprint H (fun p => p = pSort ∨ p = 1#64) := by
      refine ⟨fun p q hSp hedge => ?_, ?_⟩
      · rcases hSp with rfl | rfl
        · rcases hedge with ⟨tag, objs, sc, hc, hq⟩ | ⟨elems, ha, _⟩
          · rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
            · rw [hH_pSort] at ho; injection ho with ho; subst ho
              simp only [witCbSort0Obj, LkObjPayload.ctor.injEq] at hpay
              rw [← hpay.1] at hq; simp only [List.mem_singleton] at hq; exact Or.inr hq
            · cases hp
          · rcases ha with ⟨_, _, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
            · rw [hH_pSort] at ho; injection ho with ho; subst ho; cases hpay
            · cases hp
        · rcases hedge with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
            exact absurd hns (by decide)
      · rintro _ (rfl | rfl)
        · exact Or.inr (Or.inr ⟨witCbSort0Obj, hH_pSort⟩)
        · exact Or.inr (Or.inl (by decide))
    refine ⟨H, fun p => p = pSort ∨ p = 1#64, hFP, Or.inl rfl,
      hLiveSort, rfl, fun _ _ _ => ⟨fun _ _ _ _ => .sort, trivial⟩,
      fun us _ _ => ⟨by decide, ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩, fun Ψ0 => ?_⟩⟩
    dsimp only [sfCbWitAddrs]
    refine sfCb_exec_ad_check_sort0 (rt := sfuWitRt) (st := sfuWitSt) (envP := sfuWitEnvP)
      (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks) (mrd := 100#64) (fuel := 100#64)
      (le := 0#32) (pad := 0#32) (oldErr := 0#32) (F := witCbFCheck pNm pIoBuf pPsetBuf)
      (by decide) (by decide) (by decide) (by decide) (by decide) hM0
      (by decide) (by decide) htcH hcs0H hRcBnd hNoMData hH_pSort hEns ⟨rfl, rfl⟩ rfl hLiveSort
      (fun errW lenM esM' hlM q c hq mF hmF =>
        sfCb_extFramed_of_bufFoot3 (esM := esM')
          (esI := List.replicate 4 LkExprMapEntryVal.empty)
          (esP := List.replicate 4 LkExprPairEntryVal.empty)
          (F := witCbR3Buf pNm pMapBuf pIoBuf pPsetBuf lenM 0#64 0#64 errW 0#32)
          hM0 hI0 hQ0 hlM List.length_replicate List.length_replicate
          q c hq mF (by fperm hmF))
      (by fperm hUnp) (fun _ _ _ _ _ hne => absurd rfl hne)
      (fun su tOk capS capT esM' m4 hsu0 hsuNs hsuNe1 hHsuN ht0 htNs htNeSu hHtN hCsS hCsT
        hlM hdM hm4 _ _ => ?_)
    let oS : LkHeapObj :=
      ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
    let oT : LkHeapObj :=
      ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
    let H2 := (H.insert su oS).insert tOk oT
    let H3 := (H2.incAtN pSort 1).incAtN tOk 1
    have hsuNeS : su ≠ pSort := fun h => by rw [h, hH_pSort] at hHsuN; cases hHsuN
    have htNeS : tOk ≠ pSort := fun h => by rw [h, hH_pSort] at hHtN; cases hHtN
    have hH2t : H2 tOk = some oT := by simp [H2, LkHeapMap.insert]
    have hH2su : H2 su = some oS := by simp [H2, LkHeapMap.insert, Ne.symm htNeSu]
    have hH2s : H2 pSort = some witCbSort0Obj := by
      simp [H2, LkHeapMap.insert, Ne.symm hsuNeS, Ne.symm htNeS, hH_pSort]
    have hH2p_t : (H2.incAtN pSort 1) tOk = some oT := by
      rw [hIncEq H2 pSort witCbSort0Obj hH2s]; simp [LkHeapMap.insert, htNeS, hH2t]
    have hH3t : H3 tOk = some { oT with hdr := lkIncRcN oT.hdr 1 } := by
      dsimp only [H3]; rw [hIncEq _ tOk oT hH2p_t]; simp [LkHeapMap.insert]
    have hH3su : H3 su = some oS := by
      dsimp only [H3]; rw [hIncEq _ tOk oT hH2p_t]
      simp only [LkHeapMap.insert, Ne.symm htNeSu, ↓reduceIte]
      rw [hIncEq H2 pSort witCbSort0Obj hH2s]
      simp only [LkHeapMap.insert, hsuNeS, ↓reduceIte, hH2su]
    have hExt1 : LkHeapExt H H3 :=
      (lkHeapExt_of_alloc hHsuN).trans
        ((lkHeapExt_of_alloc (by simp [LkHeapMap.insert, htNeSu, hHtN])).trans
          ((lkHeapExt_of_incAtN H2 pSort).trans (lkHeapExt_of_incAtN (H2.incAtN pSort 1) tOk)))
    have hcs3 : ∀ q o, H3 q = some o → LkObjCsSzWf o := fun q o hq => by
      dsimp only [H3] at hq; rw [hIncEq _ tOk oT hH2p_t] at hq
      by_cases hqt : q = tOk
      · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        intro os sc hp; exact hCsT os sc hp
      · simp only [LkHeapMap.insert, hqt, ↓reduceIte] at hq
        rw [hIncEq H2 pSort witCbSort0Obj hH2s] at hq
        by_cases hqs : q = pSort
        · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
          intro os sc hp; exact hcs0H pSort witCbSort0Obj hH_pSort os sc hp
        · simp only [LkHeapMap.insert, hqs, ↓reduceIte] at hq
          by_cases hqsu : q = su
          · subst q; rw [hH2su] at hq; cases hq; exact hCsS
          · simp only [H2, LkHeapMap.insert, hqt, hqsu, ↓reduceIte] at hq; exact hcs0H q o hq
    have hNoMpz3 : ∀ q o, H3 q = some o → o.pay.mpzBuf? = none := fun q o hq => by
      dsimp only [H3] at hq; rw [hIncEq _ tOk oT hH2p_t] at hq
      by_cases hqt : q = tOk
      · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq; rfl
      · simp only [LkHeapMap.insert, hqt, ↓reduceIte] at hq
        rw [hIncEq H2 pSort witCbSort0Obj hH2s] at hq
        by_cases hqs : q = pSort
        · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq; rfl
        · simp only [LkHeapMap.insert, hqs, ↓reduceIte] at hq
          by_cases hqsu : q = su
          · subst q; rw [hH2su] at hq; cases hq; rfl
          · simp only [H2, LkHeapMap.insert, hqt, hqsu, ↓reduceIte] at hq; exact hNoMpz q o hq
    obtain ⟨hDenE4, hCval4, hOwn4, hMonoE4, hMonoV4⟩ :=
      witCb_packPost hELt hM0 hI0 hQ0 hExt1.1 hcs3 hNoMpz3 hCov0 hlM
        List.length_replicate List.length_replicate hdM (Or.inl rfl) (Or.inl rfl) hHookPsi
        (by fperm hm4)
    have hLiveS1 : LiveExprIn H3 tOk (.sort (.succ .zero)) :=
      ⟨su, ⟨ht0, htNs, Or.inl ⟨_, hH3t, rfl, rfl, rfl⟩⟩,
        ⟨1#64, ⟨hsu0, hsuNs, Or.inl ⟨oS, hH3su, rfl, rfl, rfl⟩⟩,
          rfl⟩, by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
    have hZone4 : (LkTwoZoneExtInv sfuWitRt H3 LkPersistMap.empty
        (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
        (cell (t := i32) sfCbWitErr 0#32 ⋆
         lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
         cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
         cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 1#64 ⋆
         lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆ witCbFCheck pNm pIoBuf pPsetBuf)) m4 := by
      fperm hm4
    have hTCell : ∃ R, (cell64 tOk (lkIncRcN oT.hdr 1).toWord ⋆ cell64 (tOk + 8#64) su ⋆ R) m4 := by
      obtain ⟨Rt, hRt⟩ := sfCb_twoZoneExt_extract_obj hH3t hZone4
      unfold LkHeapObj.atPtr LkObjPayload.atPtr at hRt
      simp only [oT, array64_cons, array64_nil, sep_emp] at hRt
      rw [witCb_hdr_atPtr_eq_cell64_w] at hRt; exact ⟨_, by fperm hRt⟩
    have hSCell : ∃ R, (cell64 su oS.hdr.toWord ⋆ cell64 (su + 8#64) 1#64 ⋆ R) m4 := by
      obtain ⟨Rs, hRs⟩ := sfCb_twoZoneExt_extract_obj hH3su hZone4
      unfold LkHeapObj.atPtr LkObjPayload.atPtr at hRs
      simp only [oS, array64_cons, array64_nil, sep_emp] at hRs
      rw [witCb_hdr_atPtr_eq_cell64_w] at hRs; exact ⟨_, by fperm hRs⟩
    have hOwnTok : OwnedDropChain (fun _ => True) H3 (tOk :: os) := by
      obtain ⟨He, hHeRc, hChain0⟩ := hDrop0 hOwn
      refine ownedDropChain_cons_nonLast hH3t
        (by simp [oT, lkMkCtorHdr, lkIncRcN, lkRcIsLastRef]; decide) ?_
      refine sfCb_ownedDropChain_rc_mono (fun _ _ _ => trivial)
        (fun q o1 hq => let ⟨_, _, _, hp, hl⟩ := hHeRc q o1 hq; ⟨hp, hl⟩)
        (fun q o1 hq => ?_) hChain0
      obtain ⟨o2, ho2, hrcEq, _, _⟩ := hHeRc q o1 hq
      have hqt : q ≠ tOk := fun h => by rw [h, hHtN] at ho2; cases ho2
      have hqsu : q ≠ su := fun h => by rw [h, hHsuN] at ho2; cases ho2
      by_cases hqs : q = pSort
      · subst q; rw [hH_pSort] at ho2; cases ho2
        refine ⟨{ witCbSort0Obj with hdr := lkIncRcN witCbSort0Obj.hdr 1 }, ?_, ?_, ?_⟩
        · simp only [LkHeapMap.insert, hqt, ↓reduceIte]; dsimp only [H3]
          rw [hIncEq _ tOk oT hH2p_t]; simp only [LkHeapMap.insert, hqt, ↓reduceIte]
          rw [hIncEq H2 pSort witCbSort0Obj hH2s]; simp [LkHeapMap.insert]
        · rw [hrcEq]; decide
        · decide
      · refine ⟨o2, ?_, ?_, (hRcBnd q o2 ho2).2⟩
        · simp only [LkHeapMap.insert, hqt, ↓reduceIte]; dsimp only [H3]
          rw [hIncEq _ tOk oT hH2p_t]; simp only [LkHeapMap.insert, hqt, ↓reduceIte]
          rw [hIncEq H2 pSort witCbSort0Obj hH2s]; simp only [LkHeapMap.insert, hqs, ↓reduceIte]
          simp [H2, LkHeapMap.insert, hqt, hqsu, ho2]
        · exact Nat.le_of_eq hrcEq
    exact ⟨H3, .sort (.succ .zero), borrowStepH_of_heapExt hExt1, hLiveS1,
      fun H'' rE' _ hle'' hcv'' =>
        witCb_liveExpr_sort1_det (witCb_invOfCval hcv'') hsuNe1
          rfl rfl hTCell hSCell hle'',
      hCval4, fun r' htr => ⟨H3, .sort (.succ .zero), hCval4, hLiveS1, htr⟩,
      ⟨.sort (.succ .zero), .sort .zero, .sort (.succ .zero), .succ (.succ .zero),
        hLiveS1, rfl, ⟨fun _ _ _ _ => .sort, trivial⟩,
        .sort rfl (by simp [VLevel.eval]), .sort rfl, .sort rfl,
        .sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]),
        by simp [VLevel.eval],
        .sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])⟩,
      hDenE4, hOwn4 _ hOwnTok, hMonoE4, hMonoV4⟩

private theorem witCb_isDefEq_heap_props {pSort : BitVec 64} {H H' He : LkHeapMap}
    {os : List (BitVec 64)}
    (hH_pSort : H pSort = some witCbSort0Obj)
    (hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hRcBnd : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hNoMpz : ∀ q o, H q = some o → o.pay.mpzBuf? = none)
    (hHeRc : ∀ q o1, He q = some o1 →
      ∃ o2, H q = some o2 ∧ o1.hdr.rc.toNat = o2.hdr.rc.toNat ∧
        0 < o1.hdr.rc.toNat ∧ o1.hdr.rc.toNat < 100)
    (hChain0 : OwnedDropChain (fun _ => True) He os)
    (hHeq : H' = H ∨ H' = (H.incAtN pSort 1).incAtN pSort 1) :
    H ⊆_heap H' ∧ (∀ q o, H' q = some o → LkObjCsSzWf o) ∧
    (∀ q o, H' q = some o → o.pay.mpzBuf? = none) ∧
    OwnedDropChain (fun _ => True) H' os := by
  have hIncEq : ∀ (M : LkHeapMap) (p : BitVec 64) (o : LkHeapObj), M p = some o →
      M.incAtN p 1 = M.insert p { o with hdr := lkIncRcN o.hdr 1 } := fun M p o h => by
    unfold LkHeapMap.incAtN; rw [h]
  rcases hHeq with hEq | hEq
  · subst H'
    exact ⟨LkHeapLeOn.refl _ H, hcs0H, hNoMpz,
      sfCb_ownedDropChain_rc_mono (fun _ _ _ => trivial)
        (fun q o1 hq => let ⟨_, _, _, hp, hl⟩ := hHeRc q o1 hq; ⟨hp, hl⟩)
        (fun q o1 hq =>
          let ⟨o2, ho2, hrc, _, hl⟩ := hHeRc q o1 hq; ⟨o2, ho2, by omega, by omega⟩)
        hChain0⟩
  · subst H'
    have hExt2 :=
      (lkHeapExt_of_incAtN H pSort).trans (lkHeapExt_of_incAtN (H.incAtN pSort 1) pSort)
    have hS1 : (H.incAtN pSort 1) pSort =
        some { witCbSort0Obj with hdr := lkIncRcN witCbSort0Obj.hdr 1 } := by
      rw [hIncEq H pSort witCbSort0Obj hH_pSort]; simp [LkHeapMap.insert]
    refine ⟨hExt2.1, fun q o hq => ?_, fun q o hq => ?_, ?_⟩
    · rw [hIncEq _ pSort _ hS1] at hq
      by_cases hqs : q = pSort
      · subst q
        simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        intro os sc hp; exact hcs0H pSort witCbSort0Obj hH_pSort os sc hp
      · simp only [LkHeapMap.insert, hqs, ↓reduceIte] at hq
        rw [hIncEq H pSort witCbSort0Obj hH_pSort] at hq
        simp only [LkHeapMap.insert, hqs, ↓reduceIte] at hq; exact hcs0H q o hq
    · rw [hIncEq _ pSort _ hS1] at hq
      by_cases hqs : q = pSort
      · subst q
        simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq; rfl
      · simp only [LkHeapMap.insert, hqs, ↓reduceIte] at hq
        rw [hIncEq H pSort witCbSort0Obj hH_pSort] at hq
        simp only [LkHeapMap.insert, hqs, ↓reduceIte] at hq; exact hNoMpz q o hq
    · refine sfCb_ownedDropChain_rc_mono (fun _ _ _ => trivial)
        (fun q o1 hq => let ⟨_, _, _, hp, hl⟩ := hHeRc q o1 hq; ⟨hp, hl⟩)
        (fun q o1 hq => ?_) hChain0
      obtain ⟨o2, ho2, hrcEq, _, _⟩ := hHeRc q o1 hq
      by_cases hqs : q = pSort
      · subst q; rw [hH_pSort] at ho2; cases ho2
        refine ⟨{ witCbSort0Obj with hdr := lkIncRcN (lkIncRcN witCbSort0Obj.hdr 1) 1 },
          by rw [hIncEq _ pSort _ hS1]; simp [LkHeapMap.insert],
          by rw [hrcEq]; decide, by decide⟩
      · refine ⟨o2, ?_, Nat.le_of_eq hrcEq, (hRcBnd q o2 ho2).2⟩
        rw [hIncEq _ pSort _ hS1]; simp only [LkHeapMap.insert, hqs, ↓reduceIte]
        rw [hIncEq H pSort witCbSort0Obj hH_pSort]; simp [LkHeapMap.insert, hqs, ho2]

public section

/-! ## 3. `0`-Hypothesis Non-Vacuous `SfCompiledCbBridgeH`, `TcSoundOpsBCast`, & Obstruction 4 -/

/-- **Witness 3 (`sfCbWit_bridges_and_tcSoundOpsBCast_inhabited`, `0` hypotheses!)**:
On ONE concrete `9`-region `c0MultiHeapMod` finite `m0 : Mem 64` with **ZERO mocks**
(`witCbBotAlgEnv := False`) and **non-vacuous** `(Γcb, Ψ)` (`¬ Ψ 0xDEAD#64 ... True False`,
`¬ Ψ 0x90000#64 ... False False`, AND positively inhabited on all `4` real compiled callbacks!),
jointly proves (`0` hypotheses!):
1. `CodeSpecMono Ψ`, `CodeSpecAll Ψ`, `CodeSpec.Conforms sfCbWitRo Γcb Ψ`,
   `Γcb ≤ sfCbFullEnv sfCbWitRo Ψ witCbBotAlgEnv`, AND explicit non-vacuity refutations,
2. **Track-1 `SfCompiledCbBridgeH`** on `SF-3a`'s real `sfOpsLkHeapDenFramedWf` (`KeepMeta :=
   sfCbKeepMeta`, `ExtFrame := sfCbStaticExtFrame ...`),
3. Fires `sfCb_tcSoundOpsBCast_of_compiled_wrappers` producing literal
   **`TcSoundOpsBCast (fun k => k ≤ 8) budC VEnv.empty oc (fun _ => True) den sfCbWitAddrs Ψ
     lkEnvEmpty sfuWitEnvP`**!
4. Instantiates **Obstruction 4** (`¬ SfAssemblyCallbackBridgeH ...`) on `den` & `cfgOf`! -/
theorem sfCbWit_bridges_and_tcSoundOpsBCast_inhabited :
    ∃ (pLp pSort pPi : BitVec 64) (H : LkHeapMap) (m0 : Mem 64)
      (budC : VBudget) (Ψ : CodeSpecEnv) (Γcb : Env),
      let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
      let cfgOf : (v : Nat → Nat) →
          SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty v
            (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
              v = fun i => us.getD i 0) := fun _ =>
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
        sfuWitHooks 100#64 100#64 0#32 1024#64
        (SfUnifiedHooksMem (cfgOf (fun _ => 0)) Ψ) emp
      let den := sfOpsLkHeapDenFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
        ExtF sfCbKeepMeta VEnv.empty lkEnvEmpty [] false
      CodeSpecMono Ψ ∧
      CodeSpecAll Ψ ∧
      (∀ f as bs xs m Q X, Γcb f as bs xs m Q X →
        sfCbFullEnv sfCbWitRo Ψ witCbBotAlgEnv f as bs xs m Q X) ∧
      CodeSpec.Conforms sfCbWitRo Γcb Ψ ∧
      (¬ Ψ 0xDEAD#64 [] [] () m0 (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (¬ Ψ 0x90000#64 [i64, i64, i64, i64] [i64] (0#64, 0#64, 0#64, 0#64, ()) m0
        (fun _ _ => False) (fun _ _ _ _ => False)) ∧
      (Ψ sfCbWitAddrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ()) m0
        (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (Ψ sfCbWitAddrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pPi, sfCbWitErr, ()) m0
        (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (Ψ sfCbWitAddrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, sfCbWitErr, ()) m0
        (fun (r, ()) _ => r = 0#32) (fun _ _ _ _ => False)) ∧
      (Ψ sfCbWitAddrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pSort, sfCbWitErr, ()) m0
        (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      SfCompiledCbBridgeH (fun k => k ≤ 8) budC VEnv.empty oc (fun _ => True)
        sfCbWitRo Ψ Γcb witCbBotAlgEnv sfuWitRt 0#64 sfuWitSt sfuWitEnvP sfCbWitOps sfCbWitAddrs
        H (fun _ => True) ExtF sfCbKeepMeta lkEnvEmpty [] false ∧
      TcSoundOpsBCast (fun k => k ≤ 8) budC VEnv.empty oc (fun _ => True) den sfCbWitAddrs
        Ψ lkEnvEmpty sfuWitEnvP ∧
      (¬ SfAssemblyCallbackBridgeH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc
        (fun _ => True) sfCbWitRo Ψ witCbBotAlgEnv den sfCbWitAddrs lkEnvEmpty sfuWitEnvP sfuWitTc
        (fun v => SfAssemblyInvH (cfgOf v) Ψ)) := by
  obtain ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, H, _, m0,
    _, _, _, _, _, _, _, _, _, hE0, hEns, hELt, _, _, _,
    hP0, hPns, _, _, _, _, hM0, _, _, _, _, _, hI0, _, _, _, _, _, _,
    hQ0, hQS, hQN, hQL, hQE, hQP, _, _, _, hH_pPi, hH_pSort, hH_pLp, hH_pNm, hH_pStr,
    hH_cases, _, hDel0, hPack⟩ := witCb_9reg_state
  obtain ⟨htcH, hcs0H, hRcBnd, hNoMData, hNoMpz, hQDisj⟩ :=
    witCb_heap_props hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases hQS hQN hQL hQE hQP
  obtain ⟨budC, hmE⟩ := nv_tcCastMeta_empty
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  let G := witCbBridgeGuard pSort m0
  let Ψ := witCbRealPsi G
  let Γcb := witCbGuardedEnv G
  let cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty v
        (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
          v = fun i => us.getD i 0) := fun _ =>
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp
      envPNe := by decide }
  let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
    sfuWitHooks 100#64 100#64 0#32 1024#64 (SfUnifiedHooksMem (cfgOf (fun _ => 0)) Ψ) emp
  let den := sfOpsLkHeapDenFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
    ExtF sfCbKeepMeta VEnv.empty lkEnvEmpty [] false
  have hHooksNe : (cfgOf (fun _ => 0)).base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
  have hSoundPsi : SfUnifiedModeVAccelSound (cfgOf (fun _ => 0)) Ψ := by
    intro fvSt H' R A Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits misses rej fuel0 capRaw
      Fcall m2 Q hv hFr hden heT hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ
    exact witCb_accel_mono_psi (fun _ _ _ _ _ h => Or.inl ⟨rfl, rfl, h⟩)
      (sfUnifiedModeVAccelSound_miss_witness (cfgOf (fun _ => 0)) hHooksNe
        fvSt H' R A Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits misses rej fuel0 capRaw
        Fcall m2 Q hv hFr hden heT hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ)
  have hHookPsi : ∀ mH, lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 mH →
      SfUnifiedHooksMem (cfgOf (fun _ => 0)) Ψ mH := fun mH hmH =>
    Or.inr ⟨hHooksNe, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, hmH, hSoundPsi⟩
  have hLiveSort : LiveExprIn H pSort (.sort .zero) := witCb_liveSort0 hE0 hEns hH_pSort
  have hUnp : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
      (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
      cell (t := i32) sfCbWitErr 0#32 ⋆
      lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprMapHdrMem (sfuWitSt + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      lkExprPsetHdrMem (sfuWitSt + 160#64) pPsetBuf 4#64 0#64 ⋆
      lkExprPsetBufFoot pPsetBuf 4#64 (List.replicate 4 LkExprPairEntryVal.empty) 128 ⋆
      (lkEnvStructMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
       cell64 (sfuWitEnvP + 48#64) 0#64 ⋆ cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
       lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
         sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
         sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       sfuWitEmptyMap.mem (sfuWitSt + 88#64) ⋆ sfuWitEmptyMap.mem (sfuWitSt + 112#64) ⋆
       sfuWitEmptyMap.mem (sfuWitSt + 136#64) ⋆ sfuWitEmptyPset.mem (sfuWitSt + 184#64) ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64)) m0 := by
    dsimp only [lkEnvFullMem, witCbInitCaches, witCbInitMap, witCbInitPset,
      SfTcCaches.mem, SfMapState.mem, SfPsetState.mem] at hPack ⊢
    fperm hPack
  have hCellM0 : ∃ RM, (cell64 pMapBuf 0#64 ⋆ RM) m0 := by
    unfold lkExprMapBufFoot at hUnp; rw [ite_eq_right hM0] at hUnp
    simp only [List.replicate_succ, lkExprMapEntriesMem, LkExprMapEntryVal.atPtr,
      LkExprMapEntryVal.empty] at hUnp
    exact ⟨_, by fperm hUnp⟩
  have hCellI0 : ∃ RI, (cell64 pIoBuf 0#64 ⋆ RI) m0 := by
    unfold lkExprMapBufFoot at hUnp; rw [ite_eq_right hI0] at hUnp
    simp only [List.replicate_succ, lkExprMapEntriesMem, LkExprMapEntryVal.atPtr,
      LkExprMapEntryVal.empty] at hUnp
    exact ⟨_, by fperm hUnp⟩
  have hCellP0 : ∃ RP, (cell64 pPsetBuf 0#64 ⋆ RP) m0 := by
    unfold lkExprPsetBufFoot at hUnp; rw [ite_eq_right hQ0] at hUnp
    simp only [List.replicate_succ, lkExprPsetEntriesMem, LkExprPairEntryVal.atPtr,
      LkExprPairEntryVal.empty] at hUnp
    exact ⟨_, by fperm hUnp⟩
  let RestPack : Mem 64 → Prop :=
    lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
    lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
      sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
      sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
    cell (t := i32) sfCbWitErr 0#32 ⋆
    lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
    lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
    (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
  have hZonePack : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
      (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
      RestPack) m0 := by dsimp only [RestPack]; fperm hPack
  have hSortHdr0 : ∃ R,
      (cell64 pSort witCbSort0Obj.hdr.toWord ⋆ cell64 (pSort + 8#64) 1#64 ⋆ R) m0 := by
    obtain ⟨Ro, hRo⟩ := sfCb_twoZoneExt_extract_obj hH_pSort hZonePack
    unfold LkHeapObj.atPtr LkObjPayload.atPtr at hRo
    simp only [witCbSort0Obj, array64_cons, array64_nil, sep_emp] at hRo
    rw [witCb_hdr_atPtr_eq_cell64_w] at hRo; exact ⟨_, by fperm hRo⟩
  have hCov0 : ∀ He, (lkConcreteHeapDen sfuWitRt).cvalHeapOf sfCbWitOps m0 He →
      ∀ p eE, LiveExprIn He p eE → LiveExprIn H p eE ∧ True := fun He hcv p eE he =>
    ⟨witCb_he_liveExpr_in_H hE0 hEns hP0 hPns hH_pPi hH_pSort hH_cases hZonePack hcv hDel0 hNoMpz
      hCellM0 hCellI0 hCellP0 hRcBnd he, trivial⟩
  have hDrop0 : ∀ {os}, den.denOwn m0 sfuWitEnvP lkEnvEmpty os →
      ∃ He, (∀ q o1, He q = some o1 → ∃ o2, H q = some o2 ∧ o1.hdr.rc.toNat = o2.hdr.rc.toNat ∧
        0 < o1.hdr.rc.toNat ∧ o1.hdr.rc.toNat < 100) ∧ OwnedDropChain (fun _ => True) He os := by
    intro os hOwn
    rcases hOwn with ⟨He, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSepE, _, _, hChain⟩
    have hcv := sfCb_cvalHeapOf_of_core (by fperm hSepE)
    exact ⟨He,
      witCb_he_rc_match hZonePack (witCb_invOfCval hcv) hDel0 hNoMpz hCellM0 hCellI0 hCellP0 hRcBnd,
      hChain.mono_prot (fun _ _ => Or.inl (TwoZoneReach.root trivial))⟩
  have hIncEq : ∀ (M : LkHeapMap) (p : BitVec 64) (o : LkHeapObj), M p = some o →
      M.incAtN p 1 = M.insert p { o with hdr := lkIncRcN o.hdr 1 } := fun M p o h => by
    unfold LkHeapMap.incAtN; rw [h]
  have hBridge : SfCompiledCbBridgeH (fun k => k ≤ 8) budC VEnv.empty oc (fun _ => True)
      sfCbWitRo Ψ Γcb witCbBotAlgEnv sfuWitRt 0#64 sfuWitSt sfuWitEnvP sfCbWitOps sfCbWitAddrs
      H (fun _ => True) ExtF sfCbKeepMeta lkEnvEmpty [] false :=
    { codeSpec_mono := witCbRealPsi_mono G
      codeSpec_all := witCbRealPsi_all G
      cb_sub_compiled := witCbGuardedEnv_sub_compiled G
      codeSpec_conforms := witCbRealPsi_conforms G
      uses_declared := ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
      okVal_nonempty := fun lps => ⟨List.replicate lps.length 0, List.length_replicate, trivial⟩
      hmE := hmE
      ro_check := by simp [sfCbWitRo]
      ro_ensureSort := by simp [sfCbWitRo]
      ro_isProp := by simp [sfCbWitRo]
      ro_isDefEq := by simp [sfCbWitRo]
      check_compiled := fun hE hOwn hLps hExpr hnd hmv hlb hbd hSpec =>
        witCb_bridge_check hE0 hEns hELt hM0 hI0 hQ0 hH_pSort htcH hcs0H hRcBnd hNoMData
          hNoMpz hSortHdr0 hCov0 hHookPsi hDrop0 hUnp hE hOwn hLps hExpr hnd hmv hlb hbd hSpec
      ensureSort_compiled := fun {lps eE e' sortE' sortEPtr tyPtr errPtr m os Q}
          _ hOwn hSortV _ _ hTy hSpec us hl hok => by
        rcases hSpec with ⟨h4, _, _⟩ | ⟨_, f, hf, ⟨hmEq, hG⟩, _⟩
        · exact absurd h4 (by decide)
        · subst m
          have hfEq : f = "lk_sf_ad_ensure_sort" := witCbRo_inj hf (by simp [sfCbWitRo])
          subst hfEq
          rcases hG with ⟨h, _⟩ | ⟨_, heq, tyP, _, hxs⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try (cases h)
          dsimp only [cast_eq] at hxs
          injection hxs with _ h2; injection h2 with _ h3; injection h3 with _ h4
          injection h4 with hsP h5; injection h5 with htP h6; injection h6 with hErP _
          subst sortEPtr; subst tyPtr; subst errPtr
          have hSortEq : sortE' = .sort .zero := by
            rcases hSortV with ⟨He, e0, hcv, hle, htr⟩
            have he0 := witCb_liveExpr_sort0_det (witCb_invOfCval hcv) rfl hSortHdr0 hle
            subst he0; exact witCb_trSort0_inv htr
          subst hSortEq
          refine ⟨by decide, ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, tyP, rfl, rfl⟩)⟩, fun Ψ0 => ?_⟩
          dsimp only [sfCbWitAddrs]
          refine sfCb_exec_ad_ensure_sort_sort (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt)
            (envP := sfuWitEnvP) (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks)
            (mrd := 100#64) (fuel := 100#64) (le := 0#32) (pad := 0#32) (oldErr := 0#32)
            (F := witCbFEnsure pNm pMapBuf pIoBuf pPsetBuf)
            (by decide) (by decide) (by decide) (by decide) hE0 hH_pSort hEns rfl
            (fun errW q c hq mF hmF =>
              sfCb_extFramed_of_bufFoot3
                (esM := List.replicate 4 LkExprMapEntryVal.empty)
                (esI := List.replicate 4 LkExprMapEntryVal.empty)
                (esP := List.replicate 4 LkExprPairEntryVal.empty)
                (F := witCbR3Buf pNm pMapBuf pIoBuf pPsetBuf 0#64 0#64 0#64 errW 0#32)
                hM0 hI0 hQ0 List.length_replicate List.length_replicate
                List.length_replicate q c hq mF (by fperm hmF))
            (by fperm hUnp) (fun _ _ _ hne => absurd rfl hne) (fun m4 hm4 _ _ => ?_)
          let H1 := H.incAtN pSort 1
          have hH1s : H1 pSort =
              some { witCbSort0Obj with hdr := lkIncRcN witCbSort0Obj.hdr 1 } := by
            dsimp only [H1]; rw [hIncEq H pSort witCbSort0Obj hH_pSort]; simp [LkHeapMap.insert]
          have hExt1 : LkHeapExt H H1 := lkHeapExt_of_incAtN H pSort
          have hcs1 : ∀ q o, H1 q = some o → LkObjCsSzWf o := fun q o hq => by
            dsimp only [H1] at hq; rw [hIncEq H pSort witCbSort0Obj hH_pSort] at hq
            by_cases hqs : q = pSort
            · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
              intro os sc hp; exact hcs0H pSort witCbSort0Obj hH_pSort os sc hp
            · simp only [LkHeapMap.insert, hqs, ↓reduceIte] at hq; exact hcs0H q o hq
          have hNoMpz1 : ∀ q o, H1 q = some o → o.pay.mpzBuf? = none := fun q o hq => by
            dsimp only [H1] at hq; rw [hIncEq H pSort witCbSort0Obj hH_pSort] at hq
            by_cases hqs : q = pSort
            · subst q
              simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq; rfl
            · simp only [LkHeapMap.insert, hqs, ↓reduceIte] at hq; exact hNoMpz q o hq
          obtain ⟨hDenE4, hCval4, hOwn4, hMonoE4, hMonoV4⟩ :=
            witCb_packPost hELt hM0 hI0 hQ0 hExt1.1 hcs1 hNoMpz1 hCov0 List.length_replicate
              List.length_replicate List.length_replicate (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              hHookPsi (by fperm hm4)
          have hZone4 : (LkTwoZoneExtInv sfuWitRt H1 LkPersistMap.empty
              (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
              (cell (t := i32) sfCbWitErr 0#32 ⋆
               lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
               cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
               cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
               cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
               witCbFEnsure pNm pMapBuf pIoBuf pPsetBuf)) m4 := by fperm hm4
          have hSortHdr4 : ∃ R, (cell64 pSort (lkIncRcN witCbSort0Obj.hdr 1).toWord ⋆
              cell64 (pSort + 8#64) 1#64 ⋆ R) m4 := by
            obtain ⟨Rs, hRs⟩ := sfCb_twoZoneExt_extract_obj hH1s hZone4
            unfold LkHeapObj.atPtr LkObjPayload.atPtr at hRs
            simp only [witCbSort0Obj, array64_cons, array64_nil, sep_emp] at hRs
            rw [witCb_hdr_atPtr_eq_cell64_w] at hRs; exact ⟨_, by fperm hRs⟩
          have hOwnPs : OwnedDropChain (fun _ => True) H1 (pSort :: os) := by
            obtain ⟨He, hHeRc, hChain0⟩ := hDrop0 hOwn
            refine ownedDropChain_cons_nonLast hH1s (by decide) ?_
            have hBackEq : H1.insert pSort
                { witCbSort0Obj with hdr := lkDecRc1 (lkIncRcN witCbSort0Obj.hdr 1) } = H := by
              funext q; by_cases hqs : q = pSort
              · subst q
                have hrc : lkDecRc1 (lkIncRcN witCbSort0Obj.hdr 1) = witCbSort0Obj.hdr := by decide
                simp [LkHeapMap.insert, hH_pSort, hrc]
              · dsimp only [H1]; rw [hIncEq H pSort witCbSort0Obj hH_pSort]
                simp [LkHeapMap.insert, hqs]
            rw [hBackEq]
            exact sfCb_ownedDropChain_rc_mono (fun _ _ _ => trivial)
              (fun q o1 hq => let ⟨_, _, _, hp, hl⟩ := hHeRc q o1 hq; ⟨hp, hl⟩)
              (fun q o1 hq =>
                let ⟨o2, ho2, hrc, _, hl⟩ := hHeRc q o1 hq; ⟨o2, ho2, by omega, by omega⟩)
              hChain0
          have hLiveS4 : LiveExprIn H1 pSort (.sort .zero) :=
            liveExprIn_mono hExt1.1 hLiveSort
          exact ⟨H1, .zero, .zero, trivial, hLiveS4,
            fun H'' uE' hle'' hcv'' => by
              have hEq :=
                witCb_liveExpr_sort0_det (witCb_invOfCval hcv'') (by decide) hSortHdr4 hle''
              injection hEq,
            hCval4, rfl, by simp [VLevel.eval], (hTy us hl hok).1,
            ⟨H1, .sort .zero, hCval4, hLiveS4, .sort rfl⟩,
            hDenE4, hOwn4 _ hOwnPs, hMonoE4, hMonoV4⟩
      isProp_compiled := fun {lps tyE ty' u tyPtr errPtr m Q} _ _ _ _ _ hSpec us hl hok => by
        rcases hSpec with ⟨h4, _, _⟩ | ⟨_, f, hf, ⟨hmEq, hG⟩, _⟩
        · exact absurd h4 (by decide)
        · subst m
          have hfEq : f = "lk_sf_ad_is_prop" := witCbRo_inj hf (by simp [sfCbWitRo])
          subst hfEq
          rcases hG with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq, _, hxs⟩ | ⟨h, _⟩ <;> try (cases h)
          dsimp only [cast_eq] at hxs
          injection hxs with _ h2; injection h2 with _ h3; injection h3 with _ h4
          injection h4 with htP h5; injection h5 with hErP _
          subst tyPtr; subst errPtr
          refine ⟨by decide, ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩, fun Ψ0 => ?_⟩
          dsimp only [sfCbWitAddrs]
          refine sfCb_exec_ad_is_prop_sort0 (rt := sfuWitRt) (st := sfuWitSt) (envP := sfuWitEnvP)
            (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks) (mrd := 100#64)
            (fuel := 100#64) (le := 0#32) (pad := 0#32) (oldErr := 0#32)
            (F := witCbFIsProp pNm pMapBuf pPsetBuf)
            (by decide) (by decide) (by decide) (by decide) (by decide) hI0
            (by decide) (by decide) htcH hcs0H hRcBnd hNoMData
            hH_pSort hEns ⟨rfl, rfl⟩ rfl hLiveSort
            (fun errW lenI esI' hlI q c hq mF hmF =>
              sfCb_extFramed_of_bufFoot3
                (esM := List.replicate 4 LkExprMapEntryVal.empty)
                (esI := esI')
                (esP := List.replicate 4 LkExprPairEntryVal.empty)
                (F := witCbR3Buf pNm pMapBuf pIoBuf pPsetBuf 0#64 lenI 0#64 errW 0#32)
                hM0 hI0 hQ0 List.length_replicate hlI List.length_replicate
                q c hq mF (by fperm hmF))
            (by fperm hUnp) (fun _ _ _ _ _ hne => absurd rfl hne)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne => absurd rfl hne)
      isDefEq_compiled := fun {lps val' t' s' u tPtr sPtr errPtr m os Q}
          _ hOwn hTV hSV _ hS hSpec us hl hok => by
        rcases hSpec with ⟨h4, _, _⟩ | ⟨_, f, hf, ⟨hmEq, hG⟩, _⟩
        · exact absurd h4 (by decide)
        · subst m
          have hfEq : f = "lk_sf_ad_is_def_eq" := witCbRo_inj hf (by simp [sfCbWitRo])
          subst hfEq
          rcases hG with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq, _, hxs⟩ <;> try (cases h)
          dsimp only [cast_eq] at hxs
          injection hxs with _ h2; injection h2 with _ h3; injection h3 with _ h4
          injection h4 with htP h5; injection h5 with hsP h6; injection h6 with hErP _
          subst tPtr; subst sPtr; subst errPtr
          have htEq : t' = .sort .zero := by
            rcases hTV with ⟨He, e0, hcv, hle, htr⟩
            have he0 := witCb_liveExpr_sort0_det (witCb_invOfCval hcv) rfl hSortHdr0 hle
            subst he0; exact witCb_trSort0_inv htr
          have hsEq : s' = .sort .zero := by
            rcases hSV with ⟨He, e0, hcv, hle, htr⟩
            have he0 := witCb_liveExpr_sort0_det (witCb_invOfCval hcv) rfl hSortHdr0 hle
            subst he0; exact witCb_trSort0_inv htr
          subst htEq; subst hsEq
          refine ⟨by decide, ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩, fun Ψ0 => ?_⟩
          dsimp only [sfCbWitAddrs]
          refine sfCb_exec_ad_is_def_eq_refl (rt := sfuWitRt) (st := sfuWitSt) (envP := sfuWitEnvP)
            (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks) (mrd := 100#64)
            (fuel := 100#64) (le := 0#32) (pad := 0#32) (oldErr := 0#32)
            (F := witCbFIsDefEq pNm pMapBuf pIoBuf)
            (by decide) (by decide) (by decide) (by decide) hQ0
            (by decide) (by decide) htcH hcs0H hLiveSort hQDisj (AllocMap.insert_self _ _ _)
            (fun errW lenP esP' hlP q c hq mF hmF =>
              sfCb_extFramed_of_bufFoot3
                (esM := List.replicate 4 LkExprMapEntryVal.empty)
                (esI := List.replicate 4 LkExprMapEntryVal.empty)
                (esP := esP')
                (F := witCbR3Buf pNm pMapBuf pIoBuf pPsetBuf 0#64 0#64 lenP errW 0#32)
                hM0 hI0 hQ0 List.length_replicate List.length_replicate hlP
                q c hq mF (by fperm hmF))
            (by fperm hUnp) (fun _ _ _ hne => absurd rfl hne)
            (fun len' esP' H' m4 hHeq hlP hdP hm4 _ _ => ?_)
          obtain ⟨He, hHeRc, hChain0⟩ := hDrop0 hOwn
          have hPropsH' :=
            witCb_isDefEq_heap_props hH_pSort hcs0H hRcBnd hNoMpz hHeRc hChain0 hHeq
          obtain ⟨hDenE4, _, hOwn4, _, hMonoV4⟩ :=
            witCb_packPost hELt hM0 hI0 hQ0 hPropsH'.1 hPropsH'.2.1 hPropsH'.2.2.1 hCov0
              List.length_replicate List.length_replicate hlP (Or.inl rfl) (Or.inl rfl) hdP
              hHookPsi (by fperm hm4)
          exact ⟨(hS us hl hok).2, hDenE4, hOwn4 _ hPropsH'.2.2.2, hMonoV4⟩ }
  have hPack0 :=
    witCb_packPost hELt hM0 hI0 hQ0 (LkHeapLeOn.refl _ H) hcs0H hNoMpz hCov0
      List.length_replicate List.length_replicate List.length_replicate
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hHookPsi (by fperm hUnp)
  have hDenEnv0 : den.denEnv m0 sfuWitEnvP lkEnvEmpty := hPack0.1
  have hCval0 : (lkConcreteHeapDen sfuWitRt).cvalHeapOf sfCbWitOps m0 H := hPack0.2.1
  have hLivePi : LiveExprIn H pPi sfAsmPropPiExpr :=
    ⟨1#64, pSort, pSort,
      ⟨hP0, hPns, Or.inl ⟨witCbPropPiObj pSort, hH_pPi, rfl, rfl, rfl⟩⟩,
      rfl, hLiveSort, hLiveSort⟩
  have hPsiCheck : Ψ sfCbWitAddrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
      (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ()) m0
      (fun _ _ => True) (fun _ _ _ _ => False) :=
    Or.inr ⟨by decide, "lk_sf_ad_check", by simp [sfCbWitRo],
      ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩, fun _ _ _ => trivial⟩
  have hPsiEnsure : Ψ sfCbWitAddrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
      (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pPi, sfCbWitErr, ()) m0
      (fun _ _ => True) (fun _ _ _ _ => False) :=
    Or.inr ⟨by decide, "lk_sf_ad_ensure_sort", by simp [sfCbWitRo],
      ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, pPi, rfl, rfl⟩)⟩, fun _ _ _ => trivial⟩
  have hPsiIsProp : Ψ sfCbWitAddrs.isPropFn [i64, i64, i32, i64, i64] [i32]
      (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, sfCbWitErr, ()) m0
      (fun (r, ()) _ => r = 0#32) (fun _ _ _ _ => False) :=
    witCbRealPsi_conforms G "lk_sf_ad_is_prop" sfCbWitAddrs.isPropFn
      (by simp [sfCbWitRo]) _ _ _ _ _ _
      ⟨by decide, ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩, fun Ψ0 =>
        sfCb_exec_ad_is_prop_sort0 (rt := sfuWitRt) (st := sfuWitSt) (envP := sfuWitEnvP)
          (envVer := 0#64) (ctx := sfCbWitCtx) (hooks := sfuWitHooks) (mrd := 100#64)
          (fuel := 100#64) (le := 0#32) (pad := 0#32) (oldErr := 0#32)
          (F := witCbFIsProp pNm pMapBuf pPsetBuf)
          (by decide) (by decide) (by decide) (by decide) (by decide) hI0
          (by decide) (by decide) htcH hcs0H hRcBnd hNoMData hH_pSort hEns ⟨rfl, rfl⟩ rfl hLiveSort
          (fun errW lenI esI' hlI q c hq mF hmF =>
            sfCb_extFramed_of_bufFoot3
              (esM := List.replicate 4 LkExprMapEntryVal.empty)
              (esI := esI')
              (esP := List.replicate 4 LkExprPairEntryVal.empty)
              (F := witCbR3Buf pNm pMapBuf pIoBuf pPsetBuf 0#64 lenI 0#64 errW 0#32)
              hM0 hI0 hQ0 List.length_replicate hlI List.length_replicate
              q c hq mF (by fperm hmF))
          (by fperm hUnp) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)⟩
  have hPsiIsDefEq : Ψ sfCbWitAddrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
      (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pSort, sfCbWitErr, ()) m0
      (fun _ _ => True) (fun _ _ _ _ => False) :=
    Or.inr ⟨by decide, "lk_sf_ad_is_def_eq", by simp [sfCbWitRo],
      ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩, fun _ _ _ => trivial⟩
  have hNotDead : ¬ Ψ 0xDEAD#64 [] [] () m0 (fun _ _ => True) (fun _ _ _ _ => False) := by
    rintro (⟨h, _, _⟩ | ⟨_, f, hf, _⟩)
    · exact absurd h (by decide)
    · dsimp only [sfCbWitRo] at hf
      by_cases c1 : f = "lk_sf_ad_check"
      · rw [ite_eq_left c1] at hf; injection hf with e; exact absurd e (by decide)
      rw [ite_eq_right c1] at hf
      by_cases c2 : f = "lk_sf_ad_ensure_sort"
      · rw [ite_eq_left c2] at hf; injection hf with e; exact absurd e (by decide)
      rw [ite_eq_right c2] at hf
      by_cases c3 : f = "lk_sf_ad_is_prop"
      · rw [ite_eq_left c3] at hf; injection hf with e; exact absurd e (by decide)
      rw [ite_eq_right c3] at hf
      by_cases c4 : f = "lk_sf_ad_is_def_eq"
      · rw [ite_eq_left c4] at hf; injection hf with e; exact absurd e (by decide)
      rw [ite_eq_right c4] at hf
      by_cases c5 : f = "lk_sf_ind_is_def_eq"
      · rw [ite_eq_left c5] at hf; injection hf with e; exact absurd e (by decide)
      rw [ite_eq_right c5] at hf; cases hf
  have hNot90000 : ¬ Ψ 0x90000#64 [i64, i64, i64, i64] [i64] (0#64, 0#64, 0#64, 0#64, ()) m0
      (fun _ _ => False) (fun _ _ _ _ => False) := by
    rintro (⟨_, _, hm⟩ | ⟨hnas, _⟩)
    · dsimp only [sfMissCodeSpecEnv] at hm; simp only [↓reduceDIte] at hm
    · exact hnas rfl
  have hDenPi0 : den.denExpr m0 pPi sfAsmPropPiExpr := ⟨H, hCval0, hLivePi⟩
  have hObs4 : ¬ SfAssemblyCallbackBridgeH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc
      (fun _ => True) sfCbWitRo Ψ witCbBotAlgEnv den sfCbWitAddrs lkEnvEmpty sfuWitEnvP sfuWitTc
      (fun v => SfAssemblyInvH (cfgOf v) Ψ) := fun hcb =>
    (obstruct_sfAssemblyCallbackBridgeH_lps_uninhabited (cfgOf := cfgOf) (fun _ => rfl) hcb).1
      hDenEnv0 (sfOpsDenEnvFramedWf_own_nil hDenEnv0)
      ⟨H, .sort .zero, hCval0, hLiveSort, .sort rfl⟩ hDenPi0 hPsiEnsure
  exact ⟨pLp, pSort, pPi, H, m0, budC, Ψ, Γcb,
    witCbRealPsi_mono G, witCbRealPsi_all G, witCbGuardedEnv_sub_compiled G,
    witCbRealPsi_conforms G, hNotDead, hNot90000, hPsiCheck, hPsiEnsure, hPsiIsProp, hPsiIsDefEq,
    hBridge, sfCb_tcSoundOpsBCast_of_compiled_wrappers hBridge, hObs4⟩

/-! ## 4. `0`-Hypothesis Live Mode-V `sfCb_real_ad_check_of_bundle` & Obstructions 1–3 Witness -/

/-- **Witness 4 (`0` hypotheses!)**: Non-vacuously witnesses `sfCb_real_ad_check_of_bundle` with
**LIVE Mode-V** (`hooks = sfuWitHooks ≠ 0#64`, single-owned `HooksMem` disjoint from `F_base`!) and
**ZERO mocks** (`witCbBotAlgEnv := False`):
1. Runs real compiled `c0_mheap_malloc(sfuWitRt, 120)` + `lk_tc_init` to construct an actual live
   post-`lk_sf_alloc_tc` state `(tcL ≠ 0#64, cap = 128, m2s)` inhabiting `hEnter`'s premise and
   proving `SfAssemblyInvLp0Diag` on `m2s` (machine-checking `[P0-1]` & `[P1-1]`!),
2. Instantiates **Obstructions 1, 2, and 3** on concrete `m2s`, `m42s`, and `m0s`,
3. Literally invokes `sfCb_real_ad_check_of_bundle` on `(sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64,
   sfCbWitErr, ())` inside zero-shadowing `sfCbFullEnv sfCbWitRo sfMissCodeSpecEnv witCbBotAlgEnv`!
-/
theorem sfCbWit_real_ad_check_of_bundle_inhabited :
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    ∃ (pLp pSort tcL : BitVec 64) (htc8L : tcL + 8#64 ≠ 0#64) (H : LkHeapMap)
      (m0s m2s m42s : Mem 64) (F_base : Mem 64 → Prop),
      let cfgL : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
          (fun _ => 0) (fun _ => True) :=
        { base := { tc := tcL, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                    envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32, natMax := 134217728#64,
                    M := 16, tc8Ne := htc8L, rtNe := by decide },
          R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
      let FrL : SfAssemblyFrame :=
        ⟨⟨AllocMap.empty.insert tcL 128,
          region (tcL + 120#64) (128 - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
          (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩,
         none⟩
      let Pobs3 : (Nat → Nat) → Post [i64] :=
        fun _ _ m' => ∃ R, (cell (t := i32) sfCbWitErr 42#32 ⋆ R) m'
      tcL ≠ 0#64 ∧
      SfAssemblyInvLp0Diag cfgL sfMissCodeSpecEnv H H FrL .empty [] 100 m2s ∧
      ¬ SfAssemblyInvH cfgL sfMissCodeSpecEnv H FrL .empty [] 100 m2s ∧
      (lkLevelToVLevel [] (.param (.str .anonymous [117])) = none ∧
        ¬ (∀ (Q : Post [i32]),
            (∀ r m',
              (r ≠ 0#32 → ∃ u', lkLevelToVLevel [] (.param (.str .anonymous [117])) = some u') →
              Q (r, ()) m') →
            lkTcCheckLevelSpec (fun _ _ _ _ => False) (tcL, pSort, ()) m2s Q
              (fun _ _ _ _ => False))) ∧
      ((∀ v raw, Pobs3 v (raw, ()) m42s) ∧ ¬ (∃ v raw, Pobs3 v (raw, ()) m0s)) ∧
      sfCbFullEnv sfCbWitRo sfMissCodeSpecEnv witCbBotAlgEnv "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ()) m0s
        (fun (raw, ()) m4 =>
          ∃ (errW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches) (ngP ngI : BitVec 64),
            BorrowStepH (fun p => p = pSort ∨ p = 1#64) H H' ∧
            (raw ≠ 0#64 → FreshOwnedH H H' (fun p => p = pSort ∨ p = 1#64) raw ∧
              TcInferPostCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty []
                (fun _ => 0) H' .empty (.sort .zero) raw) ∧
            (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty
               (allocMapUnion cs.bufLive AllocMap.empty) ⋆
             cell (t := i32) sfCbWitErr errW ⋆
             lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
             cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
             cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) ngP ngI ⋆
             cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
             lkEnvLiveMemVerCov H' (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
             (fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
               SfUnifiedHooksMem
                 ({ base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                              envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                              natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
                    R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide } :
                   SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
                     (fun _ => 0) (fun _ => True))
                 sfMissCodeSpecEnv mH) ⋆
             F_base) m4)
        (fun _ _ _ _ => False) := by
  obtain ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, H, regs, m0,
    hS0, hSns, hN0, hNns, hNS, hL0, hLns, hLS, hLN, hE0, hEns, _, hES, hEN, hEL,
    hP0, hPns, hPS, hPN, hPL, hPE,
    hM0, _, _, _, _, _, hI0, _, _, _, _, _, _, hQ0, hQS, hQN, hQL, hQE, hQP, _, _,
    hNoOom120, hH_pPi, hH_pSort, hH_pLp, hH_pNm, hH_pStr, hH_cases, hwfH, _, hMh0, hm0⟩ :=
    witCb_9reg_state_with_mh
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  let cs0 := witCbInitCaches pMapBuf pIoBuf pPsetBuf
  let HooksMem : Mem 64 → Prop :=
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
  let F_base : Mem 64 → Prop :=
    lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
      sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
      sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
    lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64
  have hBuf3Eq : allocMapUnion cs0.bufLive AllocMap.empty =
      ((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128 := by
    funext q; simp only [allocMapUnion, cs0, witCbInitCaches, witCbInitMap, witCbInitPset,
      sfuWitEmptyMap, sfuWitEmptyPset, SfTcCaches.bufLive, hM0, hI0, hQ0, AllocMap.empty,
      ↓reduceIte, AllocMap.insert]
    by_cases h1 : q = pPsetBuf
    · subst h1; simp
    · by_cases h2 : q = pIoBuf
      · subst h2; simp [h1]
      · by_cases h3 : q = pMapBuf
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  have hEnvCov : ∀ mE, lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 mE →
      lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty mE := fun mE hmE => by
    have h1 := sfCb_lkEnvBlock_to_verCov (H := H) (R_env := rcUnit pLp) (envPtr := sfuWitEnvP)
      (es := 0#64) (cap := 0#64) (len := 0#64) (tomb := 0#64) (ver := 0#64) (upGen := 0#64)
      (qi := 0#32) (tl := 0#32) (slots := []) (lkenv := lkEnvEmpty)
      (by decide) rfl rfl rfl (fun h => absurd rfl h) (fun _ h => by cases h)
      (fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h) (fun _ h => by cases h)
      (by rw [ite_eq_left rfl, sep_emp]; exact hmE)
    rw [ite_eq_left rfl, sep_emp] at h1; exact h1
  have hm0Pack : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
       (allocMapUnion cs0.bufLive AllocMap.empty) ⋆
     cell (t := i32) sfCbWitErr 0#32 ⋆
     lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
     cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
     cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
     cs0.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
     lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆ HooksMem ⋆ F_base) m0 := by
    rw [hBuf3Eq]
    have h1 := sep_mono hEnvCov (by fperm hm0 :
      (lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆ _) m0)
    dsimp only [cs0, HooksMem, F_base]; fperm h1
  obtain ⟨htcH, hcs0H, hRcBndH, hNoMDataH, _, _⟩ :=
    witCb_heap_props hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases hQS hQN hQL hQE hQP
  have hOkH : ∀ q o, H q = some o → witCbObjPayOk pStr pNm pSort o := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  obtain ⟨hrcH, hRliveH, hLiveNmH⟩ := witCb_base_rc_and_nm (pMapBuf := pMapBuf) (pIoBuf := pIoBuf)
    (pPsetBuf := pPsetBuf) hS0 hSns hN0 hNns hNS hL0 hLns hLS hLN hE0 hEns hES hEN hEL
    hP0 hPns hPS hPN hPL hPE hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases
  have hTc8OfAl : ∀ (tc : BitVec 64), tc.toNat % 16 = 0 → tc + 8#64 ≠ 0#64 := fun tc hal h0 => by
    have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have hlt := tc.isLt; omega
  have hEnter : ∀ (tc : BitVec 64) (cap : Nat) (_htc0 : tc ≠ 0#64) (htcAl : tc.toNat % 16 = 0)
      (_h120 : 120 ≤ cap) (_hfit : cap ≤ 2 ^ 64)
      (_hA0 : AllocMap.empty tc = none) (hCs0Tc : cs0.bufLive tc = none) (m2 : Mem 64),
      (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
         ((allocMapUnion cs0.bufLive AllocMap.empty).insert tc cap) ⋆
       lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64
         (if (100#64 : BitVec 64) = 0#64 then 4096#64 else 100#64)
         (if (100#64 : BitVec 64) = 0#64 then 100000000#64 else 100#64)
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       cs0.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆ HooksMem ⋆ F_base) m2 →
      ∃ (htc8 : tc + 8#64 ≠ 0#64) (k : Nat),
        let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
            (fun _ => 0) (fun _ => True) :=
          { base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                      envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                      natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
            R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
        let Fr : SfAssemblyFrame :=
          ⟨⟨AllocMap.empty.insert tc cap,
            region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
            (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩,
           none⟩
        SfAssemblyInvLp0Diag cfg sfMissCodeSpecEnv H H Fr .empty [] k m2 := by
    intro tc cap _ htcAl _ _ _ hCs0Tc m2 hm2
    refine ⟨hTc8OfAl tc htcAl, 100, witCb_mk_lp0_diag (fl := 100#64) (err := 0#32)
      (hTc8OfAl tc htcAl) hCs0Tc rfl (by decide) hwfH htcH.2.1 hOkH hcs0H hrcH hRliveH
      (witCb_initCaches_wf hM0 hI0 hQ0) hLiveNmH (sfDiagDropSafe_zero H) ?_⟩
    rw [ite_eq_right (by decide : (100#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : (100#64 : BitVec 64) ≠ 0#64)] at hm2
    exact hm2
  let Tail0 : Mem 64 → Prop :=
    cell (t := i32) sfCbWitErr 0#32 ⋆
    lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
    cs0.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆ HooksMem ⋆ F_base
  have ⟨hDisjP0, hCore0⟩ := sep_pure_l.mp
    (by dsimp only [Tail0]; fperm hm0Pack :
      (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (allocMapUnion cs0.bufLive AllocMap.empty) ⋆
        Tail0) m0)
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack
    (by fperm hCore0 : (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0
      (allocMapUnion cs0.bufLive AllocMap.empty) 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ Tail0)) m0)
  have hRegsEq : w0.regs = regs := by
    obtain ⟨_, _, hmMh⟩ := hMh0
    obtain ⟨R1, hR1⟩ : ∃ R1, (MultiHeapInv sfuWitRt w0.regs w0.live ⋆ R1) m0 :=
      ⟨_, by dsimp only [LkZoneCoreData.mem] at hmW0; fperm hmW0⟩
    obtain ⟨mA1, mB1, hu1, hd1, hA1, _⟩ := sep_iff.mp hR1
    obtain ⟨mA2, mB2, hu2, hd2, hA2, _⟩ := sep_iff.mp hmMh
    exact (multiHeapInv_det_split
      (sep_iff.mpr ⟨mA1, mB1, hu1, hd1, hA1, rfl⟩)
      (sep_iff.mpr ⟨mA2, mB2, hu2, hd2, hA2, rfl⟩)).1
  obtain ⟨tcL, regs', m1s, htcL0, htcLAl, hLiveNone, _, hm1s⟩ :=
    witCb_malloc120_of_noOom (hRegsEq ▸ hNoOom120)
      (by dsimp only [LkZoneCoreData.mem] at hmW0; fperm hmW0)
  have hCs0TcL : cs0.bufLive tcL = none := by
    cases h : cs0.bufLive tcL with
    | none => rfl
    | some c =>
      have hu : (allocMapUnion cs0.bufLive AllocMap.empty) tcL = some c := by
        simp [allocMapUnion, h]
      have hlv := w0.extra tcL c hu; rw [hLiveNone] at hlv; cases hlv
  have hSplit128 : region tcL 128 = (region tcL 120 ⋆ region (tcL + 120#64) (128 - 120)) :=
    (region_merge_eq (by decide : 120 + (128 - 120) = 128) (by decide)).symm
  rw [hSplit128] at hm1s
  obtain ⟨mTcL, hTcLMem, hTcLReg⟩ := witCb_dynTc_mem_ok tcL
  obtain ⟨m2s, hm2s⟩ := witCb_region_replace_w (by fperm hm1s : (region tcL 120 ⋆ _) m1s)
    mTcL hTcLMem hTcLReg
  have hm2Pack : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
       ((allocMapUnion cs0.bufLive AllocMap.empty).insert tcL 128) ⋆
     lkTypeCheckerMem tcL sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 100#64
       0#32 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 ⋆
     region (tcL + 120#64) (128 - 120) ⋆ Tail0) m2s := by
    let w2 : LkZoneCoreData sfuWitRt H [] LkHeapMap.empty 0
        ((allocMapUnion cs0.bufLive AllocMap.empty).insert tcL 128) 0 :=
      { regs := regs', live := w0.live.insert tcL 128, rm := w0.rm, addrs := w0.addrs,
        dsRest := w0.dsRest, dsCapBytes := w0.dsCapBytes, nd := w0.nd, qnd := w0.qnd,
        disjHQ := w0.disjHQ, domH := w0.domH, domQ := w0.domQ, delLen := w0.delLen,
        delLe := w0.delLe, hMinCap := w0.hMinCap, liveObjs := w0.liveObjs, cap0 := w0.cap0,
        capPos := fun hpos => by
          have hp0 := w0.capPos hpos
          have hne : w0.rm.delStack ≠ tcL := fun he => by
            rw [he, hLiveNone] at hp0; cases hp0.2.1
          exact ⟨hp0.1, by simp [AllocMap.insert, hne, hp0.2.1], hp0.2.2⟩,
        extra := fun p c hp => by
          by_cases hpt : p = tcL
          · subst hpt; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq] at hp ⊢
            exact hp
          · simp only [AllocMap.insert, hpt, ↓reduceIte] at hp ⊢; exact w0.extra p c hp,
        objWf := fun p o hp => by
          have ho := w0.objWf p o hp
          have hpne : p ≠ tcL := fun he => by subst he; rw [hLiveNone] at ho; cases ho.2.2.2.2.1
          exact ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, by simp [AllocMap.insert, hpne, ho.2.2.2.2.1],
            ho.2.2.2.2.2.1, fun mpD lcap hmp => by
              have hmp' := ho.2.2.2.2.2.2 mpD lcap hmp
              have hne : mpD ≠ tcL := fun he => by subst he; rw [hLiveNone] at hmp'; cases hmp'.2.2
              exact ⟨hmp'.1, hmp'.2.1, by simp [AllocMap.insert, hne, hmp'.2.2]⟩⟩,
        liveDom := fun p => by
          by_cases hpt : p = tcL
          · subst hpt
            exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨128, by simp [AllocMap.insert]⟩))),
              fun _ => ⟨128, by simp [AllocMap.insert]⟩⟩
          · simp only [AllocMap.insert, hpt, ↓reduceIte]; exact w0.liveDom p }
    have hCore2 := lkZoneCore_pack w2 (by dsimp only [LkZoneCoreData.mem]; fperm hm2s)
    have h2E : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
         ((allocMapUnion cs0.bufLive AllocMap.empty).insert tcL 128) ⋆
       (lkTypeCheckerMem tcL sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 100#64
          0#32 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 ⋆
        region (tcL + 120#64) (128 - 120) ⋆ Tail0)) m2s :=
      sep_pure_l.mpr ⟨hDisjP0, by dsimp only [Tail0]; fperm hCore2⟩
    fperm h2E
  have htc8L : tcL + 8#64 ≠ 0#64 := hTc8OfAl tcL htcLAl
  have hInv2 : SfAssemblyInvLp0Diag
      ({ base := { tc := tcL, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                   envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32, natMax := 134217728#64,
                   M := 16, tc8Ne := htc8L, rtNe := by decide },
         R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide } :
        SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
          (fun _ => 0) (fun _ => True))
      sfMissCodeSpecEnv H H
      ⟨⟨AllocMap.empty.insert tcL 128,
        region (tcL + 120#64) (128 - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
        (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩, none⟩
      .empty [] 100 m2s :=
    witCb_mk_lp0_diag (fl := 100#64) htc8L hCs0TcL rfl (by decide) hwfH htcH.2.1 hOkH hcs0H hrcH
      hRliveH (witCb_initCaches_wf hM0 hI0 hQ0) hLiveNmH (sfDiagDropSafe_zero H)
      (by dsimp only [Tail0] at hm2Pack; fperm hm2Pack)
  have hLp0M2 : ∃ R, (cell64 (tcL + 40#64) 0#64 ⋆ R) m2s :=
    ⟨_, by unfold lkTypeCheckerMem at hm2Pack; fperm hm2Pack⟩
  have hObs1 := obstruct_lkTcInit_lparams_zero_not_sfAssemblyInvH
    ({ base := { tc := tcL, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                 envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32, natMax := 134217728#64,
                 M := 16, tc8Ne := htc8L, rtNe := by decide },
       R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide } :
      SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True))
    sfMissCodeSpecEnv H
    ⟨⟨AllocMap.empty.insert tcL 128,
      region (tcL + 120#64) (128 - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
      (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩, none⟩
    .empty [] 100 m2s hLp0M2
  have hObs2 := obstruct_checkLevel_lp0_not_tcLowerCicInvH
    (fun _ _ _ _ => False) tcL pSort m2s hLp0M2
  have hRegErr0 : (region sfCbWitErr 4 ⋆
      (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (allocMapUnion cs0.bufLive AllocMap.empty) ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       cs0.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆ HooksMem ⋆ F_base)) m0 :=
    sep_mono (fun _ h => ⟨scalarToBytes i32 0#32, scalarToBytes_length i32 0#32, h.symm⟩)
      (by fperm hm0Pack : (cell (t := i32) sfCbWitErr 0#32 ⋆ _) m0)
  obtain ⟨m42s, hm42s⟩ := witCb_region_replace_w hRegErr0
    ((scalarToBytes i32 42#32).At sfCbWitErr) rfl
    ⟨scalarToBytes i32 42#32, scalarToBytes_length i32 42#32, rfl⟩
  have hObs3 := obstruct_sfAssemblyCallbackBridgeH_vs_real_ad_check sfCbWitErr m42s m0
    ⟨_, hm42s⟩ ⟨_, by fperm hm0Pack⟩
  let Qrun : Post [i64] := fun (raw, ()) m4 =>
    ∃ (errW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches) (ngP ngI : BitVec 64),
      BorrowStepH (fun p => p = pSort ∨ p = 1#64) H H' ∧
      (raw ≠ 0#64 → FreshOwnedH H H' (fun p => p = pSort ∨ p = 1#64) raw ∧
        TcInferPostCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty []
          (fun _ => 0) H' .empty (.sort .zero) raw) ∧
      (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty (allocMapUnion cs.bufLive AllocMap.empty) ⋆
       cell (t := i32) sfCbWitErr errW ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) ngP ngI ⋆
       cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov H' (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
       (fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
         SfUnifiedHooksMem
           ({ base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                        envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                        natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
              R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide } :
             SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
               (fun _ => 0) (fun _ => True))
           sfMissCodeSpecEnv mH) ⋆
       F_base) m4
  have hRun := sfCb_real_ad_check_of_bundle
    (InBound := fun k => k ≤ 8) (bud := VBudget.top) (env := VEnv.empty) (oc := oc)
    (lkenv := lkEnvEmpty) (v := fun _ => 0) (okV := fun _ => True)
    (ro := sfCbWitRo) (Ψ := sfMissCodeSpecEnv) (Γalg := witCbBotAlgEnv)
    (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt) (envP := sfuWitEnvP) (envVer := 0#64)
    (ctx := sfCbWitCtx) (hooks := sfuWitHooks) (mrd := 100#64) (fuel := 100#64)
    (outErr := sfCbWitErr) (le := 0#32) (pad := 0#32) (safety := 1#32) (oldErr := 0#32)
    (natMax := 134217728#64) (M := 16) (R_env := rcUnit pLp)
    (H := H) (S := fun p => p = pSort ∨ p = 1#64) (A_base := AllocMap.empty)
    (HooksMem := HooksMem) (F_base := F_base) (lps := []) (e := pSort) (lp := 1#64)
    (eE := .sort .zero) (cs0 := cs0) (ngPfx0 := pNm) (ngIdx0 := 0#64) (m := m0) (Q := Qrun)
    (X := fun _ _ _ _ => False)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (lkExtFramed_empty F_base) hEnter
    (fun tc cap _ _ _ _ _ hCs0Tc htc8 k m2 hm2 hInvIn =>
      witCb_hcheck_sort0 hE0 hEns hM0 hI0 hQ0 hH_pSort hwfH htcH hcs0H hRcBndH hNoMDataH hOkH hrcH
        hRliveH hLiveNmH hCs0Tc htc8 hm2 hInvIn)
    hm0Pack
    (fun mOom hmOom => by
      have hHks := sep_mono (P' := fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
          SfUnifiedHooksMem
            ({ base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                         envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                         natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
               R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide } :
              SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
                (fun _ => 0) (fun _ => True))
            sfMissCodeSpecEnv mH)
        (fun mH hmH => ⟨tcL, htc8L, Or.inr ⟨show sfuWitHooks ≠ 0#64 by decide, 0x90000#64, 0#64,
          0#32, 1#32, 0#64, 0#64, 0#64, hmH,
          sfUnifiedModeVAccelSound_miss_witness _ (show sfuWitHooks ≠ 0#64 by decide)⟩⟩)
        (by fperm hmOom : (HooksMem ⋆ _) mOom)
      exact ⟨15#32, H, cs0, pNm, 0#64, borrowStepH_of_heapExt (LkHeapExt.refl H),
        fun h => absurd rfl h, by fperm hHks⟩)
    (fun raw errW H' cs ngP ngI m4 hbr hok hm4 => ⟨errW, H', cs, ngP, ngI, hbr, hok, hm4⟩)
  exact ⟨pLp, pSort, tcL, htc8L, H, m0, m2s, m42s, F_base, htcL0, hInv2, hObs1, hObs2, hObs3, hRun⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfCbWit_joint_sfOpsDen_and_assemblyInv
#assert_std3 sfCbWit_real_compiled_wrappers_exec
#assert_std3 sfCbWit_bridges_and_tcSoundOpsBCast_inhabited
#assert_std3 sfCbWit_real_ad_check_of_bundle_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitness
