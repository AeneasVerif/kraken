/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgExpr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Lctx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2Lctx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeStOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Fully Closed — Compiled `has_occ`, `infer_implicit`, `mk_cdecl_fresh`,
`mk_local_for`, & `lctx_mk_pi` Value Discharges (`SingleFile/UnivV2IndObsFullyClosedLctx`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Obs_hasOccVal_of_posHelper`:**
   discharges `Γc.Has "lk_v2_ind_has_occ" v2ObsHasOccValSpec` directly from
   `V2IndObsPosHelperCallees Γc` via `v2Obs_hasOcc_walk` (`0` extra hyps!).
2. **`sfCanonΓL1_has_v2Obs_inferImplicit`:**
   discharges `(sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_infer_implicit" v2ObsInferImplicitSpec`
   directly from `sfCanonΓL1_has_v2_expr_infer_implicit_biEq` (`0` extra hyps!).
3. **`v2Obs_lctxMkCdeclVal_of_ext` & `sfCanonΓL1_has_v2Obs_lctxMkCdeclVal`:**
   discharges `(sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec`
   directly from real compiled `sfCanonΓL1_has_lctx_mk_cdecl_fresh_ext` (`0` extra hyps!).
4. **`v2Obs_mkLocalForVal_wp`:**
   discharges `Func.wp Γ lk_v2_ind_mk_local_for.body` for `v2ObsMkLocalForValSpec` directly from
   `lk_ctor_get`, `lk_expr_binder_info`, and `v2ObsLctxMkCdeclValSpec` (`0` extra hyps!).
5. **`v2Obs_lctxMkPiVal_of_le` & `sfCanonΓL1_has_v2Obs_lctxMkPiVal`:**
   discharges `(sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec` directly
   from real compiled `sfMsMkPiLeSpec` in `sfMpzBoundLeCompiledEnv` → `sfCanonΓL1`
   (`0` extra hyps!).
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsFullyClosedLctx: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedLctx

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsData Core.ProofsTwoZone
open Core.ProofsNameLevel Core.ProofsNameLevelCtors Core.ProofsExprCtors Core.ExprEq
open Core.ProofsCoreAlgName
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpBase (liveCtor_sep liveNameIn_to_lkNameMemAt lkNatPairCompat_of_liveHeapInv
  lkNameMemAt_det_of_wf)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_unpack_mh)
open UnivTcWhnfDeepWpBase (LkHeapNoDanglingH LkLiveObjAtH lkInDeg rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on
  liveLctxEntryMemSafe_mono_on)
open UnivTcMemSafeLowerBase (liveLctxChainMemSafe_to_chainAt)
open UnivTcMemSafeLowerPart2Fresh (liveNameIn_hashAt_l lkBox_isTaggedScalar_l liveNatIn_box_l)
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivAlgExprWpBase (rcAddList lkExprMkBinderExtSpec lkPinBase_empty lkHeapPin_empty)
open UnivAlgLctxWpBase (lkCtorObj_wf_cs_lctx not_liveExprIn_of_other_ne)
open UnivAlgLctxWpBindCore (lkLctxMkPiExtSpec lkLctxMkBindingExtSpec lkLctxMkBindingLoopExtSpec)
open UnivAlgLctxWpFreshCore (lkLdeclMkCdeclExtSpec lkLctxMkCdeclExtSpec lkLctxMkCdeclFreshExtSpec)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeNats (LkExprNatsBound LkNameNatsBound liveNameIn_to_natsBound
  liveExprIn_to_natsBound)
open UnivMpzBoundLePart2Bind (lkExprNatsBound_abstractPure_live)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach LkHeapStrictSub lkHeapReachPart
  lkHeapStrictSub_le heapReach_mono_leOn_sub)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc lkAlgLe_add_scalar lkAlgLe_insert_fresh_steal)
open UnivMpzBoundLeCtors (lkAlgLe_expr_mk_binder)
open UnivMpzBoundLePart2Fresh (lkAlgLe_dec_chain lkAlgLe_name_mk_num_box lkAlgLe_expr_mk_fvar
  lkHeapMpzBoundWfOnReach_insert_nonMpz)
open UnivTcTotalTermAlgExt1 (lkExprHasLooseBVarHeapSpec)
open UnivMpzBoundLeAbstract (lkExprAbstractLeSpec lkExprLowerLooseBVarsLeSpec sfMsMkPiLeSpec
  sfMsMkBindingLeSpec)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLeExtraSpecs sfMpzBoundLe_lift_extra
  sfMpzBoundLe_lift_asm)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafeChecksBase (v2_ctor_obj_cell64)
open UnivV2CapstoneWireInd2AlgExpr (v2ExprBiEq v2ExprInferImplicitBiEqSpec
  sfCanonΓL1_has_v2_expr_infer_implicit_biEq)
open UnivV2CapstoneWireIndLast2Lctx (sfCanonΓL1_has_lctx_mk_cdecl_fresh_ext)
open UnivV2IndObsBase UnivV2IndObsStage1 UnivV2IndObsStage3Base UnivV2IndObsStage3Walk
open UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

attribute [local irreducible] sfCanonΓL1

/-! ## 1. `v2ObsHasOccValSpec` & `v2ObsInferImplicitSpec` (Direct Discharges!) -/

public section

/-- Discharges `lk_v2_ind_has_occ` (`v2ObsHasOccValSpec`) directly from `V2IndObsPosHelperCallees`
via `v2Obs_hasOcc_walk` (`0` extra hypotheses!). -/
theorem v2Obs_hasOccVal_of_posHelper {Γc : Env} (hPos : V2IndObsPosHelperCallees Γc)
    (hX : EnvXMono Γc) :
    Γc.Has "lk_v2_ind_has_occ" v2ObsHasOccValSpec := by
  rintro ⟨rt, pool, indNmP, e, ⟨⟩⟩ m Q X
    ⟨H, ext, R, indNm, eE, F, hInv, hFr, hIndNm, hIndNmR, he, heR, hm, hQ⟩
  obtain ⟨P, hP, hK⟩ := v2Obs_hasOcc_walk (pool := pool) hPos hInv hFr hIndNm hIndNmR he heR hm
  exact hX _ _ _ _ _ _ _ _ (fun _ _ _ _ h => h.elim)
    (hPos.1 _ _ _ _ _ _ _ _ (fun r m' hp => by
      obtain ⟨hm', hres, hocc⟩ := hK r m' hp
      exact hQ r.1 m' hres hocc hm') hP)

private theorem v2Obs_biEq_of_v2ExprBiEq : ∀ {e1 e2 : LkExpr},
    v2ExprBiEq e1 e2 → v2ObsBiEq e1 e2
  | .forallE _ _ _ _, .forallE _ _ _ _, ⟨hu, hd, hb⟩ => ⟨hu, hd, v2Obs_biEq_of_v2ExprBiEq hb⟩
  | .forallE _ _ _ _, .bvar _, h | .forallE _ _ _ _, .fvar _, h | .forallE _ _ _ _, .mvar _, h
  | .forallE _ _ _ _, .sort _, h | .forallE _ _ _ _, .const _ _, h | .forallE _ _ _ _, .app _ _, h
  | .forallE _ _ _ _, .lam _ _ _ _, h | .forallE _ _ _ _, .letE _ _ _ _ _, h
  | .forallE _ _ _ _, .lit _, h | .forallE _ _ _ _, .mdata _ _, h
  | .forallE _ _ _ _, .proj _ _ _, h => nomatch h
  | .bvar _, _, h | .fvar _, _, h | .mvar _, _, h | .sort _, _, h | .const _ _, _, h
  | .app _ _, _, h | .lam _ _ _ _, _, h | .letE _ _ _ _ _, _, h | .lit _, _, h
  | .mdata _ _, _, h | .proj _ _ _, _, h => h ▸ v2Obs_biEq_refl _

/-- Discharges `lk_expr_infer_implicit` (`v2ObsInferImplicitSpec`) directly inside
`sfCanonΓL1 lkSfRtLiveMod ro` from `sfCanonΓL1_has_v2_expr_infer_implicit_biEq`
(`0` extra hyps!). -/
theorem sfCanonΓL1_has_v2Obs_inferImplicit (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_infer_implicit" v2ObsInferImplicitSpec := by
  rintro ⟨rt, e, strict, ⟨⟩⟩ m Q X ⟨H, ext, R, eE, F, hInv, hFr, he, heR, hm, hQ⟩
  exact sfCanonΓL1_has_v2_expr_infer_implicit_biEq ro hnd (rt, e, strict, ()) m Q X
    ⟨H, ext, R, eE, F, hInv, hFr, he, heR, hm, fun r H' m' hle hInv' hres hm' =>
      hQ r H' m' hle hInv' (fun hr0 => let ⟨rE, hrL, hbi⟩ := hres hr0
        ⟨rE, hrL, v2Obs_biEq_of_v2ExprBiEq hbi⟩) hm'⟩

end

/-! ## 2. Value-Tracking `lk_lctx_mk_cdecl_fresh` (`v2ObsLctxMkCdeclValSpec`) &
`lk_v2_ind_mk_local_for` (`v2ObsMkLocalForValSpec`) -/

private theorem fc_liveName_ne0 {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1
  | num _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1

private theorem fc_liveName_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => exact Or.inr (Or.inl (by rw [h]; decide))
  | str _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem fc_liveExpr_ne0 {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : p ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 h).1

private theorem fc_liveExpr_liveObj {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : LkLiveObjAtH H p := by
  obtain ⟨_, _, _, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩⟩ := v2Obs_liveExpr_ctor_s1 h
  · exact Or.inr (Or.inr ⟨o, ho⟩)
  · cases hp

private theorem fc_reach_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p) : HeapReach H' S p :=
  heapReach_mono_leOn_sub (heapClosed_reach H _) hle (fun _ h => TwoZoneReach.root h) p hp

private theorem fc_scalarToBytes_i8 (b : BitVec 8) :
    scalarToBytes i8 b = [b.toNat.toUInt8] := by
  revert b; decide

private theorem fc_bytes_i8 (p : BitVec 64) (b : BitVec 8) :
    bytes p [b.toNat.toUInt8] = cell (t := i8) p b := by
  funext m; apply propext; unfold bytes cell
  rw [← fc_scalarToBytes_i8 b]; rfl

private theorem fc_bytes_append (a : BitVec 64) (xs ys : List UInt8)
    (h : xs.length + ys.length ≤ 2 ^ 64) :
    bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) := by
  unfold bytes; exact Mem.At_append_sep xs ys a h

private theorem fc_ctor_atPtr_4_u8 (p a b c d : BitVec 64) (u : BitVec 8) (cap : Nat) :
    (LkObjPayload.ctor [a, b, c, d] [u.toNat.toUInt8]).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b ⋆ cell64 (p + 24#64) c ⋆
       cell64 (p + 32#64) d ⋆ cell (t := i8) (p + 40#64) u ⋆
       region (p + 41#64) (cap - 41)) := by
  unfold LkObjPayload.atPtr
  simp only [List.length_cons, List.length_nil, array64_cons, array64_nil]
  have h1 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : p + 24#64 + 8 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : p + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1 + 1) * 8) = p + 40#64 := rfl
  have h5 : p + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1 + 1) * 8 + (0 + 1)) = p + 41#64 := rfl
  have h6 : cap - (8 + (0 + 1 + 1 + 1 + 1) * 8 + (0 + 1)) = cap - 41 := rfl
  rw [h1, h2, h3, h4, h5, h6, fc_bytes_i8]
  funext m; apply propext; constructor <;> intro hm <;> fperm hm

private theorem fc_ctor_atPtr_2_u64 (p a b hval : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a, b] (scalarToBytes i64 hval)).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b ⋆ cell64 (p + 24#64) hval ⋆
       region (p + 32#64) (cap - 32)) := by
  unfold LkObjPayload.atPtr
  simp only [List.length_cons, List.length_nil, scalarToBytes_length, array64_cons, array64_nil]
  have h1 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) = p + 24#64 := rfl
  have h3 : p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8 + 8) = p + 32#64 := rfl
  have h4 : cap - (8 + (0 + 1 + 1) * 8 + 8) = cap - 32 := rfl
  have h5 : bytes (p + 24#64) (scalarToBytes i64 hval) = cell64 (p + 24#64) hval := rfl
  rw [h1, h2, h3, h4, h5]; funext m; apply propext; constructor <;> intro hm <;> fperm hm

private theorem fc_liveLctxChain_mem_heap {H : LkHeapMap} :
    ∀ {ns : List (BitVec 64)} {h : BitVec 64},
      LiveLctxChainMemSafe H ns h → ∀ p ∈ ns, ∃ o, H p = some o
  | _, _, .nil, _, hp => nomatch hp
  | _, _, .cons _ hc _ hrest, p, hp => by
    rcases List.mem_cons.mp hp with rfl | htl
    · rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩
      · exact ⟨o, ho⟩
      · cases hpe
    · exact fc_liveLctxChain_mem_heap hrest p htl

/-- Value-exposing `lk_ldecl_mk_cdecl` discharge (mirrors `lkAlgLe_ldecl_mk_cdecl` while also
returning the exact `LkTwoZoneCtor` for `v2ObsLctxFvarTy`!). -/
private theorem fc_ldecl_mk_cdecl_val {M : Nat} {rt idxNum fidp unp typ : BitVec 64}
    {bi : BitVec 32} {fid un : LkName} {tyE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H (rcAddList R [lkBox idxNum, fidp, unp, typ]))
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp (rcAddList R [lkBox idxNum, fidp, unp, typ])))
    (hidx : idxNum.toNat < 2 ^ 63) (hfid : LiveNameIn H fidp fid)
    (hun : LiveNameIn H unp un) (hty : LiveExprIn H typ tyE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ ∃ biVal : LkBinderInfo,
        LkTwoZoneCtor H' LkPersistMap.empty r 0 [lkBox idxNum, fidp, unp, typ]
          [biVal.toU8.toNat.toUInt8] ∧
        LiveNatIn H' (lkBox idxNum) idxNum.toNat ∧ LiveNameIn H' fidp fid ∧
        LiveNameIn H' unp un ∧ LiveExprIn H' typ tyE) → Q (r, ()) m') :
    lkLdeclMkCdeclExtSpec (rt, lkBox idxNum, fidp, unp, typ, bi, ()) m Q X := by
  dsimp only [lkLdeclMkCdeclExtSpec, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by decide)]
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ | ⟨regs', cap, hgeom, hp0, hal, hns, h48, hcapEq, _, _, _,
      hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgLe_dec_chain hFr [lkBox idxNum, fidp, unp, typ] hSt hB hm1'
      fun H' m' hle hSt' hB' hm' => hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hSt')
        (by rw [ite_eq_left rfl]; exact hB') hm' (fun h => absurd rfl h)
  · rw [ite_eq_right hp0]
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have h48' : 48 ≤ cap := by simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (4#32 : BitVec 32).toNat = 4 from rfl,
      show (1#32 : BitVec 32).toNat = 1 from rfl,
      List.replicate, array64_cons, array64_nil] at hm1
    have ha1 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : p + 24#64 + 8 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    have ha4 : p + BitVec.ofNat 64 (8 + 4 * 8) = p + 40#64 := rfl
    rw [ha1, ha2, ha3, ha4] at hm1
    have hregSp : region (p + 40#64) (cap - 40) =
        (region (p + 40#64) 1 ⋆ region (p + 41#64) (cap - 41)) := by
      have hsp := region_split_at (p := p + 40#64) (a := 1) (b := cap - 40) (by omega) (by omega)
      rw [show p + 40#64 + BitVec.ofNat 64 1 = p + 41#64 by rw [BitVec.add_assoc]; rfl] at hsp
      exact hsp
    have hcap40 : cap - (8 + 4 * 8) = cap - 40 := rfl
    rw [hcap40, hregSp] at hm1
    let Rbase : Mem 64 → Prop :=
      MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 4 1) ⋆ region (p + 41#64) (cap - 41) ⋆ R0
    have hm1B : (region (p + 40#64) 1 ⋆ (cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆
        cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase)) m1 := by
      dsimp only [Rbase]; fperm hm1
    obtain ⟨mB, mRest, huB, hdB, ⟨bs1, hbs1Len, rfl⟩, hmRest⟩ := sep_iff.mp hm1B
    rcases bs1 with _ | ⟨b0, _ | _⟩ <;> simp at hbs1Len
    let b0v : BitVec 8 := BitVec.ofNat 8 b0.toNat
    have hc1 : cell (t := i8) (p + 40#64) b0v ([b0].At (p + 40#64)) := by
      have hsc : scalarToBytes i8 b0v = [b0] := by
        rw [fc_scalarToBytes_i8]
        have hb : b0v.toNat.toUInt8 = b0 := by
          dsimp only [b0v]
          apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          simp [Nat.toUInt8]
        rw [hb]
      change (scalarToBytes i8 b0v).At (p + 40#64) = [b0].At (p + 40#64); rw [hsc]
    have hm1' : (cell (t := i8) (p + 40#64) b0v ⋆ (cell64 (p + 8#64) 1#64 ⋆
        cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ Rbase)) m1 := sep_iff.mpr ⟨_, mRest, huB, hdB, hc1, hmRest⟩
    have ho0 : p + 8#64 + ((0#32).setWidth 64 <<< 3) = p + 8#64 := by simp
    have ho1 : p + 8#64 + ((1#32).setWidth 64 <<< 3) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ho2 : p + 8#64 + ((2#32).setWidth 64 <<< 3) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ho3 : p + 8#64 + ((3#32).setWidth 64 <<< 3) = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    have ho4 : p + 8#64 + (32#32).setWidth 64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨1#64, cell (t := i8) (p + 40#64) b0v ⋆ cell64 (p + 16#64) 1#64 ⋆
        cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase,
      by rw [ho0]; fperm hm1', fun m2 hm2 => ?_⟩
    rw [ho0] at hm2
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell (t := i8) (p + 40#64) b0v ⋆
        cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase,
      by rw [ho1]; fperm hm2, fun m3 hm3 => ?_⟩
    rw [ho1] at hm3
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell (t := i8) (p + 40#64) b0v ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase,
      by rw [ho2]; fperm hm3, fun m4 hm4 => ?_⟩
    rw [ho2] at hm4
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 24#64) unp ⋆ cell (t := i8) (p + 40#64) b0v ⋆ Rbase,
      by rw [ho3]; fperm hm4, fun m5 hm5 => ?_⟩
    rw [ho3] at hm5
    refine ⟨b0v, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 24#64) unp ⋆ cell64 (p + 32#64) typ ⋆ Rbase,
      by rw [ho4]; fperm hm5, fun m6 hm6 => ?_⟩
    rw [ho4] at hm6
    let bi8 : BitVec 8 := (bi &&& 3#32).setWidth 8
    let biVal : LkBinderInfo := match (bi &&& 3#32).toNat with
      | 0 => .default | 1 => .implicit | 2 => .strictImplicit | _ => .instImplicit
    have hbiEq : biVal.toU8 = bi8 := by
      have hlt4 : (bi &&& 3#32).toNat < 4 := by
        rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have h8 : bi8.toNat = (bi &&& 3#32).toNat := by
        dsimp only [bi8]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      apply BitVec.eq_of_toNat_eq; rw [h8]; dsimp only [biVal]
      match h : (bi &&& 3#32).toNat with
      | 0 | 1 | 2 | 3 => rfl
      | n + 4 => omega
    let eo : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [lkBox idxNum, fidp, unp, typ].length [bi8.toNat.toUInt8].length)
        cap (.ctor [lkBox idxNum, fidp, unp, typ] [bi8.toNat.toUInt8])
    have hszLe : lkCtorAlignedSize [lkBox idxNum, fidp, unp, typ].length
        [bi8.toNat.toUInt8].length ≤ cap := by
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ := lkCtorObj_wf_cs_lctx 0
      [lkBox idxNum, fidp, unp, typ] [bi8.toNat.toUInt8] cap (by decide)
      (by simp [lkMaxCtorNumObjs]) (by change 1 ≤ lkMaxCtorScalarsSize; decide) hszLe hcapLt
      (by change lkCtorAlignedSize 4 1 < 65536; decide)
    have hmPay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m6 := by
      dsimp only [eo]; rw [fc_ctor_atPtr_4_u8]; dsimp only [Rbase, bi8] at hm6 ⊢; fperm hm6
    obtain ⟨hfr, hmExt⟩ := hIns p cap regs' m6 eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hmPay
    have hchLive : ∀ c ∈ [lkBox idxNum, fidp, unp, typ], LkLiveObjAtH H c := fun c hc =>
      hSt.2.2.2.2.2.2.2 c (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> (simp [rcSupp, rcAddList, rcAdd1]; try omega))
    have hMdAtP : ∀ e, LiveExprIn (H.insert p eo) p e →
        lkMDataDepth e ≤ M ∧ LkExprEmptyMData e := fun e he =>
      (not_liveExprIn_of_other_ne (H := H.insert p eo) (eo := eo)
        (by simp [LkHeapMap.insert]) (fun e' ht => by
          dsimp only [eo] at ht ⊢; rw [heoTag] at ht; rw [heoOth]; cases e' <;>
            simp [Core.ProofsCoreAlgCommon.lkExprTag,
              UnivTcFullCicBase.lkExprNumObjFields] at ht ⊢) e he).elim
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal hSt hp0 hns hfr rfl rfl
      (fun _ _ _ _ _ h => by cases h)
      heoCs hchLive hMdAtP
    have hB' := lkHeapMpzBoundWfOnReach_insert_nonMpz hB (p := p) (eo := eo) rfl
      (fun _ _ _ _ _ h => by cases h)
    exact hQ p (H.insert p eo) m6 hle.to_on (by rw [ite_eq_right hp0]; exact hSt')
      (by rw [ite_eq_right hp0]; exact hB') hmExt (fun _ =>
        ⟨hle, biVal,
         ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, by rw [hbiEq]⟩⟩,
         liveNatIn_box_l _ idxNum hidx, liveNameIn_mono hle hfid, liveNameIn_mono hle hun,
         liveExprIn_mono hle hty⟩)

private theorem fc_lctx_push_node_step {rt lctx lh ln lp decl fidp : BitVec 64}
    {fid : LkName} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {lctxNodes : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ F))
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hfid : LiveNameIn H fidp fid) (hdecl : LiveLctxEntryMemSafe H decl fid)
    (hInv : v2HeapInv H (rcAdd1 (bagAdd (v2BagOfOptPtr lh) R) decl))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F) m)
    (hOom : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr lh) R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F) m' →
      Q (0#64, ()) m')
    (hOk : ∀ node H' m', node ≠ 0#64 → H ⊆_heap H' →
      LiveLctxChainMemSafe H' (node :: lctxNodes) node →
      LkTwoZoneCtor H' LkPersistMap.empty node 0 [decl, lh] (scalarToBytes i64 fid.hash) →
      LiveLctxEntryMemSafe H' decl fid →
      v2HeapInv H' (rcAdd1 (bagAdd (v2BagOfOptPtr node) R) decl) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F) m' → Q (decl, ()) m') :
    lkAllocCtorRegionSpec (rt, 0#32, 2#32, 8#32, ()) m
      (fun r m1 =>
        if r.1 = 0#64 then
          lkDecExtCoreSpec (rt, decl, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)
        else
          lkNameHashSpec (fidp, ()) m1
            (fun rH m2 =>
              lkIncSpec (decl, ()) m2
                (fun () m3 =>
                  lkCtorSetSpec (r.1, 0#32, decl, ()) m3
                    (fun () m4 =>
                      ∃ (head4 : BitVec 64) (R4 : Mem 64 → Prop),
                        (cell64 lctx head4 ⋆ R4) m4 ∧
                        lkCtorSetSpec (r.1, 1#32, head4, ()) m4
                          (fun () m5 =>
                            lkCtorSetU64Spec (r.1, 16#32, rH.1, ()) m5
                              (fun () m6 =>
                                ∃ (h6 i6 p6 : BitVec 64) (Rh : Mem 64 → Prop),
                                  (lkLocalCtxMem lctx h6 i6 p6 ⋆ Rh) m6 ∧
                                  ∀ m7, (lkLocalCtxMem lctx r.1 (ln + 1#64) p6 ⋆ Rh) m7 →
                                    Q (decl, ()) m7)
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  let R0bag : Bag := bagAdd (v2BagOfOptPtr lh) R
  have hdeclLive0 : LkLiveObjAtH H decl :=
    hInv.1.2.2.2.2.2.2.2 decl (by unfold rcSupp rcAdd1; simp)
  have hheadLive0 : LkLiveObjAtH H lh := by
    cases hLctx with
    | nil => exact Or.inr (Or.inl (by decide))
    | cons _ hc _ _ =>
      rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  dsimp only [lkAllocCtorRegionSpec]; rw [ite_eq_right (by decide)]
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh
    (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (sfLocalCtxMem lctx lh ln lp ⋆ F)) m)
  refine ⟨regs, live, rm, R0, hmU, fun node m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ | ⟨regs', cap, hgeom, hn0, hal, hns, h32, hcapEq, _, _, _,
      hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact v2HeapInv_dec hFr hInv hm1' fun _ H' m2 hle _ hInv' hm2 =>
      hOom H' m2 hle hInv' (by fperm hm2)
  · rw [ite_eq_right hn0]
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have h32' : 32 ≤ cap := by simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (2#32 : BitVec 32).toNat = 2 from rfl,
      show (8#32 : BitVec 32).toNat = 8 from rfl,
      List.replicate, array64_cons, array64_nil] at hm1
    have ha1 : node + 8#64 + 8 = node + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : node + BitVec.ofNat 64 (8 + 2 * 8) = node + 24#64 := rfl
    have hcap24 : cap - (8 + 2 * 8) = cap - 24 := rfl
    rw [ha1, ha2, hcap24] at hm1
    have hregSp : region (node + 24#64) (cap - 24) =
        (region (node + 24#64) 8 ⋆ region (node + 32#64) (cap - 32)) := by
      have hsp := region_split_at (p := node + 24#64) (a := 8) (b := cap - 24)
        (by omega) (by omega)
      rw [show node + 24#64 + BitVec.ofNat 64 8 = node + 32#64 by rw [BitVec.add_assoc]; rfl]
        at hsp
      exact hsp
    rw [hregSp] at hm1
    obtain ⟨mB, mRest, huB, hdB, ⟨bs8, hbs8Len, rfl⟩, hmRest⟩ := sep_iff.mp
      (by fperm hm1 : (region (node + 24#64) 8 ⋆ _) m1)
    let u0v : BitVec 64 := scalarFromBytes i64 bs8
    have hu0Cell : cell64 (node + 24#64) u0v (bs8.At (node + 24#64)) := by
      change (scalarToBytes i64 (scalarFromBytes i64 bs8)).At (node + 24#64) =
        bs8.At (node + 24#64)
      rw [scalarToBytes_fromBytes i64 rfl bs8 hbs8Len]
    have hm1W : (MultiHeapInv rt regs' (live.insert node cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node (lkMkCtorHdr 0 2 8) ⋆
        cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆
        cell64 (node + 24#64) u0v ⋆ region (node + 32#64) (cap - 32) ⋆ R0) m1 := by
      have h0 := sep_iff.mpr ⟨_, mRest, huB, hdB, hu0Cell, hmRest⟩; fperm h0
    let eoTmp : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [1#64, 1#64].length (scalarToBytes i64 u0v).length) cap
        (.ctor [1#64, 1#64] (scalarToBytes i64 u0v))
    have hszTmp : lkCtorAlignedSize [1#64, 1#64].length (scalarToBytes i64 u0v).length ≤ cap := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32
    have hcsCapTmp : lkCtorAlignedSize [1#64, 1#64].length
        (scalarToBytes i64 u0v).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 2 8 < 65536; decide
    obtain ⟨heoTmpWf, heoTmpCs, heoTmpRc, heoTmpTag, heoTmpOth⟩ := lkCtorObj_wf_cs_lctx 0
      [1#64, 1#64] (scalarToBytes i64 u0v) cap (by decide) (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszTmp hcapLt hcsCapTmp
    have hmTmpPay : (MultiHeapInv rt regs' (live.insert node cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ eoTmp.pay.atPtr node cap ⋆ R0) m1 := by
      dsimp only [eoTmp]; rw [fc_ctor_atPtr_2_u64,
        show [1#64, 1#64].length = 2 from rfl,
        show (scalarToBytes i64 u0v).length = 8 by rw [scalarToBytes_length]; rfl]
      fperm hm1W
    obtain ⟨hfr, hm1Ext⟩ := hIns node cap regs' m1 eoTmp.hdr eoTmp.pay hgeom hn0 hal hns heoTmpRc
      hliveNone heoTmpWf rfl hmTmpPay
    let H1 : LkHeapMap := H.insert node eoTmp
    have hch1 : ∀ c ∈ [1#64, 1#64], LkLiveObjAtH H c := fun c hc => by
      simp at hc; rcases hc with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
    have hMd1 : ∀ e, LiveExprIn H1 node e → lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e :=
      fun e he =>
        (not_liveExprIn_of_other_ne (H := H1) (eo := eoTmp) (by simp [H1, LkHeapMap.insert])
          (fun e' ht => by
            dsimp only [eoTmp] at ht ⊢; rw [heoTmpTag] at ht; rw [heoTmpOth]
            cases e' <;> simp [Core.ProofsCoreAlgCommon.lkExprTag,
              UnivTcFullCicBase.lkExprNumObjFields] at ht ⊢) e he).elim
    have hSt0Sc : LkAlgHeapInvLe 0 H (rcAddList (rcAdd1 R0bag decl) [1#64, 1#64]) := by
      have hEq : rcAddList (rcAdd1 R0bag decl) [1#64, 1#64] =
          rcAdd1 (rcAdd1 (rcAdd1 R0bag decl) 1#64) 1#64 := rfl
      rw [hEq]
      exact lkAlgLe_add_scalar (Or.inr (by decide)) (lkAlgLe_add_scalar (Or.inr (by decide)) hInv.1)
    obtain ⟨hle01, hSt1⟩ := lkAlgLe_insert_fresh_steal hSt0Sc hn0 hns hfr rfl rfl
      (fun _ _ _ _ _ h => by cases h) heoTmpCs hch1 hMd1
    have hinv1 : LkLiveHeapInv rt H1 m1 := lkTwoZoneExt_to_liveHeapInv hm1Ext hSt1.2.2.2.2.2.1
    have hfid1 : LiveNameIn H1 fidp fid :=
      liveNameIn_mono_on hle01.to_on (fun _ _ _ _ => trivial) trivial hfid
    have hHash1 := liveNameIn_hashAt_l hinv1 hfid1
    have hHashWrap : ∀ {K : Post [i64]}, K (fid.hash, ()) m1 →
        lkNameHashSpec (fidp, ()) m1 K (fun _ _ _ _ => False) := by
      intro K hK; dsimp only [lkNameHashSpec]; dsimp only [lkNameHashAt] at hHash1
      by_cases hsc : isTaggedScalar fidp = true
      · rw [ite_eq_left hsc] at hHash1 ⊢; exact hHash1 ▸ hK
      · rw [ite_eq_right hsc] at hHash1 ⊢
        obtain ⟨Rf, hRf⟩ := hHash1; exact ⟨fid.hash, Rf, hRf, hK⟩
    refine hHashWrap ?_
    have hdeclLive1 : LkLiveObjAtH H1 decl :=
      hSt1.2.2.2.2.2.2.2 decl (by simp [rcSupp, rcAdd1]; omega)
    refine lkAlgLe_inc hSt1 hdeclLive1 hm1Ext fun m3 _ _ hm3 => ?_
    let H2 : LkHeapMap := H1.incAtN decl 1
    have hndN : node ≠ decl := fun heq => by
      subst heq
      rcases hdeclLive0 with rfl | hscD | ⟨od, hod⟩
      · exact hn0 rfl
      · exact absurd hscD (by rw [hns]; decide)
      · rw [hfr] at hod; cases hod
    have hH2node : H2 node = some eoTmp := by
      dsimp only [H2, LkHeapMap.incAtN]
      cases hdd : H1 decl with
      | none => simp [H1, LkHeapMap.insert]
      | some od => simp [LkHeapMap.insert, hndN, H1]
    rcases sep_pure_l.mp (by fperm hm3 :
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ (sfLocalCtxMem lctx lh ln lp ⋆ F)) m3) with
      ⟨_, hm3'⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm3' :
      (LkZoneCoreInv rt H2 [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F)) m3)
    have hnodeMem : node ∈ w.addrs := (w.domH node).mp ⟨eoTmp, hH2node⟩
    have hObjsSp : lkHeapObjsMem H2 w.addrs =
        (eoTmp.atPtr node ⋆ lkHeapObjsMem H2 (w.addrs.erase node)) :=
      lkHeapObjsMem_split_mem H2 w.nd hnodeMem hH2node
    let RwBase : Mem 64 → Prop :=
      LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ region (node + 32#64) (cap - 32) ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H2 (w.addrs.erase node) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F
    have hm3Node : (cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆
        cell64 (node + 24#64) u0v ⋆ RwBase) m3 := by
      dsimp only [LkZoneCoreData.mem] at hmW; rw [hObjsSp] at hmW
      dsimp only [LkHeapObj.atPtr, eoTmp] at hmW; rw [fc_ctor_atPtr_2_u64] at hmW
      dsimp only [RwBase, eoTmp]; fperm hmW
    have ho0 : node + 8#64 + ((0#32).setWidth 64 <<< 3) = node + 8#64 := by simp
    have ho1 : node + 8#64 + ((1#32).setWidth 64 <<< 3) = node + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    have ho2 : node + 8#64 + (16#32).setWidth 64 = node + 24#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨1#64, cell64 (node + 16#64) 1#64 ⋆ cell64 (node + 24#64) u0v ⋆ RwBase,
      by rw [ho0]; fperm hm3Node, fun m4 hm4 => ?_⟩
    rw [ho0] at hm4
    refine ⟨lh, _, (by dsimp only [RwBase] at hm4; unfold sfLocalCtxMem at hm4; fperm hm4), ?_⟩
    refine ⟨1#64, cell64 (node + 8#64) decl ⋆ cell64 (node + 24#64) u0v ⋆ RwBase,
      by rw [ho1]; fperm hm4, fun m5 hm5 => ?_⟩
    rw [ho1] at hm5
    refine ⟨u0v, cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) lh ⋆ RwBase,
      by rw [ho2]; fperm hm5, fun m6 hm6 => ?_⟩
    rw [ho2] at hm6
    let Rlctx : Mem 64 → Prop :=
      cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) lh ⋆
      cell64 (node + 24#64) fid.hash ⋆ LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆
      region (node + 32#64) (cap - 32) ⋆ MultiHeapInv rt w.regs w.live ⋆
      lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H2 (w.addrs.erase node) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ F
    refine ⟨lh, ln, lp, Rlctx,
      (by dsimp only [RwBase, Rlctx] at hm6 ⊢; unfold sfLocalCtxMem at hm6
          unfold lkLocalCtxMem; fperm hm6), fun m7 hm7 => ?_⟩
    let eoFin : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [decl, lh].length (scalarToBytes i64 fid.hash).length) cap
        (.ctor [decl, lh] (scalarToBytes i64 fid.hash))
    let H3 : LkHeapMap := H2.insert node eoFin
    have hszFin :
        lkCtorAlignedSize [decl, lh].length (scalarToBytes i64 fid.hash).length ≤ cap := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32
    have hcsCapFin : lkCtorAlignedSize [decl, lh].length
        (scalarToBytes i64 fid.hash).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 2 8 < 65536; decide
    obtain ⟨heoFinWf, heoFinCs, heoFinRc, heoFinTag, heoFinOth⟩ := lkCtorObj_wf_cs_lctx 0
      [decl, lh] (scalarToBytes i64 fid.hash) cap (by decide) (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszFin hcapLt hcsCapFin
    have hH3eq : H3 = (H.incAtN decl 1).insert node eoFin := by
      funext q; dsimp only [H3, H2, H1, LkHeapMap.incAtN]
      by_cases hqn : q = node
      · subst hqn; simp [LkHeapMap.insert]
      · cases hdd : H decl with
        | none =>
          have h1d : (H.insert node eoTmp) decl = none := by
            simp [LkHeapMap.insert, Ne.symm hndN, hdd]
          rw [h1d]; simp [LkHeapMap.insert, hqn]
        | some od =>
          have h1d : (H.insert node eoTmp) decl = some od := by
            simp [LkHeapMap.insert, Ne.symm hndN, hdd]
          rw [h1d]; by_cases hqd : q = decl
          · subst hqd; simp [LkHeapMap.insert, hqn]
          · simp [LkHeapMap.insert, hqn, hqd]
    have hfrInc : (H.incAtN decl 1) node = none := by
      dsimp only [LkHeapMap.incAtN]; cases hdd : H decl with
      | none => exact hfr
      | some od => simp [LkHeapMap.insert, hndN, hfr]
    have hleInc := lkHeapLe_of_incAtN H decl 1
    have hle03 : H ⊆_heap H3 :=
      hH3eq.symm ▸ (hleInc.trans (lkHeapLe_of_alloc (obj := eoFin) hfrInc))
    have hObjsFin : lkHeapObjsMem H3 w.addrs =
        (eoFin.atPtr node ⋆ lkHeapObjsMem H2 (w.addrs.erase node)) := by
      rw [lkHeapObjsMem_split_mem H3 w.nd hnodeMem
        (by simp only [H3, LkHeapMap.insert, ↓reduceIte]; rfl)]
      congr 1; exact lkHeapObjsMem_congr (w.addrs.erase node) (fun q hq => by
        have hqn : q ≠ node := fun h => by subst h; exact List.Nodup.not_mem_erase w.nd hq
        simp [H3, LkHeapMap.insert, hqn])
    have hwObjWf' : ∀ p o, (H3 p = some o ∨ LkHeapMap.empty p = some o) →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
        w.live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧ w.live mpD = some lcap) := by
      intro p o hp; rcases hp with hp | hp
      · by_cases hpn : p = node
        · subst hpn; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
          have hprev := w.objWf p eoTmp (Or.inl hH2node)
          exact ⟨hn0, hns, hal, heoFinRc, hprev.2.2.2.2.1, heoFinWf, fun _ _ h => by cases h⟩
        · simp only [H3, LkHeapMap.insert, hpn, ↓reduceIte] at hp
          exact w.objWf p o (Or.inl hp)
      · cases hp
    have hwDom' : ∀ p, (∃ o, H3 p = some o) ↔ p ∈ w.addrs := fun p => by
      by_cases hpn : p = node
      · subst hpn
        exact ⟨fun _ => hnodeMem, fun _ => ⟨eoFin, by simp only [H3, LkHeapMap.insert, ↓reduceIte]⟩⟩
      · simp only [H3, LkHeapMap.insert, hpn, ↓reduceIte]; exact w.domH p
    have hwLiveDom' : ∀ p, (∃ c, w.live p = some c) ↔
        (p ∈ w.addrs ∨ p ∈ ([] : List (BitVec 64)) ∨ (0 < w.rm.delCap ∧ p = w.rm.delStack) ∨
         (∃ c, ext p = some c) ∨
         ∃ q o lcap, (H3 q = some o ∨ LkHeapMap.empty q = some o) ∧
           o.pay.mpzBuf? = some (p, lcap)) := fun p => by
      rw [w.liveDom p]
      have hmpzEq : (∃ q o lcap, (H2 q = some o ∨ LkHeapMap.empty q = some o) ∧
            o.pay.mpzBuf? = some (p, lcap)) ↔
          (∃ q o lcap, (H3 q = some o ∨ LkHeapMap.empty q = some o) ∧
            o.pay.mpzBuf? = some (p, lcap)) := by
        constructor <;> rintro ⟨q, o, lcap, hq | hq, hmp⟩
        · by_cases hqn : q = node
          · subst hqn; rw [hH2node] at hq; cases hq; cases hmp
          · exact ⟨q, o, lcap, Or.inl (by simp [H3, LkHeapMap.insert, hqn, hq]), hmp⟩
        · cases hq
        · by_cases hqn : q = node
          · subst hqn; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq; cases hmp
          · simp only [H3, LkHeapMap.insert, hqn, ↓reduceIte] at hq
            exact ⟨q, o, lcap, Or.inl hq, hmp⟩
        · cases hq
      simp only [hmpzEq]
    let w' : LkZoneCoreData rt H3 [] LkHeapMap.empty 0 ext 0 :=
      { regs := w.regs, live := w.live, rm := w.rm, addrs := w.addrs,
        dsRest := w.dsRest, dsCapBytes := w.dsCapBytes, nd := w.nd, qnd := w.qnd,
        disjHQ := fun _ => Or.inr rfl, domH := hwDom', domQ := w.domQ,
        delLen := w.delLen, delLe := w.delLe, hMinCap := w.hMinCap,
        liveObjs := w.liveObjs, cap0 := w.cap0, capPos := w.capPos,
        extra := w.extra, objWf := hwObjWf', liveDom := hwLiveDom' }
    have hhdrEq : eoTmp.hdr = eoFin.hdr := by
      dsimp only [eoTmp, eoFin]
      rw [show [1#64, 1#64].length = 2 from rfl, show [decl, lh].length = 2 from rfl,
        scalarToBytes_length, scalarToBytes_length]
    have hm7Node : (LkZoneCoreData.mem w' ⋆
        (LkPersistMem LkPersistMap.empty ⋆ sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F)) m7 := by
      dsimp only [LkZoneCoreData.mem, w']; rw [hObjsFin]
      dsimp only [LkHeapObj.atPtr, eoFin]; rw [fc_ctor_atPtr_2_u64]
      dsimp only [Rlctx] at hm7; rw [hhdrEq] at hm7; dsimp only [eoFin] at hm7
      unfold lkLocalCtxMem at hm7; unfold sfLocalCtxMem; fperm hm7
    have hm7TZ : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
        sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F) m7 := by
      have hcore := lkZoneCore_pack w' hm7Node
      have htz : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
          (sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F)) m7 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore⟩
      fperm htz
    have hInvInc : v2HeapInv (H.incAtN decl 1) (rcAdd1 (rcAdd1 R0bag decl) decl) := by
      have hDecReach : HeapReach H (rcSupp (rcAdd1 R0bag decl)) decl := TwoZoneReach.root (by
        simp [rcSupp, rcAdd1])
      have hDummy : lkIncSpec (decl, ()) m (fun () _ => v2HeapInv (H.incAtN decl 1)
          (rcAdd1 (rcAdd1 R0bag decl) decl)) (fun _ _ _ _ => False) :=
        v2HeapInv_inc hInv hdeclLive0 (Or.inr (Or.inr hDecReach))
          (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            (sfLocalCtxMem lctx lh ln lp ⋆ F)) m) (fun _ _ hI _ => hI)
      dsimp only [lkIncSpec] at hDummy
      rcases hdeclLive0 with rfl | hsc | ⟨od, hod⟩
      · rw [ite_eq_left (Or.inl rfl)] at hDummy; exact hDummy
      · rw [ite_eq_left (Or.inr hsc)] at hDummy; exact hDummy
      · have hwfD := hInv.1.1 decl od hod
        rw [ite_eq_right (not_or.mpr ⟨hwfD.1, by rw [hwfD.2]; decide⟩)] at hDummy
        rcases hDummy with ⟨hdr0, Rinc, hmInc, hCont⟩
        obtain ⟨m1, mR, _, hd, hm1, hmR⟩ := sep_iff.mp hmInc
        let bs0 := LeanObjHdr.bytesRep.toBytes hdr0
        let bs1 := LeanObjHdr.bytesRep.toBytes (lkIncRcN hdr0 1)
        have hlen0 : bs0.length = 8 := LeanObjHdr.bytesRep.toBytes_length hdr0
        have hlen1 : bs1.length = 8 := LeanObjHdr.bytesRep.toBytes_length _
        have hEq1 : m1 = bs0.At decl := by
          rw [LeanObjHdr.bytesRep.atPtr_eq_bytes] at hm1; exact hm1.symm
        have hd' : (bs1.At decl).inter mR = ∅ := by
          simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
            ExtHashMap.mem_inter_iff] at hd ⊢
          intro k ⟨hk1, hk2⟩; refine hd k ⟨?_, hk2⟩
          rw [hEq1, ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by omega)]
          rw [ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by omega)] at hk1
          simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, hlen0, hlen1] at hk1 ⊢
          exact let ⟨_, h, _⟩ := hk1; ⟨_, h, rfl⟩
        exact hCont ((bs1.At decl).union mR) (sep_iff.mpr ⟨bs1.At decl, mR, rfl, hd', by
          rw [LeanObjHdr.bytesRep.atPtr_eq_bytes]; rfl, hmR⟩)
    let Rpre : Bag := rcAdd1 R decl
    have hEqPre : rcAddList Rpre [decl, lh] =
        if lh = 0#64 then rcAdd1 (rcAdd1 (rcAdd1 R0bag decl) decl) 0#64
        else rcAdd1 (rcAdd1 R0bag decl) decl := by
      funext p; by_cases hl0 : lh = 0#64
      · rw [ite_eq_left hl0]; subst hl0
        simp only [rcAddList, Rpre, R0bag, rcAdd1, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
        by_cases h1 : p = decl <;> by_cases h2 : p = 0#64 <;> simp [h1, h2] <;> omega
      · rw [ite_eq_right hl0]
        simp only [rcAddList, Rpre, R0bag, rcAdd1, bagAdd, v2BagOfOptPtr, hl0, ↓reduceIte,
          bagSingle]
        by_cases h1 : p = decl <;> by_cases h2 : p = lh <;> simp [h1, h2] <;> omega
    have hInvPre : v2HeapInv (H.incAtN decl 1) (rcAddList Rpre [decl, lh]) := by
      rw [hEqPre]; by_cases hl0 : lh = 0#64
      · rw [ite_eq_left hl0]; exact v2HeapInv_add_scalar hInvInc (Or.inl rfl)
      · rw [ite_eq_right hl0]; exact hInvInc
    have hchFin : ∀ c ∈ [decl, lh], LkLiveObjAtH (H.incAtN decl 1) c := fun c hc => by
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN decl 1) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleInc q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hup c hdeclLive0
      · exact hup c hheadLive0
    have hMdFin : ∀ e, LiveExprIn ((H.incAtN decl 1).insert node eoFin) node e →
        lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := fun e he =>
      (not_liveExprIn_of_other_ne (H := (H.incAtN decl 1).insert node eoFin) (eo := eoFin)
        (by simp [LkHeapMap.insert]) (fun e' ht => by
          dsimp only [eoFin] at ht ⊢; rw [heoFinTag] at ht; rw [heoFinOth]
          cases e' <;> simp [Core.ProofsCoreAlgCommon.lkExprTag,
            UnivTcFullCicBase.lkExprNumObjFields] at ht ⊢) e he).elim
    obtain ⟨_, hSt3'⟩ := lkAlgLe_insert_fresh_steal hInvPre.1 hn0 hns hfrInc rfl rfl
      (fun _ _ _ _ _ h => by cases h) heoFinCs hchFin hMdFin
    have hB3' := lkHeapMpzBoundWfOnReach_insert_nonMpz hInvPre.2 (p := node) (eo := eoFin)
      rfl (fun _ _ _ _ _ h => by cases h)
    have hEqR3 : rcAdd1 Rpre node = rcAdd1 (bagAdd (v2BagOfOptPtr node) R) decl := by
      funext p; simp only [Rpre, rcAdd1, bagAdd, v2BagOfOptPtr, hn0, ↓reduceIte, bagSingle]
      by_cases h1 : p = node <;> by_cases h2 : p = decl <;> simp [h1, h2] <;> omega
    have hInv3 : v2HeapInv H3 (rcAdd1 (bagAdd (v2BagOfOptPtr node) R) decl) :=
      hH3eq.symm ▸ (hEqR3 ▸ ⟨hSt3', hB3'⟩)
    have hnotMem : node ∉ lctxNodes := fun hm => by
      obtain ⟨o, ho⟩ := fc_liveLctxChain_mem_heap hLctx node hm; rw [hfr] at ho; cases ho
    have hCtor3 : LkTwoZoneCtor H3 LkPersistMap.empty node 0 [decl, lh]
        (scalarToBytes i64 fid.hash) :=
      ⟨hn0, hns, Or.inl ⟨eoFin, by simp [H3, LkHeapMap.insert], heoFinTag, heoFinOth, rfl⟩⟩
    have hEnt3 : LiveLctxEntryMemSafe H3 decl fid :=
      liveLctxEntryMemSafe_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hdecl
    have hCh3 : LiveLctxChainMemSafe H3 (node :: lctxNodes) node :=
      LiveLctxChainMemSafe.cons hnotMem hCtor3 hEnt3
        (liveLctxChainMemSafe_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hLctx)
    exact hOk node H3 m7 hn0 hle03 hCh3 hCtor3 hEnt3 hInv3 hm7TZ

private theorem fc_lctx_push_fresh_nodup {H0 H' : LkHeapMap} {R : BitVec 64 → Prop}
    {pfxNm : LkName} {ngIdx : BitVec 64} {lctxNodes : List (BitVec 64)} {lh node : BitVec 64}
    {dp np : BitVec 64} {hval : List UInt8}
    (hNgLt : ngIdx.toNat < 0xFFFFFFFF)
    (hle : LkHeapLeOn (HeapReach H0 R) H0 H') (hwf' : LkHeapWf H')
    (hLctx : LiveLctxChainMemSafe H0 lctxNodes lh)
    (hLhR : lh ≠ 1#64 → HeapReach H0 R lh)
    (hNotMem : node ∉ lctxNodes)
    (hCtor : LkTwoZoneCtor H' LkPersistMap.empty node 0 [dp, np] hval)
    (hEnt : LiveLctxEntryMemSafe H' dp (.num pfxNm ngIdx.toNat))
    (hFr0 : v2ObsLctxFreshAt pfxNm ngIdx H0 lctxNodes)
    (hNd0 : v2ObsLctxNoDup H0 lctxNodes) :
    v2ObsLctxFreshAt pfxNm (ngIdx + 1#64) H' (node :: lctxNodes) ∧
    v2ObsLctxNoDup H' (node :: lctxNodes) ∧
    (∀ fid' ty', v2ObsLctxFvarTy H0 lctxNodes fid' ty' → fid' ≠ .num pfxNm ngIdx.toNat) := by
  have hNg1 : (ngIdx + 1#64).toNat = ngIdx.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hFrOld : v2ObsLctxFreshAt pfxNm ngIdx H' lctxNodes :=
    v2ObsLctxFreshAt_mono hle hwf' hLctx hLhR (Nat.le_refl _) hFr0
  have hNdOld : v2ObsLctxNoDup H' lctxNodes :=
    v2ObsLctxNoDup_mono hle hwf' hLctx hLhR hNd0
  have hFidAtNode : ∀ {dp' np' hval' fid'},
      LkTwoZoneCtor H' LkPersistMap.empty node 0 [dp', np'] hval' →
      LiveLctxEntryMemSafe H' dp' fid' → fid' = .num pfxNm ngIdx.toNat := by
    intro dp' np' hval' fid' hc' hEnt'
    rcases hCtor with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩
    · rcases hc' with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe2, _⟩⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; injection hp2 with hos _
        injection hos with hdpEq _; subst hdpEq
        have getFp : ∀ {fX : LkName}, LiveLctxEntryMemSafe H' dp fX →
            ∃ t os sc fp, LkTwoZoneCtor H' LkPersistMap.empty dp t os sc ∧
              os[1]? = some fp ∧ LiveNameIn H' fp fX := by
          rintro fX (⟨_, fp, _, _, _, _, _, _, hc, _, hf, _, _⟩ |
            ⟨_, fp, _, _, _, _, _, _, _, hc, _, hf, _, _, _⟩)
          · exact ⟨0, _, _, fp, hc, rfl, hf⟩
          · exact ⟨1, _, _, fp, hc, rfl, hf⟩
        obtain ⟨t1, os1, sc1, fp1, hc1, hos1, hf1⟩ := getFp hEnt
        obtain ⟨t2, os2, sc2, fp2, hc2, hos2, hf2⟩ := getFp hEnt'
        rcases hc1 with ⟨_, _, ⟨od1, hod1, _, _, hpd1⟩ | ⟨_, hpe1, _⟩⟩
        · rcases hc2 with ⟨_, _, ⟨od2, hod2, _, _, hpd2⟩ | ⟨_, hpe2', _⟩⟩
          · rw [hod1] at hod2; cases hod2; rw [hpd1] at hpd2; injection hpd2 with hosEq _
            subst hosEq; rw [hos1] at hos2; injection hos2 with hfpEq; subst hfpEq
            exact (liveNameIn_func hwf' hf1 hf2).symm
          · cases hpe2'
        · cases hpe1
      · cases hpe2
    · cases hpe
  refine ⟨?_, ?_, ?_⟩
  · intro p hp dp' np' hval' fid' hc' hEnt' k hk
    rcases List.mem_cons.mp hp with rfl | htl
    · have heq := hFidAtNode hc' hEnt'; rw [hk] at heq; injection heq with _ hkEq
      rw [hNg1, hkEq]; omega
    · have hlt := hFrOld p htl dp' np' hval' fid' hc' hEnt' k hk; omega
  · intro p1 hp1 p2 hp2 dp1 np1 h1 dp2 np2 h2 fid' hc1 hEnt1 hc2 hEnt2
    rcases List.mem_cons.mp hp1 with rfl | htl1 <;> rcases List.mem_cons.mp hp2 with rfl | htl2
    · rfl
    · have heq := hFidAtNode hc1 hEnt1
      have hlt := hFrOld p2 htl2 dp2 np2 h2 fid' hc2 hEnt2 ngIdx.toNat heq
      omega
    · have heq := hFidAtNode hc2 hEnt2
      have hlt := hFrOld p1 htl1 dp1 np1 h1 fid' hc1 hEnt1 ngIdx.toNat heq
      omega
    · exact hNdOld p1 htl1 p2 htl2 dp1 np1 h1 dp2 np2 h2 fid' hc1 hEnt1 hc2 hEnt2
  · intro fid' ty' ⟨p, dp', np', idxp, fidp, unp, typ, idx, un, bi, hp, hcP, hcDp, h1, h2, h3, h4⟩
      hEq
    have hlt := hFr0 p hp dp' np' _ fid' hcP
      (Or.inl ⟨idxp, fidp, unp, typ, idx, un, ty', bi, hcDp, h1, h2, h3, h4⟩) ngIdx.toNat hEq
    omega

public section

/-- Spec reduction discharging tightened `v2ObsLctxMkCdeclValSpec` directly from
`lkLctxMkCdeclFreshExtSpec` (`XPost := False`, `0` leaks, `0` extra hyps!). -/
theorem v2Obs_lctxMkCdeclVal_of_ext {xs m Q X}
    (h : v2ObsLctxMkCdeclValSpec xs m Q X) :
    lkLctxMkCdeclFreshExtSpec xs m Q X := by
  rcases xs with ⟨rt, lctx, ng, unP, tyP, bi, ⟨⟩⟩
  rcases h with ⟨lh, ln, lp, ngPfx, ngIdx, H0, ext, R, lctxNodes, pfxNm, un, tyE, F,
    hLctxNe, hNgNe, hNgLt, hLctx, hPfx, hFrL0, hNdL0, hun, hRun, hty, hRty, hInv0, hFr0, hm0, hQ⟩
  dsimp only [lkLctxMkCdeclFreshExtSpec]
  rw [ite_eq_right (not_or.mpr ⟨hLctxNe, hNgNe⟩)]
  let R0 := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)
  have hLhNe0 : lh ≠ 0#64 := by cases hLctx with | nil => decide | cons _ hc _ _ => exact hc.1
  have hLctxR0 : HeapReach H0 (rcSupp R0) lh :=
    TwoZoneReach.root (by
      simp only [rcSupp, R0, bagAdd, v2BagOfOptPtr, hLhNe0, ↓reduceIte, bagSingle]; omega)
  have hLhR0 : lh ≠ 1#64 → HeapReach H0 (rcSupp R0) lh := fun _ => hLctxR0
  have hNgNeMax : ngIdx ≠ 0xFFFFFFFF#64 := fun heq => by
    rw [heq] at hNgLt; exact absurd hNgLt (by decide)
  have hNgLt63 : ngIdx.toNat < 2 ^ 63 := lt_trans hNgLt (by decide)
  have hNg1Le : ngIdx.toNat ≤ (ngIdx + 1#64).toNat := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hPfxLive0 : LkLiveObjAtH H0 ngPfx := fc_liveName_liveObj hPfx
  have hPfxReach0 : ngPfx = 0#64 ∨ isTaggedScalar ngPfx = true ∨ HeapReach H0 (rcSupp R0) ngPfx :=
    Or.inr (Or.inr (TwoZoneReach.root (by
      have hne := fc_liveName_ne0 hPfx
      unfold rcSupp; dsimp only [R0]; unfold bagAdd v2BagOfOptPtr
      rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)))
  -- Step 1: `lk_ngen_next(rt, ng)`
  refine ⟨ngPfx, ngIdx, LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      sfLocalCtxMem lctx lh ln lp ⋆ F,
    by unfold sfNameGenMem at hm0; unfold lkNameGenMem; fperm hm0, ?_⟩
  rw [ite_eq_right hNgNeMax]
  refine v2HeapInv_inc hInv0 hPfxLive0 hPfxReach0
    (by fperm hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      (sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F)) m)
    fun m1 hle01 hInv1 hm1 => ?_
  have hPfx1 : LiveNameIn (H0.incAtN ngPfx 1) ngPfx pfxNm :=
    liveNameIn_mono_on hle01.to_on (fun _ _ _ _ => trivial) trivial hPfx
  refine lkAlgLe_name_mk_num_box hFr0 hInv1.1 hInv1.2 hPfx1 hNgLt63 hm1
    fun fid H1 m2 hle12 hSt1 hB1 hm2 hfid1 => ?_
  have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 :=
    LkHeapLeOn.trans (hle01.to_on.anti fun _ _ => trivial)
      (hle12.anti fun _ hp => fc_reach_mono (hle01.to_on.anti fun _ _ => trivial) hp)
  dsimp only
  by_cases hfid0 : fid = 0#64
  · rw [ite_eq_left hfid0]; rw [ite_eq_left rfl]; rw [ite_eq_left hfid0] at hSt1 hB1
    have hBag0 : bagAdd (v2BagOfOptPtr 0#64) R0 = R0 := by
      funext q; simp [bagAdd, v2BagOfOptPtr, bagEmpty]
    exact hQ 0#64 lh ln ngIdx H1 lctxNodes m2 hle02 (Or.inl rfl)
      (liveLctxChainMemSafe_mono_on hle02 (heapClosed_reach H0 _) hLctxR0 hLctx)
      (v2ObsLctxFreshAt_mono hle02 hSt1.1 hLctx hLhR0 (Nat.le_refl _) hFrL0)
      (v2ObsLctxNoDup_mono hle02 hSt1.1 hLctx hLhR0 hNdL0)
      (hBag0 ▸ ⟨hSt1, hB1⟩) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) (by fperm hm2)
  · rw [ite_eq_right hfid0]; rw [ite_eq_right hfid0] at hSt1 hB1
    obtain ⟨hle12Full, hfidNm1⟩ := hfid1 hfid0
    let fidNm : LkName := .num pfxNm ngIdx.toNat
    have hle02Full : H0 ⊆_heap H1 := hle01.trans hle12Full
    refine ⟨ngPfx, ngIdx, LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        sfLocalCtxMem lctx lh ln lp ⋆ F,
      by unfold sfNameGenMem at hm2; unfold lkNameGenMem; fperm hm2, fun m3 hm3 => ?_⟩
    rw [ite_eq_right hfid0]
    have hFr3 : LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆
        sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F) := by
      have h1 : LkExtFramed ext (cell64 (ng + 8#64) ngIdx ⋆
          (cell64 ng ngPfx ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F)) :=
        fun q c hq mx hmx => hFr0 q c hq mx (by unfold sfNameGenMem; fperm hmx)
      have h2 := v2_extFramed_cell64_upd (v2 := ngIdx + 1#64) h1
      exact fun q c hq mx hmx => h2 q c hq mx (by unfold sfNameGenMem at hmx; fperm hmx)
    have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        (sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)) m3 := by
      unfold lkNameGenMem at hm3; unfold sfNameGenMem; fperm hm3
    have hInv2 : v2HeapInv H1 (rcAdd1 R0 fid) := ⟨hSt1, hB1⟩
    -- Step 2: `lk_inc(fid)` & `lk_expr_mk_fvar(rt, fid)`
    have hfidLive1 : LkLiveObjAtH H1 fid := fc_liveName_liveObj hfidNm1
    refine v2HeapInv_inc hInv2 hfidLive1 (Or.inr (Or.inr (TwoZoneReach.root (by
      unfold rcSupp rcAdd1; simp only [↓reduceIte]; omega)))) hm3'
      fun m4 hle23 hInv3 hm4 => ?_
    have hfid3 : LiveNameIn (H1.incAtN fid 1) fid fidNm :=
      liveNameIn_mono_on hle23.to_on (fun _ _ _ _ => trivial) trivial hfidNm1
    refine lkAlgLe_expr_mk_fvar hFr3 hInv3.1 hInv3.2 hfid3 hm4
      fun fv H3 m5 hle34 hSt3 hB3 hm5 hfv3 => ?_
    have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H3 := by
      have h02' := hle02Full.trans hle23
      exact LkHeapLeOn.trans (h02'.to_on.anti fun _ _ => trivial)
        (hle34.anti fun _ hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega)
          (fc_reach_mono (h02'.to_on.anti fun _ _ => trivial) hp))
    by_cases hfv0 : fv = 0#64
    · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hSt3 hB3
      refine v2HeapInv_dec hFr3 ⟨hSt3, hB3⟩ hm5 fun _ H4 m6 hle45 _ hInv4 hm6 => ?_
      have hle04 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H4 :=
        LkHeapLeOn.trans hle03 (hle45.anti fun _ hp => fc_reach_mono hle03 hp)
      have hBag0 : bagAdd (v2BagOfOptPtr 0#64) R0 = R0 := by
        funext q; simp [bagAdd, v2BagOfOptPtr, bagEmpty]
      exact hQ 0#64 lh ln (ngIdx + 1#64) H4 lctxNodes m6 hle04 (Or.inr rfl)
        (liveLctxChainMemSafe_mono_on hle04 (heapClosed_reach H0 _) hLctxR0 hLctx)
        (v2ObsLctxFreshAt_mono hle04 hInv4.1.1 hLctx hLhR0 hNg1Le hFrL0)
        (v2ObsLctxNoDup_mono hle04 hInv4.1.1 hLctx hLhR0 hNdL0)
        (hBag0 ▸ hInv4) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) (by fperm hm6)
    · rw [ite_eq_right hfv0]; rw [ite_eq_right hfv0] at hSt3 hB3
      obtain ⟨hle34Full, hfvE3⟩ := hfv3 hfv0
      have hle03Full : H0 ⊆_heap H3 := (hle02Full.trans hle23).trans hle34Full
      have hInv3' : v2HeapInv H3 (rcAdd1 (rcAdd1 R0 fid) fv) := ⟨hSt3, hB3⟩
      have hun0 : unP ≠ 0#64 := fc_liveName_ne0 hun
      have hty0 : tyP ≠ 0#64 := fc_liveExpr_ne0 hty
      -- Step 3: `lk_lctx_mk_cdecl(rt, lctx, fid, unP, tyP, bi)`
      dsimp only [lkLctxMkCdeclExtSpec]
      rw [ite_eq_right (not_or.mpr ⟨hLctxNe, not_or.mpr ⟨hfid0, not_or.mpr ⟨hun0, hty0⟩⟩⟩)]
      refine ⟨ln, LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ cell64 lctx lh ⋆
          cell64 (lctx + 16#64) lp ⋆ sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F,
        by unfold sfLocalCtxMem at hm5; fperm hm5, ?_⟩
      by_cases hovf : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult ln = true
      · rw [ite_eq_left hovf]; rw [ite_eq_left rfl]
        refine v2HeapInv_dec hFr3 hInv3' hm5 fun _ H4 m6 hle45 _ hInv4 hm6 => ?_
        refine v2HeapInv_dec hFr3 hInv4 hm6 fun _ H5 m7 hle56 _ hInv5 hm7 => ?_
        have hle05 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H5 := by
          have h1 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H4 :=
            LkHeapLeOn.trans (hle03Full.to_on.anti fun _ _ => trivial)
              (hle45.anti fun _ hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega)
                (fc_reach_mono (hle03Full.to_on.anti fun _ _ => trivial) hp))
          exact LkHeapLeOn.trans h1 (hle56.anti fun _ hp => fc_reach_mono h1 hp)
        have hBag0 : bagAdd (v2BagOfOptPtr 0#64) R0 = R0 := by
          funext q; simp [bagAdd, v2BagOfOptPtr, bagEmpty]
        exact hQ 0#64 lh ln (ngIdx + 1#64) H5 lctxNodes m7 hle05 (Or.inr rfl)
          (liveLctxChainMemSafe_mono_on hle05 (heapClosed_reach H0 _) hLctxR0 hLctx)
          (v2ObsLctxFreshAt_mono hle05 hInv5.1.1 hLctx hLhR0 hNg1Le hFrL0)
          (v2ObsLctxNoDup_mono hle05 hInv5.1.1 hLctx hLhR0 hNdL0)
          (hBag0 ▸ hInv5) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) (by fperm hm7)
      · rw [ite_eq_right hovf]
        have hlnLt : ln.toNat < 2 ^ 63 := by
          have h1 := mt BitVec.ult_iff_toNat_lt.mpr hovf
          change ¬ ((0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat < ln.toNat) at h1
          have h2 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
          omega
        have hfid3' : LiveNameIn H3 fid fidNm :=
          liveNameIn_mono_on (hle23.trans hle34Full).to_on (fun _ _ _ _ => trivial) trivial hfidNm1
        have hun3 : LiveNameIn H3 unP un :=
          liveNameIn_mono_on hle03Full.to_on (fun _ _ _ _ => trivial) trivial hun
        have hty3 : LiveExprIn H3 tyP tyE :=
          liveExprIn_mono_on hle03Full.to_on (fun _ _ _ _ => trivial) trivial hty
        have hRun3 : HeapReach H3 (rcSupp (rcAdd1 (rcAdd1 R0 fid) fv)) unP :=
          heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1, R0, bagAdd] at hq ⊢; omega)
            (fc_reach_mono (hle03Full.to_on.anti fun _ _ => trivial) hRun)
        have hRty3 : HeapReach H3 (rcSupp (rcAdd1 (rcAdd1 R0 fid) fv)) tyP :=
          heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1, R0, bagAdd] at hq ⊢; omega)
            (fc_reach_mono (hle03Full.to_on.anti fun _ _ => trivial) hRty)
        refine v2HeapInv_inc hInv3' (fc_liveName_liveObj hfid3')
          (Or.inr (Or.inr (TwoZoneReach.root (by
            unfold rcSupp rcAdd1; simp only [↓reduceIte]; omega)))) hm5
          fun m6 hle34a hInv4a hm6 => ?_
        have hun4a : LiveNameIn (H3.incAtN fid 1) unP un :=
          liveNameIn_mono_on hle34a.to_on (fun _ _ _ _ => trivial) trivial hun3
        refine v2HeapInv_inc hInv4a (fc_liveName_liveObj hun4a)
          (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1] at hq ⊢; omega)
            (fc_reach_mono (hle34a.to_on.anti fun _ _ => trivial) hRun3)))) hm6
          fun m7 hle45a hInv5a hm7 => ?_
        have hle35a := hle34a.trans hle45a
        have hty5a : LiveExprIn ((H3.incAtN fid 1).incAtN unP 1) tyP tyE :=
          liveExprIn_mono_on hle35a.to_on (fun _ _ _ _ => trivial) trivial hty3
        refine v2HeapInv_inc hInv5a (fc_liveExpr_liveObj hty5a)
          (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1] at hq ⊢; omega)
            (fc_reach_mono (hle35a.to_on.anti fun _ _ => trivial) hRty3)))) hm7
          fun m8 hle56a hInv6a hm8 => ?_
        have hle36a := hle35a.trans hle56a
        have hle06a := hle03Full.trans hle36a
        let H6a := ((H3.incAtN fid 1).incAtN unP 1).incAtN tyP 1
        let Rbase := rcAdd1 (rcAdd1 R0 fid) fv
        have hEqL : rcAddList Rbase [lkBox ln, fid, unP, tyP] =
            rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rbase fid) unP) tyP) (lkBox ln) := by
          funext q; simp only [rcAddList, rcAdd1]; omega
        have hInv6List : v2HeapInv H6a (rcAddList Rbase [lkBox ln, fid, unP, tyP]) :=
          hEqL ▸ v2HeapInv_add_scalar hInv6a (Or.inr (lkBox_isTaggedScalar_l ln))
        have hfid6a : LiveNameIn H6a fid fidNm :=
          liveNameIn_mono_on hle36a.to_on (fun _ _ _ _ => trivial) trivial hfid3'
        have hun6a : LiveNameIn H6a unP un :=
          liveNameIn_mono_on hle36a.to_on (fun _ _ _ _ => trivial) trivial hun3
        have hty6a : LiveExprIn H6a tyP tyE :=
          liveExprIn_mono_on hle36a.to_on (fun _ _ _ _ => trivial) trivial hty3
        -- Step 4: `lk_ldecl_mk_cdecl` with exact `tyE`!
        refine fc_ldecl_mk_cdecl_val hFr3 hInv6List.1 hInv6List.2 hlnLt hfid6a hun6a hty6a hm8
          fun decl H7 m9 hle67 hSt7 hB7 hm9 hdecl7 => ?_
        by_cases hd0 : decl = 0#64
        · rw [ite_eq_left hd0]; rw [ite_eq_left rfl]; rw [ite_eq_left hd0] at hSt7 hB7
          refine v2HeapInv_dec hFr3 ⟨hSt7, hB7⟩ hm9 fun _ H8 m10 hle78 _ hInv8 hm10 => ?_
          refine v2HeapInv_dec hFr3 hInv8 hm10 fun _ H9 m11 hle89 _ hInv9 hm11 => ?_
          have hle07 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H7 :=
            LkHeapLeOn.trans (hle06a.to_on.anti fun _ _ => trivial)
              (hle67.anti fun _ hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, Rbase, rcAdd1] at hq ⊢; omega)
                (fc_reach_mono (hle06a.to_on.anti fun _ _ => trivial) hp))
          have hle08 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H8 :=
            LkHeapLeOn.trans hle07 (hle78.anti fun _ hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega) (fc_reach_mono hle07 hp))
          have hle09 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H9 :=
            LkHeapLeOn.trans hle08 (hle89.anti fun _ hp => fc_reach_mono hle08 hp)
          have hBag0 : bagAdd (v2BagOfOptPtr 0#64) R0 = R0 := by
            funext q; simp [bagAdd, v2BagOfOptPtr, bagEmpty]
          exact hQ 0#64 lh ln (ngIdx + 1#64) H9 lctxNodes m11 hle09 (Or.inr rfl)
            (liveLctxChainMemSafe_mono_on hle09 (heapClosed_reach H0 _) hLctxR0 hLctx)
            (v2ObsLctxFreshAt_mono hle09 hInv9.1.1 hLctx hLhR0 hNg1Le hFrL0)
            (v2ObsLctxNoDup_mono hle09 hInv9.1.1 hLctx hLhR0 hNdL0)
            (hBag0 ▸ hInv9) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) (by fperm hm11)
        · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hSt7 hB7
          obtain ⟨hle67Full, biVal, hcDecl7, hIdx7, hFid7, hUn7, hTy7⟩ := hdecl7 hd0
          have hle07Full : H0 ⊆_heap H7 := hle06a.trans hle67Full
          have hEnt7 : LiveLctxEntryMemSafe H7 decl fidNm :=
            Or.inl ⟨lkBox ln, fid, unP, tyP, ln.toNat, un, tyE, biVal, hcDecl7, hIdx7, hFid7,
              hUn7, hTy7⟩
          have hfvE7 : LiveExprIn H7 fv (.fvar fidNm) :=
            liveExprIn_mono_on (hle36a.trans hle67Full).to_on (fun _ _ _ _ => trivial) trivial hfvE3
          have hLctx7 : LiveLctxChainMemSafe H7 lctxNodes lh :=
            liveLctxChainMemSafe_mono_on hle07Full.to_on (fun _ _ _ _ => trivial) trivial hLctx
          let Rrest := rcAdd1 (rcAdd1 (bagAdd (v2BagOfOptPtr ngPfx) R) fid) fv
          have hInv7Push : v2HeapInv H7 (rcAdd1 (bagAdd (v2BagOfOptPtr lh) Rrest) decl) := by
            have hEq : rcAdd1 (bagAdd (v2BagOfOptPtr lh) Rrest) decl = rcAdd1 Rbase decl := by
              funext q; simp only [Rrest, Rbase, R0, rcAdd1, bagAdd]
              by_cases h1 : q = decl <;> by_cases h2 : q = fv <;> by_cases h3 : q = fid <;>
                simp [h1, h2, h3] <;> omega
            exact hEq ▸ ⟨hSt7, hB7⟩
          -- Step 5: push new node onto `lctx`
          refine fc_lctx_push_node_step
            (F := sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)
            (Q := fun (res, ()) m10 =>
              if res = 0#64 then
                lkDecExtCoreSpec (rt, fv, ()) m10
                  (fun _ m11 => lkDecExtCoreSpec (rt, fid, ()) m11
                    (fun _ m12 => Q (0#64, ()) m12) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)
              else
                lkDecExtCoreSpec (rt, res, ()) m10
                  (fun _ m11 => lkDecExtCoreSpec (rt, fid, ()) m11
                    (fun _ m12 => Q (fv, ()) m12) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
            (fun q c hq mx hmx => hFr3 q c hq mx (by fperm hmx))
            hLctx7 hFid7 hEnt7 hInv7Push (by fperm hm9)
            (fun H8 m10 hle78 hInv8 hm10 => by
              dsimp only; rw [ite_eq_left rfl]
              have hEq8 : bagAdd (v2BagOfOptPtr lh) Rrest = rcAdd1 (rcAdd1 R0 fid) fv := by
                funext q; simp only [Rrest, R0, rcAdd1, bagAdd]
                by_cases h1 : q = fv <;> by_cases h2 : q = fid <;> simp [h1, h2] <;> omega
              refine v2HeapInv_dec hFr3 (hEq8 ▸ hInv8) (by fperm hm10)
                fun _ H9 m11 hle89 _ hInv9 hm11 => ?_
              refine v2HeapInv_dec hFr3 hInv9 hm11 fun _ H10 m12 hle910 _ hInv10 hm12 => ?_
              have hle08 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H8 :=
                LkHeapLeOn.trans (hle07Full.to_on.anti fun _ _ => trivial)
                  (hle78.anti fun _ hp => heapReach_mono_roots
                    (fun q hq => by rw [hEq8]; simp only [rcSupp, rcAdd1] at hq ⊢; omega)
                    (fc_reach_mono (hle07Full.to_on.anti fun _ _ => trivial) hp))
              have hle09 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H9 :=
                LkHeapLeOn.trans hle08 (hle89.anti fun _ hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega)
                  (fc_reach_mono hle08 hp))
              have hle010 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H10 :=
                LkHeapLeOn.trans hle09 (hle910.anti fun _ hp => fc_reach_mono hle09 hp)
              have hBag0 : bagAdd (v2BagOfOptPtr 0#64) R0 = R0 := by
                funext q; simp [bagAdd, v2BagOfOptPtr, bagEmpty]
              exact hQ 0#64 lh ln (ngIdx + 1#64) H10 lctxNodes m12 hle010 (Or.inr rfl)
                (liveLctxChainMemSafe_mono_on hle010 (heapClosed_reach H0 _) hLctxR0 hLctx)
                (v2ObsLctxFreshAt_mono hle010 hInv10.1.1 hLctx hLhR0 hNg1Le hFrL0)
                (v2ObsLctxNoDup_mono hle010 hInv10.1.1 hLctx hLhR0 hNdL0)
                (hBag0 ▸ hInv10) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) (by fperm hm12))
            fun node H8 m10 hnode0 hle78Full hCh8 hCtor8 hEnt8 hInv8 hm10 => by
              dsimp only; rw [ite_eq_right hd0]
              have hFr8 : LkExtFramed ext (sfLocalCtxMem lctx node (ln + 1#64) lp ⋆
                  sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F) := by
                have h1 : LkExtFramed ext (cell64 lctx lh ⋆ (cell64 (lctx + 8#64) ln ⋆
                    cell64 (lctx + 16#64) lp ⋆ sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)) :=
                  fun q c hq mx hmx => hFr3 q c hq mx (by unfold sfLocalCtxMem; fperm hmx)
                have h2 := v2_extFramed_cell64_upd (v2 := node) h1
                have h3 : LkExtFramed ext (cell64 (lctx + 8#64) ln ⋆ (cell64 lctx node ⋆
                    cell64 (lctx + 16#64) lp ⋆ sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)) :=
                  fun q c hq mx hmx => h2 q c hq mx (by fperm hmx)
                have h4 := v2_extFramed_cell64_upd (v2 := ln + 1#64) h3
                exact fun q c hq mx hmx => h4 q c hq mx (by unfold sfLocalCtxMem at hmx; fperm hmx)
              -- Dec `decl`, then dec `fid`!
              refine v2HeapInv_dec hFr8 hInv8 (by fperm hm10) fun _ H9 m11 hle89 _ hInv9 hm11 => ?_
              let Rfin := bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr node)
                (bagAdd (v2BagOfOptPtr ngPfx) R))
              have hEq9 : bagAdd (v2BagOfOptPtr node) Rrest = rcAdd1 Rfin fid := by
                funext q
                simp only [Rrest, Rfin, rcAdd1, bagAdd, v2BagOfOptPtr, hfv0, hnode0, ↓reduceIte,
                  bagSingle]
                by_cases h1 : q = fid <;> by_cases h2 : q = fv <;> simp [h1, h2] <;> omega
              refine v2HeapInv_dec hFr8 (hEq9 ▸ hInv9) hm11 fun _ H10 m12 hle910 _ hInv10 hm12 => ?_
              have hle08Full : H0 ⊆_heap H8 := hle07Full.trans hle78Full
              have hNodeR8 : HeapReach H8 (rcSupp (bagAdd (v2BagOfOptPtr node) Rrest)) node :=
                TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnode0, ↓reduceIte, bagSingle]; omega)
              have hNodeR9 : HeapReach H9 (rcSupp Rfin) node :=
                TwoZoneReach.root (by
                  simp only [Rfin, rcSupp, bagAdd, v2BagOfOptPtr, hnode0, ↓reduceIte, bagSingle]
                  omega)
              have hCh9 : LiveLctxChainMemSafe H9 (node :: lctxNodes) node :=
                liveLctxChainMemSafe_mono_on hle89 (heapClosed_reach H8 _) hNodeR8 hCh8
              have hCh10 : LiveLctxChainMemSafe H10 (node :: lctxNodes) node :=
                liveLctxChainMemSafe_mono_on hle910 (heapClosed_reach H9 _) hNodeR9 hCh9
              have hle810R : LkHeapLeOn (HeapReach H8 (rcSupp (bagAdd (v2BagOfOptPtr node)
                  (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) R))))) H8 H10 :=
                LkHeapLeOn.trans (hle89.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by
                    simp only [Rrest, rcSupp, rcAdd1, bagAdd, v2BagOfOptPtr, hfv0, ↓reduceIte,
                      bagSingle] at hq ⊢
                    by_cases h1 : q = fv <;> simp [h1] at hq ⊢ <;> omega) hp)
                  (hle910.anti fun p hp => heapReach_mono_roots
                    (fun q hq => by simp only [Rfin, rcSupp, bagAdd] at hq ⊢; omega)
                    (fc_reach_mono (hle89.anti fun p' hp' => heapReach_mono_roots
                      (fun q hq => by
                        simp only [Rrest, rcSupp, rcAdd1, bagAdd, v2BagOfOptPtr, hfv0, ↓reduceIte,
                          bagSingle] at hq ⊢
                        by_cases h1 : q = fv <;> simp [h1] at hq ⊢ <;> omega) hp') hp))
              have hle010 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H10 := by
                have hLift08 : ∀ p, HeapReach H0 (rcSupp R0) p →
                    HeapReach H8 (rcSupp (bagAdd (v2BagOfOptPtr node)
                      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) R)))) p := by
                  intro p hp
                  have hLhR8 : HeapReach H8 (rcSupp (bagAdd (v2BagOfOptPtr node)
                      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) R)))) lh := by
                    have ⟨eNp, _, _, _⟩ :=
                      v2_ctor_obj_cell64 (rt := 0#64) hCtor8 (k := 1) (by simp) (by simp)
                    exact TwoZoneReach.step (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnode0, ↓reduceIte, bagSingle]
                      omega)) eNp
                  have hp8 := fc_reach_mono (hle08Full.to_on.anti fun _ _ => trivial) hp
                  clear hp
                  induction hp8 with
                  | @root q hr =>
                    simp only [R0, rcSupp, bagAdd, v2BagOfOptPtr] at hr
                    by_cases hq : q = lh
                    · subst hq; exact hLhR8
                    · exact TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr] at hr ⊢
                        split at hr
                        · simp only [bagEmpty] at hr; omega
                        · simp only [bagSingle, hq, ↓reduceIte] at hr; omega)
                  | step _ he ih => exact TwoZoneReach.step ih he
                exact LkHeapLeOn.trans (hle08Full.to_on.anti fun _ _ => trivial)
                  (hle810R.anti hLift08)
              have hNodeR8' : HeapReach H8 (rcSupp (bagAdd (v2BagOfOptPtr node)
                  (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) R)))) node :=
                TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnode0, ↓reduceIte, bagSingle]; omega)
              have hCtor10 : LkTwoZoneCtor H10 LkPersistMap.empty node 0 [decl, lh]
                  (scalarToBytes i64 fidNm.hash) :=
                lkTwoZoneCtor_monoOn hle810R.to_lkHeapMonoOn hNodeR8' hCtor8
              have ⟨eDp8, _, _, _⟩ :=
                v2_ctor_obj_cell64 (rt := 0#64) hCtor8 (k := 0) (by simp) (by simp)
              have hDpR8' := TwoZoneReach.step hNodeR8' eDp8
              have hDecl8 : LkTwoZoneCtor H8 LkPersistMap.empty decl 0 [lkBox ln, fid, unP, tyP]
                  [biVal.toU8.toNat.toUInt8] :=
                lkTwoZoneCtor_mono hle78Full.to_lkHeapMono hcDecl7
              have hDecl10 : LkTwoZoneCtor H10 LkPersistMap.empty decl 0 [lkBox ln, fid, unP, tyP]
                  [biVal.toU8.toNat.toUInt8] :=
                lkTwoZoneCtor_monoOn hle810R.to_lkHeapMonoOn hDpR8' hDecl8
              have ⟨e0, _, _, _⟩ :=
                v2_ctor_obj_cell64 (rt := 0#64) hDecl8 (k := 0) (by simp) (by simp)
              have ⟨e1, _, _, _⟩ :=
                v2_ctor_obj_cell64 (rt := 0#64) hDecl8 (k := 1) (by simp) (by simp)
              have ⟨e2, _, _, _⟩ :=
                v2_ctor_obj_cell64 (rt := 0#64) hDecl8 (k := 2) (by simp) (by simp)
              have ⟨e3, _, _, _⟩ :=
                v2_ctor_obj_cell64 (rt := 0#64) hDecl8 (k := 3) (by simp) (by simp)
              have hIdx10 : LiveNatIn H10 (lkBox ln) ln.toNat :=
                liveNatIn_mono_on hle810R (TwoZoneReach.step hDpR8' e0)
                  (lkNatTwoZone_mono hle78Full.to_lkHeapMono hIdx7)
              have hFid10 : LiveNameIn H10 fid fidNm :=
                liveNameIn_mono_on hle810R (heapClosed_reach H8 _) (TwoZoneReach.step hDpR8' e1)
                  (liveNameIn_mono hle78Full hFid7)
              have hUn10 : LiveNameIn H10 unP un :=
                liveNameIn_mono_on hle810R (heapClosed_reach H8 _) (TwoZoneReach.step hDpR8' e2)
                  (liveNameIn_mono hle78Full hUn7)
              have hTy10 : LiveExprIn H10 tyP tyE :=
                liveExprIn_mono_on hle810R (heapClosed_reach H8 _) (TwoZoneReach.step hDpR8' e3)
                  (liveExprIn_mono hle78Full hTy7)
              have hEnt10 : LiveLctxEntryMemSafe H10 decl fidNm :=
                Or.inl ⟨lkBox ln, fid, unP, tyP, ln.toNat, un, tyE, biVal, hDecl10, hIdx10,
                  hFid10, hUn10, hTy10⟩
              have hnotMem : node ∉ lctxNodes := by cases hCh8 with | cons hnm _ _ _ => exact hnm
              have ⟨hFr10, hNd10, hNotOld⟩ := fc_lctx_push_fresh_nodup hNgLt hle010 hInv10.1.1
                hLctx hLhR0 hnotMem hCtor10 hEnt10 hFrL0 hNdL0
              have hFv10 : LiveExprIn H10 fv (.fvar fidNm) :=
                liveExprIn_mono_on hle810R (heapClosed_reach H8 _) (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, hfv0, ↓reduceIte, bagSingle]; omega))
                  (liveExprIn_mono hle78Full hfvE7)
              exact hQ fv node (ln + 1#64) (ngIdx + 1#64) H10 (node :: lctxNodes) m12 hle010
                (Or.inr rfl) hCh10 hFr10 hNd10 hInv10 (fun h => absurd h hfv0)
                (fun _ => ⟨fidNm, hFv10, rfl,
                  ⟨node, decl, lh, List.mem_cons_self, hCtor10, hEnt10⟩,
                  ⟨node, decl, lh, lkBox ln, fid, unP, tyP, ln.toNat, un, biVal,
                   List.mem_cons_self, hCtor10, hDecl10, hIdx10, hFid10, hUn10, hTy10⟩,
                  hNotOld⟩)
                (by fperm hm12)

/-- Discharges real compiled `lk_lctx_mk_cdecl_fresh` (`v2ObsLctxMkCdeclValSpec`) directly inside
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` extra hyps!). -/
theorem sfCanonΓL1_has_v2Obs_lctxMkCdeclVal (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec :=
  fun _ _ _ _ hs => sfCanonΓL1_has_lctx_mk_cdecl_fresh_ext ro hnd _ _ _ _
    (v2Obs_lctxMkCdeclVal_of_ext hs)

/-- Discharges real compiled `lk_v2_ind_mk_local_for.body` for tightened `v2ObsMkLocalForValSpec`
directly from `lk_ctor_get`, `lk_expr_binder_info`, and `v2ObsLctxMkCdeclValSpec` (`0` extra hyps!).
-/
theorem v2Obs_mkLocalForVal_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBi : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hMk : Γ.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec) :
    ∀ xs m Q, v2ObsMkLocalForValSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_mk_local_for.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_mk_local_for]; rintro ⟨st, piExpr, ⟨⟩⟩ m0 Q
    ⟨rt, lh, ln, pool, ngPfx, ngIdx, H0, ext, R, lctxNodes, pfxNm, un, dom, body, bi, F,
      hLctxNe, hNgNe, hNgLe, hLctx, hPfx, hFrL0, hNdL0, hPi, hPiR, hInv, hFr, hm0, hQ⟩
  unfold Func.wp lk_v2_ind_mk_local_for_body
  have hLh : LkLiveHeapInv rt H0 m0 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      _) m0) hInv.1.2.2.2.2.2.1
  rcases hPi with ⟨unP, domP, bodyP, hcPi, hUn, hDom, _⟩
  have ⟨eUn, _, _, hGetUn⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 0) (by simp) (by simp)
  have ⟨eDom, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 1) (by simp) (by simp)
  have hUnR : HeapReach H0 (rcSupp R) unP := TwoZoneReach.step hPiR eUn
  have hDomR : HeapReach H0 (rcSupp R) domP := TwoZoneReach.step hPiR eDom
  have hBiStep : ∀ {K : Post [i32]}, K (bi.toU8.setWidth 32, ()) m0 →
      lkExprBinderInfoSpec (piExpr, ()) m0 K (fun _ _ _ _ => False) := by
    intro K hK
    dsimp only [lkExprBinderInfoSpec]
    rcases hcPi with ⟨hp0, hns, ⟨o, ho, htg, hch, hpay⟩ | ⟨_, hpe, _⟩⟩
    · obtain ⟨Fo, hmo⟩ := lkLiveHeapInv_obj_sep hLh ho
      refine ⟨hns, o.hdr, ?_⟩
      have htg7 : o.hdr.tag = 7#8 := BitVec.eq_of_toNat_eq htg
      have h67 : o.hdr.tag = 6#8 ∨ o.hdr.tag = 7#8 := Or.inr htg7
      dsimp only [LkHeapObj.atPtr, LkObjPayload.atPtr] at hmo
      rw [hpay] at hmo
      simp only [List.length_cons, List.length_nil] at hmo
      have hscBytes : bytes (piExpr + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1) * 8))
          (scalarToBytes i64 (LkExpr.forallE un dom body bi).data ++ [bi.toU8.toNat.toUInt8]) =
          (bytes (piExpr + 32#64) (scalarToBytes i64 (LkExpr.forallE un dom body bi).data) ⋆
           cell (t := i8) (piExpr + 40#64) bi.toU8) := by
        have hlen8 : (scalarToBytes i64 (LkExpr.forallE un dom body bi).data).length = 8 := by
          rw [scalarToBytes_length]; rfl
        rw [show BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1) * 8) = 32#64 from rfl,
          fc_bytes_append (h := by rw [hlen8]; show 8 + 1 ≤ 2 ^ 64; decide), hlen8,
          show piExpr + 32#64 + BitVec.ofNat 64 8 = piExpr + 40#64 by rw [BitVec.add_assoc]; rfl,
          fc_bytes_i8]
      rw [hscBytes] at hmo
      refine ⟨array64 (piExpr + 8#64) [unP, domP, bodyP] ⋆
          bytes (piExpr + 32#64) (scalarToBytes i64 (LkExpr.forallE un dom body bi).data) ⋆
          region (piExpr + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1) * 8 +
            (scalarToBytes i64 (LkExpr.forallE un dom body bi).data ++
              [bi.toU8.toNat.toUInt8]).length))
            (o.cap - (8 + (0 + 1 + 1 + 1) * 8 +
              (scalarToBytes i64 (LkExpr.forallE un dom body bi).data ++
                [bi.toU8.toNat.toUInt8]).length)) ⋆ Fo, ?_⟩
      rw [ite_eq_left h67]
      exact ⟨bi.toU8, by fperm hmo, hK⟩
    · cases hpe
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hGetUn (by decide) m0 hLh _ _ ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hGetDom (by decide) m0 hLh _ _ ?_
      apply wp_call_of_spec; apply hBi; dsimp only [vals, Arg.val]
      refine hBiStep ?_
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec; apply hMk; dsimp only [vals, Arg.val]
          refine ⟨lh, ln, pool, ngPfx, ngIdx, H0, ext, R, lctxNodes, pfxNm, un, dom,
            cell64 st rt ⋆ F, hLctxNe, hNgNe, hNgLe, hLctx, hPfx, hFrL0, hNdL0, hUn, hUnR,
            hDom, hDomR, hInv,
            fun q c hq mx hmx => hFr q c hq mx (by fperm hmx),
            by fperm hm0,
            fun fv lh' ln' ng' H' lctxN' m' hle hng hlc hfr' hnd' hinv' hfv0 hfvNe hm' => by
              sym =>
                fsteps
                ftactic =>
                  exact hQ fv lh' ln' ng' H' lctxN' m' hle hng hlc hfr' hnd' hinv' hfv0 hfvNe
                    (by fperm hm')⟩

end

/-! ## 3. Exact Compiled `lk_lctx_mk_pi` (`v2ObsLctxMkPiValSpec` → `v2ObsMkPiReal`) -/

private theorem fc_reach_mono_rcAdd1 {H : LkHeapMap} {R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : HeapReach H (rcSupp R) q) : HeapReach H (rcSupp (rcAdd1 R x)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, rcAdd1] at hp ⊢; split <;> omega) h

private theorem fc_reach_mono_bagAdd_r {H : LkHeapMap} {A B : Bag} {q : BitVec 64}
    (h : HeapReach H (rcSupp B) q) : HeapReach H (rcSupp (bagAdd A B)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, bagAdd] at hp ⊢; omega) h

private theorem fc_array64_split_take {p : BitVec 64} :
    ∀ (xs : List (BitVec 64)) (k : Nat), k ≤ xs.length → xs.length * 8 < 2 ^ 64 →
      array64 p xs = (array64 p (xs.take k) ⋆
        array64 (p + BitVec.ofNat 64 (k * 8)) (xs.drop k)) := by
  intro xs; induction xs generalizing p with
  | nil =>
    intro k hk _; cases Nat.le_zero.mp hk
    funext m; apply propext; simp [array64, sep_emp]
  | cons x tl ih =>
    intro k hk hfit
    cases k with
    | zero => funext m; apply propext; simp [array64, emp_sep]
    | succ k' =>
      have hk' : k' ≤ tl.length := by simpa using hk
      have hfit' : tl.length * 8 < 2 ^ 64 := by simp at hfit; omega
      have hrec := ih (p := p + 8) k' hk' hfit'
      have haddr : p + 8 + BitVec.ofNat 64 (k' * 8) = p + BitVec.ofNat 64 ((k' + 1) * 8) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k' * 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (k' + 1) * 8 < 2 ^ 64)]; omega
      funext m; apply propext
      simp only [List.take_succ_cons, List.drop_succ_cons, array64_cons]
      rw [hrec, haddr]; constructor <;> intro hm <;> fperm hm

private theorem fc_array64_extract_at {p : BitVec 64} (xs : List (BitVec 64)) (k : Nat)
    (hk : k < xs.length) (hfit : xs.length * 8 < 2 ^ 64) :
    ∃ R : Mem 64 → Prop, array64 p xs =
      (cell64 (p + BitVec.ofNat 64 (k * 8)) (xs[k]'hk) ⋆ R) := by
  have h1 := fc_array64_split_take (p := p) xs k (Nat.le_of_lt hk) hfit
  have hdrop : xs.drop k = (xs[k]'hk) :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hdrop, array64_cons] at h1
  refine ⟨array64 p (xs.take k) ⋆
    array64 (p + BitVec.ofNat 64 (k * 8) + 8#64) (xs.drop (k + 1)), ?_⟩
  funext m; apply propext; rw [h1]; constructor <;> intro hm <;> fperm hm

private theorem fc_v2_of_algLe_expr {H H' : LkHeapMap} {R : Bag} {r : BitVec 64} {rE : LkExpr}
    (hInv : v2HeapInv H R) (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (hSt' : LkAlgHeapInvLe 0 H' (if r = 0#64 then R else rcAdd1 R r))
    (hr : r ≠ 0#64 → LiveExprIn H' r rE ∧ LkExprNatsBound rE) :
    v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) := by
  refine ⟨hSt', ?_⟩
  have hSub := UnivMpzBoundLeBase.lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hInv.1.2.1
    hInv.1.2.2.2.2.2.2.2 hInv.2 (fun _ h => h) hle hSt'.2.2.2.2.1
  by_cases hr0 : r = 0#64
  · rw [ite_eq_left hr0]; exact hSub
  · rw [ite_eq_right hr0]
    exact UnivMpzBoundLeNats.lkHeapMpzBoundWfOnReach_rcAdd1 hSub
      (UnivMpzBoundLeNats.liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1
        (hr hr0).1 (hSt'.2.2.1 r rE (hr hr0).1).2 (hr hr0).2)

private theorem fc_liveLctxChain_to_chainAt_nodes {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ {addrs : List (BitVec 64)} {head : BitVec 64},
      LiveLctxChainMemSafe H addrs head →
      ∃ nds : List LkLctxNode,
        lkLctxChainAt (LiveNatIn H) m nds head ∧
        ∀ nd ∈ nds,
          nd.hashVal = nd.fvarName.hash ∧ nd.declPtr ≠ 0#64 ∧
          LiveLctxEntryMemSafe H nd.declPtr nd.fvarName ∧
          HeapReach H (fun q => q = head) nd.declPtr ∧
          (∃ p ∈ addrs, ∃ np, LkTwoZoneCtor H LkPersistMap.empty p 0 [nd.declPtr, np]
            (scalarToBytes i64 nd.fvarName.hash))
  | _, _, .nil => ⟨[], Or.inr (by decide), fun _ h => nomatch h⟩
  | _, _, @LiveLctxChainMemSafe.cons _ head dp np _ fid _ hc hent hrest => by
    obtain ⟨nds, hch, hall⟩ := fc_liveLctxChain_to_chainAt_nodes hinv hrest
    obtain ⟨chdr, F1, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
    have h24 : head + BitVec.ofNat 64 (8 + [dp, np].length * 8) = head + 24#64 := rfl
    rw [array64_cons, array64_cons, array64_nil,
      show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl, h24,
      show bytes (head + 24#64) (scalarToBytes i64 fid.hash) = cell64 (head + 24#64) fid.hash
        from rfl] at hmNode
    have hfidM : ∃ fidp, LiveNameIn H fidp fid ∧
        ∃ Rf, (cell64 (dp + 16#64) fidp ⋆ Rf) m ∧ dp ≠ 0#64 := by
      rcases hent with ⟨idxp, fidp, unp, typ, _, _, _, _, hcd, _, hfid, _, _⟩ |
          ⟨idxp, fidp, unp, typ, valp, _, _, _, _, hcd, _, hfid, _, _, _⟩
      · obtain ⟨_, _, _, _, _, hmD⟩ := liveCtor_sep hinv hcd
        rw [array64_cons, array64_cons,
          show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmD
        exact ⟨fidp, hfid, _, by fperm hmD, hcd.1⟩
      · obtain ⟨_, _, _, _, _, hmD⟩ := liveCtor_sep hinv hcd
        rw [array64_cons, array64_cons,
          show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmD
        exact ⟨fidp, hfid, _, by fperm hmD, hcd.1⟩
    obtain ⟨fidp, hfid, Rf, hRf, hdp0⟩ := hfidM
    let nd0 : LkLctxNode := ⟨dp, fid.hash, fidp, fid⟩
    have hch0 : lkLctxChainAt (LiveNatIn H) m (nd0 :: nds) head :=
      ⟨hc.1, hc.2.1, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmNode⟩, ⟨Rf, hRf⟩,
        liveNameIn_to_lkNameMemAt hinv hfid, np, _, by fperm hmNode, hch⟩
    have hreachDp : HeapReach H (fun q => q = head) dp :=
      TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hreachNp : HeapReach H (fun q => q = head) np :=
      TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    refine ⟨nd0 :: nds, hch0, fun nd hnd => ?_⟩
    rcases List.mem_cons.mp hnd with rfl | htl
    · exact ⟨rfl, hdp0, hent, hreachDp, head, List.mem_cons_self, np, hc⟩
    · obtain ⟨h1, h2, h3, h4, p, hp, np', hcp⟩ := hall nd htl
      have hlift : ∀ {q}, HeapReach H (fun x => x = np) q → HeapReach H (fun x => x = head) q := by
        intro q hq
        induction hq with
        | root hr => exact hr ▸ hreachNp
        | step _ hstep ih => exact TwoZoneReach.step ih hstep
      exact ⟨h1, h2, h3, hlift h4, p, List.mem_cons_of_mem _ hp, np', hcp⟩

private theorem fc_findDecl_exact {rt lctx lh ln lp fidP : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {lctxNodes : List (BitVec 64)} {fid : LkName} {domE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hlctx0 : lctx ≠ 0#64) (hch : LiveLctxChainMemSafe H lctxNodes lh)
    (hNdL : v2ObsLctxNoDup H lctxNodes)
    (hfid : LiveNameIn H fidP fid)
    (hfidR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) fidP)
    (hTy : v2ObsLctxFvarTy H lctxNodes fid domE)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F) m)
    (hQ : ∀ dp, (dp ≠ 0#64 →
        ∃ (idxP fidP' unP tyP : BitVec 64) (idxN : Nat) (unN : LkName) (biU8 : LkBinderInfo),
          LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxP, fidP', unP, tyP]
            [biU8.toU8.toNat.toUInt8] ∧
          LiveNatIn H idxP idxN ∧ LiveNameIn H fidP' fid ∧ LiveNameIn H unP unN ∧
          LiveExprIn H tyP domE ∧
          HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) dp) → Q (dp, ()) m) :
    lkLctxFindDeclSpec (lctx, fidP, ()) m Q X := by
  dsimp only [lkLctxFindDeclSpec]
  rw [ite_eq_right (not_or.mpr ⟨hlctx0, fc_liveName_ne0 hfid⟩)]
  have hSub := v2HeapInv_strictSub hInv
  let H_sub := lkHeapReachPart H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H_sub :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have hcl : HeapClosed H (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) :=
    heapClosed_reach H _
  have hinvFull : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  have hinvSub : LkLiveHeapInv rt H_sub m :=
    UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hinvFull hSub.1
  have hfidSub : LiveNameIn H_sub fidP fid := liveNameIn_mono_on hLeSub hcl hfidR hfid
  have hchSub : LiveLctxChainMemSafe H_sub lctxNodes lh := by
    cases hch with
    | nil => exact .nil
    | cons hnot hc he hrest =>
      have hlhR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) lh :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, bagSingle, ite_eq_right hc.1, ite_true]; omega)
      exact liveLctxChainMemSafe_mono_on hLeSub hcl hlhR (.cons hnot hc he hrest)
  obtain ⟨ndsS, hchAtS, hallS⟩ := fc_liveLctxChain_to_chainAt_nodes hinvSub hchSub
  have hwfSub : LkHeapWf H_sub := fun p o hp => hInv.1.1 p o (hSub.1 p o hp)
  have hNatCompat : LkNatPairCompat (LiveNatIn H_sub) m :=
    lkNatPairCompat_of_liveHeapInv hinvSub hSub.2.1
  have hNmDet : LkNameMemDet (LiveNatIn H_sub) m := lkNameMemAt_det_of_wf hwfSub
  have hNmMem : lkNameMemAt (LiveNatIn H_sub) m fid fidP :=
    liveNameIn_to_lkNameMemAt hinvSub hfidSub
  have hlctxM :
      (lkLocalCtxMem lctx lh ln lp ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m := by
    unfold sfLocalCtxMem at hm; unfold lkLocalCtxMem; fperm hm
  refine ⟨LiveNatIn H_sub, fid, lh, ln, lp, ndsS, _, hNatCompat, hNmDet, hNmMem, hlctxM, hchAtS, ?_⟩
  refine hQ (lkLctxChainLookup fid.hash fid ndsS) fun hdp0 => ?_
  have hlhRoot : ∀ {q}, HeapReach H_sub (fun x => x = lh) q →
      (∃ o, H_sub q = some o) → HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) q := by
    intro q hq ⟨oq, hoq⟩
    cases hch with
    | nil =>
      have hq1_aux : ∀ {x}, HeapReach H_sub (fun z => z = 1#64) x → x = 1#64 := by
        intro x hx; induction hx with
        | root hr => exact hr
        | step _ he ih =>
          rw [ih] at he
          rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩
          · exact absurd hns (by decide)
          · exact absurd hns (by decide)
      have hq1 := hq1_aux hq
      subst hq1; have h := (hInv.1.1 1#64 oq (hSub.1 1#64 oq hoq)).2; exact absurd h (by decide)
    | cons _ hc _ _ =>
      have hlhR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) lh :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, bagSingle, ite_eq_right hc.1, ite_true]; omega)
      have hqH := fc_reach_mono ((lkHeapStrictSub_le hSub).to_on.anti fun _ _ => trivial) hq
      clear hoq hq
      induction hqH with
      | root hr => exact hr ▸ hlhR
      | step _ he ih => exact TwoZoneReach.step ih he
  have hFindNode : ∀ {xs : List LkLctxNode},
      (∀ nd ∈ xs, nd.hashVal = nd.fvarName.hash ∧ nd.declPtr ≠ 0#64 ∧
        LiveLctxEntryMemSafe H_sub nd.declPtr nd.fvarName ∧
        HeapReach H_sub (fun q => q = lh) nd.declPtr ∧
        (∃ p ∈ lctxNodes, ∃ np, LkTwoZoneCtor H_sub LkPersistMap.empty p 0 [nd.declPtr, np]
          (scalarToBytes i64 nd.fvarName.hash))) →
      lkLctxChainLookup fid.hash fid xs ≠ 0#64 →
      ∃ (p np : BitVec 64), p ∈ lctxNodes ∧
        LkTwoZoneCtor H LkPersistMap.empty p 0 [lkLctxChainLookup fid.hash fid xs, np]
          (scalarToBytes i64 fid.hash) ∧
        LiveLctxEntryMemSafe H (lkLctxChainLookup fid.hash fid xs) fid ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) (lkLctxChainLookup fid.hash fid xs) := by
    intro xs; induction xs with
    | nil => intro _ h; exact absurd rfl h
    | cons nd tl ih =>
      intro hall' hne; unfold lkLctxChainLookup at hne ⊢
      by_cases hh : nd.hashVal = fid.hash
      · rw [ite_eq_left hh] at hne ⊢
        by_cases hb : (nd.fvarName == fid) = true
        · rw [ite_eq_left hb]
          have hnmEq : nd.fvarName = fid := beq_iff_eq.mp hb
          obtain ⟨_, _, hentS, hreachS, p, hp, np, hcpS⟩ := hall' nd List.mem_cons_self
          have hsubLe := lkHeapStrictSub_le hSub
          have hentH : LiveLctxEntryMemSafe H nd.declPtr fid :=
            hnmEq ▸ liveLctxEntryMemSafe_mono_on hsubLe.to_on (fun _ _ _ _ => trivial) trivial hentS
          have hdpObj : ∃ o, H_sub nd.declPtr = some o := by
            rcases hentS with ⟨_, _, _, _, _, _, _, _, hc, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hc, _⟩
            · rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp', _⟩⟩
              · exact ⟨o, ho⟩
              · cases hp'
            · rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp', _⟩⟩
              · exact ⟨o, ho⟩
              · cases hp'
          exact ⟨p, np, hp, hnmEq ▸ lkTwoZoneCtor_mono hsubLe.to_lkHeapMono hcpS, hentH,
            hlhRoot hreachS hdpObj⟩
        · rw [ite_eq_right hb] at hne ⊢
          exact ih (fun x hx => hall' x (List.mem_cons_of_mem _ hx)) hne
      · rw [ite_eq_right hh] at hne ⊢
        exact ih (fun x hx => hall' x (List.mem_cons_of_mem _ hx)) hne
  obtain ⟨p1, np1, hp1, hcP1, hEnt1, hdpR⟩ := hFindNode hallS hdp0
  obtain ⟨p0, dp0, np0, idxp, fidp, unp, typ, idx, un, bi, hp0, hcP0, hcDp0, h1, h2, h3, h4⟩ := hTy
  have hEnt0 : LiveLctxEntryMemSafe H dp0 fid :=
    Or.inl ⟨idxp, fidp, unp, typ, idx, un, domE, bi, hcDp0, h1, h2, h3, h4⟩
  have hpEq : p1 = p0 := hNdL p1 hp1 p0 hp0 _ np1 _ dp0 np0 _ fid hcP1 hEnt1 hcP0 hEnt0
  subst hpEq
  have hdpEq : lkLctxChainLookup fid.hash fid ndsS = dp0 := by
    rcases hcP1 with ⟨_, _, ⟨o1, ho1, _, _, hp1'⟩ | ⟨_, hpe1, _⟩⟩
    · rcases hcP0 with ⟨_, _, ⟨o0, ho0, _, _, hp0'⟩ | ⟨_, hpe0, _⟩⟩
      · rw [ho1] at ho0; injection ho0 with hoEq; subst hoEq; rw [hp1'] at hp0'
        injection hp0' with hos _; cases hos; rfl
      · cases hpe0
    · cases hpe1
  rw [hdpEq] at hdpR ⊢
  exact ⟨idxp, fidp, unp, typ, idx, un, bi, hcDp0, h1, h2, h3, h4, hdpR⟩

private theorem fc_validateFvars_v2 {rt lctx lh ln lp : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {lctxNodes : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hlctx0 : lctx ≠ 0#64) (hch : LiveLctxChainMemSafe H lctxNodes lh)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F) m) :
    ∀ (ps : List (BitVec 64))
      (_hps : ∀ p ∈ ps, ∃ fid, LiveExprIn H p (.fvar fid) ∧ HeapReach H (rcSupp R) p)
      {Q : Post [i32]} (_hK : ∀ ok, (ok = 0#32 ∨ ok = 1#32) → Q (ok, ()) m),
      lkLctxValidateFvarsList lctx ps m Q := by
  intro ps; induction ps with
  | nil => intro _ _ hK; exact hK 1#32 (Or.inr rfl)
  | cons p tl ih =>
    intro hps Q hK
    dsimp only [lkLctxValidateFvarsList, lkLctxFindDeclFvarSpec]
    obtain ⟨fid, hfp, hfpR⟩ := hps p List.mem_cons_self
    have hp0 : p ≠ 0#64 := fc_liveExpr_ne0 hfp
    have hns : isTaggedScalar p = false := by rcases hfp with ⟨_, hcFv, _⟩; exact hcFv.2.1
    rw [ite_eq_right (by
      intro h; rcases h with h | h | h; exact hlctx0 h; exact hp0 h; rw [hns] at h; cases h)]
    have hinvL : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
    rcases hfp with ⟨fidP, hcFv, hfid⟩
    obtain ⟨hdr, R0, htag, _, _, hm0⟩ := liveCtor_sep hinvL hcFv
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
    rw [array64_cons, array64_nil] at hm0
    refine ⟨hdr, _, by fperm hm0, ?_⟩
    rw [ite_eq_right (by rw [htag1]; decide)]
    refine ⟨fidP, _, (by fperm hm0), ?_⟩
    have hfidR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) fidP :=
      TwoZoneReach.step (fc_reach_mono_bagAdd_r hfpR)
        (Or.inl ⟨1, [fidP], scalarToBytes i64 (LkExpr.fvar fid).data, hcFv, List.mem_cons_self⟩)
    -- Reuse `fc_liveLctxChain_to_chainAt_nodes` for `lkLctxFindDeclSpec`!
    dsimp only [lkLctxFindDeclSpec]
    rw [ite_eq_right (not_or.mpr ⟨hlctx0, fc_liveName_ne0 hfid⟩)]
    have hSub := v2HeapInv_strictSub hInv
    let H_sub := lkHeapReachPart H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))
    have hLeSub : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H_sub :=
      fun q o hq ho => ⟨o, hSub.2.2.2 q o hq ho, rfl, rfl, rfl, rfl⟩
    have hcl := heapClosed_reach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))
    have hinvSub : LkLiveHeapInv rt H_sub m := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hinvL hSub.1
    have hfidSub : LiveNameIn H_sub fidP fid := liveNameIn_mono_on hLeSub hcl hfidR hfid
    have hchSub : LiveLctxChainMemSafe H_sub lctxNodes lh := by
      cases hch with
      | nil => exact .nil
      | cons hnot hc he hrest =>
        have hlhR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) lh :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, bagSingle, ite_eq_right hc.1, ite_true]
            omega)
        exact liveLctxChainMemSafe_mono_on hLeSub hcl hlhR (.cons hnot hc he hrest)
    obtain ⟨ndsS, hchAtS, _⟩ := liveLctxChainMemSafe_to_chainAt hinvSub hchSub
    have hwfSub : LkHeapWf H_sub := fun q o hq => hInv.1.1 q o (hSub.1 q o hq)
    refine ⟨LiveNatIn H_sub, fid, lh, ln, lp, ndsS, _,
      lkNatPairCompat_of_liveHeapInv hinvSub hSub.2.1, lkNameMemAt_det_of_wf hwfSub,
      liveNameIn_to_lkNameMemAt hinvSub hfidSub,
      by unfold sfLocalCtxMem at hm; unfold lkLocalCtxMem; fperm hm, hchAtS, ?_⟩
    by_cases hdp0 : lkLctxChainLookup fid.hash fid ndsS = 0#64
    · rw [ite_eq_left hdp0]; exact hK 0#32 (Or.inl rfl)
    · rw [ite_eq_right hdp0]
      exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) hK

private theorem fc_mkPiLoopPure_append (fids : List LkName)
    (dPref dSuf : List (LkName × LkExpr × LkBinderInfo)) :
    ∀ (k : Nat) (cur : LkExpr), k ≤ dPref.length →
      v2ObsMkPiLoopPure fids (dPref ++ dSuf) k cur = v2ObsMkPiLoopPure fids dPref k cur
  | 0, _, _ => rfl
  | k + 1, cur, hk => by
    unfold v2ObsMkPiLoopPure
    have hget : (dPref ++ dSuf).getD k (.anonymous, .sort .zero, .default) =
        dPref.getD k (.anonymous, .sort .zero, .default) := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : k < dPref.length)]
    rw [hget]
    exact fc_mkPiLoopPure_append fids dPref dSuf k _ (by omega)

private theorem fc_mkPiLoop_val {rt lctx pool lh ln lp fvars : BitVec 64}
    {remDead : Bool}
    {ext : AllocMap} {R : Bag} {lctxNodes fvPtrs : List (BitVec 64)}
    {fids : List LkName} {domEs : List LkExpr} {F : Mem 64 → Prop} {Q : Post [i64]}
    (hlctx0 : lctx ≠ 0#64) (hfit : fvPtrs.length * 8 < 2 ^ 64)
    (hFr : LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ array64 fvars fvPtrs ⋆ F)) :
    let R0 := bagAdd (v2BagOfOptPtr lh) R
    ∀ (k : Nat) (_hkLe : k ≤ fvPtrs.length) (_hfk : k ≤ fids.length) (_hdk : k ≤ domEs.length)
      {curR : BitVec 64} {Hk : LkHeapMap} {curE : LkExpr} {mk : Mem 64},
      LiveLctxChainMemSafe Hk lctxNodes lh → v2ObsLctxNoDup Hk lctxNodes →
      (∀ i (_hi : i < k) (hil : i < fvPtrs.length) (hif : i < fids.length) (hid : i < domEs.length),
        LiveExprIn Hk (fvPtrs[i]'hil) (.fvar (fids[i]'hif)) ∧
        v2ObsLctxFvarTy Hk lctxNodes (fids[i]'hif) (domEs[i]'hid) ∧
        HeapReach Hk (rcSupp R0) (fvPtrs[i]'hil)) →
      v2HeapInv Hk (rcAdd1 R0 curR) →
      LiveExprIn Hk curR curE → LkExprNatsBound curE →
      (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆
        sfLocalCtxMem lctx lh ln lp ⋆ array64 fvars fvPtrs ⋆ F) mk →
      (∀ res H' m',
        LkHeapLeOn (HeapReach Hk (rcSupp R0)) Hk H' →
        v2HeapInv H' (if res = 0#64 then R0 else rcAdd1 R0 res) →
        (res ≠ 0#64 → ∃ decls : List (LkName × LkExpr × LkBinderInfo),
          decls.length = k ∧
          (∀ j (hj : j < decls.length) (hjd : j < domEs.length),
            (decls[j]'hj).2.1 = domEs[j]'hjd) ∧
          LiveExprIn H' res (v2ObsMkPiLoopPure fids decls k curE)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
          sfLocalCtxMem lctx lh ln lp ⋆ array64 fvars fvPtrs ⋆ F) m' → Q (res, ()) m') →
      lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec
        lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsLeSpec
        rt lctx pool fvars false remDead k curR mk Q := by
  intro R0 k; induction k with
  | zero =>
    intro _ _ _ curR Hk curE mk _ _ _ hInvk hcur _ hmk hQ
    have hcur0 : curR ≠ 0#64 := fc_liveExpr_ne0 hcur
    exact hQ curR Hk mk (LkHeapLeOn.refl _ Hk) (by rw [ite_eq_right hcur0]; exact hInvk)
      (fun _ => ⟨[], rfl, (fun _ hj _ => nomatch hj), hcur⟩) hmk
  | succ k ih =>
    intro hkLe hfk hdk curR Hk curE mk hchk hNdk hfvs hInvk hcur hcurNb hmk hQ
    let Fall : Mem 64 → Prop := sfLocalCtxMem lctx lh ln lp ⋆ array64 fvars fvPtrs ⋆ F
    have hInvR0 : v2HeapInv Hk R0 :=
      v2HeapInv_weaken (fun q => by dsimp only [R0]; simp only [rcAdd1]; split <;> omega) hInvk
    have hfail : ∀ {H1 : LkHeapMap} {m1 : Mem 64},
        LkHeapLeOn (HeapReach Hk (rcSupp R0)) Hk H1 →
        v2HeapInv H1 (rcAdd1 R0 curR) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Fall) m1 →
        lkDecExtCoreSpec (rt, curR, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False) :=
      fun hle1 hInv1 hm1 => v2HeapInv_dec hFr hInv1 hm1 fun _ H2 m2 hle12 _ hInv2 hm2 =>
        hQ 0#64 H2 m2 (lkHeapLeOn_reach_trans hle1 hle12) (by rw [ite_eq_left rfl]; exact hInv2)
          (fun h => absurd rfl h) (by fperm hm2)
    have hklt : k < fvPtrs.length := by omega
    obtain ⟨Rf, hArrEq⟩ := fc_array64_extract_at (p := fvars) fvPtrs k hklt hfit
    dsimp only [lkLctxMkBindingLoopExtSpec]
    have hOff : BitVec.ofNat 64 k * 8#64 = BitVec.ofNat 64 (k * 8) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k * 8 < 2 ^ 64)]
    refine ⟨fvPtrs[k]'hklt,
      LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ Rf ⋆ F,
      (by rw [hArrEq] at hmk; rw [hOff]; fperm hmk), ?_⟩
    obtain ⟨hfkL, hfkTy, hfkR⟩ := hfvs k (by omega) hklt (by omega) (by omega)
    have hinvL : LkLiveHeapInv rt Hk mk :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hmk) hInvk.1.2.2.2.2.2.1
    rcases hfkL with ⟨fidP, hcFv, hfid⟩
    rw [ite_eq_right (not_or.mpr ⟨hcFv.1, by rw [hcFv.2.1]; decide⟩)]
    obtain ⟨hdrFv, _, htgFv, _, _, hmFv⟩ := liveCtor_sep hinvL hcFv
    rw [array64_cons, array64_nil] at hmFv
    dsimp only [lkObjTagSpec]
    rw [ite_eq_right (by rw [hcFv.2.1]; decide)]
    refine ⟨hdrFv, _, by fperm hmFv, ?_⟩
    have htg1 : hdrFv.tag.setWidth 32 = 1#32 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgFv]
    rw [ite_eq_right (by rw [htg1]; decide)]
    refine ⟨fidP, _, (by rw [show fvPtrs[k]'hklt + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) =
      fvPtrs[k]'hklt + 8#64 by bv_omega]; fperm hmFv), ?_⟩
    have hfidR : HeapReach Hk (rcSupp R0) fidP :=
      TwoZoneReach.step hfkR
        (Or.inl ⟨1, [fidP], scalarToBytes i64 (LkExpr.fvar (fids[k]'(by omega))).data,
          hcFv, List.mem_cons_self⟩)
    refine fc_findDecl_exact hlctx0 hchk hNdk hfid hfidR hfkTy hInvR0
      (by fperm hmk) fun dp hdp => ?_
    by_cases hdp0 : dp = 0#64
    · rw [ite_eq_left hdp0]
      exact hfail (LkHeapLeOn.refl _ Hk) hInvk (by dsimp only [Fall]; fperm hmk)
    · rw [ite_eq_right hdp0]
      obtain ⟨idxP, fidP', unP, tyP, idxN, unN, biU8, hcD, _, _, hun, hty, hdpR⟩ := hdp hdp0
      have mkSub : ∀ {H1 : LkHeapMap} {R1 : Bag},
          LkHeapLeOn (HeapReach Hk (rcSupp R0)) Hk H1 → (∀ q, R0 q ≤ R1 q) →
          LkExprListLiveBvr H1 ((fids.take k).map LkExpr.fvar) (fvPtrs.take k) := by
        intro H1 _ hle1 _
        have go : ∀ (j : Nat) (hj : j ≤ k),
            LkExprListLiveBvr H1 ((fids.take j).map LkExpr.fvar) (fvPtrs.take j) := by
          intro j; induction j with
          | zero => intro _; trivial
          | succ j ihj =>
            intro hj
            have hprev := ihj (by omega)
            have hjlt : j < fvPtrs.length := by omega
            have hjf : j < fids.length := by omega
            obtain ⟨hfj, _, hfjR⟩ := hfvs j (by omega) hjlt hjf (by omega)
            have hfj1 : LiveExprIn H1 (fvPtrs[j]'hjlt) (.fvar (fids[j]'hjf)) :=
              liveExprIn_mono_on hle1 (heapClosed_reach Hk _) hfjR hfj
            have htkF : (fids.take (j + 1)).map LkExpr.fvar =
                (fids.take j).map LkExpr.fvar ++ [.fvar (fids[j]'hjf)] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hjf, Option.toList_some,
                List.map_append, List.map_singleton]
            have htkP : fvPtrs.take (j + 1) = fvPtrs.take j ++ [fvPtrs[j]'hjlt] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hjlt, Option.toList_some]
            have hcat : ∀ {xs ys : List LkExpr} {ps qs : List (BitVec 64)},
                LkExprListLiveBvr H1 xs ps → LkExprListLiveBvr H1 ys qs →
                LkExprListLiveBvr H1 (xs ++ ys) (ps ++ qs) := by
              intro xs; induction xs with
              | nil => intro _ ps _ h1 h2; cases ps; exact h2; cases h1
              | cons _ _ ihx =>
                intro _ ps _ h1 h2; cases ps with
                | nil => cases h1
                | cons _ _ => exact ⟨h1.1, ihx h1.2 h2⟩
            rw [htkF, htkP]; exact hcat hprev ⟨hfj1, trivial⟩
        exact go k (Nat.le_refl k)
      obtain ⟨hdrD, RD, htagD, _, _, hmD⟩ := liveCtor_sep hinvL hcD
      have htagD0 : hdrD.tag = 0#8 := BitVec.eq_of_toNat_eq htagD
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil] at hmD
      have hunR : HeapReach Hk (rcSupp R0) unP :=
        TwoZoneReach.step hdpR (Or.inl ⟨0, [idxP, fidP', unP, tyP], [biU8.toU8.toNat.toUInt8], hcD,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
      have htyR : HeapReach Hk (rcSupp R0) tyP :=
        TwoZoneReach.step hdpR (Or.inl ⟨0, [idxP, fidP', unP, tyP], [biU8.toU8.toNat.toUInt8], hcD,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
      have hSubR0 := v2HeapInv_strictSub hInvR0
      have hLeSubR0 : LkHeapLeOn (HeapReach Hk (rcSupp R0)) Hk (lkHeapReachPart Hk (rcSupp R0)) :=
        fun q o hq ho => ⟨o, hSubR0.2.2.2 q o hq ho, rfl, rfl, rfl, rfl⟩
      have hunNb : LkNameNatsBound unN :=
        liveNameIn_to_natsBound hSubR0.2.1
          (liveNameIn_mono_on hLeSubR0 (heapClosed_reach Hk _) hunR hun)
      have htyNb : LkExprNatsBound (domEs[k]'(by omega)) :=
        liveExprIn_to_natsBound hSubR0.2.1
          (liveExprIn_mono_on hLeSubR0 (heapClosed_reach Hk _) htyR hty)
      refine ⟨unP, _, (by rw [show dp + 8#64 + ((2#32 : BitVec 32).setWidth 64 <<< 3) =
        dp + 8#64 + 8 + 8 by bv_omega]; fperm hmD), ?_⟩
      refine ⟨tyP, _, (by rw [show dp + 8#64 + ((3#32 : BitVec 32).setWidth 64 <<< 3) =
        dp + 8#64 + 8 + 8 + 8 by bv_omega]; fperm hmD), ?_⟩
      dsimp only [lkObjTagSpec]
      rw [ite_eq_right (by simp [hcD.2.1])]
      refine ⟨hdrD, _, by fperm hmD, ?_⟩
      have htagD0' : hdrD.tag.setWidth 32 = 0#32 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htagD]
      rw [ite_eq_right (by rw [htagD0']; decide)]
      -- Abstract `domEs[k]` over `(fids.take k).map .fvar`!
      have hsp := fc_array64_split_take (p := fvars) fvPtrs k (by omega) hfit
      have hFr1 : LkExtFramed ext (array64 fvars (fvPtrs.take k) ⋆
          (array64 (fvars + BitVec.ofNat 64 (k * 8)) (fvPtrs.drop k) ⋆
           sfLocalCtxMem lctx lh ln lp ⋆ F)) := fun q c hqc m0 hm0 => by
        apply hFr q c hqc m0; rw [hsp]; fperm hm0
      have hmk1 : (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆
          array64 fvars (fvPtrs.take k) ⋆
          (array64 (fvars + BitVec.ofNat 64 (k * 8)) (fvPtrs.drop k) ⋆
           sfLocalCtxMem lctx lh ln lp ⋆ F)) mk := by
        rw [hsp] at hmk; fperm hmk
      have hkMod : (BitVec.ofNat 64 k).toNat = k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have htkFit : 8 * (fvPtrs.take k).length < 2 ^ 64 := by
        rw [List.length_take_of_le (by omega)]; omega
      have hSubK := mkSub (R1 := rcAdd1 R0 curR) (LkHeapLeOn.refl _ Hk)
        (fun q => by dsimp only [R0]; unfold rcAdd1; split <;> omega)
      refine ⟨0, Hk, rcAdd1 R0 curR, ext, domEs[k]'(by omega), (fids.take k).map LkExpr.fvar,
        fvPtrs.take k, _, hFr1, hInvk.1, hty, hSubK,
        by rw [hkMod, List.length_map, List.length_take_of_le (by omega)], htkFit, hmk1,
        fun aty H1 m1 hsub1 hSt1 hm1 haty => ?_⟩
      have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Fall) m1 := by
        dsimp only [Fall]; rw [hsp]; fperm hm1
      have hInv1 := fc_v2_of_algLe_expr hInvk hsub1.to_on hSt1 fun ha0 =>
        ⟨haty ha0, lkExprNatsBound_abstractPure_live htyNb (haty ha0)⟩
      by_cases haty0 : aty = 0#64
      · dsimp only; rw [ite_eq_left haty0]; rw [ite_eq_left haty0] at hInv1
        exact hfail hsub1.to_on hInv1 hm1'
      · dsimp only; rw [ite_eq_right haty0]; rw [ite_eq_right haty0] at hInv1
        have hatyL := haty haty0
        have hatyNb := lkExprNatsBound_abstractPure_live htyNb hatyL
        have hinv1 : LkLiveHeapInv rt H1 m1 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hm1') hInv1.1.2.2.2.2.2.1
        obtain ⟨_, _, _, _, _, hmD1⟩ :=
          liveCtor_sep hinv1 (lkTwoZoneCtor_mono hsub1.to_lkHeapMono hcD)
        have hbiCell : bytes (dp + BitVec.ofNat 64 (8 + [idxP, fidP', unP, tyP].length * 8))
            [biU8.toU8.toNat.toUInt8] =
            cell (t := i8) (dp + 8#64 + (32#32 : BitVec 32).setWidth 64) biU8.toU8 := by
          have h40 : dp + BitVec.ofNat 64 (8 + [idxP, fidP', unP, tyP].length * 8) =
              dp + 8#64 + (32#32 : BitVec 32).setWidth 64 := by
            change dp + 40#64 = dp + 8#64 + (32#32 : BitVec 32).setWidth 64; bv_omega
          rw [h40]; unfold bytes cell; dsimp only [Ty.bytes, Ty.size, toBits, scalarToBytes]
          congr 1; congr 1; cases biU8 <;> decide
        rw [hbiCell] at hmD1
        dsimp only [lkCtorGetU8Spec]
        refine ⟨biU8.toU8, _, by fperm hmD1, ?_⟩
        have hun1 : LiveNameIn H1 unP unN := liveNameIn_mono hsub1 hun
        have hunR1 : HeapReach H1 (rcSupp (rcAdd1 (rcAdd1 R0 curR) aty)) unP :=
          fc_reach_mono_rcAdd1 (fc_reach_mono_rcAdd1
            (fc_reach_mono (hsub1.to_on.anti fun _ _ => trivial) hunR))
        refine v2HeapInv_inc hInv1 (fc_liveName_liveObj hun1) (Or.inr (Or.inr hunR1)) hm1'
          fun m2 hsub2 hInv2 hm2 => ?_
        have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R0 curR) aty) unP =
            rcAdd1 (rcAdd1 (rcAdd1 R0 unP) aty) curR := by
          funext q; unfold rcAdd1; split <;> split <;> split <;> omega
        have hBiStep := lkAlgLe_expr_mk_binder true (biE := biU8)
          (Q := fun r m3 => if r.1 = 0#64 then Q (0#64, ()) m3 else
            lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec
              lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsLeSpec
              rt lctx pool fvars false remDead k r.1 m3 Q)
          (X := fun _ _ _ _ => False)
          hFr lkPinBase_empty (lkHeapPin_empty _) (fun _ => Nat.zero_le _) (hSwap ▸ hInv2.1)
          (liveNameIn_mono hsub2 hun1) (liveExprIn_mono hsub2 hatyL)
          (liveExprIn_mono (hsub1.trans hsub2) hcur) hm2
          fun nextR H3 m3 _ hle23 _ hSt3 hm3 hres3 => by
            have hInv3 : v2HeapInv H3 (if nextR = 0#64 then R0 else rcAdd1 R0 nextR) :=
              fc_v2_of_algLe_expr
                (v2HeapInv_weaken (fun q => by
                  dsimp only [R0]; unfold rcAdd1; split <;> split <;> split <;> omega)
                  hInv2) hle23 hSt3 fun hn0 =>
                ⟨(hres3 hn0).2, ⟨hunNb, hatyNb, hcurNb⟩⟩
            have hle03 := lkHeapLeOn_reach_trans (hsub1.trans hsub2).to_on hle23
            by_cases hn0 : nextR = 0#64
            · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hInv3
              exact hQ 0#64 H3 m3 hle03 (by rw [ite_eq_left rfl]; exact hInv3)
                (fun h => absurd rfl h) (by fperm hm3)
            · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hInv3
              have hLhRk : lh ≠ 1#64 → HeapReach Hk (rcSupp R0) lh := fun hne => by
                cases hchk with
                | nil => exact absurd rfl hne
                | cons _ hc _ _ =>
                  exact TwoZoneReach.root (by
                    simp only [R0, rcSupp, bagAdd, v2BagOfOptPtr, bagSingle, ite_eq_right hc.1,
                      ite_true]; omega)
              have hch3 : LiveLctxChainMemSafe H3 lctxNodes lh := by
                cases hchk with
                | nil => exact .nil
                | cons hnot hc he hrest =>
                  exact liveLctxChainMemSafe_mono_on hle03 (heapClosed_reach Hk _)
                    (hLhRk (fun h => by rw [h] at hc; exact absurd hc.2.1 (by decide)))
                    (.cons hnot hc he hrest)
              have hNd3 : v2ObsLctxNoDup H3 lctxNodes :=
                v2ObsLctxNoDup_mono hle03 hInv3.1.1 hchk hLhRk hNdk
              have hfvs3 : ∀ i (_hi : i < k) (hil : i < fvPtrs.length) (hif : i < fids.length)
                  (hid : i < domEs.length),
                  LiveExprIn H3 (fvPtrs[i]'hil) (.fvar (fids[i]'hif)) ∧
                  v2ObsLctxFvarTy H3 lctxNodes (fids[i]'hif) (domEs[i]'hid) ∧
                  HeapReach H3 (rcSupp R0) (fvPtrs[i]'hil) := by
                intro i hi hil hif hid
                obtain ⟨hf', hty', hfr'⟩ := hfvs i (by omega) hil hif hid
                exact ⟨liveExprIn_mono_on hle03 (heapClosed_reach Hk _) hfr' hf',
                  v2ObsLctxFvarTy_mono hle03 hchk hLhRk hty',
                  fc_reach_mono hle03 hfr'⟩
              exact ih (by omega) (by omega) (by omega) hch3 hNd3 hfvs3 hInv3 (hres3 hn0).2
                ⟨hunNb, hatyNb, hcurNb⟩ (by fperm hm3)
                fun res Hf mf hleF hInvF hresF hmF =>
                  hQ res Hf mf (lkHeapLeOn_reach_trans hle03 hleF) hInvF (fun hr0 => by
                    obtain ⟨dPref, hdPL, hdPDom, hResL⟩ := hresF hr0
                    let dK : LkName × LkExpr × LkBinderInfo := (unN, domEs[k]'(by omega), biU8)
                    refine ⟨dPref ++ [dK], by simp [hdPL], fun j hj hjd => ?_, ?_⟩
                    · by_cases hjk : j < k
                      · rw [List.getElem_append_left (by omega)]
                        exact hdPDom j (by omega) hjd
                      · have hjeq : j = k := by simp [hdPL] at hj; omega
                        subst hjeq
                        rw [List.getElem_append_right (by omega)]
                        simp [hdPL, dK]
                    · unfold v2ObsMkPiLoopPure
                      have hgetK :
                          (dPref ++ [dK]).getD k (.anonymous, .sort .zero, .default) = dK := by
                        simp [List.getD_eq_getElem?_getD, hdPL]
                      rw [hgetK, fc_mkPiLoopPure_append fids dPref [dK] k _ (by omega)]
                      exact hResL) hmF
        exact (show lkExprMkBinderExtSpec 7 31#32 =
          UnivAlgLctxWpBase.lkExprMkBinderExtSpec 7 31#32 from rfl) ▸ hBiStep

public section

/-- Spec reduction discharging tightened `v2ObsLctxMkPiValSpec` directly from real compiled
`sfMsMkPiLeSpec` (`XPost := False`, `0` leaks, `0` extra hyps!). -/
theorem v2Obs_lctxMkPiVal_of_le {xs m Q X} (h : v2ObsLctxMkPiValSpec xs m Q X) :
    sfMsMkPiLeSpec xs m Q X := by
  rcases xs with ⟨rt, lctx, n, fvsPtr, body, remDead, ⟨⟩⟩
  rcases h with ⟨lh, ln, lp, H, ext, R, lctxNodes, fvPtrs, fids, domEs, bodyE, F,
    hlctx0, hnLe, hFidL, hDomL, hfit, hch, hNdL, hbody, hbodyR, hfvs, hInv, hFr, hm, hQ⟩
  let R0 := bagAdd (v2BagOfOptPtr lh) R
  dsimp only [sfMsMkPiLeSpec, sfMsMkBindingLeSpec, lkLctxMkPiExtSpec, lkLctxMkBindingExtSpec]
  have hbody0 : body ≠ 0#64 := fc_liveExpr_ne0 hbody
  rw [ite_eq_right (not_or.mpr ⟨hlctx0, hbody0⟩)]
  dsimp only [lkLctxValidateFvarsSpec]
  rw [ite_eq_right hlctx0]
  have hflLam : decide (((if remDead ≠ 0#32 then (2#32 : BitVec 32) else 0#32) &&& 1#32) ≠ 0#32) =
      false := by by_cases h : remDead ≠ 0#32 <;> simp [h]
  have hflRem : decide (((if remDead ≠ 0#32 then (2#32 : BitVec 32) else 0#32) &&& 2#32) ≠ 0#32) =
      decide (remDead ≠ 0#32) := by by_cases h : remDead ≠ 0#32 <;> simp [h]
  have hAfterOk :
      ∃ (pool : BitVec 64) (Rp : Mem 64 → Prop),
        (cell64 (lctx + 16#64) pool ⋆ Rp) m ∧
        lkExprAbstractLeSpec (rt, pool, body, n, fvsPtr, ()) m
          (fun (r0, ()) m2 =>
            if r0 = 0#64 then Q (0#64, ()) m2
            else
              lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec
                lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsLeSpec
                rt lctx pool fvsPtr false (decide (remDead ≠ 0#32)) n.toNat r0 m2 Q)
          (fun _ _ _ _ => False) := by
    refine ⟨lp, _, by unfold sfLocalCtxMem at hm; fperm hm, ?_⟩
    have hbodyNb : LkExprNatsBound bodyE := by
      have hSub := v2HeapInv_strictSub hInv
      have hLeSub : LkHeapLeOn (HeapReach H (rcSupp R0)) H (lkHeapReachPart H (rcSupp R0)) :=
        fun q o hq ho => ⟨o, hSub.2.2.2 q o hq ho, rfl, rfl, rfl, rfl⟩
      exact liveExprIn_to_natsBound hSub.2.1
        (liveExprIn_mono_on hLeSub (heapClosed_reach H _) (fc_reach_mono_bagAdd_r hbodyR) hbody)
    have hBvr : LkExprListLiveBvr H (fids.map LkExpr.fvar) (fvPtrs.take n.toNat) := by
      have go : ∀ (j : Nat) (hj : j ≤ n.toNat),
          LkExprListLiveBvr H ((fids.take j).map LkExpr.fvar) (fvPtrs.take j) := by
        intro j; induction j with
        | zero => intro _; trivial
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hjl : j < fvPtrs.length := by omega
          have hjf : j < fids.length := by omega
          obtain ⟨hfj, _, _⟩ := hfvs j (by omega) hjl hjf (by omega)
          have htkF : (fids.take (j + 1)).map LkExpr.fvar =
              (fids.take j).map LkExpr.fvar ++ [.fvar (fids[j]'hjf)] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hjf, Option.toList_some,
              List.map_append, List.map_singleton]
          have htkP : fvPtrs.take (j + 1) = fvPtrs.take j ++ [fvPtrs[j]'hjl] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hjl, Option.toList_some]
          have hcat : ∀ {xs ys : List LkExpr} {ps qs : List (BitVec 64)},
              LkExprListLiveBvr H xs ps → LkExprListLiveBvr H ys qs →
              LkExprListLiveBvr H (xs ++ ys) (ps ++ qs) := by
            intro xs; induction xs with
            | nil => intro _ ps _ h1 h2; cases ps; exact h2; cases h1
            | cons _ _ ihx =>
              intro _ ps _ h1 h2; cases ps with
              | nil => cases h1
              | cons _ _ => exact ⟨h1.1, ihx h1.2 h2⟩
          rw [htkF, htkP]; exact hcat hprev ⟨hfj, trivial⟩
      have hTk : (fids.take n.toNat).map LkExpr.fvar = fids.map LkExpr.fvar := by
        rw [← hFidL, List.take_length]
      exact hTk ▸ go n.toNat (Nat.le_refl _)
    have hsp := fc_array64_split_take (p := fvsPtr) fvPtrs n.toNat hnLe hfit
    have hFr1 : LkExtFramed ext (array64 fvsPtr (fvPtrs.take n.toNat) ⋆
        (array64 (fvsPtr + BitVec.ofNat 64 (n.toNat * 8)) (fvPtrs.drop n.toNat) ⋆
         sfLocalCtxMem lctx lh ln lp ⋆ F)) := fun q c hqc m0 hm0 => by
      apply hFr q c hqc m0; rw [hsp]; fperm hm0
    have hm1 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        array64 fvsPtr (fvPtrs.take n.toNat) ⋆
        (array64 (fvsPtr + BitVec.ofNat 64 (n.toNat * 8)) (fvPtrs.drop n.toNat) ⋆
         sfLocalCtxMem lctx lh ln lp ⋆ F)) m := by rw [hsp] at hm; fperm hm
    have htkFit : 8 * (fvPtrs.take n.toNat).length < 2 ^ 64 := by
      rw [List.length_take_of_le hnLe]; omega
    refine ⟨0, H, R0, ext, bodyE, fids.map LkExpr.fvar, fvPtrs.take n.toNat, _,
      hFr1, hInv.1, hbody, hBvr, by simp [hFidL], htkFit, hm1,
      fun r0 H1 m2 hsub1 hSt1 hm2 hr0 => ?_⟩
    have hm2' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        sfLocalCtxMem lctx lh ln lp ⋆ array64 fvsPtr fvPtrs ⋆ F) m2 := by
      rw [hsp]; fperm hm2
    have hInv1 := fc_v2_of_algLe_expr hInv hsub1.to_on hSt1 fun hr0' =>
      ⟨hr0 hr0', lkExprNatsBound_abstractPure_live hbodyNb (hr0 hr0')⟩
    by_cases hr00 : r0 = 0#64
    · dsimp only; rw [ite_eq_left hr00]; rw [ite_eq_left hr00] at hInv1
      exact hQ 0#64 H1 m2 hsub1.to_on (by rw [ite_eq_left rfl]; exact hInv1)
        (fun h => absurd rfl h) hm2'
    · dsimp only; rw [ite_eq_right hr00]; rw [ite_eq_right hr00] at hInv1
      have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp R0) lh := fun hne => by
        cases hch with
        | nil => exact absurd rfl hne
        | cons _ hc _ _ =>
          exact TwoZoneReach.root (by
            simp only [R0, rcSupp, bagAdd, v2BagOfOptPtr, bagSingle, ite_eq_right hc.1, ite_true]
            omega)
      have hch1 : LiveLctxChainMemSafe H1 lctxNodes lh :=
        liveLctxChainMemSafe_mono_on hsub1.to_on (fun _ _ _ _ => trivial) trivial hch
      have hNd1 : v2ObsLctxNoDup H1 lctxNodes :=
        v2ObsLctxNoDup_mono (hsub1.to_on.anti fun _ _ => trivial) hInv1.1.1 hch hLhR0 hNdL
      have hfvs1 : ∀ i (_hi : i < n.toNat) (hil : i < fvPtrs.length) (hif : i < fids.length)
          (hid : i < domEs.length),
          LiveExprIn H1 (fvPtrs[i]'hil) (.fvar (fids[i]'hif)) ∧
          v2ObsLctxFvarTy H1 lctxNodes (fids[i]'hif) (domEs[i]'hid) ∧
          HeapReach H1 (rcSupp R0) (fvPtrs[i]'hil) := by
        intro i hi hil hif hid
        obtain ⟨hfi, hty, hfr⟩ := hfvs i hi hil hif hid
        exact ⟨liveExprIn_mono hsub1 hfi,
          v2ObsLctxFvarTy_mono (hsub1.to_on.anti fun _ _ => trivial) hch hLhR0 hty,
          fc_reach_mono (hsub1.to_on.anti fun _ _ => trivial) (fc_reach_mono_bagAdd_r hfr)⟩
      exact fc_mkPiLoop_val hlctx0 hfit hFr n.toNat hnLe (by omega) (by omega) hch1 hNd1 hfvs1
        hInv1 (hr0 hr00) (lkExprNatsBound_abstractPure_live hbodyNb (hr0 hr00)) hm2'
        fun res H' m' hle1' hInv' hres' hm' =>
          hQ res H' m' (lkHeapLeOn_reach_trans hsub1.to_on hle1') hInv' (fun hne => by
            obtain ⟨decls, hdl, hdDom, hResL⟩ := hres' hne
            exact ⟨decls, hdl, hdDom, by
              unfold v2ObsMkPiReal; rw [hFidL]; exact hResL⟩) hm'
  by_cases hn0 : n = 0#64
  · rw [ite_eq_left hn0, ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32), hflLam, hflRem]
    exact hAfterOk
  · rw [ite_eq_right hn0]
    by_cases hfv0 : fvsPtr = 0#64
    · rw [ite_eq_left hfv0, ite_eq_left (rfl : (0#32 : BitVec 32) = 0#32)]
      exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
        (fun h => absurd rfl h) hm
    · rw [ite_eq_right hfv0]
      have hsp := fc_array64_split_take (p := fvsPtr) fvPtrs n.toNat hnLe hfit
      refine ⟨fvPtrs.take n.toNat,
        LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆
        array64 (fvsPtr + BitVec.ofNat 64 (n.toNat * 8)) (fvPtrs.drop n.toNat) ⋆ F,
        List.length_take_of_le hnLe,
        by rw [List.length_take_of_le hnLe]; omega, by rw [hsp] at hm; fperm hm, ?_⟩
      refine fc_validateFvars_v2 hlctx0 hch hInv (by fperm hm) (fvPtrs.take n.toNat)
        (fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
          rw [List.length_take_of_le hnLe] at hi; rw [List.getElem_take]
          obtain ⟨h1, _, h3⟩ := hfvs i hi (by omega) (by omega) (by omega)
          exact ⟨_, h1, h3⟩) (fun ok hok => by
        rcases hok with rfl | rfl
        · rw [ite_eq_left rfl]
          exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
            (fun h => absurd rfl h) hm
        · rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32), hflLam, hflRem]
          exact hAfterOk)

/-- Discharges real compiled `lk_lctx_mk_pi` (`v2ObsLctxMkPiValSpec`) directly inside
`sfCanonΓL1 lkSfRtLiveMod ro` from `sfMpzBoundLeCompiledEnv` (`0` extra hyps!). -/
theorem sfCanonΓL1_has_v2Obs_lctxMkPiVal (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec := by
  intro xs m Q X hs
  have h1 : sfMpzBoundLeCompiledEnv sfBotCodeSpec "lk_lctx_mk_pi"
      [i64, i64, i64, i64, i64, i32] [i64] xs m Q (fun _ _ _ _ => False) :=
    sfMpzBoundLe_lift_extra (nm := "lk_lctx_mk_pi")
      (as := [i64, i64, i64, i64, i64, i32]) (bs := [i64]) (S := sfMsMkPiLeSpec)
      (by dsimp only [sfMpzBoundLeExtraSpecs]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      xs m Q _ (v2Obs_lctxMkPiVal_of_le hs)
  have hSig : (sfTcReachL1Fns.map Fn.sig).contains
      ("lk_lctx_mk_pi", [i64, i64, i64, i64, i64, i32], [i64]) = true := by t_kernel_rfl
  obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hSig)
  cases f with
  | mk fn fa fr fb =>
    dsimp only [Fn.sig] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    have hL1 := sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro
      (fun _ _ _ _ _ _ _ _ _ h => h.elim) hf (X := X) h1
    exact hL1

end

#assert_std3 v2Obs_hasOccVal_of_posHelper
#assert_std3 sfCanonΓL1_has_v2Obs_inferImplicit
#assert_std3 v2Obs_lctxMkCdeclVal_of_ext
#assert_std3 sfCanonΓL1_has_v2Obs_lctxMkCdeclVal
#assert_std3 v2Obs_mkLocalForVal_wp
#assert_std3 v2Obs_lctxMkPiVal_of_le
#assert_std3 sfCanonΓL1_has_v2Obs_lctxMkPiVal

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedLctx
