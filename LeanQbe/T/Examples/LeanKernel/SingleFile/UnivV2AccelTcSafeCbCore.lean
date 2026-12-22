/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCoreVm
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpDecOom
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Accelerator Callback Core Bridges (`SingleFile/UnivV2AccelTcSafeCbCore`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) core heap-integrity and executor
bridges for V2 native acceleration:

1. **`SfV2NewMpzOnly` Heap-Integrity Preservation:**
   - Reflexivity, monotone transitivity, fresh-MPZ insertion, and exact preservation of
     `LiveExprIn`, `M`-mdata bounds (`lkMDataDepth e ≤ M ∧ LkExprEmptyMData e`),
     `LkHeapMpzBoundLe`, and `LkHeapMpzBoundWfOnReach`!
2. **Exact-`H` Raw Free & Reachability-Preserving Nat/Dec Bridges:**
   - `lkDecodeMheapFree_raw_keepH` (`st' = (H, AllocMap.erase raw p)`).
   - `lkDecodeInv_nat_from_u64_reachMpz` & `lkDecodeInv_nat_from_sized_bytes_reachMpz`.
   - `lkDecodeInv_dec_fresh_mpz_eqH` (dropping a scalar or fresh 0-child MPZ via
     `lkDecExtUncondSpec` restores `H` identically!).
3. **Extended CoreVM Spec & Canonical L1 Lifts (`lkSfCoreVmExecCbExtSpec`,
   `sfCanonΓL1_has_dec_ext_uncond`, `sfCanonΓL1_has_corevm_exec_cb_ext`):**
   - Packages the `lk_dec` and `lk_sf_corevm_exec_cb` Layer-1 lifts feeding
     `UnivV2AccelTcSafeCbCoreVm`'s unconditional CoreVM discharge (`sfV2JitExecSafe_corevm`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbCore

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.NatBytesCore
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsMpzBridge
open Runtime.ProofsTwoZoneExt Runtime.Cert
open Core.Spec Core.Expr Core.Abstract Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel Accel.CoreVM Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.Dispatch
open Accel.Hook.Spec Accel.Hook.Cert Accel.Hook.ProofGateSpec
open Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert
open Decode Kernel Wp Wp2 FullWpCanon FullWpEmbed FullWpBadHdr FullWpL1Env FullWpL1Check
open UnivArenaDriverWpBase
  (sfCanonΓL1_embeds_decodeBridge sfL1_has_of_sub_d2
   c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivModeVTotalSafeBase UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeCb
open UnivModeVTotalSafeCoreVm
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcWhnfDeepWpBase (rcSupp LkHeapNoDanglingH LkRcInv lkInDeg)
open UnivTcWhnfDeepWpDecOom
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open UnivV2AccelTcSafeBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeCbCore leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem cbCore_liveExprIn_root_ctor {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : ∃ o objs sc, H p = some o ∧ o.pay = .ctor objs sc := by
  have hc : ∀ tag os sc, LkTwoZoneCtor H LkPersistMap.empty p tag os sc →
      ∃ o objs sc', H p = some o ∧ o.pay = .ctor objs sc' := by
    intro tag os sc ⟨_, _, h1⟩
    rcases h1 with ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩
    · exact ⟨o, os, sc, ho, hp⟩
    · cases hpe
  cases e with
  | bvar _ => rcases he with ⟨_, h1, _⟩; exact hc _ _ _ h1
  | fvar _ => rcases he with ⟨_, h1, _⟩; exact hc _ _ _ h1
  | mvar _ => rcases he with ⟨_, h1, _⟩; exact hc _ _ _ h1
  | sort _ => rcases he with ⟨_, h1, _⟩; exact hc _ _ _ h1
  | const _ _ => rcases he with ⟨_, _, h1, _⟩; exact hc _ _ _ h1
  | app _ _ => rcases he with ⟨_, _, h1, _⟩; exact hc _ _ _ h1
  | lam _ _ _ _ => rcases he with ⟨_, _, _, h1, _⟩; exact hc _ _ _ h1
  | forallE _ _ _ _ => rcases he with ⟨_, _, _, h1, _⟩; exact hc _ _ _ h1
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, h1, _⟩; exact hc _ _ _ h1
  | lit _ => rcases he with ⟨_, h1, _⟩; exact hc _ _ _ h1
  | mdata _ _ => rcases he with ⟨_, _, h1, _⟩; exact hc _ _ _ h1
  | proj _ _ _ => rcases he with ⟨_, _, _, h1, _⟩; exact hc _ _ _ h1

private theorem cbCore_edge_in_newMpz {H H' : LkHeapMap} {q r : BitVec 64}
    (hnm : SfV2NewMpzOnly H H') (he : TwoZoneEdge H' LkPersistMap.empty q r) :
    ∃ o0, H q = some o0 ∧ r ∈ o0.pay.children ∧ TwoZoneEdge H LkPersistMap.empty q r := by
  rcases he with ⟨tag, objs, sc, ⟨hq0, hqsc, ⟨o, hq, htag, hoth, hpay⟩ | ⟨_, hpe, _⟩⟩, hr⟩ |
    ⟨elems, ⟨hq0, hqsc, ⟨o, ac, hq, htag, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hr⟩
  · rcases hnm q o hq with ⟨o0, hq0', ht0, _, hot0, hp0⟩ | ⟨_, _, _, _, _, _, hmpz, _⟩
    · refine ⟨o0, hq0', by rw [← hp0, hpay]; exact hr, Or.inl ⟨tag, objs, sc,
        ⟨hq0, hqsc, Or.inl ⟨o0, hq0', by rw [← ht0]; exact htag, by rw [← hot0]; exact hoth,
          hp0.symm.trans hpay⟩⟩, hr⟩⟩
    · rw [hpay] at hmpz; cases hmpz
  · cases hpe
  · rcases hnm q o hq with ⟨o0, hq0', ht0, _, _, hp0⟩ | ⟨_, _, _, _, _, _, hmpz, _⟩
    · refine ⟨o0, hq0', by rw [← hp0, hpay]; exact hr, Or.inr ⟨elems,
        ⟨hq0, hqsc, Or.inl ⟨o0, ac, hq0', by rw [← ht0]; exact htag, hp0.symm.trans hpay⟩⟩, hr⟩⟩
    · rw [hpay] at hmpz; cases hmpz
  · cases hpe

private theorem cbCore_ushr3_toNat (x : BitVec 64) : (x >>> 3#64).toNat = x.toNat / 8 := by
  change (x >>> 3).toNat = x.toNat / 8
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem cbCore_shl3_eq {x : BitVec 64} (_hx : x.toNat * 8 < 2 ^ 64) :
    (x <<< 3#64) = BitVec.ofNat 64 (x.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  change (x <<< 3).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]

private theorem cbCore_sublist_filter (p : Fn → Bool) {l1 l2 : List Fn}
    (h : l2.filter p = l1) : List.Sublist l1 l2 :=
  h ▸ List.filter_sublist

private theorem cbCore_rtCoreEnv_sub {c wp dec : List Fn}
    (hC : List.Sublist c lkCoreFullMod.fns) (hW : List.Sublist wp lkWpHookMod.fns)
    (hD : List.Sublist dec lkSfDecodeLayer1_fns) :
    List.Sublist (c ++ wp ++ dec) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have h1 := ((hC.append (List.nil_sublist Env.Decl.lkDecl_fns)).append
    (List.nil_sublist lkSfEnvLocalCore_fns)).append (List.nil_sublist lkSfEnvLocalRt_fns)
  have h2 := ((((h1.append (List.nil_sublist Env.Std3CleanCacheC0.lkStd3CleanCache_fns)).append
    (List.nil_sublist Env.WhnfCore.lkWhnfCore_fns)).append
    (List.nil_sublist Env.C0pp1Prelude.lkC0pp1Util_fns)).append
    (List.nil_sublist Runtime.RbMap.lkRbMap_fns)).append (List.nil_sublist lkSfBufferCore_fns)
  have h3 := ((((h2.append (List.nil_sublist Core.ExprMap.lkExprMap_fns)).append
    (List.nil_sublist TypeChecker.LocalCtx.lkLocalCtx_fns)).append
    (List.nil_sublist Env.Quot.lkQuot_fns)).append hW).append hD
  simpa only [List.append_nil, List.nil_append, List.append_assoc] using h3

private theorem cbCore_mpzBridge_sub_core : List.Sublist lkMpzBridgeMod.fns lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, Core.ExprEq.lkExprEqMod, Core.Expr.lkExprMod,
    Core.Level.lkLevelMod, Core.Name.lkNameMod]
  exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)

private theorem cbCore_dbFns_len : lkDecodeBridgeExtraFns.length = 141 := by t_kernel_rfl
private theorem cbCore_dbSpecs_len : lkDecodeBridgeExtraSpecs.length = 141 := by t_kernel_rfl

private theorem cbCore_has_db_extra (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (k : Nat) (hk0 : k < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[k]'(cbCore_dbFns_len.symm ▸ hk0) = f)
    (hlive : sfIsLiveName f.name = true) {S : Spec f.as f.rs}
    (hspec : lkDecodeBridgeExtraSpecs[k]'(cbCore_dbSpecs_len.symm ▸ hk0) =
      ⟨f.name, f.as, f.rs, S, false⟩) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X hs =>
  sfCanonΓL1_embeds_decodeBridge ro hnd f
    (List.mem_append_right _ (hf ▸ List.getElem_mem (cbCore_dbFns_len.symm ▸ hk0))) hlive
    xs m Q X X
    (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
      (List.mem_append_right _ (hspec ▸ List.getElem_mem (cbCore_dbSpecs_len.symm ▸ hk0)))
      rfl xs m Q X hs)

private theorem cbCore_has_wpHook_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn) (S : Spec f.as f.rs)
    (hf : f ∈ lkWpHookMod.fns) (hl : sfIsLiveName f.name = true) (hX : S.XFree)
    (hs : (⟨f.name, f.as, f.rs, S, true⟩ : SpecEntry) ∈ coreVmSpecs) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X h =>
  sfCanonΓL1_embeds_wpHook ro hnd f hf hl xs m Q X X
    (Env.Sat.has lkWpHookFullEnv_sat
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hs)))) hX xs m Q X h)

private theorem cbCore_has_wpHook_codec (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn) (S : Spec f.as f.rs)
    (hf : f ∈ lkWpHookMod.fns) (hl : sfIsLiveName f.name = true)
    (hs : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkHookCodecSpecs) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X h =>
  sfCanonΓL1_embeds_wpHook ro hnd f hf hl xs m Q X X
    (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_left _ hs))))) rfl xs m Q X h)

public section

/-! ## 1. `SfV2NewMpzOnly` Heap-Integrity Preservation -/

theorem sfV2NewMpzOnly_refl (H : LkHeapMap) : SfV2NewMpzOnly H H :=
  fun _ o ho => Or.inl ⟨o, ho, rfl, rfl, rfl, rfl⟩

theorem sfV2NewMpzOnly_trans_sub {H1 H2 H3 : LkHeapMap}
    (h12 : SfV2NewMpzOnly H1 H2) (h23 : SfV2NewMpzOnly H2 H3)
    (hdom : ∀ p, H2 p = none → H1 p = none) : SfV2NewMpzOnly H1 H3 := by
  intro p o ho3
  rcases h23 p o ho3 with ⟨o2, ho2, ht, hcs, hot, hpay⟩ | ⟨hnone2, a, s, d, ls, lc, hpay, hlt⟩
  · rcases h12 p o2 ho2 with ⟨o1, ho1, ht1, hcs1, hot1, hpay1⟩ |
      ⟨hnone1, a, s, d, ls, lc, hp1, hlt⟩
    · exact Or.inl ⟨o1, ho1, ht.trans ht1, hcs.trans hcs1, hot.trans hot1, hpay.trans hpay1⟩
    · exact Or.inr ⟨hnone1, a, s, d, ls, lc, hpay.trans hp1, hlt⟩
  · exact Or.inr ⟨hdom p hnone2, a, s, d, ls, lc, hpay, hlt⟩

theorem sfV2NewMpzOnly_insert_mpz {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {a s : BitVec 32} {d : BitVec 64} {ls : List (BitVec 64)} {lc : Nat}
    (hnone : H p = none) (hpay : eo.pay = .mpz a s d ls lc) (hlt : ls.length < lkMaxMpzLimbs) :
    SfV2NewMpzOnly H (H.insert p eo) := by
  intro q o ho
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
    exact Or.inr ⟨hnone, a, s, d, ls, lc, hpay, hlt⟩
  · simp only [LkHeapMap.insert, ite_eq_right hqp] at ho
    exact Or.inl ⟨o, ho, rfl, rfl, rfl, rfl⟩

theorem sfV2NewMpzOnly_preserves_liveExpr {H H' : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (hwf' : LkHeapWf H') (hnd : LkHeapNoDanglingH H) (hnm : SfV2NewMpzOnly H H')
    (he : LiveExprIn H' p e) : LiveExprIn H p e := by
  let S : BitVec 64 → Prop := fun q => LkDecodeLiveAt H q
  have hLe : LkHeapLeOn S H' H := by
    intro q o hSq hqo
    have ⟨hq0, hqsc⟩ := hwf' q o hqo
    rcases hSq with rfl | hsc | ⟨o0, hq0'⟩
    · exact absurd rfl hq0
    · rw [hqsc] at hsc; cases hsc
    · rcases hnm q o hqo with ⟨o1, hq1, ht, hcs, hot, hpay⟩ | ⟨hnone, _⟩
      · exact ⟨o1, hq1, hpay.symm, ht.symm, hot.symm, hcs.symm⟩
      · rw [hq0'] at hnone; cases hnone
  have hCl : HeapClosed H' S := by
    intro q r _ hedge
    obtain ⟨o0, hq0, hrIn, _⟩ := cbCore_edge_in_newMpz hnm hedge
    exact hnd q o0 hq0 r hrIn
  obtain ⟨o, objs, sc, hHp, hpay⟩ := cbCore_liveExprIn_root_ctor he
  have hSp : S p := by
    rcases hnm p o hHp with ⟨o0, ho0, _, _, _, _⟩ | ⟨_, _, _, _, _, _, hmpz, _⟩
    · exact Or.inr (Or.inr ⟨o0, ho0⟩)
    · rw [hpay] at hmpz; cases hmpz
  exact liveExprIn_mono_on hLe hCl hSp he

theorem sfV2NewMpzOnly_preserves_mdata {M : Nat} {H H' : LkHeapMap}
    (hwf' : LkHeapWf H') (hnd : LkHeapNoDanglingH H) (hnm : SfV2NewMpzOnly H H')
    (hM : ∀ p e0, LiveExprIn H p e0 → lkMDataDepth e0 ≤ M ∧ LkExprEmptyMData e0) :
    ∀ p e0, LiveExprIn H' p e0 → lkMDataDepth e0 ≤ M ∧ LkExprEmptyMData e0 :=
  fun p e0 he => hM p e0 (sfV2NewMpzOnly_preserves_liveExpr hwf' hnd hnm he)

theorem sfV2NewMpzOnly_preserves_mpzBoundLe {H H' : LkHeapMap}
    (hnm : SfV2NewMpzOnly H H') (hb : LkHeapMpzBoundLe H) : LkHeapMpzBoundLe H' := by
  intro p o a s d ls lc ho hpay
  rcases hnm p o ho with ⟨o0, ho0, _, _, _, hp0⟩ | ⟨_, a1, s1, d1, ls1, lc1, hp1, hlt⟩
  · exact hb p o0 a s d ls lc ho0 (hp0.symm.trans hpay)
  · rw [hpay] at hp1; injection hp1 with _ _ _ hls _; subst hls; omega

theorem sfV2NewMpzOnly_preserves_mpzBoundWfOnReach {H H' : LkHeapMap}
    {R R' : BitVec 64 → Nat}
    (hnm : SfV2NewMpzOnly H H') (hb : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hRoots : ∀ q, rcSupp R' q → HeapReach H (rcSupp R) q ∨ H q = none) :
    LkHeapMpzBoundWfOnReach H' (rcSupp R') := by
  refine ⟨sfV2NewMpzOnly_preserves_mpzBoundLe hnm hb.1, ?_⟩
  have hReach : ∀ p, HeapReach H' (rcSupp R') p → HeapReach H (rcSupp R) p ∨ H p = none := by
    intro p hr
    induction hr with
    | root hq => exact hRoots _ hq
    | step _ hedge ih =>
      obtain ⟨o0, hq0, _, hedgeH⟩ := cbCore_edge_in_newMpz hnm hedge
      rcases ih with hRq | hnone
      · exact Or.inl (TwoZoneReach.step hRq hedgeH)
      · rw [hq0] at hnone; cases hnone
  intro p o a s d ls lc hr ho hpay
  rcases hnm p o ho with ⟨o0, ho0, _, _, _, hp0⟩ | ⟨_, a1, s1, d1, ls1, lc1, hp1, hlt⟩
  · rcases hReach p hr with hRp | hnone
    · exact hb.2 p o0 a s d ls lc hRp ho0 (hp0.symm.trans hpay)
    · rw [ho0] at hnone; cases hnone
  · rw [hpay] at hp1; injection hp1 with _ _ _ hls _; subst hls; exact hlt

/-! ## 2. Exact-`H` Raw Free & Reachability-Preserving Nat/Dec Bridges -/

/-- Raw `c0_mheap_free` on `lkDecodeModel.inv rt (H, raw) roots` preserving `H` IDENTICALLY
(`st' = (H, AllocMap.erase raw p)`), so `LkDecodePreservesReach` and `SfV2NewMpzOnly` are `refl`! -/
theorem lkDecodeMheapFree_raw_keepH {rt p : BitVec 64} {cap : Nat} {H : LkHeapMap} {raw : RawMap}
    {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop}
    (hpL : lkDecodeModel.rawLive (H, raw) p cap cap)
    (hm : (lkDecodeModel.inv rt (H, raw) roots ⋆ region p cap ⋆ F) m)
    (hK : ∀ m', (lkDecodeModel.inv rt (H, AllocMap.erase raw p) roots ⋆ F) m' → K m') :
    lkCps c0MheapFreeSpec (rt, p, ()) (fun () mA => K mA) m := by
  obtain ⟨hrawp, hp_ne, _, _, _⟩ := hpL
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt (H, raw) roots ⋆ (region p cap ⋆ F)) m)
  have hlive_p : w.live p = some cap := w.rawInLive p cap hrawp
  have ⟨hp_H, _, hp_neDS, hp_notMpz⟩ := w.rawDisj p cap hrawp
  have hp_notA : p ∉ w.addrs := fun h => by
    obtain ⟨o, ho⟩ := (w.domH p).mpr h; rw [hp_H] at ho; cases ho
  dsimp only [lkCps, c0MheapFreeSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F, ?_⟩
  rw [ite_eq_right hp_ne]
  refine ⟨cap, hlive_p, by
    have hcomb : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
        (region p cap ⋆ F)) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    framecalc using hcomb, fun regs' m' _ hm' => ?_⟩
  let raw' : RawMap := AllocMap.erase raw p
  let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw' 0 AllocMap.empty :=
    { w with
      regs := regs', live := AllocMap.erase w.live p,
      capPos := fun hp =>
        have ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, by rw [AllocMap.erase_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
      rawInLive := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc; exact w.rawDisj q c hqc,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q o hqo => by
        have hwf := w.objWf q o hqo
        have hqp : q ≠ p := fun heq => by
          rcases hqo with h1 | h2
          · dsimp only at hp_H; rw [heq, hp_H] at h1; cases h1
          · simp [LkHeapMap.empty] at h2
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
          by rw [AllocMap.erase_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
        have hd_ne : d ≠ p := fun heq => hp_notMpz q o l hqo (heq ▸ hdl)
        have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
        exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp
          refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, fun h => False.elim ?_⟩
          rcases h with h1 | h2 | ⟨hp, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨r, o, lc, hro, hmb⟩
          · exact hp_notA h1
          · cases h2
          · exact hp_neDS hp h3
          · dsimp only [raw'] at h4; simp [AllocMap.erase] at h4
          · simp [AllocMap.empty] at h5
          · exact hp_notMpz r o lc hro hmb
        · simp only [raw', AllocMap.erase_ne _ hqp, w.liveDom q] }
  have hmOut : (w'.mem ⋆ F) m' := by dsimp only [LkDecodeZoneData.mem, w']; framecalc using hm'
  exact hK m' (sep_mono (fun _ hx => ⟨w', hrl, hnd, hrc, hx⟩) hmOut)

/-- Reachability + `SfV2NewMpzOnly` contract for `lk_nat_from_u64` exposing exact `H' = H` (scalar)
or `H' = H.insert p eo` (fresh 1-limb MPZ with `eo.pay.children = []`, `rc = 1#32`, `H p = none`).
-/
theorem lkDecodeInv_nat_from_u64_reachMpz {rt n : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (lkDecodeModel.inv rt (H, raw) roots ⋆ F) m)
    (hOom : ∀ m', (lkDecodeModel.inv rt (H, raw) roots ⋆ F) m' → Q (0#64, ()) m')
    (hOk : ∀ (res : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
      res ≠ 0#64 → (H ⊆_heap H') → SfV2NewMpzOnly H H' →
      ((H' = H ∧ isTaggedScalar res = true) ∨
       ∃ eo a s d ls lc, H res = none ∧ H' = H.insert res eo ∧
         eo.hdr.rc = 1#32 ∧ eo.pay = .mpz a s d ls lc ∧ ls.length = 1) →
      lkDecodeModel.den (H', raw) res (.nat n.toNat) →
      (lkDecodeModel.inv rt (H', raw) (bagAdd (bagSingle res) roots) ⋆ F) m' → Q (res, ()) m') :
    lkNatFromU64Spec (rt, n, ()) m Q X := by
  dsimp only [lkNatFromU64Spec]
  by_cases hsm : n.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm]
    have hbox : lkBox n ≠ 0#64 := lkBox_ne_zero n
    have hsc : isTaggedScalar (lkBox n) = true := lkBox_isTaggedScalar n
    obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
    have hinv' : (lkDecodeModel.inv rt (H, raw) (bagAdd (bagSingle (lkBox n)) roots) ⋆ F) m := by
      refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, fun q hq => ?_, hnd, fun q eo heo => ?_, hwmem⟩, hR⟩
      · dsimp only [bagAdd, bagSingle] at hq
        by_cases hqeq : q = lkBox n
        · subst q; exact Or.inr (Or.inl hsc)
        · rw [ite_eq_right hqeq, Nat.zero_add] at hq; exact hrl q hq
      · have hwq := w.objWf q eo (Or.inl heo)
        have hne : q ≠ lkBox n := fun heq => by subst q; rw [hsc] at hwq; cases hwq.2.1
        have hb : bagAdd (bagSingle (lkBox n)) roots q = roots q := by
          simp [bagAdd, bagSingle, hne]
        rw [hb]; exact hrc q eo heo
    exact hOk (lkBox n) H m hbox (LkHeapLeOn.refl _ H) (sfV2NewMpzOnly_refl H) (Or.inl ⟨rfl, hsc⟩)
      ⟨hbox, Or.inl (Or.inl ⟨hsm, by simp [lkBox]⟩)⟩ hinv'
  · rw [ite_eq_right hsm]
    obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F,
      by have hc : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at hc; framecalc using hc,
      fun res m' hout => ?_⟩
    dsimp only [LkNatOut] at hout
    rcases hout with ⟨rfl, regs', _, hm'⟩ |
      ⟨regs', lp, lcap, zcap, _, hp_ne, hp_sc, hp_al, hlp_ne, hlp_p, hlp_al,
       hlcapLe, hzcap24, hlp_none, hp_none, hm'⟩
    · let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
        { w with regs := regs' }
      have hmw' : (w'.mem ⋆ F) m' := by dsimp only [LkDecodeZoneData.mem, w']; framecalc using hm'
      exact hOom m' (sep_mono (fun _ hx => ⟨w', hrl, hnd, hrc, hx⟩) hmw')
    · let eo : LkHeapObj :=
        { hdr := lkMkMpzHdr, cap := zcap, pay := .mpz 1#32 1#32 lp [n] lcap }
      have hHnone : H res = none := by
        cases h0 : H res with
        | none => rfl
        | some o0 =>
          have := (w.objWf res o0 (Or.inl h0)).2.2.2.2.1
          rw [hp_none] at this; cases this
      have hmh_live : ∃ F', (MultiHeapInv rt regs'
          (AllocMap.insert (AllocMap.insert w.live lp lcap) res zcap) ⋆ F') m' :=
        ⟨_, by framecalc using hm'⟩
      have hlcap_lt : lcap < 2 ^ 64 := by
        obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
        exact multiHeapInv_live_lt_pow64 hmh
          (by rw [AllocMap.insert_ne _ hlp_p]; exact AllocMap.insert_self _ _ _)
      have hzcap_lt : zcap < 2 ^ 64 := by
        obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
        exact multiHeapInv_live_lt_pow64 hmh (AllocMap.insert_self _ _ _)
      have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
        dsimp only [eo, LkObjPayload.Wf, lkMkMpzHdr, lkTagMpz]
        refine ⟨by decide, hzcap24, by omega, fun h => absurd h hlp_ne, fun _ => ?_⟩
        refine ⟨by simp, by simp, hlcapLe, by omega⟩
      have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q := fun q hq => by
        rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
      have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
        rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
      have hres := lkDecodeInv_insert_fresh (consumed := []) (eo := eo)
        (liveMpz' := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat)
        w hrl0 hnd hrc0 hp_ne hp_sc hp_al rfl heo_wf (fun _ _ h => by cases h)
        (fun ma ms md ls lc h => by
          dsimp only [eo] at h; injection h with h1 h2 h3 h4 h5; subst h1; subst h2; subst h4
          refine ⟨by simp, by decide, fun _ => ⟨by simp, by simp⟩⟩)
        hp_none (fun _ _ _ => rfl) (fun _ hc => by simp [eo, LkObjPayload.children] at hc)
        (Or.inr ⟨lp, lcap, by simp [eo, LkObjPayload.mpzBuf?, hlp_ne], hlp_ne, hlp_p,
          hlp_none, rfl⟩)
        (by
          have hm3' : (MultiHeapInv rt regs' ((w.live.insert lp lcap).insert res zcap) ⋆
            lkRtMetaMem rt { w.rm with
              liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat
              liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat } ⋆
            lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ eo.atPtr res ⋆
            lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F) m' := by
            dsimp only [eo]; framecalc using hm'
          exact hm3')
      have hltMax : ([n] : List (BitVec 64)).length < lkMaxMpzLimbs := by
        simp [lkMaxMpzLimbs]
      have hnNe0 : n ≠ 0#64 := fun h0 => by
        subst h0; unfold lkMaxSmallNat at hsm; simp at hsm
      exact hOk res (H.insert res eo) m' hp_ne hres.2.1
        (sfV2NewMpzOnly_insert_mpz hHnone rfl hltMax)
        (Or.inr ⟨eo, 1#32, 1#32, lp, [n], lcap, hHnone, rfl, rfl, rfl, rfl⟩)
        ⟨hp_ne, Or.inl (Or.inr ⟨by omega, eo, 1#32, 1#32, lp, [n], lcap,
          lkHeapMap_insert_self _ _ _, by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide, rfl,
          hlp_ne, by simp, by simp, by simpa using hnNe0,
          by simp [limbsVal]⟩)⟩
        (by
          have h22 := hres.2.2
          change (lkDecodeModel.inv rt (H.insert res eo, raw)
            (bagAdd (bagSingle res) roots) ⋆ F) m' at h22
          exact h22)

/-- Reachability + `SfV2NewMpzOnly` contract for `lk_sf_nat_from_sized_bytes` (`len < 2^28`). -/
theorem lkDecodeInv_nat_from_sized_bytes_reachMpz {rt buf len : BitVec 64} {bs : List UInt8}
    {H : LkHeapMap} {raw : RawMap} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hlt : len.toNat < 268435456) (hbsLen : bs.length = len.toNat)
    (hm : (lkDecodeModel.inv rt (H, raw) roots ⋆ bytes buf bs ⋆ F) m)
    (hOom : ∀ m', (lkDecodeModel.inv rt (H, raw) roots ⋆ bytes buf bs ⋆ F) m' → Q (0#64, ()) m')
    (hOk : ∀ (p : BitVec 64) (H' : LkHeapMap) (n : Nat) (m' : Mem 64),
      p ≠ 0#64 → (H ⊆_heap H') → SfV2NewMpzOnly H H' →
      lkDecodeModel.den (H', raw) p (.nat n) →
      (lkDecodeModel.inv rt (H', raw) (bagAdd (bagSingle p) roots) ⋆ bytes buf bs ⋆ F) m' →
      Q (p, ()) m') :
    lkSfNatFromSizedBytesRealSpec (rt, buf, len, ()) m Q X := by
  dsimp only [lkSfNatFromSizedBytesRealSpec, lkSfNatFromSizedBytesSpec]
  have hgeF : ¬ (268435456#64 : BitVec 64).ule len = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [show (268435456#64 : BitVec 64).toNat = 268435456 from rfl]; omega
  rw [ite_eq_right (not_or.mpr ⟨hrt0, hgeF⟩)]
  refine ⟨bs, lkDecodeModel.inv rt (H, raw) roots ⋆ F, hbsLen, by fperm hm, ?_⟩
  by_cases h7 : len.ule 7#64 = true
  · rw [ite_eq_left h7]
    have hle7 : len.toNat ≤ 7 := by simp only [BitVec.ule, decide_eq_true_eq] at h7; exact h7
    let v : BitVec 64 := (List.range len.toNat).foldl (fun a i =>
      a ||| ((bs.getD i 0).toBitVec.setWidth 64 <<< BitVec.ofNat 64 (i * 8)))
      (1#64 <<< BitVec.ofNat 64 (len.toNat * 8))
    have hvLt : v.toNat < 2 ^ 63 := by
      have hsub : v.toNat < 2 ^ (len.toNat * 8 + 1) := by
        dsimp only [v]
        have aux : ∀ r, r ≤ len.toNat → ∀ j, len.toNat * 8 + 1 ≤ j → j < 64 →
            (((List.range r).foldl (fun a i =>
              a ||| ((bs.getD i 0).toBitVec.setWidth 64 <<< BitVec.ofNat 64 (i * 8)))
              (1#64 <<< BitVec.ofNat 64 (len.toNat * 8))).getLsbD j = false) := by
          intro r; induction r with
          | zero =>
            intro _ j hj1 hj64; simp only [List.range_zero, List.foldl_nil]
            change (1#64 <<< (BitVec.ofNat 64 (len.toNat * 8)).toNat).getLsbD j = false
            rw [BitVec.getLsbD_shiftLeft, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : len.toNat * 8 < 2 ^ 64)]
            simp only [hj64, decide_true, Bool.true_and,
              show ¬ j < len.toNat * 8 by omega, decide_false, Bool.not_false,
              BitVec.getLsbD_ofNat, show j - len.toNat * 8 < 64 by omega]
            exact Nat.testBit_lt_two_pow
              (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
                (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ j - len.toNat * 8)))
          | succ r ih =>
            intro hr j hj1 hj64
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              BitVec.getLsbD_or, ih (by omega) j hj1 hj64, Bool.false_or]
            change ((BitVec.setWidth 64 (bs.getD r 0).toBitVec) <<<
              (BitVec.ofNat 64 (r * 8)).toNat).getLsbD j = false
            rw [BitVec.getLsbD_shiftLeft, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : r * 8 < 2 ^ 64)]
            by_cases hle : r * 8 ≤ j
            · simp only [hj64, decide_true, Bool.true_and,
                show ¬ j < r * 8 by omega, decide_false, Bool.not_false]
              rw [BitVec.getLsbD_setWidth]
              by_cases hlt8 : j - r * 8 < 8
              · omega
              · simp only [show j - r * 8 < 64 by omega, decide_true, Bool.true_and]
                exact Nat.testBit_lt_two_pow
                  (Nat.lt_of_lt_of_le (bs.getD r 0).toBitVec.isLt
                    (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ j - r * 8)))
            · simp [hle]
        have hbit := aux len.toNat (Nat.le_refl _)
        have hmod : v.toNat % 2 ^ (len.toNat * 8 + 1) = v.toNat := by
          apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_mod_two_pow]
          by_cases hltj : j < len.toNat * 8 + 1
          · simp [hltj]
          · simp only [hltj, decide_false, Bool.false_and]
            by_cases hj64 : j < 64
            · exact (hbit j (by omega) hj64).symm
            · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt
                (Nat.pow_le_pow_right (by decide) (by omega)))).symm
        rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hpow : 2 ^ (len.toNat * 8 + 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsm : v.toNat ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
    have hboxEq : sfPackSmallSizedBytes bs len.toNat = lkBox (BitVec.ofNat 64 v.toNat) := by
      unfold sfPackSmallSizedBytes lkBox; congr 1; apply BitVec.eq_of_toNat_eq; simp [v]
    rw [hboxEq]
    obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp (by fperm hm :
      (lkDecodeModel.inv rt (H, raw) roots ⋆ (bytes buf bs ⋆ F)) m)
    have hmOut : (lkDecodeModel.inv rt (H, raw)
        (bagAdd (bagSingle (lkBox (BitVec.ofNat 64 v.toNat))) roots) ⋆
        (bytes buf bs ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, fun q hq => by
        dsimp only [bagAdd, bagSingle] at hq
        by_cases hqb : q = lkBox (BitVec.ofNat 64 v.toNat)
        · subst hqb; exact Or.inr (Or.inl (lkBox_isTaggedScalar _))
        · rw [ite_eq_right hqb, Nat.zero_add] at hq; exact hrl q hq,
        hnd, fun q eo heo => by
        have hns := (w.objWf q eo (Or.inl heo)).2.1
        have hqb : q ≠ lkBox (BitVec.ofNat 64 v.toNat) := fun heq => by
          rw [heq, lkBox_isTaggedScalar] at hns; cases hns
        have hb : bagAdd (bagSingle (lkBox (BitVec.ofNat 64 v.toNat))) roots q = roots q := by
          simp only [bagAdd, bagSingle, ite_eq_right hqb, Nat.zero_add]
        rw [hb]; exact hrc q eo heo, hwmem⟩, hR⟩
    exact hOk (lkBox (BitVec.ofNat 64 v.toNat)) H v.toNat m (lkBox_ne_zero _)
      (LkHeapLeOn.refl _ H) (sfV2NewMpzOnly_refl H)
      ⟨lkBox_ne_zero _, Or.inl (Or.inl ⟨hsm, rfl⟩)⟩ (by fperm hmOut)
  · rw [ite_eq_right h7]
    obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp (by fperm hm :
      (lkDecodeModel.inv rt (H, raw) roots ⋆ (bytes buf bs ⋆ F)) m)
    have hmComb : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ (bytes buf bs ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    have hnlTn : ((len >>> 3#64) + 1#64).toNat = len.toNat / 8 + 1 := by
      rw [BitVec.toNat_add, cbCore_ushr3_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hreqTn : (((len >>> 3#64) + 1#64) <<< 3#64).toNat = (len.toNat / 8 + 1) * 8 := by
      rw [cbCore_shl3_eq (by rw [hnlTn]; omega), BitVec.toNat_ofNat, hnlTn,
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [lkCps, c0MheapMallocSpec]
    refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ bytes buf bs ⋆ F,
      by framecalc using hmComb, fun lp m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs1, lcap, hgeom1, hlp_ne, hlp_al, hreq_le, _, hlcap16, _, hlp_fit, hlp_none, hm1⟩
    · rw [ite_eq_left rfl]
      have hm1' : (lkDecodeModel.inv rt (H, raw) roots ⋆ bytes buf bs ⋆ F) m1 := by
        have h0 : (w.mem ⋆ (bytes buf bs ⋆ F)) m1 := by
          dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
        have h1 : (lkDecodeModel.inv rt (H, raw) roots ⋆ (bytes buf bs ⋆ F)) m1 :=
          sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) h0
        fperm h1
      exact hOom m1 hm1'
    · rw [ite_eq_right hlp_ne]
      have hsp : region lp lcap =
          (region lp ((len.toNat / 8 + 1) * 8) ⋆
           region (lp + BitVec.ofNat 64 ((len.toNat / 8 + 1) * 8))
             (lcap - (len.toNat / 8 + 1) * 8)) :=
        (region_merge_eq (by omega) (by omega)).symm
      rw [hsp] at hm1
      obtain ⟨oldLimbs, _, hmArr⟩ := sf_region_split_u64s (base := lp) (n := len.toNat / 8 + 1)
        (m := m1) (by omega) (by fperm hm1)
      refine ⟨oldLimbs, MultiHeapInv rt regs1 (AllocMap.insert w.live lp lcap) ⋆
        lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        region (lp + BitVec.ofNat 64 ((len.toNat / 8 + 1) * 8))
          (lcap - (len.toNat / 8 + 1) * 8) ⋆ F,
        by omega, by framecalc using hmArr, fun m2 hm2 => ?_⟩
      let dstXs := sfPackLargeLimbs bs len.toNat
      have hdstLen : dstXs.length = len.toNat / 8 + 1 := by simp [dstXs, sfPackLargeLimbs]
      have hdstLtMax : dstXs.length < lkMaxMpzLimbs := by unfold lkMaxMpzLimbs; omega
      dsimp only [lkCps, lkFinishMpzLimbsSpec]
      refine ⟨w.regs, regs1, w.live, w.rm, dstXs, lcap, limbsVal dstXs,
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ bytes buf bs ⋆ F,
        hgeom1, hlp_ne, hlp_al, hlp_none, by omega, Nat.le_of_lt hdstLtMax, by omega, by omega,
        rfl, by rw [hdstLen]; framecalc using hm2, fun p m3 hnatOut => ?_⟩
      dsimp only [LkNatOut] at hnatOut
      by_cases hsm : limbsVal dstXs ≤ lkMaxSmallNat
      · rw [ite_eq_left hsm] at hnatOut; rcases hnatOut with ⟨rfl, regs2, _, hm3⟩
        let w2 : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
          { w with regs := regs2 }
        have hm3w : (w2.mem ⋆ (bytes buf bs ⋆ F)) m3 := by
          dsimp only [LkDecodeZoneData.mem, w2]; framecalc using hm3
        have hm3p : (lkDecodeModel.inv rt (H, raw)
            (bagAdd (bagSingle (lkBox (BitVec.ofNat 64 (limbsVal dstXs)))) roots) ⋆
            (bytes buf bs ⋆ F)) m3 :=
          sep_mono (fun _ hx => ⟨w2, fun q hq => by
            dsimp only [bagAdd, bagSingle] at hq
            by_cases hqb : q = lkBox (BitVec.ofNat 64 (limbsVal dstXs))
            · subst hqb; exact Or.inr (Or.inl (lkBox_isTaggedScalar _))
            · rw [ite_eq_right hqb, Nat.zero_add] at hq; exact hrl q hq,
            hnd, fun q eo heo => by
            have hns := (w.objWf q eo (Or.inl heo)).2.1
            have hqb : q ≠ lkBox (BitVec.ofNat 64 (limbsVal dstXs)) := fun heq => by
              rw [heq, lkBox_isTaggedScalar] at hns; cases hns
            have hb : bagAdd (bagSingle (lkBox (BitVec.ofNat 64 (limbsVal dstXs)))) roots q =
                roots q := by simp only [bagAdd, bagSingle, ite_eq_right hqb, Nat.zero_add]
            rw [hb]; exact hrc q eo heo, hx⟩) hm3w
        exact hOk (lkBox (BitVec.ofNat 64 (limbsVal dstXs))) H (limbsVal dstXs) m3
          (lkBox_ne_zero _) (LkHeapLeOn.refl _ H) (sfV2NewMpzOnly_refl H)
          ⟨lkBox_ne_zero _, Or.inl (Or.inl ⟨hsm, rfl⟩)⟩ (by fperm hm3p)
      · rw [ite_eq_right hsm] at hnatOut
        rcases hnatOut with ⟨rfl, regs2, _, hm3⟩ |
          ⟨regs2, lp2, limbs2, lcap2, zcap2, _, hp_ne, hp_sc, hp_al, hlp2_ne, hlp2_p, hlp2_al,
           hlimLen, hlimPos, hlimTop, hlimVal, hlcapLe, hzcap24, hlp2_none, hp_none, hm3⟩
        · let w2 : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
            { w with regs := regs2 }
          have hm3w : (w2.mem ⋆ (bytes buf bs ⋆ F)) m3 := by
            dsimp only [LkDecodeZoneData.mem, w2]; framecalc using hm3
          have hm3p : (lkDecodeModel.inv rt (H, raw) roots ⋆ (bytes buf bs ⋆ F)) m3 :=
            sep_mono (fun _ hx => ⟨w2, hrl, hnd, hrc, hx⟩) hm3w
          exact hOom m3 (by fperm hm3p)
        · have hlimBound : limbs2.length ≤ dstXs.length := by
            have hltPow : limbsVal dstXs < 2 ^ (64 * dstXs.length) := by
              have auxLt : ∀ ls : List (BitVec 64), limbsVal ls < 2 ^ (64 * ls.length) := by
                intro ls; induction ls with
                | nil => simp [limbsVal]
                | cons x xs ih =>
                  simp only [limbsVal_cons, List.length_cons]
                  rw [show 64 * (xs.length + 1) = 64 + 64 * xs.length by omega, Nat.pow_add]
                  have hx := x.isLt; have := Nat.mul_le_mul_left (2 ^ 64) ih; omega
              exact auxLt dstXs
            have hgePow : 2 ^ (64 * (limbs2.length - 1)) ≤ limbsVal limbs2 := by
              have aux : ∀ (ls : List (BitVec 64)), 0 < ls.length → ls[ls.length - 1]! ≠ 0#64 →
                  2 ^ (64 * (ls.length - 1)) ≤ limbsVal ls := by
                intro ls; induction ls with
                | nil => intro h; cases h
                | cons x xs ih =>
                  cases xs with
                  | nil =>
                    intro _ htop; simp only [List.length_singleton, Nat.sub_self, Nat.mul_zero,
                      Nat.pow_zero, limbsVal_cons, limbsVal_nil, Nat.add_zero]
                    have hx : x.toNat ≠ 0 :=
                      fun h0 => htop (by simpa using BitVec.eq_of_toNat_eq h0)
                    omega
                  | cons y ys =>
                    intro _ htop
                    have h2 := ih (by simp) (by simpa using htop)
                    simp only [List.length_cons, Nat.add_sub_cancel, limbsVal_cons] at h2 ⊢
                    rw [show 64 * (ys.length + 1) = 64 + 64 * ys.length by omega, Nat.pow_add]
                    have := Nat.mul_le_mul_left (2 ^ 64) h2; omega
              exact aux limbs2 hlimPos hlimTop
            rw [hlimVal] at hgePow
            by_cases hle' : limbs2.length ≤ dstXs.length; · exact hle'
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
                (by omega : 64 * dstXs.length ≤ 64 * (limbs2.length - 1))
              omega
          have hlimLtMax : limbs2.length < lkMaxMpzLimbs := by omega
          have hlimLt31 : limbs2.length < 2 ^ 31 := by unfold lkMaxMpzLimbs at hlimLtMax; omega
          have hHnone : H p = none := by
            cases h0 : H p with
            | none => rfl
            | some o0 =>
              have := (w.objWf p o0 (Or.inl h0)).2.2.2.2.1; rw [hp_none] at this; cases this
          have hmh_live : ∃ F', (MultiHeapInv rt regs2
              (AllocMap.insert (AllocMap.insert w.live lp2 lcap2) p zcap2) ⋆ F') m3 :=
            ⟨_, by framecalc using hm3⟩
          have hlcap_lt : lcap2 < 2 ^ 64 := by
            obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
            exact multiHeapInv_live_lt_pow64 hmh
              (by rw [AllocMap.insert_ne _ hlp2_p]; exact AllocMap.insert_self _ _ _)
          have hzcap_lt : zcap2 < 2 ^ 64 := by
            obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
            exact multiHeapInv_live_lt_pow64 hmh (AllocMap.insert_self _ _ _)
          let eo : LkHeapObj :=
            { hdr := lkMkMpzHdr, cap := zcap2,
              pay := .mpz (BitVec.ofNat 32 limbs2.length) (BitVec.ofNat 32 limbs2.length)
                lp2 limbs2 lcap2 }
          have hszToInt : (BitVec.ofNat 32 limbs2.length).toInt.natAbs = limbs2.length := by
            rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              ite_eq_left (by omega)]; exact Int.natAbs_natCast _
          have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
            dsimp only [eo, LkObjPayload.Wf, lkMkMpzHdr, lkTagMpz]
            refine ⟨by decide, hzcap24, by omega, fun h => absurd h hlp2_ne, fun _ => ?_⟩
            refine ⟨hszToInt, ?_, hlcapLe, by omega⟩
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _
          have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q :=
            fun q hq => by rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
          have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
            rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
          have hres := lkDecodeInv_insert_fresh (consumed := []) (eo := eo)
            (liveMpz' := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat)
            w hrl0 hnd hrc0 hp_ne hp_sc hp_al rfl heo_wf (fun _ _ h => by cases h)
            (fun ma ms md ls lc h => by
              dsimp only [eo] at h; injection h with h1 h2 h3 h4 h5; subst h1; subst h2; subst h4
              refine ⟨hlimLt31, ?_, fun _ => ⟨?_, hlimPos⟩⟩
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlimLt31
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            hp_none (fun _ _ _ => rfl) (fun _ hc => by simp [eo, LkObjPayload.children] at hc)
            (Or.inr ⟨lp2, lcap2, by simp [eo, LkObjPayload.mpzBuf?, hlp2_ne], hlp2_ne, hlp2_p,
              hlp2_none, rfl⟩)
            (by
              have hm3' : (MultiHeapInv rt regs2 ((w.live.insert lp2 lcap2).insert p zcap2) ⋆
                lkRtMetaMem rt { w.rm with
                  liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat
                  liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat } ⋆
                lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ eo.atPtr p ⋆
                lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
                (bytes buf bs ⋆ F)) m3 := by dsimp only [eo]; framecalc using hm3
              exact hm3')
          exact hOk p (H.insert p eo) (limbsVal dstXs) m3 hp_ne hres.2.1
            (sfV2NewMpzOnly_insert_mpz hHnone rfl hlimLtMax)
            ⟨hp_ne, Or.inl (Or.inr ⟨by omega, eo, BitVec.ofNat 32 limbs2.length,
              BitVec.ofNat 32 limbs2.length, lp2, limbs2, lcap2,
              lkHeapMap_insert_self _ _ _, by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide, rfl,
              hlp2_ne, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
              hlimPos, hlimTop, hlimVal⟩)⟩
            (by
              have h22 := hres.2.2
              change (lkDecodeModel.inv rt (H.insert p eo, raw)
                (bagAdd (bagSingle p) roots) ⋆ (bytes buf bs ⋆ F)) m3 at h22
              fperm h22)

private theorem cbCore_inDeg_pos_of_mem {H : LkHeapMap} :
    ∀ {xs : List (BitVec 64)} {q c : BitVec 64} {oq : LkHeapObj},
      q ∈ xs → H q = some oq → c ∈ oq.pay.children → 0 < lkInDeg H xs c
  | [], _, _, _, h, _, _ => nomatch h
  | x :: xs, q, c, oq, hmem, hq, hc => by
    simp only [lkInDeg]
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [hq]; dsimp only; have : 0 < oq.pay.children.count c := List.count_pos_iff.mpr hc; omega
    · have := cbCore_inDeg_pos_of_mem htl hq hc; omega

private theorem cbCore_inDeg_erase_le {H0 : LkHeapMap} {o : BitVec 64} {eo : LkHeapObj}
    (hnone : H0 o = none) (c : BitVec 64) :
    ∀ (xs : List (BitVec 64)),
      lkInDeg H0 (xs.erase o) c ≤ lkInDeg (H0.insert o eo) xs c
  | [] => Nat.le_refl 0
  | x :: xs => by
    by_cases hxo : x = o
    · subst x
      simp only [List.erase_cons_head, lkInDeg]
      have hle : lkInDeg H0 xs c ≤ lkInDeg (H0.insert o eo) xs c := by
        induction xs with
        | nil => exact Nat.le_refl 0
        | cons y ys ih =>
          simp only [lkInDeg]
          by_cases hyo : y = o
          · subst y; rw [hnone]; dsimp only; omega
          · rw [LkHeapMap.insert, ite_eq_right hyo]; omega
      omega
    · have hbeq : ¬ (x == o) = true := by rw [beq_false_of_ne hxo]; decide
      rw [List.erase_cons_tail hbeq]
      simp only [lkInDeg, LkHeapMap.insert, ite_eq_right hxo]
      have := cbCore_inDeg_erase_le (eo := eo) hnone c xs; omega

private theorem cbCore_mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (hne : a ≠ b) : ∀ {xs : List α}, a ∈ xs → a ∈ xs.erase b
  | [], h => nomatch h
  | x :: xs, h => by
    by_cases hxb : x = b
    · subst hxb; simp only [List.erase_cons_head]
      rcases List.mem_cons.mp h with rfl | htl
      · exact absurd rfl hne
      · exact htl
    · have hbeq : ¬ (x == b) = true := by rw [beq_false_of_ne hxb]; decide
      rw [List.erase_cons_tail hbeq]
      rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (cbCore_mem_erase_of_ne hne htl)

private theorem cbCore_ne_of_mem_erase {α : Type} [BEq α] [LawfulBEq α] {a b : α} :
    ∀ {xs : List α}, xs.Nodup → a ∈ xs.erase b → a ≠ b
  | [], _, h => nomatch h
  | x :: xs, hnd, h => by
    have ⟨hxNot, hndTl⟩ := List.nodup_cons.mp hnd
    by_cases hxb : x = b
    · subst hxb; simp only [List.erase_cons_head] at h
      intro hab; subst hab; exact hxNot h
    · have hbeq : ¬ (x == b) = true := by rw [beq_false_of_ne hxb]; decide
      rw [List.erase_cons_tail hbeq] at h
      rcases List.mem_cons.mp h with rfl | htl
      · exact hxb
      · exact cbCore_ne_of_mem_erase hndTl htl

/-- Dropping a tagged scalar OR a fresh `rc = 1`, `children = []` `.mpz` object via
`lkDecExtUncondSpec` restores the exact pre-allocation heap `H0` (`0` leaks, `H' = H0`)! -/
theorem lkDecodeInv_dec_fresh_mpz_eqH {rt o : BitVec 64} {H0 H1 : LkHeapMap} {raw : RawMap}
    {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop}
    (hFr : LkExtFramed raw F)
    (hObj : (H1 = H0 ∧ isTaggedScalar o = true) ∨
      ∃ eo a s d ls lc, H0 o = none ∧ H1 = H0.insert o eo ∧
        eo.hdr.rc = 1#32 ∧ eo.pay = .mpz a s d ls lc ∧ ls.length = 1)
    (hm : (lkDecodeModel.inv rt (H1, raw) (bagAdd (bagSingle o) roots) ⋆ F) m)
    (hK : ∀ m' ex', (lkDecodeModel.inv rt (H0, raw) (bagAdd ex' roots) ⋆ F) m' → K m') :
    lkCps lkDecExtUncondSpec (rt, o, ()) (fun _ m' => K m') m := by
  have ⟨htz, hrc, hwf, hnd, hcs, hmpz, hrl⟩ := lkDecodeInv_to_twoZoneExt_rc hm
  refine ⟨H1, LkPersistMap.empty, raw, F, hFr, htz, ?_⟩
  rcases hObj with ⟨hH10, hsc⟩ | ⟨eo, a, s, d, ls, lc, hnone, hH1ins, hrc1, hpay, _⟩
  · subst H1
    refine Or.inr (Or.inl ⟨Or.inr (Or.inl hsc), fun m' hm' => ?_⟩)
    have hEq : H0.decSharedAt o = H0 := by
      unfold LkHeapMap.decSharedAt
      cases h0 : H0 o with
      | none => rfl
      | some o0 => have := (hwf o o0 h0).2; rw [hsc] at this; cases this
    rw [hEq] at hm'
    have hrcR : LkRcInv H0 roots := by
      rcases hrc with ⟨addrs, hndA, hdom, hacc⟩
      exact ⟨addrs, hndA, hdom, fun q oq hq =>
        (hacc q oq hq).elim Or.inl fun ⟨hle, hp, hl⟩ =>
          Or.inr ⟨by dsimp only [bagAdd] at hle; omega, hp, hl⟩⟩
    have hrlR : ∀ q, 0 < roots q → LkDecodeLiveAt H0 q := fun q hq => hrl q (bagAdd_pos_right hq)
    obtain ⟨ex', hmOut⟩ := lkTwoZoneExt_rc_to_decodeInv hm' hrcR hnd hrlR
      (fun p op ho => (hcs p op ho).1) hmpz hFr
    exact hK m' ex' hmOut
  · subst H1
    have hH1o : (H0.insert o eo) o = some eo := lkHeapMap_insert_self H0 o eo
    have hEr : (H0.insert o eo).erase o = H0 := by
      funext q; by_cases hq : q = o
      · subst q; simp [LkHeapMap.erase, hnone]
      · simp [LkHeapMap.erase, LkHeapMap.insert, hq]
    have hlast : lkRcIsLastRef eo.hdr.rc = true := by rw [hrc1]; decide
    have hch : eo.pay.children = [] := by rw [hpay]; rfl
    have hdrop : LkWorklistDropOomSafe LkPersistMap.empty (fun H' => H' = H0) 0 o eo
        ((H0.insert o eo).erase o) [] LkHeapMap.empty := by
      rw [hEr]; unfold LkWorklistDropOomSafe; rw [hch]; exact ⟨rfl, rfl, rfl⟩
    refine Or.inr (Or.inr ⟨eo, 0, fun H' => H' = H0, hH1o, hlast, hdrop,
      fun H' m' hHeq hm' => ?_⟩)
    subst H'
    have hsub0 : ∀ p op, H0 p = some op → (H0.insert o eo) p = some op := fun p op hp => by
      have hne : p ≠ o := fun h => by subst p; rw [hnone] at hp; cases hp
      simp [LkHeapMap.insert, hne, hp]
    have hnd0 : LkHeapNoDanglingH H0 := by
      intro q oq hq c hc
      rcases hnd q oq (hsub0 q oq hq) c hc with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · by_cases hco : c = o
        · subst c
          rcases hrc with ⟨addrs, _, hdom, hacc⟩
          rcases hacc o eo hH1o with hst | ⟨hle, _, _⟩
          · rw [hrc1] at hst; cases hst
          · have hqIn : q ∈ addrs := (hdom q).mp ⟨oq, hsub0 q oq hq⟩
            have hpos := cbCore_inDeg_pos_of_mem hqIn (hsub0 q oq hq) hc
            have h1 : 1 ≤ bagAdd (bagSingle o) roots o := by simp [bagAdd, bagSingle]
            rw [hrc1] at hle; simp at hle; omega
        · simp [LkHeapMap.insert, hco] at hoc; exact Or.inr (Or.inr ⟨oc, hoc⟩)
    have hrl0 : ∀ q, 0 < roots q → LkDecodeLiveAt H0 q := fun q hq => by
      rcases hrl q (bagAdd_pos_right hq) with rfl | hsc | ⟨oq, hoq⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · by_cases hqo : q = o
        · subst q
          rcases hrc with ⟨addrs, _, _, hacc⟩
          rcases hacc o eo hH1o with hst | ⟨hle, _, _⟩
          · rw [hrc1] at hst; cases hst
          · have h1 : bagAdd (bagSingle o) roots o = 1 + roots o := by simp [bagAdd, bagSingle]
            rw [hrc1, h1] at hle; simp at hle; omega
        · simp [LkHeapMap.insert, hqo] at hoq; exact Or.inr (Or.inr ⟨oq, hoq⟩)
    have hrc0 : LkRcInv H0 roots := by
      rcases hrc with ⟨addrs, hndA, hdom, hacc⟩
      refine ⟨addrs.erase o, hndA.erase o, fun q => ?_, fun q oq hq => ?_⟩
      · constructor
        · intro ⟨oq, hq⟩
          have hne : q ≠ o := fun h => by subst q; rw [hnone] at hq; cases hq
          exact cbCore_mem_erase_of_ne hne ((hdom q).mp ⟨oq, hsub0 q oq hq⟩)
        · intro hmem
          have hne : q ≠ o := cbCore_ne_of_mem_erase hndA hmem
          obtain ⟨oq, hoq⟩ := (hdom q).mpr (List.mem_of_mem_erase hmem)
          simp [LkHeapMap.insert, hne] at hoq; exact ⟨oq, hoq⟩
      · have hne : q ≠ o := fun h => by subst q; rw [hnone] at hq; cases hq
        rcases hacc q oq (hsub0 q oq hq) with hst | ⟨hle, hp, hl⟩
        · exact Or.inl hst
        · refine Or.inr ⟨?_, hp, hl⟩
          have hind := cbCore_inDeg_erase_le (eo := eo) hnone q addrs
          have hbg : roots q ≤ bagAdd (bagSingle o) roots q := by simp [bagAdd]
          dsimp only at hle; omega
    have hcs0 : ∀ p op, H0 p = some op → LkObjCsSzWf op :=
      fun p op hp => (hcs p op (hsub0 p op hp)).1
    have hmpz0 : LkDecodeMpzWf H0 :=
      fun p op ma ms md ls0 lc0 hp hp0 => hmpz p op ma ms md ls0 lc0 (hsub0 p op hp) hp0
    obtain ⟨ex', hmOut⟩ := lkTwoZoneExt_rc_to_decodeInv hm' hrc0 hnd0 hrl0 hcs0 hmpz0 hFr
    exact hK m' ex' hmOut

/-! ## 3. CoreVM Reachability Discharge of `SfV2JitExecSafe` (`sfV2JitExecSafe_corevm`) -/

/-- Exact `lk_sf_corevm_exec_cb` contract wired to unconditional `lkDecExtUncondSpec` (`0` mocks).
-/
@[expose] def lkSfCoreVmExecCbExtSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  lkSfCoreVmExecCbSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesLenSpec
    lkRoSizedBytesCopySpec lqb0ValidateModSpec lqb0LoadLeSpec lqb0ExecSpec
    lkNatFromU64Spec lkSfNatFromSizedBytesRealSpec lkDecExtUncondSpec

theorem lkSfCoreVmExecCbExtSpec_mono : SpecMono lkSfCoreVmExecCbExtSpec := by
  have hdecM : SpecMono lkDecExtUncondSpec := by
    rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, P, ext, F, hfr, hm, hc⟩ hi
    refine ⟨H, P, ext, F, hfr, hm, ?_⟩
    rcases hc with ⟨po, hp, hq⟩ | ⟨hnf, hk⟩ | ⟨eo, st, post, hp, hl, hd, hk⟩
    · exact Or.inl ⟨po, hp, hi _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hnf, fun m' hm' => hi _ _ (hk m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, st, post, hp, hl, hd, fun H' m' hp' hm' =>
        hi _ _ (hk H' m' hp' hm')⟩)
  exact lkSfCoreVmExecCbSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (fun _ _ _ _ _ _ ⟨mr, n, o, R, h1, hm, hok, hfl⟩ hi =>
      ⟨mr, n, o, R, h1, hm, fun b m' a c d => hi _ _ (hok b m' a c d), fun v m' a =>
        hi _ _ (hfl v m' a)⟩)
    (fun _ _ _ _ _ _ ⟨mr, n, d, o, R, h1, h2, hm, hok, hfl⟩ hi =>
      ⟨mr, n, d, o, R, h1, h2, hm, fun c t m' a b e f => hi _ _ (hok c t m' a b e f),
        fun v m' a => hi _ _ (hfl v m' a)⟩)
    (fun _ _ _ _ _ _ ⟨pb, R, h1, hm, hok, hfl⟩ hi =>
      ⟨pb, R, h1, hm, fun m0 hv => hi _ _ (hok m0 hv), fun hn => hi _ _ (hfl hn)⟩)
    (fun _ _ _ _ _ _ ⟨bs, R, h1, h2, h3, hm, hq⟩ hi => ⟨bs, R, h1, h2, h3, hm, hi _ _ hq⟩)
    (fun _ _ _ _ _ _ ⟨p, i, w, c, R, h1, h2, h3, h4, h5, hm, hk⟩ hi =>
      ⟨p, i, w, c, R, h1, h2, h3, h4, h5, hm, fun st wb' m' hr hm' => hi _ _ (hk st wb' m' hr hm')⟩)
    (by
      rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkNatFromU64Spec] at h ⊢
      by_cases hsm : n.toNat ≤ lkMaxSmallNat
      · rw [ite_eq_left hsm] at h ⊢; exact hi _ _ h
      · rw [ite_eq_right hsm] at h ⊢; rcases h with ⟨a, b, c, d, hm, hk⟩
        exact ⟨a, b, c, d, hm, fun p m' ho => hi _ _ (hk p m' ho)⟩)
    lkSfNatFromSizedBytesRealSpec_mono hdecM

theorem sfCanonΓL1_has_dec_ext_uncond (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtUncondSpec := by
  have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    cbCore_sublist_filter (fun f => f.name == "c0_mheap_free") rfl
  have hObj : List.Sublist [lk_dec_child, lk_drop_children, lk_dec] lkObj_fns :=
    cbCore_sublist_filter (fun f =>
      f.name == "lk_dec_child" || f.name == "lk_drop_children" || f.name == "lk_dec") rfl
  have hBr : List.Sublist [c0_mheap_free, lk_dec_child, lk_drop_children, lk_dec]
      lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have h1 := ((hM.append (List.nil_sublist lkMpzLimbPrims)).append hObj).append
      (List.nil_sublist lkMpz_fns)
    simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using h1
  have hSubAll : List.Sublist [c0_mheap_free, lk_dec_child, lk_drop_children, lk_dec]
      lkSfRtCoreEnv_fns := by
    have h := cbCore_rtCoreEnv_sub (hBr.trans cbCore_mpzBridge_sub_core)
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.append_nil, List.nil_append, List.cons_append] using h
  have hDecChildFull : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec_child" lkDecChildFullSpec :=
    sfCanonΓL1_has_rtCore ro hnd (f := lk_dec_child) (by simp [sfRtObjLive_fns]) rfl rfl rfl
      (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])
  have hDecChild : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec_child" lkDecChildUncondSpec :=
    fun xs m Q X hs => hDecChildFull xs m Q X (Or.inr hs)
  have hDrop : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_drop_children" lkDropChildrenExtUncondSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_dec_child]) (f := lk_drop_children)
      (List.Sublist.trans (by simp : List.Sublist [c0_mheap_free, lk_dec_child, lk_drop_children]
        [c0_mheap_free, lk_dec_child, lk_drop_children, lk_dec]) hSubAll)
      (by t_kernel_rfl) lk_drop_children_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_drop_children_ext_uncond_wp _ hDecChild
        (sfCanonΓL1_has_mheap_free ro hnd) xs m Q _ hs)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_dec_child, lk_drop_children])
    (f := lk_dec) hSubAll (by t_kernel_rfl) lk_dec_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_dec_ext_uncond_wp _ hDrop (sfCanonΓL1_has_mheap_free ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_corevm_exec_cb_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_corevm_exec_cb" lkSfCoreVmExecCbExtSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
    cbCore_sublist_filter (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
  have hObj : List.Sublist [lk_dec] lkObj_fns := cbCore_sublist_filter (·.name == "lk_dec") rfl
  have hMpz : List.Sublist [lk_nat_from_u64] lkMpz_fns :=
    cbCore_sublist_filter (·.name == "lk_nat_from_u64") rfl
  have hBr : List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_dec, lk_nat_from_u64]
      lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have h1 := ((hM.append (List.nil_sublist lkMpzLimbPrims)).append hObj).append hMpz
    simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using h1
  have hWp : List.Sublist [lqb0_load_le, lqb0_validate_mod, lqb0_exec,
      lk_ro_sized_bytes_len, lk_ro_sized_bytes_copy] lkWpHookMod.fns :=
    cbCore_sublist_filter (fun f => f.name == "lqb0_load_le" || f.name == "lqb0_validate_mod" ||
      f.name == "lqb0_exec" || f.name == "lk_ro_sized_bytes_len" ||
      f.name == "lk_ro_sized_bytes_copy") rfl
  have hGt : List.Sublist [lk_sf_nat_from_sized_bytes, lk_sf_corevm_exec_cb] lkSfGateSrc_fns :=
    cbCore_sublist_filter (fun f =>
      f.name == "lk_sf_nat_from_sized_bytes" || f.name == "lk_sf_corevm_exec_cb") rfl
  have hDec : List.Sublist [lk_sf_nat_from_sized_bytes, lk_sf_corevm_exec_cb]
      lkSfDecodeLayer1_fns :=
    ((List.nil_sublist _).append hGt).trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hNatU64 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_nat_from_u64" lkNatFromU64Spec :=
    cbCore_has_db_extra ro hnd 22 (by decide) lk_nat_from_u64 rfl (by t_kernel_rfl) rfl
  have hLl := cbCore_has_wpHook_core ro hnd lqb0_load_le lqb0LoadLeSpec (hWp.subset (by simp))
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (by dsimp only [lqb0_load_le]; simp [coreVmSpecs])
  have hVm := cbCore_has_wpHook_core ro hnd lqb0_validate_mod lqb0ValidateModSpec
    (hWp.subset (by simp)) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (by dsimp only [lqb0_validate_mod]; simp [coreVmSpecs])
  have hEx := cbCore_has_wpHook_core ro hnd lqb0_exec lqb0ExecSpec (hWp.subset (by simp))
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (by dsimp only [lqb0_exec]; simp [coreVmSpecs])
  have hSl := cbCore_has_wpHook_codec ro hnd lk_ro_sized_bytes_len lkRoSizedBytesLenSpec
    (hWp.subset (by simp)) (by t_kernel_rfl)
    (by dsimp only [lk_ro_sized_bytes_len]; simp [lkHookCodecSpecs])
  have hSc := cbCore_has_wpHook_codec ro hnd lk_ro_sized_bytes_copy lkRoSizedBytesCopySpec
    (hWp.subset (by simp)) (by t_kernel_rfl)
    (by dsimp only [lk_ro_sized_bytes_copy]; simp [lkHookCodecSpecs])
  have hSubAll : List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_dec, lk_nat_from_u64,
      lqb0_load_le, lqb0_validate_mod, lqb0_exec, lk_ro_sized_bytes_len, lk_ro_sized_bytes_copy,
      lk_sf_nat_from_sized_bytes, lk_sf_corevm_exec_cb] lkSfRtCoreEnv_fns := by
    have h := cbCore_rtCoreEnv_sub (hBr.trans cbCore_mpzBridge_sub_core) hWp hDec
    simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using h
  have hdecM : SpecMono lkDecExtUncondSpec := by
    rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, P, ext, F, hfr, hm, hc⟩ hi
    refine ⟨H, P, ext, F, hfr, hm, ?_⟩
    rcases hc with ⟨po, hp, hq⟩ | ⟨hnf, hk⟩ | ⟨eo, st, post, hp, hl, hd, hk⟩
    · exact Or.inl ⟨po, hp, hi _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hnf, fun m' hm' => hi _ _ (hk m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, st, post, hp, hl, hd, fun H' m' hp' hm' =>
        hi _ _ (hk H' m' hp' hm')⟩)
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_dec, lk_nat_from_u64, lqb0_load_le,
      lqb0_validate_mod, lqb0_exec, lk_ro_sized_bytes_len, lk_ro_sized_bytes_copy,
      lk_sf_nat_from_sized_bytes])
    (f := lk_sf_corevm_exec_cb) hSubAll (by t_kernel_rfl) lk_sf_corevm_exec_cb_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_corevm_exec_cb_wp _ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      (fun _ _ _ _ _ _ ⟨mr, n, o, R, h1, hm, hok, hfl⟩ hi =>
        ⟨mr, n, o, R, h1, hm, fun b m' a c d => hi _ _ (hok b m' a c d), fun v m' a =>
          hi _ _ (hfl v m' a)⟩)
      (fun _ _ _ _ _ _ ⟨mr, n, d, o, R, h1, h2, hm, hok, hfl⟩ hi =>
        ⟨mr, n, d, o, R, h1, h2, hm, fun c t m' a b e f => hi _ _ (hok c t m' a b e f),
          fun v m' a => hi _ _ (hfl v m' a)⟩)
      (fun _ _ _ _ _ _ ⟨pb, R, h1, hm, hok, hfl⟩ hi =>
        ⟨pb, R, h1, hm, fun m0 hv => hi _ _ (hok m0 hv), fun hn => hi _ _ (hfl hn)⟩)
      (fun _ _ _ _ _ _ ⟨bs, R, h1, h2, h3, hm, hq⟩ hi => ⟨bs, R, h1, h2, h3, hm, hi _ _ hq⟩)
      (fun _ _ _ _ _ _ ⟨p, i, w, c, R, h1, h2, h3, h4, h5, hm, hk⟩ hi =>
        ⟨p, i, w, c, R, h1, h2, h3, h4, h5, hm, fun st wb' m' hr hm' =>
          hi _ _ (hk st wb' m' hr hm')⟩)
      (by
        rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkNatFromU64Spec] at h ⊢
        by_cases hsm : n.toNat ≤ lkMaxSmallNat
        · rw [ite_eq_left hsm] at h ⊢; exact hi _ _ h
        · rw [ite_eq_right hsm] at h ⊢; rcases h with ⟨a, b, c, d, hm, hk⟩
          exact ⟨a, b, c, d, hm, fun p m' ho => hi _ _ (hk p m' ho)⟩)
      lkSfNatFromSizedBytesRealSpec_mono hdecM
      (sfCanonΓL1_has_mheap_malloc ro hnd) (sfCanonΓL1_has_mheap_free ro hnd) hSl hSc hVm hLl hEx
      hNatU64 (sfCanonΓL1_has_nat_from_sized_bytes ro hnd) (sfCanonΓL1_has_dec_ext_uncond ro hnd)
      xs m Q _ hs)

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfV2NewMpzOnly_refl
#assert_std3 sfV2NewMpzOnly_trans_sub
#assert_std3 sfV2NewMpzOnly_insert_mpz
#assert_std3 sfV2NewMpzOnly_preserves_liveExpr
#assert_std3 sfV2NewMpzOnly_preserves_mdata
#assert_std3 sfV2NewMpzOnly_preserves_mpzBoundLe
#assert_std3 sfV2NewMpzOnly_preserves_mpzBoundWfOnReach
#assert_std3 lkDecodeMheapFree_raw_keepH
#assert_std3 lkDecodeInv_nat_from_u64_reachMpz
#assert_std3 lkDecodeInv_nat_from_sized_bytes_reachMpz
#assert_std3 lkDecodeInv_dec_fresh_mpz_eqH
#assert_std3 lkSfCoreVmExecCbExtSpec
#assert_std3 lkSfCoreVmExecCbExtSpec_mono
#assert_std3 sfCanonΓL1_has_dec_ext_uncond
#assert_std3 sfCanonΓL1_has_corevm_exec_cb_ext

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbCore
