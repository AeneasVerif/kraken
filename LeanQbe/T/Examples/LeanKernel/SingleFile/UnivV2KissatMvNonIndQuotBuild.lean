/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Ctors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotAst
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Exact-AST `v2HeapInv` Quot Builders on Arbitrary `ext`
(`SingleFile/UnivV2KissatMvNonIndQuotBuild`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Refines the `v2HeapInv` Quot builder lifters (`UnivV2LoopAlignPostLeavesQuotBuild{1,2}`) so that
every builder tracks the **EXACT** constructed `LkName` / `LkExpr` / `LkQuotVal` / `LkConstInfo`
(`lkExpectedEqType`, `lkExpectedEqReflType`, `lkQuotType`, `lkQuotMkType`, `lkQuotLiftSanity`,
`lkQuotLiftType`, `lkQuotIndType`, `lkQuotVal`, `lkQuotMkVal`, `lkQuotLiftVal`, `lkQuotIndVal`)
directly in `sfCanonΓL1 lkSfRtLiveMod ro` over `LkTwoZoneExtInv rt H LkPersistMap.empty ext`
with **ARBITRARY `ext : AllocMap`** (ZERO `lkDecCoreSpec`, ZERO `LkTwoZoneInv`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotBuild

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open Runtime.LeanObj Runtime.Spec Runtime.Cert Runtime.ProofsLeanObj
  Runtime.ProofsLeanObj2 Runtime.ProofsTwoZoneExt
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Quot Env.Spec Env.ProofsDecl Env.QuotProofs
open Kernel Wp FullWpCanon FullWpL1Env FullWpBadHdr
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_unpack_mh lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors (lkNameMkStrExtSpec)
open UnivAlgExprWpBase (lkPinBase_empty lkHeapPin_empty)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach lkHeapReachPart
  lkHeapMpzBoundWfOnReach_of_leOn)
open UnivMpzBoundLeNats (lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivMpzBoundLeCtors (lkAlgLe_expr_mk_bvar lkAlgLe_expr_mk_app lkAlgLe_expr_mk_binder)
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_full)
open UnivTcCicEnvWpCompiled (sfLowerExtraSpecs)
open UnivAlgExprWpBeta (sfAlgExprExtraSpecs)
open UnivTcZeroAlgBase (sfAlgExpr_lift_full)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar
  v2HeapInv_strictSub v2HeapInv_inc v2HeapInv_dec v2HeapInv_insert_fresh_steal)
open UnivV2SimpleIndSafeSpecs (v2LevelMkParamSpec v2ExprMkSortSpec v2ExprMkConstSpec
  v2ListConsSpec v2CvalMkSpec)
open UnivV2CapstoneWireInd2Ctors (v2_mkCtorExt_step sfCanonΓL1_has_v2_cval_mk)
open UnivV2CapstoneWireInd2Builders (sfCanonΓL1_has_v2_level_mk_param)
open UnivAddDeclLeafTotalSafeBase (list_sublist_of_filter_eq_lt lkQuotAll_sub_rtCoreEnv_lt)
open FullWpL1Check (lkCore_sub_of_parts)
open UnivLeafQuotSafeCtors (region_split_byte_q)
open UnivLeafQuotSafeBuild (lkQuotBytes LkQuotNameSpecOk sfCanonΓL1_has_box)
open UnivV2LoopAlignPostLeavesBase (sfCanonΓL1_has_dec_extCore)
open UnivV2LoopAlignPostLeavesQuotBuild1
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatMvNonIndQuotBuild leaked arch imports: {arch.toList}"

/-! ## 0. Exact-AST Nil-Absorbing Predicate & Spine Helpers -/

public section

/-- Nil-absorbing exact expression predicate: either `0#64` (OOM) or `LiveExprIn H p e`. -/
@[expose] def v2OptExprEq (H : LkHeapMap) (p : BitVec 64) (e : LkExpr) : Prop :=
  p = 0#64 ∨ LiveExprIn H p e

/-- Exact packed name decoded by `lk_quot_mk_name(rt, pre, spec)`. -/
@[expose] def v2QuotPackedName (vPre : LkName) (spec : BitVec 64) : LkName :=
  .str vPre (lkQuotBytes (spec >>> 48#64).toNat (spec &&& 0xFFFFFFFF#64))

/-- Exact `LkQuotKind` decoded by `lk_quot_val_mk(rt, cval, kind)`. -/
@[expose] def v2QuotKindOfU32 (kind : BitVec 32) : LkQuotKind :=
  if kind = 1#32 then .ctor else if kind = 2#32 then .lift
  else if kind = 3#32 then .ind else .type

end

theorem v2OptExprEq_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64} {e : LkExpr}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hpS : p ≠ 0#64 → S p) (he : v2OptExprEq H p e) :
    v2OptExprEq H' p e := by
  rcases he with rfl | he
  · exact Or.inl rfl
  · have hne : p ≠ 0#64 := by
      cases e with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hc.1
      | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hc.1
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hc.1
      | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hc.1
    exact Or.inr (liveExprIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root (hpS hne)) he)

private theorem qbe_reachL1_mem (f : Fn)
    (h : (UnivTcBudgetStepSoundL1.sfTcReachL1Fns.map Fn.name).contains f.name = true)
    (hf : UnivTcBudgetStepSoundL1.sfTcReachL1Fns.filter (fun g : Fn => g.name == f.name) = [f]) :
    f ∈ UnivTcBudgetStepSoundL1.sfTcReachL1Fns := by
  obtain ⟨g, hg, hnm⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  have hmem : g ∈ UnivTcBudgetStepSoundL1.sfTcReachL1Fns.filter (fun g : Fn => g.name == f.name) :=
    List.mem_filter.mpr ⟨hg, beq_iff_eq.mpr hnm⟩
  rw [hf, List.mem_singleton] at hmem; exact hmem ▸ hg

private theorem qbe_has_lower {f : Fn} {S : Spec f.as f.rs} (ro : RoState)
    (hmem : ⟨f.name, f.as, f.rs, S, false⟩ ∈ sfLowerExtraSpecs sfBotCodeSpec)
    (hc : (UnivTcBudgetStepSoundL1.sfTcReachL1Fns.map Fn.name).contains f.name = true)
    (hf : UnivTcBudgetStepSoundL1.sfTcReachL1Fns.filter (fun g : Fn => g.name == f.name) = [f]) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hnd : ((sfLowerExtraSpecs sfBotCodeSpec).map (fun e => e.name)).Nodup := by
    unfold sfLowerExtraSpecs; decide
  have hHas := Env.Sat.has_of_noExit_false (Env.Sat.ofTable_self hnd) hmem rfl
  exact fun xs m Q X hs => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 (Ψ := sfBotCodeSpec) ro
    (fun _ _ _ _ _ _ _ _ _ h => h.elim) (qbe_reachL1_mem f hc hf)
    (sfMpzBoundLe_lift_asm
      (fun xs' m' Q' X' hs' => Or.inl (Or.inl (Or.inr (hHas xs' m' Q' X' hs')))) xs m Q X hs)

private theorem qbe_has_algE {f : Fn} {S : Spec f.as f.rs} (ro : RoState)
    (hmem : ⟨f.name, f.as, f.rs, S, false⟩ ∈ sfAlgExprExtraSpecs)
    (hc : (UnivTcBudgetStepSoundL1.sfTcReachL1Fns.map Fn.name).contains f.name = true)
    (hf : UnivTcBudgetStepSoundL1.sfTcReachL1Fns.filter (fun g : Fn => g.name == f.name) = [f]) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hnd : (sfAlgExprExtraSpecs.map (fun e => e.name)).Nodup := by
    unfold sfAlgExprExtraSpecs; decide
  have hHas := Env.Sat.has_of_noExit_false (Env.Sat.ofTable_self hnd) hmem rfl
  exact fun xs m Q X hs => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 (Ψ := sfBotCodeSpec) ro
    (fun _ _ _ _ _ _ _ _ _ h => h.elim) (qbe_reachL1_mem f hc hf)
    (sfMpzBoundLe_lift_full (sfAlgExpr_lift_full
      (fun xs' m' Q' X' hs' => Or.inr (hHas xs' m' Q' X' hs'))) xs m Q X hs)

private theorem qbe_bytes_snoc {p : BitVec 64} {bs : List UInt8} {b : BitVec 8}
    (hlen : bs.length + 1 ≤ 2 ^ 64) :
    (bytes p bs ⋆ cell (t := i8) (p + BitVec.ofNat 64 bs.length) b) =
      bytes p (bs ++ [b.toNat.toUInt8]) := by
  have hb : cell (t := i8) (p + BitVec.ofNat 64 bs.length) b =
      bytes (p + BitVec.ofNat 64 bs.length) [b.toNat.toUInt8] := by
    rw [FC.cell_i8_eq_bytes, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
    have hu : (b.toNat.toUInt8.toNat : Int) = (b.toNat : Int) := by simp [Nat.toUInt8]
    rw [← hu, toBytes_u8]
  rw [hb]; unfold bytes; exact (Mem.At_append_sep bs [b.toNat.toUInt8] p (by simp; omega)).symm

private theorem qbe_bytes_u64_at24 (p h : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 h) = cell64 (p + 24#64) h := rfl

private theorem qbe_packed_toUTF8 (spec : BitVec 64) (s : String)
    (h : lkQuotBytes (spec >>> 48#64).toNat (spec &&& 0xFFFFFFFF#64) = s.toUTF8.data.toList) :
    v2QuotPackedName .anonymous spec = lkStrName1 s :=
  congrArg (LkName.str .anonymous)
    (UnivAddDeclCoreWpQuotAst.packed_bytes_toUTF8 spec s h)

private theorem qbe_packed_a :
    v2QuotPackedName .anonymous (281479271678049 : BitVec 64) = lkStrName1 "a" :=
  qbe_packed_toUTF8 _ _ rfl
private theorem qbe_packed_b :
    v2QuotPackedName .anonymous (281479271678050 : BitVec 64) = lkStrName1 "b" :=
  qbe_packed_toUTF8 _ _ rfl
private theorem qbe_packed_f :
    v2QuotPackedName .anonymous (281479271678054 : BitVec 64) = lkStrName1 "f" :=
  qbe_packed_toUTF8 _ _ rfl
private theorem qbe_packed_q :
    v2QuotPackedName .anonymous (281479271678065 : BitVec 64) = lkStrName1 "q" :=
  qbe_packed_toUTF8 _ _ rfl
private theorem qbe_packed_r :
    v2QuotPackedName .anonymous (281479271678066 : BitVec 64) = lkStrName1 "r" :=
  qbe_packed_toUTF8 _ _ rfl
private theorem qbe_packed_mk :
    v2QuotPackedName .anonymous (562958543383405 : BitVec 64) = lkStrName1 "mk" :=
  qbe_packed_toUTF8 _ _ rfl
private theorem qbe_packed_alpha :
    v2QuotPackedName .anonymous (562954248434126 : BitVec 64) = lkStrName1 "α" :=
  qbe_packed_toUTF8 _ _ rfl
private theorem qbe_packed_beta :
    v2QuotPackedName .anonymous (562954248434382 : BitVec 64) = lkStrName1 "β" :=
  qbe_packed_toUTF8 _ _ rfl

/-! ## 1. Low-Level Exact-AST `v2HeapInv` Constructor Lifters -/

public section

@[expose] def v2ExprMkBvarExactSpec : Spec [i64, i64] [i64] :=
  fun (rt, idx, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (n : Nat) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧ LiveNatIn H idx n ∧ isTaggedScalar idx = true ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r (.bvar n) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2ExprMkAppExactSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, fn, arg, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (fnE argE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 R fn) arg) ∧ LkExtFramed ext F ∧
      LiveExprIn H fn fnE ∧ LiveExprIn H arg argE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r (.app fnE argE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2ExprMkForallExactSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, ty, body, bi, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmN : LkName) (tyE bdE : LkExpr)
      (biE : LkBinderInfo) (F : Mem 64 → Prop),
      bi = biE.toU8.setWidth 32 ∧
      v2HeapInv H (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body) ∧ LkExtFramed ext F ∧
      LiveNameIn H nm nmN ∧ LiveExprIn H ty tyE ∧ LiveExprIn H body bdE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r (.forallE nmN tyE bdE biE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotValMkExactSpec : Spec [i64, i64, i32] [i64] :=
  fun (rt, cvP, kind, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (cv : LkConstantVal) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 R cvP) ∧ LkExtFramed ext F ∧
      LkConstantVal.Realizes H LkPersistMap.empty cv cvP ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        (r ≠ 0#64 → LkQuotVal.Realizes H' LkPersistMap.empty ⟨cv, v2QuotKindOfU32 kind⟩ r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

theorem sfCanonΓL1_has_v2_expr_mk_bvar_exact (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_bvar" v2ExprMkBvarExactSpec := by
  rintro ⟨rt, idx, ⟨⟩⟩ m Q X ⟨H, ext, R, n, F, hInv, hFr, hn, hsc, hm, hQ⟩
  refine qbe_has_algE (f := lk_expr_mk_bvar) ro
    (by unfold sfAlgExprExtraSpecs; repeat (first | apply List.Mem.head | apply List.Mem.tail))
    (by t_kernel_rfl) (by t_kernel_rfl) (rt, idx, ()) m Q X ?_
  refine lkAlgLe_expr_mk_bvar hInv.1 hn hsc hm fun r H' m' hPin _ hSt' hm' hres => ?_
  have hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H' := hPin.1.to_on
  have hsm : n ≤ lkMaxSmallNat := by
    rcases hn with (⟨h1, _⟩ | ⟨_, e, _, _, _, _, _, hHp, _, _, _, _, _, _, _⟩) |
        ⟨_, _, _, _, hp, _⟩
    · exact h1
    · have hns := (hInv.1.1 idx e hHp).2; rw [hsc] at hns; cases hns
    · cases hp
  have hNb : UnivMpzBoundLeNats.LkExprNatsBound (.bvar n) := by
    dsimp [UnivMpzBoundLeNats.LkExprNatsBound]
    have hlt64 : n < 2 ^ 64 := by unfold lkMaxSmallNat at hsm; omega
    have h1 : limbLenNat n ≤ 1 := by
      unfold limbLenNat
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hlg : Nat.log2 n < 64 := (Nat.log2_lt hn0).mpr hlt64
        omega
    unfold lkMaxMpzLimbs; omega
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hInv.1.2.1
    (fun q hq => hInv.1.2.2.2.2.2.2.2 q hq) hInv.2 (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (v2OptAdd R r)) := by
    by_cases hr0 : r = 0#64
    · rw [hr0, qb_optAdd_0]; exact hBbase
    · rw [qb_optAdd_ne hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (UnivMpzBoundLeNats.liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
          trivial hNb)
  exact hQ r H' m' hle ⟨hSt', hB'⟩
    (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr (hres hr0)) hm'

theorem sfCanonΓL1_has_v2_expr_mk_app_exact (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_app" v2ExprMkAppExactSpec := by
  rintro ⟨rt, fn, arg, ⟨⟩⟩ m Q X ⟨H, ext, R, fnE, argE, F, hInv, hFr, hfn, harg, hm, hQ⟩
  refine qbe_has_lower (f := lk_expr_mk_app) ro
    (by unfold sfLowerExtraSpecs; repeat (first | apply List.Mem.head | apply List.Mem.tail))
    (by t_kernel_rfl) (by t_kernel_rfl) (rt, fn, arg, ()) m Q X ?_
  have hSub := v2HeapInv_strictSub hInv
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp (rcAdd1 (rcAdd1 R fn) arg))) H
      (lkHeapReachPart H (rcSupp (rcAdd1 (rcAdd1 R fn) arg))) :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have hfnNb := UnivMpzBoundLeNats.liveExprIn_to_natsBound hSub.2.1
    (liveExprIn_mono_on hLeSub (heapClosed_reach _ _)
      (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp; omega)) hfn)
  have hargNb := UnivMpzBoundLeNats.liveExprIn_to_natsBound hSub.2.1
    (liveExprIn_mono_on hLeSub (heapClosed_reach _ _)
      (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) harg)
  have hB0 : LkHeapMpzBoundWfOnReach H (rcSupp R) :=
    ⟨hInv.2.1, fun p o a s d ls c hr hp hpay =>
      hInv.2.2 p o a s d ls c (qb_reach_mono_rcAdd1 (qb_reach_mono_rcAdd1 hr)) hp hpay⟩
  have hLive0 : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
    hInv.1.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; unfold rcAdd1; split <;> split <;> omega)
  refine lkAlgLe_expr_mk_app hFr lkPinBase_empty (lkHeapPin_empty H) (fun _ => Nat.zero_le _)
    hInv.1 hfn harg hm fun r H' m' _ hle _ hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hInv.1.2.1 hLive0 hB0 (fun _ h => h)
    hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (v2OptAdd R r)) := by
    by_cases hr0 : r = 0#64
    · rw [hr0, qb_optAdd_0]; exact hBbase
    · rw [qb_optAdd_ne hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (UnivMpzBoundLeNats.liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2
          (hSt'.2.2.1 r _ (hres hr0).2).2 ⟨hfnNb, hargNb⟩)
  exact hQ r H' m' hle ⟨hSt', hB'⟩
    (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr (hres hr0).2) hm'

theorem sfCanonΓL1_has_v2_expr_mk_forall_exact (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_forall" v2ExprMkForallExactSpec := by
  rintro ⟨rt, nm, ty, body, bi, ⟨⟩⟩ m Q X
    ⟨H, ext, R, nmN, tyE, bdE, biE, F, rfl, hInv, hFr, hnm, hty, hbd, hm, hQ⟩
  refine qbe_has_algE (f := lk_expr_mk_forall) ro
    (by unfold sfAlgExprExtraSpecs; repeat (first | apply List.Mem.head | apply List.Mem.tail))
    (by t_kernel_rfl) (by t_kernel_rfl) (rt, nm, ty, body, biE.toU8.setWidth 32, ()) m Q X ?_
  have hSub := v2HeapInv_strictSub hInv
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body))) H
      (lkHeapReachPart H (rcSupp (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body))) :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have hnmNb := UnivMpzBoundLeNats.liveNameIn_to_natsBound hSub.2.1
    (liveNameIn_mono_on hLeSub (heapClosed_reach _ _)
      (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp; omega)) hnm)
  have htyNb := UnivMpzBoundLeNats.liveExprIn_to_natsBound hSub.2.1
    (liveExprIn_mono_on hLeSub (heapClosed_reach _ _)
      (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp; omega)) hty)
  have hbdNb := UnivMpzBoundLeNats.liveExprIn_to_natsBound hSub.2.1
    (liveExprIn_mono_on hLeSub (heapClosed_reach _ _)
      (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) hbd)
  have hB0 : LkHeapMpzBoundWfOnReach H (rcSupp R) :=
    ⟨hInv.2.1, fun p o a s d ls c hr hp hpay => hInv.2.2 p o a s d ls c
      (qb_reach_mono_rcAdd1 (qb_reach_mono_rcAdd1 (qb_reach_mono_rcAdd1 hr))) hp hpay⟩
  have hLive0 : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
    hInv.1.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; unfold rcAdd1; split <;> split <;> split <;> omega)
  refine lkAlgLe_expr_mk_binder true hFr lkPinBase_empty (lkHeapPin_empty H) (fun _ =>
    Nat.zero_le _) hInv.1 hnm hty hbd hm fun r H' m' _ hle _ hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hInv.1.2.1 hLive0 hB0 (fun _ h => h)
    hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (v2OptAdd R r)) := by
    by_cases hr0 : r = 0#64
    · rw [hr0, qb_optAdd_0]; exact hBbase
    · rw [qb_optAdd_ne hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (UnivMpzBoundLeNats.liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2
          (hSt'.2.2.1 r _ (hres hr0).2).2 ⟨hnmNb, htyNb, hbdNb⟩)
  exact hQ r H' m' hle ⟨hSt', hB'⟩
    (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr (hres hr0).2) hm'

theorem sfCanonΓL1_has_v2_quot_val_mk_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_val_mk" v2QuotValMkExactSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint8") rfl
  have hCore : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8]
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hD : List.Sublist [lk_quot_val_mk] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_val_mk") rfl
  have hSub : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8] ++
      [lk_quot_val_mk]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hD (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8]) (f := lk_quot_val_mk)
    hSub (by t_kernel_rfl) lk_quot_val_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_val_mk]; rintro ⟨rt, cvP, kind, ⟨⟩⟩ m Q ⟨H, ext, R, cv, F, hInv, hFr, hcv, hm, hQ⟩
  unfold Func.wp lk_quot_val_mk_body
  let qk : LkQuotKind := v2QuotKindOfU32 kind
  have hkb : (if kind.ule 3#32 then kind else 0#32).setWidth 8 = qk.toU8 := by
    dsimp only [qk, v2QuotKindOfU32]
    by_cases h1 : kind = 1#32; · subst h1; decide
    by_cases h2 : kind = 2#32; · subst h2; decide
    by_cases h3 : kind = 3#32; · subst h3; decide
    by_cases h0 : kind = 0#32; · subst h0; decide
    have hgt : 3 < kind.toNat := by
      have : kind.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq hz)
      have : kind.toNat ≠ 1 := fun hz => h1 (BitVec.eq_of_toNat_eq hz)
      have : kind.toNat ≠ 2 := fun hz => h2 (BitVec.eq_of_toNat_eq hz)
      have : kind.toNat ≠ 3 := fun hz => h3 (BitVec.eq_of_toNat_eq hz)
      omega
    have hule : kind.ule 3#32 = false := by simp [BitVec.ule]; omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, hule]; simp [LkQuotKind.toU8]
  have hMk := v2_mkCtorExt_step (rt := rt) (tag := 0) (objs := [cvP]) (drops := [cvP])
    (scBytes := [qk.toU8]) (by decide)
    (by simp only [List.length_cons, List.length_nil]; unfold lkMaxCtorNumObjs; decide) (by simp)
    (by simp only [List.length_cons, List.length_nil]
        unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize allocCap slabStride slabSizeToClass; decide)
    hFr (by simpa [UnivAlgExprWpBase.rcAddList] using hInv)
    (by simpa [UnivAlgExprWpBase.rcAddList] using hInv) hm fun r H' m' hres => by
      rcases hres with ⟨rfl, hle, hInv', hm'⟩ | ⟨hrNe, hsub, hInv', hC, _, hm'⟩
      · exact hQ 0#64 H' m' hle (by rwa [qb_optAdd_0]) (fun h => absurd rfl h) hm'
      · exact hQ r H' m' hsub.to_on (by rwa [qb_optAdd_ne hrNe])
          (fun _ => ⟨cvP, by simpa [UInt8.ofBitVec] using hC,
            lkConstantVal_realizes_mono hsub.to_lkHeapMono hcv⟩) hm'
  rcases hMk with ⟨regs, live, rm, R0, hmU, hOom, hOk⟩
  apply wp_call_of_spec; apply sfCanonΓL1_has_alloc_ctor_region ro hnd
  dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R0, hmU, fun p m1 hpost => ?_⟩
  rcases hpost with ⟨rfl, h1, hm1⟩ |
    ⟨regs', cap, hgeom, hp0, hpAl, hpNs, halLe, hcapEq, _, _, _, hpNone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply sfCanonΓL1_has_dec_extCore ro; dsimp only [vals, Arg.val]
      exact hOom m1 h1 hm1
  · change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt _ ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ array64 (p + 8#64) [1#64] ⋆
      region (p + 16#64) (cap - 16) ⋆ R0) m1 at hm1
    simp only [array64, sep_emp] at hm1
    have h24 : 24 ≤ cap := by
      unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize at halLe; simp at halLe; omega
    obtain ⟨oldB, hm1B⟩ := region_split_byte_q (p := p + 16#64) (n := cap - 16) (by omega)
      (by omega) (by fperm hm1)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply sfCanonΓL1_has_ctor_set ro hnd
      dsimp only [vals, Arg.val, lkCtorSetSpec]
      have hOff0 : p + 8#64 + (BitVec.setWidth 64 (0 : BitVec 32) <<< 3) = p + 8#64 := by
        change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
      refine ⟨1#64, _, by rw [hOff0]; fperm hm1B, fun m2 hm2 => ?_⟩
      refine wp_join_group (ts := [i32])
        (fun k' mJ => k'.1 = (if kind.ule 3#32 then kind else 0#32) ∧ mJ = m2)
        (by rintro _J ⟨k', ⟨⟩⟩ mJ ⟨rfl, rfl⟩
            apply wp_call_of_spec; apply sfCanonΓL1_has_ctor_set_u8 ro hnd
            dsimp only [vals, Arg.val, lkCtorSetU8Spec]
            have hOff8 : p + 8#64 + BitVec.setWidth 64 (8 : BitVec 32) = p + 16#64 := by
              rw [BitVec.add_assoc]; rfl
            refine ⟨oldB, _, by rw [hOff8]; fperm hm2, fun m3 hm3 => ?_⟩
            sym => fsteps; ftactic =>
              apply hOk p m3; refine ⟨regs', cap, hgeom, hp0, hpAl, hpNs, halLe, hcapEq, hpNone, ?_⟩
              rw [hkb, hOff0, hOff8,
                show p + 16#64 + 1#64 = p + 17#64 by rw [BitVec.add_assoc]; rfl,
                show cap - 16 - 1 = cap - 17 by omega] at hm3
              change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt _ ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ array64 (p + 8#64) [cvP] ⋆
                array (t := i8) (p + 16#64) [qk.toU8] ⋆ region (p + 17#64) (cap - 17) ⋆ R0) m3
              simp only [array64, array, sep_emp]
              fperm hm3)
        (by intro J hJ
            by_cases hule : kind.ule 3#32 = true
            · sym => fsteps; ftactic => exact ⟨by rw [ite_eq_left hule], rfl⟩
            · have hf : kind.ule 3#32 = false := Bool.eq_false_iff.mpr hule
              sym => fsteps; ftactic => exact ⟨by rw [ite_eq_right hule]; rfl, rfl⟩)

end

private theorem qbe_bvar_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hBVar : Γ.Has "lk_expr_mk_bvar" v2ExprMkBvarExactSpec)
    {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (n : Nat) (hn : n ≤ 4) (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2HeapInv H' (v2OptAdd R r) → v2OptExprEq H' r (.bvar n) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "lk_box" (.imm (BitVec.ofNat 64 n), ()) fun b =>
      .call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_bvar" (.var rt, .var b.1, ()) k) m := by
  apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
  apply wp_call_of_spec; apply hBVar; dsimp only [vals, Arg.val, v2ExprMkBvarExactSpec]
  have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 n)) = true := by
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have hlt : n ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
  exact ⟨H, ext, R, n, F, hInv, hFr, Or.inl (Or.inl ⟨hlt, rfl⟩), hsc, hm, hk⟩

private theorem qbe_sort0_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hSort : Γ.Has "lk_expr_mk_sort" v2ExprMkSortSpec)
    {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2HeapInv H' (v2OptAdd R r) → v2OptExprEq H' r (.sort .zero) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_sort" (.var rt, .imm 1#64, ()) k)
      m := by
  apply wp_call_of_spec; apply hSort; dsimp only [vals, Arg.val, v2ExprMkSortSpec]
  exact ⟨H, ext, R, .zero, F, v2HeapInv_add_scalar hInv (Or.inr (by decide)), hFr, rfl,
    by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide, hm,
    fun r H' m' hle hInv' hr hm' =>
      hk r H' m' hle hInv' (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr (hr hr0)) hm'⟩

private theorem qbe_inc_sort_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hSort : Γ.Has "lk_expr_mk_sort" v2ExprMkSortSpec)
    {rt lvl : BitVec 64} {lv : LkLevel} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F)
    (hlv : LiveLevelIn H lvl lv) (hdb : lv.DepthBounded) (hRlv : HeapReach H (rcSupp R) lvl)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2HeapInv H' (v2OptAdd R r) → v2OptExprEq H' r (.sort lv) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) "lk_inc" (.var lvl, ()) fun _ =>
      .call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_sort" (.var rt, .var lvl, ()) k) m := by
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine v2HeapInv_inc hInv (qb_live_of_reach hInv hRlv) (Or.inr (Or.inr hRlv)) hm
    fun m1 hle1 hInv1 hm1 => ?_
  let H1 := H.incAtN lvl 1
  apply wp_call_of_spec; apply hSort; dsimp only [vals, Arg.val, v2ExprMkSortSpec]
  refine ⟨H1, ext, R, lv, F, hInv1, hFr, liveLevelIn_mono hle1 hlv, hdb, hm1,
    fun r H2 m2 hle2 hInv2 hr hm2 => hk r H2 m2 (lkHeapLeOn_reach_trans hle1.to_on hle2)
      (by by_cases hr0 : r = 0#64
          · rw [hr0, qb_optAdd_0]; rwa [ite_eq_left hr0] at hInv2
          · rw [qb_optAdd_ne hr0]; rwa [ite_eq_right hr0] at hInv2)
      (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr (hr hr0)) hm2⟩

private theorem qbe_sort_owned_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hSort : Γ.Has "lk_expr_mk_sort" v2ExprMkSortSpec)
    {rt lvl : BitVec 64} {lv : LkLevel} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H (rcAdd1 R lvl)) (hFr : LkExtFramed ext F)
    (hlv : LiveLevelIn H lvl lv) (hdb : lv.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2HeapInv H' (v2OptAdd R r) → v2OptExprEq H' r (.sort lv) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_sort" (.var rt, .var lvl, ()) k)
      m := by
  apply wp_call_of_spec; apply hSort; dsimp only [vals, Arg.val, v2ExprMkSortSpec]
  exact ⟨H, ext, R, lv, F, hInv, hFr, hlv, hdb, hm, fun r H' m' hle hInv' hr hm' =>
    hk r H' m' hle
      (by by_cases hr0 : r = 0#64
          · rw [hr0, qb_optAdd_0]; rwa [ite_eq_left hr0] at hInv'
          · rw [qb_optAdd_ne hr0]; rwa [ite_eq_right hr0] at hInv')
      (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr (hr hr0)) hm'⟩

/-! ## 2. Exact-AST `lkQuotBuild_fns` Specs & `sfCanonΓL1` Lifters -/

public section

@[expose] def v2QuotMkNameExactSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pre, spec, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (vPre : LkName) (F : Mem 64 → Prop),
      LkQuotNameSpecOk spec ∧ v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H pre vPre ∧ (pre ≠ 1#64 → HeapReach H (rcSupp R) pre) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        (r ≠ 0#64 → LiveNameIn H' r (v2QuotPackedName vPre spec)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkAppExactSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, f, a, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (fE aE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H (v2OptAdd (v2OptAdd R f) a) ∧ LkExtFramed ext F ∧
      v2OptExprEq H f fE ∧ v2OptExprEq H a aE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r (.app fE aE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkApp2ExactSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, f, a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (fE aE bE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H (v2OptAdd (v2OptAdd (v2OptAdd R f) a) b) ∧ LkExtFramed ext F ∧
      v2OptExprEq H f fE ∧ v2OptExprEq H a aE ∧ v2OptExprEq H b bE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r (.app (.app fE aE) bE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkApp3ExactSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, f, a, b, c, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (fE aE bE cE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H (v2OptAdd (v2OptAdd (v2OptAdd (v2OptAdd R f) a) b) c) ∧ LkExtFramed ext F ∧
      v2OptExprEq H f fE ∧ v2OptExprEq H a aE ∧ v2OptExprEq H b bE ∧ v2OptExprEq H c cE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r (.app (.app (.app fE aE) bE) cE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkForallExactSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nmSpec, dom, body, bi, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (dE bE : LkExpr) (biE : LkBinderInfo)
      (F : Mem 64 → Prop),
      LkQuotNameSpecOk nmSpec ∧ bi = biE.toU8.setWidth 32 ∧
      v2HeapInv H (v2OptAdd (v2OptAdd R dom) body) ∧ LkExtFramed ext F ∧
      v2OptExprEq H dom dE ∧ v2OptExprEq H body bE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r (.forallE (v2QuotPackedName .anonymous nmSpec) dE bE biE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkConst1ExactSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nm, lvl, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmV : LkName) (lvV : LkLevel) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧ LiveNameIn H nm nmV ∧ LiveLevelIn H lvl lvV ∧
      lvV.DepthBounded ∧ HeapReach H (rcSupp R) nm ∧ HeapReach H (rcSupp R) lvl ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r (.const nmV [lvV]) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkRelTyExactSpec : Spec [i64] [i64] :=
  fun (rt, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r lkQuotRelTy →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkExpEqTyExactSpec : Spec [i64, i64] [i64] :=
  fun (rt, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (uV : LkName) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧ LiveNameIn H uNm uV ∧ HeapReach H (rcSupp R) uNm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r (lkExpectedEqType uV) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkExpEqReflTyExactSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmEq, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (uV : LkName) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H nmEq (lkStrName1 "Eq") ∧ LiveNameIn H uNm uV ∧
      HeapReach H (rcSupp R) nmEq ∧ HeapReach H (rcSupp R) uNm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r (lkExpectedEqReflType uV) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkTypeExactSpec : Spec [i64, i64] [i64] :=
  fun (rt, lvlU, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveLevelIn H lvlU (.param (lkStrName1 "u")) ∧ HeapReach H (rcSupp R) lvlU ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r lkQuotType →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkMkTypeExactSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmQ, lvlU, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H nmQ (lkStrName1 "Quot") ∧ LiveLevelIn H lvlU (.param (lkStrName1 "u")) ∧
      HeapReach H (rcSupp R) nmQ ∧ HeapReach H (rcSupp R) lvlU ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r lkQuotMkType →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkLiftSanityExactSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmEq, lvlV, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H nmEq (lkStrName1 "Eq") ∧ LiveLevelIn H lvlV (.param (lkStrName1 "v")) ∧
      HeapReach H (rcSupp R) nmEq ∧ HeapReach H (rcSupp R) lvlV ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r lkQuotLiftSanity →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkLiftTypeExactSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, nmEq, nmQ, lvlU, lvlV, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H nmEq (lkStrName1 "Eq") ∧ LiveNameIn H nmQ (lkStrName1 "Quot") ∧
      LiveLevelIn H lvlU (.param (lkStrName1 "u")) ∧ LiveLevelIn H lvlV (.param (lkStrName1 "v")) ∧
      HeapReach H (rcSupp R) nmEq ∧ HeapReach H (rcSupp R) nmQ ∧
      HeapReach H (rcSupp R) lvlU ∧ HeapReach H (rcSupp R) lvlV ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r lkQuotLiftType →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkIndTypeExactSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, nmQ, nmMk, lvlU, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H nmQ (lkStrName1 "Quot") ∧ LiveNameIn H nmMk (lkStrName2 "Quot" "mk") ∧
      LiveLevelIn H lvlU (.param (lkStrName1 "u")) ∧
      HeapReach H (rcSupp R) nmQ ∧ HeapReach H (rcSupp R) nmMk ∧ HeapReach H (rcSupp R) lvlU ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        v2OptExprEq H' r lkQuotIndType →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkCinfoExactSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, lps, ty, kind, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmV : LkName) (lpsV : List LkName)
      (tyE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H (v2OptAdd R ty) ∧ LkExtFramed ext F ∧
      LiveNameIn H nm nmV ∧ LiveLpsIn H lps lpsV ∧ v2OptExprEq H ty tyE ∧
      HeapReach H (rcSupp R) nm ∧ HeapReach H (rcSupp R) lps ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        (r ≠ 0#64 → LiveCInfoIn H' r (.quotInfo ⟨⟨nmV, lpsV, tyE⟩, v2QuotKindOfU32 kind⟩)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

end

private theorem qbe_quot_mk_name_tail (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pre s : BitVec 64} {H0 H1 : LkHeapMap} {ext : AllocMap} {R : Bag}
    {vPre : LkName} {strBs : List UInt8} {F : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]}
    (hle1 : H0 ⊆_heap H1) (hInv1 : v2HeapInv H1 (rcAdd1 R s)) (hFr : LkExtFramed ext F)
    (hPre1 : LiveNameIn H1 pre vPre) (hStr1 : LiveStrIn H1 s strBs)
    (hRPre : pre ≠ 1#64 → HeapReach H0 (rcSupp R) pre)
    (hmTZ1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F) m1)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' → v2HeapInv H' (v2OptAdd R r) →
      (r ≠ 0#64 → LiveNameIn H' r (.str vPre strBs)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
      (.call (as := [i64]) (bs := []) "lk_inc" (.var pre, ()) fun _ =>
       .call (as := [i64, i64, i64]) (bs := [i64]) "lk_name_mk_str"
         (.var rt, .var pre, .var s, ()) fun p => .ret (.var p.1, ())) m1 := by
  have hPreLive : LkLiveObjAtH H1 pre := by
    by_cases hp1 : pre = 1#64
    · subst hp1; exact Or.inr (Or.inl (by decide))
    · exact qb_live_of_reach hInv1 (qb_reach_mono_rcAdd1 (qb_reach_le hle1.to_on (hRPre hp1)))
  have hPreReach : pre = 0#64 ∨ isTaggedScalar pre = true ∨
      HeapReach H1 (rcSupp (rcAdd1 R s)) pre := by
    by_cases hp1 : pre = 1#64
    · subst hp1; exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inr (qb_reach_mono_rcAdd1 (qb_reach_le hle1.to_on (hRPre hp1))))
  apply wp_call_of_spec; apply sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
  refine v2HeapInv_inc hInv1 hPreLive hPreReach hmTZ1 fun m2 hle2 hInv2 hm2 => ?_
  let H2 : LkHeapMap := LkHeapMap.incAtN H1 pre 1
  apply wp_call_of_spec; apply UnivArenaDriverWpBase.sfCanonΓL1_has_name_mk_str_ext ro hnd
  dsimp only [vals, Arg.val, lkNameMkStrExtSpec]
  have hPre2 : LiveNameIn H2 pre vPre := liveNameIn_mono hle2 hPre1
  have hStr2 : LiveStrIn H2 s strBs := by
    rcases hStr1 with ⟨h1, h2, h3, ⟨o, sz, ac, ul, ho, htg, hpy, hlen⟩ | ⟨_, _, _, _, hp, _⟩⟩
    · obtain ⟨o2, ho2, hpy2, htg2, _, _⟩ := hle2 s o trivial ho
      exact ⟨h1, h2, h3, Or.inl ⟨o2, sz, ac, ul, ho2, htg2 ▸ htg, hpy2.trans hpy, hlen⟩⟩
    · cases hp
  obtain ⟨regs2, live2, rm2, R2, hmU2, _, hKeep2, hIns2⟩ := lkTwoZoneExt_unpack_mh hm2
  have hinvL2 := lkTwoZoneExt_to_liveHeapInv hm2 hInv2.1.2.2.2.2.2.1
  have hmPre2 : lkNameHashAt pre vPre.hash m2 := by
    unfold lkNameHashAt
    cases vPre with
    | anonymous => rw [hPre2]; rw [ite_eq_left (by decide)]; rfl
    | str pa pb =>
      rcases hPre2 with ⟨pp, sp, hc, _, _⟩
      rw [ite_eq_right (by rw [hc.2.1]; decide)]
      obtain ⟨hdr, R0, _, _, _, hmC⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinvL2 hc
      have hCell24 : bytes (pre + BitVec.ofNat 64 (8 + [pp, sp].length * 8))
          (scalarToBytes i64 (LkName.str pa pb).hash) =
          cell64 (pre + 24#64) (LkName.str pa pb).hash :=
        qbe_bytes_u64_at24 pre (LkName.str pa pb).hash
      rw [hCell24] at hmC; exact ⟨_, by fperm hmC⟩
    | num pa pb =>
      rcases hPre2 with ⟨pp, sp, hc, _, _⟩
      rw [ite_eq_right (by rw [hc.2.1]; decide)]
      obtain ⟨hdr, R0, _, _, _, hmC⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinvL2 hc
      have hCell24 : bytes (pre + BitVec.ofNat 64 (8 + [pp, sp].length * 8))
          (scalarToBytes i64 (LkName.num pa pb).hash) =
          cell64 (pre + 24#64) (LkName.num pa pb).hash :=
        qbe_bytes_u64_at24 pre (LkName.num pa pb).hash
      rw [hCell24] at hmC; exact ⟨_, by fperm hmC⟩
  have hmStr2 : Core.ProofsNameLevelCtors.lkStringMemAt s strBs m2 :=
    UnivTcCicEnvWpBase.liveStrIn_to_lkStringMemAt hinvL2 hStr2
  refine ⟨vPre.hash, strBs, regs2, live2, rm2, R2, hmPre2, hmStr2, hmU2,
    fun m3 _ hm3 => ?_, fun p m3 hok => ?_⟩
  · have hm3TZ := hKeep2 regs2 m3 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm3
    refine v2HeapInv_dec hFr hInv2 hm3TZ fun _ H3 m4 hle3 _ hInv3 hm4 =>
      v2HeapInv_dec hFr hInv3 hm4 fun _ H4 m5 hle4 _ hInv4 hm5 => by
        dsimp only [wp, vals, Arg.val]
        exact hQ 0#64 H4 m5 (lkHeapLeOn_reach_trans hle1.to_on (lkHeapLeOn_reach_trans
          hle2.to_on (lkHeapLeOn_reach_trans (hle3.anti fun _ hr => qb_reach_mono_rcAdd1 hr)
            hle4)))
          (by rwa [qb_optAdd_0]) (fun h => absurd rfl h) hm5
  · rcases hok with ⟨regs3, cap3, hgeom3, hp0, hpAl, hpNs, hal3, hcap3, hpNone, hm3⟩
    have hcap3Eq : cap3 = 32 := by
      rw [hcap3]; unfold allocCap slabStride slabSizeToClass; decide
    let nmOut : LkName := .str vPre strBs
    let eo3 : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 2 8, cap := cap3
        pay := .ctor [pre, s] (scalarToBytes i64 nmOut.hash) }
    have h8 : (scalarToBytes i64 nmOut.hash).length = 8 := by
      unfold scalarToBytes; rw [Int.toBytes_length]; rfl
    have hwf3 : eo3.pay.Wf eo3.hdr eo3.cap := by
      dsimp only [eo3, LkObjPayload.Wf, lkMkCtorHdr]
      refine ⟨by unfold lkMaxCtorTag; decide, rfl,
        by simp only [List.length_cons, List.length_nil]; unfold lkMaxCtorNumObjs; decide,
        by rw [h8]; simp only [List.length_cons, List.length_nil]; omega, by omega⟩
    have hNmHash : nmOut.hash = lkMixHash vPre.hash (lkHashStrBytes strBs 11#64) := rfl
    have hCell24 : bytes (p + BitVec.ofNat 64 (8 + [pre, s].length * 8))
        (scalarToBytes i64 nmOut.hash) =
        cell64 (p + 24#64) (lkMixHash vPre.hash (lkHashStrBytes strBs 11#64)) :=
      hNmHash ▸ qbe_bytes_u64_at24 p nmOut.hash
    have hm3P : (MultiHeapInv rt regs3 (AllocMap.insert live2 p cap3) ⋆
        lkRtMetaMem rt { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo3.hdr ⋆ eo3.pay.atPtr p cap3 ⋆ R2) m3 := by
      dsimp only [eo3, LkObjPayload.atPtr]
      rw [hCell24, h8]
      simp only [array64, sep_emp, List.length_cons, List.length_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
      fperm hm3
    obtain ⟨hHnone3, hmTZ3⟩ := hIns2 p cap3 regs3 m3 eo3.hdr eo3.pay hgeom3 hp0 hpAl hpNs
      (by dsimp only [eo3, lkMkCtorHdr]; decide) hpNone hwf3 rfl hm3P
    have hInv2L : v2HeapInv H2 (UnivAlgExprWpBase.rcAddList R [pre, s]) :=
      v2HeapInv_weaken (fun q => by
        simp only [UnivAlgExprWpBase.rcAddList, qb_rcAdd1_eq]; omega) hInv2
    have hch3 : ∀ c ∈ [pre, s], LkLiveObjAtH H2 c := fun c hc =>
      hInv2L.1.2.2.2.2.2.2.2 c (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;>
          (simp only [UnivAlgExprWpBase.rcAddList, rcSupp, qb_rcAdd1_eq, ↓reduceIte]; omega))
    have hcs32 : (lkMkCtorHdr 1 2 8).csSz.toNat = 32 := by
      unfold lkMkCtorHdr lkCtorAlignedSize lkAlign8 lkCtorRawSize; decide
    have hNotExpr : ∀ e : LkExpr, LiveExprIn (LkHeapMap.insert H2 p eo3) p e → False := by
      intro e he
      have htg1 : (lkMkCtorHdr 1 2 8).tag.toNat = 1 := by unfold lkMkCtorHdr; decide
      have hpay1 : eo3.pay = .ctor [pre, s] (scalarToBytes i64 nmOut.hash) := rfl
      have hchk : ∀ {t : Nat} {os : List (BitVec 64)} {sc : List UInt8},
          LkTwoZoneCtor (LkHeapMap.insert H2 p eo3) LkPersistMap.empty p t os sc →
          (t ≠ 1 ∨ os.length ≠ 2) → False := by
        intro t os sc hc hbad
        rcases hc with ⟨_, _, ⟨o', ho', htg, _, hpay⟩ | ⟨_, hp', _⟩⟩
        · rw [lkHeapMap_insert_self] at ho'; injection ho' with ho'; subst ho'
          change (lkMkCtorHdr 1 2 8).tag.toNat = t at htg
          rw [htg1] at htg; rw [hpay1] at hpay; injection hpay with hos _
          rcases hbad with ht | hl
          · exact ht htg.symm
          · exact hl (by rw [← hos]; rfl)
        · cases hp'
      cases e with
      | bvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, hc, _⟩; exact hchk hc (Or.inl (by decide))
      | fvar _ =>
        rcases he with ⟨_, hc, _⟩; exact hchk hc (Or.inr (by simp))
      | const _ _ | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, hc, _⟩; exact hchk hc (Or.inl (by decide))
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩; exact hchk hc (Or.inl (by decide))
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, hc, _⟩; exact hchk hc (Or.inl (by decide))
    have ⟨hle3, hInv3⟩ := v2HeapInv_insert_fresh_steal (eo := eo3) hInv2L hp0 hpNs
      hHnone3 rfl rfl (fun _ _ _ _ _ h => by cases h)
      (fun os sc hp => by
        cases hp; dsimp only [eo3]
        rw [h8]; simp only [List.length_cons, List.length_nil]
        exact ⟨by omega, by omega⟩)
      hch3 (fun e he => False.elim (hNotExpr e he))
    have hC3 : LkTwoZoneCtor (LkHeapMap.insert H2 p eo3) LkPersistMap.empty p 1 [pre, s]
        (scalarToBytes i64 nmOut.hash) :=
      ⟨hp0, hpNs, Or.inl ⟨eo3, lkHeapMap_insert_self _ _ _, rfl, rfl, rfl⟩⟩
    dsimp only [wp, vals, Arg.val]
    exact hQ p (LkHeapMap.insert H2 p eo3) m3
      (lkHeapLeOn_reach_trans hle1.to_on (lkHeapLeOn_reach_trans hle2.to_on hle3.to_on))
      (by rwa [qb_optAdd_ne hp0])
      (fun _ => ⟨pre, s, hC3, liveNameIn_mono hle3 hPre2, by
        rcases hStr2 with ⟨h1, h2, h3, ⟨o, sz, ac, ul, ho, htg, hpy, hlen⟩ | ⟨_, _, _, _, hp, _⟩⟩
        · obtain ⟨o3, ho3, hpy3, htg3, _, _⟩ := hle3 s o trivial ho
          exact ⟨h1, h2, h3, Or.inl ⟨o3, sz, ac, ul, ho3, htg3 ▸ htg, hpy3.trans hpy, hlen⟩⟩
        · cases hp⟩)
      hmTZ3

public section

theorem sfCanonΓL1_has_v2_quot_mk_name_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_name" v2QuotMkNameExactSpec := by
  have hSub := qb_sub_q [lk_inc, lk_alloc_string, lk_name_mk_str] [] [] lk_quot_mk_name
    (qb_sub_core
      (list_sublist_of_filter_eq_lt (fun f : Fn =>
        f.name == "lk_inc" || f.name == "lk_alloc_string") rfl)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_name_mk_str") rfl)
      (List.nil_sublist _) (List.nil_sublist _))
    (List.nil_sublist _) (list_sublist_of_filter_eq_lt (fun f : Fn =>
      f.name == "lk_quot_mk_name") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_inc, lk_alloc_string, lk_name_mk_str])
    (f := lk_quot_mk_name) hSub (by t_kernel_rfl) lk_quot_mk_name_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_name]; rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q
    ⟨H, ext, R, vPre, F, hSpOk, hInv, hFr, hPre, hRPre, hm, hQ⟩
  unfold Func.wp lk_quot_mk_name_body
  rcases hSpOk with ⟨hblLe, hulen⟩
  let blen := spec >>> 48#64
  let ulen := (spec >>> 32#64) &&& 0xFFFF#64
  let rawB := spec &&& 0xFFFFFFFF#64
  have hblNat : blen.toNat ≤ 4 := hblLe
  have hblGt4 : (4#64).ult blen = false := by
    simp only [BitVec.ult, show (4#64 : BitVec 64).toNat = 4 from rfl]
    exact decide_eq_false (by omega)
  have hblP1 : (blen + 1#64).toNat = blen.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hszOk : ¬ ((blen + 1#64).toNat = 0 ∨ (blen + 1#64).toNat < (blen + 1#64).toNat ∨
      0x10000000 < (blen + 1#64).toNat) := by omega
  have hAllocStr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_alloc_string" lkAllocStringSpec :=
    sfCanonΓL1_has_rtCore ro hnd (f := lk_alloc_string)
      (by simp [sfRtObjLive_fns, sfHmapPsetLive_fns]) rfl rfl rfl
      (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val, lkAllocStringSpec]
    rw [ite_eq_right (by dsimp only [blen] at hszOk; exact hszOk)]
    refine ⟨regs, live, rm, R0, hmU, fun s mA hres => ?_⟩
    rcases hres with ⟨rfl, _, hmA⟩ |
      ⟨regs', cap, hgeom, hsNe, hsAl, hsNs, hcapLe, hcapAc, _, _, hsFit, hnone, hmA⟩
    · sym => fsteps; ftactic =>
        exact hQ 0#64 H mA (LkHeapLeOn.refl _ H) (by rwa [qb_optAdd_0]) (fun h => absurd rfl h)
          (hKeep regs mA ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hmA)
    · have hlenSub : (blen + 1#64).toNat - 1 = blen.toNat := by omega
      change (MultiHeapInv rt regs' (AllocMap.insert live s cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        cell64 (s + 8#64) (blen + 1#64) ⋆ cell64 (s + 16#64) (blen + 1#64) ⋆
        cell64 (s + 24#64) ulen ⋆ region (s + 32#64) ((blen + 1#64).toNat - 1) ⋆
        cell (t := i8) (s + 32#64 + BitVec.ofNat 64 ((blen + 1#64).toNat - 1)) 0#8 ⋆
        region (s + BitVec.ofNat 64 (32 + (blen + 1#64).toNat))
          (cap - (32 + (blen + 1#64).toNat)) ⋆ R0) mA at hmA
      rw [hlenSub] at hmA
      let Frest : Mem 64 → Prop :=
        MultiHeapInv rt regs' (AllocMap.insert live s cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        cell64 (s + 8#64) (blen + 1#64) ⋆ cell64 (s + 16#64) (blen + 1#64) ⋆
        cell64 (s + 24#64) ulen ⋆ cell (t := i8) (s + 32#64 + BitVec.ofNat 64 blen.toNat) 0#8 ⋆
        region (s + BitVec.ofNat 64 (32 + (blen + 1#64).toNat))
          (cap - (32 + (blen + 1#64).toNat)) ⋆ R0
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => blen.toNat - i.toNat) (fun i => i.toNat ≤ blen.toNat)
          (fun i => bytes (s + 32#64) (lkQuotBytes i.toNat rawB) ⋆
            region (s + 32#64 + i) (blen.toNat - i.toNat)) Frest
          (fun _L hL => hL 0#64 mA (Nat.zero_le _) (by
            rw [show (0#64 : BitVec 64).toNat = 0 from rfl, show lkQuotBytes 0 rawB = [] from rfl,
              bytes_nil, Nat.sub_zero, BitVec.add_zero]
            dsimp only [Frest]; fperm hmA))
          fun _L i mI hiLe hmI ih => ?_
        dsimp only [Blocks.get]
        by_cases hilt : i.toNat < blen.toNat
        · have hultI : i.ult blen = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          obtain ⟨oldB, hmSplit⟩ := region_split_byte_q (p := s + 32#64 + i) (m := mI)
            (n := blen.toNat - i.toNat) (by omega) (by omega) (by fperm hmI)
          clear hmI; sym =>
            fsteps
            · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
            · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
            · ftactic =>
                rename_i m3 hm3
                have h3 : (i <<< (3 : BitVec 64)).toNat = i.toNat * 8 := by
                  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                    show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
                    show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
                have hsh : ((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8 =
                    ((rawB >>> (i.toNat * 8)) &&& 255#64).setWidth 8 := by
                  rw [BitVec.ushiftRight_eq', h3]
                have hpackStep : lkQuotBytes (i.toNat + 1) rawB =
                    lkQuotBytes i.toNat rawB ++
                    [(((rawB >>> (i <<<
                      (3 : BitVec 64))) &&& 255#64).setWidth 8).toNat.toUInt8] := by
                  unfold lkQuotBytes; rw [List.range_succ, List.map_append, List.map_singleton, hsh]
                  congr 2
                  have hlt : ((rawB >>> (i.toNat * 8)) &&& 255#64).toNat < 256 := by
                    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
                have hlenP : (lkQuotBytes i.toNat rawB).length = i.toNat := by simp [lkQuotBytes]
                have hsn := qbe_bytes_snoc (p := s + 32#64) (bs := lkQuotBytes i.toNat rawB)
                  (b := ((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8) (by omega)
                rw [hlenP, show BitVec.ofNat 64 i.toNat = i by simp] at hsn
                rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1, hpackStep, ← hsn,
                  show s + 32#64 + (i + 1#64) = s + 32#64 + i + 1#64 by rw [← BitVec.add_assoc],
                  show blen.toNat - (i.toNat + 1) = blen.toNat - i.toNat - 1 by omega]
                have hshMod : (rawB >>> (i <<< (3 : BitVec 64))) =
                    rawB >>> ((i <<< (3 : BitVec 64)).toNat % 64) := by
                  rw [BitVec.ushiftRight_eq', h3, Nat.mod_eq_of_lt (by omega)]
                rw [hshMod]; dsimp only [rawB, Frest, blen] at hm3 ⊢; fperm hm3
        · have hiEq : i.toNat = blen.toNat := by omega
          have hultI : i.ult blen = false := by simp [BitVec.ult, hilt]
          clear ih
          rw [hiEq, Nat.sub_self, region_zero, sep_emp] at hmI
          dsimp only [Frest] at hmI
          rw [show BitVec.ofNat 64 blen.toNat = blen by simp] at hmI
          sym => fsteps_nogrp; ftactic =>
            rename_i mS hmS
            let strBs := lkQuotBytes blen.toNat rawB
            have hlenBs : strBs.length = blen.toNat := by simp [strBs, lkQuotBytes]
            let eo : LkHeapObj :=
              { hdr := lkMkStringHdr, cap := cap
                pay := .string (blen.toNat + 1) (blen.toNat + 1) ulen.toNat (strBs ++ [0]) }
            have hsn0 := qbe_bytes_snoc (p := s + 32#64) (bs := strBs) (b := 0#8) (by omega)
            rw [hlenBs, show BitVec.ofNat 64 blen.toNat = blen by simp,
              show (0#8 : BitVec 8).toNat.toUInt8 = 0 by decide] at hsn0
            have hlenS1 : (strBs ++ [0]).length = blen.toNat + 1 := by simp [hlenBs]
            have hmPay : (MultiHeapInv rt regs' (AllocMap.insert live s cap) ⋆
                lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
                LeanObjHdr.bytesRep.atPtr s eo.hdr ⋆ eo.pay.atPtr s cap ⋆ R0) mS := by
              dsimp only [eo, LkObjPayload.atPtr]
              rw [hlenS1, ← hblP1,
                show BitVec.ofNat 64 (blen + 1#64).toNat = blen + 1#64 from
                  BitVec.eq_of_toNat_eq (by simp),
                show BitVec.ofNat 64 ulen.toNat = ulen from
                  BitVec.eq_of_toNat_eq (by simp), ← hsn0]
              fperm hmS
            have hcapLe' : 32 + (blen.toNat + 1) ≤ cap := by
              change 32 + (blen + 1#64).toNat ≤ cap at hcapLe
              omega
            have hwfEo : eo.pay.Wf eo.hdr eo.cap := by
              dsimp only [eo, LkObjPayload.Wf, lkMkStringHdr]
              refine ⟨rfl, by simp, le_refl _, by omega, by omega, by omega⟩
            obtain ⟨hHnone, hmTZ1⟩ := hIns s cap regs' mS eo.hdr eo.pay hgeom hsNe hsAl hsNs
              (by dsimp only [eo, lkMkStringHdr]; decide) hnone hwfEo rfl hmPay
            have hInv0 : v2HeapInv H (UnivAlgExprWpBase.rcAddList R []) := by
              simpa [UnivAlgExprWpBase.rcAddList] using hInv
            have ⟨hle1, hInv1⟩ := v2HeapInv_insert_fresh_steal (eo := eo) hInv0 hsNe hsNs hHnone
              rfl rfl (fun _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
              (fun _ h => by cases h) (fun e he => by
                cases e with
                | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
                  rcases he with ⟨_, ⟨_, _, ⟨o', ho', _, _, hp⟩ | ⟨_, h, _⟩⟩, _⟩
                  · rw [lkHeapMap_insert_self] at ho'; cases ho'; cases hp
                  · cases h
                | const _ _ | app _ _ | mdata _ _ =>
                  rcases he with ⟨_, _, ⟨_, _, ⟨o', ho', _, _, hp⟩ | ⟨_, h, _⟩⟩, _⟩
                  · rw [lkHeapMap_insert_self] at ho'; cases ho'; cases hp
                  · cases h
                | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
                  rcases he with ⟨_, _, _, ⟨_, _, ⟨o', ho', _, _, hp⟩ | ⟨_, h, _⟩⟩, _⟩
                  · rw [lkHeapMap_insert_self] at ho'; cases ho'; cases hp
                  · cases h
                | letE _ _ _ _ _ =>
                  rcases he with ⟨_, _, _, _, ⟨_, _, ⟨o', ho', _, _, hp⟩ | ⟨_, h, _⟩⟩, _⟩
                  · rw [lkHeapMap_insert_self] at ho'; cases ho'; cases hp
                  · cases h)
            let H1 : LkHeapMap := LkHeapMap.insert H s eo
            have hStr1 : LiveStrIn H1 s strBs :=
              ⟨hsNe, hsNs, by omega, Or.inl ⟨eo, blen.toNat + 1, blen.toNat + 1, ulen.toNat,
                lkHeapMap_insert_self H s eo, rfl, rfl, by omega⟩⟩
            exact qbe_quot_mk_name_tail ro hnd hle1 hInv1 hFr (liveNameIn_mono hle1 hPre) hStr1
              hRPre hmTZ1 hQ

theorem sfCanonΓL1_has_v2_quot_mk_app_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_app" v2QuotMkAppExactSpec := by
  have hSub := qb_sub_q [lk_dec, lk_expr_mk_app] [] [] lk_quot_mk_app
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_dec") rfl)
      (List.nil_sublist _) (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_app") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_expr_mk_app]) (f := lk_quot_mk_app)
    hSub (by t_kernel_rfl) lk_quot_mk_app_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_app]; rintro ⟨rt, f, a, ⟨⟩⟩ m Q
    ⟨H, ext, R, fE, aE, F, hInv, hFr, hf, ha, hm, hQ⟩
  unfold Func.wp lk_quot_mk_app_body
  by_cases h0 : f = 0#64 ∨ a = 0#64
  · have hDec := sfCanonΓL1_has_dec_extCore ro
    have hNull : wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
        (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var f, ()) fun _ =>
         .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var a, ()) fun _ =>
         .ret (.imm 0#64, ())) m := by
      have hInvS : v2HeapInv H (v2OptAdd (v2OptAdd R a) f) :=
        v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv
      refine qb_v2_decOpt hDec hFr hInvS hm fun _ H1 m1 hle1 hInv1 hm1 =>
        qb_v2_decOpt hDec hFr hInv1 hm1 fun _ H2 m2 hle2 hInv2 hm2 => by
          c0_hsteps
          exact hQ 0#64 H2 m2 (lkHeapLeOn_reach_trans
            (hle1.anti fun _ hr => qb_reach_mono_optAdd hr) hle2)
            (by rwa [qb_optAdd_0]) (Or.inl rfl) hm2
    rcases h0 with rfl | rfl
    · c0_hsteps; exact hNull
    · by_cases hf0 : f = 0#64 <;> (try subst hf0) <;> (c0_hsteps; exact hNull)
  · have ⟨hfNe, haNe⟩ := not_or.mp h0
    rcases hf with h1 | hfE; · exact absurd h1 hfNe
    rcases ha with h1 | haE; · exact absurd h1 haNe
    rw [qb_optAdd_ne haNe, qb_optAdd_ne hfNe] at hInv
    c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_v2_expr_mk_app_exact ro
    dsimp only [vals, Arg.val, v2ExprMkAppExactSpec]
    exact ⟨H, ext, R, fE, aE, F, hInv, hFr, hfE, haE, hm, hQ⟩

theorem sfCanonΓL1_has_v2_quot_mk_app2_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_app2" v2QuotMkApp2ExactSpec := by
  have hSub := qb_sub_q [] [] [lk_quot_mk_app] lk_quot_mk_app2
    (List.nil_sublist _) (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt
      (fun f : Fn => f.name == "lk_quot_mk_app" || f.name == "lk_quot_mk_app2") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_app]) (f := lk_quot_mk_app2)
    hSub (by t_kernel_rfl) lk_quot_mk_app2_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_app2]; rintro ⟨rt, f, a, b, ⟨⟩⟩ m Q
    ⟨H, ext, R, fE, aE, bE, F, hInv, hFr, hf, ha, hb, hm, hQ⟩
  unfold Func.wp lk_quot_mk_app2_body
  have hApp := sfCanonΓL1_has_v2_quot_mk_app_exact ro hnd
  have hInv1 : v2HeapInv H (v2OptAdd (v2OptAdd (v2OptAdd R b) f) a) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppExactSpec]
  refine ⟨H, ext, v2OptAdd R b, fE, aE, F, hInv1, hFr, hf, ha, hm,
    fun fa H1 m1 hle1 hInv2 hfa hm1 => ?_⟩
  have hInv2' : v2HeapInv H1 (v2OptAdd (v2OptAdd R fa) b) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv2
  have hb1 : v2OptExprEq H1 b bE := v2OptExprEq_mono hle1 (fun hne => by
    rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppExactSpec]
  exact ⟨H1, ext, R, .app fE aE, bE, F, hInv2', hFr, hfa, hb1, hm1,
    fun r H2 m2 hle2 hInv3 hr hm2 => hQ r H2 m2
      (lkHeapLeOn_reach_trans (hle1.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle2)
      hInv3 hr hm2⟩

theorem sfCanonΓL1_has_v2_quot_mk_app3_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_app3" v2QuotMkApp3ExactSpec := by
  have hSub := qb_sub_q [] [] [lk_quot_mk_app, lk_quot_mk_app2] lk_quot_mk_app3
    (List.nil_sublist _) (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app" ||
      f.name == "lk_quot_mk_app2" || f.name == "lk_quot_mk_app3") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_app, lk_quot_mk_app2])
    (f := lk_quot_mk_app3) hSub (by t_kernel_rfl) lk_quot_mk_app3_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_app3]; rintro ⟨rt, f, a, b, c, ⟨⟩⟩ m Q
    ⟨H, ext, R, fE, aE, bE, cE, F, hInv, hFr, hf, ha, hb, hc, hm, hQ⟩
  unfold Func.wp lk_quot_mk_app3_body
  have hInv1 : v2HeapInv H (v2OptAdd (v2OptAdd (v2OptAdd (v2OptAdd R c) f) a) b) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app2_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp2ExactSpec]
  refine ⟨H, ext, v2OptAdd R c, fE, aE, bE, F, hInv1, hFr, hf, ha, hb, hm,
    fun fab H1 m1 hle1 hInv2 hfab hm1 => ?_⟩
  have hInv2' : v2HeapInv H1 (v2OptAdd (v2OptAdd R fab) c) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv2
  have hc1 : v2OptExprEq H1 c cE := v2OptExprEq_mono hle1 (fun hne => by
    rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hc
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkAppExactSpec]
  exact ⟨H1, ext, R, .app (.app fE aE) bE, cE, F, hInv2', hFr, hfab, hc1, hm1,
    fun r H2 m2 hle2 hInv3 hr hm2 => hQ r H2 m2
      (lkHeapLeOn_reach_trans (hle1.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle2)
      hInv3 hr hm2⟩

theorem sfCanonΓL1_has_v2_quot_mk_forall_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_forall" v2QuotMkForallExactSpec := by
  have hSub := qb_sub_q [lk_dec, lk_expr_mk_forall] [] [lk_quot_mk_name] lk_quot_mk_forall
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_dec") rfl)
      (List.nil_sublist _) (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_forall") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt
      (fun f : Fn => f.name == "lk_quot_mk_name" || f.name == "lk_quot_mk_forall") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_expr_mk_forall, lk_quot_mk_name])
    (f := lk_quot_mk_forall) hSub (by t_kernel_rfl) lk_quot_mk_forall_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_forall]; rintro ⟨rt, nmSpec, dom, body, bi, ⟨⟩⟩ m Q
    ⟨H, ext, R, dE, bE, biE, F, hSpOk, hbiEq, hInv, hFr, hdom, hbody, hm, hQ⟩
  unfold Func.wp lk_quot_mk_forall_body
  have hDec := sfCanonΓL1_has_dec_extCore ro
  by_cases h0 : dom = 0#64 ∨ body = 0#64
  · have hNull : wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
        (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var dom, ()) fun _ =>
         .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var body, ()) fun _ =>
         .ret (.imm 0#64, ())) m := by
      have hInvS : v2HeapInv H (v2OptAdd (v2OptAdd R body) dom) :=
        v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv
      refine qb_v2_decOpt hDec hFr hInvS hm fun _ H1 m1 hle1 hInv1 hm1 =>
        qb_v2_decOpt hDec hFr hInv1 hm1 fun _ H2 m2 hle2 hInv2 hm2 => by
          c0_hsteps
          exact hQ 0#64 H2 m2 (lkHeapLeOn_reach_trans
            (hle1.anti fun _ hr => qb_reach_mono_optAdd hr) hle2)
            (by rwa [qb_optAdd_0]) (Or.inl rfl) hm2
    rcases h0 with rfl | rfl
    · c0_hsteps; exact hNull
    · by_cases hd0 : dom = 0#64 <;> (try subst hd0) <;> (c0_hsteps; exact hNull)
  · have ⟨hdNe, hbNe⟩ := not_or.mp h0
    rcases hdom with h1 | hdE; · exact absurd h1 hdNe
    rcases hbody with h1 | hbE; · exact absurd h1 hbNe
    rw [qb_optAdd_ne hbNe, qb_optAdd_ne hdNe] at hInv
    c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_name_exact ro hnd
    dsimp only [vals, Arg.val, v2QuotMkNameExactSpec]
    refine ⟨H, ext, rcAdd1 (rcAdd1 R dom) body, .anonymous, F, hSpOk, hInv, hFr, rfl,
      fun h => absurd rfl h, hm, fun nm H1 m1 hle1 hInv1 hnm hm1 => ?_⟩
    by_cases hnm0 : nm = 0#64
    · subst hnm0; rw [qb_optAdd_0] at hInv1
      c0_hsteps
      have hInv1S : v2HeapInv H1 (v2OptAdd (v2OptAdd R body) dom) := by
        rw [qb_optAdd_ne hbNe, qb_optAdd_ne hdNe]
        exact v2HeapInv_weaken (fun q => by dsimp only [rcAdd1]; split <;> split <;> omega) hInv1
      refine qb_v2_decOpt hDec hFr hInv1S hm1 fun _ H2 m2 hle2 hInv2 hm2 =>
        qb_v2_decOpt hDec hFr hInv2 hm2 fun _ H3 m3 hle3 hInv3 hm3 => by
          c0_hsteps
          exact hQ 0#64 H3 m3 (lkHeapLeOn_reach_trans
            (hle1.anti fun _ hr => qb_reach_mono_rcAdd1 (qb_reach_mono_rcAdd1 hr))
            (lkHeapLeOn_reach_trans (hle2.anti fun _ hr => qb_reach_mono_optAdd hr) hle3))
            (by rwa [qb_optAdd_0]) (Or.inl rfl) hm3
    · rw [qb_optAdd_ne hnm0] at hInv1
      have hnmV := hnm hnm0
      c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_v2_expr_mk_forall_exact ro
      dsimp only [vals, Arg.val, v2ExprMkForallExactSpec]
      have hInv1' : v2HeapInv H1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) dom) body) :=
        v2HeapInv_weaken
          (fun q => by dsimp only [rcAdd1]; split <;> split <;> split <;> omega) hInv1
      have hdE1 := liveExprIn_mono_on hle1 (heapClosed_reach _ _)
        (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp; omega)) hdE
      have hbE1 := liveExprIn_mono_on hle1 (heapClosed_reach _ _)
        (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) hbE
      exact ⟨H1, ext, R, v2QuotPackedName .anonymous nmSpec, dE, bE, biE, F, hbiEq, hInv1', hFr,
        hnmV, hdE1, hbE1, hm1, fun r H2 m2 hle2 hInv2 hr hm2 => hQ r H2 m2
          (lkHeapLeOn_reach_trans
            (hle1.anti fun _ hr0 => qb_reach_mono_rcAdd1 (qb_reach_mono_rcAdd1 hr0)) hle2)
          hInv2 hr hm2⟩

theorem sfCanonΓL1_has_v2_quot_mk_const1_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_const1" v2QuotMkConst1ExactSpec := by
  have hSub := qb_sub_q [lk_inc, lk_list_cons, lk_expr_mk_const] [] [] lk_quot_mk_const1
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_inc") rfl)
      (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_list_cons") rfl)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_const") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_const1") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_inc, lk_list_cons, lk_expr_mk_const])
    (f := lk_quot_mk_const1) hSub (by t_kernel_rfl) lk_quot_mk_const1_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_const1]; rintro ⟨rt, nm, lvl, ⟨⟩⟩ m Q
    ⟨H, ext, R, nmV, lvV, F, hInv, hFr, hnm, hlv, hdb, hRnm, hRlv, hm, hQ⟩
  unfold Func.wp lk_quot_mk_const1_body
  apply wp_call_of_spec; apply sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
  refine v2HeapInv_inc hInv (qb_live_of_reach hInv hRlv) (Or.inr (Or.inr hRlv)) hm
    fun m1 hle1 hInv1 hm1 => ?_
  let H1 := H.incAtN lvl 1
  apply wp_call_of_spec
  apply sfCanonΓL1_has_v2_list_cons (ElemReal := LiveLevelIn) (fun hle h =>
    liveLevelIn_mono hle h) ro
  dsimp only [vals, Arg.val, v2ListConsSpec]
  refine ⟨H1, ext, R, lvV, [], F, v2HeapInv_add_scalar hInv1 (Or.inr (by decide)), hFr,
    liveLevelIn_mono hle1 hlv, rfl, hm1, fun us H2 m2 hle2 hInv2 hus hm2 => ?_⟩
  have hle02 := lkHeapLeOn_reach_trans hle1.to_on hle2
  by_cases hus0 : us = 0#64
  · subst hus0; rw [ite_eq_left rfl] at hInv2
    c0_hsteps; exact hQ 0#64 H2 m2 hle02 (by rwa [qb_optAdd_0]) (Or.inl rfl) hm2
  · rw [ite_eq_right hus0] at hInv2
    c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
    have hRnm2 : HeapReach H2 (rcSupp (rcAdd1 R us)) nm :=
      qb_reach_mono_rcAdd1 (qb_reach_le hle02 hRnm)
    refine v2HeapInv_inc hInv2 (qb_live_of_reach hInv2 hRnm2) (Or.inr (Or.inr hRnm2)) hm2
      fun m3 hle3 hInv3 hm3 => ?_
    let H3 := H2.incAtN nm 1
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_expr_mk_const ro
    dsimp only [vals, Arg.val, v2ExprMkConstSpec]
    have hInv3' : v2HeapInv H3 (rcAdd1 (rcAdd1 R nm) us) :=
      v2HeapInv_weaken (fun q => by dsimp only [rcAdd1]; split <;> split <;> omega) hInv3
    have hnm3 := liveNameIn_mono hle3 (liveNameIn_mono_on hle02 (heapClosed_reach _ _) hRnm hnm)
    refine ⟨H3, ext, R, nmV, [lvV], F, hInv3', hFr, hnm3,
      UnivTcDefEqDeltaWpBase.liveLevelsIn_mono hle3 (hus hus0), by simp [hdb], hm3,
      fun r H4 m4 hle4 hInv4 hr hm4 =>
        hQ r H4 m4 (lkHeapLeOn_reach_trans hle02 (lkHeapLeOn_reach_trans hle3.to_on hle4))
          (by by_cases hr0 : r = 0#64
              · rw [hr0, qb_optAdd_0]; rwa [ite_eq_left hr0] at hInv4
              · rw [qb_optAdd_ne hr0]; rwa [ite_eq_right hr0] at hInv4)
          (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr (hr hr0)) hm4⟩

theorem sfCanonΓL1_has_v2_quot_mk_rel_ty_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_rel_ty" v2QuotMkRelTyExactSpec := by
  have hSub := qb_sub_q [lk_box, lk_expr_mk_bvar, lk_expr_mk_sort] [] [lk_quot_mk_forall]
    lk_quot_mk_rel_ty
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box") rfl)
      (List.nil_sublist _) (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_bvar" ||
        f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_rel_ty") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_forall])
    (f := lk_quot_mk_rel_ty) hSub (by t_kernel_rfl) lk_quot_mk_rel_ty_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_rel_ty]; rintro ⟨rt, ⟨⟩⟩ m Q ⟨H, ext, R, F, hInv, hFr, hm, hQ⟩
  unfold Func.wp lk_quot_mk_rel_ty_body
  have hBox := sfCanonΓL1_has_box ro hnd
  have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar_exact ro
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall_exact ro hnd
  refine qbe_sort0_step (sfCanonΓL1_has_v2_expr_mk_sort ro) hInv hFr hm
    fun prop H1 m1 hle1 hInv1 hprop hm1 => ?_
  refine qbe_bvar_step hBox hBVar 1 (by decide) hInv1 hFr hm1 fun b1 H2 m2 hle2 hInv2 hb1 hm2 => ?_
  have hInv2' : v2HeapInv H2 (v2OptAdd (v2OptAdd R b1) prop) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv2
  have hprop2 := v2OptExprEq_mono hle2 (fun hne => by
    rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hprop
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H2, ext, R, .bvar 1, .sort .zero, .default, F,
    by unfold LkQuotNameSpecOk; decide, rfl, hInv2', hFr, hb1, hprop2, hm2,
    fun inner H3 m3 hle3 hInv3 hinner hm3 => ?_⟩
  rw [qbe_packed_a] at hinner
  refine qbe_bvar_step hBox hBVar 0 (by decide) hInv3 hFr hm3 fun b0 H4 m4 hle4 hInv4 hb0 hm4 => ?_
  have hInv4' : v2HeapInv H4 (v2OptAdd (v2OptAdd R b0) inner) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv4
  have hinner4 := v2OptExprEq_mono hle4 (fun hne => by
    rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hinner
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  exact ⟨H4, ext, R, .bvar 0, .forallE (lkStrName1 "a") (.bvar 1) (.sort .zero) .default, .default,
    F, by unfold LkQuotNameSpecOk; decide, rfl, hInv4', hFr, hb0, hinner4, hm4,
    fun r H5 m5 hle5 hInv5 hr hm5 => hQ r H5 m5
      (lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans
        (hle2.anti fun _ hr0 => qb_reach_mono_optAdd hr0)
        (lkHeapLeOn_reach_trans hle3 (lkHeapLeOn_reach_trans
          (hle4.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle5)))) hInv5
      (by rwa [qbe_packed_a] at hr) hm5⟩

theorem sfCanonΓL1_has_v2_quot_mk_expected_eq_type_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_expected_eq_type" v2QuotMkExpEqTyExactSpec := by
  have hSub := qb_sub_q [lk_inc, lk_level_mk_param, lk_expr_mk_sort] []
    [lk_quot_mk_forall, lk_quot_mk_rel_ty] lk_quot_mk_expected_eq_type
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_inc") rfl)
      (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_level_mk_param") rfl)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_rel_ty" || f.name == "lk_quot_mk_expected_eq_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_level_mk_param, lk_expr_mk_sort, lk_quot_mk_forall, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_expected_eq_type) hSub (by t_kernel_rfl) lk_quot_mk_expected_eq_type_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_expected_eq_type]; rintro ⟨rt, uNm, ⟨⟩⟩ m Q
    ⟨H, ext, R, uV, F, hInv, hFr, hu, hRu, hm, hQ⟩
  unfold Func.wp lk_quot_mk_expected_eq_type_body
  apply wp_call_of_spec; apply sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
  refine v2HeapInv_inc hInv (qb_live_of_reach hInv hRu) (Or.inr (Or.inr hRu)) hm
    fun m1 hle1 hInv1 hm1 => ?_
  let H1 := H.incAtN uNm 1
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_level_mk_param ro hnd
  dsimp only [vals, Arg.val, v2LevelMkParamSpec]
  refine ⟨H1, ext, R, uV, F, hInv1, hFr, liveNameIn_mono hle1 hu, hm1,
    fun u H2 m2 hle2 hInv2 hu2 hm2 => ?_⟩
  have hle02 := lkHeapLeOn_reach_trans hle1.to_on hle2
  by_cases hu0 : u = 0#64
  · subst hu0; rw [ite_eq_left rfl] at hInv2
    c0_hsteps; exact hQ 0#64 H2 m2 hle02 (by rwa [qb_optAdd_0]) (Or.inl rfl) hm2
  · rw [ite_eq_right hu0] at hInv2
    c0_hsteps
    refine qbe_sort_owned_step (sfCanonΓL1_has_v2_expr_mk_sort ro) hInv2 hFr (hu2 hu0)
      (by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide) hm2
      fun sortU H3 m3 hle3 hInv3 hsu hm3 => ?_
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_rel_ty_exact ro hnd
    dsimp only [vals, Arg.val, v2QuotMkRelTyExactSpec]
    refine ⟨H3, ext, v2OptAdd R sortU, F, hInv3, hFr, hm3, fun rel H4 m4 hle4 hInv4 hrel hm4 => ?_⟩
    have hsu4 := v2OptExprEq_mono hle4 (fun hne => by
      rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hsu
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_forall_exact ro hnd
    dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
    exact ⟨H4, ext, R, .sort (.param uV), lkQuotRelTy, .implicit, F,
      by unfold LkQuotNameSpecOk; decide, rfl, hInv4, hFr, hsu4, hrel, hm4,
      fun r H5 m5 hle5 hInv5 hr hm5 => hQ r H5 m5
        (lkHeapLeOn_reach_trans hle02 (lkHeapLeOn_reach_trans hle3 (lkHeapLeOn_reach_trans
          (hle4.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle5))) hInv5
        (by rwa [qbe_packed_alpha] at hr) hm5⟩

theorem sfCanonΓL1_has_v2_quot_mk_expected_eq_refl_type_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_expected_eq_refl_type"
      v2QuotMkExpEqReflTyExactSpec := by
  have hSub := qb_sub_q [lk_box, lk_inc, lk_level_mk_param, lk_expr_mk_bvar, lk_expr_mk_sort] []
    [lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1] lk_quot_mk_expected_eq_refl_type
    (qb_sub_core
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box" || f.name == "lk_inc") rfl)
      (List.nil_sublist _) (list_sublist_of_filter_eq_lt (fun f : Fn =>
        f.name == "lk_level_mk_param") rfl)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_bvar" ||
        f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app3" ||
      f.name == "lk_quot_mk_forall" || f.name == "lk_quot_mk_const1" ||
      f.name == "lk_quot_mk_expected_eq_refl_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_level_mk_param, lk_expr_mk_bvar, lk_expr_mk_sort,
      lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1])
    (f := lk_quot_mk_expected_eq_refl_type) hSub (by t_kernel_rfl)
    lk_quot_mk_expected_eq_refl_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_expected_eq_refl_type]; rintro ⟨rt, nmEq, uNm, ⟨⟩⟩ m Q
    ⟨H, ext, R, uV, F, hInv, hFr, heq, hu, hReq, hRu, hm, hQ⟩
  unfold Func.wp lk_quot_mk_expected_eq_refl_type_body
  have hBox := sfCanonΓL1_has_box ro hnd; have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar_exact ro
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall_exact ro hnd
  apply wp_call_of_spec; apply sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
  refine v2HeapInv_inc hInv (qb_live_of_reach hInv hRu) (Or.inr (Or.inr hRu)) hm
    fun m1 hle1 hInv1 hm1 => ?_
  let H1 := H.incAtN uNm 1
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_level_mk_param ro hnd
  dsimp only [vals, Arg.val, v2LevelMkParamSpec]
  refine ⟨H1, ext, R, uV, F, hInv1, hFr, liveNameIn_mono hle1 hu, hm1,
    fun u H2 m2 hle2 hInv2 hu2 hm2 => ?_⟩
  have hle02 := lkHeapLeOn_reach_trans hle1.to_on hle2
  by_cases hu0 : u = 0#64
  · subst hu0; rw [ite_eq_left rfl] at hInv2
    c0_hsteps; exact hQ 0#64 H2 m2 hle02 (by rwa [qb_optAdd_0]) (Or.inl rfl) hm2
  · rw [ite_eq_right hu0] at hInv2; c0_hsteps
    let Ru := rcAdd1 R u
    have hdbU : (LkLevel.param uV).DepthBounded := by
      unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
    have hReq2 : HeapReach H2 (rcSupp Ru) nmEq := qb_reach_mono_rcAdd1 (qb_reach_le hle02 hReq)
    have hRu2 : HeapReach H2 (rcSupp Ru) u := TwoZoneReach.root (by unfold Ru rcSupp rcAdd1; simp)
    have heq2 := liveNameIn_mono_on hle02 (heapClosed_reach _ _) hReq heq
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_const1_exact ro hnd
    dsimp only [vals, Arg.val, v2QuotMkConst1ExactSpec]
    refine ⟨H2, ext, Ru, lkStrName1 "Eq", .param uV, F, hInv2, hFr, heq2, hu2 hu0, hdbU, hReq2,
      hRu2, hm2, fun eqU H3 m3 hle3 hInv3 heqU hm3 => ?_⟩
    refine qbe_bvar_step hBox hBVar 1 (by decide) hInv3 hFr hm3
      fun b1 H4 m4 hle4 hInv4 hb1 hm4 => ?_
    refine qbe_bvar_step hBox hBVar 0 (by decide) hInv4 hFr hm4
      fun b0a H5 m5 hle5 hInv5 hb0a hm5 => ?_
    refine qbe_bvar_step hBox hBVar 0 (by decide) hInv5 hFr hm5
      fun b0b H6 m6 hle6 hInv6 hb0b hm6 => ?_
    have heqU6 := v2OptExprEq_mono (lkHeapLeOn_reach_trans (hle4.anti fun _ hr => hr)
      (lkHeapLeOn_reach_trans (hle5.anti fun _ hr => qb_reach_mono_optAdd hr)
        (hle6.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))))
      (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) heqU
    have hb16 := v2OptExprEq_mono (lkHeapLeOn_reach_trans hle5
      (hle6.anti fun _ hr => qb_reach_mono_optAdd hr))
      (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb1
    have hb0a6 := v2OptExprEq_mono hle6
      (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb0a
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app3_exact ro hnd
    dsimp only [vals, Arg.val, v2QuotMkApp3ExactSpec]
    refine ⟨H6, ext, Ru, _, _, _, _, F, hInv6, hFr, heqU6, hb16, hb0a6, hb0b, hm6,
      fun bd H7 m7 hle7 hInv7 hbd hm7 => ?_⟩
    refine qbe_bvar_step hBox hBVar 0 (by decide) hInv7 hFr hm7
      fun aty H8 m8 hle8 hInv8 haty hm8 => ?_
    have hInv8' : v2HeapInv H8 (v2OptAdd (v2OptAdd Ru aty) bd) :=
      v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv8
    have hbd8 := v2OptExprEq_mono hle8
      (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hbd
    apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
    refine ⟨H8, ext, Ru, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv8', hFr,
      haty, hbd8, hm8, fun piA H9 m9 hle9 hInv9 hpiA hm9 => ?_⟩
    rw [qbe_packed_a] at hpiA
    have hle29 : LkHeapLeOn (HeapReach H2 (rcSupp Ru)) H2 H9 :=
      lkHeapLeOn_reach_trans hle3 (lkHeapLeOn_reach_trans
        (hle4.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
        (hle5.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))
        (lkHeapLeOn_reach_trans
          (hle6.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd
            (qb_reach_mono_optAdd hr)))
          (lkHeapLeOn_reach_trans hle7 (lkHeapLeOn_reach_trans
            (hle8.anti fun _ hr => qb_reach_mono_optAdd hr) hle9)))))
    have hInv9' : v2HeapInv H9 (rcAdd1 (v2OptAdd R piA) u) :=
      v2HeapInv_weaken (fun q => by dsimp only [Ru]; simp only [qb_optAdd_eq, qb_rcAdd1_eq]; omega)
        hInv9
    refine qbe_sort_owned_step (sfCanonΓL1_has_v2_expr_mk_sort ro) hInv9' hFr
      (liveLevelIn_mono_on hle29 (heapClosed_reach _ _) hRu2 (hu2 hu0)) hdbU hm9
      fun sortU H10 m10 hle10 hInv10 hsu hm10 => ?_
    have hInv10' : v2HeapInv H10 (v2OptAdd (v2OptAdd R sortU) piA) :=
      v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv10
    have hpiA10 := v2OptExprEq_mono hle10
      (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiA
    apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
    exact ⟨H10, ext, R, _, _, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv10', hFr,
      hsu, hpiA10, hm10, fun r H11 m11 hle11 hInv11 hr hm11 => hQ r H11 m11
        (lkHeapLeOn_reach_trans hle02 (lkHeapLeOn_reach_trans
          (hle29.anti fun _ hr0 => qb_reach_mono_rcAdd1 hr0) (lkHeapLeOn_reach_trans
          (hle10.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle11))) hInv11
        (by rwa [qbe_packed_alpha] at hr) hm11⟩

theorem sfCanonΓL1_has_v2_quot_mk_type_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_type" v2QuotMkTypeExactSpec := by
  have hSub := qb_sub_q [lk_inc, lk_level_mk_one, lk_level_mk_max_raw, lk_expr_mk_sort] []
    [lk_quot_mk_forall, lk_quot_mk_rel_ty] lk_quot_mk_type
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_inc") rfl)
      (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_level_mk_one" ||
        f.name == "lk_level_mk_max_raw") rfl)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_rel_ty" || f.name == "lk_quot_mk_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_level_mk_one, lk_level_mk_max_raw, lk_expr_mk_sort,
      lk_quot_mk_forall, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_type) hSub (by t_kernel_rfl) lk_quot_mk_type_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_type]; rintro ⟨rt, lvlU, ⟨⟩⟩ m Q ⟨H, ext, R, F, hInv, hFr, hlu, hRlu, hm, hQ⟩
  unfold Func.wp lk_quot_mk_type_body
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hSort := sfCanonΓL1_has_v2_expr_mk_sort ro
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall_exact ro hnd
  have hdbU : (LkLevel.param (lkStrName1 "u")).DepthBounded := by
    unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_level_mk_one ro hnd
  dsimp only [vals, Arg.val, v2LevelMkOneSpec]
  refine ⟨H, ext, R, F, hInv, hFr, hm, fun one H1 m1 hle1 hInv1 hone hm1 => ?_⟩
  by_cases ho0 : one = 0#64
  · subst ho0; rw [qb_optAdd_0] at hInv1
    c0_hsteps; exact hQ 0#64 H1 m1 hle1 (by rwa [qb_optAdd_0]) (Or.inl rfl) hm1
  · rw [qb_optAdd_ne ho0] at hInv1; c0_hsteps
    have ⟨honeL, honeDb⟩ := hone ho0
    have hRlu1 : HeapReach H1 (rcSupp (rcAdd1 R one)) lvlU :=
      qb_reach_mono_rcAdd1 (qb_reach_le hle1 hRlu)
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine v2HeapInv_inc hInv1 (qb_live_of_reach hInv1 hRlu1) (Or.inr (Or.inr hRlu1)) hm1
      fun m2 hle2 hInv2 hm2 => ?_
    let H2 := H1.incAtN lvlU 1
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_level_mk_max_raw ro
    dsimp only [vals, Arg.val, v2LevelMkMaxRawSpec]
    have hlu2 := liveLevelIn_mono hle2 (liveLevelIn_mono_on hle1 (heapClosed_reach _ _) hRlu hlu)
    refine ⟨H2, ext, R, .succ .zero, .param (lkStrName1 "u"), F, hInv2, hFr,
      liveLevelIn_mono hle2 honeL, hlu2, honeDb, hdbU, hm2,
      fun max1u H3 m3 hle3 hInv3 hmax hm3 => ?_⟩
    have hle03 := lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans hle2.to_on hle3)
    by_cases hm0 : max1u = 0#64
    · subst hm0; rw [qb_optAdd_0] at hInv3
      c0_hsteps; exact hQ 0#64 H3 m3 hle03 (by rwa [qb_optAdd_0]) (Or.inl rfl) hm3
    · rw [qb_optAdd_ne hm0] at hInv3; c0_hsteps
      have ⟨hmaxL, hmaxDb⟩ := hmax hm0
      refine qbe_sort_owned_step hSort hInv3 hFr hmaxL hmaxDb hm3
        fun bd H4 m4 hle4 hInv4 hbd hm4 => ?_
      apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_rel_ty_exact ro hnd
      dsimp only [vals, Arg.val, v2QuotMkRelTyExactSpec]
      refine ⟨H4, ext, v2OptAdd R bd, F, hInv4, hFr, hm4, fun rel H5 m5 hle5 hInv5 hrel hm5 => ?_⟩
      have hInv5' : v2HeapInv H5 (v2OptAdd (v2OptAdd R rel) bd) :=
        v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv5
      have hbd5 := v2OptExprEq_mono hle5
        (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hbd
      apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
      refine ⟨H5, ext, R, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv5', hFr,
        hrel, hbd5, hm5, fun piR H6 m6 hle6 hInv6 hpiR hm6 => ?_⟩
      rw [qbe_packed_r] at hpiR
      have hle06 := lkHeapLeOn_reach_trans hle03 (lkHeapLeOn_reach_trans hle4
        (lkHeapLeOn_reach_trans (hle5.anti fun _ hr => qb_reach_mono_optAdd hr) hle6))
      refine qbe_inc_sort_step hInc hSort hInv6 hFr
        (liveLevelIn_mono_on hle06 (heapClosed_reach _ _) hRlu hlu) hdbU
        (qb_reach_mono_optAdd (qb_reach_le hle06 hRlu)) hm6
        fun sortU H7 m7 hle7 hInv7 hsu hm7 => ?_
      have hInv7' : v2HeapInv H7 (v2OptAdd (v2OptAdd R sortU) piR) :=
        v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv7
      have hpiR7 := v2OptExprEq_mono hle7
        (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiR
      apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
      exact ⟨H7, ext, R, _, _, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv7', hFr,
        hsu, hpiR7, hm7, fun r H8 m8 hle8 hInv8 hr hm8 => hQ r H8 m8
          (lkHeapLeOn_reach_trans hle06 (lkHeapLeOn_reach_trans
            (hle7.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle8)) hInv8
          (by rwa [qbe_packed_alpha] at hr) hm8⟩

theorem sfCanonΓL1_has_v2_quot_mk_mk_type_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_mk_type" v2QuotMkMkTypeExactSpec := by
  have hSub := qb_sub_q [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort] []
    [lk_quot_mk_app2, lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty] lk_quot_mk_mk_type
    (qb_sub_core
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box" || f.name == "lk_inc") rfl)
      (List.nil_sublist _) (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_bvar" ||
        f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app2" ||
      f.name == "lk_quot_mk_forall" || f.name == "lk_quot_mk_const1" ||
      f.name == "lk_quot_mk_rel_ty" || f.name == "lk_quot_mk_mk_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app2,
      lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_mk_type) hSub (by t_kernel_rfl) lk_quot_mk_mk_type_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_mk_type]; rintro ⟨rt, nmQ, lvlU, ⟨⟩⟩ m Q
    ⟨H, ext, R, F, hInv, hFr, hq, hlu, hRq, hRlu, hm, hQ⟩
  unfold Func.wp lk_quot_mk_mk_type_body
  have hBox := sfCanonΓL1_has_box ro hnd; have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar_exact ro
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall_exact ro hnd
  have hdbU : (LkLevel.param (lkStrName1 "u")).DepthBounded := by
    unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_const1_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkConst1ExactSpec]
  refine ⟨H, ext, R, lkStrName1 "Quot", .param (lkStrName1 "u"), F, hInv, hFr, hq, hlu, hdbU, hRq,
    hRlu, hm, fun qU H1 m1 hle1 hInv1 hqU hm1 => ?_⟩
  refine qbe_bvar_step hBox hBVar 2 (by decide) hInv1 hFr hm1 fun b2 H2 m2 hle2 hInv2 hb2 hm2 => ?_
  refine qbe_bvar_step hBox hBVar 1 (by decide) hInv2 hFr hm2 fun b1 H3 m3 hle3 hInv3 hb1 hm3 => ?_
  have hqU3 := v2OptExprEq_mono (lkHeapLeOn_reach_trans hle2
    (hle3.anti fun _ hr => qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqU
  have hb23 := v2OptExprEq_mono hle3
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb2
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app2_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp2ExactSpec]
  refine ⟨H3, ext, R, _, _, _, F, hInv3, hFr, hqU3, hb23, hb1, hm3,
    fun bd H4 m4 hle4 hInv4 hbd hm4 => ?_⟩
  refine qbe_bvar_step hBox hBVar 1 (by decide) hInv4 hFr hm4
    fun aty H5 m5 hle5 hInv5 haty hm5 => ?_
  have hInv5' : v2HeapInv H5 (v2OptAdd (v2OptAdd R aty) bd) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv5
  have hbd5 := v2OptExprEq_mono hle5
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hbd
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H5, ext, R, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv5', hFr, haty,
    hbd5, hm5, fun piA H6 m6 hle6 hInv6 hpiA hm6 => ?_⟩
  rw [qbe_packed_a] at hpiA
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_rel_ty_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkRelTyExactSpec]
  refine ⟨H6, ext, v2OptAdd R piA, F, hInv6, hFr, hm6, fun rel H7 m7 hle7 hInv7 hrel hm7 => ?_⟩
  have hInv7' : v2HeapInv H7 (v2OptAdd (v2OptAdd R rel) piA) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv7
  have hpiA7 := v2OptExprEq_mono hle7
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiA
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H7, ext, R, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv7', hFr, hrel,
    hpiA7, hm7, fun piR H8 m8 hle8 hInv8 hpiR hm8 => ?_⟩
  rw [qbe_packed_r] at hpiR
  have hle08 : LkHeapLeOn (HeapReach H (rcSupp R)) H H8 :=
    lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans
      (hle2.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
      (hle3.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))
      (lkHeapLeOn_reach_trans hle4 (lkHeapLeOn_reach_trans
        (hle5.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans hle6
        (lkHeapLeOn_reach_trans (hle7.anti fun _ hr => qb_reach_mono_optAdd hr) hle8))))))
  refine qbe_inc_sort_step (sfCanonΓL1_has_inc ro hnd) (sfCanonΓL1_has_v2_expr_mk_sort ro) hInv8
    hFr (liveLevelIn_mono_on hle08 (heapClosed_reach _ _) hRlu hlu) hdbU
    (qb_reach_mono_optAdd (qb_reach_le hle08 hRlu)) hm8
    fun sortU H9 m9 hle9 hInv9 hsu hm9 => ?_
  have hInv9' : v2HeapInv H9 (v2OptAdd (v2OptAdd R sortU) piR) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv9
  have hpiR9 := v2OptExprEq_mono hle9
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiR
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  exact ⟨H9, ext, R, _, _, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv9', hFr, hsu,
    hpiR9, hm9, fun r H10 m10 hle10 hInv10 hr hm10 => hQ r H10 m10
      (lkHeapLeOn_reach_trans hle08 (lkHeapLeOn_reach_trans
        (hle9.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle10)) hInv10
      (by rwa [qbe_packed_alpha] at hr) hm10⟩

theorem sfCanonΓL1_has_v2_quot_mk_lift_sanity_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_lift_sanity" v2QuotMkLiftSanityExactSpec := by
  have hSub := qb_sub_q [lk_box, lk_expr_mk_bvar] []
    [lk_quot_mk_app, lk_quot_mk_app2, lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1]
    lk_quot_mk_lift_sanity
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box") rfl)
      (List.nil_sublist _) (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_bvar") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app" ||
      f.name == "lk_quot_mk_app2" || f.name == "lk_quot_mk_app3" || f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_const1" || f.name == "lk_quot_mk_lift_sanity") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_expr_mk_bvar, lk_quot_mk_app, lk_quot_mk_app2, lk_quot_mk_app3,
      lk_quot_mk_forall, lk_quot_mk_const1])
    (f := lk_quot_mk_lift_sanity) hSub (by t_kernel_rfl) lk_quot_mk_lift_sanity_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_lift_sanity]; rintro ⟨rt, nmEq, lvlV, ⟨⟩⟩ m Q
    ⟨H, ext, R, F, hInv, hFr, heq, hlv, hReq, hRlv, hm, hQ⟩
  unfold Func.wp lk_quot_mk_lift_sanity_body
  have hBox := sfCanonΓL1_has_box ro hnd; have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar_exact ro
  have hApp := sfCanonΓL1_has_v2_quot_mk_app_exact ro hnd
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall_exact ro hnd
  have hdbV : (LkLevel.param (lkStrName1 "v")).DepthBounded := by
    unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_const1_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkConst1ExactSpec]
  refine ⟨H, ext, R, lkStrName1 "Eq", .param (lkStrName1 "v"), F, hInv, hFr, heq, hlv, hdbV, hReq,
    hRlv, hm, fun eqV0 H1 m1 hle1 hInv1 heqV0 hm1 => ?_⟩
  refine qbe_bvar_step hBox hBVar 3 (by decide) hInv1 hFr hm1
    fun b3a H2 m2 hle2 hInv2 hb3a hm2 => ?_
  refine qbe_bvar_step hBox hBVar 2 (by decide) hInv2 hFr hm2
    fun b2a H3 m3 hle3 hInv3 hb2a hm3 => ?_
  have hb3a3 := v2OptExprEq_mono hle3
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb3a
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppExactSpec]
  refine ⟨H3, ext, v2OptAdd R eqV0, _, _, F, hInv3, hFr, hb3a3, hb2a, hm3,
    fun fa H4 m4 hle4 hInv4 hfa hm4 => ?_⟩
  refine qbe_bvar_step hBox hBVar 3 (by decide) hInv4 hFr hm4
    fun b3b H5 m5 hle5 hInv5 hb3b hm5 => ?_
  refine qbe_bvar_step hBox hBVar 1 (by decide) hInv5 hFr hm5
    fun b1b H6 m6 hle6 hInv6 hb1b hm6 => ?_
  have hb3b6 := v2OptExprEq_mono hle6
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb3b
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppExactSpec]
  refine ⟨H6, ext, v2OptAdd (v2OptAdd R eqV0) fa, _, _, F, hInv6, hFr, hb3b6, hb1b, hm6,
    fun fb H7 m7 hle7 hInv7 hfb hm7 => ?_⟩
  refine qbe_bvar_step hBox hBVar 4 (by decide) hInv7 hFr hm7
    fun b4a H8 m8 hle8 hInv8 hb4a hm8 => ?_
  have hle1_8 : LkHeapLeOn (HeapReach H1 (rcSupp (v2OptAdd R eqV0))) H1 H8 :=
    lkHeapLeOn_reach_trans hle2 (lkHeapLeOn_reach_trans (hle3.anti fun _ hr =>
      qb_reach_mono_optAdd hr)
      (lkHeapLeOn_reach_trans hle4 (lkHeapLeOn_reach_trans (hle5.anti fun _ hr =>
        qb_reach_mono_optAdd hr)
        (lkHeapLeOn_reach_trans (hle6.anti fun _ hr => qb_reach_mono_optAdd
          (qb_reach_mono_optAdd hr))
          (lkHeapLeOn_reach_trans (hle7.anti fun _ hr => qb_reach_mono_optAdd hr)
            (hle8.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr)))))))
  have hle48 : LkHeapLeOn (HeapReach H4 (rcSupp (v2OptAdd (v2OptAdd R eqV0) fa))) H4 H8 :=
    lkHeapLeOn_reach_trans hle5 (lkHeapLeOn_reach_trans (hle6.anti fun _ hr =>
      qb_reach_mono_optAdd hr)
      (lkHeapLeOn_reach_trans hle7 (hle8.anti fun _ hr => qb_reach_mono_optAdd hr)))
  have heqV8 := v2OptExprEq_mono hle1_8
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) heqV0
  have hfa8 := v2OptExprEq_mono hle48
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hfa
  have hfb8 := v2OptExprEq_mono hle8
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hfb
  have hInv8' : v2HeapInv H8 (v2OptAdd (v2OptAdd (v2OptAdd (v2OptAdd R eqV0) b4a) fa) fb) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv8
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app3_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp3ExactSpec]
  refine ⟨H8, ext, R, _, _, _, _, F, hInv8', hFr, heqV8, hb4a, hfa8, hfb8, hm8,
    fun eqApp H9 m9 hle9 hInv9 heqApp hm9 => ?_⟩
  refine qbe_bvar_step hBox hBVar 4 (by decide) hInv9 hFr hm9
    fun b4b H10 m10 hle10 hInv10 hb4b hm10 => ?_
  refine qbe_bvar_step hBox hBVar 1 (by decide) hInv10 hFr hm10
    fun b1c H11 m11 hle11 hInv11 hb1c hm11 => ?_
  refine qbe_bvar_step hBox hBVar 0 (by decide) hInv11 hFr hm11
    fun b0c H12 m12 hle12 hInv12 hb0c hm12 => ?_
  have hb4b12 := v2OptExprEq_mono (lkHeapLeOn_reach_trans hle11 (hle12.anti fun _ hr =>
    qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb4b
  have hb1c12 := v2OptExprEq_mono hle12
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb1c
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app2_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp2ExactSpec]
  refine ⟨H12, ext, v2OptAdd R eqApp, _, _, _, F, hInv12, hFr, hb4b12, hb1c12, hb0c, hm12,
    fun rAb H13 m13 hle13 hInv13 hrAb hm13 => ?_⟩
  have hle913 : LkHeapLeOn (HeapReach H9 (rcSupp (v2OptAdd R eqApp))) H9 H13 :=
    lkHeapLeOn_reach_trans hle10 (lkHeapLeOn_reach_trans (hle11.anti fun _ hr =>
      qb_reach_mono_optAdd hr)
      (lkHeapLeOn_reach_trans (hle12.anti fun _ hr => qb_reach_mono_optAdd
        (qb_reach_mono_optAdd hr)) hle13))
  have heqApp13 := v2OptExprEq_mono hle913
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) heqApp
  have hInv13' : v2HeapInv H13 (v2OptAdd (v2OptAdd R rAb) eqApp) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv13
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H13, ext, R, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv13', hFr,
    hrAb, heqApp13, hm13, fun arr H14 m14 hle14 hInv14 harr hm14 => ?_⟩
  rw [qbe_packed_a] at harr
  refine qbe_bvar_step hBox hBVar 4 (by decide) hInv14 hFr hm14
    fun b4d H15 m15 hle15 hInv15 hb4d hm15 => ?_
  have hInv15' : v2HeapInv H15 (v2OptAdd (v2OptAdd R b4d) arr) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv15
  have harr15 := v2OptExprEq_mono hle15
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) harr
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H15, ext, R, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv15', hFr,
    hb4d, harr15, hm15, fun piB H16 m16 hle16 hInv16 hpiB hm16 => ?_⟩
  rw [qbe_packed_b] at hpiB
  refine qbe_bvar_step hBox hBVar 3 (by decide) hInv16 hFr hm16
    fun b3d H17 m17 hle17 hInv17 hb3d hm17 => ?_
  have hInv17' : v2HeapInv H17 (v2OptAdd (v2OptAdd R b3d) piB) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv17
  have hpiB17 := v2OptExprEq_mono hle17
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiB
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  exact ⟨H17, ext, R, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv17', hFr,
    hb3d, hpiB17, hm17, fun r H18 m18 hle18 hInv18 hr hm18 => hQ r H18 m18
      (lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans
        (hle1_8.anti fun _ hr0 => qb_reach_mono_optAdd hr0)
        (lkHeapLeOn_reach_trans hle9 (lkHeapLeOn_reach_trans
          (hle913.anti fun _ hr0 => qb_reach_mono_optAdd hr0)
          (lkHeapLeOn_reach_trans hle14 (lkHeapLeOn_reach_trans
            (hle15.anti fun _ hr0 => qb_reach_mono_optAdd hr0)
            (lkHeapLeOn_reach_trans hle16 (lkHeapLeOn_reach_trans
              (hle17.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle18))))))))
      hInv18 (by rwa [qbe_packed_a] at hr) hm18⟩

theorem sfCanonΓL1_has_v2_quot_mk_lift_type_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_lift_type" v2QuotMkLiftTypeExactSpec := by
  have hSub := qb_sub_q [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort] []
    [lk_quot_mk_app2, lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty,
      lk_quot_mk_lift_sanity] lk_quot_mk_lift_type
    (qb_sub_core
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box" || f.name == "lk_inc") rfl)
      (List.nil_sublist _) (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_bvar" ||
        f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app2" ||
      f.name == "lk_quot_mk_forall" || f.name == "lk_quot_mk_const1" ||
      f.name == "lk_quot_mk_rel_ty" || f.name == "lk_quot_mk_lift_sanity" ||
      f.name == "lk_quot_mk_lift_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app2,
      lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty, lk_quot_mk_lift_sanity])
    (f := lk_quot_mk_lift_type) hSub (by t_kernel_rfl) lk_quot_mk_lift_type_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_lift_type]; rintro ⟨rt, nmEq, nmQ, lvlU, lvlV, ⟨⟩⟩ m Q
    ⟨H, ext, R, F, hInv, hFr, heq, hq, hlu, hlv, hReq, hRq, hRlu, hRlv, hm, hQ⟩
  unfold Func.wp lk_quot_mk_lift_type_body
  have hBox := sfCanonΓL1_has_box ro hnd; have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar_exact ro
  have hInc := sfCanonΓL1_has_inc ro hnd; have hSort := sfCanonΓL1_has_v2_expr_mk_sort ro
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall_exact ro hnd
  have hdbU : (LkLevel.param (lkStrName1 "u")).DepthBounded := by
    unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
  have hdbV : (LkLevel.param (lkStrName1 "v")).DepthBounded := by
    unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_const1_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkConst1ExactSpec]
  refine ⟨H, ext, R, lkStrName1 "Quot", .param (lkStrName1 "u"), F, hInv, hFr, hq, hlu, hdbU, hRq,
    hRlu, hm, fun qU H1 m1 hle1 hInv1 hqU hm1 => ?_⟩
  refine qbe_bvar_step hBox hBVar 4 (by decide) hInv1 hFr hm1 fun b4 H2 m2 hle2 hInv2 hb4 hm2 => ?_
  refine qbe_bvar_step hBox hBVar 3 (by decide) hInv2 hFr hm2
    fun b3a H3 m3 hle3 hInv3 hb3a hm3 => ?_
  have hqU3 := v2OptExprEq_mono (lkHeapLeOn_reach_trans hle2
    (hle3.anti fun _ hr => qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqU
  have hb43 := v2OptExprEq_mono hle3
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb4
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app2_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp2ExactSpec]
  refine ⟨H3, ext, R, _, _, _, F, hInv3, hFr, hqU3, hb43, hb3a, hm3,
    fun qR5 H4 m4 hle4 hInv4 hqR5 hm4 => ?_⟩
  refine qbe_bvar_step hBox hBVar 3 (by decide) hInv4 hFr hm4
    fun b3b H5 m5 hle5 hInv5 hb3b hm5 => ?_
  have hqR55 := v2OptExprEq_mono hle5
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqR5
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H5, ext, R, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv5, hFr, hqR55,
    hb3b, hm5, fun arrQ H6 m6 hle6 hInv6 harrQ hm6 => ?_⟩
  rw [qbe_packed_a] at harrQ
  have hle06 : LkHeapLeOn (HeapReach H (rcSupp R)) H H6 :=
    lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans
      (hle2.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
      (hle3.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))
      (lkHeapLeOn_reach_trans hle4 (lkHeapLeOn_reach_trans
        (hle5.anti fun _ hr => qb_reach_mono_optAdd hr) hle6))))
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_lift_sanity_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkLiftSanityExactSpec]
  refine ⟨H6, ext, v2OptAdd R arrQ, F, hInv6, hFr,
    liveNameIn_mono_on hle06 (heapClosed_reach _ _) hReq heq,
    liveLevelIn_mono_on hle06 (heapClosed_reach _ _) hRlv hlv,
    qb_reach_mono_optAdd (qb_reach_le hle06 hReq), qb_reach_mono_optAdd (qb_reach_le hle06 hRlv),
    hm6, fun san H7 m7 hle7 hInv7 hsan hm7 => ?_⟩
  have hInv7' : v2HeapInv H7 (v2OptAdd (v2OptAdd R san) arrQ) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv7
  have harrQ7 := v2OptExprEq_mono hle7
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) harrQ
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H7, ext, R, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv7', hFr, hsan,
    harrQ7, hm7, fun arrS H8 m8 hle8 hInv8 harrS hm8 => ?_⟩
  rw [qbe_packed_a] at harrS
  refine qbe_bvar_step hBox hBVar 2 (by decide) hInv8 hFr hm8 fun b2 H9 m9 hle9 hInv9 hb2 hm9 => ?_
  refine qbe_bvar_step hBox hBVar 1 (by decide) hInv9 hFr hm9
    fun b1 H10 m10 hle10 hInv10 hb1 hm10 => ?_
  have hb210 := v2OptExprEq_mono hle10
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb2
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H10, ext, v2OptAdd R arrS, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl,
    hInv10, hFr, hb210, hb1, hm10, fun fTy H11 m11 hle11 hInv11 hfTy hm11 => ?_⟩
  rw [qbe_packed_a] at hfTy
  have hle811 : LkHeapLeOn (HeapReach H8 (rcSupp (v2OptAdd R arrS))) H8 H11 :=
    lkHeapLeOn_reach_trans hle9 (lkHeapLeOn_reach_trans
      (hle10.anti fun _ hr => qb_reach_mono_optAdd hr) hle11)
  have harrS11 := v2OptExprEq_mono hle811
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) harrS
  have hInv11' : v2HeapInv H11 (v2OptAdd (v2OptAdd R fTy) arrS) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv11
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H11, ext, R, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv11', hFr,
    hfTy, harrS11, hm11, fun piF H12 m12 hle12 hInv12 hpiF hm12 => ?_⟩
  rw [qbe_packed_f] at hpiF
  have hle012 : LkHeapLeOn (HeapReach H (rcSupp R)) H H12 :=
    lkHeapLeOn_reach_trans hle06 (lkHeapLeOn_reach_trans
      (hle7.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans hle8
      (lkHeapLeOn_reach_trans (hle811.anti fun _ hr => qb_reach_mono_optAdd hr) hle12)))
  refine qbe_inc_sort_step hInc hSort hInv12 hFr
    (liveLevelIn_mono_on hle012 (heapClosed_reach _ _) hRlv hlv) hdbV
    (qb_reach_mono_optAdd (qb_reach_le hle012 hRlv)) hm12
    fun sortV H13 m13 hle13 hInv13 hsv hm13 => ?_
  have hInv13' : v2HeapInv H13 (v2OptAdd (v2OptAdd R sortV) piF) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv13
  have hpiF13 := v2OptExprEq_mono hle13
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiF
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H13, ext, R, _, _, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv13', hFr,
    hsv, hpiF13, hm13, fun piB H14 m14 hle14 hInv14 hpiB hm14 => ?_⟩
  rw [qbe_packed_beta] at hpiB
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_rel_ty_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkRelTyExactSpec]
  refine ⟨H14, ext, v2OptAdd R piB, F, hInv14, hFr, hm14, fun rel H15 m15 hle15 hInv15 hrel hm15 =>
    ?_⟩
  have hInv15' : v2HeapInv H15 (v2OptAdd (v2OptAdd R rel) piB) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv15
  have hpiB15 := v2OptExprEq_mono hle15
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiB
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H15, ext, R, _, _, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv15', hFr,
    hrel, hpiB15, hm15, fun piR H16 m16 hle16 hInv16 hpiR hm16 => ?_⟩
  rw [qbe_packed_r] at hpiR
  have hle016 : LkHeapLeOn (HeapReach H (rcSupp R)) H H16 :=
    lkHeapLeOn_reach_trans hle012 (lkHeapLeOn_reach_trans
      (hle13.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans hle14
      (lkHeapLeOn_reach_trans (hle15.anti fun _ hr => qb_reach_mono_optAdd hr) hle16)))
  refine qbe_inc_sort_step hInc hSort hInv16 hFr
    (liveLevelIn_mono_on hle016 (heapClosed_reach _ _) hRlu hlu) hdbU
    (qb_reach_mono_optAdd (qb_reach_le hle016 hRlu)) hm16
    fun sortU H17 m17 hle17 hInv17 hsu hm17 => ?_
  have hInv17' : v2HeapInv H17 (v2OptAdd (v2OptAdd R sortU) piR) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv17
  have hpiR17 := v2OptExprEq_mono hle17
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiR
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  exact ⟨H17, ext, R, _, _, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv17', hFr,
    hsu, hpiR17, hm17, fun r H18 m18 hle18 hInv18 hr hm18 => hQ r H18 m18
      (lkHeapLeOn_reach_trans hle016 (lkHeapLeOn_reach_trans
        (hle17.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle18)) hInv18
      (by rwa [qbe_packed_alpha] at hr) hm18⟩

theorem sfCanonΓL1_has_v2_quot_mk_ind_type_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_ind_type" v2QuotMkIndTypeExactSpec := by
  have hSub := qb_sub_q [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort] []
    [lk_quot_mk_app, lk_quot_mk_app2, lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1,
      lk_quot_mk_rel_ty] lk_quot_mk_ind_type
    (qb_sub_core
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box" || f.name == "lk_inc") rfl)
      (List.nil_sublist _) (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_bvar" ||
        f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app" ||
      f.name == "lk_quot_mk_app2" || f.name == "lk_quot_mk_app3" || f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_const1" || f.name == "lk_quot_mk_rel_ty" ||
      f.name == "lk_quot_mk_ind_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app, lk_quot_mk_app2,
      lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_ind_type) hSub (by t_kernel_rfl) lk_quot_mk_ind_type_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_ind_type]; rintro ⟨rt, nmQ, nmMk, lvlU, ⟨⟩⟩ m Q
    ⟨H, ext, R, F, hInv, hFr, hq, hmk, hlu, hRq, hRmk, hRlu, hm, hQ⟩
  unfold Func.wp lk_quot_mk_ind_type_body
  have hBox := sfCanonΓL1_has_box ro hnd; have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar_exact ro
  have hInc := sfCanonΓL1_has_inc ro hnd; have hSort := sfCanonΓL1_has_v2_expr_mk_sort ro
  have hApp := sfCanonΓL1_has_v2_quot_mk_app_exact ro hnd
  have hApp2 := sfCanonΓL1_has_v2_quot_mk_app2_exact ro hnd
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall_exact ro hnd
  have hC1 := sfCanonΓL1_has_v2_quot_mk_const1_exact ro hnd
  have hdbU : (LkLevel.param (lkStrName1 "u")).DepthBounded := by
    unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
  refine qbe_bvar_step hBox hBVar 2 (by decide) hInv hFr hm
    fun b2a H1 m1 hle1 hInv1 hb2a hm1 => ?_
  refine qbe_bvar_step hBox hBVar 0 (by decide) hInv1 hFr hm1
    fun b0a H2 m2 hle2 hInv2 hb0a hm2 => ?_
  have hb2a2 := v2OptExprEq_mono hle2
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb2a
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppExactSpec]
  refine ⟨H2, ext, R, _, _, F, hInv2, hFr, hb2a2, hb0a, hm2,
    fun betaQ H3 m3 hle3 hInv3 hbetaQ hm3 => ?_⟩
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
    lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans
      (hle2.anti fun _ hr => qb_reach_mono_optAdd hr) hle3)
  apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, v2QuotMkConst1ExactSpec]
  refine ⟨H3, ext, v2OptAdd R betaQ, lkStrName1 "Quot", .param (lkStrName1 "u"), F, hInv3, hFr,
    liveNameIn_mono_on hle03 (heapClosed_reach _ _) hRq hq,
    liveLevelIn_mono_on hle03 (heapClosed_reach _ _) hRlu hlu, hdbU,
    qb_reach_mono_optAdd (qb_reach_le hle03 hRq), qb_reach_mono_optAdd (qb_reach_le hle03 hRlu),
    hm3, fun qU4 H4 m4 hle4 hInv4 hqU4 hm4 => ?_⟩
  refine qbe_bvar_step hBox hBVar 3 (by decide) hInv4 hFr hm4
    fun b3a H5 m5 hle5 hInv5 hb3a hm5 => ?_
  refine qbe_bvar_step hBox hBVar 2 (by decide) hInv5 hFr hm5
    fun b2b H6 m6 hle6 hInv6 hb2b hm6 => ?_
  have hqU46 := v2OptExprEq_mono (lkHeapLeOn_reach_trans hle5
    (hle6.anti fun _ hr => qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqU4
  have hb3a6 := v2OptExprEq_mono hle6
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb3a
  apply wp_call_of_spec; apply hApp2; dsimp only [vals, Arg.val, v2QuotMkApp2ExactSpec]
  refine ⟨H6, ext, v2OptAdd R betaQ, _, _, _, F, hInv6, hFr, hqU46, hb3a6, hb2b, hm6,
    fun qR4 H7 m7 hle7 hInv7 hqR4 hm7 => ?_⟩
  have hle37 : LkHeapLeOn (HeapReach H3 (rcSupp (v2OptAdd R betaQ))) H3 H7 :=
    lkHeapLeOn_reach_trans hle4 (lkHeapLeOn_reach_trans
      (hle5.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
      (hle6.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr)) hle7))
  have hbetaQ7 := v2OptExprEq_mono hle37
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hbetaQ
  have hInv7' : v2HeapInv H7 (v2OptAdd (v2OptAdd R qR4) betaQ) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv7
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H7, ext, R, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv7', hFr, hqR4,
    hbetaQ7, hm7, fun piQ H8 m8 hle8 hInv8 hpiQ hm8 => ?_⟩
  rw [qbe_packed_q] at hpiQ
  have hle08 : LkHeapLeOn (HeapReach H (rcSupp R)) H H8 :=
    lkHeapLeOn_reach_trans hle03 (lkHeapLeOn_reach_trans
      (hle37.anti fun _ hr => qb_reach_mono_optAdd hr) hle8)
  apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, v2QuotMkConst1ExactSpec]
  refine ⟨H8, ext, v2OptAdd R piQ, lkStrName2 "Quot" "mk", .param (lkStrName1 "u"), F, hInv8, hFr,
    liveNameIn_mono_on hle08 (heapClosed_reach _ _) hRmk hmk,
    liveLevelIn_mono_on hle08 (heapClosed_reach _ _) hRlu hlu, hdbU,
    qb_reach_mono_optAdd (qb_reach_le hle08 hRmk), qb_reach_mono_optAdd (qb_reach_le hle08 hRlu),
    hm8, fun mkU H9 m9 hle9 hInv9 hmkU hm9 => ?_⟩
  refine qbe_bvar_step hBox hBVar 3 (by decide) hInv9 hFr hm9
    fun b3b H10 m10 hle10 hInv10 hb3b hm10 => ?_
  refine qbe_bvar_step hBox hBVar 2 (by decide) hInv10 hFr hm10
    fun b2c H11 m11 hle11 hInv11 hb2c hm11 => ?_
  refine qbe_bvar_step hBox hBVar 0 (by decide) hInv11 hFr hm11
    fun b0b H12 m12 hle12 hInv12 hb0b hm12 => ?_
  have hmkU12 := v2OptExprEq_mono (lkHeapLeOn_reach_trans hle10
    (lkHeapLeOn_reach_trans (hle11.anti fun _ hr => qb_reach_mono_optAdd hr)
      (hle12.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hmkU
  have hb3b12 := v2OptExprEq_mono (lkHeapLeOn_reach_trans hle11
    (hle12.anti fun _ hr => qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb3b
  have hb2c12 := v2OptExprEq_mono hle12
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb2c
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app3_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp3ExactSpec]
  refine ⟨H12, ext, v2OptAdd R piQ, _, _, _, _, F, hInv12, hFr, hmkU12, hb3b12, hb2c12, hb0b, hm12,
    fun mkA H13 m13 hle13 hInv13 hmkA hm13 => ?_⟩
  refine qbe_bvar_step hBox hBVar 1 (by decide) hInv13 hFr hm13
    fun b1a H14 m14 hle14 hInv14 hb1a hm14 => ?_
  have hInv14' : v2HeapInv H14 (v2OptAdd (v2OptAdd (v2OptAdd R piQ) b1a) mkA) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv14
  have hmkA14 := v2OptExprEq_mono hle14
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hmkA
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppExactSpec]
  refine ⟨H14, ext, v2OptAdd R piQ, _, _, F, hInv14', hFr, hb1a, hmkA14, hm14,
    fun bMk H15 m15 hle15 hInv15 hbMk hm15 => ?_⟩
  refine qbe_bvar_step hBox hBVar 2 (by decide) hInv15 hFr hm15
    fun b2d H16 m16 hle16 hInv16 hb2d hm16 => ?_
  have hInv16' : v2HeapInv H16 (v2OptAdd (v2OptAdd (v2OptAdd R piQ) b2d) bMk) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv16
  have hbMk16 := v2OptExprEq_mono hle16
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hbMk
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H16, ext, v2OptAdd R piQ, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl,
    hInv16', hFr, hb2d, hbMk16, hm16, fun allQ H17 m17 hle17 hInv17 hallQ hm17 => ?_⟩
  rw [qbe_packed_a] at hallQ
  have hle817 : LkHeapLeOn (HeapReach H8 (rcSupp (v2OptAdd R piQ))) H8 H17 :=
    lkHeapLeOn_reach_trans hle9 (lkHeapLeOn_reach_trans
      (hle10.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
      (hle11.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))
      (lkHeapLeOn_reach_trans
        (hle12.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd
          (qb_reach_mono_optAdd hr)))
        (lkHeapLeOn_reach_trans hle13 (lkHeapLeOn_reach_trans
          (hle14.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans hle15
          (lkHeapLeOn_reach_trans (hle16.anti fun _ hr => qb_reach_mono_optAdd hr) hle17)))))))
  have hpiQ17 := v2OptExprEq_mono hle817
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiQ
  have hInv17' : v2HeapInv H17 (v2OptAdd (v2OptAdd R allQ) piQ) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv17
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H17, ext, R, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv17', hFr,
    hallQ, hpiQ17, hm17, fun piMk H18 m18 hle18 hInv18 hpiMk hm18 => ?_⟩
  rw [qbe_packed_mk] at hpiMk
  have hle018 : LkHeapLeOn (HeapReach H (rcSupp R)) H H18 :=
    lkHeapLeOn_reach_trans hle08 (lkHeapLeOn_reach_trans
      (hle817.anti fun _ hr => qb_reach_mono_optAdd hr) hle18)
  apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, v2QuotMkConst1ExactSpec]
  refine ⟨H18, ext, v2OptAdd R piMk, lkStrName1 "Quot", .param (lkStrName1 "u"), F, hInv18, hFr,
    liveNameIn_mono_on hle018 (heapClosed_reach _ _) hRq hq,
    liveLevelIn_mono_on hle018 (heapClosed_reach _ _) hRlu hlu, hdbU,
    qb_reach_mono_optAdd (qb_reach_le hle018 hRq), qb_reach_mono_optAdd (qb_reach_le hle018 hRlu),
    hm18, fun qU2 H19 m19 hle19 hInv19 hqU2 hm19 => ?_⟩
  refine qbe_bvar_step hBox hBVar 1 (by decide) hInv19 hFr hm19
    fun b1b H20 m20 hle20 hInv20 hb1b hm20 => ?_
  refine qbe_bvar_step hBox hBVar 0 (by decide) hInv20 hFr hm20
    fun b0c H21 m21 hle21 hInv21 hb0c hm21 => ?_
  have hqU221 := v2OptExprEq_mono (lkHeapLeOn_reach_trans hle20
    (hle21.anti fun _ hr => qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqU2
  have hb1b21 := v2OptExprEq_mono hle21
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb1b
  apply wp_call_of_spec; apply hApp2; dsimp only [vals, Arg.val, v2QuotMkApp2ExactSpec]
  refine ⟨H21, ext, v2OptAdd R piMk, _, _, _, F, hInv21, hFr, hqU221, hb1b21, hb0c, hm21,
    fun qR2 H22 m22 hle22 hInv22 hqR2 hm22 => ?_⟩
  refine qbe_sort0_step hSort hInv22 hFr hm22 fun prop H23 m23 hle23 hInv23 hprop hm23 => ?_
  have hqR223 := v2OptExprEq_mono hle23
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqR2
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H23, ext, v2OptAdd R piMk, _, _, .default, F, by unfold LkQuotNameSpecOk; decide, rfl,
    hInv23, hFr, hqR223, hprop, hm23, fun bTy H24 m24 hle24 hInv24 hbTy hm24 => ?_⟩
  rw [qbe_packed_a] at hbTy
  have hle1824 : LkHeapLeOn (HeapReach H18 (rcSupp (v2OptAdd R piMk))) H18 H24 :=
    lkHeapLeOn_reach_trans hle19 (lkHeapLeOn_reach_trans
      (hle20.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
      (hle21.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))
      (lkHeapLeOn_reach_trans hle22 (lkHeapLeOn_reach_trans
        (hle23.anti fun _ hr => qb_reach_mono_optAdd hr) hle24))))
  have hpiMk24 := v2OptExprEq_mono hle1824
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiMk
  have hInv24' : v2HeapInv H24 (v2OptAdd (v2OptAdd R bTy) piMk) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv24
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H24, ext, R, _, _, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv24', hFr,
    hbTy, hpiMk24, hm24, fun piB H25 m25 hle25 hInv25 hpiB hm25 => ?_⟩
  rw [qbe_packed_beta] at hpiB
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_rel_ty_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkRelTyExactSpec]
  refine ⟨H25, ext, v2OptAdd R piB, F, hInv25, hFr, hm25, fun rel H26 m26 hle26 hInv26 hrel hm26 =>
    ?_⟩
  have hInv26' : v2HeapInv H26 (v2OptAdd (v2OptAdd R rel) piB) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv26
  have hpiB26 := v2OptExprEq_mono hle26
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiB
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  refine ⟨H26, ext, R, _, _, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv26', hFr,
    hrel, hpiB26, hm26, fun piR H27 m27 hle27 hInv27 hpiR hm27 => ?_⟩
  rw [qbe_packed_r] at hpiR
  have hle027 : LkHeapLeOn (HeapReach H (rcSupp R)) H H27 :=
    lkHeapLeOn_reach_trans hle018 (lkHeapLeOn_reach_trans
      (hle1824.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans hle25
      (lkHeapLeOn_reach_trans (hle26.anti fun _ hr => qb_reach_mono_optAdd hr) hle27)))
  refine qbe_inc_sort_step hInc hSort hInv27 hFr
    (liveLevelIn_mono_on hle027 (heapClosed_reach _ _) hRlu hlu) hdbU
    (qb_reach_mono_optAdd (qb_reach_le hle027 hRlu)) hm27
    fun sortU H28 m28 hle28 hInv28 hsu hm28 => ?_
  have hInv28' : v2HeapInv H28 (v2OptAdd (v2OptAdd R sortU) piR) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv28
  have hpiR28 := v2OptExprEq_mono hle28
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiR
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallExactSpec]
  exact ⟨H28, ext, R, _, _, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv28', hFr,
    hsu, hpiR28, hm28, fun r H29 m29 hle29 hInv29 hr hm29 => hQ r H29 m29
      (lkHeapLeOn_reach_trans hle027 (lkHeapLeOn_reach_trans
        (hle28.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle29)) hInv29
      (by rwa [qbe_packed_alpha] at hr) hm29⟩

theorem sfCanonΓL1_has_v2_quot_mk_cinfo_exact (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_cinfo" v2QuotMkCinfoExactSpec := by
  have hSub := qb_sub_q [lk_inc] [lk_cval_mk, lk_quot_val_mk, lk_cinfo_mk_quot] [] lk_quot_mk_cinfo
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_inc") rfl)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _))
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_cval_mk" ||
      f.name == "lk_quot_val_mk" || f.name == "lk_cinfo_mk_quot") rfl)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_cinfo") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_cval_mk, lk_quot_val_mk, lk_cinfo_mk_quot])
    (f := lk_quot_mk_cinfo) hSub (by t_kernel_rfl) lk_quot_mk_cinfo_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_cinfo]; rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q
    ⟨H, ext, R, nmV, lpsV, tyE, F, hInv, hFr, hnm, hlps, hty, hRnm, hRlps, hm, hQ⟩
  unfold Func.wp lk_quot_mk_cinfo_body
  by_cases hty0 : ty = 0#64
  · subst hty0; rw [qb_optAdd_0] at hInv
    c0_hsteps; exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rwa [qb_optAdd_0])
      (fun h => absurd rfl h) hm
  · rcases hty with h1 | htyE; · exact absurd h1 hty0
    rw [qb_optAdd_ne hty0] at hInv; c0_hsteps
    have hInc := sfCanonΓL1_has_inc ro hnd
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine v2HeapInv_inc hInv (qb_live_of_reach hInv (qb_reach_mono_rcAdd1 hRnm))
      (Or.inr (Or.inr (qb_reach_mono_rcAdd1 hRnm))) hm fun m1 hle1 hInv1 hm1 => ?_
    let H1 := H.incAtN nm 1
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    have hRlps1 : HeapReach H1 (rcSupp (rcAdd1 (rcAdd1 R ty) nm)) lps :=
      qb_reach_mono_rcAdd1 (qb_reach_mono_rcAdd1 (qb_reach_le hle1.to_on hRlps))
    refine v2HeapInv_inc hInv1 (qb_live_of_reach hInv1 hRlps1) (Or.inr (Or.inr hRlps1)) hm1
      fun m2 hle2 hInv2 hm2 => ?_
    let H2 := H1.incAtN lps 1
    have hle02 := hle1.trans hle2
    have hInv2' : v2HeapInv H2 (rcAdd1 (rcAdd1 (rcAdd1 R nm) lps) ty) :=
      v2HeapInv_weaken (fun q => by dsimp only [rcAdd1]; split <;> split <;> split <;> omega) hInv2
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_cval_mk ro hnd
    dsimp only [vals, Arg.val, v2CvalMkSpec]
    refine ⟨H2, ext, R, nmV, lpsV, tyE, F, hInv2', hFr, liveNameIn_mono hle02 hnm,
      liveLpsIn_mono hle02 hlps, liveExprIn_mono hle02 htyE, hm2,
      fun cv H3 m3 hle3 hInv3 hcv hm3 => ?_⟩
    have hle03 := lkHeapLeOn_reach_trans hle02.to_on hle3
    by_cases hcv0 : cv = 0#64
    · subst hcv0; rw [ite_eq_left rfl] at hInv3
      c0_hsteps; exact hQ 0#64 H3 m3 hle03 (by rwa [qb_optAdd_0]) (fun h => absurd rfl h) hm3
    · rw [ite_eq_right hcv0] at hInv3; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_val_mk_exact ro hnd
      dsimp only [vals, Arg.val, v2QuotValMkExactSpec]
      refine ⟨H3, ext, R, ⟨nmV, lpsV, tyE⟩, F, hInv3, hFr, hcv hcv0, hm3,
        fun qv H4 m4 hle4 hInv4 hqv hm4 => ?_⟩
      have hle04 := lkHeapLeOn_reach_trans hle03 hle4
      by_cases hqv0 : qv = 0#64
      · subst hqv0; rw [qb_optAdd_0] at hInv4
        c0_hsteps; exact hQ 0#64 H4 m4 hle04 (by rwa [qb_optAdd_0]) (fun h => absurd rfl h) hm4
      · rw [qb_optAdd_ne hqv0] at hInv4; c0_hsteps
        apply wp_call_of_spec; apply sfCanonΓL1_has_v2_cinfo_mk_quot ro hnd
        dsimp only [vals, Arg.val, v2CinfoMkQuotSpec]
        exact ⟨H4, ext, R, ⟨⟨nmV, lpsV, tyE⟩, v2QuotKindOfU32 kind⟩, F, hInv4, hFr, hqv hqv0, hm4,
          fun r H5 m5 hle5 hInv5 hr hm5 => hQ r H5 m5 (lkHeapLeOn_reach_trans hle04 hle5) hInv5
            (fun hr0 => hr hr0) hm5⟩

end

#assert_std3 v2OptExprEq
#assert_std3 v2QuotPackedName
#assert_std3 v2QuotKindOfU32
#assert_std3 v2OptExprEq_mono
#assert_std3 v2ExprMkBvarExactSpec
#assert_std3 v2ExprMkAppExactSpec
#assert_std3 v2ExprMkForallExactSpec
#assert_std3 v2QuotValMkExactSpec
#assert_std3 sfCanonΓL1_has_v2_expr_mk_bvar_exact
#assert_std3 sfCanonΓL1_has_v2_expr_mk_app_exact
#assert_std3 sfCanonΓL1_has_v2_expr_mk_forall_exact
#assert_std3 sfCanonΓL1_has_v2_quot_val_mk_exact
#assert_std3 v2QuotMkNameExactSpec
#assert_std3 v2QuotMkAppExactSpec
#assert_std3 v2QuotMkApp2ExactSpec
#assert_std3 v2QuotMkApp3ExactSpec
#assert_std3 v2QuotMkForallExactSpec
#assert_std3 v2QuotMkConst1ExactSpec
#assert_std3 v2QuotMkRelTyExactSpec
#assert_std3 v2QuotMkExpEqTyExactSpec
#assert_std3 v2QuotMkExpEqReflTyExactSpec
#assert_std3 v2QuotMkTypeExactSpec
#assert_std3 v2QuotMkMkTypeExactSpec
#assert_std3 v2QuotMkLiftSanityExactSpec
#assert_std3 v2QuotMkLiftTypeExactSpec
#assert_std3 v2QuotMkIndTypeExactSpec
#assert_std3 v2QuotMkCinfoExactSpec
#assert_std3 sfCanonΓL1_has_v2_quot_mk_name_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_app_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_app2_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_app3_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_forall_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_const1_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_rel_ty_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_expected_eq_type_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_expected_eq_refl_type_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_type_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_mk_type_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_lift_sanity_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_lift_type_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_ind_type_exact
#assert_std3 sfCanonΓL1_has_v2_quot_mk_cinfo_exact

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotBuild
