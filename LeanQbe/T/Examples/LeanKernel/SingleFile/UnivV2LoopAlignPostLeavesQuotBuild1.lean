/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Ctors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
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
# V2 Loop Invariant Alignment — `v2HeapInv` Quot Builders (`lkQuotBuild_fns`)
(`SingleFile/UnivV2LoopAlignPostLeavesQuotBuild1`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Defines the `v2QuotMk*Spec` specs for all `16` `lkQuotBuild_fns` and lifts the first `8`
(`lk_quot_mk_{lps_uv,name,app,app2,app3,forall,const1,rel_ty}`) plus `10` lower-level
constructors (`lk_list_cons`, `lk_expr_mk_{bvar,sort,const,app,forall}`,
`lk_level_mk_{one,max_raw}`, `lk_quot_val_mk`, `lk_cinfo_mk_quot`) onto
`LkTwoZoneExtInv + v2HeapInv` in `sfCanonΓL1 lkSfRtLiveMod ro` (with ZERO `mpAlloc < 2^31`
bound required on `env`!); the remaining `8` (`lk_quot_mk_{expected_eq_type,
expected_eq_refl_type,type,mk_type,lift_sanity,lift_type,ind_type,cinfo}`) are lifted in
`UnivV2LoopAlignPostLeavesQuotBuild2.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild1

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open Runtime.LeanObj Runtime.Spec Runtime.Cert Runtime.ProofsLeanObj
  Runtime.ProofsLeanObj2 Runtime.ProofsTwoZoneExt
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Quot Env.Spec Env.ProofsDecl
open Kernel Wp FullWpCanon FullWpL1Env FullWpBadHdr
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_unpack_mh lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors (lkListConsExtSpec lkExprMkSortExtSpec lkExprMkConstExtSpec
  lkExprMkAppExtSpec lkLevelMkSuccExtSpec lkNameMkStrExtSpec)
open UnivAlgExprWpBase (lkExprMkBVarExtSpec lkExprMkBinderExtSpec lkPinBase_empty lkHeapPin_empty)
open UnivAlgLevelWpNormBase (lkLevelMkMaxRawExtSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn LkLiveObjAtH)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach lkHeapReachPart
  lkHeapMpzBoundWfOnReach_of_leOn)
open UnivMpzBoundLeNats (lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivMpzBoundLeLInstLvl1 (lkAlgLe_level_mk_succ)
open UnivMpzBoundLeCtors (lkAlgLe_expr_mk_bvar lkAlgLe_expr_mk_app lkAlgLe_expr_mk_binder
  lkAlgLe_level_mk_bin_raw)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_full)
open UnivTcCicEnvWpCompiled (sfLowerExtraSpecs)
open UnivAlgExprWpBeta (sfAlgExprExtraSpecs)
open UnivAlgLevelWpEquiv (sfAlgLevelExtraSpecs)
open UnivTcZeroAlgBase (sfAlgExpr_lift_full sfAlgLevel_lift_full)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar
  v2HeapInv_strictSub v2HeapInv_inc v2HeapInv_dec v2HeapInv_insert_fresh_steal)
open UnivV2SimpleIndSafeSpecs (v2LevelMkParamSpec v2ExprMkSortSpec v2ExprMkConstSpec
  v2ListConsSpec v2CvalMkSpec)
open UnivV2CapstoneWireIndBase (v2_listCons_of_ext v2_exprMkSort_of_ext v2_exprMkConst_of_ext)
open UnivV2CapstoneWireInd2Ctors (v2_mkCtorExt_step lkCinfoMkTagExtSpec lk_cinfo_mk_tag_ext_wp
  sfCanonΓL1_has_v2_cval_mk)
open UnivV2CapstoneWireInd2Builders (sfCanonΓL1_has_v2_level_mk_param)
open UnivAddDeclLeafTotalSafeBase (list_sublist_of_filter_eq_lt lkQuotAll_sub_rtCoreEnv_lt)
open FullWpL1Check (lkCore_sub_of_parts)
open UnivLeafQuotSafeCtors (region_split_byte_q)
open UnivLeafQuotSafeBuild (lkQuotBytes LkQuotNameSpecOk sfCanonΓL1_has_box)
open UnivV2LoopAlignPostLeavesBase (sfCanonΓL1_has_dec_extCore)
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
    throwError "SingleFile.UnivV2LoopAlignPostLeavesQuotBuild1 leaked arch imports: {arch.toList}"

/-! ## 0. Shared `v2OptExpr` & Low-Level `sfCanonΓL1` Lifters -/

public section

/-- Nil-absorbing expression predicate on `LkHeapMap`: either `0#64` (propagated OOM) or a live
`LkExpr` in `H`. -/
@[expose] def v2OptExpr (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ ∃ e : LkExpr, LiveExprIn H p e

/-- Nil-absorbing bag insertion: `R` when `p = 0#64`, `rcAdd1 R p` otherwise. -/
@[expose] def v2OptAdd (R : Bag) (p : BitVec 64) : Bag :=
  if p = 0#64 then R else rcAdd1 R p

end

public theorem qb_optAdd_0 (R : Bag) : v2OptAdd R 0#64 = R := by
  unfold v2OptAdd; rw [ite_eq_left rfl]

public theorem qb_optAdd_ne {R : Bag} {p : BitVec 64} (hp : p ≠ 0#64) :
    v2OptAdd R p = rcAdd1 R p := by
  unfold v2OptAdd; rw [ite_eq_right hp]

public theorem qb_rcAdd1_eq (R : Bag) (a q : BitVec 64) :
    rcAdd1 R a q = R q + if q = a then 1 else 0 := by
  unfold rcAdd1; split <;> omega

public theorem qb_optAdd_eq (R : Bag) (a q : BitVec 64) :
    v2OptAdd R a q = R q + if a ≠ 0#64 ∧ q = a then 1 else 0 := by
  unfold v2OptAdd rcAdd1; by_cases ha : a = 0#64 <;> by_cases hq : q = a <;> simp [ha, hq]

public theorem qb_reach_mono_rcAdd1 {H : LkHeapMap} {R : Bag} {x p : BitVec 64}
    (hr : HeapReach H (rcSupp R) p) : HeapReach H (rcSupp (rcAdd1 R x)) p :=
  heapReach_mono_root (fun q hq => by dsimp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega) p hr

public theorem qb_reach_mono_optAdd {H : LkHeapMap} {R : Bag} {x p : BitVec 64}
    (hr : HeapReach H (rcSupp R) p) : HeapReach H (rcSupp (v2OptAdd R x)) p := by
  by_cases hx : x = 0#64
  · rw [hx, qb_optAdd_0]; exact hr
  · rw [qb_optAdd_ne hx]; exact qb_reach_mono_rcAdd1 hr

public theorem qb_optExpr_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hpS : p ≠ 0#64 → S p) (he : v2OptExpr H p) :
    v2OptExpr H' p := by
  rcases he with rfl | ⟨e, he⟩
  · exact Or.inl rfl
  · have hne : p ≠ 0#64 := by
      cases e with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hc.1
      | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hc.1
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hc.1
      | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hc.1
    exact Or.inr ⟨e, liveExprIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root (hpS hne)) he⟩

public theorem qb_v2_decOpt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hFr : LkExtFramed ext F)
    (hInv : v2HeapInv H (v2OptAdd R p))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hk : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var p, ()) k) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
  by_cases hp0 : p = 0#64
  · subst hp0; rw [qb_optAdd_0] at hInv
    exact v2HeapInv_dec hFr (v2HeapInv_add_scalar hInv (Or.inl rfl)) hm fun r H' m' hle _ h' hm' =>
      hk r H' m' hle h' hm'
  · rw [qb_optAdd_ne hp0] at hInv
    exact v2HeapInv_dec hFr hInv hm fun r H' m' hle _ h' hm' => hk r H' m' hle h' hm'

private theorem qb_reachL1_mem (f : Fn)
    (h : (UnivTcBudgetStepSoundL1.sfTcReachL1Fns.map Fn.name).contains f.name = true)
    (hf : UnivTcBudgetStepSoundL1.sfTcReachL1Fns.filter (fun g : Fn => g.name == f.name) = [f]) :
    f ∈ UnivTcBudgetStepSoundL1.sfTcReachL1Fns := by
  obtain ⟨g, hg, hnm⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  have hmem : g ∈ UnivTcBudgetStepSoundL1.sfTcReachL1Fns.filter (fun g : Fn => g.name == f.name) :=
    List.mem_filter.mpr ⟨hg, beq_iff_eq.mpr hnm⟩
  rw [hf, List.mem_singleton] at hmem; exact hmem ▸ hg

private theorem bytes_snoc_q {p : BitVec 64} {bs : List UInt8} {b : BitVec 8}
    (hlen : bs.length + 1 ≤ 2 ^ 64) :
    (bytes p bs ⋆ cell (t := i8) (p + BitVec.ofNat 64 bs.length) b) =
      bytes p (bs ++ [b.toNat.toUInt8]) := by
  have hb : cell (t := i8) (p + BitVec.ofNat 64 bs.length) b =
      bytes (p + BitVec.ofNat 64 bs.length) [b.toNat.toUInt8] := by
    rw [FC.cell_i8_eq_bytes, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
    have hu : (b.toNat.toUInt8.toNat : Int) = (b.toNat : Int) := by simp [Nat.toUInt8]
    rw [← hu, toBytes_u8]
  rw [hb]; unfold bytes; exact (Mem.At_append_sep bs [b.toNat.toUInt8] p (by simp; omega)).symm

private theorem qb_has_lower {f : Fn} {S : Spec f.as f.rs} (ro : RoState)
    (hmem : ⟨f.name, f.as, f.rs, S, false⟩ ∈ sfLowerExtraSpecs sfBotCodeSpec)
    (hc : (UnivTcBudgetStepSoundL1.sfTcReachL1Fns.map Fn.name).contains f.name = true)
    (hf : UnivTcBudgetStepSoundL1.sfTcReachL1Fns.filter (fun g : Fn => g.name == f.name) = [f]) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hnd : ((sfLowerExtraSpecs sfBotCodeSpec).map (fun e => e.name)).Nodup := by
    unfold sfLowerExtraSpecs; decide
  have hsat := Env.Sat.ofTable_self hnd
  have hHas := Env.Sat.has_of_noExit_false hsat hmem rfl
  exact fun xs m Q X hs => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 (Ψ := sfBotCodeSpec) ro
    (fun _ _ _ _ _ _ _ _ _ h => h.elim) (qb_reachL1_mem f hc hf)
    (sfMpzBoundLe_lift_asm
      (fun xs' m' Q' X' hs' => Or.inl (Or.inl (Or.inr (hHas xs' m' Q' X' hs')))) xs m Q X hs)

private theorem qb_has_algE {f : Fn} {S : Spec f.as f.rs} (ro : RoState)
    (hmem : ⟨f.name, f.as, f.rs, S, false⟩ ∈ sfAlgExprExtraSpecs)
    (hc : (UnivTcBudgetStepSoundL1.sfTcReachL1Fns.map Fn.name).contains f.name = true)
    (hf : UnivTcBudgetStepSoundL1.sfTcReachL1Fns.filter (fun g : Fn => g.name == f.name) = [f]) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hnd : (sfAlgExprExtraSpecs.map (fun e => e.name)).Nodup := by
    unfold sfAlgExprExtraSpecs; decide
  have hsat := Env.Sat.ofTable_self hnd
  have hHas := Env.Sat.has_of_noExit_false hsat hmem rfl
  exact fun xs m Q X hs => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 (Ψ := sfBotCodeSpec) ro
    (fun _ _ _ _ _ _ _ _ _ h => h.elim) (qb_reachL1_mem f hc hf)
    (sfMpzBoundLe_lift_full (sfAlgExpr_lift_full
      (fun xs' m' Q' X' hs' => Or.inr (hHas xs' m' Q' X' hs'))) xs m Q X hs)

private theorem qb_has_algLvl {f : Fn} {S : Spec f.as f.rs} (ro : RoState)
    (hmem : ⟨f.name, f.as, f.rs, S, false⟩ ∈ sfAlgLevelExtraSpecs)
    (hc : (UnivTcBudgetStepSoundL1.sfTcReachL1Fns.map Fn.name).contains f.name = true)
    (hf : UnivTcBudgetStepSoundL1.sfTcReachL1Fns.filter (fun g : Fn => g.name == f.name) = [f]) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hnd : (sfAlgLevelExtraSpecs.map (fun e => e.name)).Nodup := by
    unfold sfAlgLevelExtraSpecs; decide
  have hsat := Env.Sat.ofTable_self hnd
  have hHas := Env.Sat.has_of_noExit_false hsat hmem rfl
  exact fun xs m Q X hs => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 (Ψ := sfBotCodeSpec) ro
    (fun _ _ _ _ _ _ _ _ _ h => h.elim) (qb_reachL1_mem f hc hf)
    (sfMpzBoundLe_lift_full (sfAlgLevel_lift_full
      (fun xs' m' Q' X' hs' => Or.inr (hHas xs' m' Q' X' hs'))) xs m Q X hs)

/-! ## 1. Low-Level `v2HeapInv` Constructor Specs & Lifters -/

public section

@[expose] def v2ExprMkBvarSpec : Spec [i64, i64] [i64] :=
  fun (rt, idx, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (n : Nat) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧ LiveNatIn H idx n ∧ isTaggedScalar idx = true ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2ExprMkAppSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, fn, arg, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (fnE argE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 R fn) arg) ∧ LkExtFramed ext F ∧
      LiveExprIn H fn fnE ∧ LiveExprIn H arg argE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2ExprMkForallSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, ty, body, bi, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmN : LkName) (tyE bdE : LkExpr)
      (biE : LkBinderInfo) (F : Mem 64 → Prop),
      bi = biE.toU8.setWidth 32 ∧
      v2HeapInv H (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body) ∧ LkExtFramed ext F ∧
      LiveNameIn H nm nmN ∧ LiveExprIn H ty tyE ∧ LiveExprIn H body bdE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2LevelMkOneSpec : Spec [i64] [i64] :=
  fun (rt, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        (r ≠ 0#64 → LiveLevelIn H' r (.succ .zero) ∧ (LkLevel.succ .zero).DepthBounded) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2LevelMkMaxRawSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, u, v, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (lu lv : LkLevel) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 R u) v) ∧ LkExtFramed ext F ∧
      LiveLevelIn H u lu ∧ LiveLevelIn H v lv ∧ lu.DepthBounded ∧ lv.DepthBounded ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        (r ≠ 0#64 → LiveLevelIn H' r (.max lu lv) ∧ (LkLevel.max lu lv).DepthBounded) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotValMkSpec : Spec [i64, i64, i32] [i64] :=
  fun (rt, cvP, _kind, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (cv : LkConstantVal) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 R cvP) ∧ LkExtFramed ext F ∧
      LkConstantVal.Realizes H LkPersistMap.empty cv cvP ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        (r ≠ 0#64 → ∃ qk : LkQuotKind, LkQuotVal.Realizes H' LkPersistMap.empty ⟨cv, qk⟩ r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2CinfoMkQuotSpec : Spec [i64, i64] [i64] :=
  fun (rt, qvP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (qv : LkQuotVal) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 R qvP) ∧ LkExtFramed ext F ∧
      LkQuotVal.Realizes H LkPersistMap.empty qv qvP ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        (r ≠ 0#64 → LiveCInfoIn H' r (.quotInfo qv)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

theorem sfCanonΓL1_has_v2_list_cons {α : Type} {ElemReal : LkHeapMap → BitVec 64 → α → Prop}
    (hMono : ∀ {H H' p a}, H ⊆_heap H' → ElemReal H p a → ElemReal H' p a) (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_cons" (v2ListConsSpec ElemReal) :=
  fun xs m Q X hs => qb_has_lower (f := lk_list_cons) ro
    (by unfold sfLowerExtraSpecs; repeat (first | apply List.Mem.head | apply List.Mem.tail))
    (by t_kernel_rfl) (by t_kernel_rfl) xs m Q X (v2_listCons_of_ext (ElemReal :=
      ElemReal) hMono hs)

theorem sfCanonΓL1_has_v2_expr_mk_sort (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_sort" v2ExprMkSortSpec :=
  fun xs m Q X hs => qb_has_lower (f := lk_expr_mk_sort) ro
    (by unfold sfLowerExtraSpecs; repeat (first | apply List.Mem.head | apply List.Mem.tail))
    (by t_kernel_rfl) (by t_kernel_rfl) xs m Q X (v2_exprMkSort_of_ext hs)

theorem sfCanonΓL1_has_v2_expr_mk_const (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_const" v2ExprMkConstSpec :=
  fun xs m Q X hs => qb_has_lower (f := lk_expr_mk_const) ro
    (by unfold sfLowerExtraSpecs; repeat (first | apply List.Mem.head | apply List.Mem.tail))
    (by t_kernel_rfl) (by t_kernel_rfl) xs m Q X (v2_exprMkConst_of_ext hs)

theorem sfCanonΓL1_has_v2_expr_mk_bvar (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_bvar" v2ExprMkBvarSpec := by
  rintro ⟨rt, idx, ⟨⟩⟩ m Q X ⟨H, ext, R, n, F, hInv, hFr, hn, hsc, hm, hQ⟩
  refine qb_has_algE (f := lk_expr_mk_bvar) ro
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
    (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr ⟨.bvar n, hres hr0⟩) hm'

theorem sfCanonΓL1_has_v2_expr_mk_app (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_app" v2ExprMkAppSpec := by
  rintro ⟨rt, fn, arg, ⟨⟩⟩ m Q X ⟨H, ext, R, fnE, argE, F, hInv, hFr, hfn, harg, hm, hQ⟩
  refine qb_has_lower (f := lk_expr_mk_app) ro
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
    (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr ⟨.app fnE argE, (hres hr0).2⟩) hm'

theorem sfCanonΓL1_has_v2_expr_mk_forall (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_forall" v2ExprMkForallSpec := by
  rintro ⟨rt, nm, ty, body, bi, ⟨⟩⟩ m Q X
    ⟨H, ext, R, nmN, tyE, bdE, biE, F, rfl, hInv, hFr, hnm, hty, hbd, hm, hQ⟩
  refine qb_has_algE (f := lk_expr_mk_forall) ro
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
    Nat.zero_le _)
    hInv.1 hnm hty hbd hm fun r H' m' _ hle _ hSt' hm' hres => ?_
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
    (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr ⟨.forallE nmN tyE bdE biE, (hres hr0).2⟩) hm'

theorem sfCanonΓL1_has_v2_level_mk_one (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_one" v2LevelMkOneSpec := by
  have hL : List.Sublist [lk_level_mk_succ, lk_level_mk_one] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f : Fn =>
      f.name == "lk_level_mk_succ" || f.name == "lk_level_mk_one")
      rfl
  have hCore : List.Sublist [lk_level_mk_succ, lk_level_mk_one] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hSub : List.Sublist ([lk_level_mk_succ] ++ [lk_level_mk_one]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_level_mk_succ]) (f := lk_level_mk_one)
    hSub (by t_kernel_rfl) lk_level_mk_one_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_level_mk_one]; rintro ⟨rt, ⟨⟩⟩ m Q ⟨H, ext, R, F, hInv, hFr, hm, hQ⟩
  unfold Func.wp lk_level_mk_one_body
  apply wp_call_of_spec
  apply qb_has_lower (f := lk_level_mk_succ) ro
    (by unfold sfLowerExtraSpecs; repeat (first | apply List.Mem.head | apply List.Mem.tail))
    (by t_kernel_rfl) (by t_kernel_rfl)
  dsimp only [vals, Arg.val]
  have hInv1 := v2HeapInv_add_scalar (s := 1#64) hInv (Or.inr (by decide))
  refine lkAlgLe_level_mk_succ hFr hInv1.1 (lu := .zero) rfl
    (by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide) hm
    fun r H' m' hle hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hInv.1.2.1
    (fun q hq => hInv.1.2.2.2.2.2.2.2 q hq) hInv.2 (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (v2OptAdd R r)) := by
    by_cases hr0 : r = 0#64
    · rw [hr0, qb_optAdd_0]; exact hBbase
    · rw [qb_optAdd_ne hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (UnivMpzBoundLeNats.liveLevelIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2.1
          trivial)
  exact hQ r H' m' hle ⟨hSt', hB'⟩ (fun hr0 => (hres hr0).2) hm'

theorem sfCanonΓL1_has_v2_level_mk_max_raw (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_max_raw" v2LevelMkMaxRawSpec := by
  rintro ⟨rt, u, v, ⟨⟩⟩ m Q X ⟨H, ext, R, lu, lv, F, hInv, hFr, hu, hv, hdbU, hdbV, hm, hQ⟩
  refine qb_has_algLvl (f := lk_level_mk_max_raw) ro
    (by unfold sfAlgLevelExtraSpecs; repeat (first | apply List.Mem.head | apply List.Mem.tail))
    (by t_kernel_rfl) (by t_kernel_rfl) (rt, u, v, ()) m Q X ?_
  have hSub := v2HeapInv_strictSub hInv
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp (rcAdd1 (rcAdd1 R u) v))) H
      (lkHeapReachPart H (rcSupp (rcAdd1 (rcAdd1 R u) v))) :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have huNb := UnivMpzBoundLeNats.liveLevelIn_to_natsBound hSub.2.1
    (liveLevelIn_mono_on hLeSub (heapClosed_reach _ _)
      (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp; omega)) hu)
  have hvNb := UnivMpzBoundLeNats.liveLevelIn_to_natsBound hSub.2.1
    (liveLevelIn_mono_on hLeSub (heapClosed_reach _ _)
      (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) hv)
  have hB0 : LkHeapMpzBoundWfOnReach H (rcSupp R) :=
    ⟨hInv.2.1, fun p o a s d ls c hr hp hpay =>
      hInv.2.2 p o a s d ls c (qb_reach_mono_rcAdd1 (qb_reach_mono_rcAdd1 hr)) hp hpay⟩
  have hLive0 : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
    hInv.1.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; unfold rcAdd1; split <;> split <;> omega)
  unfold UnivAlgLevelWpNormBase.lkLevelMkMaxRawExtSpec
  refine lkAlgLe_level_mk_bin_raw (X := X) false hFr lkPinBase_empty (lkHeapPin_empty H)
    (fun _ => Nat.zero_le _) hInv.1 hu hv hdbU hdbV hm fun r H' m' _ hle _ hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hInv.1.2.1 hLive0 hB0 (fun _ h => h)
    hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (v2OptAdd R r)) := by
    by_cases hr0 : r = 0#64
    · rw [hr0, qb_optAdd_0]; exact hBbase
    · rw [qb_optAdd_ne hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (UnivMpzBoundLeNats.liveLevelIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2.1
          ⟨huNb, hvNb⟩)
  exact hQ r H' m' hle ⟨hSt', hB'⟩ (fun hr0 => (hres hr0).2) hm'

theorem sfCanonΓL1_has_v2_quot_val_mk (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_val_mk" v2QuotValMkSpec := by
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
  let qk : LkQuotKind := if kind = 1#32 then .ctor else if kind = 2#32 then .lift
    else if kind = 3#32 then .ind else .type
  have hkb : (if kind.ule 3#32 then kind else 0#32).setWidth 8 = qk.toU8 := by
    dsimp only [qk]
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
    hFr
    (by simpa [UnivAlgExprWpBase.rcAddList] using hInv)
    (by simpa [UnivAlgExprWpBase.rcAddList] using hInv) hm fun r H' m' hres => by
      rcases hres with ⟨rfl, hle, hInv', hm'⟩ | ⟨hrNe, hsub, hInv', hC, _, hm'⟩
      · exact hQ 0#64 H' m' hle (by rwa [qb_optAdd_0]) (fun h => absurd rfl h) hm'
      · exact hQ r H' m' hsub.to_on (by rwa [qb_optAdd_ne hrNe])
          (fun _ => ⟨qk, cvP, by simpa [UInt8.ofBitVec] using hC,
            lkConstantVal_realizes_mono hsub.to_lkHeapMono hcv⟩) hm'
  -- Step `lk_quot_val_mk` directly using `hMk`.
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

theorem sfCanonΓL1_has_v2_cinfo_mk_quot (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_quot" v2CinfoMkQuotSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set") rfl
  have hCore : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hD : List.Sublist [lk_cinfo_mk_tag, lk_cinfo_mk_quot] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (fun f : Fn =>
      f.name == "lk_cinfo_mk_tag" || f.name == "lk_cinfo_mk_quot")
      rfl
  have hSub : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_cinfo_mk_tag] ++
      [lk_cinfo_mk_quot]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hD (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hTagSub : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set] ++ [lk_cinfo_mk_tag])
      lkSfRtCoreEnv_fns := by
    have hD0 : List.Sublist [lk_cinfo_mk_tag] lkDecl_fns :=
      list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_cinfo_mk_tag") rfl
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hD0 (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hTag : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_tag" lkCinfoMkTagExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
      (f := lk_cinfo_mk_tag) hTagSub (by t_kernel_rfl) lk_cinfo_mk_tag_wf (by t_kernel_rfl)
      (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
        lk_cinfo_mk_tag_ext_wp _ (sfCanonΓL1_has_dec_extCore ro)
          (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_ctor_set ro hnd) xs m Q _ hs)
  have hSubQ : List.Sublist ([lk_cinfo_mk_tag] ++ [lk_cinfo_mk_quot]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) hD (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_cinfo_mk_tag]) (f := lk_cinfo_mk_quot) hSubQ
    (by t_kernel_rfl) lk_cinfo_mk_quot_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_cinfo_mk_quot]; rintro ⟨rt, qvP, ⟨⟩⟩ m Q ⟨H, ext, R, qv, F, hInv, hFr, hqv, hm, hQ⟩
  unfold Func.wp lk_cinfo_mk_quot_body
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkCinfoMkTagExtSpec]
  rw [ite_eq_right (by decide)]
  exact v2_mkCtorExt_step (rt := rt) (tag := 4) (objs := [qvP]) (drops := [qvP])
    (scBytes := []) (by decide)
    (by simp only [List.length_cons, List.length_nil]; unfold lkMaxCtorNumObjs; decide) (by simp)
    (by simp only [List.length_cons, List.length_nil]
        unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize allocCap slabStride slabSizeToClass; decide)
    hFr (by simpa [UnivAlgExprWpBase.rcAddList] using hInv)
    (by simpa [UnivAlgExprWpBase.rcAddList] using hInv) hm fun r H' m' hres => by
      c0_hsteps
      rcases hres with ⟨rfl, hle, hInv', hm'⟩ | ⟨hrNe, hsub, hInv', hC, _, hm'⟩
      · exact hQ 0#64 H' m' hle (by rwa [qb_optAdd_0]) (fun h => absurd rfl h) hm'
      · exact hQ r H' m' hsub.to_on (by rwa [qb_optAdd_ne hrNe])
          (fun _ =>
            let ⟨cvp, hC0, hcv0⟩ := hqv
            ⟨qvP, hC, cvp, lkTwoZoneCtor_mono hsub.to_lkHeapMono hC0,
              lkConstantVal_realizes_mono hsub.to_lkHeapMono hcv0⟩) hm'

end

/-! ## 2. Uniform `v2HeapInv` Specs & Lifters for All `16` Non-Trivial `lkQuotBuild_fns` -/

public section

@[expose] def v2QuotMkLpsUvSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmU, nmV, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (vU vV : LkName) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧ LiveNameIn H nmU vU ∧ LiveNameIn H nmV vV ∧
      HeapReach H (rcSupp R) nmU ∧ HeapReach H (rcSupp R) nmV ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        (r ≠ 0#64 → LiveLpsIn H' r [vU, vV]) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkNameSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pre, spec, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (vPre : LkName) (F : Mem 64 → Prop),
      LkQuotNameSpecOk spec ∧ v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H pre vPre ∧ (pre ≠ 1#64 → HeapReach H (rcSupp R) pre) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        (r ≠ 0#64 → ∃ nm : LkName, LiveNameIn H' r nm) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkAppSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, f, a, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H (v2OptAdd (v2OptAdd R f) a) ∧ LkExtFramed ext F ∧
      v2OptExpr H f ∧ v2OptExpr H a ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkApp2Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, f, a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H (v2OptAdd (v2OptAdd (v2OptAdd R f) a) b) ∧ LkExtFramed ext F ∧
      v2OptExpr H f ∧ v2OptExpr H a ∧ v2OptExpr H b ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkApp3Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, f, a, b, c, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H (v2OptAdd (v2OptAdd (v2OptAdd (v2OptAdd R f) a) b) c) ∧ LkExtFramed ext F ∧
      v2OptExpr H f ∧ v2OptExpr H a ∧ v2OptExpr H b ∧ v2OptExpr H c ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkForallSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nmSpec, dom, body, bi, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (biE : LkBinderInfo) (F : Mem 64 → Prop),
      LkQuotNameSpecOk nmSpec ∧ bi = biE.toU8.setWidth 32 ∧
      v2HeapInv H (v2OptAdd (v2OptAdd R dom) body) ∧ LkExtFramed ext F ∧
      v2OptExpr H dom ∧ v2OptExpr H body ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkConst1Spec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nm, lvl, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmV : LkName) (lvV : LkLevel) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧ LiveNameIn H nm nmV ∧ LiveLevelIn H lvl lvV ∧
      lvV.DepthBounded ∧ HeapReach H (rcSupp R) nm ∧ HeapReach H (rcSupp R) lvl ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkRelTySpec : Spec [i64] [i64] :=
  fun (rt, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkExpEqTySpec : Spec [i64, i64] [i64] :=
  fun (rt, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (uV : LkName) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧ LiveNameIn H uNm uV ∧ HeapReach H (rcSupp R) uNm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkExpEqReflTySpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmEq, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (eqV uV : LkName) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧ LiveNameIn H nmEq eqV ∧ LiveNameIn H uNm uV ∧
      HeapReach H (rcSupp R) nmEq ∧ HeapReach H (rcSupp R) uNm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkTypeSpec : Spec [i64, i64] [i64] :=
  fun (rt, lvlU, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (lvU : LkLevel) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧ LiveLevelIn H lvlU lvU ∧ lvU.DepthBounded ∧
      HeapReach H (rcSupp R) lvlU ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkLiftTypeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, nmEq, nmQ, lvlU, lvlV, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (eqV qV : LkName) (luV lvV : LkLevel)
      (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H nmEq eqV ∧ LiveNameIn H nmQ qV ∧ LiveLevelIn H lvlU luV ∧
        LiveLevelIn H lvlV lvV ∧
      luV.DepthBounded ∧ lvV.DepthBounded ∧
      HeapReach H (rcSupp R) nmEq ∧ HeapReach H (rcSupp R) nmQ ∧
      HeapReach H (rcSupp R) lvlU ∧ HeapReach H (rcSupp R) lvlV ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkIndTypeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, nmQ, nmMk, lvlU, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (qV mkV : LkName) (luV : LkLevel)
      (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H nmQ qV ∧ LiveNameIn H nmMk mkV ∧ LiveLevelIn H lvlU luV ∧ luV.DepthBounded ∧
      HeapReach H (rcSupp R) nmQ ∧ HeapReach H (rcSupp R) nmMk ∧ HeapReach H (rcSupp R) lvlU ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

@[expose] def v2QuotMkCinfoSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, lps, ty, _kind, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmV : LkName) (lpsV : List LkName)
      (F : Mem 64 → Prop),
      v2HeapInv H (v2OptAdd R ty) ∧ LkExtFramed ext F ∧
      LiveNameIn H nm nmV ∧ LiveLpsIn H lps lpsV ∧ v2OptExpr H ty ∧
      HeapReach H (rcSupp R) nm ∧ HeapReach H (rcSupp R) lps ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' (v2OptAdd R r) →
        (r ≠ 0#64 → ∃ qv : LkQuotVal, LiveCInfoIn H' r (.quotInfo qv)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

end

-- Step helper for `lk_quot_mk_bvar` (`lk_box k` + `lk_expr_mk_bvar`).
public theorem qb_bvar_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hBVar : Γ.Has "lk_expr_mk_bvar" v2ExprMkBvarSpec)
    {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (n : Nat) (hsm : n ≤ 4) (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "lk_box" (.imm (BitVec.ofNat 64 n), ()) fun pb =>
      .call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_bvar" (.var rt, .var pb.1, ()) k) m := by
  apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
  apply wp_call_of_spec; apply hBVar; dsimp only [vals, Arg.val, v2ExprMkBvarSpec]
  have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 n)) = true := by
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have hlt : n ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
  have hn : LiveNatIn H (lkBox (BitVec.ofNat 64 n)) n :=
    Or.inl (Or.inl ⟨hlt, rfl⟩)
  exact ⟨H, ext, R, n, F, hInv, hFr, hn, hsc, hm, hk⟩

public theorem qb_sort0_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hSort : Γ.Has "lk_expr_mk_sort" v2ExprMkSortSpec)
    {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_sort" (.var rt, .imm 1#64, ()) k)
      m := by
  apply wp_call_of_spec; apply hSort; dsimp only [vals, Arg.val, v2ExprMkSortSpec]
  exact ⟨H, ext, R, .zero, F, v2HeapInv_add_scalar hInv (Or.inr (by decide)), hFr, rfl,
    by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide, hm,
    fun r H' m' hle hInv' hr hm' =>
      hk r H' m' hle hInv' (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr ⟨.sort .zero,
        hr hr0⟩) hm'⟩

public theorem qb_live_of_reach {H : LkHeapMap} {R : Bag} {p : BitVec 64}
    (hInv : v2HeapInv H R) (hr : HeapReach H (rcSupp R) p) : LkLiveObjAtH H p := by
  induction hr with
  | root hq => exact hInv.1.2.2.2.2.2.2.2 _ hq
  | step _ hedge _ =>
    rcases hedge with ⟨_, objs, _, ⟨_, _, hO⟩, hmem⟩ | ⟨es, ⟨_, _, hO⟩, hmem⟩
    · rcases hO with ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩
      · exact hInv.1.2.1 _ o ho _ (by rw [hpay]; exact hmem)
      · cases hp
    · rcases hO with ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hp, _⟩
      · exact hInv.1.2.1 _ o ho _ (by rw [hpay]; exact hmem)
      · cases hp

public theorem qb_inc_sort_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hSort : Γ.Has "lk_expr_mk_sort" v2ExprMkSortSpec)
    {rt lvl : BitVec 64} {lv : LkLevel} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F)
    (hlv : LiveLevelIn H lvl lv) (hdb : lv.DepthBounded) (hRlv : HeapReach H (rcSupp R) lvl)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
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
      (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr ⟨.sort lv, hr hr0⟩) hm2⟩

public theorem qb_sort_owned_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hSort : Γ.Has "lk_expr_mk_sort" v2ExprMkSortSpec)
    {rt lvl : BitVec 64} {lv : LkLevel} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H (rcAdd1 R lvl)) (hFr : LkExtFramed ext F)
    (hlv : LiveLevelIn H lvl lv) (hdb : lv.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2HeapInv H' (v2OptAdd R r) → v2OptExpr H' r →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_sort" (.var rt, .var lvl, ()) k)
      m := by
  apply wp_call_of_spec; apply hSort; dsimp only [vals, Arg.val, v2ExprMkSortSpec]
  exact ⟨H, ext, R, lv, F, hInv, hFr, hlv, hdb, hm, fun r H' m' hle hInv' hr hm' =>
    hk r H' m' hle
      (by by_cases hr0 : r = 0#64
          · rw [hr0, qb_optAdd_0]; rwa [ite_eq_left hr0] at hInv'
          · rw [qb_optAdd_ne hr0]; rwa [ite_eq_right hr0] at hInv')
      (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr ⟨.sort lv, hr hr0⟩) hm'⟩

public theorem qb_reach_le {H0 H1 : LkHeapMap} {R : Bag} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1) (hp : HeapReach H0 (rcSupp R) p) :
    HeapReach H1 (rcSupp R) p :=
  UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle
    (fun _ hq => TwoZoneReach.root hq) p hp

public theorem qb_sub_q (csCore : List Fn) (csDecl : List Fn) (csQ : List Fn) (f : Fn)
    (hC : List.Sublist csCore lkCoreFullMod.fns)
    (hD : List.Sublist csDecl lkDecl_fns)
    (hQ : List.Sublist (csQ ++ [f]) lkQuot_fns) :
    List.Sublist ((csCore ++ csDecl ++ csQ) ++ [f]) lkSfRtCoreEnv_fns := by
  have h := lkQuotAll_sub_rtCoreEnv_lt hC hD (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) hQ
  simpa only [List.nil_append, List.append_nil, List.append_assoc] using h

public theorem qb_sub_core {csO csN csL csE : List Fn}
    (hO : List.Sublist csO lkObj_fns) (hN : List.Sublist csN lkName_fns)
    (hL : List.Sublist csL lkLevel_fns) (hE : List.Sublist csE lkExpr_fns) :
    List.Sublist (csO ++ csN ++ csL ++ csE) lkCoreFullMod.fns := by
  have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN hL hE
    (List.nil_sublist _) (List.nil_sublist _)
  simpa only [List.nil_append, List.append_nil, List.append_assoc] using h

public section

theorem sfCanonΓL1_has_v2_quot_mk_lps_uv (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_lps_uv" v2QuotMkLpsUvSpec := by
  have hSub := qb_sub_q [lk_inc, lk_list_cons] [] [] lk_quot_mk_lps_uv
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_inc") rfl)
      (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_list_cons") rfl)
        (List.nil_sublist _))
    (List.nil_sublist _) (list_sublist_of_filter_eq_lt (fun f : Fn =>
      f.name == "lk_quot_mk_lps_uv") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_inc, lk_list_cons]) (f := lk_quot_mk_lps_uv)
    hSub (by t_kernel_rfl) lk_quot_mk_lps_uv_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_lps_uv]; rintro ⟨rt, nmU, nmV, ⟨⟩⟩ m Q
    ⟨H, ext, R, vU, vV, F, hInv, hFr, hU, hV, hRU, hRV, hm, hQ⟩
  unfold Func.wp lk_quot_mk_lps_uv_body
  have hCons := sfCanonΓL1_has_v2_list_cons (ElemReal := LiveNameIn)
    (fun hle h => liveNameIn_mono hle h) ro
  apply wp_call_of_spec; apply sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
  refine v2HeapInv_inc hInv (qb_live_of_reach hInv hRV) (Or.inr (Or.inr hRV)) hm
    fun m1 hle1 hInv1 hm1 => ?_
  let H1 := H.incAtN nmV 1
  apply wp_call_of_spec; apply hCons; dsimp only [vals, Arg.val, v2ListConsSpec]
  refine ⟨H1, ext, R, vV, [], F, v2HeapInv_add_scalar hInv1 (Or.inr (by decide)), hFr,
    liveNameIn_mono hle1 hV, rfl, hm1, fun tl H2 m2 hle2 hInv2 htl hm2 => ?_⟩
  have hle02 := lkHeapLeOn_reach_trans hle1.to_on hle2
  by_cases htl0 : tl = 0#64
  · subst htl0; rw [ite_eq_left rfl] at hInv2
    c0_hsteps; exact hQ 0#64 H2 m2 hle02 (by rwa [qb_optAdd_0]) (fun h => absurd rfl h) hm2
  · rw [ite_eq_right htl0] at hInv2
    c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
    have hRU2 : HeapReach H2 (rcSupp (rcAdd1 R tl)) nmU :=
      qb_reach_mono_rcAdd1 (qb_reach_le hle02 hRU)
    refine v2HeapInv_inc hInv2 (qb_live_of_reach hInv2 hRU2) (Or.inr (Or.inr hRU2)) hm2
      fun m3 hle3 hInv3 hm3 => ?_
    let H3 := H2.incAtN nmU 1
    apply wp_call_of_spec; apply hCons; dsimp only [vals, Arg.val, v2ListConsSpec]
    have hInv3' : v2HeapInv H3 (rcAdd1 (rcAdd1 R nmU) tl) :=
      v2HeapInv_weaken (fun q => by dsimp only [rcAdd1]; split <;> split <;> omega) hInv3
    have hU3 := liveNameIn_mono hle3 (liveNameIn_mono_on hle02 (heapClosed_reach _ _) hRU hU)
    refine ⟨H3, ext, R, vU, [vV], F, hInv3', hFr, hU3, liveLpsIn_mono hle3 (htl htl0), hm3,
      fun r H4 m4 hle4 hInv4 hr hm4 => hQ r H4 m4
        (lkHeapLeOn_reach_trans hle02 (lkHeapLeOn_reach_trans hle3.to_on hle4))
        (by by_cases hr0 : r = 0#64
            · rw [hr0, qb_optAdd_0]; rwa [ite_eq_left hr0] at hInv4
            · rw [qb_optAdd_ne hr0]; rwa [ite_eq_right hr0] at hInv4)
        hr hm4⟩

private theorem qb_bytes_u64_at24 (p h : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 h) = cell64 (p + 24#64) h := rfl

private theorem qb_quot_mk_name_tail (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pre s : BitVec 64} {H0 H1 : LkHeapMap} {ext : AllocMap} {R : Bag}
    {vPre : LkName} {strBs : List UInt8} {F : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]}
    (hle1 : H0 ⊆_heap H1) (hInv1 : v2HeapInv H1 (rcAdd1 R s)) (hFr : LkExtFramed ext F)
    (hPre1 : LiveNameIn H1 pre vPre) (hStr1 : LiveStrIn H1 s strBs)
    (hRPre : pre ≠ 1#64 → HeapReach H0 (rcSupp R) pre)
    (hmTZ1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F) m1)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' → v2HeapInv H' (v2OptAdd R r) →
      (r ≠ 0#64 → ∃ nm : LkName, LiveNameIn H' r nm) →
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
        qb_bytes_u64_at24 pre (LkName.str pa pb).hash
      rw [hCell24] at hmC; exact ⟨_, by fperm hmC⟩
    | num pa pb =>
      rcases hPre2 with ⟨pp, sp, hc, _, _⟩
      rw [ite_eq_right (by rw [hc.2.1]; decide)]
      obtain ⟨hdr, R0, _, _, _, hmC⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinvL2 hc
      have hCell24 : bytes (pre + BitVec.ofNat 64 (8 + [pp, sp].length * 8))
          (scalarToBytes i64 (LkName.num pa pb).hash) =
          cell64 (pre + 24#64) (LkName.num pa pb).hash :=
        qb_bytes_u64_at24 pre (LkName.num pa pb).hash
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
      hNmHash ▸ qb_bytes_u64_at24 p nmOut.hash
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
      (fun _ => ⟨nmOut, pre, s, hC3, liveNameIn_mono hle3 hPre2, by
        rcases hStr2 with ⟨h1, h2, h3, ⟨o, sz, ac, ul, ho, htg, hpy, hlen⟩ | ⟨_, _, _, _, hp, _⟩⟩
        · obtain ⟨o3, ho3, hpy3, htg3, _, _⟩ := hle3 s o trivial ho
          exact ⟨h1, h2, h3, Or.inl ⟨o3, sz, ac, ul, ho3, htg3 ▸ htg, hpy3.trans hpy, hlen⟩⟩
        · cases hp⟩)
      hmTZ3

theorem sfCanonΓL1_has_v2_quot_mk_name (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_name" v2QuotMkNameSpec := by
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
                have hsn := bytes_snoc_q (p := s + 32#64) (bs := lkQuotBytes i.toNat rawB)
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
            have hsn0 := bytes_snoc_q (p := s + 32#64) (bs := strBs) (b := 0#8) (by omega)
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
            exact qb_quot_mk_name_tail ro hnd hle1 hInv1 hFr (liveNameIn_mono hle1 hPre) hStr1
              hRPre hmTZ1 hQ

theorem sfCanonΓL1_has_v2_quot_mk_app (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_app" v2QuotMkAppSpec := by
  have hSub := qb_sub_q [lk_dec, lk_expr_mk_app] [] [] lk_quot_mk_app
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_dec") rfl)
      (List.nil_sublist _)
      (List.nil_sublist _) (list_sublist_of_filter_eq_lt (fun f : Fn =>
        f.name == "lk_expr_mk_app") rfl))
    (List.nil_sublist _) (list_sublist_of_filter_eq_lt (fun f : Fn =>
      f.name == "lk_quot_mk_app") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_expr_mk_app]) (f := lk_quot_mk_app)
    hSub (by t_kernel_rfl) lk_quot_mk_app_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_app]; rintro ⟨rt, f, a, ⟨⟩⟩ m Q ⟨H, ext, R, F, hInv, hFr, hf, ha, hm, hQ⟩
  unfold Func.wp lk_quot_mk_app_body
  by_cases h0 : f = 0#64 ∨ a = 0#64
  · have hDec := sfCanonΓL1_has_dec_extCore ro
    have hNull : wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
        (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var f, ()) fun _ =>
         .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var a, ()) fun _ =>
         .ret (.imm 0#64, ())) m := by
      have hInvS : v2HeapInv H (v2OptAdd (v2OptAdd R a) f) := by
        refine v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv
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
    rcases hf with h1 | ⟨fE, hfE⟩; · exact absurd h1 hfNe
    rcases ha with h1 | ⟨aE, haE⟩; · exact absurd h1 haNe
    rw [qb_optAdd_ne haNe, qb_optAdd_ne hfNe] at hInv
    c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_v2_expr_mk_app ro
    dsimp only [vals, Arg.val, v2ExprMkAppSpec]
    exact ⟨H, ext, R, fE, aE, F, hInv, hFr, hfE, haE, hm, hQ⟩

theorem sfCanonΓL1_has_v2_quot_mk_app2 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_app2" v2QuotMkApp2Spec := by
  have hSub := qb_sub_q [] [] [lk_quot_mk_app] lk_quot_mk_app2
    (List.nil_sublist _) (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt
      (fun f : Fn => f.name == "lk_quot_mk_app" || f.name == "lk_quot_mk_app2") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_app]) (f := lk_quot_mk_app2)
    hSub (by t_kernel_rfl) lk_quot_mk_app2_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_app2]; rintro ⟨rt, f, a, b, ⟨⟩⟩ m Q
    ⟨H, ext, R, F, hInv, hFr, hf, ha, hb, hm, hQ⟩
  unfold Func.wp lk_quot_mk_app2_body
  have hApp := sfCanonΓL1_has_v2_quot_mk_app ro hnd
  have hInv1 : v2HeapInv H (v2OptAdd (v2OptAdd (v2OptAdd R b) f) a) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppSpec]
  refine ⟨H, ext, v2OptAdd R b, F, hInv1, hFr, hf, ha, hm, fun fa H1 m1 hle1 hInv2 hfa hm1 => ?_⟩
  have hInv2' : v2HeapInv H1 (v2OptAdd (v2OptAdd R fa) b) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv2
  have hb1 : v2OptExpr H1 b := qb_optExpr_mono hle1 (fun hne => by
    rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppSpec]
  exact ⟨H1, ext, R, F, hInv2', hFr, hfa, hb1, hm1, fun r H2 m2 hle2 hInv3 hr hm2 =>
    hQ r H2 m2 (lkHeapLeOn_reach_trans (hle1.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle2)
      hInv3 hr hm2⟩

theorem sfCanonΓL1_has_v2_quot_mk_app3 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_app3" v2QuotMkApp3Spec := by
  have hSub := qb_sub_q [] [] [lk_quot_mk_app, lk_quot_mk_app2] lk_quot_mk_app3
    (List.nil_sublist _) (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app" ||
      f.name == "lk_quot_mk_app2" || f.name == "lk_quot_mk_app3") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_app, lk_quot_mk_app2])
    (f := lk_quot_mk_app3) hSub (by t_kernel_rfl) lk_quot_mk_app3_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_app3]; rintro ⟨rt, f, a, b, c, ⟨⟩⟩ m Q
    ⟨H, ext, R, F, hInv, hFr, hf, ha, hb, hc, hm, hQ⟩
  unfold Func.wp lk_quot_mk_app3_body
  have hInv1 : v2HeapInv H (v2OptAdd (v2OptAdd (v2OptAdd (v2OptAdd R c) f) a) b) :=
    v2HeapInv_weaken (fun q => by
      simp only [qb_optAdd_eq]; omega) hInv
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app2 ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp2Spec]
  refine ⟨H, ext, v2OptAdd R c, F, hInv1, hFr, hf, ha, hb, hm, fun fab H1 m1 hle1 hInv2 hfab hm1 =>
    ?_⟩
  have hInv2' : v2HeapInv H1 (v2OptAdd (v2OptAdd R fab) c) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv2
  have hc1 : v2OptExpr H1 c := qb_optExpr_mono hle1 (fun hne => by
    rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hc
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app ro hnd
  dsimp only [vals, Arg.val, v2QuotMkAppSpec]
  exact ⟨H1, ext, R, F, hInv2', hFr, hfab, hc1, hm1, fun r H2 m2 hle2 hInv3 hr hm2 =>
    hQ r H2 m2 (lkHeapLeOn_reach_trans (hle1.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle2)
      hInv3 hr hm2⟩

theorem sfCanonΓL1_has_v2_quot_mk_forall (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_forall" v2QuotMkForallSpec := by
  have hSub := qb_sub_q [lk_dec, lk_expr_mk_forall] [] [lk_quot_mk_name] lk_quot_mk_forall
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_dec") rfl)
      (List.nil_sublist _)
      (List.nil_sublist _) (list_sublist_of_filter_eq_lt (fun f : Fn =>
        f.name == "lk_expr_mk_forall") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt
      (fun f : Fn => f.name == "lk_quot_mk_name" || f.name == "lk_quot_mk_forall") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_expr_mk_forall, lk_quot_mk_name])
    (f := lk_quot_mk_forall) hSub (by t_kernel_rfl) lk_quot_mk_forall_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_forall]; rintro ⟨rt, nmSpec, dom, body, bi, ⟨⟩⟩ m Q
    ⟨H, ext, R, biE, F, hSpOk, hbiEq, hInv, hFr, hdom, hbody, hm, hQ⟩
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
    rcases hdom with h1 | ⟨dE, hdE⟩; · exact absurd h1 hdNe
    rcases hbody with h1 | ⟨bE, hbE⟩; · exact absurd h1 hbNe
    rw [qb_optAdd_ne hbNe, qb_optAdd_ne hdNe] at hInv
    c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_name ro hnd
    dsimp only [vals, Arg.val, v2QuotMkNameSpec]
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
      obtain ⟨nmV, hnmV⟩ := hnm hnm0
      c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_v2_expr_mk_forall ro
      dsimp only [vals, Arg.val, v2ExprMkForallSpec]
      have hInv1' : v2HeapInv H1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) dom) body) :=
        v2HeapInv_weaken
          (fun q => by dsimp only [rcAdd1]; split <;> split <;> split <;> omega) hInv1
      have hdE1 := liveExprIn_mono_on hle1 (heapClosed_reach _ _)
        (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp; omega)) hdE
      have hbE1 := liveExprIn_mono_on hle1 (heapClosed_reach _ _)
        (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) hbE
      exact ⟨H1, ext, R, nmV, dE, bE, biE, F, hbiEq, hInv1', hFr, hnmV, hdE1, hbE1, hm1,
        fun r H2 m2 hle2 hInv2 hr hm2 => hQ r H2 m2
          (lkHeapLeOn_reach_trans
            (hle1.anti fun _ hr0 => qb_reach_mono_rcAdd1 (qb_reach_mono_rcAdd1 hr0)) hle2)
          hInv2 hr hm2⟩

theorem sfCanonΓL1_has_v2_quot_mk_const1 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_const1" v2QuotMkConst1Spec := by
  have hSub := qb_sub_q [lk_inc, lk_list_cons, lk_expr_mk_const] [] [] lk_quot_mk_const1
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_inc") rfl)
      (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_list_cons") rfl)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_const") rfl))
    (List.nil_sublist _) (list_sublist_of_filter_eq_lt (fun f : Fn =>
      f.name == "lk_quot_mk_const1") rfl)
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
          (if hr0 : r = 0#64 then Or.inl hr0 else Or.inr ⟨.const nmV [lvV], hr hr0⟩) hm4⟩

theorem sfCanonΓL1_has_v2_quot_mk_rel_ty (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_rel_ty" v2QuotMkRelTySpec := by
  have hSub := qb_sub_q [lk_box, lk_expr_mk_bvar, lk_expr_mk_sort] [] [lk_quot_mk_forall]
    lk_quot_mk_rel_ty
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box") rfl)
      (List.nil_sublist _)
      (List.nil_sublist _)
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
  have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar ro
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall ro hnd
  refine qb_sort0_step (sfCanonΓL1_has_v2_expr_mk_sort ro) hInv hFr hm
    fun prop H1 m1 hle1 hInv1 hprop hm1 => ?_
  refine qb_bvar_step hBox hBVar 1 (by decide) hInv1 hFr hm1 fun b1 H2 m2 hle2 hInv2 hb1 hm2 => ?_
  have hInv2' : v2HeapInv H2 (v2OptAdd (v2OptAdd R b1) prop) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv2
  have hprop2 := qb_optExpr_mono hle2 (fun hne => by
    rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hprop
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H2, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv2', hFr, hb1,
    hprop2,
    hm2, fun inner H3 m3 hle3 hInv3 hinner hm3 => ?_⟩
  refine qb_bvar_step hBox hBVar 0 (by decide) hInv3 hFr hm3 fun b0 H4 m4 hle4 hInv4 hb0 hm4 => ?_
  have hInv4' : v2HeapInv H4 (v2OptAdd (v2OptAdd R b0) inner) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv4
  have hinner4 := qb_optExpr_mono hle4 (fun hne => by
    rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hinner
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  exact ⟨H4, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv4', hFr, hb0,
    hinner4, hm4, fun r H5 m5 hle5 hInv5 hr hm5 => hQ r H5 m5
      (lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans
        (hle2.anti fun _ hr0 => qb_reach_mono_optAdd hr0)
        (lkHeapLeOn_reach_trans hle3 (lkHeapLeOn_reach_trans
          (hle4.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle5)))) hInv5 hr hm5⟩

end

#assert_std3 v2OptExpr
#assert_std3 v2OptAdd
#assert_std3 qb_optAdd_0
#assert_std3 qb_optAdd_ne
#assert_std3 qb_rcAdd1_eq
#assert_std3 qb_optAdd_eq
#assert_std3 qb_reach_mono_rcAdd1
#assert_std3 qb_reach_mono_optAdd
#assert_std3 qb_optExpr_mono
#assert_std3 qb_v2_decOpt
#assert_std3 qb_bvar_step
#assert_std3 qb_sort0_step
#assert_std3 qb_live_of_reach
#assert_std3 qb_inc_sort_step
#assert_std3 qb_sort_owned_step
#assert_std3 qb_reach_le
#assert_std3 qb_sub_q
#assert_std3 qb_sub_core
#assert_std3 v2ExprMkBvarSpec
#assert_std3 v2ExprMkAppSpec
#assert_std3 v2ExprMkForallSpec
#assert_std3 v2LevelMkOneSpec
#assert_std3 v2LevelMkMaxRawSpec
#assert_std3 v2QuotValMkSpec
#assert_std3 v2CinfoMkQuotSpec
#assert_std3 sfCanonΓL1_has_v2_list_cons
#assert_std3 sfCanonΓL1_has_v2_expr_mk_sort
#assert_std3 sfCanonΓL1_has_v2_expr_mk_const
#assert_std3 sfCanonΓL1_has_v2_expr_mk_bvar
#assert_std3 sfCanonΓL1_has_v2_expr_mk_app
#assert_std3 sfCanonΓL1_has_v2_expr_mk_forall
#assert_std3 sfCanonΓL1_has_v2_level_mk_one
#assert_std3 sfCanonΓL1_has_v2_level_mk_max_raw
#assert_std3 sfCanonΓL1_has_v2_quot_val_mk
#assert_std3 sfCanonΓL1_has_v2_cinfo_mk_quot
#assert_std3 v2QuotMkLpsUvSpec
#assert_std3 v2QuotMkNameSpec
#assert_std3 v2QuotMkAppSpec
#assert_std3 v2QuotMkApp2Spec
#assert_std3 v2QuotMkApp3Spec
#assert_std3 v2QuotMkForallSpec
#assert_std3 v2QuotMkConst1Spec
#assert_std3 v2QuotMkRelTySpec
#assert_std3 v2QuotMkExpEqTySpec
#assert_std3 v2QuotMkExpEqReflTySpec
#assert_std3 v2QuotMkTypeSpec
#assert_std3 v2QuotMkLiftTypeSpec
#assert_std3 v2QuotMkIndTypeSpec
#assert_std3 v2QuotMkCinfoSpec
#assert_std3 sfCanonΓL1_has_v2_quot_mk_lps_uv
#assert_std3 sfCanonΓL1_has_v2_quot_mk_name
#assert_std3 sfCanonΓL1_has_v2_quot_mk_app
#assert_std3 sfCanonΓL1_has_v2_quot_mk_app2
#assert_std3 sfCanonΓL1_has_v2_quot_mk_app3
#assert_std3 sfCanonΓL1_has_v2_quot_mk_forall
#assert_std3 sfCanonΓL1_has_v2_quot_mk_const1
#assert_std3 sfCanonΓL1_has_v2_quot_mk_rel_ty

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild1
