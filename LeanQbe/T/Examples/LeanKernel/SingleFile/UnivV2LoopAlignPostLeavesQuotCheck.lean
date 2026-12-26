/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvMut
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpClean
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Ctors
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Leaf 4 Sub-Helpers & `lean__check_eq_type` (`v2HeapInv`)
(`SingleFile/UnivV2LoopAlignPostLeavesQuotCheck`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

- Clean-bit & `v2HeapInv` reachability helpers for Leaf 4 (`lk_env_add_quot`),
- `q4_has_env_mark_quot_clean4`, `q4_has_quot_check_fresh`, `q4_has_quot_add_const`,
  `q4_has_quot_mk_name_exp`, `q4_has_quot_mk_cinfo_exp`, and `q4_has_check_eq_type`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotCheck

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Quot Env.Std3CleanCacheC0 Env.Std3CleanCacheWp Env.Spec
open Env.Environment Env.ProofsEnv Env.ProofsDecl Env.ProofsEnvMut
open Kernel Wp FullWpCanon FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase (sfCanonΓL1_has_quot_err_of_env_rc)
open UnivAddDeclCoreWpBase (LkEnvCleanBitDelta)
open UnivTcCicEnvWpBase (liveCtor_sep lkEnvFindSlot_some_props)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivArenaSnapWpClean (sfEnvIsEntryCleanLiveRoSpec
  sfEnvSetEntryCleanLiveSpec sfCanonΓL1_has_env_is_entry_clean_liveRo
  sfCanonΓL1_has_env_set_entry_clean_live)
open UnivProofGateCoreSafeBase (sfCanonΓL1_has_expr_eqv_heap_safe)
open UnivAddDeclLeafTotalSafeBase (list_sublist_of_filter_eq_lt lkQuotAll_sub_rtCoreEnv_lt)
open FullWpL1Check (lkCore_sub_of_parts)
open UnivLeafQuotSafeBase (sfCanonΓL1_has_env_is_quot_init sfCanonΓL1_has_env_mark_quot_init
  sfCanonΓL1_has_cinfo_is_induct sfCanonΓL1_has_cinfo_val sfCanonΓL1_has_induct_val_ctors
  sfCanonΓL1_has_list_length)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar
  v2HeapInv_inc v2HeapInv_dec)
open UnivV2SimpleIndSafeSpecs (v2EnvExtSplit v2EnvExtSplit_of_add v2EnvExtSplit_to_extFramed
  v2EnvAddConstSpec v2EnvEraseSpec v2EnvContainsSpec v2EnvFindRtSpec v2ExprEqvSpec
  v2LevelMkParamSpec v2ListConsSpec)
open UnivV2CapstoneWireIndBase (v2_exprEqv_of_heap)
open UnivV2CapstoneWireInd (v2_envContains_of_local v2_envFindRt_of_local)
open UnivV2CapstoneWireInd2Builders (sfCanonΓL1_has_v2_level_mk_param)
open UnivV2CapstoneWireInd2EnvMut (sfCanonΓL1_has_v2_env_erase)
open UnivV2CapstoneWireIndLast2 (v2_envAddConst_of_compiled)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignEnvInv_mono)
open UnivV2LoopAlignPostLeavesBase (sfCanonΓL1_has_dec_extCore)
open UnivV2LoopAlignPostLeavesQuotBuild1 UnivV2LoopAlignPostLeavesQuotBuild2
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
    throwError "SingleFile.UnivV2LoopAlignPostLeavesQuotCheck leaked arch imports: {arch.toList}"

public theorem q4_reach_mono_add {H : LkHeapMap} {a b : Bag} {p : BitVec 64}
    (hr : HeapReach H (rcSupp b) p) : HeapReach H (rcSupp (bagAdd a b)) p :=
  heapReach_mono_root (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) p hr

public theorem q4_reach_mono_addL {H : LkHeapMap} {a b : Bag} {p : BitVec 64}
    (hr : HeapReach H (rcSupp a) p) : HeapReach H (rcSupp (bagAdd a b)) p :=
  heapReach_mono_root (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) p hr

public theorem q4_reach_mono_rcAdd1 {H : LkHeapMap} {R : Bag} {x p : BitVec 64}
    (hr : HeapReach H (rcSupp R) p) : HeapReach H (rcSupp (rcAdd1 R x)) p :=
  heapReach_mono_root (fun q hq => by dsimp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega) p hr

public theorem q4_reach_le {H0 H1 : LkHeapMap} {R : Bag} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1) (hp : HeapReach H0 (rcSupp R) p) :
    HeapReach H1 (rcSupp R) p :=
  UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle
    (fun _ hq => TwoZoneReach.root hq) p hp

public theorem q4_live_of_reach {H : LkHeapMap} {R : Bag} {p : BitVec 64}
    (hInv : v2HeapInv H R) (hr : HeapReach H (rcSupp R) p) : LkLiveObjAtH H p :=
  qb_live_of_reach hInv hr

public theorem q4_envMem_heap_irrel {HA HB : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {m : Mem 64} (hm : d.mem (HA, ext) envRaw m) :
    d.mem (HB, ext) envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢; revert hm; cases d.tokEs <;> exact fun h => h

public theorem q4_tz_envMem_swap {rt envRaw : BitVec 64} {HA HB : LkHeapMap} {ext : AllocMap}
    {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt HB LkPersistMap.empty ext ⋆ (d.mem (HA, ext) envRaw ⋆ F)) m) :
    (LkTwoZoneExtInv rt HB LkPersistMap.empty ext ⋆ d.mem (HB, ext) envRaw ⋆ F) m := by
  have h1 := sep_mono (P := d.mem (HA, ext) envRaw) (P' := d.mem (HB, ext) envRaw)
    (fun _ hx => q4_envMem_heap_irrel hx) (by fperm hm)
  fperm h1

public theorem q4_reach_mono_rcAddList {H : LkHeapMap} {R : Bag} {ls : List (BitVec 64)}
    {p : BitVec 64} (hr : HeapReach H (rcSupp R) p) :
    HeapReach H (rcSupp (UnivAlgExprWpBase.rcAddList R ls)) p :=
  heapReach_mono_root
    (fun q hq => Nat.lt_of_lt_of_le hq (UnivAlgExprWpBase.rcAddList_ge_base R ls q)) p hr

public theorem q4_rcAddList_bagAdd_comm (a b : Bag) (ls : List (BitVec 64)) (q : BitVec 64) :
    UnivAlgExprWpBase.rcAddList (bagAdd a b) ls q =
      bagAdd a (UnivAlgExprWpBase.rcAddList b ls) q := by
  induction ls with
  | nil => simp [UnivAlgExprWpBase.rcAddList]
  | cons y ys ih =>
    rw [UnivAlgExprWpBase.rcAddList_cons, UnivAlgExprWpBase.rcAddList_cons]
    dsimp only [bagAdd, rcAdd1] at ih ⊢; split <;> omega

private theorem q4_or_cleanBit_and3 (st : BitVec 64) :
    ((st ||| 0x100000000#64) &&& 3#64) = (st &&& 3#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  rcases k with _ | _ | k
  · simp
  · simp
  · have h3 : (3#64 : BitVec 64).getLsbD (k + 2) = false := by
      rw [BitVec.getLsbD_ofNat]
      have hpow : 4 ≤ 2 ^ (k + 2) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (show 3 < 2 ^ (k + 2) by omega)]
    simp [h3]

public theorem q4_cleanBitDelta_preserves_alignEnvInv {st : DecodeSt} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {slots' : List LkEnvSlot}
    (hDelta : LkEnvCleanBitDelta d.slots slots')
    (hEnv : v2AlignEnvInv st envRaw d) :
    let d' : LkDecodeEnvData := { d with slots := slots' }
    d'.bag = d.bag ∧ d'.es = d.es ∧ v2AlignEnvInv st envRaw d' := by
  dsimp only
  have hElem : ∀ (i : Nat) (hi : i < d.slots.length) (hi' : i < slots'.length),
      (slots'[i]'hi').name = (d.slots[i]'hi).name ∧
      (slots'[i]'hi').hash = (d.slots[i]'hi).hash ∧
      (slots'[i]'hi').cinfo = (d.slots[i]'hi).cinfo ∧
      ((slots'[i]'hi').state &&& 3#64) = ((d.slots[i]'hi).state &&& 3#64) := by
    intro i hi hi'
    rcases hDelta.2 i hi hi' with h | ⟨_, h⟩
    · rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [h]; exact ⟨rfl, rfl, rfl, q4_or_cleanBit_and3 _⟩
  have hMem : ∀ s' ∈ slots', ∃ s ∈ d.slots,
      s'.name = s.name ∧ s'.hash = s.hash ∧ s'.cinfo = s.cinfo ∧
      (s'.state &&& 3#64) = (s.state &&& 3#64) := by
    intro s' hs'; obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hs'
    have hi : i < d.slots.length := by rw [← hDelta.1]; exact hi'
    exact ⟨d.slots[i]'hi, List.getElem_mem hi, hElem i hi hi'⟩
  have hBag : bagOfEnvSlots slots' = bagOfEnvSlots d.slots := by
    have go : ∀ (a b : List LkEnvSlot), LkEnvCleanBitDelta a b →
        bagOfEnvSlots b = bagOfEnvSlots a := by
      intro a; induction a with
      | nil => intro b hb; cases b <;> simp_all [LkEnvCleanBitDelta]
      | cons x xs ih =>
        intro b hb; cases b with
        | nil => simp [LkEnvCleanBitDelta] at hb
        | cons y ys =>
          have hxy := hb.2 0 (by simp) (by simp); simp only [List.getElem_cons_zero] at hxy
          have hih := ih ys
            ⟨by simpa using hb.1, fun i hi hi' => hb.2 (i + 1) (by simp; omega) (by simp; omega)⟩
          dsimp only [bagOfEnvSlots]
          rcases hxy with h | ⟨_, h⟩
          · rw [h, hih]
          · rw [h, q4_or_cleanBit_and3, hih]
    exact go d.slots slots' hDelta
  have hUsed : lkEnvCountUsed slots' = lkEnvCountUsed d.slots := by
    have go : ∀ (a b : List LkEnvSlot), LkEnvCleanBitDelta a b →
        lkEnvCountUsed b = lkEnvCountUsed a := by
      intro a; induction a with
      | nil => intro b hb; cases b <;> simp_all [LkEnvCleanBitDelta, lkEnvCountUsed]
      | cons x xs ih =>
        intro b hb; cases b with
        | nil => simp [LkEnvCleanBitDelta] at hb
        | cons y ys =>
          have hxy := hb.2 0 (by simp) (by simp); simp only [List.getElem_cons_zero] at hxy
          have hih := ih ys
            ⟨by simpa using hb.1, fun i hi hi' => hb.2 (i + 1) (by simp; omega) (by simp; omega)⟩
          unfold lkEnvCountUsed at hih ⊢; simp only [List.countP_cons, hih]
          rcases hxy with h | ⟨_, h⟩
          · rw [h]
          · rw [h, q4_or_cleanBit_and3]
    exact go d.slots slots' hDelta
  have hTombs : lkEnvCountTombs slots' = lkEnvCountTombs d.slots := by
    have go : ∀ (a b : List LkEnvSlot), LkEnvCleanBitDelta a b →
        lkEnvCountTombs b = lkEnvCountTombs a := by
      intro a; induction a with
      | nil => intro b hb; cases b <;> simp_all [LkEnvCleanBitDelta, lkEnvCountTombs]
      | cons x xs ih =>
        intro b hb; cases b with
        | nil => simp [LkEnvCleanBitDelta] at hb
        | cons y ys =>
          have hxy := hb.2 0 (by simp) (by simp); simp only [List.getElem_cons_zero] at hxy
          have hih := ih ys
            ⟨by simpa using hb.1, fun i hi hi' => hb.2 (i + 1) (by simp; omega) (by simp; omega)⟩
          unfold lkEnvCountTombs at hih ⊢; simp only [List.countP_cons, hih]
          rcases hxy with h | ⟨_, h⟩
          · rw [h]
          · rw [h, q4_or_cleanBit_and3]
    exact go d.slots slots' hDelta
  refine ⟨hBag, rfl, ⟨hEnv.1.1, fun hes0 => ?_, fun hesNe => ?_⟩, fun s' rv hs' hst1 hci => ?_⟩
  · have h0 := hEnv.1.2.1 hes0
    have hnil : slots' = [] := List.eq_nil_of_length_eq_zero (by rw [hDelta.1, h0.2.2.2.1]; rfl)
    exact ⟨h0.1, h0.2.1, h0.2.2.1, hnil, h0.2.2.2.2⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hEnv.1.2.2 hesNe
    refine ⟨h1, h2, h3, h4, h5, h6, by rw [hDelta.1, h7], by rw [hUsed, h8], by rw [hTombs, h9],
      ?_, ?_, ?_, ?_⟩
    · intro i hi hst1
      have hi0 : i < d.slots.length := by rw [← hDelta.1]; exact hi
      obtain ⟨_, hh, _, hst⟩ := hElem i hi0 hi
      rw [hst] at hst1
      have hp := h10 i hi0 hst1; dsimp only at hp ⊢
      intro dist hdist
      have hlenEq : slots'.length = d.slots.length := hDelta.1
      have hdist0 : dist < UnivAddDeclOwned.probeDist d.slots.length
          ((d.slots[i]'hi0).hash.toNat % d.slots.length) i := by
        simpa only [hlenEq, hh] using hdist
      have hlt := hp dist hdist0
      have hidxEq : ((slots'[i]'hi).hash.toNat % slots'.length + dist) % slots'.length =
          ((d.slots[i]'hi0).hash.toNat % d.slots.length + dist) % d.slots.length := by
        rw [hlenEq, hh]
      have hpos0 : 0 < d.slots.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi0
      have hlt0 : ((d.slots[i]'hi0).hash.toNat % d.slots.length + dist) % d.slots.length <
          d.slots.length := Nat.mod_lt _ hpos0
      have ⟨_, _, _, hstk⟩ := hElem _ hlt0 (hlenEq ▸ hlt0)
      simpa only [hidxEq, hstk] using hlt
    · intro s' hs' hst1; obtain ⟨s, hs, hn, hh, hc, hst⟩ := hMem s' hs'
      rw [hn, hh, hc]; exact h11 s hs (hst ▸ hst1)
    · intro s' hs' hne1; obtain ⟨s, hs, hn, _, _, hst⟩ := hMem s' hs'
      rw [hn]; exact h12 s hs (hst ▸ hne1)
    · intro i j hi hj hsi hsj hne
      have hi0 : i < d.slots.length := by rw [← hDelta.1]; exact hi
      have hj0 : j < d.slots.length := by rw [← hDelta.1]; exact hj
      obtain ⟨hni, _, _, hsti⟩ := hElem i hi0 hi
      obtain ⟨hnj, _, _, hstj⟩ := hElem j hj0 hj
      rw [hni, hnj]; exact h13 i j hi0 hj0 (hsti ▸ hsi) (hstj ▸ hsj) hne
  · obtain ⟨s, hs, _, _, hc, hst⟩ := hMem s' hs'
    exact hEnv.2 s rv hs (hst ▸ hst1) (hc ▸ hci)

public theorem q4_env_split_clean {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hm : (d.mem (H, ext) envRaw ⋆ R) m) :
    ∃ (Slack : Mem 64 → Prop),
      (∀ (slots' : List LkEnvSlot) (m' : Mem 64),
        LkEnvCleanBitDelta d.slots slots' →
        (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
          (if d.cap = 0#64 then emp else lkEnvSlots d.es slots') ⋆ Slack) m' →
        ({ d with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw m') ∧
      (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots) ⋆ Slack ⋆ R) m := by
  have hcapZeroIff : d.cap = 0#64 ↔ d.es = 0#64 :=
    ⟨fun hc0 => Classical.byContradiction fun hesNe => by
       have hpos := (hEnv.2.2 hesNe).1; rw [hc0] at hpos; simp at hpos,
     fun hes0 => (hEnv.2.1 hes0).1⟩
  by_cases hes0 : d.es = 0#64
  · have hc0 : d.cap = 0#64 := hcapZeroIff.mpr hes0
    have h0 := hEnv.2.1 hes0
    refine ⟨emp, fun slots' m' hD hm' => ?_, ?_⟩
    · unfold LkDecodeEnvData.mem; dsimp only; rw [ite_eq_left hes0]
      rw [ite_eq_left hc0, sep_emp, sep_emp] at hm'
      have hnil : slots' = [] := List.eq_nil_of_length_eq_zero (by rw [hD.1, h0.2.2.2.1]; rfl)
      exact ⟨hnil, h0.2.2.2.2, hes0 ▸ hm'⟩
    · have h1 := sep_mono (P := d.mem (H, ext) envRaw)
        (P' := lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen)
        (fun _ hx => by
          unfold LkDecodeEnvData.mem at hx; rw [ite_eq_left hes0] at hx; rw [hes0]; exact hx.2.2) hm
      rw [ite_eq_left hc0]; fperm h1
  · have hcNe : d.cap ≠ 0#64 := fun h => hes0 (hcapZeroIff.mp h)
    obtain ⟨_, _, _, _, _, htok, hsl, _, _, _, _, _, _⟩ := hEnv.2.2 hes0
    let c0 := allocCap (d.cap.toNat * 32)
    refine ⟨lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) c0, fun slots' m' hD hm' => ?_, ?_⟩
    · unfold LkDecodeEnvData.mem; dsimp only; rw [ite_eq_right hes0, htok]
      rw [ite_eq_right hcNe] at hm'
      obtain ⟨mE, mR, _, _, hEm, _⟩ := sep_iff.mp hm
      unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hes0, htok] at hEm
      exact ⟨by rw [hD.1, hsl], hEm.2.1, by fperm hm'⟩
    · have h1 := sep_mono (P := d.mem (H, ext) envRaw)
        (P' := lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
          lkEnvSlots d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) c0)
        (fun _ hx => by
          unfold LkDecodeEnvData.mem at hx; rw [ite_eq_right hes0, htok] at hx; exact hx.2.2) hm
      rw [ite_eq_right hcNe]; fperm h1

public theorem q4_env_table_props {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} (hEnv : sfSafeEnvInv (H, ext) envRaw d) :
    d.slots.length = d.cap.toNat ∧
    (d.cap ≠ 0#64 → d.es ≠ 0#64 ∧ (d.cap &&& (d.cap - 1#64)) = 0#64 ∧ d.cap.toNat < 2 ^ 59) ∧
    (∀ ent ∈ d.slots, (ent.state &&& 3#64) = 1#64 → ∃ nm, LiveNameIn H ent.name nm) := by
  by_cases hes0 : d.es = 0#64
  · have h0 := hEnv.2.1 hes0
    refine ⟨by rw [h0.2.2.2.1, h0.1]; rfl, fun hc => absurd h0.1 hc,
      fun ent hent => by rw [h0.2.2.2.1] at hent; cases hent⟩
  · obtain ⟨hcapPos, hpow, hclt, _, _, _, hsl, _, _, _, hliveS, _, _⟩ := hEnv.2.2 hes0
    refine ⟨hsl, fun _ => ⟨hes0, hpow, by omega⟩, fun ent hent hst => ?_⟩
    obtain ⟨nm, _, hnm, _, _, _⟩ := hliveS ent hent hst; exact ⟨nm, hnm⟩

@[expose] public def q4_envMarkQuotClean4Spec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (_pool, envRaw, nmQ, nmMk, nmL, nmI, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (envD : LkDecodeEnvData)
      (nQ nMk nL nI : LkName) (F : Mem 64 → Prop),
      v2AlignEnvInv (H, ext) envRaw envD ∧ v2HeapInv H (bagAdd envD.bag R) ∧
      LiveNameIn H nmQ nQ ∧ LiveNameIn H nmMk nMk ∧ LiveNameIn H nmL nL ∧ LiveNameIn H nmI nI ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (envD' : LkDecodeEnvData) (m' : Mem 64),
        envD'.bag = envD.bag → envD'.es = envD.es →
        v2AlignEnvInv (H, ext) envRaw envD' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD'.mem (H, ext) envRaw ⋆ F) m' →
        Q () m'

private theorem q4_set_clean_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hSet : Γ.Has "lk_env_set_entry_clean" sfEnvSetEntryCleanLiveSpec)
    {rt pool envRaw nm : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {envD : LkDecodeEnvData} {nV : LkName} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw envD) (hInv : v2HeapInv H (bagAdd envD.bag R))
    (hnm : LiveNameIn H nm nV)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : ∀ rc envD' m', envD'.bag = envD.bag → envD'.es = envD.es →
      v2AlignEnvInv (H, ext) envRaw envD' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD'.mem (H, ext) envRaw ⋆ F) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i32]) "lk_env_set_entry_clean"
      (.var pool, .var envRaw, .var nm, ()) k) m := by
  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, sfEnvSetEntryCleanLiveSpec]
  have hinvL := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  obtain ⟨Slack, hPack, hmSp⟩ := q4_env_split_clean hEnv.1 (by fperm hm :
    (envD.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  obtain ⟨hsl, hcapP, hKeys⟩ := q4_env_table_props hEnv.1
  refine ⟨rt, H, nV, envD.es, envD.cap, envD.len, envD.tombs, envD.ver, envD.upGen, envD.qi,
    envD.tl, envD.slots, Slack ⋆ LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F,
    hinvL, hnm, hEnv.1.1, hsl, hcapP, hKeys, by fperm hmSp, fun rc slots' m' hD hm' => ?_⟩
  have ⟨hBagEq, _, hEnv'⟩ := q4_cleanBitDelta_preserves_alignEnvInv hD hEnv
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm' :
    ((lkEnvFullMem envRaw envD.es envD.cap envD.len envD.tombs envD.qi envD.tl envD.ver 0#64
        envD.upGen ⋆
      (if envD.cap = 0#64 then emp else lkEnvSlots envD.es slots') ⋆ Slack) ⋆
     (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m')
  exact hk rc { envD with slots := slots' } m' hBagEq rfl hEnv'
    (by have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hPack slots' m1 hD hm1, hm2⟩; fperm h0)

public theorem q4_has_env_mark_quot_clean4 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_mark_quot_clean4" q4_envMarkQuotClean4Spec := by
  have hSc : List.Sublist [lk_env_set_entry_clean, lk_env_mark_quot_clean4] lkStd3CleanCache_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_env_set_entry_clean" || f.name == "lk_env_mark_quot_clean4") rfl
  have hSub : List.Sublist ([lk_env_set_entry_clean] ++ [lk_env_mark_quot_clean4])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hSc (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_env_set_entry_clean])
    (f := lk_env_mark_quot_clean4) hSub (by t_kernel_rfl) lk_env_mark_quot_clean4_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_env_mark_quot_clean4]
  rintro ⟨pool, envRaw, nmQ, nmMk, nmL, nmI, ⟨⟩⟩ m Q
    ⟨rt, H, ext, R, envD, nQ, nMk, nL, nI, F, hEnv, hInv, hQ1, hMk1, hL1, hI1, hm, hK⟩
  unfold Func.wp lk_env_mark_quot_clean4_body
  have hSet := sfCanonΓL1_has_env_set_entry_clean_live ro hnd
  refine q4_set_clean_step hSet hEnv hInv hQ1 hm fun _ d1 m1 hb1 he1 hE1 hm1 =>
    q4_set_clean_step hSet hE1 (hb1 ▸ hInv) hMk1 hm1 fun _ d2 m2 hb2 he2 hE2 hm2 =>
    q4_set_clean_step hSet hE2 (hb2 ▸ hb1 ▸ hInv) hL1 hm2 fun _ d3 m3 hb3 he3 hE3 hm3 =>
    q4_set_clean_step hSet hE3 (hb3 ▸ hb2 ▸ hb1 ▸ hInv) hI1 hm3 fun _ d4 m4 hb4 he4 hE4 hm4 => ?_
  c0_hsteps
  exact hK d4 m4 (hb4.trans (hb3.trans (hb2.trans hb1))) (he4.trans (he3.trans (he2.trans he1)))
    hE4 hm4

private theorem q4_has_env_contains (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_contains" v2EnvContainsSpec :=
  fun xs m Q X hs => sfCanonΓL1_has_env_contains_local ro hnd xs m Q X (v2_envContains_of_local hs)

private theorem q4_has_expr_eqv (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eqv" v2ExprEqvSpec :=
  fun xs m Q X hs => sfCanonΓL1_has_expr_eqv_heap_safe ro hnd xs m Q X (v2_exprEqv_of_heap hs)

private theorem q4_has_env_add_const (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_const" v2EnvAddConstSpec :=
  v2_envAddConst_of_compiled ro hnd

/-! ## 1. `lkQuotCore_fns` `v2HeapInv` Lifters (`quot_{check_fresh,add_const,mk_name_exp,
mk_cinfo_exp}`, `check_eq_type`, `env_add_quot`, `lk_env_add_quot`) -/

@[expose] public def q4_quotCheckFreshSpec : Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, envRaw, nm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmV : LkName) (envD : LkDecodeEnvData)
      (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw envD ∧ LiveNameIn H nm nmV ∧ HeapReach H (rcSupp R) nm ∧
      v2HeapInv H (bagAdd envD.bag R) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (ok : Bool) (err : BitVec 32), Q (ok, err, ()) m

@[expose] public def q4_quotAddConstSpec : Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, envRaw, ciPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (qv : LkQuotVal) (envD : LkDecodeEnvData)
      (F : Mem 64 → Prop),
      rt ≠ 0#64 ∧ v2AlignEnvInv (H, ext) envRaw envD ∧
      LiveCInfoIn H ciPtr (.quotInfo qv) ∧ HeapReach H (rcSupp R) ciPtr ∧
      v2HeapInv H (bagAdd envD.bag R) ∧ v2EnvExtSplit ext envRaw envD F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (envD' : LkDecodeEnvData)
        (m' : Mem 64),
        H ⊆_heap H' →
        (∀ q c, (q = envRaw ∨ ∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
        (∀ q c, ext' q = some c →
          (envD'.es ≠ 0#64 ∧ q = envD'.es) ∨
          ((envD.es ≠ 0#64 → q ≠ envD.es) ∧ ext q = some c)) →
        v2EnvExtSplit ext' envRaw envD' F →
        v2AlignEnvInv (H', ext') envRaw envD' →
        v2HeapInv H' (bagAdd envD'.bag R) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envD'.mem (H', ext') envRaw ⋆ F) m' →
        Q (ok, err, ()) m'

@[expose] public def q4_quotMkNameExpSpec : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun (rt, pre, spec, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (vPre : LkName) (F : Mem 64 → Prop),
      UnivLeafQuotSafeBuild.LkQuotNameSpecOk spec ∧ v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H pre vPre ∧ (pre ≠ 1#64 → HeapReach H (rcSupp R) pre) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (ok : Bool) (r : BitVec 64) (err : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if ok then rcAdd1 R r else R) →
        (ok = true → r ≠ 0#64 ∧ ∃ nm : LkName, LiveNameIn H' r nm) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (ok, r, err, ()) m'

@[expose] public def q4_quotMkCinfoExpSpec : Spec [i64, i64, i64, i64, i32] [.bool, i64, i32] :=
  fun (rt, nm, lps, ty, _kind, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmV : LkName) (lpsV : List LkName)
      (F : Mem 64 → Prop),
      v2HeapInv H (v2OptAdd R ty) ∧ LkExtFramed ext F ∧
      LiveNameIn H nm nmV ∧ LiveLpsIn H lps lpsV ∧ v2OptExpr H ty ∧
      HeapReach H (rcSupp R) nm ∧ HeapReach H (rcSupp R) lps ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (ok : Bool) (r : BitVec 64) (err : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if ok then rcAdd1 R r else R) →
        (ok = true → r ≠ 0#64 ∧ ∃ qv : LkQuotVal, LiveCInfoIn H' r (.quotInfo qv)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (ok, r, err, ()) m'

@[expose] public def q4_checkEqTypeSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, envRaw, ()) m Q _ =>
    if rt = 0#64 ∨ envRaw = 0#64 then Q (false, 13#32, ()) m
    else
      ∃ (H : LkHeapMap) (ext : AllocMap) (rest : Bag) (envD : LkDecodeEnvData) (F : Mem 64 → Prop),
        v2AlignEnvInv (H, ext) envRaw envD ∧ v2HeapInv H (bagAdd envD.bag rest) ∧
        LkExtFramed ext (envD.mem (H, ext) envRaw ⋆ F) ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
        ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd envD.bag rest))) H H' →
          v2AlignEnvInv (H', ext) envRaw envD →
          v2HeapInv H' (bagAdd envD.bag rest) →
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envD.mem (H', ext) envRaw ⋆ F) m' →
          Q (ok, err, ()) m'

public theorem q4_has_quot_check_fresh (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_check_fresh" q4_quotCheckFreshSpec := by
  have hE : List.Sublist [lk_env_contains]
      lkSfEnvLocalCore_fns := list_sublist_of_filter_eq_lt (·.name == "lk_env_contains") rfl
  have hQ : List.Sublist [lean__quot_check_fresh] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lean__quot_check_fresh") rfl
  have hSub : List.Sublist ([lk_env_contains] ++
      [lean__quot_check_fresh]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _) hE
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_env_contains])
    (f := lean__quot_check_fresh) hSub (by t_kernel_rfl) lean__quot_check_fresh_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lean__quot_check_fresh]; rintro ⟨rt, pool, envRaw, nm, ⟨⟩⟩ m Q
    ⟨H, ext, R, nmV, envD, F, hEnv, hnm, hRnm, hInv, hm, hQ⟩
  unfold Func.wp lean__quot_check_fresh_body
  apply wp_call_of_spec; apply q4_has_env_contains ro hnd
  dsimp only [vals, Arg.val, v2EnvContainsSpec]
  refine ⟨rt, H, ext, R, nmV, envD, F, hEnv, hnm, hRnm, hInv, hm, fun rc => ?_⟩
  by_cases hrc : rc = 0#32
  · subst hrc; c0_hsteps; exact hQ true 0#32
  · c0_hsteps; exact hQ false 2#32

public theorem q4_has_quot_add_const (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_add_const" q4_quotAddConstSpec := by
  have hE : List.Sublist [lk_env_add_const]
      lkSfEnvLocalCore_fns := list_sublist_of_filter_eq_lt (·.name == "lk_env_add_const") rfl
  have hQ : List.Sublist [lk_quot_err_of_env_rc, lean__quot_add_const] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_err_of_env_rc" || f.name == "lean__quot_add_const") rfl
  have hSub : List.Sublist ([lk_env_add_const,
      lk_quot_err_of_env_rc] ++ [lean__quot_add_const]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _) hE
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_env_add_const, lk_quot_err_of_env_rc])
    (f := lean__quot_add_const) hSub (by t_kernel_rfl) lean__quot_add_const_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lean__quot_add_const]; rintro ⟨rt, pool, envRaw, ciPtr, ⟨⟩⟩ m Q
    ⟨H, ext, R, qv, envD, F, hrtNe, hEnv, hCi, hRCi, hInv, hSp, hm, hQ⟩
  unfold Func.wp lean__quot_add_const_body
  apply wp_call_of_spec; apply q4_has_env_add_const ro hnd
  dsimp only [vals, Arg.val, v2EnvAddConstSpec]
  refine ⟨H, ext, R, .quotInfo qv, envD, F, hrtNe, hEnv.1, hEnv.2, (fun _ h => by cases h),
    hCi, hRCi, hInv, hSp, hm, fun rc H' ext' envD' m' hsub hFext hNew hE1 hE2 hInv' _ hm' => ?_⟩
  have hSp' := v2EnvExtSplit_of_add hSp hNew
  by_cases hrc : rc = 0#32
  · subst hrc; c0_hsteps
    exact hQ true 0#32 H' ext' envD' m' hsub hFext hNew hSp' ⟨hE1, hE2⟩ hInv' hm'
  · c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_quot_err_of_env_rc ro hnd
    dsimp only [vals, Arg.val, Env.QuotProofs.lkQuotErrOfEnvRcSpec]
    c0_hsteps; exact hQ false _ H' ext' envD' m' hsub hFext hNew hSp' ⟨hE1, hE2⟩ hInv' hm'

public theorem q4_has_quot_mk_name_exp (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_mk_name_exp" q4_quotMkNameExpSpec := by
  have hQ : List.Sublist [lk_quot_mk_name, lean__quot_mk_name_exp] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_name" || f.name == "lean__quot_mk_name_exp") rfl
  have hSub : List.Sublist ([lk_quot_mk_name] ++ [lean__quot_mk_name_exp]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_name]) (f := lean__quot_mk_name_exp)
    hSub (by t_kernel_rfl) lean__quot_mk_name_exp_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lean__quot_mk_name_exp]; rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q
    ⟨H, ext, R, vPre, F, hSp, hInv, hFr, hPre, hRPre, hm, hQ⟩
  unfold Func.wp lean__quot_mk_name_exp_body
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_name ro hnd
  dsimp only [vals, Arg.val, v2QuotMkNameSpec]
  refine ⟨H, ext, R, vPre, F, hSp, hInv, hFr, hPre, hRPre, hm, fun r H' m' hle hInv' hr hm' => ?_⟩
  by_cases hr0 : r = 0#64
  · subst hr0; rw [show v2OptAdd R 0#64 = R by unfold v2OptAdd; rfl] at hInv'
    c0_hsteps; exact hQ false 0#64 15#32 H' m' hle hInv' (fun h => by cases h) hm'
  · rw [show v2OptAdd R r = rcAdd1 R r by unfold v2OptAdd; rw [ite_eq_right hr0]] at hInv'
    c0_hsteps; exact hQ true r 0#32 H' m' hle hInv' (fun _ => ⟨hr0, hr hr0⟩) hm'

public theorem q4_has_quot_mk_cinfo_exp (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_mk_cinfo_exp" q4_quotMkCinfoExpSpec := by
  have hQ : List.Sublist [lk_quot_mk_cinfo, lean__quot_mk_cinfo_exp] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_cinfo" || f.name == "lean__quot_mk_cinfo_exp") rfl
  have hSub : List.Sublist ([lk_quot_mk_cinfo] ++ [lean__quot_mk_cinfo_exp]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_cinfo]) (f := lean__quot_mk_cinfo_exp)
    hSub (by t_kernel_rfl) lean__quot_mk_cinfo_exp_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lean__quot_mk_cinfo_exp]; rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q
    ⟨H, ext, R, nmV, lpsV, F, hInv, hFr, hnm, hlps, hty, hRnm, hRlps, hm, hQ⟩
  unfold Func.wp lean__quot_mk_cinfo_exp_body
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_cinfo ro hnd
  dsimp only [vals, Arg.val, v2QuotMkCinfoSpec]
  refine ⟨H, ext, R, nmV, lpsV, F, hInv, hFr, hnm, hlps, hty, hRnm, hRlps, hm,
    fun r H' m' hle hInv' hr hm' => ?_⟩
  by_cases hr0 : r = 0#64
  · subst hr0; rw [show v2OptAdd R 0#64 = R by unfold v2OptAdd; rfl] at hInv'
    c0_hsteps; exact hQ false 0#64 15#32 H' m' hle hInv' (fun h => by cases h) hm'
  · rw [show v2OptAdd R r = rcAdd1 R r by unfold v2OptAdd; rw [ite_eq_right hr0]] at hInv'
    c0_hsteps; exact hQ true r 0#32 H' m' hle hInv' (fun _ => ⟨hr0, hr hr0⟩) hm'

private theorem q4_fieldGet_live {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) (hQ : Q (objs[i]'hi, ()) m) :
    lkFieldGetSpec i (p, ()) m Q X := by
  obtain ⟨hdr, R0, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hcell := univ_array64_cell_at hi (by omega)
    (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆ bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      R0) (m := m) (by fperm hmC)
  have haddr : p + BitVec.ofNat 64 (8 + i * 8) = p + 8#64 + BitVec.ofNat 64 (i * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨objs[i]'hi, _, by rwa [haddr], hQ⟩

private theorem q4_fieldCell_live {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) :
    ∃ R : Mem 64 → Prop, (cell64 (p + BitVec.ofNat 64 (8 + i * 8)) (objs[i]'hi) ⋆ R) m := by
  obtain ⟨hdr, R0, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hcell := univ_array64_cell_at hi (by omega)
    (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆ bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      R0) (m := m) (by fperm hmC)
  have haddr : p + BitVec.ofNat 64 (8 + i * 8) = p + 8#64 + BitVec.ofNat 64 (i * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨_, by rwa [haddr]⟩

private theorem q4_listHead_live {rt p h tl : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p 1 [h, tl] [])
    (hQ : Q (h, ()) m) : lkListHeadSpec (p, ()) m Q X := by
  obtain ⟨R, hcell⟩ := q4_fieldCell_live hinv hc 0 (by simp)
  exact ⟨h, R, hcell, hQ⟩

private theorem q4_reach_ctor_child {H : LkHeapMap} {R : BitVec 64 → Prop} {p c : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hp : HeapReach H R p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hm : c ∈ objs) :
    HeapReach H R c :=
  TwoZoneReach.step hp (Or.inl ⟨tag, objs, sc, hc, hm⟩)

private theorem q4_ctor_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hle : LkHeapLeOn S H H') (hp : S p)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc :=
  ⟨hc.1, hc.2.1, hc.2.2.imp (fun ⟨o, ho, ht, hot, hpay⟩ => by
    obtain ⟨o', ho', hp', ht', hot', _⟩ := hle p o hp ho
    exact ⟨o', ho', ht' ▸ ht, hot' ▸ hot, hp'.trans hpay⟩) id⟩

private theorem q4_list_chain_live {rt p : BitVec 64} {H : LkHeapMap} {α : Type}
    {R : LkHeapMap → LkPersistMap → α → BitVec 64 → Prop} {xs : List α} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hl : LkListRealizes H LkPersistMap.empty (R H LkPersistMap.empty) xs p) :
    lkListChainAt xs.length p m := by
  induction xs generalizing p with
  | nil => rw [LkListRealizes] at hl; subst hl; simp only [List.length_nil, lkListChainAt]; decide
  | cons a tl ih =>
    rcases hl with ⟨hp, tp, hC, _, htl⟩
    obtain ⟨hdr, R0, _, _, _, hmC⟩ := liveCtor_sep hinv hC
    have hcell := univ_array64_cell_at (xs := [hp, tp]) (i := 1) (by simp) (by simp)
      (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆ bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) [] ⋆ R0)
      (m := m) (by fperm hmC)
    rw [show p + 8#64 + BitVec.ofNat 64 (1 * 8) = p + 16#64 by
      rw [BitVec.add_assoc]; rfl] at hcell
    exact ⟨hC.2.1, tp, _, hcell, ih htl⟩

private theorem q4_cinfo_cval_live {H : LkHeapMap} {ci : BitVec 64} {ciV : LkConstInfo}
    (h : LiveCInfoIn H ci ciV) :
    ∃ (tg : Nat) (vp cvp nmp lpp typ : BitVec 64) (vs : List (BitVec 64)) (vsc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty ci tg [vp] [] ∧
      LkTwoZoneCtor H LkPersistMap.empty vp 0 (cvp :: vs) vsc ∧
      LkTwoZoneCtor H LkPersistMap.empty cvp 0 [nmp, lpp, typ] [] ∧
      LiveLpsIn H lpp ciV.toConstantVal.levelParams ∧
      LiveExprIn H typ ciV.toConstantVal.type := by
  cases ciV with
  | axInfo v =>
    rcases h with ⟨vp, hci, cvp, hv, nmp, lpp, typ, hcv, _, hlp, hty⟩
    exact ⟨0, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | defnInfo v =>
    rcases h with ⟨vp, hci, cvp, _, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨1, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | thmInfo v =>
    rcases h with ⟨vp, hci, cvp, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨2, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | opaqueInfo v =>
    rcases h with ⟨vp, hci, cvp, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨3, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | quotInfo v =>
    rcases h with ⟨vp, hci, cvp, hv, nmp, lpp, typ, hcv, _, hlp, hty⟩
    exact ⟨4, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | inductInfo v =>
    rcases h with ⟨vp, hci, _, cvp, _, _, _, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨5, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | ctorInfo v =>
    rcases h with ⟨vp, hci, cvp, _, _, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨6, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | recInfo v =>
    rcases h with ⟨vp, hci, cvp, _, _, _, _, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨7, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩

private theorem q4_v2_find_local_step {rt pool envRaw nmPtr : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {d : LkDecodeEnvData} {nm : LkName} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hInv : v2HeapInv H (bagAdd d.bag R))
    (hNm : LiveNameIn H nmPtr nm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ ci : BitVec 64,
      (ci = 0#64 ∨ ∃ ciV : LkConstInfo, LiveCInfoIn H ci ciV ∧ HeapReach H (rcSupp d.bag) ci) →
      Q (ci, ()) m) :
    UnivTcCicEnvWpBase.lkSfEnvFindLocalSpec (pool, envRaw, nmPtr, ()) m Q X := by
  have hnmNe : nmPtr ≠ 0#64 := by
    cases nm with
    | anonymous => rw [hNm]; decide
    | str _ _ | num _ _ => rcases hNm with ⟨_, _, hc, _⟩; exact hc.1
  dsimp only [UnivTcCicEnvWpBase.lkSfEnvFindLocalSpec]
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hnmNe⟩)]
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, _⟩ :=
    UnivV2AccelTcPlugRo.plug_twoZoneExt_split_goodMpz hInv.1 (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m)
  have hmSp' : (Eq mObjOk ⋆ Eq mObjBad ⋆ (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      d.mem (H, ext) envRaw ⋆ F)) m := by fperm hmSp
  have hUpOf : ∀ {q : BitVec 64} {qn : LkName}, LiveNameIn H q qn →
      Env.ProofsUpstreamBase.UpNameAt m q qn :=
    fun hq => UnivV2AccelTcPlugRo.plug_liveName_to_upNameAt hRoOk hBad hInv.1.2.2.2.2.1 hmSp' hq
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by fperm hm :
    (d.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    refine ⟨0#64, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; fperm hM0, ?_⟩
    rw [ite_eq_right (by decide)]; exact hQ 0#64 (Or.inl rfl)
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, hliveS, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
          Eq mRest)) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; fperm t
    refine ⟨d.es, d.cap, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; fperm hAll, ?_⟩
    rw [ite_eq_left ⟨hcapNe, hes⟩]
    classical
    let kns : Nat → Option LkName := fun i =>
      if hi : i < d.slots.length then
        if hst : ((d.slots[i]'hi).state &&& 3#64) = 1#64 then
          some (Classical.choose (hliveS _ (List.getElem_mem hi) hst))
        else none
      else none
    have hMeta : LkEnvSlotsMeta m d.slots kns := fun i hi => by
      dsimp only [kns]; rw [dite_eq_left hi]
      by_cases hst : ((d.slots[i]'hi).state &&& 3#64) = 1#64
      · rw [dite_eq_left hst]
        have hspec := Classical.choose_spec (hliveS _ (List.getElem_mem hi) hst)
        obtain ⟨ci0, hnm0, _, _, _⟩ := hspec
        have hne0 : (d.slots[i]'hi).name ≠ 0#64 := by
          cases hnm0' : Classical.choose (hliveS _ (List.getElem_mem hi) hst) with
          | anonymous => rw [hnm0'] at hnm0; rw [hnm0]; decide
          | str _ _ | num _ _ => rw [hnm0'] at hnm0; rcases hnm0 with ⟨_, _, hc, _⟩; exact hc.1
        exact fun _ => ⟨_, rfl, hne0, hUpOf hnm0⟩
      · rw [dite_eq_right hst]; exact fun h => absurd h hst
    refine ⟨d.slots, kns, nm, _, hpow, by omega, hsl, by fperm hAll, hUpOf hNm, hMeta, ?_⟩
    cases hpr : lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
        (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
    | none => dsimp only; exact hQ 0#64 (Or.inl rfl)
    | some j =>
      dsimp only
      have ⟨hjlt, hjst, _, _⟩ := lkEnvFindSlot_some_props d.slots kns nm.hash nm
        (d.cap - 1#64) d.cap.toNat (nm.hash &&& (d.cap - 1#64)) j hpr
      rw [getElem!_pos d.slots j hjlt]
      obtain ⟨_, ciV, _, _, hCi, _⟩ := hliveS _ (List.getElem_mem hjlt) hjst
      have hPos : 0 < d.bag (d.slots[j]'hjlt).cinfo := by
        unfold LkDecodeEnvData.bag
        have aux : ∀ {ss : List LkEnvSlot} {s : LkEnvSlot},
            s ∈ ss → (s.state &&& 3#64) = 1#64 → 0 < bagOfEnvSlots ss s.cinfo := by
          intro ss; induction ss with
          | nil => intro _ hm; cases hm
          | cons x xs ih =>
            intro s hm hst; dsimp only [bagOfEnvSlots]
            rcases List.mem_cons.mp hm with rfl | htl
            · rw [ite_eq_left hst]
              exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
            · by_cases hx : (x.state &&& 3#64) = 1#64
              · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl hst))
              · rw [ite_eq_right hx]; exact ih htl hst
        exact aux (List.getElem_mem hjlt) hjst
      exact hQ _ (Or.inr ⟨ciV, hCi, TwoZoneReach.root hPos⟩)

public theorem q4_has_check_eq_type (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__check_eq_type" q4_checkEqTypeSpec := by
  have hO : List.Sublist [lk_dec] lkObj_fns := list_sublist_of_filter_eq_lt (·.name == "lk_dec") rfl
  have hL : List.Sublist [lk_list_head] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_list_head") rfl
  have hEq : List.Sublist [Core.ExprEq.lk_expr_eqv] Core.ExprEq.lkExprEq_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_expr_eqv") rfl
  have hCore : List.Sublist [lk_dec, lk_list_head, Core.ExprEq.lk_expr_eqv] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) hEq
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hD : List.Sublist [lk_induct_val_ctors, lk_cinfo_val, lk_cinfo_lparams, lk_cinfo_type,
      lk_list_length, lk_cinfo_is_induct] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_induct_val_ctors" ||
      f.name == "lk_cinfo_val" || f.name == "lk_cinfo_lparams" || f.name == "lk_cinfo_type" ||
      f.name == "lk_list_length" || f.name == "lk_cinfo_is_induct") rfl
  have hRt : List.Sublist [{ lk_sf_env_find_rt_local with name := "lk_env_find_rt" }]
      lkSfEnvLocalRt_fns := list_sublist_of_filter_eq_lt (·.name == "lk_env_find_rt") rfl
  have hQ : List.Sublist [lk_quot_mk_expected_eq_type, lk_quot_mk_expected_eq_refl_type,
      lean__quot_mk_name_exp, lean__check_eq_type] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_quot_mk_expected_eq_type" ||
      f.name == "lk_quot_mk_expected_eq_refl_type" || f.name == "lean__quot_mk_name_exp" ||
      f.name == "lean__check_eq_type") rfl
  have hSub : List.Sublist ([lk_dec, lk_list_head, Core.ExprEq.lk_expr_eqv, lk_induct_val_ctors,
      lk_cinfo_val, lk_cinfo_lparams, lk_cinfo_type, lk_list_length, lk_cinfo_is_induct,
      { lk_sf_env_find_rt_local with name := "lk_env_find_rt" }, lk_quot_mk_expected_eq_type,
      lk_quot_mk_expected_eq_refl_type, lean__quot_mk_name_exp] ++ [lean__check_eq_type])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hD (List.nil_sublist _) hRt (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_list_head, Core.ExprEq.lk_expr_eqv, lk_induct_val_ctors, lk_cinfo_val,
      lk_cinfo_lparams, lk_cinfo_type, lk_list_length, lk_cinfo_is_induct,
      { lk_sf_env_find_rt_local with name := "lk_env_find_rt" }, lk_quot_mk_expected_eq_type,
      lk_quot_mk_expected_eq_refl_type, lean__quot_mk_name_exp])
    (f := lean__check_eq_type) hSub (by t_kernel_rfl)
    (lkQuot_fns_wf lean__check_eq_type (by simp [lkQuot_fns, lkQuotCore_fns]))
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lean__check_eq_type]; rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q hspec
  dsimp only [q4_checkEqTypeSpec] at hspec
  unfold Func.wp lean__check_eq_type_body
  by_cases h0 : rt = 0#64 ∨ envRaw = 0#64
  · rw [ite_eq_left h0] at hspec
    rcases h0 with rfl | rfl
    · c0_hsteps; exact hspec
    · by_cases hrt : rt = 0#64 <;> (try subst hrt) <;> (c0_hsteps; exact hspec)
  rw [ite_eq_right h0] at hspec
  have ⟨hrtNe, henvNe⟩ := not_or.mp h0
  rcases hspec with ⟨H, ext, rest, envD, F, hEnv, hInv, hFr, hm, hQ⟩
  have hDec := sfCanonΓL1_has_dec_extCore ro
  have hEqv := q4_has_expr_eqv ro hnd
  have hLen := sfCanonΓL1_has_list_length ro hnd
  have hHead := sfCanonΓL1_has_list_head ro hnd
  have hLpsF := FullWpL1Clean.sfCanonΓL1_has_cinfo_lparams ro hnd
  have hTyF := FullWpL1Clean.sfCanonΓL1_has_cinfo_type ro hnd
  c0_hsteps; apply wp_call_of_spec; apply q4_has_quot_mk_name_exp ro hnd
  dsimp only [vals, Arg.val, q4_quotMkNameExpSpec]
  refine ⟨H, ext, bagAdd envD.bag rest, .anonymous, envD.mem (H, ext) envRaw ⋆ F,
    by unfold UnivLeafQuotSafeBuild.LkQuotNameSpecOk; decide, hInv, hFr, rfl, fun h => absurd rfl h,
    by fperm hm, fun ok1 nmEq err1 H1 m1 hle1 hInv1 hok1 hm1 => ?_⟩
  have hEnv1 : v2AlignEnvInv (H1, ext) envRaw envD :=
    v2AlignEnvInv_mono hEnv hInv1.1.1 (hle1.anti fun _ hr => q4_reach_mono_addL hr)
  have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ envD.mem (H1, ext) envRaw ⋆
    F) m1 := by
    exact q4_tz_envMem_swap hm1
  cases ok1 with
  | false => c0_hsteps; exact hQ false err1 H1 m1 hle1 hEnv1 hInv1 hm1'
  | true =>
    obtain ⟨hnmEqNe, nmEqV, hnmEqV⟩ := hok1 rfl
    c0_hsteps
    let finish (ok : Bool) (err : BitVec 32) {Hx : LkHeapMap} {mx : Mem 64}
        (hlex : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envD.bag rest))) H Hx)
        (hInvx : v2HeapInv Hx (rcAdd1 (bagAdd envD.bag rest) nmEq))
        (hmx : (LkTwoZoneExtInv rt Hx LkPersistMap.empty ext ⋆ envD.mem (Hx, ext) envRaw ⋆ F) mx) :
        wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
          (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var nmEq, ()) fun _ =>
            .ret (.imm ok, .imm err, ())) mx := by
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      have hFrx : LkExtFramed ext (envD.mem (Hx, ext) envRaw ⋆ F) := fun q c hqc m0 hm0 =>
        hFr q c hqc m0 (sep_mono (fun _ hx => q4_envMem_heap_irrel (HB := H) hx) hm0)
      refine v2HeapInv_dec hFrx hInvx (by fperm hmx) fun _ Hy my hley _ hInvy hmy => by
        c0_hsteps
        have hle0y := lkHeapLeOn_reach_trans hlex hley
        have hEnvy := v2AlignEnvInv_mono (ext' := ext) hEnv hInvy.1.1
          (hle0y.anti fun _ hr => q4_reach_mono_addL hr)
        have hmy' : (LkTwoZoneExtInv rt Hy LkPersistMap.empty ext ⋆ envD.mem (Hy, ext) envRaw ⋆ F)
            my := by
          exact q4_tz_envMem_swap hmy
        exact hQ ok err Hy my hle0y hEnvy hInvy hmy'
    have hInv1B : v2HeapInv H1 (bagAdd envD.bag (rcAdd1 rest nmEq)) :=
      v2HeapInv_weaken (fun q => by
        simp only [↓reduceIte]; dsimp only [bagAdd, rcAdd1]; split <;> omega) hInv1
    apply wp_call_of_spec; apply UnivLeafQuotSafeBase.sfCanonΓL1_has_env_find_rt_local ro hnd
    dsimp only [vals, Arg.val, UnivTcCicEnvWpBase.lkSfEnvFindRtLocalSpec]
    refine q4_v2_find_local_step hEnv1.1 hInv1B hnmEqV hm1' fun eqCi heqCi => ?_
    rcases heqCi with rfl | ⟨eqCiV, hEqCiL, hEqCiR⟩
    · c0_hsteps; exact finish false 1#32 hle1 hInv1 hm1'
    have hinvL1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm1') hInv1.1.2.2.2.2.2.1
    cases eqCiV with
    | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | ctorInfo _ | recInfo _ =>
      rcases hEqCiL with ⟨vp, hCci, _⟩
      have hCiNe : eqCi ≠ 0#64 := hCci.1
      c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_cinfo_is_induct ro hnd
      dsimp only [vals, Arg.val, lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
      rw [ite_eq_right (by rw [hCci.2.1]; decide)]
      obtain ⟨hdr, R0, ht, _, _, hmC⟩ := liveCtor_sep hinvL1 hCci
      refine ⟨hdr, _, by fperm hmC, ?_⟩
      have hne5 : (hdr.tag.setWidth 32 == 5#32) = false := by
        apply beq_eq_false_iff_ne.mpr; intro h
        have := congrArg BitVec.toNat h; simp [ht] at this
      rw [hne5]; simp only [Bool.false_eq_true, ↓reduceIte]
      c0_hsteps; exact finish false 13#32 hle1 hInv1 hm1'
    | inductInfo iv =>
      rcases hEqCiL with ⟨ivp, hCci, hIvR⟩
      rcases hIvR with ⟨_, cvp, _, _, _, ctp, _, hCiv, ⟨_, lpp, typ, hCcv, _, hLpsR, hTyR⟩,
        _, _, _, hCtR, _⟩
      have hCiNe : eqCi ≠ 0#64 := hCci.1
      c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_cinfo_is_induct ro hnd
      dsimp only [vals, Arg.val, lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
      rw [ite_eq_right (by rw [hCci.2.1]; decide)]
      obtain ⟨hdr, R0, ht, _, _, hmC⟩ := liveCtor_sep hinvL1 hCci
      refine ⟨hdr, _, by fperm hmC, ?_⟩
      have heq5 : hdr.tag.setWidth 32 = 5#32 := BitVec.eq_of_toNat_eq (by simp [ht])
      rw [heq5]; simp only [beq_self_eq_true, ↓reduceIte]; c0_hsteps
      apply wp_call_of_spec; apply hLpsF; dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
      obtain ⟨_, hCci0⟩ := q4_fieldCell_live hinvL1 hCci 0 (by simp)
      obtain ⟨_, hCiv0⟩ := q4_fieldCell_live hinvL1 hCiv 0 (by simp)
      obtain ⟨_, hCcv1⟩ := q4_fieldCell_live hinvL1 hCcv 1 (by simp)
      refine ⟨ivp, cvp, lpp, _, _, _, hCci0, hCiv0, hCcv1, ?_⟩
      apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, lkListLengthSpec]
      refine ⟨iv.toConstantVal.levelParams.length, q4_list_chain_live hinvL1 hLpsR, ?_⟩
      cases hLps : iv.toConstantVal.levelParams with
      | nil => simp only [List.length_nil]; c0_hsteps; exact finish false 13#32 hle1 hInv1 hm1'
      | cons uNm0 uTl =>
        by_cases hlen1 : BitVec.ofNat 64 (uNm0 :: uTl).length ≠ 1#64
        · c0_hsteps; exact finish false 13#32 hle1 hInv1 hm1'
        have hlen1' := Classical.not_not.mp hlen1; rw [hlen1']; rw [hLps] at hLpsR
        rcases hLpsR with ⟨up0, _, hClp0, huNm0, _⟩
        c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_cinfo_val ro hnd
        dsimp only [vals, Arg.val]
        refine q4_fieldGet_live hinvL1 hCci 0 (by simp) ?_
        apply wp_call_of_spec; apply sfCanonΓL1_has_induct_val_ctors ro hnd
        dsimp only [vals, Arg.val]
        refine q4_fieldGet_live hinvL1 hCiv 4 (by simp) ?_
        apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, lkListLengthSpec]
        refine ⟨iv.ctors.length, q4_list_chain_live hinvL1 hCtR, ?_⟩
        cases hCts : iv.ctors with
        | nil => simp only [List.length_nil]; c0_hsteps; exact finish false 13#32 hle1 hInv1 hm1'
        | cons cNm0 cTl =>
          by_cases hclen1 : BitVec.ofNat 64 (cNm0 :: cTl).length ≠ 1#64
          · c0_hsteps; exact finish false 13#32 hle1 hInv1 hm1'
          have hclen1' := Classical.not_not.mp hclen1; rw [hclen1']; rw [hCts] at hCtR
          rcases hCtR with ⟨cp0, _, hCct0, hcNm0, _⟩
          have hR_ivp : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) ivp :=
            q4_reach_ctor_child (q4_reach_mono_rcAdd1 (q4_reach_mono_addL hEqCiR)) hCci (by simp)
          have hR_cvp : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) cvp :=
            q4_reach_ctor_child hR_ivp hCiv (by simp)
          have hR_lpp : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) lpp :=
            q4_reach_ctor_child hR_cvp hCcv (by simp)
          have hR_typ : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) typ :=
            q4_reach_ctor_child hR_cvp hCcv (by simp)
          have hR_up0 : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) up0 :=
            q4_reach_ctor_child hR_lpp hClp0 (by simp)
          have hR_ctp : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) ctp :=
            q4_reach_ctor_child hR_ivp hCiv (by simp)
          have hR_cp0 : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) cp0 :=
            q4_reach_ctor_child hR_ctp hCct0 (by simp)
          c0_hsteps; apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val]
          refine q4_listHead_live hinvL1 hClp0 ?_
          apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_expected_eq_type ro hnd
          dsimp only [vals, Arg.val, v2QuotMkExpEqTySpec]
          have hFr1 : LkExtFramed ext (envD.mem (H1, ext) envRaw ⋆ F) := fun q c hqc m0 hm0 =>
            hFr q c hqc m0 (sep_mono (fun _ hx => q4_envMem_heap_irrel (HB := H) hx) hm0)
          refine ⟨H1, ext, rcAdd1 (bagAdd envD.bag rest) nmEq, uNm0, envD.mem (H1, ext) envRaw ⋆ F,
            hInv1, hFr1, huNm0, hR_up0, by fperm hm1', fun expEq H2 m2 hle2 hInv2 hexpEq hm2 => ?_⟩
          have hle02 := lkHeapLeOn_reach_trans hle1 (hle2.anti fun _ hr => q4_reach_mono_rcAdd1 hr)
          have hm2' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ envD.mem (H2, ext) envRaw ⋆ F)
              m2 := by
            exact q4_tz_envMem_swap hm2
          by_cases hex0 : expEq = 0#64
          · subst hex0; rw [show v2OptAdd _ 0#64 = _ by unfold v2OptAdd; rfl] at hInv2
            c0_hsteps; exact finish false 15#32 hle02 hInv2 hm2'
          · rcases hexpEq with h1 | ⟨expEqV, hexpEqV⟩; · exact absurd h1 hex0
            rw [show v2OptAdd _ expEq = rcAdd1 _ expEq by unfold v2OptAdd; rw [ite_eq_right hex0]]
              at hInv2
            c0_hsteps
            have hinvL2 := lkTwoZoneExt_to_liveHeapInv (by fperm hm2') hInv2.1.2.2.2.2.2.1
            have hCci2 := q4_ctor_mono_on hle2 (q4_reach_mono_rcAdd1
              (q4_reach_mono_addL hEqCiR)) hCci
            have hCiv2 := q4_ctor_mono_on hle2 hR_ivp hCiv
            have hCcv2 := q4_ctor_mono_on hle2 hR_cvp hCcv
            apply wp_call_of_spec; apply hTyF; dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
            obtain ⟨_, hCci02⟩ := q4_fieldCell_live hinvL2 hCci2 0 (by simp)
            obtain ⟨_, hCiv02⟩ := q4_fieldCell_live hinvL2 hCiv2 0 (by simp)
            obtain ⟨_, hCcv22⟩ := q4_fieldCell_live hinvL2 hCcv2 2 (by simp)
            refine ⟨ivp, cvp, typ, _, _, _, hCci02, hCiv02, hCcv22, ?_⟩
            have hFr2 : LkExtFramed ext (envD.mem (H2, ext) envRaw ⋆ F) := fun q c hqc m0 hm0 =>
              hFr q c hqc m0 (sep_mono (fun _ hx => q4_envMem_heap_irrel (HB := H) hx) hm0)
            apply wp_call_of_spec; apply hEqv; dsimp only [vals, Arg.val, v2ExprEqvSpec]
            refine ⟨H2, ext, rcAdd1 (rcAdd1 (bagAdd envD.bag rest) nmEq) expEq, expEqV,
              iv.toConstantVal.type, envD.mem (H2, ext) envRaw ⋆ F, hInv2, hFr2, hexpEqV,
              TwoZoneReach.root (by unfold rcSupp rcAdd1; simp),
              liveExprIn_mono_on hle2 (heapClosed_reach _ _) hR_typ hTyR,
              q4_reach_mono_rcAdd1 (q4_reach_le hle2 hR_typ), by fperm hm2', fun eq1 m3 heq1 hm3 =>
                ?_⟩
            -- Drop `expEq` immediately (RAII scope exit).
            have hDropExp (okR : Bool) (errR : BitVec 32) :
                wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
                  (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var expEq, ())
                    fun _ =>
                   .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var nmEq, ()) fun _ =>
                   .ret (.imm okR, .imm errR, ())) m3 := by
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine v2HeapInv_dec hFr2 hInv2 hm3 fun _ H3 m4 hle3 _ hInv3 hm4 =>
                finish okR errR (lkHeapLeOn_reach_trans hle02
                  (hle3.anti fun _ hr => q4_reach_mono_rcAdd1 hr)) hInv3 (by
                    exact q4_tz_envMem_swap hm4)
            rcases heq1 with rfl | rfl | rfl
            · c0_hsteps; exact hDropExp false 13#32
            · -- `eq1 = 1#32`: drop `expEq`, then check `Eq.refl`!
              c0_hsteps; apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine v2HeapInv_dec hFr2 hInv2 hm3 fun _ H3 m4 hle3 _ hInv3 hm4 => ?_
              have hle13 := lkHeapLeOn_reach_trans hle2 hle3
              have hle03 := lkHeapLeOn_reach_trans hle1 (hle13.anti fun _ hr =>
                q4_reach_mono_rcAdd1 hr)
              have hEnv3 := v2AlignEnvInv_mono (ext' := ext) hEnv hInv3.1.1
                (hle03.anti fun _ hr => q4_reach_mono_addL hr)
              have hm4' : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ envD.mem (H3,
                ext) envRaw ⋆ F)
                  m4 := by
                exact q4_tz_envMem_swap hm4
              have hinvL3 := lkTwoZoneExt_to_liveHeapInv (by fperm hm4') hInv3.1.2.2.2.2.2.1
              have hCct03 := q4_ctor_mono_on hle13 hR_ctp hCct0
              c0_hsteps; apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val]
              refine q4_listHead_live hinvL3 hCct03 ?_
              have hInv3B : v2HeapInv H3 (bagAdd envD.bag (rcAdd1 rest nmEq)) :=
                v2HeapInv_weaken (fun q => by dsimp only [bagAdd, rcAdd1]; split <;> omega) hInv3
              apply wp_call_of_spec
              apply UnivLeafQuotSafeBase.sfCanonΓL1_has_env_find_rt_local ro hnd
              dsimp only [vals, Arg.val, UnivTcCicEnvWpBase.lkSfEnvFindRtLocalSpec]
              refine q4_v2_find_local_step hEnv3.1 hInv3B
                (liveNameIn_mono_on hle13 (heapClosed_reach _ _) hR_cp0 hcNm0) hm4'
                fun rCi hrCi => ?_
              rcases hrCi with rfl | ⟨rCiV, hRCiL, hRCiR⟩
              · c0_hsteps; exact finish false 1#32 hle03 hInv3 hm4'
              obtain ⟨_, rvp, rcvp, _, rlpp, rtyp, _, _, hCrci, hCrv, hCrcv, hRLps, hRTy⟩ :=
                q4_cinfo_cval_live hRCiL
              have hRCiNe : rCi ≠ 0#64 := hCrci.1
              c0_hsteps; apply wp_call_of_spec; apply hLpsF
              dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
              obtain ⟨_, hCrci0⟩ := q4_fieldCell_live hinvL3 hCrci 0 (by simp)
              obtain ⟨_, hCrv0⟩ := q4_fieldCell_live hinvL3 hCrv 0 (by simp)
              obtain ⟨_, hCrcv1⟩ := q4_fieldCell_live hinvL3 hCrcv 1 (by simp)
              refine ⟨rvp, rcvp, rlpp, _, _, _, hCrci0, hCrv0, hCrcv1, ?_⟩
              apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, lkListLengthSpec]
              refine ⟨rCiV.toConstantVal.levelParams.length, q4_list_chain_live hinvL3 hRLps, ?_⟩
              cases hRL : rCiV.toConstantVal.levelParams with
              | nil =>
                simp only [List.length_nil]; c0_hsteps; exact finish false 13#32 hle03 hInv3 hm4'
              | cons ru0 ruTl =>
                by_cases hrlen1 : BitVec.ofNat 64 (ru0 :: ruTl).length ≠ 1#64
                · c0_hsteps; exact finish false 13#32 hle03 hInv3 hm4'
                have hrlen1' := Classical.not_not.mp hrlen1; rw [hrlen1']; rw [hRL] at hRLps
                rcases hRLps with ⟨rup0, _, hCrlp0, hru0, _⟩
                have hR_rvp : HeapReach H3 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) rvp :=
                  q4_reach_ctor_child (q4_reach_mono_rcAdd1 (q4_reach_mono_addL hRCiR)) hCrci
                    (by simp)
                have hR_rcvp : HeapReach H3 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) rcvp :=
                  q4_reach_ctor_child hR_rvp hCrv (by simp)
                have hR_rlpp : HeapReach H3 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) rlpp :=
                  q4_reach_ctor_child hR_rcvp hCrcv (by simp)
                have hR_rtyp : HeapReach H3 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) rtyp :=
                  q4_reach_ctor_child hR_rcvp hCrcv (by simp)
                have hR_rup0 : HeapReach H3 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) rup0 :=
                  q4_reach_ctor_child hR_rlpp hCrlp0 (by simp)
                have hFr3 : LkExtFramed ext (envD.mem (H3, ext) envRaw ⋆ F) := fun q c hqc m0 hm0 =>
                  hFr q c hqc m0 (sep_mono (fun _ hx => q4_envMem_heap_irrel (HB := H) hx) hm0)
                c0_hsteps; apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val]
                refine q4_listHead_live hinvL3 hCrlp0 ?_
                apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_expected_eq_refl_type ro hnd
                dsimp only [vals, Arg.val, v2QuotMkExpEqReflTySpec]
                refine ⟨H3, ext, rcAdd1 (bagAdd envD.bag rest) nmEq, nmEqV, ru0,
                  envD.mem (H3, ext) envRaw ⋆ F, hInv3, hFr3,
                  liveNameIn_mono_on hle13 (heapClosed_reach _ _)
                    (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) hnmEqV,
                  hru0, TwoZoneReach.root (by unfold rcSupp rcAdd1; simp), hR_rup0,
                  by fperm hm4', fun expR H4 m5 hle4 hInv4 hexpR hm5 => ?_⟩
                have hle04 := lkHeapLeOn_reach_trans hle03
                  (hle4.anti fun _ hr => q4_reach_mono_rcAdd1 hr)
                have hm5' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆
                    envD.mem (H4, ext) envRaw ⋆ F) m5 := by
                  exact q4_tz_envMem_swap hm5
                by_cases hxr0 : expR = 0#64
                · subst hxr0; rw [show v2OptAdd _ 0#64 = _ by unfold v2OptAdd; rfl] at hInv4
                  c0_hsteps; exact finish false 15#32 hle04 hInv4 hm5'
                · rcases hexpR with h1 | ⟨expRV, hexpRV⟩; · exact absurd h1 hxr0
                  rw [show v2OptAdd _ expR = rcAdd1 _ expR by unfold v2OptAdd; rw [ite_eq_right
                    hxr0]]
                    at hInv4
                  c0_hsteps
                  have hinvL4 := lkTwoZoneExt_to_liveHeapInv (by fperm hm5') hInv4.1.2.2.2.2.2.1
                  have hCrci4 := q4_ctor_mono_on hle4
                    (q4_reach_mono_rcAdd1 (q4_reach_mono_addL hRCiR)) hCrci
                  have hCrv4 := q4_ctor_mono_on hle4 hR_rvp hCrv
                  have hCrcv4 := q4_ctor_mono_on hle4 hR_rcvp hCrcv
                  apply wp_call_of_spec; apply hTyF
                  dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
                  obtain ⟨_, hCrci04⟩ := q4_fieldCell_live hinvL4 hCrci4 0 (by simp)
                  obtain ⟨_, hCrv04⟩ := q4_fieldCell_live hinvL4 hCrv4 0 (by simp)
                  obtain ⟨_, hCrcv24⟩ := q4_fieldCell_live hinvL4 hCrcv4 2 (by simp)
                  refine ⟨rvp, rcvp, rtyp, _, _, _, hCrci04, hCrv04, hCrcv24, ?_⟩
                  have hFr4 : LkExtFramed ext (envD.mem (H4, ext) envRaw ⋆ F) :=
                    fun q c hqc m0 hm0 =>
                      hFr q c hqc m0 (sep_mono (fun _ hx => q4_envMem_heap_irrel (HB := H) hx) hm0)
                  apply wp_call_of_spec; apply hEqv; dsimp only [vals, Arg.val, v2ExprEqvSpec]
                  refine ⟨H4, ext, rcAdd1 (rcAdd1 (bagAdd envD.bag rest) nmEq) expR,
                    rCiV.toConstantVal.type, expRV, envD.mem (H4, ext) envRaw ⋆ F, hInv4, hFr4,
                    liveExprIn_mono_on hle4 (heapClosed_reach _ _) hR_rtyp hRTy,
                    q4_reach_mono_rcAdd1 (q4_reach_le hle4 hR_rtyp), hexpRV,
                    TwoZoneReach.root (by unfold rcSupp rcAdd1; simp), by fperm hm5',
                    fun eq2 m6 heq2 hm6 => ?_⟩
                  have hDropRefl (okR : Bool) (errR : BitVec 32) :
                      wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
                        (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var expR, ())
                          fun _ => .call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                            (.var rt, .var nmEq, ()) fun _ => .ret (.imm okR, .imm errR,
                              ())) m6 := by
                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                    refine v2HeapInv_dec hFr4 hInv4 hm6 fun _ H5 m7 hle5 _ hInv5 hm7 =>
                      finish okR errR (lkHeapLeOn_reach_trans hle04
                        (hle5.anti fun _ hr => q4_reach_mono_rcAdd1 hr)) hInv5 (by
                          exact q4_tz_envMem_swap hm7)
                  rcases heq2 with rfl | rfl | rfl
                  · c0_hsteps; exact hDropRefl false 13#32
                  · c0_hsteps; exact hDropRefl true 0#32
                  · c0_hsteps; exact hDropRefl false 15#32
            · c0_hsteps; exact hDropExp false 15#32


#assert_std3 q4_reach_mono_add
#assert_std3 q4_reach_mono_addL
#assert_std3 q4_reach_mono_rcAdd1
#assert_std3 q4_reach_le
#assert_std3 q4_live_of_reach
#assert_std3 q4_envMem_heap_irrel
#assert_std3 q4_tz_envMem_swap
#assert_std3 q4_reach_mono_rcAddList
#assert_std3 q4_rcAddList_bagAdd_comm
#assert_std3 q4_cleanBitDelta_preserves_alignEnvInv
#assert_std3 q4_env_split_clean
#assert_std3 q4_env_table_props
#assert_std3 q4_envMarkQuotClean4Spec
#assert_std3 q4_has_env_mark_quot_clean4
#assert_std3 q4_quotCheckFreshSpec
#assert_std3 q4_quotAddConstSpec
#assert_std3 q4_quotMkNameExpSpec
#assert_std3 q4_quotMkCinfoExpSpec
#assert_std3 q4_checkEqTypeSpec
#assert_std3 q4_has_quot_check_fresh
#assert_std3 q4_has_quot_add_const
#assert_std3 q4_has_quot_mk_name_exp
#assert_std3 q4_has_quot_mk_cinfo_exp
#assert_std3 q4_has_check_eq_type

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotCheck
