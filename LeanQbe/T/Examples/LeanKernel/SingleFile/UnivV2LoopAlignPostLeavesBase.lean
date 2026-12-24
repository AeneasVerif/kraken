/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpSpecs
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Post-Decode Leaves Base (`clean_single`, `free_obj_array`,
`free_mode_v_spec`) (`SingleFile/UnivV2LoopAlignPostLeavesBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Leaf 1 (`lk_env_update_clean_single` on `LkTwoZoneExtInv + v2HeapInv`):**
   - `v2EnvUpdateCleanSingleSpec` & `sfCanonΓL1_has_v2_env_update_clean_single`:
     lifts `UnivArenaSnapWpCleanCore.sfCanonΓL1_has_env_update_clean_single_gen` onto
     `LkTwoZoneExtInv + v2HeapInv`, keeping `H' = H, ext' = ext` and preserving `v2AlignEnvInv`
     (`sfSafeEnvInv ∧ v2EnvRecArityOk`), `v2AlignTcInv`, `v2HeapInv`, and `LkMpzAllocClosedOn`.
2. **Leaves 5 & 6 (`lk_sf_free_obj_array` & `lk_sf_free_mode_v_spec`) on `lkDecodeModelV2NoMd`:**
   - `sfCanonΓL1_has_mheap_free_v2NoMd`, `sfCanonΓL1_has_dec_v2NoMd`,
     `sfCanonΓL1_has_free_obj_array_v2NoMd`, `sfCanonΓL1_has_free_mode_v_spec_v2NoMd`.
3. **Leaves 5 & 6 (`lk_sf_free_obj_array` & `lk_sf_free_mode_v_spec`) on Post-Decode
   `LkTwoZoneExtInv + v2HeapInv + LkMpzAllocClosedOn`:**
   - `v2FreeObjArraySpec` & `sfCanonΓL1_has_v2_free_obj_array`,
   - `v2FreeModeVSpecSpec` & `sfCanonΓL1_has_v2_free_mode_v_spec`:
     unconditional OOM-safe release via `v2HeapInv_dec` + `lkTwoZoneExt_free_buf`, preserving
     `LkHeapLeOn (HeapReach H (rcSupp rest)) H H'`, `v2HeapInv`, `LkMpzAllocClosedOn`,
     `v2AlignEnvInv`, and `v2AlignTcInv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsLeanObjDecOom Runtime.ProofsTwoZoneExt
open Core.Spec Core.Abstract Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.QuotProofs
open Accel.Hook.DispatchWp
open Kernel Decode FullWpCanon FullWpEmbed FullWpBadHdr FullWpDecode FullWpL1Env FullWpL1Clean
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclCoreWpBase (LkEnvCleanBitDelta)
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp7
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpDec UnivDecodeBridgeWpDec2
open UnivDecodeBridgeWpSpecs UnivDecodeBridgeWpEnv
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivArenaSnapWpCleanCore
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (LkHeapMpzWf rcAdd1 rcSupp)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2LoopInvAlignState
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignPostLeavesBase leaked arch imports: {arch.toList}"

/-! ## 0. Shared Private Helpers (`LkEnvCleanBitDelta`, Sublist Lifters, & `v2HeapInv` Dec) -/

private theorem pl_or_cleanBit_and3 (st : BitVec 64) :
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

/-- `LkEnvCleanBitDelta` preserves `bag`, `es`, `v2AlignEnvInv` (`sfSafeEnvInv ∧ v2EnvRecArityOk`).
-/
theorem v2CleanBitDelta_preserves_alignEnvInv {st : DecodeSt} {envRaw : BitVec 64}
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
    · rw [h]; exact ⟨rfl, rfl, rfl, pl_or_cleanBit_and3 _⟩
  have hMem : ∀ s' ∈ slots', ∃ s ∈ d.slots,
      s'.name = s.name ∧ s'.hash = s.hash ∧ s'.cinfo = s.cinfo ∧
      (s'.state &&& 3#64) = (s.state &&& 3#64) := by
    intro s' hs'
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hs'
    have hi : i < d.slots.length := by rw [← hDelta.1]; exact hi'
    exact ⟨d.slots[i]'hi, List.getElem_mem hi, hElem i hi hi'⟩
  have hBag : bagOfEnvSlots slots' = bagOfEnvSlots d.slots := by
    have go : ∀ (a b : List LkEnvSlot), LkEnvCleanBitDelta a b →
        bagOfEnvSlots b = bagOfEnvSlots a := by
      intro a; induction a with
      | nil =>
        intro b hb; cases b with
        | nil => rfl
        | cons _ _ => simp [LkEnvCleanBitDelta] at hb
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
          · rw [h, pl_or_cleanBit_and3, hih]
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
          · rw [h, pl_or_cleanBit_and3]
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
          · rw [h, pl_or_cleanBit_and3]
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

private theorem pl_env_split_for_clean {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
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
          unfold LkDecodeEnvData.mem at hx; rw [ite_eq_left hes0] at hx; rw [hes0]; exact hx.2.2)
        hm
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

private theorem pl_env_table_props {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} (hEnv : sfSafeEnvInv (H, ext) envRaw d) :
    d.slots.length = d.cap.toNat ∧
    (d.cap ≠ 0#64 → d.es ≠ 0#64 ∧ (d.cap &&& (d.cap - 1#64)) = 0#64 ∧ d.cap.toNat < 2 ^ 59) ∧
    (∀ ent ∈ d.slots, (ent.state &&& 3#64) = 1#64 → ∃ nm, LiveNameIn H ent.name nm) := by
  by_cases hes0 : d.es = 0#64
  · obtain ⟨hc0, _, _, hnil, _⟩ := hEnv.2.1 hes0
    refine ⟨by rw [hnil, hc0]; rfl, fun h => absurd hc0 h, fun _ hm => by rw [hnil] at hm; cases hm⟩
  · obtain ⟨hpos, hpow, hlt, _, _, _, hsl, _, _, _, hlive, _, _⟩ := hEnv.2.2 hes0
    exact ⟨hsl, fun _ => ⟨hes0, hpow, by omega⟩, fun s hs hu =>
      let ⟨nm, _, hnm, _⟩ := hlive s hs hu; ⟨nm, hnm⟩⟩

public section

/-! ## 1. Leaf 1: `lk_env_update_clean_single` on `LkTwoZoneExtInv + v2HeapInv` -/

/-- `lk_env_update_clean_single(rt, pool, env, ci)` over `LkTwoZoneExtInv + v2HeapInv`:
preserves `H`, `ext`, `envData.bag`, `envData.es`, `v2AlignEnvInv` (`sfSafeEnvInv ∧
v2EnvRecArityOk`), `v2HeapInv`, and (trivially via `H' = H`) `LkMpzAllocClosedOn` and
`v2AlignTcInv`! -/
@[expose] def v2EnvUpdateCleanSingleSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, ci, ()) m Q _ =>
    rt ≠ 0#64 ∧
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (envData : LkDecodeEnvData) (ciV : LkConstInfo)
      (F : Mem 64 → Prop),
      v2AlignEnvInv (H, ext) envRaw envData ∧ LiveCInfoIn H ci ciV ∧
      v2HeapInv H (bagAdd envData.bag R) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (rc : BitVec 32) (envData' : LkDecodeEnvData) (m' : Mem 64),
        envData'.bag = envData.bag → envData'.es = envData.es →
        v2AlignEnvInv (H, ext) envRaw envData' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData'.mem (H, ext) envRaw ⋆ F) m' →
        Q (rc, ()) m'

theorem v2EnvUpdateCleanSingleSpec_mono : SpecMono v2EnvUpdateCleanSingleSpec := by
  rintro ⟨_, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨hrt, H, ext, R, d, ciV, F, hEnv, hCi, hInv, hm, hQ⟩ hi
  exact ⟨hrt, H, ext, R, d, ciV, F, hEnv, hCi, hInv, hm,
    fun rc d' m' hb he hE' hm' => hi _ _ (hQ rc d' m' hb he hE' hm')⟩

/-- Discharges `lk_env_update_clean_single` (`v2EnvUpdateCleanSingleSpec`) directly in
`sfCanonΓL1 lkSfRtLiveMod ro` over `LkTwoZoneExtInv + v2HeapInv` (`0` mocks, `0` `mpAlloc < 2^31`,
preserves `v2AlignEnvInv`, `v2HeapInv`, `LkMpzAllocClosedOn`, and `v2AlignTcInv`)! -/
theorem sfCanonΓL1_has_v2_env_update_clean_single (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_single"
      v2EnvUpdateCleanSingleSpec := by
  rintro ⟨rt, pool, envRaw, ci, ⟨⟩⟩ m0 Q X ⟨hrt0, H, ext, R, d, ciV, F, hEnv, hCi, hInv, hm0, hQ⟩
  have hinvL : LkLiveHeapInv rt H m0 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hInv.1.2.2.2.2.2.1
  obtain ⟨mZ0, mR0, hu0, hd0, ⟨_, hZ0⟩, hR0⟩ := sep_iff.mp (by fperm hm0 :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m0)
  have hm0a : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ d.mem (H, ext) envRaw ⋆ F)) m0 := by
    have h0 := sep_iff.mpr ⟨mZ0, mR0, hu0, hd0, hZ0, hR0⟩; fperm h0
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack hm0a
  obtain ⟨Slack, hRepEnv, hmEnv⟩ := pl_env_split_for_clean hEnv.1 (by
    dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW :
    (d.mem (H, ext) envRaw ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) m0)
  let RestF : Mem 64 → Prop := lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ Slack ⋆ F
  obtain ⟨mHead, mRest, huR, hdR, hmHead, hmRest⟩ := sep_iff.mp (by
    dsimp only [RestF]; fperm hmEnv :
    ((MultiHeapInv rt w.regs w.live ⋆
      (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots))) ⋆ RestF) m0)
  obtain ⟨hsl, hcapP, hKeys⟩ := pl_env_table_props hEnv.1
  refine sfCanonΓL1_has_env_update_clean_single_gen ro hnd (rt, pool, envRaw, ci, ()) m0 Q X
    ⟨hrt0, hEnv.1.1, H, ciV, d.es, d.cap, d.len, d.tombs, d.ver, d.upGen, d.qi, d.tl, d.slots,
     w.regs, w.live, mRest, hinvL, hCi, hsl, hcapP, hKeys,
     sep_iff.mpr ⟨mHead, mRest, huR, hdR, hmHead, rfl⟩,
     fun rc regs' slots' m' _ hDelta hm' => ?_⟩
  obtain ⟨hBagEq, hEsEq, hEnv'⟩ := v2CleanBitDelta_preserves_alignEnvInv hDelta hEnv
  have hm'Rest : (MultiHeapInv rt regs' w.live ⋆
      (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        (if d.cap = 0#64 then emp else lkEnvSlots d.es slots') ⋆ Slack) ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ F)) m' := by
    have h0 := sep_mono (P := Eq mRest) (fun _ hx => hx ▸ hmRest) (by fperm hm' : (Eq mRest ⋆ _) m')
    dsimp only [RestF] at h0; fperm h0
  have hm'Env := sep_mono
    (P := lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
      (if d.cap = 0#64 then emp else lkEnvSlots d.es slots') ⋆ Slack)
    (P' := ({ d with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw)
    (fun _ hx => hRepEnv slots' _ hDelta hx) (by fperm hm'Rest)
  let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0 := { w with regs := regs' }
  have hCore := lkZoneCore_pack w'
    (F := LkPersistMem LkPersistMap.empty ⋆
      ({ d with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw ⋆ F)
    (by dsimp only [w', LkZoneCoreData.mem]; fperm hm'Env)
  obtain ⟨mZ', mEF', hu', hd', hZ', hEF'⟩ := sep_iff.mp (by fperm hCore :
    ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ LkPersistMem LkPersistMap.empty) ⋆
      (({ d with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw ⋆ F)) m')
  have hmTZ' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      ({ d with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw ⋆ F) m' := by
    have htz' : LkTwoZoneExtInv rt H LkPersistMap.empty ext mZ' := ⟨fun _ => Or.inr rfl, hZ'⟩
    have h0 := sep_iff.mpr ⟨mZ', mEF', hu', hd', htz', hEF'⟩; fperm h0
  exact hQ rc { d with slots := slots' } m' hBagEq hEsEq hEnv' hmTZ'

end

/-! ## 2. Leaves 5 & 6 (`lk_sf_free_obj_array`, `lk_sf_free_mode_v_spec`) on `lkDecodeModelV2NoMd`
-/

private theorem pl_decChildOom_sub {H0 Hc Hqc : LkHeapMap} {Qc : List (BitVec 64)} {c : BitVec 64}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hSub0 : ∀ p o, Hc p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag)
    (hSubQ0 : ∀ p o, Hqc p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧
      o.hdr.tag = o0.hdr.tag)
    (h : LkDecChildOomPost Hc Hqc LkPersistMap.empty Qc c P) :
    LkDecChildOomPost Hc Hqc LkPersistMap.empty Qc c (fun H1 Q1 Hq1 =>
      P H1 Q1 Hq1 ∧
      (∀ p o, H1 p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag) ∧
      (∀ p o, Hq1 p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧
        o.hdr.tag = o0.hdr.tag)) := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip] at h ⊢; exact ⟨h, hSub0, hSubQ0⟩
  · rw [ite_eq_right hskip] at h ⊢; simp only [LkPersistMap.empty] at h ⊢
    cases hc : Hc c with
    | none => rw [hc] at h; exact False.elim h
    | some oc =>
      rw [hc] at h; dsimp only at h ⊢
      by_cases hlr : lkRcIsLastRef oc.hdr.rc = true
      · rw [ite_eq_left hlr] at h ⊢
        refine ⟨⟨h.1, fun p o hp => ?_, fun p o hp => ?_⟩, ⟨h.2, fun p o hp => ?_, hSubQ0⟩⟩
        · by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase] at hp
          · rw [lkHeapMap_erase_ne _ hpc] at hp; exact hSub0 p o hp
        · by_cases hpc : p = c
          · subst p; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
            subst hp; exact hSub0 c oc hc
          · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hSubQ0 p o hp
        · by_cases hpc : p = c
          · subst p; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
            subst hp; exact hSub0 c oc hc
          · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hSub0 p o hp
      · rw [ite_eq_right hlr] at h ⊢
        refine ⟨h, fun p o hp => ?_, hSubQ0⟩
        unfold LkHeapMap.decSharedAt at hp; rw [hc] at hp
        by_cases hpc : p = c
        · subst p; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
          subst hp; obtain ⟨o0, ho0, hp0, ht0⟩ := hSub0 c oc hc
          exact ⟨o0, ho0, hp0, by
            rw [← ht0]; dsimp only [lkDecRc1]; split <;> first | rfl | (split <;> rfl)⟩
        · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hSub0 p o hp

private theorem pl_decChildrenOom_sub {H0 : LkHeapMap} :
    ∀ {cs : List (BitVec 64)} {Hc Hqc : LkHeapMap} {Qc : List (BitVec 64)}
      {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ p o, Hc p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag) →
      (∀ p o, Hqc p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag) →
      LkDecChildrenOomPost LkPersistMap.empty Hc Qc Hqc cs P →
      LkDecChildrenOomPost LkPersistMap.empty Hc Qc Hqc cs (fun H1 Q1 Hq1 =>
        P H1 Q1 Hq1 ∧
        (∀ p o, H1 p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag) ∧
        (∀ p o, Hq1 p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag))
  | [], _, _, _, _, h1, h2, h => ⟨h, h1, h2⟩
  | _ :: _, _, _, _, _, h1, h2, h =>
    lkDecChildOomPost_mono (pl_decChildOom_sub h1 h2 h)
      fun _ _ _ ⟨hp, h1', h2'⟩ => pl_decChildrenOom_sub h1' h2' hp

private theorem pl_worklistDrop_sub {H0 : LkHeapMap} {PostH : LkHeapMap → Prop} :
    ∀ {k : Nat} {cur : BitVec 64} {o_cur : LkHeapObj} {Hc Hqc : LkHeapMap} {Qc : List (BitVec 64)},
      (∀ p o, Hc p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag) →
      (∀ p o, Hqc p = some o → ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag) →
      LkWorklistDropOomSafe LkPersistMap.empty PostH k cur o_cur Hc Qc Hqc →
      LkWorklistDropOomSafe LkPersistMap.empty (fun H_end =>
        PostH H_end ∧ ∀ p o, H_end p = some o →
          ∃ o0, H0 p = some o0 ∧ o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag) k cur o_cur Hc Qc Hqc
  | 0, _, _, _, _, _, h1, h2, h =>
    lkDecChildrenOomPost_mono (pl_decChildrenOom_sub h1 h2 h)
      fun _ _ _ ⟨⟨hq1, hq2, hp⟩, h1', _⟩ => ⟨hq1, hq2, hp, h1'⟩
  | k + 1, _, _, _, _, _, h1, h2, h =>
    lkDecChildrenOomPost_mono (pl_decChildrenOom_sub h1 h2 h)
      fun _ _ _ ⟨hp, h1', h2'⟩ => by
        rcases hp with ⟨hq1, hq2, hp0⟩ | ⟨Q', nxt, onxt, hqeq, hnx, hrec⟩
        · exact Or.inl ⟨hq1, hq2, hp0, h1'⟩
        · refine Or.inr ⟨Q', nxt, onxt, hqeq, hnx, pl_worklistDrop_sub h1' (fun p o hp => ?_) hrec⟩
          by_cases hpn : p = nxt
          · subst hpn; simp [LkHeapMap.erase] at hp
          · rw [lkHeapMap_erase_ne _ hpn] at hp; exact h2' p o hp

private theorem pl_not_reach_of_no_root_no_inEdge {rest : Bag} {H0 Hc : LkHeapMap}
    {addrsC : List (BitVec 64)} {c : BitVec 64}
    (hdom : ∀ q, (∃ o, Hc q = some o) ↔ q ∈ addrsC)
    (hle : LkHeapLeOn (HeapReach H0 (fun r => 0 < rest r)) H0 Hc)
    (hrest0 : rest c = 0) (hir0 : internalRefsAux Hc c addrsC = 0) :
    ¬ HeapReach H0 (fun r => 0 < rest r) c := by
  intro hreach
  cases hreach with
  | root hr => omega
  | @step u v hu hstep =>
    rcases hstep with ⟨tag, objs, sc, ⟨_, _, ⟨ou, hou, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
        ⟨elems, ⟨_, _, ⟨ou, _, hou, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hmem⟩
    · obtain ⟨ou', hou', hp', _, _, _⟩ := hle u ou hu hou
      have hpos := internalRefsAux_pos_of_child ((hdom u).mp ⟨ou', hou'⟩) hou'
        (by rw [hp', hpay]; exact hmem)
      omega
    · cases hp
    · obtain ⟨ou', hou', hp', _, _, _⟩ := hle u ou hu hou
      have hpos := internalRefsAux_pos_of_child ((hdom u).mp ⟨ou', hou'⟩) hou'
        (by rw [hp', hpay]; exact hmem)
      omega
    · cases hp

private theorem pl_decChildOom_preserves {rest : Bag} {H0 Hc Hqc : LkHeapMap}
    {Qc remCh : List (BitVec 64)} {c : BitVec 64} {budget : Nat}
    (hinv : LkDecodeDropInv rest H0 Hc Qc Hqc (c :: remCh) budget) :
    LkDecChildOomPost Hc Hqc LkPersistMap.empty Qc c
      (fun H1 Q1 Hq1 => LkDecodeDropInv rest H0 H1 Q1 Hq1 remCh budget) := by
  rcases hinv with ⟨addrsC, hnd, hqnd, hbud, hdom, hdomQ, hdisj, hwf, hle, hrl, hnoD,
    hremL, hqL, hrc⟩
  unfold LkDecChildOomPost
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip]
    refine ⟨addrsC, hnd, hqnd, hbud, hdom, hdomQ, hdisj, hwf, hle, hrl, hnoD,
      fun x hx => hremL x (List.mem_cons_of_mem c hx), hqL, fun q o ho => ?_⟩
    have hqc : c ≠ q := fun heq => by
      subst heq; have := hwf c o ho
      rcases hskip with rfl | hsc
      · exact this.1 rfl
      · rw [hsc] at this; cases this.2
    have hcnt : countPtr q (c :: remCh) = countPtr q remCh := by simp [countPtr, hqc]
    rw [← hcnt]; exact hrc q o ho
  · rw [ite_eq_right hskip]; simp only [LkPersistMap.empty]
    have hcL := hremL c List.mem_cons_self
    rcases hcL with rfl | hsc | ⟨ec, hHc⟩
    · exact absurd (Or.inl rfl) hskip
    · exact absurd (Or.inr hsc) hskip
    rw [hHc]; dsimp only
    have hc_mem : c ∈ addrsC := (hdom c).mp ⟨ec, hHc⟩
    by_cases hlast : lkRcIsLastRef ec.hdr.rc = true
    · rw [ite_eq_left hlast]
      have hrc_ec := hrc c ec hHc
      have hrc1 : ec.hdr.rc = 1#32 := by
        rcases hrc_ec with hst | ⟨_, _, hlt31⟩
        · rw [hst] at hlast; cases hlast
        · unfold lkRcIsLastRef lkRcLastMt at hlast
          simp only [Bool.or_eq_true, beq_iff_eq] at hlast
          rcases hlast with h1 | hM1
          · exact h1
          · rw [hM1] at hlt31; simp at hlt31
      have ⟨hrest_c, hir_c, hrem_c, hq_c⟩ :
          rest c = 0 ∧ internalRefsAux Hc c addrsC = 0 ∧
          countPtr c remCh = 0 ∧ internalRefsAux Hqc c Qc = 0 := by
        rcases hrc_ec with hst | ⟨heq, _, _⟩
        · rw [hrc1] at hst; cases hst
        · rw [hrc1] at heq; simp only [countPtr, ite_true] at heq
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1] at heq; omega
      have hc_notReach : ¬ HeapReach H0 (fun r => 0 < rest r) c :=
        pl_not_reach_of_no_root_no_inEdge hdom hle hrest_c hir_c
      have hc_notQ : c ∉ Qc := fun hmemQ => by
        obtain ⟨_, hq⟩ := (hdomQ c).mpr hmemQ
        rcases hdisj c with h1 | h2
        · rw [hHc] at h1; cases h1
        · rw [hq] at h2; cases h2
      constructor
      · have hlen_er : (addrsC.erase c).length + 1 = addrsC.length := by
          rw [List.length_erase_of_mem hc_mem]; have := List.length_pos_of_mem hc_mem; omega
        have hqnd' : (Qc ++ [c]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hqnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
            fun x hx y hy heq => by simp at hy; subst hy; subst heq; exact hc_notQ hx⟩
        have hc_not_rem : c ∉ remCh := fun hm => by have := countPtr_pos_of_mem hm; omega
        have hc_not_inH : ∀ q o, Hc q = some o → c ∉ o.pay.children := fun q o hq hm => by
          have := internalRefsAux_pos_of_child ((hdom q).mp ⟨o, hq⟩) hq hm; omega
        have hc_not_inQ : ∀ q o, Hqc q = some o → c ∉ o.pay.children := fun q o hq hm => by
          have := internalRefsAux_pos_of_child ((hdomQ q).mp ⟨o, hq⟩) hq hm; omega
        have hlive_er : ∀ x, x ≠ c → LkDecodeLiveAt Hc x → LkDecodeLiveAt (Hc.erase c) x := by
          intro x hne hx
          rcases hx with rfl | hsc | ⟨ox, hox⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · exact Or.inr (Or.inr ⟨ox, by rw [lkHeapMap_erase_ne _ hne]; exact hox⟩)
        refine ⟨addrsC.erase c, List.Nodup.erase c hnd, hqnd', by simp; omega,
          fun q => by
            by_cases hqc : q = c
            · subst hqc; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                fun h => absurd h (List.Nodup.not_mem_erase hnd)⟩
            · simp only [lkHeapMap_erase_ne _ hqc, List.mem_erase_of_ne hqc]; exact hdom q,
          fun q => by
            by_cases hqc : q = c
            · subst hqc; simp [lkHeapMap_insert_self]
            · simp only [lkHeapMap_insert_ne _ hqc, List.mem_append, List.mem_singleton,
                hqc, or_false]; exact hdomQ q,
          fun q => by
            by_cases hqc : q = c
            · subst hqc; exact Or.inl (lkHeapMap_erase_self _ _)
            · rw [lkHeapMap_erase_ne _ hqc, lkHeapMap_insert_ne _ hqc]; exact hdisj q,
          fun q o hq => by
            by_cases hqc : q = c
            · subst hqc; simp [LkHeapMap.erase] at hq
            · rw [lkHeapMap_erase_ne _ hqc] at hq; exact hwf q o hq,
          hle.trans (lkHeapLeOn_of_free hc_notReach),
          fun r hr => hlive_er r (fun heq => by subst heq; omega) (hrl r hr),
          fun q o hq x hx => by
            by_cases hqc : q = c
            · subst hqc; simp [LkHeapMap.erase] at hq
            · rw [lkHeapMap_erase_ne _ hqc] at hq
              exact hlive_er x (fun heq => hc_not_inH q o hq (heq ▸ hx)) (hnoD q o hq x hx),
          fun x hx => hlive_er x (fun heq => hc_not_rem (heq ▸ hx))
            (hremL x (List.mem_cons_of_mem c hx)),
          fun q o hq x hx => by
            by_cases hqc : q = c
            · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
              exact hlive_er x (fun heq => hc_not_inH c ec hHc (heq ▸ hx)) (hnoD c ec hHc x hx)
            · rw [lkHeapMap_insert_ne _ hqc] at hq
              exact hlive_er x (fun heq => hc_not_inQ q o hq (heq ▸ hx)) (hqL q o hq x hx),
          fun q o hq => ?_⟩
        by_cases hqc : q = c
        · subst hqc; simp [LkHeapMap.erase] at hq
        rw [lkHeapMap_erase_ne _ hqc] at hq
        have hir_er : internalRefsAux (Hc.erase c) q (addrsC.erase c) =
            internalRefsAux Hc q (addrsC.erase c) :=
          internalRefsAux_congr fun r hr => lkHeapMap_erase_ne Hc (ne_of_mem_erase_nodup hnd hr)
        have hspH := internalRefsAux_split_mem (H := Hc) (p := q) hnd hc_mem hHc
        have hspQ : internalRefsAux (Hqc.insert c ec) q (Qc ++ [c]) =
            countPtr q ec.pay.children + internalRefsAux Hqc q Qc := by
          have hmem' : c ∈ Qc ++ [c] := by simp
          rw [internalRefsAux_split_mem hqnd' hmem' (lkHeapMap_insert_self _ _ _)]
          have herEq : (Qc ++ [c]).erase c = Qc := by
            have aux : ∀ L : List (BitVec 64), c ∉ L → (L ++ [c]).erase c = L := by
              intro L; induction L with
              | nil => intro _; simp
              | cons a as ih =>
                intro hnot; simp only [List.mem_cons, not_or] at hnot
                have hbeq : (a == c) = false := beq_false_of_ne (Ne.symm hnot.1)
                simp only [List.cons_append, List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte,
                  ih hnot.2]
            exact aux Qc hc_notQ
          rw [herEq, internalRefsAux_congr fun r hr =>
            lkHeapMap_insert_ne Hqc (p := c) (q := r)
              (fun heq => hc_notQ (by rw [← heq]; exact hr)) ec]
        have hcnt_c : countPtr q (c :: remCh) = countPtr q remCh := by
          simp [countPtr, Ne.symm hqc]
        have hsum : rest q + internalRefsAux (Hc.erase c) q (addrsC.erase c) + countPtr q remCh +
            internalRefsAux (Hqc.insert c ec) q (Qc ++ [c]) =
            rest q + internalRefsAux Hc q addrsC + countPtr q (c :: remCh) +
            internalRefsAux Hqc q Qc := by
          rw [hir_er, hspH, hspQ, hcnt_c]; omega
        rw [hsum]; exact hrc q o hq
      · let ec' : LkHeapObj := { ec with hdr := { ec.hdr with rc := lkRcStuckSt } }
        let H1 : LkHeapMap := Hc.insert c ec'
        have hle1 : Hc ⊆_heap H1 := lkHeapLe_of_rcUpdate hHc
        have hchSame : ∀ q, internalRefsAux H1 q addrsC = internalRefsAux Hc q addrsC := fun q =>
          internalRefsAux_congr_children fun r _ => by
            dsimp only [H1]; by_cases hrc' : r = c
            · subst r; rw [lkHeapMap_insert_self, hHc]; rfl
            · rw [lkHeapMap_insert_ne _ hrc']
        have hlive1 : ∀ x, LkDecodeLiveAt Hc x → LkDecodeLiveAt H1 x := fun x hx => by
          rcases hx with rfl | hsc | ⟨ox, hox⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · obtain ⟨ox', hox', _⟩ := hle1 x ox trivial hox; exact Or.inr (Or.inr ⟨ox', hox'⟩)
        refine ⟨addrsC, hnd, hqnd, hbud,
          fun q => by
            by_cases hqc : q = c
            · subst q; simp [lkHeapMap_insert_self, hc_mem]
            · simp [lkHeapMap_insert_ne _ hqc, hdom q],
          hdomQ,
          fun q => by
            by_cases hqc : q = c
            · subst q; exact Or.inr ((hdisj c).resolve_left (by simp [hHc]))
            · rw [lkHeapMap_insert_ne _ hqc]; exact hdisj q,
          fun q o hq => by
            by_cases hqc : q = c
            · subst q; exact hwf c ec hHc
            · rw [lkHeapMap_insert_ne _ hqc] at hq; exact hwf q o hq,
          hle.trans hle1.to_on,
          fun r hr => hlive1 r (hrl r hr),
          fun q o hq x hx => by
            by_cases hqc : q = c
            · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
              exact hlive1 x (hnoD c ec hHc x hx)
            · rw [lkHeapMap_insert_ne _ hqc] at hq; exact hlive1 x (hnoD q o hq x hx),
          fun x hx => hlive1 x (hremL x (List.mem_cons_of_mem c hx)),
          fun q o hq x hx => hlive1 x (hqL q o hq x hx),
          fun q o hq => ?_⟩
        by_cases hqc : q = c
        · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq; exact Or.inl rfl
        · rw [lkHeapMap_insert_ne _ hqc] at hq
          have hcnt_c : countPtr q (c :: remCh) = countPtr q remCh := by
            simp [countPtr, Ne.symm hqc]
          rw [hchSame q, ← hcnt_c]; exact hrc q o hq
    · rw [ite_eq_right hlast]
      let ec' : LkHeapObj := { ec with hdr := lkDecRc1 ec.hdr }
      have hH1Eq : Hc.decSharedAt c = Hc.insert c ec' := by
        dsimp only [ec', LkHeapMap.decSharedAt]; rw [hHc]
      have hle1 : Hc ⊆_heap Hc.decSharedAt c := lkHeapLe_of_decSharedAt Hc c
      have hchSame : ∀ q,
          internalRefsAux (Hc.decSharedAt c) q addrsC = internalRefsAux Hc q addrsC := fun q =>
        internalRefsAux_congr_children fun r _ => by
          rw [hH1Eq]; by_cases hrc' : r = c
          · subst r; rw [lkHeapMap_insert_self, hHc]; rfl
          · rw [lkHeapMap_insert_ne _ hrc']
      have hlive1 : ∀ x, LkDecodeLiveAt Hc x → LkDecodeLiveAt (Hc.decSharedAt c) x := fun x hx => by
        rcases hx with rfl | hsc | ⟨ox, hox⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · obtain ⟨ox', hox', _⟩ := hle1 x ox trivial hox; exact Or.inr (Or.inr ⟨ox', hox'⟩)
      refine ⟨addrsC, hnd, hqnd, hbud,
        fun q => by
          rw [hH1Eq]; by_cases hqc : q = c
          · subst q; simp [lkHeapMap_insert_self, hc_mem]
          · simp [lkHeapMap_insert_ne _ hqc, hdom q],
        hdomQ,
        fun q => by
          rw [hH1Eq]; by_cases hqc : q = c
          · subst q; exact Or.inr ((hdisj c).resolve_left (by simp [hHc]))
          · rw [lkHeapMap_insert_ne _ hqc]; exact hdisj q,
        fun q o hq => by
          rw [hH1Eq] at hq; by_cases hqc : q = c
          · subst q; exact hwf c ec hHc
          · rw [lkHeapMap_insert_ne _ hqc] at hq; exact hwf q o hq,
        hle.trans hle1.to_on,
        fun r hr => hlive1 r (hrl r hr),
        fun q o hq x hx => by
          rw [hH1Eq] at hq; by_cases hqc : q = c
          · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
            exact hlive1 x (hnoD c ec hHc x hx)
          · rw [lkHeapMap_insert_ne _ hqc] at hq; exact hlive1 x (hnoD q o hq x hx),
        fun x hx => hlive1 x (hremL x (List.mem_cons_of_mem c hx)),
        fun q o hq x hx => hlive1 x (hqL q o hq x hx),
        fun q o hq => ?_⟩
      rw [hchSame q]; rw [hH1Eq] at hq
      by_cases hqc : q = c
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        rcases hrc c ec hHc with hst | ⟨heq, hgt0, hlt31⟩
        · left; dsimp only [ec']
          rw [lkDecRc1_stickyDrop_frozen ec.hdr (by rw [hst]; decide) (by rw [hst]; decide)]
          exact hst
        · right
          have hne1 : ec.hdr.rc ≠ 1#32 := fun h1 => by
            unfold lkRcIsLastRef at hlast; simp [h1] at hlast
          have hgt1 : 1 < ec.hdr.rc.toNat := by
            have : ec.hdr.rc.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h); omega
          have ⟨hstep, _, _⟩ := lkDecRc1_shared_eq ec.hdr hgt1 hlt31
          dsimp only [ec']; rw [hstep]
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ ec.hdr.rc.toNat; omega)]
          simp only [countPtr, ite_true] at heq
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1]; omega
      · rw [lkHeapMap_insert_ne _ hqc] at hq
        have hcnt_c : countPtr q (c :: remCh) = countPtr q remCh := by simp [countPtr, Ne.symm hqc]
        rw [← hcnt_c]; exact hrc q o hq

private theorem pl_decChildrenOom_preserves {rest : Bag} {H0 : LkHeapMap} {budget : Nat} :
    ∀ {cs : List (BitVec 64)} {Hc Hqc : LkHeapMap} {Qc : List (BitVec 64)},
      LkDecodeDropInv rest H0 Hc Qc Hqc cs budget →
      LkDecChildrenOomPost LkPersistMap.empty Hc Qc Hqc cs
        (fun H1 Q1 Hq1 => LkDecodeDropInv rest H0 H1 Q1 Hq1 [] budget)
  | [], _, _, _, hinv => hinv
  | _ :: _, _, _, _, hinv =>
    lkDecChildOomPost_mono (pl_decChildOom_preserves hinv)
      fun _ _ _ h1 => pl_decChildrenOom_preserves h1

private theorem pl_worklistDrop_ok {rest : Bag} {H0 : LkHeapMap} :
    ∀ (k : Nat) (cur : BitVec 64) (o_cur : LkHeapObj) (Hc Hqc : LkHeapMap) (Qc : List (BitVec 64)),
      LkDecodeDropInv rest H0 Hc Qc Hqc o_cur.pay.children k →
      LkWorklistDropOomSafe LkPersistMap.empty (LkDecodeDropPost rest H0) k cur o_cur Hc Qc Hqc
  | 0, _, o_cur, Hc, Hqc, Qc, hinv => by
    unfold LkWorklistDropOomSafe
    refine lkDecChildrenOomPost_mono (pl_decChildrenOom_preserves hinv) fun H1 Q1 Hq1 h1 => ?_
    rcases h1 with ⟨addrs1, hnd1, hqnd1, hbud1, hdom1, hdomQ1, _, _, hle1, hrl1, hnoD1, _, _, hrc1⟩
    have hqNil : Q1 = [] := List.length_eq_zero_iff.mp (by omega); subst hqNil
    have hqEmp : Hq1 = LkHeapMap.empty := by
      funext q; cases hq : Hq1 q with
      | none => rfl
      | some o => exact False.elim (by simpa using (hdomQ1 q).mp ⟨o, hq⟩)
    subst hqEmp
    refine ⟨rfl, rfl, hle1, hrl1, hnoD1, fun addrs' hnd' hdom' q o ho => ?_⟩
    have hperm := internalRefsAux_perm (H := H1) (p := q) hnd' hnd1
      (fun x => (hdom' x).symm.trans (hdom1 x))
    rw [hperm]; simpa [countPtr, internalRefsAux] using hrc1 q o ho
  | k + 1, _, o_cur, Hc, Hqc, Qc, hinv => by
    unfold LkWorklistDropOomSafe
    refine lkDecChildrenOomPost_mono (pl_decChildrenOom_preserves hinv) fun H1 Q1 Hq1 h1 => ?_
    rcases h1 with ⟨addrs1, hnd1, hqnd1, hbud1, hdom1, hdomQ1, hdisj1, hwf1,
      hle1, hrl1, hnoD1, _, hqL1, hrc1⟩
    cases hrev : Q1.reverse with
    | nil =>
      have hqNil : Q1 = [] := List.reverse_eq_nil_iff.mp hrev; subst hqNil
      have hqEmp : Hq1 = LkHeapMap.empty := by
        funext q; cases hq : Hq1 q with
        | none => rfl
        | some o => exact False.elim (by simpa using (hdomQ1 q).mp ⟨o, hq⟩)
      subst hqEmp
      left; refine ⟨rfl, rfl, hle1, hrl1, hnoD1, fun addrs' hnd' hdom' q o ho => ?_⟩
      have hperm := internalRefsAux_perm (H := H1) (p := q) hnd' hnd1
        (fun x => (hdom' x).symm.trans (hdom1 x))
      rw [hperm]; simpa [countPtr, internalRefsAux] using hrc1 q o ho
    | cons nxt revTail =>
      have hqEq : Q1 = revTail.reverse ++ [nxt] := by
        have h0 := congrArg List.reverse hrev
        simp only [List.reverse_reverse, List.reverse_cons] at h0; exact h0
      subst hqEq
      have hnxt_mem : nxt ∈ revTail.reverse ++ [nxt] := by simp
      obtain ⟨o_nxt, hHq1_nxt⟩ := (hdomQ1 nxt).mpr hnxt_mem
      have hqnd' : revTail.reverse.Nodup ∧ nxt ∉ revTail.reverse := by
        rw [List.nodup_append] at hqnd1
        exact ⟨hqnd1.1, fun hm => hqnd1.2.2 nxt hm nxt List.mem_cons_self rfl⟩
      right; refine ⟨revTail.reverse, nxt, o_nxt, rfl, hHq1_nxt, ?_⟩
      refine pl_worklistDrop_ok k nxt o_nxt H1 (Hq1.erase nxt) revTail.reverse
        ⟨addrs1, hnd1, hqnd'.1, by simp at hbud1 ⊢; omega, hdom1,
         fun q => by
           by_cases hqn : q = nxt
           · subst hqn
             exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h, fun h => absurd h hqnd'.2⟩
           · have h0 := hdomQ1 q
             simp only [lkHeapMap_erase_ne _ hqn, List.mem_append, List.mem_singleton, hqn,
               or_false] at h0 ⊢; exact h0,
         fun q => by
           by_cases hqn : q = nxt
           · subst hqn; exact Or.inr (lkHeapMap_erase_self _ _)
           · rw [lkHeapMap_erase_ne _ hqn]; exact hdisj1 q,
         hwf1, hle1, hrl1, hnoD1,
         fun c hc => hqL1 nxt o_nxt hHq1_nxt c hc,
         fun q o hq c hc => by
           by_cases hqn : q = nxt
           · subst hqn; simp [LkHeapMap.erase] at hq
           · rw [lkHeapMap_erase_ne _ hqn] at hq; exact hqL1 q o hq c hc,
         fun q o hq => ?_⟩
      have hspQ : internalRefsAux Hq1 q (revTail.reverse ++ [nxt]) =
          countPtr q o_nxt.pay.children + internalRefsAux (Hq1.erase nxt) q revTail.reverse := by
        rw [internalRefsAux_split_mem hqnd1 hnxt_mem hHq1_nxt]
        have herEq : (revTail.reverse ++ [nxt]).erase nxt = revTail.reverse := by
          have aux : ∀ L : List (BitVec 64), nxt ∉ L → (L ++ [nxt]).erase nxt = L := by
            intro L; induction L with
            | nil => intro _; simp
            | cons a as ih =>
              intro hnot; simp only [List.mem_cons, not_or] at hnot
              have hbeq : (a == nxt) = false := beq_false_of_ne (Ne.symm hnot.1)
              simp only [List.cons_append, List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte,
                ih hnot.2]
          exact aux revTail.reverse hqnd'.2
        rw [herEq, internalRefsAux_congr fun r hr =>
          (lkHeapMap_erase_ne Hq1 (p := nxt) (q := r)
            (fun heq => hqnd'.2 (by rw [← heq]; exact hr))).symm]
      have hsum : rest q + internalRefsAux H1 q addrs1 + countPtr q o_nxt.pay.children +
          internalRefsAux (Hq1.erase nxt) q revTail.reverse =
          rest q + internalRefsAux H1 q addrs1 + countPtr q [] +
          internalRefsAux Hq1 q (revTail.reverse ++ [nxt]) := by
        rw [hspQ]; simp only [countPtr]; omega
      rw [hsum]; exact hrc1 q o hq

private theorem pl_sub_preserves_v2NoMd {H H' : LkHeapMap}
    (hmpzW : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (h10 : ∀ p o, H p = some o → o.hdr.tag.toNat ≠ 10)
    (hSub : ∀ p o', H' p = some o' →
      ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧ o'.hdr.tag = o0.hdr.tag) :
    LkHeapMpzWf H' ∧ LkHeapMpzBoundWf H' ∧ (∀ p o', H' p = some o' → o'.hdr.tag.toNat ≠ 10) :=
  ⟨fun p o' a s d ls lc hp' hpy' =>
     let ⟨o0, ho0, heqP, _⟩ := hSub p o' hp'; hmpzW p o0 a s d ls lc ho0 (heqP.symm.trans hpy'),
   fun p o' a s d ls lc hp' hpy' =>
     let ⟨o0, ho0, heqP, _⟩ := hSub p o' hp'; hmpzB p o0 a s d ls lc ho0 (heqP.symm.trans hpy'),
   fun p o' hp' =>
     let ⟨o0, ho0, _, heqT⟩ := hSub p o' hp'; heqT ▸ h10 p o0 ho0⟩

private theorem pl_freeArr_sub :
    List.Sublist ([c0_mheap_free, lk_dec] ++ [lk_sf_free_obj_array]) lkSfRtCoreEnv_fns := by
  have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns := by
    have h := List.filter_sublist (p := fun f : Fn => f.name == "c0_mheap_free")
      (l := c0MultiHeapMod.fns)
    have heq : c0MultiHeapMod.fns.filter (fun f => f.name == "c0_mheap_free") = [c0_mheap_free] :=
      by t_kernel_rfl
    rwa [heq] at h
  have hO : List.Sublist [lk_dec] lkObj_fns := by
    have h := List.filter_sublist (p := fun f : Fn => f.name == "lk_dec") (l := lkObj_fns)
    have heq : lkObj_fns.filter (fun f => f.name == "lk_dec") = [lk_dec] := by t_kernel_rfl
    rwa [heq] at h
  have hCore : List.Sublist [c0_mheap_free, lk_dec] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      FullWpL1Check.lkCore_sub_of_parts hM hO (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hD : List.Sublist [lk_sf_free_obj_array] lkSfDecodeLayer1_fns := by
    have h := List.filter_sublist (p := fun f : Fn => f.name == "lk_sf_free_obj_array")
      (l := lkSfDecodeLayer1_fns)
    have heq : lkSfDecodeLayer1_fns.filter (fun f => f.name == "lk_sf_free_obj_array") =
        [lk_sf_free_obj_array] := by t_kernel_rfl
    rwa [heq] at h
  have hLeft : List.Sublist [c0_mheap_free, lk_dec]
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++ Env.WhnfCore.lkWhnfCore_fns ++
       Env.C0pp1Prelude.lkC0pp1Util_fns ++ Runtime.RbMap.lkRbMap_fns ++ lkSfBufferCore_fns ++
       Core.ExprMap.lkExprMap_fns ++ TypeChecker.LocalCtx.lkLocalCtx_fns ++ Env.Quot.lkQuot_fns ++
       lkWpHookMod.fns) := by
    refine hCore.trans ?_
    iterate 12 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    exact List.Sublist.refl _
  exact hLeft.append hD

private theorem pl_freeMv_sub :
    List.Sublist ([c0_mheap_free, lk_dec] ++ [lk_sf_free_mode_v_spec]) lkSfRtCoreEnv_fns := by
  have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns := by
    have h := List.filter_sublist (p := fun f : Fn => f.name == "c0_mheap_free")
      (l := c0MultiHeapMod.fns)
    have heq : c0MultiHeapMod.fns.filter (fun f => f.name == "c0_mheap_free") = [c0_mheap_free] :=
      by t_kernel_rfl
    rwa [heq] at h
  have hO : List.Sublist [lk_dec] lkObj_fns := by
    have h := List.filter_sublist (p := fun f : Fn => f.name == "lk_dec") (l := lkObj_fns)
    have heq : lkObj_fns.filter (fun f => f.name == "lk_dec") = [lk_dec] := by t_kernel_rfl
    rwa [heq] at h
  have hCore : List.Sublist [c0_mheap_free, lk_dec] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      FullWpL1Check.lkCore_sub_of_parts hM hO (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hD : List.Sublist [lk_sf_free_mode_v_spec] lkSfDecodeLayer1_fns := by
    have h := List.filter_sublist (p := fun f : Fn => f.name == "lk_sf_free_mode_v_spec")
      (l := lkSfDecodeLayer1_fns)
    have heq : lkSfDecodeLayer1_fns.filter (fun f => f.name == "lk_sf_free_mode_v_spec") =
        [lk_sf_free_mode_v_spec] := by t_kernel_rfl
    rwa [heq] at h
  have hLeft : List.Sublist [c0_mheap_free, lk_dec]
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++ Env.WhnfCore.lkWhnfCore_fns ++
       Env.C0pp1Prelude.lkC0pp1Util_fns ++ Runtime.RbMap.lkRbMap_fns ++ lkSfBufferCore_fns ++
       Core.ExprMap.lkExprMap_fns ++ TypeChecker.LocalCtx.lkLocalCtx_fns ++ Env.Quot.lkQuot_fns ++
       lkWpHookMod.fns) := by
    refine hCore.trans ?_
    iterate 12 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    exact List.Sublist.refl _
  exact hLeft.append hD

public section

/-- `c0_mheap_free` lifted to `lkDecodeModelV2NoMd` in `sfCanonΓL1 lkSfRtLiveMod ro`. -/
theorem sfCanonΓL1_has_mheap_free_v2NoMd (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "c0_mheap_free" (mheapFreeObjSpec lkDecodeModelV2NoMd) := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q X ⟨st, roots, sz, cap, R, hlive, hm, hk⟩
  dsimp only [lkDecodeModelV2NoMd] at hm
  obtain ⟨m1, m2, hu, hd, ⟨hi, hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp (by fperm hm :
    (lkV2NoMdInv rt st roots ⋆ (region p sz ⋆ lkDecodeRawSlack p sz cap ⋆ R)) m)
  refine FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd (rt, p, ()) m Q X ?_
  refine lkDecodeInv_mheap_free_eqH hlive (by
    dsimp only [lkDecodeModel]; have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hi, hR⟩; fperm h0)
    fun st' m' hEqH hp hm' => ?_
  refine hk st' m' hp ?_
  dsimp only [lkDecodeModelV2NoMd]
  exact sep_mono (fun _ hi' => ⟨hi', hEqH ▸ hmpzW, hEqH ▸ hmpzB, hEqH ▸ h10⟩) hm'

/-- `lk_dec` lifted to `lkDecodeModelV2NoMd` in `sfCanonΓL1 lkSfRtLiveMod ro` (preserving
`LkHeapMpzWf`, `LkHeapMpzBoundWf`, and `tag ≠ 10` across arbitrary OOM-safe worklist drops!). -/
theorem sfCanonΓL1_has_dec_v2NoMd (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" (lkDecObjSpec lkDecodeModelV2NoMd) := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, R, hm, hk⟩
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hrl, hndH, hrc, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hndH hrc hwmem hmpzW hmpzB h10
  have hDrop : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_drop_children" lkDropChildrenDisjSpec := by
    have hndLen : lkDecodeBridgeExtraFns.length = 141 := by t_kernel_rfl
    have hspLen : lkDecodeBridgeExtraSpecs.length = 141 := by t_kernel_rfl
    have hfEq : lkDecodeBridgeExtraFns[7]'(hndLen.symm ▸ by decide) = lk_drop_children := rfl
    have hsEq : lkDecodeBridgeExtraSpecs[7]'(hspLen.symm ▸ by decide) =
        ⟨"lk_drop_children", [i64, i64], [i64], lkDropChildrenDisjSpec, false⟩ := rfl
    intro xs mx Qx Xx hsx
    exact sfCanonΓL1_embeds_decodeBridge ro hnd lk_drop_children
      (List.mem_append_right _ (hfEq ▸ List.getElem_mem (hndLen.symm ▸ by decide)))
      (by t_kernel_rfl) xs mx Qx Xx Xx
      (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
        (List.mem_append_right _ (hsEq ▸ List.getElem_mem (hspLen.symm ▸ (by decide : 7 < 141))))
        rfl xs mx Qx Xx hsx)
  have hDecDisj : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecDisjSpec := by
    have hO : List.Sublist [lk_drop_children, lk_dec] lkObj_fns := by
      have h := List.filter_sublist
        (p := fun f : Fn => f.name == "lk_drop_children" || f.name == "lk_dec") (l := lkObj_fns)
      have heq : lkObj_fns.filter (fun f => f.name == "lk_drop_children" || f.name == "lk_dec") =
          [lk_drop_children, lk_dec] := by t_kernel_rfl
      rwa [heq] at h
    have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns := by
      have h := List.filter_sublist (p := fun f : Fn => f.name == "c0_mheap_free")
        (l := c0MultiHeapMod.fns)
      have heq : c0MultiHeapMod.fns.filter (fun f => f.name == "c0_mheap_free") =
          [c0_mheap_free] := by t_kernel_rfl
      rwa [heq] at h
    have hCore : List.Sublist ([c0_mheap_free,
      lk_drop_children] ++ [lk_dec]) lkCoreFullMod.fns := by
      simpa only [List.nil_append, List.append_nil, List.cons_append] using
        FullWpL1Check.lkCore_sub_of_parts hM hO (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_drop_children]) (f := lk_dec)
      (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_dec_wf (by t_kernel_rfl)
      (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs mx Qx hsx => lk_dec_disj_wp _ hDrop (FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd)
        xs mx Qx _ hsx)
  apply hDecDisj (rt, o, ()) m Q X
  refine ⟨H, raw, R, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, hwmem⟩, hR⟩, ?_⟩
  rcases hrl o (bagAdd_pos_left (bagSingle_pos o)) with rfl | hsc | ⟨eo, hHo⟩
  · left; refine ⟨Or.inl rfl, fun m' hm' => ?_⟩
    have hEq : H.decSharedAt 0#64 = H := by
      unfold LkHeapMap.decSharedAt; cases h0 : H 0#64 with
      | none => rfl
      | some o0 => exact absurd rfl (w.objWf 0#64 o0 (Or.inl h0)).1
    rw [hEq] at hm'
    obtain ⟨m1', m2', hu', hd', ⟨w', hw'⟩, hR'⟩ := sep_iff.mp hm'
    refine hk 0#32 (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
    rw [bagAdd_empty_left]
    exact sep_iff.mpr ⟨m1', m2', hu', hd', ⟨⟨w', fun q hq => hrl q (bagAdd_pos_right hq), hndH,
      fun q obj hq => by
        have hperm := internalRefsAux_perm (H := H) (p := q) w'.nd w.nd
          (fun x => (w'.domH x).symm.trans (w.domH x))
        have hq0 : q ≠ 0#64 := (w.objWf q obj (Or.inl hq)).1
        have hb : bagAdd (bagSingle 0#64) rest q = rest q := by simp [bagAdd, bagSingle, hq0]
        rw [hperm, ← hb]; exact hrc q obj hq, hw'⟩, hmpzW, hmpzB, h10⟩, hR'⟩
  · left; refine ⟨Or.inr (Or.inl hsc), fun m' hm' => ?_⟩
    have hEq : H.decSharedAt o = H := by
      unfold LkHeapMap.decSharedAt; cases h0 : H o with
      | none => rfl
      | some o0 => have h1 := (w.objWf o o0 (Or.inl h0)).2.1; rw [hsc] at h1; cases h1
    rw [hEq] at hm'
    obtain ⟨m1', m2', hu', hd', ⟨w', hw'⟩, hR'⟩ := sep_iff.mp hm'
    refine hk 0#32 (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
    rw [bagAdd_empty_left]
    exact sep_iff.mpr ⟨m1', m2', hu', hd', ⟨⟨w', fun q hq => hrl q (bagAdd_pos_right hq), hndH,
      fun q obj hq => by
        have hperm := internalRefsAux_perm (H := H) (p := q) w'.nd w.nd
          (fun x => (w'.domH x).symm.trans (w.domH x))
        have hqo : q ≠ o := fun heq => by
          subst heq; have h1 := (w.objWf q obj (Or.inl hq)).2.1; rw [hsc] at h1; cases h1
        have hb : bagAdd (bagSingle o) rest q = rest q := by simp [bagAdd, bagSingle, hqo]
        rw [hperm, ← hb]; exact hrc q obj hq, hw'⟩, hmpzW, hmpzB, h10⟩, hR'⟩
  · by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
    · right
      have hSubDel : ∀ p ob, (H.erase o) p = some ob →
          ∃ o0, H p = some o0 ∧ ob.pay = o0.pay ∧ ob.hdr.tag = o0.hdr.tag := fun p ob hp => by
        by_cases hpo : p = o
        · subst hpo; simp [LkHeapMap.erase] at hp
        · rw [lkHeapMap_erase_ne _ hpo] at hp; exact ⟨ob, hp, rfl, rfl⟩
      have hrc_eo := hrc o eo hHo
      have hrc1 : eo.hdr.rc = 1#32 := by
        rcases hrc_eo with hst | ⟨_, _, hlt31⟩
        · rw [hst] at hlr; cases hlr
        · unfold lkRcIsLastRef lkRcLastMt at hlr
          simp only [Bool.or_eq_true, beq_iff_eq] at hlr
          rcases hlr with h1 | hM1
          · exact h1
          · rw [hM1] at hlt31; simp at hlt31
      have ⟨hrest_o, hir_o⟩ : rest o = 0 ∧ internalRefsAux H o w.addrs = 0 := by
        rcases hrc_eo with hst | ⟨heq, _, _⟩
        · rw [hrc1] at hst; cases hst
        · rw [hrc1] at heq; simp only [bagAdd, bagSingle, ite_true] at heq
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1] at heq; omega
      have ho_mem : o ∈ w.addrs := (w.domH o).mp ⟨eo, hHo⟩
      have ho_notReach : ¬ HeapReach H (fun r => 0 < rest r) o :=
        pl_not_reach_of_no_root_no_inEdge w.domH (LkHeapLeOn.refl _ H) hrest_o hir_o
      have ho_not_inH : ∀ q obj, H q = some obj → o ∉ obj.pay.children := fun q obj hq hm => by
        have := internalRefsAux_pos_of_child ((w.domH q).mp ⟨obj, hq⟩) hq hm; omega
      have hlive_er : ∀ x, x ≠ o → LkDecodeLiveAt H x → LkDecodeLiveAt (H.erase o) x := by
        intro x hne hx; rcases hx with rfl | hsc | ⟨ox, hox⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr ⟨ox, by rw [lkHeapMap_erase_ne _ hne]; exact hox⟩)
      have hDrop0 : LkDecodeDropInv rest H (H.erase o) [] LkHeapMap.empty eo.pay.children
          (w.addrs.erase o).length := by
        refine ⟨w.addrs.erase o, List.Nodup.erase o w.nd, List.nodup_nil, by simp,
          fun q => by
            by_cases hqo : q = o
            · subst hqo; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                fun h => absurd h (List.Nodup.not_mem_erase w.nd)⟩
            · simp only [lkHeapMap_erase_ne _ hqo, List.mem_erase_of_ne hqo]; exact w.domH q,
          fun _ => by simp [LkHeapMap.empty], fun _ => Or.inr rfl,
          fun q obj hq => by
            by_cases hqo : q = o
            · subst hqo; simp [LkHeapMap.erase] at hq
            · rw [lkHeapMap_erase_ne _ hqo] at hq
              have hw := w.objWf q obj (Or.inl hq); exact ⟨hw.1, hw.2.1⟩,
          lkHeapLeOn_of_free ho_notReach,
          fun r hr => hlive_er r (fun heq => by subst heq; omega) (hrl r (bagAdd_pos_right hr)),
          fun q obj hq c hc => by
            by_cases hqo : q = o
            · subst hqo; simp [LkHeapMap.erase] at hq
            · rw [lkHeapMap_erase_ne _ hqo] at hq
              exact hlive_er c (fun heq => ho_not_inH q obj hq (heq ▸ hc)) (hndH q obj hq c hc),
          fun c hc => hlive_er c (fun heq => ho_not_inH o eo hHo (heq ▸ hc)) (hndH o eo hHo c hc),
          fun _ _ h => by simp [LkHeapMap.empty] at h,
          fun q obj hq => ?_⟩
        by_cases hqo : q = o
        · subst hqo; simp [LkHeapMap.erase] at hq
        rw [lkHeapMap_erase_ne _ hqo] at hq
        have hir_er : internalRefsAux (H.erase o) q (w.addrs.erase o) =
            internalRefsAux H q (w.addrs.erase o) :=
          internalRefsAux_congr fun r hr => lkHeapMap_erase_ne H (ne_of_mem_erase_nodup w.nd hr)
        have hsp := internalRefsAux_split_mem (H := H) (p := q) w.nd ho_mem hHo
        have hsum : rest q + internalRefsAux (H.erase o) q (w.addrs.erase o) +
            countPtr q eo.pay.children + internalRefsAux LkHeapMap.empty q [] =
            bagAdd (bagSingle o) rest q + internalRefsAux H q w.addrs := by
          rw [hir_er, hsp]; simp only [internalRefsAux, bagAdd, bagSingle, ite_eq_right hqo,
            Nat.zero_add, Nat.add_zero]; omega
        rw [hsum]; exact hrc q obj hq
      have hW0 : LkWorklistDropOomSafe LkPersistMap.empty (LkDecodeDropPost rest H)
          (w.addrs.erase o).length o eo (H.erase o) [] LkHeapMap.empty :=
        pl_worklistDrop_ok _ o eo (H.erase o) LkHeapMap.empty [] hDrop0
      refine ⟨eo, (w.addrs.erase o).length, fun H' =>
        LkDecodeDropPost rest H H' ∧ ∀ p ob, H' p = some ob →
          ∃ o0, H p = some o0 ∧ ob.pay = o0.pay ∧ ob.hdr.tag = o0.hdr.tag,
        hHo, hlr, pl_worklistDrop_sub hSubDel (fun _ _ h => by simp [LkHeapMap.empty] at h) hW0,
        fun H' m' ⟨⟨hle', hrl', hnd', hrc'⟩, hSub'⟩ hm' => ?_⟩
      obtain ⟨m1', m2', hu', hd', ⟨w', hw'⟩, hR'⟩ := sep_iff.mp hm'
      obtain ⟨hmpzW', hmpzB', h10'⟩ := pl_sub_preserves_v2NoMd hmpzW hmpzB h10 hSub'
      refine hk 1#32 (H', raw) bagEmpty m'
        ⟨fun q v hq hv => lkDecodeDenNz_mono_on hle' (heapClosed_reach H _)
           (TwoZoneReach.root hq) hv, fun _ _ _ h => h⟩ ?_
      rw [bagAdd_empty_left]
      exact sep_iff.mpr ⟨m1', m2', hu', hd',
        ⟨⟨w', hrl', hnd', hrc' w'.addrs w'.nd w'.domH, hw'⟩, hmpzW', hmpzB', h10'⟩, hR'⟩
    · left
      refine ⟨Or.inr (Or.inr ⟨eo, hHo, by cases h : lkRcIsLastRef eo.hdr.rc <;> simp_all⟩),
        fun m' hm' => ?_⟩
      obtain ⟨m1', m2', hu', hd', ⟨w', hw'⟩, hR'⟩ := sep_iff.mp hm'
      have hH'Eq : H.decSharedAt o = H.insert o { eo with hdr := lkDecRc1 eo.hdr } := by
        dsimp only [LkHeapMap.decSharedAt]; rw [hHo]
      have hSub' : ∀ p ob, (H.decSharedAt o) p = some ob →
          ∃ o0, H p = some o0 ∧ ob.pay = o0.pay ∧ ob.hdr.tag = o0.hdr.tag := fun p ob hp => by
        rw [hH'Eq] at hp
        by_cases hpo : p = o
        · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
          subst hp; exact ⟨eo, hHo, rfl, by
            dsimp only [lkDecRc1]; split <;> first | rfl | (split <;> rfl)⟩
        · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact ⟨ob, hp, rfl, rfl⟩
      have hle' : H ⊆_heap H.decSharedAt o := lkHeapLe_of_decSharedAt H o
      obtain ⟨hmpzW', hmpzB', h10'⟩ := pl_sub_preserves_v2NoMd hmpzW hmpzB h10 hSub'
      have hlive' : ∀ x, LkDecodeLiveAt H x → LkDecodeLiveAt (H.decSharedAt o) x := fun x hx => by
        rcases hx with rfl | hsc | ⟨ox, hox⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · obtain ⟨ox', hox', _⟩ := hle' x ox trivial hox; exact Or.inr (Or.inr ⟨ox', hox'⟩)
      have hchSame : ∀ q, internalRefsAux (H.decSharedAt o) q w'.addrs =
          internalRefsAux H q w.addrs := fun q => by
        have hdomEq : ∀ x, x ∈ w'.addrs ↔ x ∈ w.addrs := fun x => by
          rw [← w'.domH x, ← w.domH x, hH'Eq]
          by_cases hxo : x = o
          · subst x; simp [lkHeapMap_insert_self, hHo]
          · simp [lkHeapMap_insert_ne _ hxo]
        rw [internalRefsAux_perm (H := H.decSharedAt o) (p := q) w'.nd w.nd hdomEq]
        exact internalRefsAux_congr_children fun r _ => by
          rw [hH'Eq]; by_cases hro : r = o
          · subst r; rw [lkHeapMap_insert_self, hHo]; rfl
          · rw [lkHeapMap_insert_ne _ hro]
      have hrc' : LkDecodeRcCons (H.decSharedAt o) w'.addrs rest := by
        intro q obj hq; rw [hchSame q]; rw [hH'Eq] at hq
        by_cases hqo : q = o
        · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
          rcases hrc o eo hHo with hst | ⟨heq, hgt0, hlt31⟩
          · left; rw [lkDecRc1_stickyDrop_frozen eo.hdr (by rw [hst]; decide)
              (by rw [hst]; decide)]
            exact hst
          · right
            have hne1 : eo.hdr.rc ≠ 1#32 := fun h1 => hlr (by unfold lkRcIsLastRef; simp [h1])
            have hgt1 : 1 < eo.hdr.rc.toNat := by
              have : eo.hdr.rc.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h); omega
            have ⟨hstep, _, _⟩ := lkDecRc1_shared_eq eo.hdr hgt1 hlt31
            rw [hstep, BitVec.toNat_sub_of_le
              (by rw [BitVec.le_def]; change 1 ≤ eo.hdr.rc.toNat; omega)]
            simp only [bagAdd, bagSingle, ite_true] at heq
            have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1]; omega
        · rw [lkHeapMap_insert_ne _ hqo] at hq
          have hb : bagAdd (bagSingle o) rest q = rest q := by simp [bagAdd, bagSingle, hqo]
          rw [← hb]; exact hrc q obj hq
      refine hk 0#32 (H.decSharedAt o, raw) bagEmpty m'
        ⟨fun q v _ hv => lkDecodeDenNz_mono hle' hv, fun _ _ _ h => h⟩ ?_
      rw [bagAdd_empty_left]
      exact sep_iff.mpr ⟨m1', m2', hu', hd', ⟨⟨w',
        fun r hr => hlive' r (hrl r (bagAdd_pos_right hr)),
        fun q obj hq c hc => by
          dsimp only at hq ⊢; rw [hH'Eq] at hq; by_cases hqo : q = o
          · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
            exact hlive' c (hndH o eo hHo c hc)
          · rw [lkHeapMap_insert_ne _ hqo] at hq; exact hlive' c (hndH q obj hq c hc),
        hrc', hw'⟩, hmpzW', hmpzB', h10'⟩, hR'⟩

/-- **Leaf 5 (`lk_sf_free_obj_array` on `lkDecodeModelV2NoMd`):**
instantiates `lk_sf_free_obj_array_univ_wp` directly at `lkDecodeModelV2NoMd` in
`sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_has_free_obj_array_v2NoMd (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_free_obj_array"
      (univFreeObjArraySpec lkDecodeModelV2NoMd) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_dec]) (f := lk_sf_free_obj_array)
    pl_freeArr_sub (by t_kernel_rfl) lk_sf_free_obj_array_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_sf_free_obj_array_univ_wp lkDecodeModelV2NoMd _
        (sfCanonΓL1_has_dec_v2NoMd ro hnd) (sfCanonΓL1_has_mheap_free_v2NoMd ro hnd) xs m Q _ hs)

/-- **Leaf 6 (`lk_sf_free_mode_v_spec` on `lkDecodeModelV2NoMd`):**
instantiates `lk_sf_free_mode_v_spec_univ_wp` directly at `lkDecodeModelV2NoMd` in
`sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_has_free_mode_v_spec_v2NoMd (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_free_mode_v_spec"
      (univFreeModeVSpecSpec lkDecodeModelV2NoMd) :=
  sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_dec]) (f := lk_sf_free_mode_v_spec)
    pl_freeMv_sub (by t_kernel_rfl) lk_sf_free_mode_v_spec_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_sf_free_mode_v_spec_univ_wp lkDecodeModelV2NoMd _
        (sfCanonΓL1_has_dec_v2NoMd ro hnd) (sfCanonΓL1_has_mheap_free_v2NoMd ro hnd) xs m Q _ hs)

/-! ## 3. Leaves 5 & 6 (`lk_sf_free_obj_array`, `lk_sf_free_mode_v_spec`) on Post-Decode
`LkTwoZoneExtInv + v2HeapInv + LkMpzAllocClosedOn` -/

/-- Post-decode `LkTwoZoneExtInv + v2HeapInv` contract for `lk_sf_free_obj_array(rt, arr, len)`:
works for BOTH empty (`arr = 0#64, xs = []`) and non-empty (`xs.length = len`) arrays,
erasing `arr` from `ext` (when non-null) and preserving `LkHeapLeOn (HeapReach H (rcSupp rest))
H H'`, `v2HeapInv H' rest`, and (via `lkMpzAllocClosedOn_mono`) `LkMpzAllocClosedOn`,
`v2AlignEnvInv`, and `v2AlignTcInv`! -/
@[expose] def v2FreeObjArraySpec : Spec [i64, i64, i64] [] :=
  fun (rt, arr, len, ()) m Q _ =>
    rt ≠ 0#64 ∧ len.toNat * 8 < 2 ^ 64 ∧
    ∃ (H : LkHeapMap) (ext : AllocMap) (xs : List (BitVec 64)) (tok : Option Nat) (rest : Bag)
      (F : Mem 64 → Prop),
      xs.length = len.toNat ∧
      v2HeapInv H (bagAdd (bagOfNzList xs) rest) ∧
      LkExtFramed (if xs.length = 0 then ext else AllocMap.erase ext arr) F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       optRawArray64 lkDecodeModel (H, ext) arr xs tok ⋆ F) m ∧
      ∀ (H' : LkHeapMap) (m' : Mem 64),
        let ext' := if xs.length = 0 then ext else AllocMap.erase ext arr
        LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
        (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
        v2HeapInv H' rest →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ F) m' →
        Q () m'

theorem v2FreeObjArraySpec_mono : SpecMono v2FreeObjArraySpec := by
  rintro ⟨rt, arr, len, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hrt, hfit, H, ext, xs, tok, rest, F, hlen, hInv, hFr,
    hm, hQ⟩ hi
  exact ⟨hrt, hfit, H, ext, xs, tok, rest, F, hlen, hInv, hFr, hm,
    fun H' m' hle hsub hInv' hm' => hi _ _ (hQ H' m' hle hsub hInv' hm')⟩

end

private theorem pl_freeObjArrayLoop_v2 {rt arr : BitVec 64} {full : List (BitVec 64)}
    {ext : AllocMap} (hfit : full.length * 8 < 2 ^ 64) :
    ∀ (idx : Nat) (xs : List (BitVec 64)) (H : LkHeapMap) (rest : Bag) (F : Mem 64 → Prop)
      (m : Mem 64) (K : Mem 64 → Prop),
      xs = full.drop idx → idx ≤ full.length →
      v2HeapInv H (bagAdd (bagOfNzList xs) rest) →
      LkExtFramed ext (array64 arr full ⋆ F) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 arr full ⋆ F) m →
      (∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
        (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
        v2HeapInv H' rest →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ array64 arr full ⋆ F) m' → K m') →
      lkSfFreeObjArrayLoopSpec lkDecExtCoreSpec rt arr idx xs m K
  | _, [], H, rest, F, m, K, _, _, hInv, _, hm, hk => by
    dsimp only [bagOfNzList] at hInv; rw [bagAdd_empty_left] at hInv
    exact hk H m (LkHeapLeOn.refl _ H) (fun _ o h => ⟨o, h, rfl⟩) hInv hm
  | idx, x :: xs, H, rest, F, m, K, hdrop, hle, hInv, hFr, hm, hk => by
    have hlt : idx < full.length := by
      cases Nat.lt_or_ge idx full.length with
      | inl h => exact h
      | inr hge => rw [List.drop_eq_nil_of_le hge] at hdrop; cases hdrop
    have hcons := List.drop_eq_getElem_cons hlt; rw [hcons] at hdrop
    have hxEq : x = full[idx]'hlt := (List.cons.inj hdrop).1
    have hxsEq : xs = full.drop (idx + 1) := (List.cons.inj hdrop).2
    have hcell := univ_array64_cell_at hlt (by omega) (m := m)
      (R := LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) (by fperm hm)
    rw [← hxEq] at hcell
    refine ⟨⟨_, hcell⟩, ?_⟩
    by_cases hx0 : x = 0#64
    · rw [ite_eq_left hx0]
      dsimp only [bagOfNzList] at hInv; rw [ite_eq_left hx0] at hInv
      exact pl_freeObjArrayLoop_v2 hfit (idx + 1) xs H rest F m K hxsEq (by omega) hInv hFr hm hk
    · rw [ite_eq_right hx0]
      dsimp only [bagOfNzList] at hInv; rw [ite_eq_right hx0] at hInv
      have hEqB : bagAdd (bagAdd (bagSingle x) (bagOfNzList xs)) rest =
          rcAdd1 (bagAdd (bagOfNzList xs) rest) x := by
        funext q; unfold bagAdd bagSingle rcAdd1; by_cases hqx : q = x <;> simp [hqx] <;> omega
      rw [hEqB] at hInv
      refine v2HeapInv_dec hFr hInv (by fperm hm) fun _ H1 m1 hle1 hsub1 hInv1 hm1 => ?_
      refine pl_freeObjArrayLoop_v2 hfit (idx + 1) xs H1 rest F m1 K hxsEq (by omega) hInv1 hFr
        (by fperm hm1) fun H2 m2 hle2 hsub2 hInv2 hm2 => ?_
      have hle1R : LkHeapLeOn (HeapReach H (rcSupp rest)) H H1 :=
        hle1.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, bagAdd] at hq ⊢; omega
      exact hk H2 m2 (lkHeapLeOn_reach_trans hle1R hle2)
        (fun p o2 hp2 => let ⟨o1, h1, e12⟩ := hsub2 p o2 hp2
                         let ⟨o0, h0, e01⟩ := hsub1 p o1 h1; ⟨o0, h0, e12.trans e01⟩)
        hInv2 hm2

private theorem pl_dec_mem_reachL1 : lk_dec ∈ UnivTcBudgetStepSoundL1.sfTcReachL1Fns := by
  have h : (UnivTcBudgetStepSoundL1.sfTcReachL1Fns.map Fn.name).contains "lk_dec" = true := by
    t_kernel_rfl
  obtain ⟨f, hf, hnm⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  have heq : f = lk_dec := by
    have hfilt : UnivTcBudgetStepSoundL1.sfTcReachL1Fns.filter (·.name == "lk_dec") = [lk_dec] := by
      t_kernel_rfl
    have hmem : f ∈ UnivTcBudgetStepSoundL1.sfTcReachL1Fns.filter (·.name == "lk_dec") :=
      List.mem_filter.mpr ⟨hf, beq_iff_eq.mpr hnm⟩
    rw [hfilt, List.mem_singleton] at hmem; exact hmem
  exact heq ▸ hf

public section

/-- Compiled `sfCanonΓL1` lift of `lk_dec` at `lkDecExtCoreSpec` (`0` mocks!). -/
theorem sfCanonΓL1_has_dec_extCore (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec := fun xs m Q X hs =>
  UnivV2Layer1bGlue.sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro
    (fun _ _ _ _ _ _ _ _ _ h => h.elim) pl_dec_mem_reachL1
    (UnivMpzBoundLeEnv.sfMpzBoundLe_lift_asm
      (UnivTcFullAssemblyWpBase.sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hDecExt
      xs m Q X hs)

/-- **Leaf 5 (`lk_sf_free_obj_array` on Post-Decode `LkTwoZoneExtInv + v2HeapInv`):**
discharges `v2FreeObjArraySpec` directly in `sfCanonΓL1 lkSfRtLiveMod ro` (preserving
`LkHeapLeOn`, `v2HeapInv`, `LkMpzAllocClosedOn`, `v2AlignEnvInv`, and `v2AlignTcInv`)! -/
theorem sfCanonΓL1_has_v2_free_obj_array (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_free_obj_array" v2FreeObjArraySpec := by
  refine sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_dec]) (f := lk_sf_free_obj_array)
    pl_freeArr_sub (by t_kernel_rfl) lk_sf_free_obj_array_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, arr, len, ⟨⟩⟩ m Q ⟨hrt, hfit, H, ext, xs, tok, rest, F, hlen, hInv, hFr, hm, hk⟩
  refine lk_sf_free_obj_array_wp (sfCanonΓL1 lkSfRtLiveMod ro)
    (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ h hi => lkDecExtCoreSpec_mono h hi) c0MheapFreeSpec_mono_d2
    (sfCanonΓL1_has_dec_extCore ro) (FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd)
    (rt, arr, len, ()) m Q _ ?_
  dsimp only [lkSfFreeObjArraySpec]
  cases xs with
  | nil =>
    unfold optRawArray64 at hm
    simp only [List.length_nil, ite_true] at hm
    obtain ⟨m12, mR, hu, hd, h12, hR⟩ := sep_iff.mp (by fperm hm :
      ((LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (fun mx => arr = 0#64 ∧ emp mx)) ⋆ F) m)
    obtain ⟨m1, m2, hu2, hd2, h1, ⟨harr0, hemp⟩⟩ := sep_iff.mp h12
    rw [ite_eq_left (Or.inr harr0)]
    have hmEq : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m := by
      have h1' : LkTwoZoneExtInv rt H LkPersistMap.empty ext m12 :=
        (congrFun (sep_emp (p := LkTwoZoneExtInv rt H LkPersistMap.empty ext)) m12).mp
          (sep_iff.mpr ⟨m1, m2, hu2, hd2, h1, hemp⟩)
      exact sep_iff.mpr ⟨m12, mR, hu, hd, h1', hR⟩
    dsimp only [bagOfNzList] at hInv; rw [bagAdd_empty_left] at hInv
    exact hk H m (LkHeapLeOn.refl _ H) (fun _ o h => ⟨o, h, rfl⟩) hInv hmEq
  | cons y ys =>
    unfold optRawArray64 at hm
    rw [ite_eq_right (by simp : ¬ (y :: ys).length = 0)] at hm
    cases tok with
    | none =>
      obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp (by fperm hm :
        ((LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ fun _ => False) ⋆ F) m)
      obtain ⟨_, _, _, _, _, hf⟩ := sep_iff.mp h12
      exact False.elim hf
    | some cap =>
      dsimp only [lkDecodeModel] at hm
      obtain ⟨m12, mR, hu, hd, h12, hR⟩ := sep_iff.mp (by fperm hm :
        ((LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          fun mx => arr ≠ 0#64 ∧ lkDecodeRawLive (H, ext) arr ((y :: ys).length * 8) cap ∧
           (array64 arr (y :: ys) ⋆ lkDecodeRawSlack arr ((y :: ys).length * 8) cap) mx) ⋆ F) m)
      obtain ⟨m1, m2, hu2, hd2, h1, ⟨harrNe, hlive, hraw⟩⟩ := sep_iff.mp h12
      rcases hlive with ⟨hextArr, _, hszLe, hcap16, hfitCap⟩
      have hFrErase : LkExtFramed (AllocMap.erase ext arr) F := by
        simpa using hFr
      have hFr1 : LkExtFramed ext
          (array64 arr (y :: ys) ⋆ (lkDecodeRawSlack arr ((y :: ys).length * 8) cap ⋆ F)) := by
        intro q c hqc mx hmx
        by_cases hqa : q = arr
        · subst hqa
          have hmx' : (cell64 q y ⋆ (array64 (q + 8) ys ⋆
              (lkDecodeRawSlack q ((y :: ys).length * 8) cap ⋆ F))) mx := by
            rw [array64_cons] at hmx; fperm hmx
          exact sep_mem_of_left hmx' fun _ hc =>
            region_mem_base (by decide) (cell_to_region (b := 8) hc)
        · exact sep_mem_of_left (by fperm hmx : (F ⋆ _) mx) fun mF hmF =>
            hFrErase q c (by rw [AllocMap.erase_ne _ hqa]; exact hqc) mF hmF
      have hmFull : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 arr (y :: ys) ⋆
          (lkDecodeRawSlack arr ((y :: ys).length * 8) cap ⋆ F)) m := by
        have hcomb : ((LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            (array64 arr (y :: ys) ⋆ lkDecodeRawSlack arr ((y :: ys).length * 8) cap)) ⋆ F) m :=
          sep_iff.mpr ⟨m12, mR, hu, hd, sep_iff.mpr ⟨m1, m2, hu2, hd2, h1, hraw⟩, hR⟩
        fperm hcomb
      rw [ite_eq_right (not_or.mpr ⟨hrt, harrNe⟩)]
      refine ⟨y :: ys, hlen, hfit, ?_⟩
      refine pl_freeObjArrayLoop_v2 (ext := ext) (by omega) 0 (y :: ys) H rest
        (lkDecodeRawSlack arr ((y :: ys).length * 8) cap ⋆ F) m _ (by simp) (Nat.zero_le _) hInv
        hFr1 hmFull fun H1 m1 hle1 hsub1 hInv1 hm1 => ?_
      have hreg := univ_array64_to_region (base := arr) (xs := y :: ys) (by omega)
        (R := LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          lkDecodeRawSlack arr ((y :: ys).length * 8) cap ⋆ F) (m := m1) (by fperm hm1)
      have hRegFull : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ region arr cap ⋆ F) m1 := by
        have h0 : ((region arr ((y :: ys).length * 8) ⋆
            region (arr + BitVec.ofNat 64 ((y :: ys).length * 8)) (cap - (y :: ys).length * 8)) ⋆
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F)) m1 := by
          dsimp only [lkDecodeRawSlack] at hreg; fperm hreg
        rw [region_merge_eq (n := cap) (by omega) (by omega)] at h0; fperm h0
      exact lkTwoZoneExt_free_buf harrNe (by omega) hextArr hFrErase hRegFull fun m2 hm2 =>
        hk H1 m2 hle1 hsub1 hInv1 hm2

/-- Post-decode `LkTwoZoneExtInv + v2HeapInv` contract for `lk_sf_free_mode_v_spec(rt, mv)`:
handles null `rt`/`mv`, all 6 optional heads, arbitrary `pins[0..np-1]`, `c0_mheap_free(rt, pins)`,
and zeroing all 9 fields of `mv`, preserving `LkHeapLeOn (HeapReach H (rcSupp rest)) H H'`,
`v2HeapInv H' rest`, `LkMpzAllocClosedOn`, `v2AlignEnvInv`, and `v2AlignTcInv`! -/
@[expose] def v2FreeModeVSpecSpec : Spec [i64, i64] [] :=
  fun (rt, mv, ()) m Q _ =>
    if rt = 0#64 ∨ mv = 0#64 then Q () m
    else
      ∃ (H : LkHeapMap) (ext : AllocMap) (rsl ev ro pm cw cs pins np : BitVec 64)
        (en pad : BitVec 32) (pes : List PinEntryTuple) (tokP : Option Nat) (rest : Bag)
        (F : Mem 64 → Prop),
        (if pins = 0#64 then pes = [] ∧ tokP = none
         else pes.length = np.toNat ∧ np.toNat * 32 < 2 ^ 64 ∧
           ∃ cap, tokP = some cap ∧ lkDecodeRawLive (H, ext) pins (np.toNat * 32) cap) ∧
        v2HeapInv H (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
          (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
            (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) rest))))))) ∧
        LkExtFramed (if pins = 0#64 then ext else AllocMap.erase ext pins)
          (sfModeVSpecMem mv rsl ev ro pm cw cs pins np en pad ⋆ F) ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
         sfModeVSpecMem mv rsl ev ro pm cw cs pins np en pad ⋆
         univPinArrayMem pins pes ⋆
         tokP.elim emp (fun cap => lkDecodeRawSlack pins (np.toNat * 32) cap) ⋆ F) m ∧
        ∀ (H' : LkHeapMap) (m' : Mem 64),
          let ext' := if pins = 0#64 then ext else AllocMap.erase ext pins
          LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
          (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
          v2HeapInv H' rest →
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
           sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad ⋆ F) m' →
          Q () m'

theorem v2FreeModeVSpecSpec_mono : SpecMono v2FreeModeVSpecSpec := by
  rintro ⟨rt, mv, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [v2FreeModeVSpecSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ mv = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨H, ext, rsl, ev, ro, pm, cw, cs, pins, np, en, pad, pes, tokP, rest, F,
      hpin, hInv, hFr, hm, hk⟩
    exact ⟨H, ext, rsl, ev, ro, pm, cw, cs, pins, np, en, pad, pes, tokP, rest, F,
      hpin, hInv, hFr, hm, fun H' m' hle hsub hInv' hm' => hi _ _ (hk H' m' hle hsub hInv' hm')⟩

end

private theorem pl_v2_decOpt_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt ptr : BitVec 64} {H0 H : LkHeapMap} {ext : AllocMap} {rem rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFr : LkExtFramed ext F)
    (hInv : v2HeapInv H (bagAdd (bagOfOpt ptr) rem))
    (hSubR : ∀ q, 0 < rest q → 0 < rem q)
    (hle0 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H)
    (hsub0 : ∀ p o', H p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    {k : Expr Val Cont rs}
    (hk : ∀ H1 m1,
      LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H1 →
      (∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) →
      v2HeapInv H1 rem → (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F) m1 →
      wp Γ Q X k m1) :
    (if ptr = 0#64 then wp Γ Q X k m
     else wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
       (.var rt, .var ptr, ()) (fun _ => k)) m) := by
  by_cases hp0 : ptr = 0#64
  · rw [ite_eq_left hp0]; subst hp0
    unfold bagOfOpt at hInv; rw [ite_eq_left rfl, bagAdd_empty_left] at hInv
    exact hk H m hle0 hsub0 hInv hm
  · rw [ite_eq_right hp0]
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    have hEqB : bagAdd (bagOfOpt ptr) rem = rcAdd1 rem ptr := by
      funext q; unfold bagAdd bagOfOpt bagSingle rcAdd1
      rw [ite_eq_right hp0]; by_cases hq : q = ptr <;> simp [hq] <;> omega
    rw [hEqB] at hInv
    exact v2HeapInv_dec hFr hInv hm fun _ H1 m1 hle1 hsub1 hInv1 hm1 =>
      hk H1 m1 (lkHeapLeOn_reach_trans hle0 (hle1.anti fun _ => heapReach_mono_roots hSubR))
        (fun p o1 hp1 => let ⟨o, ho, e1⟩ := hsub1 p o1 hp1
                         let ⟨o0, ho0, e0⟩ := hsub0 p o ho; ⟨o0, ho0, e1.trans e0⟩)
        hInv1 hm1

public section

/-- **Leaf 6 (`lk_sf_free_mode_v_spec` on Post-Decode `LkTwoZoneExtInv + v2HeapInv`):**
discharges `v2FreeModeVSpecSpec` directly in `sfCanonΓL1 lkSfRtLiveMod ro` (preserving
`LkHeapLeOn`, `v2HeapInv`, `LkMpzAllocClosedOn`, `v2AlignEnvInv`, and `v2AlignTcInv`)! -/
theorem sfCanonΓL1_has_v2_free_mode_v_spec (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_free_mode_v_spec" v2FreeModeVSpecSpec := by
  refine sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_dec])
    (f := lk_sf_free_mode_v_spec) pl_freeMv_sub (by t_kernel_rfl) lk_sf_free_mode_v_spec_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_sf_free_mode_v_spec]
  rintro ⟨rt, mv, ⟨⟩⟩ m Q h
  unfold Func.wp lk_sf_free_mode_v_spec_body
  dsimp only [v2FreeModeVSpecSpec] at h
  by_cases h0 : rt = 0#64 ∨ mv = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
      sym => fsteps
  rw [ite_eq_right h0] at h; have ⟨hrt, hmv⟩ := not_or.mp h0
  rcases h with ⟨H0, ext, rsl, ev, roH, pm, cw, cs, pins, np, en, pad, pes, tokP, rest, F,
    hpin, hInv0, hFr0, hm0, hk⟩
  have hDec := sfCanonΓL1_has_dec_extCore ro
  have hFree := FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
  let Fmv := sfModeVSpecMem mv rsl ev roH pm cw cs pins np en pad
  let Fpin := univPinArrayMem pins pes ⋆
    tokP.elim emp (fun cap => lkDecodeRawSlack pins (np.toNat * 32) cap) ⋆ F
  let Fall := Fmv ⋆ Fpin
  let bPins := bagOfPins (pes.map fun e => (e.1, e.2.1))
  let b5 := bagAdd (bagOfOpt cs) (bagAdd bPins rest)
  let b4 := bagAdd (bagOfOpt cw) b5
  let b3 := bagAdd (bagOfOpt pm) b4
  let b2 := bagAdd (bagOfOpt roH) b3
  let b1 := bagAdd (bagOfOpt ev) b2
  have hFrAll : LkExtFramed ext Fall := by
    intro q c hqc mx hmx
    by_cases hp0 : pins = 0#64
    · rw [ite_eq_left hp0] at hFr0
      exact sep_mem_of_left (by dsimp only [Fall, Fmv, Fpin] at hmx; fperm hmx :
        ((sfModeVSpecMem mv rsl ev roH pm cw cs pins np en pad ⋆ F) ⋆ _) mx)
        fun _ h => hFr0 q c hqc _ h
    · rw [ite_eq_right hp0] at hFr0 hpin
      rcases hpin with ⟨hlenP, hfitP, capP, htokEq, hliveP⟩
      by_cases hqp : q = pins
      · subst hqp; subst htokEq
        rcases hliveP with ⟨_, _, hszLeP, hcap16P, hfitCapP⟩
        exact sep_mem_of_left (by dsimp only [Fall, Fpin, Option.elim] at hmx; fperm hmx :
          ((univPinArrayMem q pes ⋆ lkDecodeRawSlack q (np.toNat * 32) capP) ⋆ _) mx)
          fun _ hS => by
            have hreg := univPinArrayMem_to_region (base := q) (xs := pes) (by omega)
              (R := lkDecodeRawSlack q (np.toNat * 32) capP) hS
            rw [hlenP] at hreg; dsimp only [lkDecodeRawSlack] at hreg
            have hreg' : (region q (np.toNat * 32) ⋆
                region (q + BitVec.ofNat 64 (np.toNat * 32)) (capP - np.toNat * 32)) _ := hreg
            rw [region_merge_eq (n := capP) (by omega) (by omega)] at hreg'
            exact region_mem_base (by omega) hreg'
      · exact sep_mem_of_left (by dsimp only [Fall, Fmv, Fpin] at hmx; fperm hmx :
          ((sfModeVSpecMem mv rsl ev roH pm cw cs pins np en pad ⋆ F) ⋆ _) mx)
          fun _ h => hFr0 q c (by rw [AllocMap.erase_ne _ hqp]; exact hqc) _ h
  have hmU : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ Fmv ⋆ Fpin) m := by
    dsimp only [Fmv, Fpin]; fperm hm0
  -- Helper for each of the 6 optional head pointers
  have hSubRest : ∀ (b : Bag) (q : BitVec 64), 0 < rest q →
      (∀ q', 0 < rest q' → 0 < b q') → 0 < b q := fun _ q hq h => h q hq
  have hStepHead : ∀ {H : LkHeapMap} {ptr : BitVec 64} {rem : Bag} {mC : Mem 64}
      {J : Cont []}
      (hInv : v2HeapInv H (bagAdd (bagOfOpt ptr) rem))
      (hSubR : ∀ q, 0 < rest q → 0 < rem q)
      (hle : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H)
      (hsub : ∀ p o', H p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
      (hmC : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Fall) mC)
      (hJ : ∀ H1 m1, LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H1 →
        (∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) →
        v2HeapInv H1 rem → (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Fall) m1 → J () m1),
      (ptr ≠ 0#64 → wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
        (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var ptr, ())
          (fun _ => .jump J ())) mC) ∧
      (ptr = 0#64 → J () mC) := by
    intro H ptr rem mC J hInv hSubR hle hsub hmC hJ
    constructor
    · intro hpNe
      have hCall := pl_v2_decOpt_call (rs := []) (Q := Q) (X := fun _ _ _ _ => False)
        (k := .jump (rs := []) J ()) hDec hFrAll hInv hSubR hle hsub hmC hJ
      rw [ite_eq_right hpNe] at hCall; exact hCall
    · intro hp0; subst hp0
      unfold bagOfOpt at hInv; rw [ite_eq_left rfl, bagAdd_empty_left] at hInv
      exact hJ H mC hle hsub hInv hmC
  unfold Fmv sfModeVSpecMem at hmU
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; dsimp only [Blocks.get] at hJ1
    have hGo1 (H1 : LkHeapMap) (m1 : Mem 64)
        (hle1 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H1)
        (hsub1 : ∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
        (hInv1 : v2HeapInv H1 b1)
        (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Fall) m1) : _J1 () m1 := by
      apply hJ1; clear hJ1
      dsimp only [Fall, Fmv] at hm1; unfold sfModeVSpecMem at hm1
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; dsimp only [Blocks.get] at hJ2
        have hGo2 (H2 : LkHeapMap) (m2 : Mem 64)
            (hle2 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H2)
            (hsub2 : ∀ p o', H2 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
            (hInv2 : v2HeapInv H2 b2)
            (hm2 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ Fall) m2) : _J2 () m2 := by
          apply hJ2; clear hJ2
          dsimp only [Fall, Fmv] at hm2; unfold sfModeVSpecMem at hm2
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩; dsimp only [Blocks.get] at hJ3
            have hGo3 (H3 : LkHeapMap) (m3 : Mem 64)
                (hle3 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H3)
                (hsub3 : ∀ p o', H3 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
                (hInv3 : v2HeapInv H3 b3)
                (hm3 : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ Fall) m3) : _J3 () m3 := by
              apply hJ3; clear hJ3
              dsimp only [Fall, Fmv] at hm3; unfold sfModeVSpecMem at hm3
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J4, ⟨⟩⟩ ⟨hJ4, _⟩; dsimp only [Blocks.get] at hJ4
                have hGo4 (H4 : LkHeapMap) (m4 : Mem 64)
                    (hle4 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H4)
                    (hsub4 : ∀ p o', H4 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
                    (hInv4 : v2HeapInv H4 b4)
                    (hm4 : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆ Fall) m4) :
                    _J4 () m4 := by
                  apply hJ4; clear hJ4
                  dsimp only [Fall, Fmv] at hm4; unfold sfModeVSpecMem at hm4
                  sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_J5, ⟨⟩⟩ ⟨hJ5, _⟩; dsimp only [Blocks.get] at hJ5
                    have hGo5 (H5 : LkHeapMap) (m5 : Mem 64)
                        (hle5 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H5)
                        (hsub5 : ∀ p o', H5 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
                        (hInv5 : v2HeapInv H5 b5)
                        (hm5 : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext ⋆ Fall) m5) :
                        _J5 () m5 := by
                      apply hJ5; clear hJ5
                      dsimp only [Fall, Fmv] at hm5; unfold sfModeVSpecMem at hm5
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_J6, ⟨⟩⟩ ⟨hJ6, _⟩; dsimp only [Blocks.get] at hJ6
                        have hGo6 (H6 : LkHeapMap) (m6 : Mem 64)
                            (hle6 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H6)
                            (hsub6 : ∀ p o', H6 p = some o' →
                              ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
                            (hInv6 : v2HeapInv H6 (bagAdd bPins rest))
                            (hm6 : (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext ⋆ Fall) m6) :
                            _J6 () m6 := by
                          apply hJ6; clear hJ6
                          dsimp only [Fall, Fmv] at hm6; unfold sfModeVSpecMem at hm6
                          sym => fsteps_nogrp; ftactic =>
                            rintro ⟨_Jp, ⟨⟩⟩ ⟨hJp, _⟩; dsimp only [Blocks.get] at hJp
                            have hZero (HZ : LkHeapMap) (mZ : Mem 64)
                                (hleZ : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 HZ)
                                (hsubZ : ∀ p o', HZ p = some o' →
                                  ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
                                (hInvZ : v2HeapInv HZ rest)
                                (hmZ : (LkTwoZoneExtInv rt HZ LkPersistMap.empty
                                    (if pins = 0#64 then ext else AllocMap.erase ext pins) ⋆
                                  Fmv ⋆ F) mZ) : _Jp () mZ := by
                              apply hJp; clear hJp
                              dsimp only [Fmv] at hmZ; unfold sfModeVSpecMem at hmZ
                              sym => fsteps; ftactic =>
                                exact hk HZ _ hleZ hsubZ hInvZ
                                  (by unfold sfModeVSpecMem; framecalc)
                            clear hJp
                            by_cases hp0 : pins = 0#64
                            · rw [ite_eq_left hp0] at hpin
                              rcases hpin with ⟨hpesNil, htokNone⟩
                              subst hpesNil; subst htokNone
                              have hbE : bPins = bagEmpty := rfl
                              rw [hbE, bagAdd_empty_left] at hInv6
                              have hm6' : (LkTwoZoneExtInv rt H6 LkPersistMap.empty
                                  (if pins = 0#64 then ext else AllocMap.erase ext pins) ⋆
                                Fmv ⋆ F) m6 := by
                                rw [ite_eq_left hp0]; dsimp only [Fmv, Fpin, univPinArrayMem,
                                  Option.elim] at hm6 ⊢
                                unfold sfModeVSpecMem; fperm hm6
                              have hgo := hZero H6 m6 hle6 hsub6 hInv6 hm6'
                              clear hZero; subst hp0; sym => fsteps
                            · rw [ite_eq_right hp0] at hpin
                              rcases hpin with ⟨hlenP, hfitP, capP, htokEq, hliveP⟩
                              subst htokEq
                              rcases hliveP with ⟨hextP, _, hszLeP, hcap16P, hfitCapP⟩
                              sym => fsteps_nogrp; ftactic =>
                                refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
                                  (fun i => (i, ())) (fun i => np.toNat - i.toNat)
                                  (fun i ml => ∃ HL, i.toNat ≤ np.toNat ∧
                                    LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 HL ∧
                                    (∀ p o', HL p = some o' →
                                      ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) ∧
                                    v2HeapInv HL (bagAdd (bagOfPins ((pes.drop i.toNat).map
                                      fun e => (e.1, e.2.1))) rest) ∧
                                    (LkTwoZoneExtInv rt HL LkPersistMap.empty ext ⋆ Fall) ml)
                                  (fun _L hL => by
                                    dsimp only [wp, vals, Arg.val]
                                    exact hL 0#64 m6 ⟨H6, Nat.zero_le _, hle6, hsub6,
                                      by simpa using hInv6,
                                      by dsimp only [Fall, Fmv]; unfold sfModeVSpecMem; fperm hm6⟩)
                                  fun _L i ml ⟨HL, hile, hleL, hsubL, hInvL, hml⟩ ih => ?_
                                dsimp only [Blocks.get] at hile hleL hsubL hInvL hml ⊢
                                by_cases hilt : i.toNat < np.toNat
                                · have hult : i.ult np = true := by simp [BitVec.ult, hilt]
                                  have hiLt : i.toNat < pes.length := by omega
                                  have hdrop : pes.drop i.toNat =
                                      pes[i.toNat] :: pes.drop (i.toNat + 1) :=
                                    List.drop_eq_getElem_cons hiLt
                                  rw [hdrop] at hInvL
                                  simp only [List.map_cons, bagOfPins] at hInvL
                                  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                                    rw [BitVec.toNat_add,
                                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]
                                  have hm32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) :=
                                    sfBv64MulEq i 32 (by decide) (by omega)
                                  let e := pes[i.toNat]'hiLt
                                  let bTail := bagOfPins ((pes.drop (i.toNat + 1)).map
                                    fun x => (x.1, x.2.1))
                                  have hInvLa : v2HeapInv HL (bagAdd (bagOfOpt e.1)
                                      (bagAdd (bagOfOpt e.2.1) (bagAdd bTail rest))) := by
                                    rwa [show bagAdd (bagAdd (bagOfOpt e.1)
                                        (bagAdd (bagOfOpt e.2.1) bTail)) rest =
                                      bagAdd (bagOfOpt e.1)
                                        (bagAdd (bagOfOpt e.2.1) (bagAdd bTail rest)) by
                                        funext q; simp only [bagAdd]; omega] at hInvL
                                  have hEnt := univPinArrayMem_entry_at hiLt (by omega)
                                    (R := LkTwoZoneExtInv rt HL LkPersistMap.empty ext ⋆ Fmv ⋆
                                      lkDecodeRawSlack pins (np.toNat * 32) capP ⋆ F) (m := ml)
                                    (by dsimp only [Fall, Fpin, Option.elim] at hml; fperm hml)
                                  dsimp only [univPinEntryMem, Fmv] at hEnt
                                  unfold sfModeVSpecMem at hEnt
                                  rw [← hm32] at hEnt
                                  sym => fsteps_nogrp; ftactic =>
                                    rintro ⟨_J1p, ⟨⟩⟩ ⟨hJ1p, _⟩; dsimp only [Blocks.get] at hJ1p
                                    have hGo1p (HL1 : LkHeapMap) (ml1 : Mem 64)
                                        (hleL1 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 HL1)
                                        (hsubL1 : ∀ p o', HL1 p = some o' →
                                          ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
                                        (hInvL1 : v2HeapInv HL1
                                          (bagAdd (bagOfOpt e.2.1) (bagAdd bTail rest)))
                                        (hml1 : (LkTwoZoneExtInv rt HL1 LkPersistMap.empty ext ⋆
                                          Fall) ml1) : _J1p () ml1 := by
                                      apply hJ1p; clear hJ1p
                                      have hEnt1 := univPinArrayMem_entry_at hiLt (by omega)
                                        (R := LkTwoZoneExtInv rt HL1 LkPersistMap.empty ext ⋆ Fmv ⋆
                                          lkDecodeRawSlack pins (np.toNat * 32) capP ⋆ F)
                                        (m := ml1) (by dsimp only [Fall, Fpin, Option.elim] at hml1
                                                       fperm hml1)
                                      dsimp only [univPinEntryMem, Fmv] at hEnt1
                                      unfold sfModeVSpecMem at hEnt1; rw [← hm32] at hEnt1
                                      sym => fsteps_nogrp; ftactic =>
                                        rintro ⟨_J2p, ⟨⟩⟩ ⟨hJ2p, _⟩; dsimp only [Blocks.get] at hJ2p
                                        have hGo2p (HL2 : LkHeapMap) (ml2 : Mem 64)
                                            (hleL2 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 HL2)
                                            (hsubL2 : ∀ p o', HL2 p = some o' →
                                              ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay)
                                            (hInvL2 : v2HeapInv HL2 (bagAdd bTail rest))
                                            (hml2 : (LkTwoZoneExtInv rt HL2 LkPersistMap.empty ext ⋆
                                              Fall) ml2) : _J2p () ml2 := by
                                          apply hJ2p; clear hJ2p
                                          have hNext := ih (i + 1#64) ml2
                                            (by rw [hi1]; omega)
                                            ⟨HL2, by rw [hi1]; omega, hleL2, hsubL2,
                                             by rw [hi1]; exact hInvL2, hml2⟩
                                          clear ih; sym => fsteps
                                        have hS2 := hStepHead hInvL1
                                          (fun q hq => bagAdd_pos_right hq) hleL1 hsubL1 hml1 hGo2p
                                        clear hJ2p hGo2p
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => exact hS2.1 (by assumption)
                                          · ftactic => exact hS2.2 (by assumption)
                                    have hS1 := hStepHead hInvLa
                                      (fun q hq => bagAdd_pos_right (bagAdd_pos_right hq))
                                      hleL hsubL hml hGo1p
                                    clear hJ1p hGo1p
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact hS1.1 (by assumption)
                                      · ftactic => exact hS1.2 (by assumption)
                                · have hult : i.ult np = false := by simp [BitVec.ult, hilt]
                                  have hdropNil : pes.drop i.toNat = [] :=
                                    List.drop_eq_nil_of_le (by omega)
                                  rw [hdropNil] at hInvL
                                  simp only [List.map_nil, bagOfPins, bagAdd_empty_left] at hInvL
                                  clear ih
                                  have hFrErase : LkExtFramed (AllocMap.erase ext pins) (Fmv ⋆
                                    F) := by
                                    rw [ite_eq_right hp0] at hFr0; exact hFr0
                                  have hRegFull : (LkTwoZoneExtInv rt HL LkPersistMap.empty ext ⋆
                                      region pins capP ⋆ (Fmv ⋆ F)) ml := by
                                    have h1 : (LkTwoZoneExtInv rt HL LkPersistMap.empty ext ⋆
                                        univPinArrayMem pins pes ⋆
                                        lkDecodeRawSlack pins (np.toNat * 32) capP ⋆
                                        (Fmv ⋆ F)) ml := by
                                      dsimp only [Fall, Fpin, Option.elim] at hml; fperm hml
                                    have h2 := univPinArrayMem_to_region (base := pins) (xs := pes)
                                      (by omega)
                                      (R := LkTwoZoneExtInv rt HL LkPersistMap.empty ext ⋆
                                        lkDecodeRawSlack pins (np.toNat * 32) capP ⋆ (Fmv ⋆ F))
                                      (m := ml) (by fperm h1)
                                    rw [hlenP] at h2
                                    have h3 : ((region pins (np.toNat * 32) ⋆
                                        region (pins + BitVec.ofNat 64 (np.toNat * 32))
                                          (capP - np.toNat * 32)) ⋆
                                        (LkTwoZoneExtInv rt HL LkPersistMap.empty ext ⋆
                                          (Fmv ⋆ F))) ml := by
                                      dsimp only [lkDecodeRawSlack] at h2; fperm h2
                                    rw [region_merge_eq (n := capP) (by omega) (by omega)] at h3
                                    fperm h3
                                  have hmlStep : (sfModeVSpecMem mv rsl ev roH pm cw cs pins np en
                                      pad ⋆ (LkTwoZoneExtInv rt HL LkPersistMap.empty ext ⋆
                                      Fpin)) ml := by
                                    dsimp only [Fall, Fmv] at hml; fperm hml
                                  unfold sfModeVSpecMem at hmlStep
                                  clear hml
                                  sym => fsteps_nogrp; ftactic =>
                                    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                                    exact lkTwoZoneExt_free_buf hp0 (by omega) hextP hFrErase
                                      hRegFull fun mEnd hmEnd =>
                                        hZero HL mEnd hleL hsubL hInvL (by
                                          rw [ite_eq_right hp0]; fperm hmEnd)
                        have hS6 := hStepHead hInv5 (fun q hq => bagAdd_pos_right hq) hle5 hsub5
                          hm5 hGo6
                        clear hJ6 hGo6
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact hS6.1 (by assumption)
                          · ftactic => exact hS6.2 (by assumption)
                    have hS5 := hStepHead hInv4
                      (fun q hq => bagAdd_pos_right (bagAdd_pos_right hq)) hle4 hsub4 hm4 hGo5
                    clear hJ5 hGo5
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hS5.1 (by assumption)
                      · ftactic => exact hS5.2 (by assumption)
                have hS4 := hStepHead hInv3
                  (fun q hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
                  hle3 hsub3 hm3 hGo4
                clear hJ4 hGo4
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hS4.1 (by assumption)
                  · ftactic => exact hS4.2 (by assumption)
            have hS3 := hStepHead hInv2
              (fun q hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
                (bagAdd_pos_right hq)))) hle2 hsub2 hm2 hGo3
            clear hJ3 hGo3
            sym =>
              fsteps_nogrp
              · ftactic => exact hS3.1 (by assumption)
              · ftactic => exact hS3.2 (by assumption)
        have hS2 := hStepHead hInv1
          (fun q hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
            (bagAdd_pos_right (bagAdd_pos_right hq))))) hle1 hsub1 hm1 hGo2
        clear hJ2 hGo2
        sym =>
          fsteps_nogrp
          · ftactic => exact hS2.1 (by assumption)
          · ftactic => exact hS2.2 (by assumption)
    have hS1 := hStepHead hInv0
      (fun q hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))))
      (LkHeapLeOn.refl _ H0) (fun _ o h => ⟨o, h, rfl⟩)
      (by dsimp only [Fall, Fmv]; unfold sfModeVSpecMem; fperm hmU) hGo1
    clear hJ1 hGo1
    sym =>
      fsteps_nogrp
      · ftactic => exact hS1.1 (by assumption)
      · ftactic => exact hS1.2 (by assumption)

end

#assert_std3 v2CleanBitDelta_preserves_alignEnvInv
#assert_std3 v2EnvUpdateCleanSingleSpec
#assert_std3 v2EnvUpdateCleanSingleSpec_mono
#assert_std3 sfCanonΓL1_has_v2_env_update_clean_single
#assert_std3 sfCanonΓL1_has_mheap_free_v2NoMd
#assert_std3 sfCanonΓL1_has_dec_v2NoMd
#assert_std3 sfCanonΓL1_has_free_obj_array_v2NoMd
#assert_std3 sfCanonΓL1_has_free_mode_v_spec_v2NoMd
#assert_std3 v2FreeObjArraySpec
#assert_std3 v2FreeObjArraySpec_mono
#assert_std3 sfCanonΓL1_has_dec_extCore
#assert_std3 sfCanonΓL1_has_v2_free_obj_array
#assert_std3 v2FreeModeVSpecSpec
#assert_std3 v2FreeModeVSpecSpec_mono
#assert_std3 sfCanonΓL1_has_v2_free_mode_v_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesBase
