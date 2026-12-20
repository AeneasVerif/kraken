/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Real-C0 `LkEnv` Pure Table Laws, `lkDecodeInv_inc_live`, & Layer-1 Lifters
(`SingleFile/UnivDeclStepTotalSafeEnvBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 Track
`hSafe-A` Layer-1 `LkEnv` foundation:

1. **`lkDecodeModel.inv` Read-Only `UpNameAt` & `LkEnvSlotsMeta` Extractors:**
   - `lkDecodeInv_liveName_to_upNameAt` (`0` extra MPZ bounds beyond `lkDecodeModel.inv`!),
   - `sfSafeEnvInv_to_slotsMeta`,
   - `lkDecodeInv_inc_live` (generalized `lk_inc` on ANY `LkDecodeLiveAt st.1 o`).
2. **Exact Pure Table Preservation Laws (`lkEnvRehashFold`, `lkEnvFindInsertSlot`, `lkEnvErase`):**
   - `sfEnvUsedSlots`, `lkEnvRehashFold_usedPerm`, `lkEnvRehashFold_bag_eq`,
     `lkEnvRehashFold_tombs_zero`, `lkEnvRehashFold_keyUniq`,
   - `lkEnvFindInsertSlot_tombs_and_bag`, `lkEnvEraseSlot_props`, `lkEnvFindSlot_none_not_in`.
3. **Real Compiled C0 `sfCanonΓL1` Lifters (`lkSfRtLiveMod`):**
   - `lkEnvEraseExtSpec` + `lk_env_erase_ext_wp` + `sfCanonΓL1_has_env_erase_ext` (using
     unconditional `lkDecExtOrDecodeSpec`!),
   - `sfCanonΓL1_has_env_{find_raw,contains,insert_core,add_const}_local`,
   - `sfCanonΓL1_has_env_invalidate_clean`, `sfCanonΓL1_has_ax_val_is_unsafe`,
     `sfCanonΓL1_has_thm_val_value`, `sfCanonΓL1_has_opaque_val_value`,
     `sfCanonΓL1_has_list_{head,tail}`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Core.Name Core.Level Core.Abstract Core.Spec Core.ProofsTwoZone Core.ProofsNameLevel
open Core.ProofsNameLevelCtors
open Env.Decl Env.Environment Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open Env.Spec Env.ProofsDecl Env.ProofsUpstreamBase Env.ProofsEnv Env.ProofsEnvMut
open Kernel Wp FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Env FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivAddDeclOwned UnivAddDeclCoreWpTable
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeEnvBase leaked arch imports: {arch.toList}"

private theorem list_sublist_of_filter_eq_e1 {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist

private theorem lkCoreDeclEnv_sub_rtCoreEnv_e1 {fs1 fs2 fs3 : List Fn}
    (h1 : List.Sublist fs1 lkCoreFullMod.fns)
    (h2 : List.Sublist fs2 lkDecl_fns)
    (h3 : List.Sublist fs3 lkSfEnvLocalCore_fns) :
    List.Sublist (fs1 ++ fs2 ++ fs3) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have h123 : List.Sublist (fs1 ++ fs2 ++ fs3)
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns) := (h1.append h2).append h3
  exact h123.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))))))))

private theorem lkEnvCore_sub_rtCoreEnv_e1 {fs1 fs2 : List Fn}
    (h1 : List.Sublist fs1 lkCoreFullMod.fns)
    (h2 : List.Sublist fs2 lkSfEnvLocalCore_fns) :
    List.Sublist (fs1 ++ fs2) lkSfRtCoreEnv_fns := by
  simpa only [List.append_nil] using
    lkCoreDeclEnv_sub_rtCoreEnv_e1 h1 (List.nil_sublist _) h2

private theorem lkStd3Flags_sub_rtCoreEnv_e1 {fs : List Fn}
    (h : List.Sublist fs lkStd3CleanFlags_fns) : List.Sublist fs lkSfRtCoreEnv_fns := by
  have hSc : List.Sublist fs lkStd3CleanCache_fns :=
    (h.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  have h5 : List.Sublist fs
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       lkStd3CleanCache_fns) :=
    hSc.trans (List.sublist_append_right _ _)
  dsimp only [lkSfRtCoreEnv_fns]
  exact h5.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))))))

private theorem bv64_mul32_eq_e1 (i : BitVec 64) (hi : i.toNat * 32 < 2 ^ 64) :
    i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

private theorem array64_upCell64_at_e1 :
    ∀ (base : BitVec 64) (ls : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64),
      (array64 base ls ⋆ F) m →
      ∀ (i : Nat) (hi : i < ls.length),
        UpCell64 m (base + BitVec.ofNat 64 (i * 8)) (ls[i]'hi)
  | _, [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | base, x :: xs, F, m, hm, i, hi => by
    rw [array64_cons] at hm
    cases i with
    | zero =>
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
      exact ⟨array64 (base + 8#64) xs ⋆ F, by fperm hm⟩
    | succ k =>
      have ih := array64_upCell64_at_e1 (base + 8#64) xs (cell64 base x ⋆ F) m
        (by fperm hm) k (Nat.lt_of_succ_lt_succ hi)
      have ha : base + 8#64 + BitVec.ofNat 64 (k * 8) = base + BitVec.ofNat 64 ((k + 1) * 8) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
          show 8 + k * 8 = (k + 1) * 8 by omega]
      simpa only [ha, List.getElem_cons_succ] using ih

private theorem lkDecodeInv_obj_sep_e1 {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {o : LkHeapObj}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (ho : st.1 p = some o) :
    ∃ F : Mem 64 → Prop, (o.atPtr p ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hR⟩ := sep_iff.mp hm
  have hmem : p ∈ w.addrs := (w.domH p).mp ⟨o, ho⟩
  have hcomb : (lkHeapObjsMem st.1 w.addrs ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
    have t : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    unfold LkDecodeZoneData.mem at t; fperm t
  have go : ∀ {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop},
      p ∈ addrs → (lkHeapObjsMem st.1 addrs ⋆ F0) m → ∃ F, (o.atPtr p ⋆ F) m := by
    intro addrs; induction addrs with
    | nil => intro _ hp _; cases hp
    | cons a as ih =>
      intro F0 hp h0; dsimp only [lkHeapObjsMem] at h0
      rcases List.mem_cons.mp hp with rfl | htl
      · rw [ho] at h0; exact ⟨lkHeapObjsMem st.1 as ⋆ F0, by fperm h0⟩
      · cases hma : st.1 a with
        | none =>
          rw [hma] at h0
          obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h0
          obtain ⟨_, _, _, _, hFalse, _⟩ := sep_iff.mp hF
          exact False.elim hFalse
        | some oa =>
          rw [hma] at h0
          exact ih htl (by fperm h0 : (lkHeapObjsMem st.1 as ⋆ (oa.atPtr a ⋆ F0)) m)
  exact go hmem hcomb

private theorem lkDecodeInv_liveStr_to_strMemAt_e1 {rt p : BitVec 64} {st : DecodeSt}
    {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64} {bs : List UInt8}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (hs : LiveStrIn st.1 p bs) :
    lkStringMemAt p bs m := by
  rcases hs with ⟨_, _, hfit, ⟨o, sz, arrCap, ulen, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep_e1 hm ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay, hsz] at hF
    dsimp only [LkObjPayload.atPtr] at hF
    have hsp : bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) := by
      unfold bytes; exact Mem.At_append_sep bs [0] (p + 32#64) (by simp; omega)
    rw [hsp] at hF
    exact ⟨hfit, _, by fperm hF⟩
  · cases hp

private theorem lkDecodeInv_liveNat_to_upNatAt_e1 {rt p : BitVec 64} {st : DecodeSt}
    {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64} {n : Nat}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (hn : LiveNatIn st.1 p n) :
    UpNatAt m p n := by
  unfold UpNatAt
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
      hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · rw [ite_eq_left hle]
  · rw [ite_eq_right (by omega)]
    have hwf := (lkDecodeInv_to_twoZoneExt_rc hm).2.2.1 p eo ho
    have hmpz := (lkDecodeInv_to_twoZoneExt_rc hm).2.2.2.2.2.1 p eo mpA mpS mpD limbs lcap ho hpay
    obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep_e1 hm ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
    dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
    have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hmpSEq] at hF
    refine ⟨hwf.1, hwf.2, limbs, mpD, hpos, hmpz.1, htop, hval,
      ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
      array64_upCell64_at_e1 mpD limbs _ m (by fperm hF)⟩
  · cases hp

private theorem bytes_u64_at24_e1 (p h : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 h) = cell64 (p + 24#64) h := rfl

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. `lkDecodeModel.inv` Read-Only `UpNameAt`, `LkEnvSlotsMeta`, & `lkDecodeInv_inc_live` -/

/-- Extract read-only `UpNameAt m p nm` directly from `(lkDecodeModel.inv rt st roots ⋆ R) m`
and `LiveNameIn st.1 p nm` (with ZERO extra MPZ bounds beyond `lkDecodeModel.inv`)! -/
theorem lkDecodeInv_liveName_to_upNameAt {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn st.1 p nm → UpNameAt m p nm
  | p, .anonymous, h => h
  | p, .str pre bs, ⟨pp, sp, hc, hpre, hs⟩ => by
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep_e1 hm ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, sp].length = 2 from rfl, bytes_u64_at24_e1] at hF
      have htag8 : o.hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by fperm hF⟩, pp, sp,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        lkDecodeInv_liveName_to_upNameAt hm hpre,
        lkDecodeInv_liveStr_to_strMemAt_e1 hm hs⟩
    · cases hp0
  | p, .num pre n, ⟨pp, np, hc, hpre, hn⟩ => by
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep_e1 hm ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, np].length = 2 from rfl, bytes_u64_at24_e1] at hF
      have htag8 : o.hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by fperm hF⟩, pp, np,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        lkDecodeInv_liveName_to_upNameAt hm hpre,
        lkDecodeInv_liveNat_to_upNatAt_e1 hm hn⟩
    · cases hp0

/-- Construct `LkEnvSlotsMeta m d.slots kns` for ANY well-formed non-empty `sfSafeEnvInv` table! -/
theorem sfSafeEnvInv_to_slotsMeta {rt envRaw : BitVec 64} {st : DecodeSt} {roots : Bag}
    {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hEnv : sfSafeEnvInv st envRaw d) (hes : d.es ≠ 0#64) :
    ∃ kns : Nat → Option LkName,
      LkEnvSlotsMeta m d.slots kns ∧
      ∀ (i : Nat) (hi : i < d.slots.length),
        ((d.slots[i]'hi).state &&& 3#64) = 1#64 →
        ∀ nm, kns i = some nm → LiveNameIn st.1 (d.slots[i]'hi).name nm := by
  have hsnd := (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1
  have hEx : ∀ i : Nat, ∃ o : Option LkName,
      ∀ (hi : i < d.slots.length), ((d.slots[i]'hi).state &&& 3#64) = 1#64 →
        ∃ nm, o = some nm ∧ LiveNameIn st.1 (d.slots[i]'hi).name nm := by
    intro i
    by_cases hi : i < d.slots.length
    · by_cases hu : ((d.slots[i]'hi).state &&& 3#64) = 1#64
      · obtain ⟨nm, _, hnm, _, _, _⟩ := hsnd (d.slots[i]'hi) (List.getElem_mem hi) hu
        exact ⟨some nm, fun _ _ => ⟨nm, rfl, hnm⟩⟩
      · exact ⟨none, fun _ h => absurd h hu⟩
    · exact ⟨none, fun h _ => absurd h hi⟩
  let kns : Nat → Option LkName := fun i => Classical.choose (hEx i)
  have hkns : ∀ (i : Nat) (hi : i < d.slots.length), ((d.slots[i]'hi).state &&& 3#64) = 1#64 →
      ∃ nm, kns i = some nm ∧ LiveNameIn st.1 (d.slots[i]'hi).name nm :=
    fun i => Classical.choose_spec (hEx i)
  refine ⟨kns, ?_, ?_⟩
  · intro i hi hu
    obtain ⟨nm, hkeq, hnm⟩ := hkns i hi hu
    have hup := lkDecodeInv_liveName_to_upNameAt hm hnm
    exact ⟨nm, hkeq, hup.ne_zero, hup⟩
  · intro i hi hu nm hkeq
    obtain ⟨nm0, hkeq0, hnm0⟩ := hkns i hi hu
    rw [hkeq0] at hkeq; cases Option.some.inj hkeq; exact hnm0

/-- Generalized `lk_inc` on `lkDecodeModel.inv` for ANY `LkDecodeLiveAt st.1 o` (no direct root
membership required — works cleanly on internal children like `cinfo->cval->name`!). -/
theorem lkDecodeInv_inc_live {rt o : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hlive : LkDecodeLiveAt st.1 o)
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hk : ∀ (st' : DecodeSt) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      (∀ q v, lkDecodeModel.den st q v → lkDecodeModel.den st' q v) →
      (st.1 ⊆_heap st'.1) →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle o) roots) ⋆ R) m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only [lkIncSpec]
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip]
    refine hk st m (DecodeModel.PreservesRoots.refl _ _) (fun _ _ h => h) (LkHeapLe.refl st.1) ?_
    refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, fun q hq => ?_, hnd, fun q eo heo => ?_, hwmem⟩, hR⟩
    · dsimp only [bagAdd, bagSingle] at hq
      by_cases hqo : q = o
      · subst q; rcases hskip with rfl | hsc
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
      · rw [ite_eq_right hqo, Nat.zero_add] at hq; exact hrl q hq
    · have hwq := w.objWf q eo (Or.inl heo)
      have hne : q ≠ o := fun heq => by
        subst q; rcases hskip with rfl | hsc
        · exact hwq.1 rfl
        · rw [hsc] at hwq; cases hwq.2.1
      have hb : bagAdd (bagSingle o) roots q = roots q := by
        simp only [bagAdd, bagSingle, ite_eq_right hne, Nat.zero_add]
      rw [hb]; exact hrc q eo heo
  · rw [ite_eq_right hskip]
    rcases hlive with rfl | hsc | ⟨eo, hHo⟩
    · exact absurd (Or.inl rfl) hskip
    · exact absurd (Or.inr hsc) hskip
    · have hmemO : o ∈ w.addrs := (w.domH o).mp ⟨eo, hHo⟩
      have hRcPos : eo.hdr.rc ≠ 0#32 := (w.objWf o eo (Or.inl hHo)).2.2.2.1
      have hObjSep : ∃ Fobj : Mem 64 → Prop,
          (LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆ Fobj) m ∧
          ∀ (m' : Mem 64), (LeanObjHdr.bytesRep.atPtr o (lkIncRcN eo.hdr 1) ⋆ Fobj) m' →
            (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
             lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
             lkHeapObjsMem (st.1.incAtN o 1) w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)
              m' := by
        have hcomb : (lkHeapObjsMem st.1 w.addrs ⋆
            (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
             lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
             lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
          have t : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
          unfold LkDecodeZoneData.mem at t; fperm t
        have go : ∀ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
            addrs.Nodup → o ∈ addrs → (lkHeapObjsMem st.1 addrs ⋆ F0) m →
            ∃ Fobj : Mem 64 → Prop,
              (LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆ Fobj) m ∧
              ∀ m', (LeanObjHdr.bytesRep.atPtr o (lkIncRcN eo.hdr 1) ⋆ Fobj) m' →
                (lkHeapObjsMem (st.1.incAtN o 1) addrs ⋆ F0) m' := by
          intro addrs; induction addrs with
          | nil => intro _ _ hm0; cases hm0
          | cons a as ih =>
            intro F0 hndA hmA h0
            have ⟨haNot, hasNd⟩ := List.nodup_cons.mp hndA
            dsimp only [lkHeapObjsMem] at h0 ⊢
            rcases List.mem_cons.mp hmA with rfl | htl
            · rw [hHo] at h0; dsimp only [LkHeapObj.atPtr] at h0
              have hrestEq : lkHeapObjsMem (st.1.incAtN o 1) as = lkHeapObjsMem st.1 as := by
                have hcongr : ∀ {l : List (BitVec 64)}, o ∉ l →
                    lkHeapObjsMem (st.1.incAtN o 1) l = lkHeapObjsMem st.1 l := by
                  intro l; induction l with
                  | nil => intro _; rfl
                  | cons x xs ihx =>
                    intro hnot
                    have hne : x ≠ o := fun h => hnot (h ▸ List.mem_cons_self)
                    dsimp only [lkHeapObjsMem]
                    rw [show (st.1.incAtN o 1) x = st.1 x by
                          unfold LkHeapMap.incAtN; rw [hHo]; simp [LkHeapMap.insert, hne],
                      ihx fun hx => hnot (List.mem_cons_of_mem _ hx)]
                exact hcongr haNot
              refine ⟨eo.pay.atPtr o eo.cap ⋆ lkHeapObjsMem st.1 as ⋆ F0, by fperm h0,
                fun m' hm' => ?_⟩
              have hSelf : (st.1.incAtN o 1) o = some { eo with hdr := lkIncRcN eo.hdr 1 } := by
                unfold LkHeapMap.incAtN; rw [hHo]; simp [LkHeapMap.insert]
              rw [hSelf, hrestEq]; dsimp only [LkHeapObj.atPtr]; fperm hm'
            · have hne : a ≠ o := fun h => haNot (h ▸ htl)
              cases hma : st.1 a with
              | none =>
                rw [hma] at h0
                obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h0
                obtain ⟨_, _, _, _, hFalse, _⟩ := sep_iff.mp hF
                exact False.elim hFalse
              | some oa =>
                rw [hma] at h0
                obtain ⟨Fobj, h1, h2⟩ := ih (oa.atPtr a ⋆ F0) hasNd htl (by fperm h0)
                refine ⟨Fobj, h1, fun m' hm' => ?_⟩
                have hAeq : (st.1.incAtN o 1) a = some oa := by
                  unfold LkHeapMap.incAtN; rw [hHo]; simp [LkHeapMap.insert, hne, hma]
                rw [hAeq]; have h2' := h2 m' hm'; fperm h2'
        obtain ⟨Fobj, h1, h2⟩ := go w.addrs _ w.nd hmemO hcomb
        exact ⟨Fobj, h1, fun m' hm' => by have t := h2 m' hm'; fperm t⟩
      obtain ⟨Fobj, hmHdr, hReb⟩ := hObjSep
      refine ⟨eo.hdr, Fobj, hmHdr, fun m' hm' => ?_⟩
      let H' := st.1.incAtN o 1
      have hDom' : ∀ p, (∃ x, H' p = some x) ↔ p ∈ w.addrs := by
        intro p; rw [← w.domH p]; unfold H' LkHeapMap.incAtN; rw [hHo]
        by_cases hpo : p = o
        · subst hpo; simp [LkHeapMap.insert, hHo]
        · simp [LkHeapMap.insert, hpo]
      have hEqs : (lkIncRcN eo.hdr 1).tag = eo.hdr.tag ∧
          (lkIncRcN eo.hdr 1).other = eo.hdr.other ∧
          (lkIncRcN eo.hdr 1).csSz = eo.hdr.csSz := by
        unfold lkIncRcN
        split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
      have hLe : st.1 ⊆_heap H' := by
        intro p x _ hx; unfold H' LkHeapMap.incAtN; rw [hHo]
        by_cases hpo : p = o
        · subst hpo; rw [hHo] at hx; cases hx
          exact ⟨{ eo with hdr := lkIncRcN eo.hdr 1 }, by simp [LkHeapMap.insert], rfl,
            hEqs.1, hEqs.2.1, hEqs.2.2⟩
        · exact ⟨x, by simp [LkHeapMap.insert, hpo, hx], rfl, rfl, rfl, rfl⟩
      have hIncRcNe0 : (lkIncRcN eo.hdr 1).rc ≠ 0#32 := by
        unfold lkIncRcN
        have h1 : ¬ (1 = 0 ∨ eo.hdr.rc = 0#32) := fun hc => hc.elim (by decide) hRcPos
        rw [ite_eq_right h1]
        by_cases hlt : eo.hdr.rc.toNat < 2 ^ 31
        · rw [ite_eq_left hlt]
          by_cases hlt1 : eo.hdr.rc.toNat + 1 < 2 ^ 31
          · rw [ite_eq_left hlt1]; intro hz
            have ht := congrArg BitVec.toNat hz
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
          · rw [ite_eq_right hlt1]; exact show lkRcStuckSt ≠ 0#32 by decide
        · rw [ite_eq_right hlt]
          by_cases hle : eo.hdr.rc.toNat ≤ lkRcSticky.toNat
          · rw [ite_eq_left hle]; exact hRcPos
          · rw [ite_eq_right hle]
            by_cases hgt : 1 < eo.hdr.rc.toNat - lkRcSticky.toNat
            · rw [ite_eq_left hgt]; intro hz
              have ht := congrArg BitVec.toNat hz
              have hskPos : 0 < lkRcSticky.toNat := by decide
              have hlt32 : eo.hdr.rc.toNat < 2 ^ 32 := eo.hdr.rc.isLt
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht; omega
            · rw [ite_eq_right hgt]; exact show lkRcSticky ≠ 0#32 by decide
      have hPayWf' : eo.pay.Wf (lkIncRcN eo.hdr 1) eo.cap ∧
          LkObjCsSzWf { eo with hdr := lkIncRcN eo.hdr 1 } := by
        have hw0 := w.objWf o eo (Or.inl hHo)
        refine ⟨?_, fun objs sc hp => by
          dsimp only at hp ⊢; rw [hEqs.2.2]; exact hw0.2.2.2.2.2.2.1 objs sc hp⟩
        cases hpay : eo.pay <;> (
          have h0 := hw0.2.2.2.2.2.1; rw [hpay] at h0
          simpa [LkObjPayload.Wf, hEqs.1, hEqs.2.1] using h0)
      have hMpzIff : ∀ q, (∃ r x lc, (H' r = some x ∨ LkHeapMap.empty r = some x) ∧
            x.pay.mpzBuf? = some (q, lc)) ↔
          (∃ r x lc, (st.1 r = some x ∨ LkHeapMap.empty r = some x) ∧
            x.pay.mpzBuf? = some (q, lc)) := by
        intro q; constructor
        · rintro ⟨r, x, lc, hrx, hmb⟩
          rcases hrx with hHr | hEr
          · unfold H' LkHeapMap.incAtN at hHr; rw [hHo] at hHr
            by_cases hro : r = o
            · subst hro; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hHr
              subst hHr; exact ⟨r, eo, lc, Or.inl hHo, hmb⟩
            · simp only [LkHeapMap.insert, hro, ↓reduceIte] at hHr
              exact ⟨r, x, lc, Or.inl hHr, hmb⟩
          · simp [LkHeapMap.empty] at hEr
        · rintro ⟨r, x, lc, hrx, hmb⟩
          rcases hrx with hHr | hEr
          · by_cases hro : r = o
            · subst hro; rw [hHo] at hHr; cases hHr
              exact ⟨r, { eo with hdr := lkIncRcN eo.hdr 1 }, lc,
                Or.inl (by unfold H' LkHeapMap.incAtN; rw [hHo]; simp [LkHeapMap.insert]), hmb⟩
            · exact ⟨r, x, lc,
                Or.inl (by unfold H' LkHeapMap.incAtN; rw [hHo]; simp [LkHeapMap.insert, hro, hHr]),
                hmb⟩
          · simp [LkHeapMap.empty] at hEr
      let w' : LkDecodeZoneData rt H' LkHeapMap.empty [] st.2 0 AllocMap.empty :=
        { w with
          disjHQ := fun _ => Or.inr rfl, domH := hDom',
          rawDisj := fun q c hqc => by
            have ⟨h1, _, h3, h4⟩ := w.rawDisj q c hqc
            have hqo : q ≠ o := fun h => by subst h; rw [h1] at hHo; cases hHo
            refine ⟨by unfold H' LkHeapMap.incAtN; rw [hHo]; simp [LkHeapMap.insert, hqo, h1],
              rfl, h3, fun r x lc hrx hmb => ?_⟩
            obtain ⟨r', x', lc', hrx', hmb'⟩ := (hMpzIff q).mp ⟨r, x, lc, hrx, hmb⟩
            exact h4 r' x' lc' hrx' hmb',
          objWf := fun q x hqx => by
            rcases hqx with hHq | hEq
            · unfold H' LkHeapMap.incAtN at hHq; rw [hHo] at hHq
              by_cases hqo : q = o
              · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hHq
                subst hHq; have hw0 := w.objWf q eo (Or.inl hHo)
                exact ⟨hw0.1, hw0.2.1, hw0.2.2.1, hIncRcNe0, hw0.2.2.2.2.1,
                  hPayWf'.1, hPayWf'.2, hw0.2.2.2.2.2.2.2⟩
              · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hHq
                exact w.objWf q x (Or.inl hHq)
            · simp [LkHeapMap.empty] at hEq,
          mpzWf := fun q x a s d ls lc hqx hp => by
            rcases hqx with hHq | hEq
            · unfold H' LkHeapMap.incAtN at hHq; rw [hHo] at hHq
              by_cases hqo : q = o
              · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hHq
                subst hHq; exact w.mpzWf q eo a s d ls lc (Or.inl hHo) hp
              · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hHq
                exact w.mpzWf q x a s d ls lc (Or.inl hHq) hp
            · simp [LkHeapMap.empty] at hEq,
          liveDom := fun q => by rw [w.liveDom q, hMpzIff q] }
      have hindEq : ∀ p, internalRefsAux H' p w.addrs = internalRefsAux st.1 p w.addrs := fun p =>
        internalRefsAux_congr_children fun q _ => by
          unfold H' LkHeapMap.incAtN; rw [hHo]
          by_cases hqo : q = o
          · subst hqo; simp [LkHeapMap.insert, hHo]
          · simp [LkHeapMap.insert, hqo]
      have hrl' : ∀ q, 0 < bagAdd (bagSingle o) roots q → LkDecodeLiveAt H' q := by
        intro q hq; dsimp only [bagAdd, bagSingle] at hq
        by_cases hqo : q = o
        · subst hqo; exact Or.inr (Or.inr ⟨{ eo with hdr := lkIncRcN eo.hdr 1 },
            by unfold H' LkHeapMap.incAtN; rw [hHo]; simp [LkHeapMap.insert]⟩)
        · rw [ite_eq_right hqo, Nat.zero_add] at hq
          rcases hrl q hq with rfl | hsc | ⟨x, hx⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · obtain ⟨x', hx', _⟩ := hLe q x trivial hx; exact Or.inr (Or.inr ⟨x', hx'⟩)
      have hnd' : LkDecodeNoDangling H' := by
        intro q x hHq c hc
        have hc0 : LkDecodeLiveAt st.1 c := by
          unfold H' LkHeapMap.incAtN at hHq; rw [hHo] at hHq
          by_cases hqo : q = o
          · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hHq
            subst hHq; exact hnd q eo hHo c hc
          · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hHq; exact hnd q x hHq c hc
        rcases hc0 with rfl | hsc | ⟨y, hy⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · obtain ⟨y', hy', _⟩ := hLe c y trivial hy; exact Or.inr (Or.inr ⟨y', hy'⟩)
      have hrc' : LkDecodeRcCons H' w.addrs (bagAdd (bagSingle o) roots) := by
        intro q x hHq; rw [hindEq q]; unfold H' LkHeapMap.incAtN at hHq; rw [hHo] at hHq
        by_cases hqo : q = o
        · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hHq; subst hHq
          simp only [bagAdd, bagSingle, ↓reduceIte]
          rcases hrc q eo hHo with hsk | ⟨heq, hpos, hlt⟩
          · left; unfold lkIncRcN
            rw [hsk, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
            exact hsk
          · unfold lkIncRcN
            have h1 : ¬ (1 = 0 ∨ eo.hdr.rc = 0#32) := fun hc => hc.elim (by decide) hRcPos
            rw [ite_eq_right h1, ite_eq_left hlt]
            by_cases hlt1 : eo.hdr.rc.toNat + 1 < 2 ^ 31
            · rw [ite_eq_left hlt1]; right; dsimp only
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [ite_eq_right hlt1]; exact Or.inl rfl
        · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hHq
          simp only [bagAdd, bagSingle, ite_eq_right hqo, Nat.zero_add]
          exact hrc q x hHq
      have hDenMono : ∀ q v, lkDecodeModel.den st q v → lkDecodeModel.den (H', st.2) q v :=
        fun _ _ hd => lkDecodeDenNz_mono_on hLe.to_on (heapClosed_true st.1) trivial hd
      have hm1' := hReb m' hm'
      have hmPack : (w'.mem ⋆ R) m' := by unfold LkDecodeZoneData.mem; dsimp only [w']; fperm hm1'
      exact hk (H', st.2) m' ⟨fun q v _ hd => hDenMono q v hd, fun _ _ _ hl => hl⟩ hDenMono hLe
        (sep_mono (fun _ hw => ⟨w', hrl', hnd', hrc', hw⟩) hmPack)

/-! ## 2. Exact Pure Table Preservation Laws (`Rehash`, `InsertSlot`, `Erase`) -/

/-- Filter keeping only occupied (`LK_SLOT_USED`) slots in an `LkEnv` slot array. -/
@[expose] def sfEnvUsedSlots (slots : List LkEnvSlot) : List LkEnvSlot :=
  slots.filter fun s => (s.state &&& 3#64) == 1#64

private theorem bagOfEnvSlots_eq_usedFilter :
    ∀ ss : List LkEnvSlot, bagOfEnvSlots ss = bagOfEnvSlots (sfEnvUsedSlots ss)
  | [] => rfl
  | s :: ss => by
    have ih := bagOfEnvSlots_eq_usedFilter ss
    unfold sfEnvUsedSlots at ih ⊢; simp only [List.filter_cons, bagOfEnvSlots]
    by_cases h1 : (s.state &&& 3#64) = 1#64
    · simp only [beq_iff_eq, h1, ↓reduceIte, bagOfEnvSlots]; rw [ih]
    · simp only [beq_iff_eq, h1, ↓reduceIte]; exact ih

private theorem bagOfEnvSlots_perm {l1 l2 : List LkEnvSlot} (hp : List.Perm l1 l2) :
    bagOfEnvSlots l1 = bagOfEnvSlots l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [bagOfEnvSlots, ih]
  | swap x y l =>
    funext q; simp only [bagOfEnvSlots]
    by_cases hx : (x.state &&& 3#64) = 1#64 <;> by_cases hy : (y.state &&& 3#64) = 1#64 <;>
      simp [hx, hy, bagAdd]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sfEnvUsedSlots_set_unused :
    ∀ (slots : List LkEnvSlot) (i : Nat) (s : LkEnvSlot) (hi : i < slots.length),
      ((slots[i]'hi).state &&& 3#64) ≠ 1#64 → (s.state &&& 3#64) = 1#64 →
      List.Perm (sfEnvUsedSlots (slots.set i s)) (s :: sfEnvUsedSlots slots)
  | [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, s, _, hnu, hu => by
    simp only [List.getElem_cons_zero] at hnu
    simp only [List.set_cons_zero, sfEnvUsedSlots, List.filter_cons, beq_iff_eq, hu, hnu,
      ↓reduceIte]
    exact List.Perm.refl _
  | x :: xs, k + 1, s, hi, hnu, hu => by
    simp only [List.getElem_cons_succ] at hnu
    have ih := sfEnvUsedSlots_set_unused xs k s (Nat.lt_of_succ_lt_succ hi) hnu hu
    simp only [List.set_cons_succ, sfEnvUsedSlots, List.filter_cons]
    by_cases hx : (x.state &&& 3#64) = 1#64
    · simp only [beq_iff_eq, hx, ↓reduceIte]
      exact (ih.cons x).trans (List.Perm.swap _ _ _)
    · simp only [beq_iff_eq, hx, ↓reduceIte]; exact ih

private theorem lkEnvRehashInsertOne_finds_slot {slots : List LkEnvSlot} {cap : BitVec 64}
    (hcap0 : cap ≠ 0#64) (hpow : (cap &&& (cap - 1#64)) = 0#64) (hlen : slots.length = cap.toNat)
    (hlt : lkEnvCountUsed slots < cap.toNat) (s : LkEnvSlot) (hsU : (s.state &&& 3#64) = 1#64)
    (hpwf : LkEnvProbeWf slots) :
    ∃ (i : Nat) (hi : i < slots.length),
      ((slots[i]'hi).state &&& 3#64) ≠ 1#64 ∧
      lkEnvRehashInsertOne slots (cap - 1#64) s (s.hash &&& (cap - 1#64)) cap.toNat =
        slots.set i s := by
  have h1 := lkEnvRehashInsertOne_props hcap0 hpow hlen (hlen.symm ▸ hlt) hsU hpwf
  have go : ∀ (fuel : Nat) (idx : BitVec 64),
      lkEnvCountUsed (lkEnvRehashInsertOne slots (cap - 1#64) s idx fuel) =
        lkEnvCountUsed slots + 1 →
      ∃ (i : Nat) (hi : i < slots.length),
        ((slots[i]'hi).state &&& 3#64) ≠ 1#64 ∧
        lkEnvRehashInsertOne slots (cap - 1#64) s idx fuel = slots.set i s := by
    intro fuel; induction fuel with
    | zero => intro idx h; dsimp only [lkEnvRehashInsertOne] at h; omega
    | succ f ih =>
      intro idx h; dsimp only [lkEnvRehashInsertOne] at h ⊢
      cases hget : slots[idx.toNat]? with
      | none => rw [hget] at h; dsimp only at h; omega
      | some cur =>
        rw [hget] at h; dsimp only at h ⊢
        by_cases hu : (cur.state &&& 3#64) = 1#64
        · rw [ite_eq_left hu] at h ⊢; exact ih _ h
        · rw [ite_eq_right hu] at h ⊢
          have hi : idx.toNat < slots.length := by
            cases Nat.lt_or_ge idx.toNat slots.length with
            | inl hlt0 => exact hlt0
            | inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget
          have hcur : slots[idx.toNat]'hi = cur := by
            rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget; exact hget
          exact ⟨idx.toNat, hi, hcur ▸ hu, rfl⟩
  exact go cap.toNat (s.hash &&& (cap - 1#64)) h1.2.1

/-- Exact `List.Perm` of occupied (`USED`) slots across `lkEnvRehashFold`! -/
theorem lkEnvRehashFold_usedPerm {newCap : BitVec 64} {oldSlots : List LkEnvSlot}
    (hnc0 : newCap ≠ 0#64) (hpow : (newCap &&& (newCap - 1#64)) = 0#64)
    (hlt : lkEnvCountUsed oldSlots < newCap.toNat) :
    List.Perm
      (sfEnvUsedSlots (lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty)
        oldSlots))
      (sfEnvUsedSlots oldSlots) := by
  have hGen : ∀ (rest acc : List LkEnvSlot),
      acc.length = newCap.toNat →
      lkEnvCountUsed acc + lkEnvCountUsed rest < newCap.toNat →
      LkEnvProbeWf acc →
      List.Perm (sfEnvUsedSlots (lkEnvRehashFold newCap acc rest))
        (sfEnvUsedSlots acc ++ sfEnvUsedSlots rest) := by
    intro rest; induction rest with
    | nil => intro acc _ _ _; simp [lkEnvRehashFold, sfEnvUsedSlots]
    | cons s ss ih =>
      intro acc hlen hsum hpwf; dsimp only [lkEnvRehashFold]
      by_cases hu : (s.state &&& 3#64) = 1#64
      · rw [ite_eq_left hu]
        have hcs : lkEnvCountUsed (s :: ss) = lkEnvCountUsed ss + 1 := by
          simp [lkEnvCountUsed, hu]
        obtain ⟨i, hi, hnu, heq⟩ :=
          lkEnvRehashInsertOne_finds_slot hnc0 hpow hlen (by omega) s hu hpwf
        have hp1 : List.Perm (sfEnvUsedSlots (lkEnvRehashInsertOne acc (newCap - 1#64) s
            (s.hash &&& (newCap - 1#64)) newCap.toNat)) (s :: sfEnvUsedSlots acc) := by
          rw [heq]; exact sfEnvUsedSlots_set_unused acc i s hi hnu hu
        have h1p := lkEnvRehashInsertOne_props hnc0 hpow hlen (by omega) hu hpwf
        have hp2 := ih _ (h1p.1.trans hlen) (by omega) h1p.2.2.1
        have hfilt : sfEnvUsedSlots (s :: ss) = s :: sfEnvUsedSlots ss := by
          simp [sfEnvUsedSlots, hu]
        rw [hfilt]
        exact hp2.trans ((hp1.append_right _).trans (by
          simpa using (List.perm_middle (l₁ := sfEnvUsedSlots acc) (l₂ := sfEnvUsedSlots ss)
            (a := s)).symm))
      · rw [ite_eq_right hu]
        have hcs : lkEnvCountUsed (s :: ss) = lkEnvCountUsed ss := by
          simp [lkEnvCountUsed, hu]
        have hfilt : sfEnvUsedSlots (s :: ss) = sfEnvUsedSlots ss := by
          simp [sfEnvUsedSlots, hu]
        rw [hfilt]; exact ih acc hlen (by omega) hpwf
  have hEmpUsed : sfEnvUsedSlots (List.replicate newCap.toNat LkEnvSlot.empty) = [] := by
    induction newCap.toNat with
    | zero => rfl
    | succ k ih =>
      simp only [sfEnvUsedSlots, List.replicate_succ, List.filter_cons, LkEnvSlot.empty] at ih ⊢
      exact ih
  have hEmpCnt : lkEnvCountUsed (List.replicate newCap.toNat LkEnvSlot.empty) = 0 := by
    unfold lkEnvCountUsed; rw [List.countP_eq_length_filter]
    exact congrArg List.length hEmpUsed
  have hp := hGen oldSlots (List.replicate newCap.toNat LkEnvSlot.empty) List.length_replicate
    (by omega) (lkEnvProbeWf_replicate_empty _)
  simpa [hEmpUsed] using hp

/-- Exact root-bag conservation across `lkEnvRehashFold`! -/
theorem lkEnvRehashFold_bag_eq {newCap : BitVec 64} {oldSlots : List LkEnvSlot}
    (hnc0 : newCap ≠ 0#64) (hpow : (newCap &&& (newCap - 1#64)) = 0#64)
    (hlt : lkEnvCountUsed oldSlots < newCap.toNat) :
    bagOfEnvSlots (lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) oldSlots) =
      bagOfEnvSlots oldSlots := by
  rw [bagOfEnvSlots_eq_usedFilter, bagOfEnvSlots_eq_usedFilter oldSlots]
  exact bagOfEnvSlots_perm (lkEnvRehashFold_usedPerm hnc0 hpow hlt)

/-- Zero tombstones after `lkEnvRehashFold`! -/
theorem lkEnvRehashFold_tombs_zero {newCap : BitVec 64} {oldSlots : List LkEnvSlot} :
    lkEnvCountTombs (lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty)
      oldSlots) = 0 := by
  have hNoTomb : ∀ xs : List LkEnvSlot,
      (∀ s ∈ xs, (s.state &&& 3#64) ≠ 2#64) → lkEnvCountTombs xs = 0 := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro h; simp only [lkEnvCountTombs, List.countP_cons, beq_iff_eq,
        h x List.mem_cons_self, ↓reduceIte]
      exact ih fun s hs => h s (List.mem_cons_of_mem _ hs)
  refine hNoTomb _ ?_
  have hIns : ∀ (slots : List LkEnvSlot) (mask idx : BitVec 64) (s : LkEnvSlot) (fuel : Nat),
      (s.state &&& 3#64) = 1#64 → (∀ e ∈ slots, (e.state &&& 3#64) ≠ 2#64) →
      ∀ e ∈ lkEnvRehashInsertOne slots mask s idx fuel, (e.state &&& 3#64) ≠ 2#64 := by
    intro slots mask idx s fuel hsU hbase
    induction fuel generalizing idx with
    | zero => exact hbase
    | succ f ih =>
      intro e he; unfold lkEnvRehashInsertOne at he
      cases hget : slots[idx.toNat]? with
      | none => rw [hget] at he; exact hbase e he
      | some cur =>
        rw [hget] at he; dsimp only at he
        by_cases hu : (cur.state &&& 3#64) = 1#64
        · rw [ite_eq_left hu] at he; exact ih _ e he
        · rw [ite_eq_right hu] at he
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
          rw [List.length_set] at hj
          by_cases hji : j = idx.toNat
          · subst hji; rw [List.getElem_set_self, hsU]; decide
          · rw [List.getElem_set_ne (Ne.symm hji)]; exact hbase _ (List.getElem_mem hj)
  have hFold : ∀ (rest acc : List LkEnvSlot),
      (∀ e ∈ acc, (e.state &&& 3#64) ≠ 2#64) →
      ∀ e ∈ lkEnvRehashFold newCap acc rest, (e.state &&& 3#64) ≠ 2#64 := by
    intro rest; induction rest with
    | nil => intro acc h; exact h
    | cons s ss ih =>
      intro acc h e he; dsimp only [lkEnvRehashFold] at he
      by_cases hu : (s.state &&& 3#64) = 1#64
      · rw [ite_eq_left hu] at he; exact ih _ (hIns acc _ _ s _ hu h) e he
      · rw [ite_eq_right hu] at he; exact ih acc h e he
  exact hFold oldSlots _ fun e he => by rw [List.mem_replicate] at he; rw [he.2]; decide

/-- Key uniqueness preserved by `lkEnvRehashFold` (via `sfEnvUsedSlots` `List.Perm`!) -/
theorem lkEnvRehashFold_keyUniq {H : LkHeapMap} {newCap : BitVec 64} {oldSlots : List LkEnvSlot}
    (hnc0 : newCap ≠ 0#64) (hpow : (newCap &&& (newCap - 1#64)) = 0#64)
    (hlt : lkEnvCountUsed oldSlots < newCap.toNat)
    (huniq : ∀ (i j : Nat) (hi : i < oldSlots.length) (hj : j < oldSlots.length),
      ((oldSlots[i]'hi).state &&& 3#64) = 1#64 → ((oldSlots[j]'hj).state &&& 3#64) = 1#64 →
      ∀ nm, LiveNameIn H (oldSlots[i]'hi).name nm →
        LiveNameIn H (oldSlots[j]'hj).name nm → i = j) :
    let res := lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) oldSlots
    ∀ (i j : Nat) (hi : i < res.length) (hj : j < res.length),
      ((res[i]'hi).state &&& 3#64) = 1#64 → ((res[j]'hj).state &&& 3#64) = 1#64 →
      ∀ nm, LiveNameIn H (res[i]'hi).name nm → LiveNameIn H (res[j]'hj).name nm → i = j := by
  intro res
  have hPw : ∀ xs : List LkEnvSlot,
      (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
        ((xs[i]'hi).state &&& 3#64) = 1#64 → ((xs[j]'hj).state &&& 3#64) = 1#64 →
        ∀ nm, LiveNameIn H (xs[i]'hi).name nm → LiveNameIn H (xs[j]'hj).name nm → i = j) ↔
      (sfEnvUsedSlots xs).Pairwise (fun a b => ∀ nm, LiveNameIn H a.name nm →
        LiveNameIn H b.name nm → False) := by
    intro xs; induction xs with
    | nil =>
      constructor
      · intro _; exact List.Pairwise.nil
      · intro _ _ _ hi; cases hi
    | cons x tl ih =>
      simp only [sfEnvUsedSlots, List.filter_cons]
      by_cases hx : (x.state &&& 3#64) = 1#64
      · simp only [beq_iff_eq, hx, ↓reduceIte, List.pairwise_cons]
        constructor
        · intro hu
          refine ⟨fun b hb nm hnx hnb => ?_, (ih.mp fun i j hi hj hui huj nm hni hnj =>
            Nat.succ.inj (hu (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
              hui huj nm hni hnj))⟩
          obtain ⟨hbMem, hbU⟩ := List.mem_filter.mp hb
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbMem
          exact absurd (hu 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) hx
            (beq_iff_eq.mp hbU) nm hnx hnb) (by omega)
        · rintro ⟨hhead, htl⟩ i j hi hj hui huj nm hni hnj
          cases i with
          | zero =>
            cases j with
            | zero => rfl
            | succ j' =>
              have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
              have hmem : (tl[j']'hj') ∈ sfEnvUsedSlots tl :=
                List.mem_filter.mpr ⟨List.getElem_mem hj', beq_iff_eq.mpr huj⟩
              exact False.elim (hhead _ hmem nm hni hnj)
          | succ i' =>
            cases j with
            | zero =>
              have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
              have hmem : (tl[i']'hi') ∈ sfEnvUsedSlots tl :=
                List.mem_filter.mpr ⟨List.getElem_mem hi', beq_iff_eq.mpr hui⟩
              exact False.elim (hhead _ hmem nm hnj hni)
            | succ j' =>
              exact congrArg Nat.succ (ih.mpr htl i' j' (Nat.lt_of_succ_lt_succ hi)
                (Nat.lt_of_succ_lt_succ hj) hui huj nm hni hnj)
      · simp only [beq_iff_eq, hx, ↓reduceIte]
        constructor
        · intro hu; exact ih.mp fun i j hi hj hui huj nm hni hnj =>
            Nat.succ.inj (hu (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
              hui huj nm hni hnj)
        · intro htl i j hi hj hui huj nm hni hnj
          cases i with
          | zero => exact absurd hui hx
          | succ i' =>
            cases j with
            | zero => exact absurd huj hx
            | succ j' =>
              exact congrArg Nat.succ (ih.mpr htl i' j' (Nat.lt_of_succ_lt_succ hi)
                (Nat.lt_of_succ_lt_succ hj) hui huj nm hni hnj)
  have hsym : ∀ a b : LkEnvSlot,
      (∀ nm, LiveNameIn H a.name nm → LiveNameIn H b.name nm → False) →
      (∀ nm, LiveNameIn H b.name nm → LiveNameIn H a.name nm → False) :=
    fun _ _ h nm h1 h2 => h nm h2 h1
  have hpPerm := (lkEnvRehashFold_usedPerm hnc0 hpow hlt).symm
  exact (hPw res).mpr ((List.Perm.pairwise_iff (fun {a b} => hsym a b) hpPerm).mp
    ((hPw oldSlots).mp huniq))

/-- Tombstone & root-bag update laws for `lkEnvFindInsertSlot`! -/
theorem lkEnvFindInsertSlot_tombs_and_bag {slots : List LkEnvSlot}
    {cap name h cinfo dst : BitVec 64} {reusedTomb : Bool}
    (hcap0 : cap ≠ 0#64) (_hpow : (cap &&& (cap - 1#64)) = 0#64) (hlen : slots.length = cap.toNat)
    (hfind : lkEnvFindInsertSlot slots (cap - 1#64) (h &&& (cap - 1#64)) cap cap cap.toNat =
      some (dst, reusedTomb)) :
    let sNew : LkEnvSlot := ⟨name, h, cinfo, 1#64⟩
    let slots' := slots.set dst.toNat sNew
    ∃ hdst : dst.toNat < slots.length,
      (reusedTomb = true →
        ((slots[dst.toNat]'hdst).state &&& 3#64) = 2#64 ∧
        0 < lkEnvCountTombs slots ∧
        lkEnvCountTombs slots' = lkEnvCountTombs slots - 1) ∧
      (reusedTomb = false →
        ((slots[dst.toNat]'hdst).state &&& 3#64) = 0#64 ∧
        lkEnvCountTombs slots' = lkEnvCountTombs slots) ∧
      bagOfEnvSlots slots' = bagAdd (bagSingle name) (bagAdd (bagSingle cinfo)
        (bagOfEnvSlots slots)) := by
  have haux : ∀ (fuel : Nat) (idx ft : BitVec 64),
      (ft = cap ∨
        ∃ hft : ft.toNat < slots.length, ((slots[ft.toNat]'hft).state &&& 3#64) = 2#64) →
      lkEnvFindInsertSlot slots (cap - 1#64) idx cap ft fuel = some (dst, reusedTomb) →
      ∃ hdst : dst.toNat < slots.length,
        ((reusedTomb = true ∧ ((slots[dst.toNat]'hdst).state &&& 3#64) = 2#64) ∨
         (reusedTomb = false ∧ ((slots[dst.toNat]'hdst).state &&& 3#64) = 0#64)) := by
    intro fuel; induction fuel with
    | zero =>
      intro idx ft hft hf; dsimp only [lkEnvFindInsertSlot] at hf
      by_cases hlt : ft.toNat < cap.toNat
      · rw [ite_eq_left hlt] at hf
        rcases Prod.mk.inj (Option.some.inj hf) with ⟨rfl, rfl⟩
        rcases hft with rfl | ⟨hft', hst2⟩
        · omega
        · exact ⟨hft', Or.inl ⟨rfl, hst2⟩⟩
      · rw [ite_eq_right hlt] at hf; cases hf
    | succ f ih =>
      intro idx ft hft hf; dsimp only [lkEnvFindInsertSlot] at hf
      cases hget : slots[idx.toNat]? with
      | none => rw [hget] at hf; cases hf
      | some cur =>
        rw [hget] at hf; dsimp only at hf
        have hi : idx.toNat < slots.length := by
          cases Nat.lt_or_ge idx.toNat slots.length with
          | inl hlt0 => exact hlt0
          | inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget
        have hcur : slots[idx.toNat]'hi = cur := by
          rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget; exact hget
        by_cases h0 : (cur.state &&& 3#64) = 0#64
        · rw [ite_eq_left h0] at hf
          by_cases hlt : ft.toNat < cap.toNat
          · rw [ite_eq_left hlt] at hf
            rcases Prod.mk.inj (Option.some.inj hf) with ⟨rfl, rfl⟩
            rcases hft with rfl | ⟨hft', hst2⟩
            · omega
            · exact ⟨hft', Or.inl ⟨rfl, hst2⟩⟩
          · rw [ite_eq_right hlt] at hf
            rcases Prod.mk.inj (Option.some.inj hf) with ⟨rfl, rfl⟩
            exact ⟨hi, Or.inr ⟨rfl, hcur ▸ h0⟩⟩
        · rw [ite_eq_right h0] at hf
          have hft' : (if (cur.state &&& 3#64) = 2#64 ∧ ft = cap then idx else ft) = cap ∨
              ∃ hft0 : (if (cur.state &&& 3#64) = 2#64 ∧ ft = cap then idx else ft).toNat <
                slots.length,
                ((slots[(if (cur.state &&& 3#64) = 2#64 ∧ ft = cap then idx else ft).toNat]'hft0
                  ).state &&& 3#64) = 2#64 := by
            by_cases hc : (cur.state &&& 3#64) = 2#64 ∧ ft = cap
            · rw [ite_eq_left hc]; exact Or.inr ⟨hi, hcur ▸ hc.1⟩
            · rw [ite_eq_right hc]; exact hft
          exact ih _ _ hft' hf
  obtain ⟨hdst, hst⟩ := haux cap.toNat (h &&& (cap - 1#64)) cap (Or.inl rfl) hfind
  have hnu : ((slots[dst.toNat]'hdst).state &&& 3#64) ≠ 1#64 := by
    rcases hst with ⟨_, h2⟩ | ⟨_, h0⟩
    · rw [h2]; decide
    · rw [h0]; decide
  have h1u : ((⟨name, h, cinfo, 1#64⟩ : LkEnvSlot).state &&& 3#64) = 1#64 :=
    show (1#64 &&& 3#64 : BitVec 64) = 1#64 by decide
  have hbag : bagOfEnvSlots (slots.set dst.toNat ⟨name, h, cinfo, 1#64⟩) =
      bagAdd (bagSingle name) (bagAdd (bagSingle cinfo) (bagOfEnvSlots slots)) := by
    rw [bagOfEnvSlots_eq_usedFilter,
      bagOfEnvSlots_perm (sfEnvUsedSlots_set_unused slots dst.toNat ⟨name, h, cinfo, 1#64⟩
        hdst hnu h1u)]
    simp only [bagOfEnvSlots, h1u, ↓reduceIte]
    rw [← bagOfEnvSlots_eq_usedFilter]
  have hCountTombSet : ∀ (xs : List LkEnvSlot) (i : Nat) (hi : i < xs.length),
      ∀ (sNew : LkEnvSlot), (sNew.state &&& 3#64) = 1#64 →
        (((xs[i]'hi).state &&& 3#64) = 2#64 →
          0 < lkEnvCountTombs xs ∧ lkEnvCountTombs (xs.set i sNew) = lkEnvCountTombs xs - 1) ∧
        (((xs[i]'hi).state &&& 3#64) = 0#64 →
          lkEnvCountTombs (xs.set i sNew) = lkEnvCountTombs xs) := by
    intro xs; induction xs with
    | nil => intro _ hi; cases hi
    | cons x tl ih =>
      intro i hi sNew hsU
      have h12 : (1#64 : BitVec 64) ≠ 2#64 := by decide
      have h02 : (0#64 : BitVec 64) ≠ 2#64 := by decide
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.set_cons_zero, lkEnvCountTombs, List.countP_cons,
          beq_iff_eq, hsU, h12, ↓reduceIte]
        exact ⟨fun h2 => by simp only [h2, ↓reduceIte]; omega,
               fun h0 => by simp only [h0, h02, ↓reduceIte]⟩
      | succ k =>
        have hk : k < tl.length := Nat.lt_of_succ_lt_succ hi
        have ⟨h2k, h0k⟩ := ih k hk sNew hsU
        simp only [List.getElem_cons_succ, List.set_cons_succ, lkEnvCountTombs,
          List.countP_cons] at h2k h0k ⊢
        refine ⟨fun h2 => ?_, fun h0 => ?_⟩
        · have ⟨hp, he⟩ := h2k h2; by_cases hx2 : ((x.state &&& 3#64) == 2#64) = true <;>
            · simp only [hx2, ↓reduceIte] at *; omega
        · have he := h0k h0; by_cases hx2 : ((x.state &&& 3#64) == 2#64) = true <;>
            · simp only [hx2, ↓reduceIte] at *; omega
  have ⟨hT2, hT0⟩ := hCountTombSet slots dst.toNat hdst ⟨name, h, cinfo, 1#64⟩ h1u
  refine ⟨hdst, fun ht => ?_, fun hf => ?_, hbag⟩
  · rcases hst with ⟨_, h2⟩ | ⟨hc, _⟩
    · exact ⟨h2, hT2 h2⟩
    · rw [ht] at hc; cases hc
  · rcases hst with ⟨hc, _⟩ | ⟨_, h0⟩
    · rw [hf] at hc; cases hc
    · exact ⟨h0, hT0 h0⟩

/-- Exact preservation laws for tombstoning occupied slot `j` in `lk_env_erase`! -/
theorem lkEnvEraseSlot_props {slots : List LkEnvSlot} {j : Nat} (hj : j < slots.length)
    (hu : ((slots[j]'hj).state &&& 3#64) = 1#64) (hpwf : LkEnvProbeWf slots) :
    let slots' := slots.set j LkEnvSlot.tomb
    slots'.length = slots.length ∧
    0 < lkEnvCountUsed slots ∧
    lkEnvCountUsed slots' = lkEnvCountUsed slots - 1 ∧
    lkEnvCountTombs slots' = lkEnvCountTombs slots + 1 ∧
    LkEnvProbeWf slots' ∧
    bagOfEnvSlots slots =
      bagAdd (bagSingle (slots[j]'hj).name)
        (bagAdd (bagSingle (slots[j]'hj).cinfo) (bagOfEnvSlots slots')) := by
  intro slots'
  have h12 : (1#64 : BitVec 64) ≠ 2#64 := by decide
  have h21 : (2#64 : BitVec 64) ≠ 1#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  have hCnt : ∀ (xs : List LkEnvSlot) (k : Nat) (hk : k < xs.length),
      ((xs[k]'hk).state &&& 3#64) = 1#64 →
      0 < lkEnvCountUsed xs ∧
      lkEnvCountUsed (xs.set k LkEnvSlot.tomb) = lkEnvCountUsed xs - 1 ∧
      lkEnvCountTombs (xs.set k LkEnvSlot.tomb) = lkEnvCountTombs xs + 1 ∧
      bagOfEnvSlots xs =
        bagAdd (bagSingle (xs[k]'hk).name)
          (bagAdd (bagSingle (xs[k]'hk).cinfo) (bagOfEnvSlots (xs.set k LkEnvSlot.tomb))) := by
    intro xs; induction xs with
    | nil => intro _ hk; cases hk
    | cons x tl ih =>
      intro k hk hku
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hku
        simp only [List.getElem_cons_zero, List.set_cons_zero, lkEnvCountUsed, lkEnvCountTombs,
          List.countP_cons, bagOfEnvSlots, LkEnvSlot.tomb, beq_iff_eq, hku,
          show (2#64 &&& 3#64 : BitVec 64) = 2#64 by decide, h12, h21, ↓reduceIte]
        exact ⟨by omega, by omega, trivial, trivial⟩
      | succ k' =>
        have hk' : k' < tl.length := Nat.lt_of_succ_lt_succ hk
        have ⟨hpos, hcu, hct, hbg⟩ := ih k' hk' hku
        simp only [List.getElem_cons_succ, List.set_cons_succ, lkEnvCountUsed, lkEnvCountTombs,
          List.countP_cons, bagOfEnvSlots] at hpos hcu hct hbg ⊢
        refine ⟨by split <;> omega, by split <;> omega, by split <;> omega, ?_⟩
        by_cases hx : (x.state &&& 3#64) = 1#64
        · rw [ite_eq_left hx, ite_eq_left hx, hbg]; funext q; dsimp only [bagAdd]; omega
        · rw [ite_eq_right hx, ite_eq_right hx, hbg]
  have ⟨hpos, hcu, hct, hbg⟩ := hCnt slots j hj hu
  have hpwf' : LkEnvProbeWf slots' := by
    intro i hi hui; dsimp only; intro d hd
    have hi0 : i < slots.length := by simpa [slots'] using hi
    have hij : i ≠ j := fun heq => by
      subst heq; simp only [slots', List.getElem_set_self, LkEnvSlot.tomb,
        show (2#64 &&& 3#64 : BitVec 64) = 2#64 by decide] at hui
      exact h21 hui
    have hgi : slots'[i]'hi = slots[i]'hi0 := by
      simp only [slots', List.getElem_set_ne (Ne.symm hij)]
    have hui0 : ((slots[i]'hi0).state &&& 3#64) = 1#64 := hgi ▸ hui
    have hlen' : slots'.length = slots.length := List.length_set
    have hd0 : d < probeDist slots.length ((slots[i]'hi0).hash.toNat % slots.length) i := by
      simpa only [hlen', hgi] using hd
    have hne0 := hpwf i hi0 hui0 d hd0
    let idx := ((slots'[i]'hi).hash.toNat % slots'.length + d) % slots'.length
    have hidxEq : idx = ((slots[i]'hi0).hash.toNat % slots.length + d) % slots.length := by
      simp only [idx, hlen', hgi]
    have hidxLt' : idx < slots'.length := Nat.mod_lt _ (by omega)
    have hidxLt : idx < slots.length := by omega
    by_cases hidxj : idx = j
    · change ((slots'[idx]'hidxLt').state &&& 3#64) ≠ 0#64
      simp only [slots', hidxj, List.getElem_set_self, LkEnvSlot.tomb,
        show (2#64 &&& 3#64 : BitVec 64) = 2#64 by decide]
      exact h20
    · change ((slots'[idx]'hidxLt').state &&& 3#64) ≠ 0#64
      have hget : slots'[idx]'hidxLt' = slots[idx]'hidxLt := by
        simp only [slots', List.getElem_set_ne (Ne.symm hidxj)]
      rw [hget]; simpa only [hidxEq] using hne0
  exact ⟨List.length_set, hpos, hcu, hct, hpwf', hbg⟩

/-- Completeness of `lkEnvFindSlot`: if `lkEnvFindSlot` returns `none` on an `LkEnvProbeWf` table,
then NO occupied slot in `slots` has name `qnm`! -/
theorem lkEnvFindSlot_none_not_in {H : LkHeapMap} {slots : List LkEnvSlot}
    {kns : Nat → Option LkName} {cap : BitVec 64} {qnm : LkName}
    (hcap0 : cap ≠ 0#64) (hpow : (cap &&& (cap - 1#64)) = 0#64) (hsl : slots.length = cap.toNat)
    (hpwf : LkEnvProbeWf slots)
    (hsnd : ∀ s ∈ slots, (s.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName), LiveNameIn H s.name nm ∧ s.hash = nm.hash)
    (hkns : ∀ (i : Nat) (hi : i < slots.length), ((slots[i]'hi).state &&& 3#64) = 1#64 →
      ∃ nm, kns i = some nm ∧ LiveNameIn H (slots[i]'hi).name nm)
    (hwfH : LkHeapWf H)
    (hNone : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
      (qnm.hash &&& (cap - 1#64)) cap.toNat = none) :
    ∀ s ∈ slots, (s.state &&& 3#64) = 1#64 → ¬ LiveNameIn H s.name qnm := by
  intro s hs hu hLive
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨nm0, hnm0, hh0⟩ := hsnd (slots[j]'hj) (List.getElem_mem hj) hu
  have hnmEq : nm0 = qnm := liveNameIn_func hwfH hnm0 hLive
  subst hnmEq
  obtain ⟨nm1, hk1, hnm1⟩ := hkns j hj hu
  have hnm1Eq : nm1 = nm0 := liveNameIn_func hwfH hnm1 hnm0
  subst hnm1Eq
  have hcapPos : 0 < cap.toNat := by
    by_cases h0 : cap.toNat = 0; · exact absurd (BitVec.eq_of_toNat_eq h0) hcap0
    · omega
  let start := nm1.hash.toNat % cap.toNat
  let dist := probeDist cap.toNat start j
  have hdistLt : dist < cap.toNat := Nat.mod_lt _ hcapPos
  have hwalk : ∀ (d : Nat) (hd : d ≤ dist) (idx : BitVec 64),
      idx.toNat = (start + (dist - d)) % cap.toNat →
      lkEnvFindSlot slots kns nm1.hash nm1 (cap - 1#64) idx (cap.toNat - (dist - d)) = none →
      False := by
    intro d; induction d with
    | zero =>
      intro _ idx hidx hfn
      have hidxJ : idx.toNat = j := by
        rw [hidx, Nat.sub_zero]; dsimp only [dist, probeDist]
        have hjlt : j < cap.toNat := by omega
        have hslt : start < cap.toNat := Nat.mod_lt _ hcapPos
        generalize start = st0 at hslt ⊢
        rw [Nat.mod_eq_of_lt hslt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show st0 + (j + cap.toNat - st0) = j + cap.toNat by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
      obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cap.toNat - dist ≠ 0)
      rw [Nat.sub_zero, hf'] at hfn; dsimp only [lkEnvFindSlot] at hfn
      rw [hidxJ, List.getElem?_eq_getElem hj] at hfn; dsimp only at hfn
      have hne0 : ((slots[j]'hj).state &&& 3#64) ≠ 0#64 := by rw [hu]; decide
      rw [ite_eq_right hne0, ite_eq_left ⟨hu, hh0, hk1⟩] at hfn; cases hfn
    | succ d' ih =>
      intro hd idx hidx hfn
      obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero
        (by omega : cap.toNat - (dist - (d' + 1)) ≠ 0)
      rw [hf'] at hfn; dsimp only [lkEnvFindSlot] at hfn
      have hilt : idx.toNat < slots.length := by rw [hsl, hidx]; exact Nat.mod_lt _ hcapPos
      rw [List.getElem?_eq_getElem hilt] at hfn; dsimp only at hfn
      have hne0 : ((slots[idx.toNat]'hilt).state &&& 3#64) ≠ 0#64 := by
        have hdistEq :
            probeDist slots.length ((slots[j]'hj).hash.toNat % slots.length) j = dist := by
          simp only [dist, start, hsl, hh0]
        have hp := hpwf j hj hu (dist - (d' + 1)) (by rw [hdistEq]; omega)
        have hEqIdx : idx.toNat = ((slots[j]'hj).hash.toNat % slots.length + (dist - (d' + 1))) %
            slots.length := by rw [hidx, hsl, hh0]
        simpa only [hEqIdx] using hp
      rw [ite_eq_right hne0] at hfn
      by_cases hhit : ((slots[idx.toNat]'hilt).state &&& 3#64) = 1#64 ∧
          (slots[idx.toNat]'hilt).hash = nm1.hash ∧ kns idx.toNat = some nm1
      · rw [ite_eq_left hhit] at hfn; cases hfn
      · rw [ite_eq_right hhit] at hfn
        have hnext : ((idx + 1#64) &&& (cap - 1#64)).toNat = (start + (dist - d')) % cap.toNat := by
          have hidxLtCap : idx.toNat < cap.toNat := by rw [← hsl]; exact hilt
          have hlt64 : idx.toNat + 1 < 2 ^ 64 := by have := cap.isLt; omega
          have h1 : ((idx + 1#64) &&& (cap - 1#64)).toNat = (idx.toNat + 1) % cap.toNat := by
            rw [bv64_and_mask_eq_mod hcap0 hpow, BitVec.toNat_add,
              show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt64]
          rw [h1, hidx, Nat.mod_add_mod,
            show start + (dist - (d' + 1)) + 1 = start + (dist - d') by omega]
        exact ih (by omega) ((idx + 1#64) &&& (cap - 1#64)) hnext
          (by rwa [show cap.toNat - (dist - d') = f' by omega])
  exact hwalk dist (Nat.le_refl _) (nm1.hash &&& (cap - 1#64))
    (by
      rw [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hcapPos)]
      exact bv64_and_mask_eq_mod hcap0 hpow)
    (by simpa [Nat.sub_self] using hNone)

/-! ## 3. Real Compiled C0 `sfCanonΓL1` Lifters (`lk_env_*` & Accessors) -/

/-- Full-freeing `lk_env_erase` spec backed by `lkDecExtOrDecodeSpec` (supports freeing `rc = 1`
entries even with coexisting live `ext` raw blocks `ab`, `decls`, `envRaw`, `stRaw`, `ctx`, `ops`!).
-/
@[expose] def lkEnvEraseExtSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, env, name, ()) m Q _ =>
    if env = 0#64 ∨ name = 0#64 then Q (0#32, ()) m
    else
      ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
        (R : Mem 64 → Prop),
        if cap = 0#64 ∨ es = 0#64 then
          (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m ∧ Q (0#32, ()) m
        else
          ∃ (slots : List LkEnvSlot) (kns : Nat → Option LkName) (qnm : LkName),
            (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
            slots.length = cap.toNat ∧
            (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
             lkEnvSlots es slots ⋆ R) m ∧
            UpNameAt m name qnm ∧ LkEnvSlotsMeta m slots kns ∧
            match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
                (qnm.hash &&& (cap - 1#64)) cap.toNat with
            | none => Q (0#32, ()) m
            | some j =>
              let qi' :=
                if ((slots[j]!).state &&& 0x0000000100000000#64) ≠ 0#64 then qi &&& 1#32
                else qi &&& 0x101#32
              ∀ m1,
                (lkEnvFullMem env es cap (len - 1#64) (tombs + 1#64) qi' tl (ver + 1#64)
                  upEnv upGen ⋆ lkEnvSlots es (slots.set j LkEnvSlot.tomb) ⋆ R) m1 →
                lkDecReachSpec (rt, (slots[j]!).name, ()) m1
                  (fun _ m2 =>
                    lkDecReachSpec (rt, (slots[j]!).cinfo, ()) m2
                      (fun _ m3 => Q (1#32, ()) m3) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)

theorem lkEnvEraseExtSpec_mono : SfSpecMono lkEnvEraseExtSpec := by
  rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkEnvEraseExtSpec] at h ⊢
  by_cases hbad : env = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hbad] at h ⊢; rcases h with ⟨es, cap, len, tombs, qi, tl, ver, up, gen, R, hbr⟩
  refine ⟨es, cap, len, tombs, qi, tl, ver, up, gen, R, ?_⟩
  by_cases he : cap = 0#64 ∨ es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
  rw [ite_eq_right he] at hbr ⊢; rcases hbr with ⟨slots, kns, qnm, h1, h2, h3, h4, h5, h6, hres⟩
  refine ⟨slots, kns, qnm, h1, h2, h3, h4, h5, h6, ?_⟩
  cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
      (qnm.hash &&& (cap - 1#64)) cap.toNat with
  | none => rw [hfs] at hres; exact hi _ _ hres
  | some j =>
    rw [hfs] at hres; intro m1 hm1
    exact lkDecReachSpec_mono _ _ _ _ _ _ (hres m1 hm1) fun _ _ h2 =>
      lkDecReachSpec_mono _ _ _ _ _ _ h2 fun _ _ h3 => hi _ _ h3

theorem lk_env_erase_ext_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec) :
    ∀ xs m Q X, lkEnvEraseExtSpec xs m Q X → Func.wp Γ lk_env_erase.body xs m Q X := by
  dsimp [lk_env_erase]; rintro ⟨rt, pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_erase_body; dsimp only [lkEnvEraseExtSpec] at hspec
  by_cases hbad : env = 0#64 ∨ name = 0#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases he0 : env = 0#64
      · subst he0; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨he0, hn0⟩ := not_or.mp hbad
    clear hbad
    rcases hspec with ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩
    by_cases hemp : cap = 0#64 ∨ es = 0#64
    · rw [ite_eq_left hemp] at hbr; rcases hbr with ⟨hm, hQ⟩
      unfold lkEnvFullMem lkEnvStructMem at hm
      rcases hemp with rfl | rfl
      · sym => fsteps
      · by_cases hc0 : cap = 0#64
        · subst hc0; sym => fsteps
        · sym => fsteps
    · rw [ite_eq_right hemp] at hbr
      have ⟨hcap0, hes0⟩ := not_or.mp hemp
      clear hemp
      rcases hbr with ⟨slots, kns, qnm, hpow, hclt, hslen, hm, hQnm, hMeta, hRes⟩
      have hmUnf := hm; unfold lkEnvFullMem lkEnvStructMem at hmUnf
      sym => fsteps_nogrp; ftactic =>
        clear hmUnf he0 hn0
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
        refine lkNameHashSpec_of_upName hQnm ?_
        let mask := cap - 1#64
        let h0 := qnm.hash
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
            (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
            (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat ∧
              lkEnvFindSlot slots kns h0 qnm mask s.1 (cap.toNat - s.2.toNat) =
                lkEnvFindSlot slots kns h0 qnm mask (h0 &&& mask) cap.toNat)
            (fun _ => Eq m) emp
            (fun _L hL => hL (h0 &&& mask, 0#64) m
              ⟨bv64_and_mask_lt hcap0 hpow, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
            fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle, hpr⟩ hm1 ih => ?_
          rw [sep_emp] at hm1; subst hm1
          dsimp only [Blocks.get] at hilt hsle hpr ⊢
          by_cases hslt : step.toNat < cap.toNat
          · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
            have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
            have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hm32 : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) :=
              bv64_mul32_eq_e1 idx (by omega)
            have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
            have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
                lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                (lkEnvSlots es (slots.take idx.toNat) ⋆
                 lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                   (slots.drop (idx.toNat + 1)) ⋆ R)) m := by
              rw [hm32]; rw [hsp] at hm; framecalc using hm
            clear hsp
            unfold LkEnvSlot.atPtr lkEnvFullMem lkEnvStructMem at hmSlot
            let curS := slots[idx.toNat]'(by omega)
            rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
            rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
            by_cases hst0 : (curS.state &&& 3#64) = 0#64
            · rw [ite_eq_left hst0] at hpr; rw [← hpr] at hRes; dsimp only at hRes
              clear ih; sym => fsteps
            · rw [ite_eq_right hst0] at hpr
              by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0
              · rcases hst1 with ⟨hs1eq, hheq⟩
                obtain ⟨knm, hknSome, _, hKnAt⟩ := hMeta idx.toNat (by omega) hs1eq
                by_cases hptrEq : curS.name = name
                · have hnmEq : knm = qnm := upNameAt_det (hptrEq ▸ hKnAt) hQnm
                  subst hnmEq
                  rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                  simp only [List.getElem!_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                    Option.getD_some] at hRes
                  by_cases hcl : (curS.state &&& 0x0000000100000000#64) ≠ 0#64
                  · rw [ite_eq_left hcl] at hRes
                    sym => fsteps; ftactic =>
                      rename_i m2 hm2
                      have hdec1 := hRes m2 (by
                        rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                        unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                        rw [← hm32]; framecalc using hm2)
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecReachSpec_mono _ _ _ _ _ _ hdec1 fun _ m3 hdec2 => ?_
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecReachSpec_mono _ _ _ _ _ _ hdec2 fun _ m4 hq => ?_
                        clear ih; sym => fsteps
                  · rw [ite_eq_right hcl] at hRes
                    have hcl0 : (curS.state &&& 0x0000000100000000#64) = 0#64 :=
                      Classical.not_not.mp hcl
                    sym => fsteps; ftactic =>
                      rename_i m2 hm2
                      have hdec1 := hRes m2 (by
                        rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                        unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                        rw [← hm32]; framecalc using hm2)
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecReachSpec_mono _ _ _ _ _ _ hdec1 fun _ m3 hdec2 => ?_
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecReachSpec_mono _ _ _ _ _ _ hdec2 fun _ m4 hq => ?_
                        clear ih; sym => fsteps
                · sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
                    refine ⟨knm, qnm, hKnAt, hQnm, ?_⟩
                    by_cases hnmEq : knm = qnm
                    · subst hnmEq; simp only [↓reduceIte]
                      rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                      simp only [List.getElem!_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                        Option.getD_some] at hRes
                      by_cases hcl : (curS.state &&& 0x0000000100000000#64) ≠ 0#64
                      · rw [ite_eq_left hcl] at hRes
                        sym => fsteps; ftactic =>
                          rename_i m2 hm2
                          have hdec1 := hRes m2 (by
                            rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                            unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                            rw [← hm32]; framecalc using hm2)
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkDecReachSpec_mono _ _ _ _ _ _ hdec1 fun _ m3 hdec2 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            refine lkDecReachSpec_mono _ _ _ _ _ _ hdec2 fun _ m4 hq => ?_
                            clear ih; sym => fsteps
                      · rw [ite_eq_right hcl] at hRes
                        have hcl0 : (curS.state &&& 0x0000000100000000#64) = 0#64 :=
                          Classical.not_not.mp hcl
                        sym => fsteps; ftactic =>
                          rename_i m2 hm2
                          have hdec1 := hRes m2 (by
                            rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                            unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                            rw [← hm32]; framecalc using hm2)
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkDecReachSpec_mono _ _ _ _ _ _ hdec1 fun _ m3 hdec2 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            refine lkDecReachSpec_mono _ _ _ _ _ _ hdec2 fun _ m4 hq => ?_
                            clear ih; sym => fsteps
                    · rw [ite_eq_right hnmEq]
                      have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                          kns idx.toNat = some qnm) := by
                        rintro ⟨_, _, hs⟩; rw [hknSome] at hs
                        exact hnmEq (Option.some.inj hs)
                      rw [ite_eq_right hneS] at hpr
                      have hgo := ih ((idx + 1#64) &&& mask, step + 1#64) m
                        (by dsimp only; rw [hs1]; omega)
                        ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                          by dsimp only; rwa [hs1]⟩ (by rw [sep_emp])
                      clear ih; sym => fsteps
              · have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                    kns idx.toNat = some qnm) := fun ⟨a, b, _⟩ => hst1 ⟨a, b⟩
                rw [ite_eq_right hneS] at hpr
                have hgo := ih ((idx + 1#64) &&& mask, step + 1#64) m
                  (by dsimp only; rw [hs1]; omega)
                  ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                    by dsimp only; rwa [hs1]⟩ (by rw [sep_emp])
                clear ih
                by_cases hs1' : (curS.state &&& 3#64) = 1#64
                · have hneH : curS.hash ≠ h0 := fun hh => hst1 ⟨hs1', hh⟩
                  sym => fsteps
                · sym => fsteps
          · have hult : step.ult cap = false := by simp [BitVec.ult]; omega
            have hrem0 : cap.toNat - step.toNat = 0 := by omega
            rw [hrem0] at hpr; dsimp only [lkEnvFindSlot] at hpr
            rw [← hpr] at hRes; dsimp only at hRes; clear ih; sym => fsteps

theorem sfCanonΓL1_has_env_erase_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_erase" lkEnvEraseExtSpec := by
  have hO : List.Sublist [lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_dec") rfl
  have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_e1 (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_dec, lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hEnv : List.Sublist [lk_env_erase] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_env_erase") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_name_hash, lk_name_eq])
    (f := lk_env_erase) (lkEnvCore_sub_rtCoreEnv_e1 hCore hEnv) (by t_kernel_rfl)
    lk_env_erase_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_erase_ext_wp _ (sfCanonΓL1_has_name_hash ro hnd)
      (sfCanonΓL1_has_name_eq_ro ro hnd) (sfCanonΓL1_has_dec_reach ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_env_find_raw_local (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_find_raw" lkSfEnvFindLocalSpec := by
  have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_e1 (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hEnv : List.Sublist [{ lk_sf_env_find_local with name := "lk_env_find_raw" }]
      lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_env_find_raw") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq])
    (f := { lk_sf_env_find_local with name := "lk_env_find_raw" })
    (lkEnvCore_sub_rtCoreEnv_e1 hCore hEnv) (by t_kernel_rfl)
    lk_sf_env_find_local_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_env_find_local_wp _ (sfCanonΓL1_has_name_hash ro hnd)
      (sfCanonΓL1_has_name_eq_ro ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_env_contains_local (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_contains" lkSfEnvContainsLocalSpec := by
  have hEnv : List.Sublist [{ lk_sf_env_find_local with name := "lk_env_find_raw" },
      lk_env_contains] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_e1 (fun f =>
      f.name == "lk_env_find_raw" || f.name == "lk_env_contains") rfl
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [{ lk_sf_env_find_local with name := "lk_env_find_raw" }])
    (f := lk_env_contains) (by simpa using lkEnvCore_sub_rtCoreEnv_e1 (List.nil_sublist _) hEnv)
    (by t_kernel_rfl) lk_env_contains_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => by
      dsimp [lk_env_contains]; rcases xs with ⟨pool, env, name, ⟨⟩⟩
      unfold Func.wp lk_env_contains_body; dsimp only [lkSfEnvContainsLocalSpec] at hs
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply sfCanonΓL1_has_env_find_raw_local ro hnd
        dsimp only [vals, Arg.val]
        refine lkSfEnvFindLocalSpec_mono _ _ _ _ _ _ hs fun ⟨ci, ⟨⟩⟩ m' hq => ?_
        by_cases h0 : ci = 0#64
        · subst h0; simp only [not_true_eq_false, ↓reduceIte] at hq; sym => fsteps
        · rw [ite_eq_left h0] at hq; sym => fsteps)

/-- Local-only `lk_env_add_const` spec (`lk_sf_env_insert_core_local(..., 0#32)`). -/
@[expose] def lkSfEnvAddConstLocalSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, ci, ()) m Q X =>
    lkSfEnvInsertCoreLocalSpec (rt, pool, env, ci, 0#32, ()) m Q X

theorem lkSfEnvInsertCoreLocalSpec_mono : SfSpecMono lkSfEnvInsertCoreLocalSpec := by
  rintro ⟨rt, pool, env, ci, ow, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfEnvInsertCoreLocalSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ ci = 0#64 ∨ isTaggedScalar ci = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCinfoKindSpec_mono h fun ⟨kind, ⟨⟩⟩ m0 h0 => ?_
  by_cases hk : kind.toNat > 7
  · rw [ite_eq_left hk] at h0 ⊢; exact hi _ _ h0
  rw [ite_eq_right hk] at h0 ⊢
  have hCvalM : SfSpecMono (lkCinfoCValFieldSpec 0) := by
    rintro ⟨ci0, ⟨⟩⟩ mx K1 K2 _ _ ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hq⟩ himp
    exact ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, himp _ _ hq⟩
  refine hCvalM _ _ _ _ _ _ h0 fun ⟨name, ⟨⟩⟩ m1 h1 => ?_
  by_cases hn : name = 0#64
  · rw [ite_eq_left hn] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hn] at h1 ⊢
  rcases h1 with ⟨qnm, hqnm, es, cap, len, tombs, qi, tl, ver, up, gen, slots, R, hm1, hbr⟩
  refine ⟨qnm, hqnm, es, cap, len, tombs, qi, tl, ver, up, gen, slots, R, hm1, ?_⟩
  have hRehM : SfSpecMono lkEnvRehashSpec := by
    rintro ⟨mh, ev, nc, ⟨⟩⟩ mx K1 K2 _ _ ⟨oe, oc, le, tb, q0, t0, v0, u0, g0, Rx, hb0⟩ himp
    refine ⟨oe, oc, le, tb, q0, t0, v0, u0, g0, Rx, ?_⟩
    by_cases hbd : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
        0x04000000 < nc.toNat ∨ nc.toNat ≤ le.toNat
    · rw [ite_eq_left hbd] at hb0 ⊢; exact ⟨hb0.1, himp _ _ hb0.2⟩
    · rw [ite_eq_right hbd] at hb0 ⊢
      rcases hb0 with ⟨rg, lv, os, oa, hok, hmx, hoom, hpost⟩
      exact ⟨rg, lv, os, oa, hok, hmx, fun m1 h1 h2 => himp _ _ (hoom m1 h1 h2),
        fun ne rg' na m1 h1 h2 h3 h4 h5 h6 h7 h8 =>
          himp _ _ (hpost ne rg' na m1 h1 h2 h3 h4 h5 h6 h7 h8)⟩
  have hSlotM : SfSpecMono lkEnvInsertSlotSpec := by
    rintro ⟨ev, nm0, hh0, ci0, ⟨⟩⟩ mx K1 K2 _ _
      ⟨e0, c0, l0, t0, q0, tl0, v0, u0, g0, sl0, R0, h1, h2, h3, h4, h5, h6⟩ himp
    refine ⟨e0, c0, l0, t0, q0, tl0, v0, u0, g0, sl0, R0, h1, h2, h3, h4, h5, ?_⟩
    cases hfi : lkEnvFindInsertSlot sl0 (c0 - 1#64) (hh0 &&& (c0 - 1#64)) c0 c0 c0.toNat with
    | none => rw [hfi] at h6; exact himp _ _ h6
    | some pr =>
      rw [hfi] at h6; intro m0 hm0
      exact lkIncSpec_mono (h6 m0 hm0) fun () _ h7 =>
        lkIncSpec_mono h7 fun () _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => himp _ _ (hk2 m3 hm3)⟩
  have hWrapM : ∀ mX (k : lkSfEnvInsertSlotWrap env ci name qnm.hash ow mX Q1),
      lkSfEnvInsertSlotWrap env ci name qnm.hash ow mX Q2 := fun mX k => by
    dsimp only [lkSfEnvInsertSlotWrap] at k ⊢
    by_cases how : ow = 0#32
    · rw [ite_eq_left how] at k ⊢; exact hSlotM _ _ _ _ _ _ k hi
    · rw [ite_eq_right how] at k ⊢
      rcases k with ⟨qi0, Rq, hmq, hkq⟩
      exact ⟨qi0, Rq, hmq, fun m' hm' => hSlotM _ _ _ _ _ _ (hkq m' hm') hi⟩
  have hAfterM : ∀ mX (k : lkSfEnvInsertAfterLocalSpec rt env ci name qnm.hash ow cap len tombs
      mX Q1), lkSfEnvInsertAfterLocalSpec rt env ci name qnm.hash ow cap len tombs mX Q2 :=
    fun mX k => by
      dsimp only [lkSfEnvInsertAfterLocalSpec] at k ⊢
      by_cases hc0 : cap = 0#64
      · rw [ite_eq_left hc0] at k ⊢
        refine hRehM _ _ _ _ _ _ k fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
        by_cases ho : ok = 0#64
        · rw [ite_eq_left ho] at h2 ⊢; exact hi _ _ h2
        · rw [ite_eq_right ho] at h2 ⊢; exact hWrapM m2 h2
      · rw [ite_eq_right hc0] at k ⊢
        by_cases hre : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true
        · rw [ite_eq_left hre] at k ⊢
          refine hRehM _ _ _ _ _ _ k fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
          by_cases ho : ok = 0#64
          · rw [ite_eq_left ho] at h2 ⊢; exact hi _ _ h2
          · rw [ite_eq_right ho] at h2 ⊢; exact hWrapM m2 h2
        · rw [ite_eq_right hre] at k ⊢; exact hWrapM mX k
  by_cases hne : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hne] at hbr ⊢
    rcases hbr with ⟨kns, h1, h2, h3, h4, hfs⟩
    refine ⟨kns, h1, h2, h3, h4, ?_⟩
    cases hfd : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
        (qnm.hash &&& (cap - 1#64)) cap.toNat with
    | none => rw [hfd] at hfs; exact hAfterM m1 hfs
    | some j =>
      rw [hfd] at hfs; dsimp only at hfs ⊢; by_cases how : ow = 0#32
      · rw [ite_eq_left how] at hfs ⊢; exact hi _ _ hfs
      · rw [ite_eq_right how] at hfs ⊢
        exact lkIncSpec_mono hfs fun () _ h2 =>
          lkIncSpec_mono h2 fun () _ ⟨h3a, h3b⟩ =>
            ⟨h3a, fun m4 hm4 => lkDecCoreSpec_mono_env (h3b m4 hm4) fun _ _ h5 =>
              lkDecCoreSpec_mono_env h5 fun _ _ h6 => hi _ _ h6⟩
  · rw [ite_eq_right hne] at hbr ⊢; exact hAfterM m1 hbr

theorem lkSfEnvAddConstLocalSpec_mono : SfSpecMono lkSfEnvAddConstLocalSpec :=
  fun ⟨rt, pool, env, ci, ⟨⟩⟩ m Q1 Q2 X1 X2 h hi =>
    lkSfEnvInsertCoreLocalSpec_mono (rt, pool, env, ci, 0#32, ()) m Q1 Q2 X1 X2 h hi

theorem sfCanonΓL1_has_env_insert_core_local (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_insert_core" lkSfEnvInsertCoreLocalSpec := by
  have hO : List.Sublist [lk_inc, lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_e1 (fun f => f.name == "lk_inc" || f.name == "lk_dec") rfl
  have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_e1 (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_inc, lk_dec, lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hDecl : List.Sublist [lk_cinfo_kind, lk_cinfo_name] lkDecl_fns :=
    list_sublist_of_filter_eq_e1 (fun f =>
      f.name == "lk_cinfo_kind" || f.name == "lk_cinfo_name") rfl
  have hEnv : List.Sublist [lk_env_rehash, lk_env_insert_slot,
      { lk_sf_env_insert_core_local with name := "lk_env_insert_core" }] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_e1 (fun f =>
      f.name == "lk_env_rehash" || f.name == "lk_env_insert_slot" ||
      f.name == "lk_env_insert_core") rfl
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_dec, lk_name_hash, lk_name_eq, lk_cinfo_kind, lk_cinfo_name,
      lk_env_rehash, lk_env_insert_slot])
    (f := { lk_sf_env_insert_core_local with name := "lk_env_insert_core" })
    (by simpa [List.append_assoc] using lkCoreDeclEnv_sub_rtCoreEnv_e1 hCore hDecl hEnv)
    (by t_kernel_rfl) lk_sf_env_insert_core_local_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_sf_env_insert_core_local_wp _
        (FullWpL1Env.sfCanonΓL1_has_cinfo_kind ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_cinfo_name ro hnd)
        (sfCanonΓL1_has_name_hash ro hnd)
        (sfCanonΓL1_has_name_eq_ro ro hnd)
        (sfCanonΓL1_has_inc ro hnd)
        (sfCanonΓL1_has_dec_core ro hnd)
        (sfCanonΓL1_has_env_rehash ro hnd)
        (sfCanonΓL1_has_env_insert_slot ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_env_add_const_local (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_const" lkSfEnvAddConstLocalSpec := by
  have hEnv : List.Sublist [{ lk_sf_env_insert_core_local with name := "lk_env_insert_core" },
      lk_env_add_const] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_e1 (fun f =>
      f.name == "lk_env_insert_core" || f.name == "lk_env_add_const") rfl
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [{ lk_sf_env_insert_core_local with name := "lk_env_insert_core" }])
    (f := lk_env_add_const)
    (by simpa using lkEnvCore_sub_rtCoreEnv_e1 (List.nil_sublist _) hEnv)
    (by t_kernel_rfl) lk_env_add_const_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => by
      dsimp [lk_env_add_const]; rcases xs with ⟨rt, pool, env, ci, ⟨⟩⟩
      unfold Func.wp lk_env_add_const_body
      apply wp_call_of_spec; apply sfCanonΓL1_has_env_insert_core_local ro hnd; exact hs)

theorem sfCanonΓL1_has_env_invalidate_clean (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_invalidate_clean" lkEnvInvalidateCleanSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_env_invalidate_clean)
    (lkStd3Flags_sub_rtCoreEnv_e1
      (list_sublist_of_filter_eq_e1 (·.name == "lk_env_invalidate_clean") rfl))
    (by t_kernel_rfl) lk_env_invalidate_clean_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_env_invalidate_clean_wp _ xs m Q _ hs)

theorem sfCanonΓL1_has_ax_val_is_unsafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8) := by
  have hO : List.Sublist [lk_ctor_get_uint8] lkObj_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_ctor_get_uint8") rfl
  have hCore : List.Sublist [lk_ctor_get_uint8] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hDecl : List.Sublist [lk_ax_val_is_unsafe] lkDecl_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_ax_val_is_unsafe") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get_uint8]) (f := lk_ax_val_is_unsafe)
    (by simpa using lkCoreDeclEnv_sub_rtCoreEnv_e1 hCore hDecl (List.nil_sublist _))
    (by t_kernel_rfl) lk_ax_val_is_unsafe_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_ax_val_is_unsafe_wp _ (sfCanonΓL1_has_ctor_get_u8 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_thm_val_value (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_thm_val_value" (lkFieldGetSpec 1) := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_ctor_get] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hDecl : List.Sublist [lk_thm_val_value] lkDecl_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_thm_val_value") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_thm_val_value)
    (by simpa using lkCoreDeclEnv_sub_rtCoreEnv_e1 hCore hDecl (List.nil_sublist _))
    (by t_kernel_rfl) lk_thm_val_value_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_thm_val_value_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_opaque_val_value (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_opaque_val_value" (lkFieldGetSpec 1) := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_ctor_get] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hDecl : List.Sublist [lk_opaque_val_value] lkDecl_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_opaque_val_value") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_opaque_val_value)
    (by simpa using lkCoreDeclEnv_sub_rtCoreEnv_e1 hCore hDecl (List.nil_sublist _))
    (by t_kernel_rfl) lk_opaque_val_value_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_opaque_val_value_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_list_head (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_head" lkListHeadSpec := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_ctor_get") rfl
  have hLv : List.Sublist [lk_list_head] lkLevel_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_list_head") rfl
  have hCore : List.Sublist [lk_ctor_get, lk_list_head] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hLv
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_list_head)
    (by simpa using lkEnvCore_sub_rtCoreEnv_e1 hCore (List.nil_sublist _))
    (by t_kernel_rfl) lk_list_head_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_list_head_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_list_tail (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_tail" lkListTailSpec := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_ctor_get") rfl
  have hLv : List.Sublist [lk_list_tail] lkLevel_fns :=
    list_sublist_of_filter_eq_e1 (·.name == "lk_list_tail") rfl
  have hCore : List.Sublist [lk_ctor_get, lk_list_tail] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hLv
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get]) (f := lk_list_tail)
    (by simpa using lkEnvCore_sub_rtCoreEnv_e1 hCore (List.nil_sublist _))
    (by t_kernel_rfl) lk_list_tail_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_list_tail_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) xs m Q _ hs)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkDecodeInv_liveName_to_upNameAt
#assert_std3 sfSafeEnvInv_to_slotsMeta
#assert_std3 lkDecodeInv_inc_live
#assert_std3 sfEnvUsedSlots
#assert_std3 lkEnvRehashFold_usedPerm
#assert_std3 lkEnvRehashFold_bag_eq
#assert_std3 lkEnvRehashFold_tombs_zero
#assert_std3 lkEnvRehashFold_keyUniq
#assert_std3 lkEnvFindInsertSlot_tombs_and_bag
#assert_std3 lkEnvEraseSlot_props
#assert_std3 lkEnvFindSlot_none_not_in
#assert_std3 lkEnvEraseExtSpec
#assert_std3 lkEnvEraseExtSpec_mono
#assert_std3 lk_env_erase_ext_wp
#assert_std3 sfCanonΓL1_has_env_erase_ext
#assert_std3 sfCanonΓL1_has_env_find_raw_local
#assert_std3 sfCanonΓL1_has_env_contains_local
#assert_std3 lkSfEnvAddConstLocalSpec
#assert_std3 lkSfEnvInsertCoreLocalSpec_mono
#assert_std3 lkSfEnvAddConstLocalSpec_mono
#assert_std3 sfCanonΓL1_has_env_insert_core_local
#assert_std3 sfCanonΓL1_has_env_add_const_local
#assert_std3 sfCanonΓL1_has_env_invalidate_clean
#assert_std3 sfCanonΓL1_has_ax_val_is_unsafe
#assert_std3 sfCanonΓL1_has_thm_val_value
#assert_std3 sfCanonΓL1_has_opaque_val_value
#assert_std3 sfCanonΓL1_has_list_head
#assert_std3 sfCanonΓL1_has_list_tail

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
