/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanAx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# General Compiled-C0 `Std3CleanCache` Table, Name & Level WPs
(`SingleFile/UnivArenaSnapWpClean`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
`100%` `#assert_std3`) compiled-C0 FrameCalc WPs lifted into `sfCanonΓL1 lkSfRtLiveMod ro`
for arbitrary power-of-2 `LkEnv` hash tables (`cap = 0` or `0 < cap < 2^59`) and arbitrary live
`LkName`/`LkLevel`/`LkConstInfo` objects (`0` `LkHeapMpzBounded`, `0` `Sort 0/1` restriction):
- `sfLocalEnvLiveTable`, `sfEnvTableInFrame`,
- `lk_env_find_entry_state`, `lk_env_is_entry_clean`, `lk_env_set_entry_clean`
  (`LkEnvCleanBitDelta`),
- `lk_sc_env_find_local`, `lk_sc_name_in_list`, `lk_sc_name_ok`, `lk_sc_name_list_ok`,
  `lk_sc_cinfo_names_ok`,
- `lk_sc_level_closed`, `lk_sc_level_list_closed`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpClean

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
  hiding sfCanonΓL1_has_obj_tag sfCanonΓL1_has_ctor_get
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanAx
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpClean leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

private theorem list_sub_filt_cl {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs = ys.filter p) : List.Sublist xs ys := by
  rw [h]; exact List.filter_sublist

private theorem scCache_sub_rtCoreEnv {core fl ax ck : List Fn}
    (hCore : List.Sublist core lkCoreFullMod.fns)
    (hFl : List.Sublist fl lkStd3CleanFlags_fns)
    (hAx : List.Sublist ax lkStd3CleanAxiom_fns)
    (hCk : List.Sublist ck lkStd3CleanCheck_fns) :
    List.Sublist (core ++ ((fl ++ ax) ++ ck)) lkSfRtCoreEnv_fns := by
  have hSc : List.Sublist ((fl ++ ax) ++ ck) lkStd3CleanCache_fns := by
    dsimp only [lkStd3CleanCache_fns]; exact (hFl.append hAx).append hCk
  have hPre : List.Sublist core
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns) :=
    ((hCore.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_left _ _)
  dsimp only [lkSfRtCoreEnv_fns]
  exact (hPre.append hSc).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))))

private theorem bv64_mul32_eq_cl (i : BitVec 64) (hi : i.toNat * 32 < 2 ^ 64) :
    i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

private theorem bv64_and_mask_lt_cl {h cap : BitVec 64} (hc : cap ≠ 0#64)
    (hpow : (cap &&& (cap - 1#64)) = 0#64) :
    (h &&& (cap - 1#64)).toNat < cap.toNat :=
  bv64_and_mask_lt hc hpow

private theorem bytes_scalarToBytes64_eq_cell64_cl (a v : BitVec 64) :
    bytes a (scalarToBytes i64 v) = cell64 a v := rfl

private theorem mkNameHash_live {rt p : BitVec 64} {H : LkHeapMap} {nm : LkName} {m : Mem 64}
    {K : Post [i64]} (hinv : LkLiveHeapInv rt H m) (hn : LiveNameIn H p nm)
    (hK : ∀ h : BitVec 64, K (h, ()) m) :
    lkNameHashSpec (p, ()) m K (fun _ _ _ _ => False) := by
  dsimp only [lkNameHashSpec]
  cases nm with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hn; subst hn
    rw [ite_eq_left (by decide)]; exact hK _
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, _, _⟩
    obtain ⟨_, F, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [show 8 + [pp, sp].length * 8 = 24 from rfl, bytes_scalarToBytes64_eq_cell64_cl] at hmC
    rw [ite_eq_right (by simp [hc.2.1])]
    exact ⟨(LkName.str pre bs).hash, _, by fperm hmC, hK _⟩
  | num pre k =>
    rcases hn with ⟨pp, np, hc, _, _⟩
    obtain ⟨_, F, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [show 8 + [pp, np].length * 8 = 24 from rfl, bytes_scalarToBytes64_eq_cell64_cl] at hmC
    rw [ite_eq_right (by simp [hc.2.1])]
    exact ⟨(LkName.num pre k).hash, _, by fperm hmC, hK _⟩

private theorem liveName_ne0_cl {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (hn : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [LiveNameIn, LkName.Realizes] at hn; subst hn; decide
  | str _ _ => rcases hn with ⟨_, _, hc, _, _⟩; exact hc.1
  | num _ _ => rcases hn with ⟨_, _, hc, _, _⟩; exact hc.1

private theorem liveList_step_cl {α : Type} {Rel : α → BitVec 64 → Prop}
    {rt p : BitVec 64} {H : LkHeapMap} {xs : List α} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hl : LkListRealizes H LkPersistMap.empty Rel xs p) :
    (xs = [] ∧ p = 1#64) ∨
    (∃ hd tl hp tp hdr Rh R0 R1,
      xs = hd :: tl ∧ p ≠ 0#64 ∧ isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
      hdr.tag = 1#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
      (cell64 (p + 8#64) hp ⋆ R0) m ∧ (cell64 (p + 16#64) tp ⋆ R1) m ∧
      Rel hd hp ∧ LkListRealizes H LkPersistMap.empty Rel tl tp) := by
  cases xs with
  | nil => exact Or.inl ⟨rfl, hl⟩
  | cons hd tl =>
    rcases hl with ⟨hp, tp, hc, hhd, htl⟩
    obtain ⟨hdr, F, ht, _, _, hmC⟩ := liveCtor_sep hinv hc
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    exact Or.inr ⟨hd, tl, hp, tp, hdr, _, R0, R1, rfl, hc.1, hc.2.1,
      (isTaggedScalar_false_iff_and1_eq p).mp hc.2.1, BitVec.eq_of_toNat_eq ht, by fperm hmC,
      by simpa using hR0, by simpa [show 8 + 1 * 8 = 16 by decide] using hR1, hhd, htl⟩

private theorem array64_focus1_cl {stk : BitVec 64} {ws : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < ws.length) (hfit : ws.length * 8 < 2 ^ 64)
    (hm : (array64 stk ws ⋆ R) m) :
    (cell64 (stk + i * (8 : BitVec 64)) (ws[i.toNat]'hi) ⋆
      (array64 stk (ws.take i.toNat) ⋆
       array64 (stk + i * (8 : BitVec 64) + 8#64) (ws.drop (i.toNat + 1)) ⋆ R)) m := by
  have hsp : ws = ws.take i.toNat ++ (ws[i.toNat]'hi :: ws.drop (i.toNat + 1)) := by
    have h0 := (List.take_append_drop i.toNat ws).symm
    rw [List.drop_eq_getElem_cons hi] at h0; exact h0
  have htl : (ws.take i.toNat).length = i.toNat := by rw [List.length_take]; omega
  have hsh : BitVec.ofNat 64 (8 * i.toNat) = i * (8 : BitVec 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show ((8 : BitVec 64)).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsp, array64_append, htl, hsh, array64_cons] at hm
  fperm hm

private theorem list_set_eq_take_cons_drop_cl {α : Type _} :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length →
      xs.set i v = xs.take i ++ (v :: xs.drop (i + 1))
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | x :: xs, i + 1, v, hi =>
    congrArg (x :: ·) (list_set_eq_take_cons_drop_cl xs i v (Nat.lt_of_succ_lt_succ hi))

private theorem array64_unfocus1_cl {stk v : BitVec 64} {ws : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < ws.length) (hfit : ws.length * 8 < 2 ^ 64)
    (hm : (cell64 (stk + i * (8 : BitVec 64)) v ⋆
      (array64 stk (ws.take i.toNat) ⋆
       array64 (stk + i * (8 : BitVec 64) + 8#64) (ws.drop (i.toNat + 1)) ⋆ R)) m) :
    (array64 stk (ws.set i.toNat v) ⋆ R) m := by
  have hsp : ws.set i.toNat v = ws.take i.toNat ++ (v :: ws.drop (i.toNat + 1)) :=
    list_set_eq_take_cons_drop_cl ws i.toNat v hi
  have htl : (ws.take i.toNat).length = i.toNat := by rw [List.length_take]; omega
  have hsh : BitVec.ofNat 64 (8 * i.toNat) = i * (8 : BitVec 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show ((8 : BitVec 64)).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsp, array64_append, htl, hsh, array64_cons]; fperm hm

public section

/-! ## 1. General Local `LkEnv` Table Predicates & Clean-Bit WPs (`0` `LkHeapMpzBounded`) -/

/-- Local `LkEnv` table with arbitrary power-of-2 `cap < 2^59` (or `0`) and live keys in `H`. -/
@[expose] def SfLocalEnvLiveTable (H : LkHeapMap) (env es cap len tomb ver upGen : BitVec 64)
    (qi tl : BitVec 32) (slots : List LkEnvSlot) (m : Mem 64) : Prop :=
  env ≠ 0#64 ∧ slots.length = cap.toNat ∧
  (cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59) ∧
  (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 → ∃ nm, LiveNameIn H ent.name nm) ∧
  ∃ Re, (lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆
    (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ Re) m

/-- Same `SfLocalEnvLiveTable` witnessed inside a fixed immutable frame memory `mR`. -/
@[expose] def SfEnvTableInFrame (H : LkHeapMap) (env es cap len tomb ver upGen : BitVec 64)
    (qi tl : BitVec 32) (slots : List LkEnvSlot) (mR : Mem 64) : Prop :=
  SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots mR

theorem sfEnvTableInFrame_to_mem {H : LkHeapMap} {env es cap len tomb ver upGen : BitVec 64}
    {qi tl : BitVec 32} {slots : List LkEnvSlot} {P : Mem 64 → Prop} {mR m : Mem 64}
    (hT : SfEnvTableInFrame H env es cap len tomb ver upGen qi tl slots mR)
    (hm : (P ⋆ Eq mR) m) :
    SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots m := by
  rcases hT with ⟨h1, h2, h3, h4, Re, hmR⟩
  obtain ⟨mP, _, hu, hd, hP, rfl⟩ := sep_iff.mp hm
  refine ⟨h1, h2, h3, h4, Re ⋆ P, ?_⟩
  have hcomb : (P ⋆ (lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ Re)) m :=
    sep_iff.mpr ⟨mP, mR, hu, hd, hP, hmR⟩
  fperm hcomb

@[expose] def sfEnvFindEntryStateLiveRoSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, env, nm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (qnm : LkName)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm qnm ∧
      SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots m ∧
      ∀ rc : BitVec 64, Q (rc, ()) m

theorem sfCanonΓL1_has_env_find_entry_state_liveRo (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_find_entry_state"
      sfEnvFindEntryStateLiveRoSpec := by
  have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil] using
      lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hNm
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hFl : List.Sublist [lk_env_find_entry_state] lkStd3CleanFlags_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_env_find_entry_state") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq])
    (f := lk_env_find_entry_state)
    (by simpa only [List.append_nil] using
      scCache_sub_rtCoreEnv hCore hFl (List.nil_sublist _) (List.nil_sublist _))
    (by t_kernel_rfl) lk_env_find_entry_state_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, nm, ⟨⟩⟩ m Q ⟨rt, H, qnm, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hinv, hqnm, ⟨henv, hslen, hcapP, hKeys, Re, hmE⟩, hQ⟩
  dsimp [lk_env_find_entry_state]; unfold Func.wp lk_env_find_entry_state_body
  have hnm0 := liveName_ne0_cl hqnm
  unfold lkEnvFullMem lkEnvStructMem at hmE
  by_cases hcap0 : cap = 0#64
  · subst hcap0; sym => fsteps_nogrp <;> ftactic => exact hQ 0#64
  obtain ⟨hes0, hpow, hclt⟩ := hcapP hcap0
  rw [ite_eq_right hcap0] at hmE
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply sfCanonΓL1_has_name_hash ro hnd; dsimp only [vals, Arg.val]
    refine mkNameHash_live hinv hqnm fun h0 => ?_
    let mask := cap - 1#64
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
        (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat) (fun _ => Eq m) emp
        (fun _L hL => hL (h0 &&& mask, 0#64) m ⟨bv64_and_mask_lt_cl hcap0 hpow, Nat.zero_le _⟩
          (by rw [sep_emp]))
        fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hilt hsle ⊢
      by_cases hslt : step.toNat < cap.toNat
      · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm32 := bv64_mul32_eq_cl idx (by omega)
        have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
        have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
            (lkEnvSlots es (slots.take idx.toNat) ⋆
             lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
               (slots.drop (idx.toNat + 1)) ⋆
             cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ cell64 (env + 16#64) len ⋆
             cell64 (env + 24#64) tomb ⋆ cell (t := i32) (env + 32#64) qi ⋆
             cell (t := i32) (env + 36#64) tl ⋆ cell64 (env + 40#64) ver ⋆
             cell64 (env + 48#64) 0#64 ⋆ cell64 (env + 56#64) upGen ⋆ Re)) m := by
          rw [hm32]; rw [hsp] at hmE; fperm hmE
        unfold LkEnvSlot.atPtr at hmSlot
        generalize hcurEq : (slots[idx.toNat]'(by omega)) = curS at hmSlot
        have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
          (by dsimp only; rw [hs1]; omega)
          ⟨bv64_and_mask_lt_cl hcap0 hpow, by dsimp only; rw [hs1]; omega⟩ (by rw [sep_emp])
        by_cases hst0 : (curS.state &&& 3#64) = 0#64
        · clear ih; sym => fsteps_nogrp <;> ftactic => exact hQ 0#64
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jstep, ⟨⟩⟩ ⟨hJstep, _⟩; dsimp only [Blocks.get] at hJstep
          have hStep : _Jstep () m := hJstep () m (by
            clear ih hJstep; sym => fsteps_nogrp <;> ftactic => exact hnext)
          clear ih hJstep
          by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0
          · rcases hst1 with ⟨hs1eq, hheq⟩
            obtain ⟨knm, hkn⟩ := hKeys curS (hcurEq ▸ List.getElem_mem _) hs1eq
            by_cases hptr : curS.name = nm
            · sym => fsteps_nogrp <;> ftactic => exact hQ _
            · sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
                dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
                refine ⟨rt, H, knm, qnm, hinv, hkn, hqnm, fun rc => ?_⟩
                sym => fsteps_nogrp <;> ftactic => first | exact hQ _ | exact hStep
          · sym => fsteps_nogrp <;> ftactic => first | exact hQ _ | exact hStep
      · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
        clear ih; sym => fsteps_nogrp <;> ftactic => exact hQ 0#64

@[expose] def sfEnvIsEntryCleanLiveRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, env, nm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (qnm : LkName)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm qnm ∧
      SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots m ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_env_is_entry_clean_liveRo (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_is_entry_clean" sfEnvIsEntryCleanLiveRoSpec := by
  have hFl : List.Sublist [lk_env_clean_valid, lk_env_find_entry_state, lk_env_is_entry_clean]
      lkStd3CleanFlags_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_env_clean_valid" ||
      f.name == "lk_env_find_entry_state" || f.name == "lk_env_is_entry_clean") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_env_clean_valid, lk_env_find_entry_state])
    (f := lk_env_is_entry_clean)
    (by simpa only [List.append_nil, List.nil_append, List.cons_append] using
      scCache_sub_rtCoreEnv (List.nil_sublist _) hFl (List.nil_sublist _) (List.nil_sublist _))
    (by t_kernel_rfl) lk_env_is_entry_clean_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, nm, ⟨⟩⟩ m Q ⟨rt, H, qnm, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hinv, hqnm, hTab, hQ⟩
  dsimp [lk_env_is_entry_clean]; unfold Func.wp lk_env_is_entry_clean_body
  rcases hTab with ⟨henv, hslen, hcapP, hKeys, Re, hmE⟩
  apply wp_call_of_spec; apply FullWpL1Clean.sfCanonΓL1_has_env_clean_valid ro hnd
  dsimp only [vals, Arg.val, sfEnvCleanValidSpec]
  refine ⟨henv, qi, _, by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE, ?_⟩
  by_cases hcv : (qi &&& 256#32) ≠ 0#32
  · rw [ite_eq_left hcv]; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_env_find_entry_state_liveRo ro hnd
    dsimp only [vals, Arg.val, sfEnvFindEntryStateLiveRoSpec]
    refine ⟨rt, H, qnm, es, cap, len, tomb, ver, upGen, qi, tl, slots, hinv, hqnm,
      ⟨henv, hslen, hcapP, hKeys, Re, hmE⟩, fun st => ?_⟩
    by_cases hbit : (st &&& 0x0000000100000000#64) = 0#64 <;>
      (try rw [hbit]) <;> c0_hsteps <;> exact hQ _
  · rw [ite_eq_right hcv]; c0_hsteps; exact hQ 0#32

/-- General `lk_env_set_entry_clean` spec for ANY power-of-2 `cap < 2^59` (or `cap = 0`),
producing `LkEnvCleanBitDelta slots slots'` while preserving the frame `Rf`! -/
@[expose] def sfEnvSetEntryCleanLiveSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, env, nm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (qnm : LkName)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
      (slots : List LkEnvSlot) (Rf : Mem 64 → Prop),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm qnm ∧ env ≠ 0#64 ∧ slots.length = cap.toNat ∧
      (cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59) ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 → ∃ n, LiveNameIn H ent.name n) ∧
      (lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ Rf) m ∧
      ∀ (rc : BitVec 32) (slots' : List LkEnvSlot) (m' : Mem 64),
        LkEnvCleanBitDelta slots slots' →
        (lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp else lkEnvSlots es slots') ⋆ Rf) m' →
        Q (rc, ()) m'

theorem sfCanonΓL1_has_env_set_entry_clean_live (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_set_entry_clean" sfEnvSetEntryCleanLiveSpec := by
  have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil] using
      lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hNm
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hFl : List.Sublist [lk_env_clean_valid, lk_env_set_entry_clean] lkStd3CleanFlags_fns :=
    list_sub_filt_cl (fun (f : Fn) =>
      f.name == "lk_env_clean_valid" || f.name == "lk_env_set_entry_clean") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq, lk_env_clean_valid])
    (f := lk_env_set_entry_clean)
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using
      scCache_sub_rtCoreEnv hCore hFl (List.nil_sublist _) (List.nil_sublist _))
    (by t_kernel_rfl) lk_env_set_entry_clean_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, nm, ⟨⟩⟩ m Q ⟨rt, H, qnm, es, cap, len, tomb, ver, upGen, qi, tl, slots, Rf,
    hinv, hqnm, henv, hslen, hcapP, hKeys, hmE, hQ⟩
  dsimp [lk_env_set_entry_clean]; unfold Func.wp lk_env_set_entry_clean_body
  have hnm0 := liveName_ne0_cl hqnm
  have hRefl : LkEnvCleanBitDelta slots slots := lkEnvCleanBitDelta_refl slots
  apply wp_call_of_spec; apply FullWpL1Clean.sfCanonΓL1_has_env_clean_valid ro hnd
  dsimp only [vals, Arg.val, sfEnvCleanValidSpec]
  refine ⟨henv, qi, _, by unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE, ?_⟩
  by_cases hcv : (qi &&& 256#32) = 0#32
  · rw [ite_eq_right (fun h => h hcv)]; c0_hsteps; exact hQ 0#32 slots m hRefl hmE
  rw [ite_eq_left hcv]
  have hmE' : (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ cell64 (env + 16#64) len ⋆
      cell64 (env + 24#64) tomb ⋆ cell (t := i32) (env + 32#64) qi ⋆
      cell (t := i32) (env + 36#64) tl ⋆ cell64 (env + 40#64) ver ⋆
      cell64 (env + 48#64) 0#64 ⋆ cell64 (env + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ Rf) m := by
    unfold lkEnvFullMem lkEnvStructMem at hmE; fperm hmE
  by_cases hcap0 : cap = 0#64
  · subst hcap0; sym => fsteps_nogrp; ftactic => exact hQ 0#32 slots m hRefl hmE
  obtain ⟨hes0, hpow, hclt⟩ := hcapP hcap0
  rw [ite_eq_right hcap0] at hmE'
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply sfCanonΓL1_has_name_hash ro hnd; dsimp only [vals, Arg.val]
    refine mkNameHash_live hinv hqnm fun h0 => ?_
    let mask := cap - 1#64
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
        (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat) (fun _ => Eq m) emp
        (fun _L hL => hL (h0 &&& mask, 0#64) m ⟨bv64_and_mask_lt_cl hcap0 hpow, Nat.zero_le _⟩
          (by rw [sep_emp]))
        fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hilt hsle ⊢
      by_cases hslt : step.toNat < cap.toNat
      · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm32 := bv64_mul32_eq_cl idx (by omega)
        have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
        have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
            (lkEnvSlots es (slots.take idx.toNat) ⋆
             lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
               (slots.drop (idx.toNat + 1)) ⋆
             lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆ Rf)) m := by
          have hmR := hmE; rw [ite_eq_right hcap0] at hmR
          rw [hm32]; rw [hsp] at hmR; fperm hmR
        unfold LkEnvSlot.atPtr at hmSlot
        generalize hcurEq : (slots[idx.toNat]'(by omega)) = curS at hmSlot
        have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
          (by dsimp only; rw [hs1]; omega)
          ⟨bv64_and_mask_lt_cl hcap0 hpow, by dsimp only; rw [hs1]; omega⟩ (by rw [sep_emp])
        by_cases hst0 : (curS.state &&& 3#64) = 0#64
        · clear ih; sym => fsteps_nogrp <;> ftactic => exact hQ 0#32 slots m hRefl hmE
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jstep, ⟨⟩⟩ ⟨hJstep, _⟩; dsimp only [Blocks.get] at hJstep
          have hStep : _Jstep () m := hJstep () m (by
            clear ih hJstep; sym => fsteps_nogrp <;> ftactic => exact hnext)
          clear ih hJstep
          by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0
          · rcases hst1 with ⟨hs1eq, hheq⟩
            obtain ⟨knm, hkn⟩ := hKeys curS (hcurEq ▸ List.getElem_mem _) hs1eq
            have mkSet : ∀ m2,
                ((cell64 (es + idx * 32#64 + 24#64) (curS.state ||| 0x0000000100000000#64)) ⋆
                 (cell64 (es + idx * 32#64) curS.name ⋆ cell64 (es + idx * 32#64 + 8#64) curS.hash ⋆
                  cell64 (es + idx * 32#64 + 16#64) curS.cinfo ⋆
                  lkEnvSlots es (slots.take idx.toNat) ⋆
                  lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                    (slots.drop (idx.toNat + 1)) ⋆
                  lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆ Rf)) m2 →
                Q (1#32, ()) m2 := by
              intro m2 hm2
              let s' : LkEnvSlot := { curS with state := curS.state ||| 0x0000000100000000#64 }
              let slots' := slots.set idx.toNat s'
              have hDelta : LkEnvCleanBitDelta slots slots' := by
                have h0 := lkEnvCleanBitDelta_set_used (slots := slots) (idx := idx.toNat)
                  (by omega) (by rw [hcurEq]; exact hs1eq)
                simpa only [slots', s', hcurEq] using h0
              have hsp' := lkEnvSlots_split es slots' idx.toNat (by simp [slots']; omega)
              have htk : slots'.take idx.toNat = slots.take idx.toNat := by
                simp [slots', List.take_set_of_le (Nat.le_refl _)]
              have hdr : slots'.drop (idx.toNat + 1) = slots.drop (idx.toNat + 1) := by
                simp [slots', List.drop_set_of_lt (Nat.lt_succ_self _)]
              have hge : slots'[idx.toNat]'(by simp [slots']; omega) = s' := by
                simp [slots', List.getElem_set_self]
              have hmOut : (lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆
                  (if cap = 0#64 then emp else lkEnvSlots es slots') ⋆ Rf) m2 := by
                rw [ite_eq_right hcap0, hsp', htk, hdr, hge, ← hm32]
                unfold LkEnvSlot.atPtr s'; fperm hm2
              exact hQ 1#32 slots' m2 hDelta hmOut
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jmatch, ⟨⟩⟩ ⟨hJmatch, _⟩; dsimp only [Blocks.get] at hJmatch
              have hMatch : _Jmatch () m := hJmatch () m (by
                clear hJmatch; sym => fsteps_nogrp; ftactic =>
                  rename_i m2 hm2; exact mkSet m2 (by fperm hm2))
              clear hJmatch
              by_cases hptr : curS.name = nm
              · sym => fsteps_nogrp <;> ftactic => exact hMatch
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
                  dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
                  refine ⟨rt, H, knm, qnm, hinv, hkn, hqnm, fun rc => ?_⟩
                  sym => fsteps_nogrp <;> ftactic => first | exact hMatch | exact hStep
          · sym => fsteps_nogrp <;> ftactic => first | exact hQ 0#32 slots m hRefl hmE | exact hStep
      · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
        clear ih; sym => fsteps_nogrp <;> ftactic => exact hQ 0#32 slots m hRefl hmE

/-! ## 2. `lk_sc_env_find_local`, `lk_sc_name_*` & `lk_sc_cinfo_names_ok` (`blk = 0`) -/

@[expose] def sfScEnvFindLocalRoSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, env, nm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (qnm : LkName)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm qnm ∧
      SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots m ∧
      ∀ rc : BitVec 64, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_env_find_local_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_env_find_local" sfScEnvFindLocalRoSpec := by
  have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil] using
      lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hNm
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hCk : List.Sublist [lk_sc_env_find_local] lkStd3CleanCheck_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_sc_env_find_local") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq])
    (f := lk_sc_env_find_local)
    (by simpa only [List.append_nil, List.nil_append] using
      scCache_sub_rtCoreEnv hCore (List.nil_sublist _) (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_env_find_local_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, nm, ⟨⟩⟩ m Q ⟨rt, H, qnm, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hinv, hqnm, ⟨henv, hslen, hcapP, hKeys, Re, hmE⟩, hQ⟩
  dsimp [lk_sc_env_find_local]; unfold Func.wp lk_sc_env_find_local_body
  have hnm0 := liveName_ne0_cl hqnm
  unfold lkEnvFullMem lkEnvStructMem at hmE
  by_cases hcap0 : cap = 0#64
  · subst hcap0; sym => fsteps_nogrp <;> ftactic => exact hQ 0#64
  obtain ⟨hes0, hpow, hclt⟩ := hcapP hcap0
  rw [ite_eq_right hcap0] at hmE
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply sfCanonΓL1_has_name_hash ro hnd; dsimp only [vals, Arg.val]
    refine mkNameHash_live hinv hqnm fun h0 => ?_
    let mask := cap - 1#64
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
        (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat) (fun _ => Eq m) emp
        (fun _L hL => hL (h0 &&& mask, 0#64) m ⟨bv64_and_mask_lt_cl hcap0 hpow, Nat.zero_le _⟩
          (by rw [sep_emp]))
        fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hilt hsle ⊢
      by_cases hslt : step.toNat < cap.toNat
      · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm32 := bv64_mul32_eq_cl idx (by omega)
        have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
        have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
            (lkEnvSlots es (slots.take idx.toNat) ⋆
             lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
               (slots.drop (idx.toNat + 1)) ⋆
             cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ cell64 (env + 16#64) len ⋆
             cell64 (env + 24#64) tomb ⋆ cell (t := i32) (env + 32#64) qi ⋆
             cell (t := i32) (env + 36#64) tl ⋆ cell64 (env + 40#64) ver ⋆
             cell64 (env + 48#64) 0#64 ⋆ cell64 (env + 56#64) upGen ⋆ Re)) m := by
          rw [hm32]; rw [hsp] at hmE; fperm hmE
        unfold LkEnvSlot.atPtr at hmSlot
        generalize hcurEq : (slots[idx.toNat]'(by omega)) = curS at hmSlot
        have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
          (by dsimp only; rw [hs1]; omega)
          ⟨bv64_and_mask_lt_cl hcap0 hpow, by dsimp only; rw [hs1]; omega⟩ (by rw [sep_emp])
        by_cases hst0 : (curS.state &&& 3#64) = 0#64
        · clear ih; sym => fsteps_nogrp <;> ftactic => exact hQ 0#64
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jstep, ⟨⟩⟩ ⟨hJstep, _⟩; dsimp only [Blocks.get] at hJstep
          have hStep : _Jstep () m := hJstep () m (by
            clear ih hJstep; sym => fsteps_nogrp <;> ftactic => exact hnext)
          clear ih hJstep
          by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0
          · rcases hst1 with ⟨hs1eq, hheq⟩
            obtain ⟨knm, hkn⟩ := hKeys curS (hcurEq ▸ List.getElem_mem _) hs1eq
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jmatch, ⟨⟩⟩ ⟨hJmatch, _⟩; dsimp only [Blocks.get] at hJmatch
              have hMatch : _Jmatch () m := hJmatch () m (by
                clear hJmatch; sym => fsteps_nogrp <;> ftactic => exact hQ _)
              clear hJmatch
              by_cases hptr : curS.name = nm
              · sym => fsteps_nogrp <;> ftactic => exact hMatch
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
                  dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
                  refine ⟨rt, H, knm, qnm, hinv, hkn, hqnm, fun rc => ?_⟩
                  sym => fsteps_nogrp <;> ftactic => first | exact hMatch | exact hStep
          · sym => fsteps_nogrp <;> ftactic => first | exact hQ _ | exact hStep
      · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
        clear ih; sym => fsteps_nogrp <;> ftactic => exact hQ 0#64

@[expose] def sfScNameInListRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, lps, nm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (xs : List LkName) (n : LkName),
      LkLiveHeapInv rt H m ∧ LiveLpsIn H lps xs ∧ LiveNameIn H nm n ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_name_in_list_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_in_list" sfScNameInListRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hNm : List.Sublist [lk_name_eq] lkName_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_name_eq] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      lkCore_sub_of_parts (List.nil_sublist _) hObj hNm
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hCk : List.Sublist [lk_sc_name_in_list] lkStd3CleanCheck_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_sc_name_in_list") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get, lk_name_eq])
    (f := lk_sc_name_in_list)
    (by simpa only [List.append_nil, List.nil_append] using
      scCache_sub_rtCoreEnv hCore (List.nil_sublist _) (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_name_in_list_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, lps, nm, ⟨⟩⟩ m Q ⟨rt, H, xs0, n, hinv, hlps0, hnm, hQ⟩
  dsimp [lk_sc_name_in_list]; unfold Func.wp lk_sc_name_in_list_body
  c0_hsteps_nogrp
  refine wp_while_record (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × List LkName)
    (fun s => (s.1, s.2.1, ())) (fun s => 256 - s.2.1.toNat)
    (fun s => s.2.1.toNat ≤ 256 ∧ LiveLpsIn H s.1 s.2.2) (fun _ => Eq m) emp
    (fun _L hL => hL (lps, 0#32, xs0) m ⟨Nat.zero_le _, hlps0⟩ (by rw [sep_emp]))
    fun _L ⟨cur, steps, xs⟩ m1 ⟨hle, hxs⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hle hxs ⊢
  by_cases hlt : steps.toNat < 256
  · have hult : steps.ult 256#32 = true := by simp [BitVec.ult, hlt]
    rcases liveList_step_cl hinv hxs with ⟨rfl, rfl⟩ |
        ⟨hd, tl, hp, tp, hdr, Rh, R0, R1, rfl, hne, hns, hand, ht, hmH, hR0, hR1, hhd, htl⟩
    · clear ih; c0_hsteps; exact hQ 0#32
    have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hne1 : cur ≠ 1#64 := fun h => by subst h; cases hand
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨hp, R0, by simpa using hR0, ?_⟩
    by_cases heq : hp = nm; · subst heq; clear ih; c0_hsteps; exact hQ 1#32
    c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
    dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
    refine ⟨rt, H, hd, n, hinv, hhd, hnm, fun rc => ?_⟩
    by_cases hrc : rc ≠ 0#32
    · clear ih; c0_hsteps; exact hQ 1#32
    have hrc0 : rc = 0#32 := Decidable.of_not_not hrc; subst hrc0; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨tp, R1, by simpa [BitVec.add_assoc] using hR1, ?_⟩
    have hnext := ih (tp, steps + 1#32, tl) m (by dsimp only; rw [hs1]; omega)
      ⟨by dsimp only; rw [hs1]; omega, htl⟩ (by rw [sep_emp])
    clear ih; c0_hsteps; exact hnext
  · have hult : steps.ult 256#32 = false := by simp [BitVec.ult, hlt]
    clear ih; c0_hsteps; exact hQ 0#32

@[expose] def sfScNameOk0RoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, env, blk, nm, ()) m Q _ =>
    blk = 0#64 ∧
    ∃ (rt : BitVec 64) (H : LkHeapMap) (qnm : LkName)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm qnm ∧
      SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots m ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_name_ok0_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_ok" sfScNameOk0RoSpec := by
  have hNm : List.Sublist [lk_name_eq] lkName_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_eq] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil] using
      lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hNm
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hFl : List.Sublist [lk_env_is_entry_clean] lkStd3CleanFlags_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_env_is_entry_clean") rfl
  have hCk : List.Sublist [lk_sc_name_ok] lkStd3CleanCheck_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_sc_name_ok") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_eq, lk_env_is_entry_clean])
    (f := lk_sc_name_ok)
    (by simpa only [List.append_nil, List.nil_append, List.cons_append] using
      scCache_sub_rtCoreEnv hCore hFl (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_name_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, blk, nm, ⟨⟩⟩ m Q ⟨rfl, rt, H, qnm, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, hinv, hqnm, hTab, hQ⟩
  dsimp [lk_sc_name_ok]; unfold Func.wp lk_sc_name_ok_body
  have hnm0 := liveName_ne0_cl hqnm
  c0_hsteps
  apply wp_call_of_spec; apply sfCanonΓL1_has_env_is_entry_clean_liveRo ro hnd
  dsimp only [vals, Arg.val, sfEnvIsEntryCleanLiveRoSpec]
  exact ⟨rt, H, qnm, es, cap, len, tomb, ver, upGen, qi, tl, slots, hinv, hqnm, hTab,
    fun rc => by c0_hsteps; exact hQ rc⟩

@[expose] def sfScNameListOk0RoSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_pool, env, blk, selfNm, nms, ()) m Q _ =>
    blk = 0#64 ∧
    ∃ (rt : BitVec 64) (H : LkHeapMap) (xs : List LkName)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
      LkLiveHeapInv rt H m ∧ LiveLpsIn H nms xs ∧
      (selfNm ≠ 0#64 → ∃ sn, LiveNameIn H selfNm sn) ∧
      SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots m ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_name_list_ok0_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_list_ok" sfScNameListOk0RoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hNm : List.Sublist [lk_name_eq] lkName_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_name_eq] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      lkCore_sub_of_parts (List.nil_sublist _) hObj hNm
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hCk : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok] lkStd3CleanCheck_fns :=
    list_sub_filt_cl (fun (f : Fn) =>
      f.name == "lk_sc_name_ok" || f.name == "lk_sc_name_list_ok") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get, lk_name_eq, lk_sc_name_ok])
    (f := lk_sc_name_list_ok)
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using
      scCache_sub_rtCoreEnv hCore (List.nil_sublist _) (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_name_list_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, blk, selfNm, nms, ⟨⟩⟩ m Q ⟨rfl, rt, H, xs0, es, cap, len, tomb, ver, upGen,
    qi, tl, slots, hinv, hxs0, hself, hTab, hQ⟩
  dsimp [lk_sc_name_list_ok]; unfold Func.wp lk_sc_name_list_ok_body
  c0_hsteps_nogrp
  refine wp_while_record (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × List LkName)
    (fun s => (s.1, s.2.1, ())) (fun s => 256 - s.2.1.toNat)
    (fun s => s.2.1.toNat ≤ 256 ∧ LiveLpsIn H s.1 s.2.2) (fun _ => Eq m) emp
    (fun _L hL => hL (nms, 0#32, xs0) m ⟨Nat.zero_le _, hxs0⟩ (by rw [sep_emp]))
    fun _L ⟨cur, steps, xs⟩ m1 ⟨hle, hxs⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hle hxs ⊢
  by_cases hlt : steps.toNat < 256
  · have hult : steps.ult 256#32 = true := by simp [BitVec.ult, hlt]
    rcases liveList_step_cl hinv hxs with ⟨rfl, rfl⟩ |
        ⟨hd, tlL, dp, tp, hdr, Rh, R0, R1, rfl, hne, hns, hand, ht, hmH, hR0, hR1, hhd, htl⟩
    · clear ih; c0_hsteps; exact hQ 1#32
    have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hne1 : cur ≠ 1#64 := fun h => by subst h; cases hand
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨dp, R0, by simpa using hR0, ?_⟩
    c0_hsteps_nogrp
    rintro ⟨_Jjoin, ⟨⟩⟩ ⟨hJjoin, _⟩; dsimp only [Blocks.get] at hJjoin
    have mkJoin : ∀ okV : BitVec 32, _Jjoin (okV, ()) m := fun okV => hJjoin (okV, ()) m (by
      by_cases hok0 : okV = 0#32
      · subst hok0; clear ih hJjoin; c0_hsteps; exact hQ 0#32
      · c0_hsteps
        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
        dsimp only [vals, Arg.val]; refine ⟨tp, R1, by simpa [BitVec.add_assoc] using hR1, ?_⟩
        have hnext := ih (tp, steps + 1#32, tlL) m (by dsimp only; rw [hs1]; omega)
          ⟨by dsimp only; rw [hs1]; omega, htl⟩ (by rw [sep_emp])
        clear ih hJjoin; c0_hsteps; exact hnext)
    clear hJjoin
    by_cases hs0 : selfNm = 0#64
    · subst hs0; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_ok0_ro ro hnd
      dsimp only [vals, Arg.val, sfScNameOk0RoSpec]
      exact ⟨rfl, rt, H, hd, es, cap, len, tomb, ver, upGen, qi, tl, slots, hinv, hhd, hTab,
        fun okV => by c0_hsteps; exact mkJoin okV⟩
    obtain ⟨sn, hsn⟩ := hself hs0
    by_cases hdeq : dp = selfNm
    · subst hdeq; c0_hsteps; exact mkJoin 1#32
    c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
    dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
    refine ⟨rt, H, hd, sn, hinv, hhd, hsn, fun rc => ?_⟩
    by_cases hrc : rc = 0#32
    · subst hrc; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_ok0_ro ro hnd
      dsimp only [vals, Arg.val, sfScNameOk0RoSpec]
      exact ⟨rfl, rt, H, hd, es, cap, len, tomb, ver, upGen, qi, tl, slots, hinv, hhd, hTab,
        fun okV => by c0_hsteps; exact mkJoin okV⟩
    · c0_hsteps; exact mkJoin 1#32
  · have hult : steps.ult 256#32 = false := by simp [BitVec.ult, hlt]
    clear ih
    by_cases hcur1 : cur = 1#64 <;> (try subst hcur1) <;> c0_hsteps <;> exact hQ _

@[expose] def sfScCinfoNamesOk0RoSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_pool, env, blk, nm, ci, ()) m Q _ =>
    blk = 0#64 ∧
    ∃ (rt : BitVec 64) (H : LkHeapMap) (n : LkName) (ciVal : LkConstInfo)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm n ∧ LiveCInfoIn H ci ciVal ∧
      ((∃ ax, ciVal = .axInfo ax) ∨ (∃ df, ciVal = .defnInfo df) ∨
        (∃ th, ciVal = .thmInfo th)) ∧
      SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots m ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_cinfo_names_ok0_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_cinfo_names_ok" sfScCinfoNamesOk0RoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil] using
      lkCore_sub_of_parts (List.nil_sublist _) hObj (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hCk : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok, lk_sc_cinfo_names_ok]
      lkStd3CleanCheck_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_sc_name_ok" ||
      f.name == "lk_sc_name_list_ok" || f.name == "lk_sc_cinfo_names_ok") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_name_ok, lk_sc_name_list_ok])
    (f := lk_sc_cinfo_names_ok)
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using
      scCache_sub_rtCoreEnv hCore (List.nil_sublist _) (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_cinfo_names_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, blk, nm, ci, ⟨⟩⟩ m Q ⟨rfl, rt, H, n, ciVal, es, cap, len, tomb, ver, upGen,
    qi, tl, slots, hinv, hnm, hci, hKind, hTab, hQ⟩
  dsimp [lk_sc_cinfo_names_ok]; unfold Func.wp lk_sc_cinfo_names_ok_body
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  rcases hKind with ⟨ax, rfl⟩ | ⟨df, rfl⟩ | ⟨th, rfl⟩
  · rcases hci with ⟨vp, hcCi, _⟩
    obtain ⟨hdr, F, ht, _, _, hmC⟩ := liveCtor_sep hinv hcCi
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hcCi (i := 0) (by simp)
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hcCi.2.1])]; refine ⟨hdr, _, by fperm hmC, ?_⟩
    rw [BitVec.eq_of_toNat_eq (ht.trans rfl : hdr.tag.toNat = (0#8 : BitVec 8).toNat)]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨vp, R0, by simpa using hR0, ?_⟩; c0_hsteps; exact hQ 1#32
  · rcases hci with ⟨vp, hcCi, _, _, _, ap, hcV, _, _, _, hall⟩
    obtain ⟨hdr, F, ht, _, _, hmC⟩ := liveCtor_sep hinv hcCi
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hcCi (i := 0) (by simp)
    obtain ⟨R3, hR3⟩ := liveCtor_field_cell64 hinv hcV (i := 3) (by simp)
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hcCi.2.1])]; refine ⟨hdr, _, by fperm hmC, ?_⟩
    rw [BitVec.eq_of_toNat_eq (ht.trans rfl : hdr.tag.toNat = (1#8 : BitVec 8).toNat)]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨vp, R0, by simpa using hR0, ?_⟩; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨ap, R3, by simpa [show 8 + 3 * 8 = 32 by decide, BitVec.add_assoc] using hR3, ?_⟩
    c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_list_ok0_ro ro hnd
    dsimp only [vals, Arg.val, sfScNameListOk0RoSpec]
    exact ⟨rfl, rt, H, df.all, es, cap, len, tomb, ver, upGen, qi, tl, slots, hinv, hall,
      fun _ => ⟨n, hnm⟩, hTab, fun rc => by c0_hsteps; exact hQ rc⟩
  · rcases hci with ⟨vp, hcCi, _, _, ap, hcV, _, _, hall⟩
    obtain ⟨hdr, F, ht, _, _, hmC⟩ := liveCtor_sep hinv hcCi
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hcCi (i := 0) (by simp)
    obtain ⟨R2, hR2⟩ := liveCtor_field_cell64 hinv hcV (i := 2) (by simp)
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hcCi.2.1])]; refine ⟨hdr, _, by fperm hmC, ?_⟩
    rw [BitVec.eq_of_toNat_eq (ht.trans rfl : hdr.tag.toNat = (2#8 : BitVec 8).toNat)]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨vp, R0, by simpa using hR0, ?_⟩; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨ap, R2, by simpa [show 8 + 2 * 8 = 24 by decide, BitVec.add_assoc] using hR2, ?_⟩
    c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_list_ok0_ro ro hnd
    dsimp only [vals, Arg.val, sfScNameListOk0RoSpec]
    exact ⟨rfl, rt, H, th.all, es, cap, len, tomb, ver, upGen, qi, tl, slots, hinv, hall,
      fun _ => ⟨n, hnm⟩, hTab, fun rc => by c0_hsteps; exact hQ rc⟩

/-! ## 3. General `lk_sc_level_closed` & `lk_sc_level_list_closed` WPs (Zero Leak) -/

@[expose] def sfScLevelClosedGenSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, lv, lparams, ()) m Q _ =>
    rt ≠ 0#64 ∧
    ∃ (H : LkHeapMap) (u : LkLevel) (lps : List LkName)
      (regs0 : List RegionEntry) (live0 : AllocMap) (mR : Mem 64),
      LkLiveHeapInv rt H m ∧ LiveLevelIn H lv u ∧ LiveLpsIn H lparams lps ∧
      (MultiHeapInv rt regs0 live0 ⋆ Eq mR) m ∧
      ∀ (rc : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs0 regs' → (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' → Q (rc, ()) m'

private def sfScLvlLoopInv (rt : BitVec 64) (H : LkHeapMap) (regs0 : List RegionEntry)
    (live0 : AllocMap) (mR : Mem 64) (st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (mL : Mem 64) : Prop :=
  let (cap, stk, sp, steps) := st
  ∃ (regs : List RegionEntry) (sCap : Nat) (ws : List (BitVec 64)),
    SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧ 32 ≤ cap.toNat ∧ cap.toNat ≤ 65536 ∧
    ws.length = cap.toNat ∧ 8 * cap.toNat ≤ sCap ∧ sCap ≤ 2 ^ 64 ∧
    sp.toNat ≤ cap.toNat ∧ steps.toNat ≤ 65536 ∧
    (∀ i, i < sp.toNat → ∀ (hi : i < ws.length), ∃ u : LkLevel, LiveLevelIn H (ws[i]'hi) u) ∧
    live0 stk = none ∧
    (MultiHeapInv rt regs (AllocMap.insert live0 stk sCap) ⋆
     array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (8 * cap.toNat)) (sCap - 8 * cap.toNat) ⋆
     Eq mR) mL

private theorem sfScLvl_break_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt cap stk : BitVec 64} {ok : BitVec 32} {regs0 regs : List RegionEntry}
    {live0 : AllocMap} {mR mL : Mem 64} {sCap : Nat} {ws : List (BitVec 64)}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hgeom : SameRegionsGeom regs0 regs) (hstk : stk ≠ 0#64) (hcapLe : cap.toNat ≤ 65536)
    (hwsLen : ws.length = cap.toNat) (hsCapLe : 8 * cap.toNat ≤ sCap) (hsCapFit : sCap ≤ 2 ^ 64)
    (hstkNone : live0 stk = none)
    (hmL : (MultiHeapInv rt regs (AllocMap.insert live0 stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (8 * cap.toNat)) (sCap - 8 * cap.toNat) ⋆
      Eq mR) mL)
    (hQ : ∀ rc regs' m', SameRegionsGeom regs0 regs' → (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' →
      Q (rc, ()) m') :
    wp Γ Q X (.call "c0_mheap_free" (as := [i64, i64]) (bs := [])
      (.var rt, .var stk, ()) fun _ => .ret (.var ok, ())) mL := by
  have hA : (array64 stk ws ⋆
      (region (stk + BitVec.ofNat 64 (8 * cap.toNat)) (sCap - 8 * cap.toNat) ⋆
       MultiHeapInv rt regs (AllocMap.insert live0 stk sCap) ⋆ Eq mR)) mL := by fperm hmL
  have hR := sep_mono (P' := region stk (8 * cap.toNat))
    (fun _ ha => by
      have hr := array64_to_region (by rw [hwsLen]; omega) ha; rwa [hwsLen] at hr) hA
  have hR' : ((region stk (8 * cap.toNat) ⋆
      region (stk + BitVec.ofNat 64 (8 * cap.toNat)) (sCap - 8 * cap.toNat)) ⋆
      (MultiHeapInv rt regs (AllocMap.insert live0 stk sCap) ⋆ Eq mR)) mL := by fperm hR
  rw [region_merge_eq (a := stk) (n1 := 8 * cap.toNat) (n2 := sCap - 8 * cap.toNat) (n := sCap)
    (by omega) hsCapFit] at hR'
  have hEr : AllocMap.erase (AllocMap.insert live0 stk sCap) stk = live0 := by
    funext q; by_cases hq : q = stk
    · subst hq; rw [AllocMap.erase_self, hstkNone]
    · rw [AllocMap.erase_ne _ hq, AllocMap.insert_ne _ hq]
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs, AllocMap.insert live0 stk sCap, Eq mR, ?_⟩
  rw [ite_eq_right hstk]
  refine ⟨sCap, AllocMap.insert_self _ _ _, by fperm hR', fun rgF mF hgF hmF => ?_⟩
  rw [hEr] at hmF; c0_hsteps; exact hQ ok rgF mF (sf_geom_trans hgeom hgF) hmF

theorem sfCanonΓL1_has_sc_level_closed_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_level_closed" sfScLevelClosedGenSpec := by
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sub_filt_cl (fun (f : Fn) =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hCore : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get]
      lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      lkCore_sub_of_parts hMh hObj (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hCk : List.Sublist [lk_sc_name_in_list, lk_sc_level_closed] lkStd3CleanCheck_fns :=
    list_sub_filt_cl (fun (f : Fn) =>
      f.name == "lk_sc_name_in_list" || f.name == "lk_sc_level_closed") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_sc_name_in_list]) (f := lk_sc_level_closed)
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using
      scCache_sub_rtCoreEnv hCore (List.nil_sublist _) (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_level_closed_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, pool, lv, lparams, ⟨⟩⟩ m0 Q ⟨hrt0, H, u0, lps, regs0, live0, mR,
    hinv0, hu0, hlps, hm0, hQ⟩
  dsimp [lk_sc_level_closed]; unfold Func.wp lk_sc_level_closed_body
  have hFr : SfLiveHeapInFrame rt H live0 mR := sfLiveHeapInFrame_of_inv hinv0 hm0
  have hFree := FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
  have hRealloc := sfCanonΓL1_has_mheap_realloc ro hnd
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  by_cases hlv1 : lv = 1#64
  · subst hlv1; c0_hsteps; exact hQ 1#32 regs0 m0 (SameRegionsGeom.refl _) hm0
  c0_hsteps
  apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd
  dsimp only [vals, Arg.val, c0MheapMallocSpec]
  refine ⟨regs0, live0, Eq mR, hm0, fun stk0 m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs1, sCap0, hg1, hstk0, _, hle256, _, _, _, hsFit0, hstkNone0, hm1⟩
  · c0_hsteps; exact hQ 0#32 regs0 m1 (SameRegionsGeom.refl _) hm1
  have hs256 : 256 ≤ sCap0 := by change 256 ≤ sCap0 at hle256; exact hle256
  have hsp0 := FullWpBadHdr.sf_region_split (a := stk0) (n₁ := 256) (n₂ := sCap0 - 256) (m := m1)
    (R := MultiHeapInv rt regs1 (AllocMap.insert live0 stk0 sCap0) ⋆ Eq mR)
    (by omega) (by rw [show 256 + (sCap0 - 256) = sCap0 by omega]; fperm hm1)
  obtain ⟨ws0, hws0Len, hm1a⟩ := sf_region_split_u64s (n := 32) (base := stk0) (m := m1)
    (R := region (stk0 + 256#64) (sCap0 - 256) ⋆
      MultiHeapInv rt regs1 (AllocMap.insert live0 stk0 sCap0) ⋆ Eq mR)
    (by decide) (by fperm hsp0)
  have hfoc0 := array64_focus1_cl (stk := stk0) (ws := ws0) (i := 0#64)
    (by rw [hws0Len]; decide) (by omega) (by fperm hm1a)
  simp only [show (0#64 : BitVec 64) * (8 : BitVec 64) = 0#64 by decide, BitVec.add_zero] at hfoc0
  clear hm1a hsp0 hm1
  sym => fsteps_nogrp; ftactic =>
    rename_i m2 hm2
    have hm2a := array64_unfocus1_cl (stk := stk0) (v := lv) (ws := ws0) (i := 0#64)
      (by rw [hws0Len]; decide) (by omega)
      (by simp only [show (0#64 : BitVec 64) * (8 : BitVec 64) = 0#64 by decide,
        BitVec.add_zero]; fperm hm2)
    rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩; dsimp only [Blocks.get] at hJbrk
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_mem (ts := [i64, i64, i64, i64, i32])
        (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, 1#32, ())) (fun s => 65536 - s.2.2.2.toNat)
        (sfScLvlLoopInv rt H regs0 live0 mR)
        (fun _L hL => by
          dsimp only [wp, vals, Arg.val]
          exact hL (32#64, stk0, 1#64, 0#64) m2
            ⟨regs1, sCap0, ws0.set 0 lv, hg1, hstk0, by decide, by decide, by simp [hws0Len],
              by simpa using hs256, by omega, by decide, by decide,
              fun i hi _ => by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; exact ⟨u0, by simpa using hu0⟩,
              hstkNone0, by fperm hm2a⟩)
        fun _L ⟨cap, stk, sp, steps⟩ mL
          ⟨regs, sCap, ws, hgeom, hstk, hcapPos, hcapLe, hwsLen, hsCapLe, hsCapFit,
           hspLe, hstLe, hwsLive, hstkNone, hmL⟩ ih => ?_
      dsimp only [Blocks.get]
      by_cases hsp0 : sp = 0#64
      · subst hsp0; clear ih
        have hBr := hJbrk (cap, stk, 0#64, steps, 1#32, ()) mL
          (sfScLvl_break_wp hFree hgeom hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hmL hQ)
        clear hJbrk; c0_hsteps; exact hBr
      have hspPos : 0 < sp.toNat := Nat.pos_of_ne_zero fun h => hsp0 (BitVec.eq_of_toNat_eq h)
      have hgt0 : BitVec.ult 0#64 sp = true := by unfold BitVec.ult; exact decide_eq_true hspPos
      by_cases hst65 : 65536 ≤ steps.toNat
      · have hge : (65536#64 : BitVec 64).ule steps = true := by
          unfold BitVec.ule; exact decide_eq_true (by simpa using hst65)
        clear ih
        have hBr := hJbrk (cap, stk, sp, steps, 0#32, ()) mL
          (sfScLvl_break_wp hFree hgeom hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hmL hQ)
        clear hJbrk; c0_hsteps; exact hBr
      have hstLt : steps.toNat < 65536 := by omega
      have hgeF : (65536#64 : BitVec 64).ule steps = false := by
        unfold BitVec.ule; exact decide_eq_false (by simpa using hstLt)
      have hst1 : (steps + 1#64).toNat = steps.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hspSub : (sp - (1 : BitVec 64)).toNat = sp.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
          (by rw [show ((1 : BitVec 64)).toNat = 1 from rfl]; omega)),
          show ((1 : BitVec 64)).toNat = 1 from rfl]
      have hfoc := array64_focus1_cl (stk := stk) (ws := ws) (i := sp - (1 : BitVec 64))
        (by omega) (by omega) (by fperm hmL)
      obtain ⟨uCur, hcurLive⟩ := hwsLive (sp - (1 : BitVec 64)).toNat (by omega) (by omega)
      generalize hcurEq : (ws[(sp - (1 : BitVec 64)).toNat]'(by omega)) = cur at hfoc hcurLive
      have hFail : ∀ (rgF : List RegionEntry) (mF : Mem 64),
          SameRegionsGeom regs0 rgF →
          (MultiHeapInv rt rgF (AllocMap.insert live0 stk sCap) ⋆
            array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (8 * cap.toNat)) (sCap - 8 * cap.toNat) ⋆
            Eq mR) mF →
          _Jbrk (cap, stk, sp - (1 : BitVec 64), steps + 1#64, 0#32, ()) mF := fun rgF mF hgF hmF =>
        hJbrk _ mF (sfScLvl_break_wp hFree hgF hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hmF hQ)
      have hPop : _L (cap, stk, sp - (1 : BitVec 64), steps + 1#64, 1#32, ()) mL :=
        ih (cap, stk, sp - (1 : BitVec 64), steps + 1#64) mL
          (by dsimp only; rw [hst1]; omega)
          ⟨regs, sCap, ws, hgeom, hstk, hcapPos, hcapLe, hwsLen, hsCapLe, hsCapFit,
            by omega, by rw [hst1]; omega, fun i hi hi' => hwsLive i (by omega) hi', hstkNone, hmL⟩
      have hinvL : LkLiveHeapInv rt H mL := sfLiveHeapInFrame_to_inv
        (live1 := AllocMap.insert live0 stk sCap) hFr
        (fun p c hp => by
          have hne : p ≠ stk := fun h => by subst h; rw [hstkNone] at hp; cases hp
          rw [AllocMap.insert_ne _ hne]; exact hp)
        (Extra := array64 stk ws ⋆
          region (stk + BitVec.ofNat 64 (8 * cap.toNat)) (sCap - 8 * cap.toNat)) (by fperm hmL)
      clear hJbrk
      by_cases hMI : ∃ u1 u2, uCur = .max u1 u2 ∨ uCur = .imax u1 u2
      · obtain ⟨u1, u2, hEqMI⟩ := hMI
        have hCase : ∃ (p1 p2 : BitVec 64) (hdr : LeanObjHdr) (Rh R0 R1 : Mem 64 → Prop),
            cur ≠ 0#64 ∧ isTaggedScalar cur = false ∧
            (cur &&& 1#64) = 0#64 ∧ cur ≠ 1#64 ∧
            (hdr.tag = 2#8 ∨ hdr.tag = 3#8) ∧ (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ Rh) mL ∧
            (cell64 (cur + 8#64) p1 ⋆ R0) mL ∧ (cell64 (cur + 16#64) p2 ⋆ R1) mL ∧
            LiveLevelIn H p1 u1 ∧ LiveLevelIn H p2 u2 ∧
            (∀ mP, LkLiveHeapInv rt H mP →
              ∃ R0' R1', (cell64 (cur + 8#64) p1 ⋆ R0') mP ∧
                (cell64 (cur + 16#64) p2 ⋆ R1') mP) := by
          rcases hEqMI with rfl | rfl
          · rcases hcurLive with ⟨p1, p2, hcCur, h1, h2⟩
            obtain ⟨hdr, F, ht, _, _, hmC⟩ := liveCtor_sep hinvL hcCur
            obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hcCur (i := 0) (by simp)
            obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinvL hcCur (i := 1) (by simp)
            have hand : (cur &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq cur).mp hcCur.2.1
            have hne1 : cur ≠ 1#64 := fun h => by rw [h] at hand; cases hand
            refine ⟨p1, p2, hdr, _, R0, R1, hcCur.1, hcCur.2.1, hand, hne1,
              Or.inl (BitVec.eq_of_toNat_eq
                (ht.trans rfl : hdr.tag.toNat = (2#8 : BitVec 8).toNat)),
              by fperm hmC, by simpa using hR0,
              by simpa [show 8 + 1 * 8 = 16 by decide] using hR1, h1, h2, fun mP hinvP => ?_⟩
            obtain ⟨R0', hR0'⟩ := liveCtor_field_cell64 hinvP hcCur (i := 0) (by simp)
            obtain ⟨R1', hR1'⟩ := liveCtor_field_cell64 hinvP hcCur (i := 1) (by simp)
            exact ⟨R0', R1', by simpa using hR0',
              by simpa [show 8 + 1 * 8 = 16 by decide] using hR1'⟩
          · rcases hcurLive with ⟨p1, p2, hcCur, h1, h2⟩
            obtain ⟨hdr, F, ht, _, _, hmC⟩ := liveCtor_sep hinvL hcCur
            obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hcCur (i := 0) (by simp)
            obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinvL hcCur (i := 1) (by simp)
            have hand : (cur &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq cur).mp hcCur.2.1
            have hne1 : cur ≠ 1#64 := fun h => by rw [h] at hand; cases hand
            refine ⟨p1, p2, hdr, _, R0, R1, hcCur.1, hcCur.2.1, hand, hne1,
              Or.inr (BitVec.eq_of_toNat_eq
                (ht.trans rfl : hdr.tag.toNat = (3#8 : BitVec 8).toNat)),
              by fperm hmC, by simpa using hR0,
              by simpa [show 8 + 1 * 8 = 16 by decide] using hR1, h1, h2, fun mP hinvP => ?_⟩
            obtain ⟨R0', hR0'⟩ := liveCtor_field_cell64 hinvP hcCur (i := 0) (by simp)
            obtain ⟨R1', hR1'⟩ := liveCtor_field_cell64 hinvP hcCur (i := 1) (by simp)
            exact ⟨R0', R1', by simpa using hR0',
              by simpa [show 8 + 1 * 8 = 16 by decide] using hR1'⟩
        obtain ⟨p1, p2, hdr, Rh, R0, R1, h0, hns, hand, hne1, ht23, hmH, hR0, hR1, h1, h2,
          hFieldsP⟩ := hCase
        have hPack := And.intro hmL (And.intro hmH (And.intro hR0 hR1))
        clear hmL hmH hR0 hR1
        sym => fsteps_nogrp; ftactic =>
          obtain ⟨hmL, hmH, _, _⟩ := hPack; clear hfoc
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (Bool.eq_false_iff.mp hns)]; refine ⟨hdr, Rh, hmH, ?_⟩
          have htBranch : hdr.tag.setWidth 32 ≠ 0#32 ∧ hdr.tag.setWidth 32 ≠ 4#32 ∧
              hdr.tag.setWidth 32 ≠ 1#32 ∧
              (hdr.tag.setWidth 32 = 2#32 ∨ hdr.tag.setWidth 32 = 3#32) := by
            rcases ht23 with h | h <;> (rw [h]; decide)
          have hne0 := htBranch.1; have hne4 := htBranch.2.1; have hne1t := htBranch.2.2.1
          have hsp2A : ((sp - (1 : BitVec 64)) + (2 : BitVec 64)).toNat =
              (sp - (1 : BitVec 64)).toNat + 2 := by
            rw [BitVec.toNat_add, show ((2 : BitVec 64)).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          c0_hsteps_nogrp
          rintro ⟨_J23, ⟨⟩⟩ ⟨hJ23, _⟩; dsimp only [Blocks.get] at hJ23
          have hBody23 : _J23 () mL := hJ23 () mL (by
            clear hJ23
            c0_hsteps_nogrp
            rintro ⟨_Jpush, ⟨⟩⟩ ⟨hJpush, _⟩; dsimp only [Blocks.get] at hJpush
            have hPush2 : ∀ (cap' stk' : BitVec 64) (sCap' : Nat) (ws' : List (BitVec 64))
                (rg' : List RegionEntry) (mP : Mem 64),
                SameRegionsGeom regs0 rg' → stk' ≠ 0#64 → 32 ≤ cap'.toNat → cap'.toNat ≤ 65536 →
                ws'.length = cap'.toNat → 8 * cap'.toNat ≤ sCap' → sCap' ≤ 2 ^ 64 →
                (sp - (1 : BitVec 64)).toNat + 2 ≤ cap'.toNat →
                (∀ i, i < (sp - (1 : BitVec 64)).toNat → ∀ (hi : i < ws'.length),
                  ∃ u : LkLevel, LiveLevelIn H (ws'[i]'hi) u) →
                live0 stk' = none →
                (MultiHeapInv rt rg' (AllocMap.insert live0 stk' sCap') ⋆
                 array64 stk' ws' ⋆
                 region (stk' + BitVec.ofNat 64 (8 * cap'.toNat)) (sCap' - 8 * cap'.toNat) ⋆
                 Eq mR) mP →
                _Jpush (cap', stk', 1#32, ()) mP := by
              intro cap' stk' sCap' ws' rg' mP hg' hstk' hcp' hcl' hwl' hsc' hsf' hfit2 hlive'
                hsn' hmP
              refine hJpush (cap', stk', 1#32, ()) mP ?_
              clear hJpush
              have hinvP : LkLiveHeapInv rt H mP := sfLiveHeapInFrame_to_inv
                (live1 := AllocMap.insert live0 stk' sCap') hFr
                (fun p c hp => by
                  have hne : p ≠ stk' := fun h => by subst h; rw [hsn'] at hp; cases hp
                  rw [AllocMap.insert_ne _ hne]; exact hp)
                (Extra := array64 stk' ws' ⋆
                  region (stk' + BitVec.ofNat 64 (8 * cap'.toNat)) (sCap' - 8 * cap'.toNat))
                (by fperm hmP)
              obtain ⟨R0', R1', hR0', hR1'⟩ := hFieldsP mP hinvP
              c0_hsteps_nogrp
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ⟨p1, R0',
                by simpa only [show ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide,
                BitVec.add_zero] using hR0', ?_⟩
              have hf1 := array64_focus1_cl (stk := stk') (ws := ws') (i := sp - (1 : BitVec 64))
                (by omega) (by omega) (by fperm hmP)
              have hPackP := And.intro hmP (And.intro hR0' hR1')
              clear hmP hR0' hR1'
              sym => fsteps_nogrp; ftactic =>
                rename_i m4 hm4
                have hm4a := array64_unfocus1_cl (stk := stk') (v := p1) (ws := ws')
                  (i := sp - (1 : BitVec 64)) (by omega) (by omega) (by fperm hm4)
                generalize hws1Eq : ws'.set (sp - (1 : BitVec 64)).toNat p1 = ws1 at hm4a
                have hws1Len : ws1.length = ws'.length := by rw [← hws1Eq]; simp
                have hinv4 : LkLiveHeapInv rt H m4 := sfLiveHeapInFrame_to_inv
                  (live1 := AllocMap.insert live0 stk' sCap') hFr
                  (fun p c hp => by
                    have hne : p ≠ stk' := fun h => by subst h; rw [hsn'] at hp; cases hp
                    rw [AllocMap.insert_ne _ hne]; exact hp)
                  (Extra := array64 stk' ws1 ⋆
                    region (stk' + BitVec.ofNat 64 (8 * cap'.toNat)) (sCap' - 8 * cap'.toNat))
                  (by fperm hm4a)
                obtain ⟨_, R1'', _, hR1''⟩ := hFieldsP m4 hinv4
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ⟨p2, R1'', by
                  rw [BitVec.add_assoc,
                    show (8#64 : BitVec 64) + ((1 : BitVec 32).setWidth 64 <<< 3) = 16#64 by decide]
                  exact hR1'', ?_⟩
                have hsp1A : ((sp - (1 : BitVec 64)) + (1 : BitVec 64)).toNat =
                    (sp - (1 : BitVec 64)).toNat + 1 := by
                  rw [BitVec.toNat_add, show ((1 : BitVec 64)).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hf2 := array64_focus1_cl (stk := stk') (ws := ws1)
                  (i := (sp - (1 : BitVec 64)) + (1 : BitVec 64))
                  (by omega) (by omega) (by fperm hm4a)
                have hPack4 := And.intro hm4 (And.intro hm4a hR1'')
                clear hm4 hm4a hR1'' hPackP
                sym => fsteps_nogrp; ftactic =>
                  rename_i m5 hm5
                  have hm5a := array64_unfocus1_cl (stk := stk') (v := p2) (ws := ws1)
                    (i := (sp - (1 : BitVec 64)) + (1 : BitVec 64))
                    (by omega) (by omega) (by fperm hm5)
                  exact ih (cap', stk', (sp - (1 : BitVec 64)) + (2 : BitVec 64), steps + 1#64) m5
                    (by dsimp only; rw [hst1]; omega)
                    ⟨rg', sCap', ws1.set ((sp - (1 : BitVec 64)) + (1 : BitVec 64)).toNat p2,
                      hg', hstk', hcp', hcl', by simp [hws1Len, hwl'], hsc', hsf',
                      by rw [hsp2A]; omega, by rw [hst1]; omega,
                      fun i hi hi' => by
                        rw [hsp2A] at hi
                        by_cases hi2 : i = ((sp - (1 : BitVec 64)) + (1 : BitVec 64)).toNat
                        · subst hi2; exact ⟨u2, by simp only [List.getElem_set_self]; exact h2⟩
                        · rw [List.getElem_set_ne (Ne.symm hi2)]
                          subst hws1Eq
                          by_cases hi1 : i = (sp - (1 : BitVec 64)).toNat
                          · subst hi1; exact ⟨u1, by simp only [List.getElem_set_self]; exact h1⟩
                          · rw [List.getElem_set_ne (Ne.symm hi1)]
                            exact hlive' i (by omega) (by simp at hi'; exact hi'),
                      hsn', by fperm hm5a⟩
            clear hJpush
            by_cases hGrow : (sp - (1 : BitVec 64)).toNat + 2 ≤ cap.toNat
            · have hultF : cap.ult ((sp - (1 : BitVec 64)) + (2 : BitVec 64)) = false := by
                unfold BitVec.ult; rw [hsp2A]; exact decide_eq_false (by omega)
              c0_hsteps
              exact hPush2 cap stk sCap ws regs mL hgeom hstk hcapPos hcapLe hwsLen hsCapLe
                hsCapFit hGrow (fun i hi hi' => hwsLive i (by omega) hi') hstkNone hmL
            · have hultT : cap.ult ((sp - (1 : BitVec 64)) + (2 : BitVec 64)) = true := by
                unfold BitVec.ult; rw [hsp2A]; exact decide_eq_true (by omega)
              have hncap : (cap <<< (1 : Nat)).toNat = 2 * cap.toNat := by
                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl,
                  Nat.mod_eq_of_lt (by omega)]; omega
              have hncGt : (cap <<< (1 : Nat)).ule cap = false := by
                unfold BitVec.ule; rw [hncap]; exact decide_eq_false (by omega)
              by_cases hBig : 2 * cap.toNat ≤ 65536
              · have h65F : (65536#64 : BitVec 64).ult (cap <<< (1 : Nat)) = false := by
                  unfold BitVec.ult; rw [hncap, show (65536#64 : BitVec 64).toNat = 65536 from rfl]
                  exact decide_eq_false (by omega)
                c0_hsteps
                apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                refine sfArray64_realloc8_step hstk (by omega) (by omega) (by omega) hwsLen
                  hsCapLe hsCapFit hstkNone (by fperm hmL) fun np mN hres => ?_
                rcases hres with ⟨rfl, hmO⟩ |
                    ⟨rgN, sCapN, wsN, hgN, hnp0, hscN, hsfN, hnpNone, hlenN, htakeN, hmN⟩
                · clear ih; c0_hsteps
                  exact hFail regs mN hgeom (by fperm hmO)
                · c0_hsteps
                  exact hPush2 (cap <<< (1 : Nat)) np sCapN wsN rgN mN
                    (sf_geom_trans hgeom hgN) hnp0 (by omega) (by omega) (by omega) (by omega)
                    hsfN (by omega)
                    (fun i hi hi' => by
                      have heq : wsN[i]'hi' = ws[i]'(by omega) := by
                        have h0 := congrArg (fun xs => xs[i]?) htakeN
                        simp only [List.getElem?_take_of_lt (by omega : i < cap.toNat),
                          List.getElem?_eq_getElem hi',
                          List.getElem?_eq_getElem (by omega : i < ws.length)] at h0
                        exact Option.some.inj h0
                      rw [heq]; exact hwsLive i (by omega) (by omega))
                    hnpNone (by fperm hmN)
              · have h65T : (65536#64 : BitVec 64).ult (cap <<< (1 : Nat)) = true := by
                  unfold BitVec.ult; rw [hncap, show (65536#64 : BitVec 64).toNat = 65536 from rfl]
                  exact decide_eq_true (by omega)
                clear ih; c0_hsteps; exact hFail regs mL hgeom hmL)
          clear hJ23
          rcases htBranch.2.2.2 with h23eq | h23eq <;> (rw [h23eq]; c0_hsteps; exact hBody23)
      cases uCur with
      | max _ _ => exact absurd ⟨_, _, Or.inl rfl⟩ hMI
      | imax _ _ => exact absurd ⟨_, _, Or.inr rfl⟩ hMI
      | zero =>
        rw [LiveLevelIn, LkLevel.Realizes] at hcurLive; subst hcurLive
        have hPack := And.intro trivial hmL; clear hmL ih
        sym => fsteps_nogrp <;> ftactic => exact hPop
      | mvar nm =>
        rcases hcurLive with ⟨_, hcCur, _⟩
        obtain ⟨hdr, F, ht, _, _, hmC⟩ := liveCtor_sep hinvL hcCur
        have h0 : cur ≠ 0#64 := hcCur.1
        have hnsCur : isTaggedScalar cur = false := hcCur.2.1
        have hand : (cur &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq cur).mp hnsCur
        have hne1 : cur ≠ 1#64 := fun h => by rw [h] at hand; cases hand
        have hPack := And.intro hmL hmC; clear hmL hmC ih
        sym => fsteps_nogrp; ftactic =>
          obtain ⟨hmL, hmC⟩ := hPack; clear hfoc
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (Bool.eq_false_iff.mp hnsCur)]; refine ⟨hdr, _, by fperm hmC, ?_⟩
          rw [BitVec.eq_of_toNat_eq (ht.trans rfl : hdr.tag.toNat = (5#8 : BitVec 8).toNat)]
          c0_hsteps; exact hFail regs mL hgeom hmL
      | param nm =>
        rcases hcurLive with ⟨np, hcCur, hnm⟩
        obtain ⟨hdr, F, ht, _, _, hmC⟩ := liveCtor_sep hinvL hcCur
        obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hcCur (i := 0) (by simp)
        have h0 : cur ≠ 0#64 := hcCur.1
        have hnsCur : isTaggedScalar cur = false := hcCur.2.1
        have hand : (cur &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq cur).mp hnsCur
        have hne1 : cur ≠ 1#64 := fun h => by rw [h] at hand; cases hand
        have hPack := And.intro hmL (And.intro hmC hR0); clear hmL hmC hR0 ih
        sym => fsteps_nogrp; ftactic =>
          obtain ⟨hmL, hmC, hR0⟩ := hPack; clear hfoc
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (Bool.eq_false_iff.mp hnsCur)]; refine ⟨hdr, _, by fperm hmC, ?_⟩
          rw [BitVec.eq_of_toNat_eq (ht.trans rfl : hdr.tag.toNat = (4#8 : BitVec 8).toNat)]
          c0_hsteps
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ⟨np, R0, by simpa using hR0, ?_⟩; c0_hsteps
          apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_in_list_ro ro hnd
          dsimp only [vals, Arg.val, sfScNameInListRoSpec]
          refine ⟨rt, H, lps, nm, hinvL, hlps, hnm, fun rc => ?_⟩
          by_cases hrc : rc = 0#32
          · subst hrc; c0_hsteps; exact hFail regs mL hgeom hmL
          · c0_hsteps; exact hPop
      | succ u' =>
        rcases hcurLive with ⟨up, hcCur, hu'⟩
        obtain ⟨hdr, F, ht, _, _, hmC⟩ := liveCtor_sep hinvL hcCur
        obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hcCur (i := 0) (by simp)
        have h0 : cur ≠ 0#64 := hcCur.1
        have hnsCur : isTaggedScalar cur = false := hcCur.2.1
        have hand : (cur &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq cur).mp hnsCur
        have hne1 : cur ≠ 1#64 := fun h => by rw [h] at hand; cases hand
        have hPack := And.intro hmL (And.intro hmC hR0); clear hmL hmC hR0
        sym => fsteps_nogrp; ftactic =>
          obtain ⟨hmL, hmC, hR0⟩ := hPack; clear hfoc
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (Bool.eq_false_iff.mp hnsCur)]; refine ⟨hdr, _, by fperm hmC, ?_⟩
          rw [BitVec.eq_of_toNat_eq (ht.trans rfl : hdr.tag.toNat = (1#8 : BitVec 8).toNat)]
          have hsp1Add : ((sp - (1 : BitVec 64)) + (1 : BitVec 64)).toNat =
              (sp - (1 : BitVec 64)).toNat + 1 := by
            rw [BitVec.toNat_add, show ((1 : BitVec 64)).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hNoGrow : cap.ult ((sp - (1 : BitVec 64)) + (1 : BitVec 64)) = false := by
            unfold BitVec.ult; rw [hsp1Add]; exact decide_eq_false (by omega)
          c0_hsteps_nogrp
          rintro ⟨_Jsucc, ⟨⟩⟩ ⟨hJsucc, _⟩; dsimp only [Blocks.get] at hJsucc
          c0_hsteps_nogrp
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ⟨up, R0, by simpa using hR0, ?_⟩
          have hsh : BitVec.ofNat 64 (8 * (sp - (1 : BitVec 64)).toNat) =
              (sp - (1 : BitVec 64)) * (8 : BitVec 64) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, show ((8 : BitVec 64)).toNat = 8 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          obtain ⟨hStOk, hm3a⟩ := store_array64 (i := (sp - (1 : BitVec 64)).toNat) up (by omega)
            (by fperm hmL : (array64 stk ws ⋆
              (MultiHeapInv rt regs (AllocMap.insert live0 stk sCap) ⋆
               region (stk + BitVec.ofNat 64 (8 * cap.toNat)) (sCap - 8 * cap.toNat) ⋆ Eq mR)) mL)
          rw [hsh] at hStOk hm3a
          refine ⟨hStOk, ?_⟩
          c0_hsteps
          exact ih (cap, stk, (sp - (1 : BitVec 64)) + (1 : BitVec 64), steps + 1#64) _
            (by dsimp only; rw [hst1]; omega)
            ⟨regs, sCap, ws.set (sp - (1 : BitVec 64)).toNat up, hgeom, hstk, hcapPos, hcapLe,
              by simp [hwsLen], hsCapLe, hsCapFit, by rw [hsp1Add]; omega, by rw [hst1]; omega,
              fun i hi hi' => by
                by_cases hie : i = (sp - (1 : BitVec 64)).toNat
                · subst hie; exact ⟨u', by simp only [List.getElem_set_self]; exact hu'⟩
                · rw [List.getElem_set_ne (Ne.symm hie)]
                  exact hwsLive i (by rw [hsp1Add] at hi; omega) (by simp at hi'; exact hi'),
              hstkNone, by dsimp only [Arg.val]; fperm hm3a⟩

@[expose] def sfScLevelListClosedGenSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, us, lparams, ()) m Q _ =>
    rt ≠ 0#64 ∧
    ∃ (H : LkHeapMap) (usV : List LkLevel) (lps : List LkName)
      (regs0 : List RegionEntry) (live0 : AllocMap) (mR : Mem 64),
      LkLiveHeapInv rt H m ∧
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) usV us ∧
      LiveLpsIn H lparams lps ∧ (MultiHeapInv rt regs0 live0 ⋆ Eq mR) m ∧
      ∀ (rc : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs0 regs' → (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' → Q (rc, ()) m'

theorem sfCanonΓL1_has_sc_level_list_closed_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_level_list_closed" sfScLevelListClosedGenSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_cl (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil] using
      lkCore_sub_of_parts (List.nil_sublist _) hObj (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hCk : List.Sublist [lk_sc_level_closed, lk_sc_level_list_closed] lkStd3CleanCheck_fns :=
    list_sub_filt_cl (fun (f : Fn) =>
      f.name == "lk_sc_level_closed" || f.name == "lk_sc_level_list_closed") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_level_closed]) (f := lk_sc_level_list_closed)
    (by simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using
      scCache_sub_rtCoreEnv hCore (List.nil_sublist _) (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_level_list_closed_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, pool, us, lparams, ⟨⟩⟩ m0 Q ⟨hrt0, H, us0, lps, regs0, live0, mR,
    hinv0, hus0, hlps, hm0, hQ⟩
  dsimp [lk_sc_level_list_closed]; unfold Func.wp lk_sc_level_list_closed_body
  have hFr : SfLiveHeapInFrame rt H live0 mR := sfLiveHeapInFrame_of_inv hinv0 hm0
  c0_hsteps_nogrp
  refine wp_while_record_mem (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × List LkLevel)
    (fun s => (s.1, s.2.1, ())) (fun s => 256 - s.2.1.toNat)
    (fun s mL => s.2.1.toNat ≤ 256 ∧
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) s.2.2 s.1 ∧
      ∃ regs, SameRegionsGeom regs0 regs ∧ (MultiHeapInv rt regs live0 ⋆ Eq mR) mL)
    (fun _L hL => hL (us, 0#32, us0) m0 ⟨Nat.zero_le _, hus0, regs0, SameRegionsGeom.refl _, hm0⟩)
    fun _L ⟨cur, steps, xs⟩ mL ⟨hle, hxs, regs, hgeom, hmL⟩ ih => ?_
  dsimp only [Blocks.get] at hle hxs ⊢
  by_cases hlt : steps.toNat < 256
  · have hult : steps.ult 256#32 = true := by simp [BitVec.ult, hlt]
    have hinvL : LkLiveHeapInv rt H mL := sfLiveHeapInFrame_to_inv hFr (fun _ _ h => h)
      (Extra := emp) (by simpa [sep_emp] using hmL)
    rcases liveList_step_cl hinvL hxs with ⟨rfl, rfl⟩ |
        ⟨hd, tl, hp, tp, hdr, Rh, R0, R1, rfl, hne, hns, hand, ht, hmH, hR0, hR1, hhd, htl⟩
    · clear ih; c0_hsteps; exact hQ 1#32 regs mL hgeom hmL
    have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hne1 : cur ≠ 1#64 := fun h => by subst h; cases hand
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨hp, R0, by simpa using hR0, ?_⟩; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_level_closed_gen ro hnd
    dsimp only [vals, Arg.val, sfScLevelClosedGenSpec]
    refine ⟨hrt0, H, hd, lps, regs, live0, mR, hinvL, hhd, hlps, hmL, fun rc rg1 m1 hg1 hm1 => ?_⟩
    by_cases hrc : rc = 0#32
    · subst hrc; clear ih; c0_hsteps; exact hQ 0#32 rg1 m1 (sf_geom_trans hgeom hg1) hm1
    have hinv1 : LkLiveHeapInv rt H m1 := sfLiveHeapInFrame_to_inv hFr (fun _ _ h => h)
      (Extra := emp) (by simpa [sep_emp] using hm1)
    rcases hxs with ⟨_, tp', hc', _, _⟩
    obtain ⟨R1', hR1'⟩ := liveCtor_field_cell64 hinv1 hc' (i := 1) (by simp)
    have htpEq : tp' = tp := by
      obtain ⟨R1a, hR1a⟩ := liveCtor_field_cell64 hinvL hc' (i := 1) (by simp)
      have a := loadVal_cell64 (by simpa [show 8 + 1 * 8 = 16 by decide] using hR1a :
        (cell64 (cur + 16#64) tp' ⋆ _) mL)
      have b := loadVal_cell64 hR1; rw [a] at b; exact Option.some.inj b
    subst tp'
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]
    refine ⟨tp, R1', by simpa [show 8 + 1 * 8 = 16 by decide, BitVec.add_assoc] using hR1', ?_⟩
    have hnext := ih (tp, steps + 1#32, tl) m1 (by dsimp only; rw [hs1]; omega)
      ⟨by dsimp only; rw [hs1]; omega, htl, rg1, sf_geom_trans hgeom hg1, hm1⟩
    clear ih; c0_hsteps; exact hnext
  · have hult : steps.ult 256#32 = false := by simp [BitVec.ult, hlt]
    clear ih
    by_cases hcur1 : cur = 1#64 <;> (try subst hcur1) <;> c0_hsteps <;>
      exact hQ _ regs mL hgeom hmL

end

#assert_std3 SfLocalEnvLiveTable
#assert_std3 SfEnvTableInFrame
#assert_std3 sfEnvTableInFrame_to_mem
#assert_std3 sfEnvFindEntryStateLiveRoSpec
#assert_std3 sfCanonΓL1_has_env_find_entry_state_liveRo
#assert_std3 sfEnvIsEntryCleanLiveRoSpec
#assert_std3 sfCanonΓL1_has_env_is_entry_clean_liveRo
#assert_std3 sfEnvSetEntryCleanLiveSpec
#assert_std3 sfCanonΓL1_has_env_set_entry_clean_live
#assert_std3 sfScEnvFindLocalRoSpec
#assert_std3 sfCanonΓL1_has_sc_env_find_local_ro
#assert_std3 sfScNameInListRoSpec
#assert_std3 sfCanonΓL1_has_sc_name_in_list_ro
#assert_std3 sfScNameOk0RoSpec
#assert_std3 sfCanonΓL1_has_sc_name_ok0_ro
#assert_std3 sfScNameListOk0RoSpec
#assert_std3 sfCanonΓL1_has_sc_name_list_ok0_ro
#assert_std3 sfScCinfoNamesOk0RoSpec
#assert_std3 sfCanonΓL1_has_sc_cinfo_names_ok0_ro
#assert_std3 sfScLevelClosedGenSpec
#assert_std3 sfCanonΓL1_has_sc_level_closed_gen
#assert_std3 sfScLevelListClosedGenSpec
#assert_std3 sfCanonΓL1_has_sc_level_list_closed_gen

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpClean
