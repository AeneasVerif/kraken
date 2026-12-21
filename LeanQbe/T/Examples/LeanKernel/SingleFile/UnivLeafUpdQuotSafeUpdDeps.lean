/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeLvl
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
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
# Core Callee Total-Safety WPs for `lk_env_update_clean_single`
(`SingleFile/UnivLeafUpdQuotSafeUpdDeps`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`) proving real-C0 WPs for:
1. `lk_sc_env_find_local`, `lk_sc_cinfo_names_ok` (`axInfo`/`defnInfo`/`thmInfo`, `blk = 0#64`),
   and `lk_env_set_entry_clean` (`sfSafeEnvInv_set_clean_bit`),
2. `lk_sc_level_closed` and `lk_sc_level_list_closed` (heap-allocated 1-word DFS stack),
3. `lk_sc_expr_deps_clean` (`blk = 0#64`, heap-allocated `LkLeafHmap` + 2-word DFS stack). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdDeps

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsContainers Runtime.ProofsHashMap
open Core.Abstract Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgCommon
open Env.Environment Env.Decl Env.Spec Env.ProofsUpstreamBase Env.ProofsDecl Env.ProofsEnv
open Env.ProofsEnvMut Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open TypeChecker.EngineWpState
open Kernel FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv
open UnivModeVTotalSafeRo
open UnivTcCicEnvWpLvlChk
open UnivAddDeclLeafTotalSafeBase UnivAddDeclLeafTotalSafeLvl UnivAddDeclLeafTotalSafeStructBase
open UnivLeafUpdQuotSafeUpdRo
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafUpdQuotSafeUpdDeps leaked arch imports: {arch.toList}"

public section

/-! ## 1. Env Lookup, Single-Decl Names-Ok, & Clean-Bit Set WPs -/

private theorem bv64_and_mask_lt {cap : BitVec 64} (hne : cap ≠ 0#64)
    (_hpow : (cap &&& (cap - 1#64)) = 0#64) (x : BitVec 64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hpos : 0 < cap.toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
  have hle : (x &&& (cap - 1#64)).toNat ≤ (cap - 1#64).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ cap.toNat; omega)]; rfl
  omega

private theorem bv64_mul32_eq (idx : BitVec 64) (h : idx.toNat * 32 < 2 ^ 64) :
    idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

theorem ro_name_hash_step {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {nmV : LkName}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hnm : LiveNameIn H p nmV) (hm : (Eq mObj ⋆ R) m)
    (hQ : ∀ hv : BitVec 64, Q (hv, ()) m) : lkNameHashSpec (p, ()) m Q X := by
  dsimp only [lkNameHashSpec]
  have hrn := lkDecodeObjsRo_roName hRo hnm
  cases nmV with
  | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ _
  | str _ _ | num _ _ =>
    rcases hrn with ⟨_, _, _, _, hev, _, _, _, _, ⟨Rh, hmh⟩, _, _⟩
    rw [ite_eq_right (by unfold isTaggedScalar; simp [hev])]
    have hL := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmh) hm
    exact ⟨_, Rh ⋆ R, by framecalc using hL, hQ _⟩

@[expose] def lkScEnvFindLocalRoSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, envRaw, nm, ()) m Q _ =>
    ∃ (st : DecodeSt) (d : LkDecodeEnvData) (nmV : LkName) (mObj : Mem 64)
      (R1 R2 : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LkDecodeObjsRo st.1 mObj ∧ LiveNameIn st.1 nm nmV ∧
      (Eq mObj ⋆ R1) m ∧ (d.mem st envRaw ⋆ R2) m ∧ ∀ r : BitVec 64, Q (r, ()) m

theorem lk_sc_env_find_local_ro_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hNeq : Γ.Has "lk_name_eq" lkNameEqRoSpec) :
    ∀ xs m Q X, lkScEnvFindLocalRoSpec xs m Q X →
      Func.wp Γ lk_sc_env_find_local.body xs m Q X := by
  dsimp [lk_sc_env_find_local]
  rintro ⟨pool, envRaw, nm, ⟨⟩⟩ m Q X ⟨st, d, nmV, mObj, R1, R2, hEnv, hRo, hnm, hmRo, hmEnv, hQ⟩
  unfold Func.wp lk_sc_env_find_local_body
  have hev0 := hEnv.1; have hnm0 := ro_liveName_ne0 hnm
  obtain ⟨mE, mR2, hu, hd, hEm, _⟩ := sep_iff.mp hmEnv
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mR2) m := by
      have t := sep_iff.mpr ⟨mE, mR2, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    unfold lkEnvFullMem lkEnvStructMem at hM0
    sym => fsteps
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    cases htok' : d.tokEs with
    | none => rw [htok'] at htok; cases htok
    | some allocSz =>
    rw [htok'] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2)) m := by
      have t := sep_iff.mpr ⟨mE, mR2, hu, hd, hMemE, rfl⟩; framecalc using t
    have hUnf : (cell64 envRaw d.es ⋆ cell64 (envRaw + 8#64) d.cap ⋆
        cell64 (envRaw + 48#64) 0#64 ⋆
        (cell64 (envRaw + 16#64) d.len ⋆ cell64 (envRaw + 24#64) d.tombs ⋆
         cell (t := i32) (envRaw + 32#64) d.qi ⋆ cell (t := i32) (envRaw + 36#64) d.tl ⋆
         cell64 (envRaw + 40#64) d.ver ⋆ cell64 (envRaw + 56#64) d.upGen ⋆
         lkEnvSlots d.es d.slots ⋆
         lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2)) m := by
      unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll
    let Rsl : Mem 64 → Prop :=
      lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
      lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2
    have hms : (lkEnvSlots d.es d.slots ⋆ Rsl) m := by dsimp only [Rsl]; framecalc using hAll
    have hSave : True → _ := fun _ => And.intro hms hmRo
    clear hAll hmEnv hms hmRo
    sym => fsteps_nogrp; ftactic =>
      have ⟨hms, hmRo⟩ := hSave trivial; clear hSave hUnf
      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
      refine ro_name_hash_step hRo hnm hmRo fun h0 => ?_
      let mask := d.cap - 1#64
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => d.cap.toNat - s.2.toNat)
        (fun s => s.1.toNat < d.cap.toNat ∧ s.2.toNat ≤ d.cap.toNat)
        (fun _ => Eq m) emp
        (fun _L hL => hL (h0 &&& mask, 0#64) m
          ⟨bv64_and_mask_lt hcapNe hpow h0, Nat.zero_le _⟩ (by rw [sep_emp]))
        fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hilt hsle ⊢
      by_cases hslt : step.toNat < d.cap.toNat
      · have hult : step.ult d.cap = true := by simp [BitVec.ult, hslt]
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm32 := bv64_mul32_eq idx (by omega)
        have hsp := lkEnvSlots_split d.es d.slots idx.toNat (by omega)
        have hmSlot : ((d.slots[idx.toNat]'(by omega)).atPtr (d.es + idx * 32#64) ⋆
            (lkEnvSlots d.es (d.slots.take idx.toNat) ⋆
             lkEnvSlots (d.es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
               (d.slots.drop (idx.toNat + 1)) ⋆ Rsl)) m := by
          rw [hm32]; rw [hsp] at hms; framecalc using hms
        unfold LkEnvSlot.atPtr at hmSlot
        have hNext : _L ((idx + 1#64) &&& mask, step + 1#64, ()) m :=
          ih ((idx + 1#64) &&& mask, step + 1#64) m (by dsimp only; rw [hs1]; omega)
            ⟨bv64_and_mask_lt hcapNe hpow _, by dsimp only; rw [hs1]; omega⟩ (by rw [sep_emp])
        have hSaveRo : True → _ := fun _ => hmRo; clear hms hmRo
        by_cases hst0 : ((d.slots[idx.toNat]'(by omega)).state &&& 3#64) = 0#64
        · clear ih hNext hSaveRo; sym => fsteps
        · by_cases hst1 : ((d.slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64 ∧
              (d.slots[idx.toNat]'(by omega)).hash = h0
          · rcases hst1 with ⟨hs1eq, hheq⟩
            obtain ⟨snm, _, hSnm, _⟩ := hsnd _ (List.getElem_mem _) hs1eq
            by_cases hptrEq : (d.slots[idx.toNat]'(by omega)).name = nm
            · clear ih hNext hSaveRo; sym => fsteps
            · clear ih; sym => fsteps; ftactic =>
                have hmRo := hSaveRo trivial; clear hSaveRo
                apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val]
                refine ro_name_eq_step hRo hSnm hnm hmRo fun r hr => ?_
                clear hmRo
                rcases hr with rfl | rfl <;> (sym => fsteps)
          · clear ih hSaveRo
            by_cases hs1eq : ((d.slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64
            · have hneH : (d.slots[idx.toNat]'(by omega)).hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩
              sym => fsteps
            · sym => fsteps
      · have hult : step.ult d.cap = false := by simp [BitVec.ult, hslt]
        clear ih hms hmRo; sym => fsteps

@[expose] def lkScCinfoNamesOkSingleRoSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_pool, envRaw, blk, nm, ci, ()) m Q _ =>
    blk = 0#64 ∧
    ∃ (st : DecodeSt) (d : LkDecodeEnvData) (nmV : LkName) (ciV : LkConstInfo) (mObj : Mem 64)
      (R1 R2 : Mem 64 → Prop),
      (match ciV with | .axInfo _ | .defnInfo _ | .thmInfo _ => True | _ => False) ∧
      sfSafeEnvInv st envRaw d ∧ LkDecodeObjsRo st.1 mObj ∧
      LiveNameIn st.1 nm nmV ∧ LiveCInfoIn st.1 ci ciV ∧
      (Eq mObj ⋆ R1) m ∧ (d.mem st envRaw ⋆ R2) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_sc_cinfo_names_ok_single_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNls : Γ.Has "lk_sc_name_list_ok" lkScNameListOkNullRoSpec) :
    ∀ xs m Q X, lkScCinfoNamesOkSingleRoSpec xs m Q X →
      Func.wp Γ lk_sc_cinfo_names_ok.body xs m Q X := by
  dsimp [lk_sc_cinfo_names_ok]
  rintro ⟨pool, envRaw, blk, nm, ci, ⟨⟩⟩ m Q X
    ⟨rfl, st, d, nmV, ciV, mObj, R1, R2, hKind, hEnv, hRo, hnm, hci, hmRo, hmEnv, hQ⟩
  unfold Func.wp lk_sc_cinfo_names_ok_body
  cases ciV with
  | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ => cases hKind
  | axInfo av =>
    rcases hci with ⟨vp, hCi, _⟩
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hCi hmRo ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCi hmRo ?_; sym => fsteps; ftactic => exact Or.inr rfl
  | defnInfo dv =>
    rcases dv with ⟨_, _, _, _, allV⟩
    rcases hci with ⟨vp, hCi, cvp, valp, hp, allp, hV, _, _, _, hall⟩
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hCi hmRo ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCi hmRo ?_; sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get3 hRo hV hmRo ?_
      apply wp_call_of_spec; apply hNls; dsimp only [vals, Arg.val, lkScNameListOkNullRoSpec]
      exact ⟨rfl, st, d, allV, mObj, R1, R2, hEnv, hRo, Or.inr ⟨nmV, hnm⟩, hall, hmRo, hmEnv, hQ⟩
  | thmInfo tv =>
    rcases tv with ⟨_, _, allV⟩
    rcases hci with ⟨vp, hCi, cvp, valp, allp, hV, _, _, hall⟩
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hCi hmRo ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCi hmRo ?_; sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get2 hRo hV hmRo ?_
      apply wp_call_of_spec; apply hNls; dsimp only [vals, Arg.val, lkScNameListOkNullRoSpec]
      exact ⟨rfl, st, d, allV, mObj, R1, R2, hEnv, hRo, Or.inr ⟨nmV, hnm⟩, hall, hmRo, hmEnv, hQ⟩

private theorem clean_bit_and3 (x : BitVec 64) :
    ((x ||| 0x0000000100000000#64) &&& 3#64) = (x &&& 3#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h2
  · simp [BitVec.getLsbD, show Nat.testBit 4294967296 0 = false by decide]
  · simp [BitVec.getLsbD, show Nat.testBit 4294967296 1 = false by decide]
  · have h3 : (3#64 : BitVec 64).getLsbD i = false := by
      simp [BitVec.getLsbD]
      have hpow : 4 ≤ 2 ^ i := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h2
      exact Nat.testBit_lt_two_pow (by omega)
    simp [h3]

private theorem list_countP_set_of_eq {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (j : Nat) (hj : j < xs.length) (y : α),
      p y = p (xs[j]'hj) → (xs.set j y).countP p = xs.countP p
  | [], _, hj, _, _ => by cases hj
  | x :: xs, 0, _, y, hp => by simp [List.countP_cons, hp]
  | x :: xs, j + 1, hj, y, hp => by
    simp only [List.set_cons_succ, List.countP_cons]
    have ih := list_countP_set_of_eq p xs j (by simpa using hj) y hp
    omega

private theorem bagOfEnvSlots_set_clean :
    ∀ (ss : List LkEnvSlot) (j : Nat) (hj : j < ss.length),
      bagOfEnvSlots
        (ss.set j { ss[j]'hj with state := (ss[j]'hj).state ||| 0x0000000100000000#64 }) =
      bagOfEnvSlots ss
  | [], _, hj => by cases hj
  | s :: ss, 0, _ => by simp [bagOfEnvSlots, clean_bit_and3]
  | s :: ss, j + 1, hj => by
    simp only [List.set_cons_succ, List.getElem_cons_succ, bagOfEnvSlots]
    rw [bagOfEnvSlots_set_clean ss j (by simpa using hj)]

theorem sfSafeEnvInv_set_clean_bit {st : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    {j : Nat} (hj : j < d.slots.length) (hEnv : sfSafeEnvInv st envRaw d) :
    let s := d.slots[j]'hj
    let d' : LkDecodeEnvData :=
      { d with slots := d.slots.set j { s with state := s.state ||| 0x0000000100000000#64 } }
    d'.bag = d.bag ∧ sfSafeEnvInv st envRaw d' := by
  intro s d'
  have hbag : d'.bag = d.bag := by
    dsimp only [d', LkDecodeEnvData.bag]; exact bagOfEnvSlots_set_clean d.slots j hj
  refine ⟨hbag, hEnv.1, (fun hes0 => by
    have h0 := hEnv.2.1 hes0; rw [h0.2.2.2.1] at hj; cases hj), fun hesNe => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hEnv.2.2 hesNe
  have hGet : ∀ (k : Nat) (hk : k < d'.slots.length),
      ((d'.slots[k]'hk).state &&& 3#64) = ((d.slots[k]'(by simpa [d'] using hk)).state &&& 3#64) ∧
      (d'.slots[k]'hk).name = (d.slots[k]'(by simpa [d'] using hk)).name ∧
      (d'.slots[k]'hk).hash = (d.slots[k]'(by simpa [d'] using hk)).hash ∧
      (d'.slots[k]'hk).cinfo = (d.slots[k]'(by simpa [d'] using hk)).cinfo := fun k hk => by
    by_cases hkj : k = j
    · subst hkj; simp [d', s, List.getElem_set_self, clean_bit_and3]
    · simp [d', List.getElem_set_ne (Ne.symm hkj)]
  refine ⟨h1, h2, h3, h4, h5, h6, by simp [d', h7], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc := list_countP_set_of_eq (fun x : LkEnvSlot => (x.state &&& 3#64) == 1#64) d.slots j hj
      { s with state := s.state ||| 0x0000000100000000#64 } (by dsimp only; rw [clean_bit_and3])
    dsimp only [d', lkEnvCountUsed]; exact hc.trans h8
  · have hc := list_countP_set_of_eq (fun x : LkEnvSlot => (x.state &&& 3#64) == 2#64) d.slots j hj
      { s with state := s.state ||| 0x0000000100000000#64 } (by dsimp only; rw [clean_bit_and3])
    dsimp only [d', lkEnvCountTombs]; exact hc.trans h9
  · dsimp only [LkEnvProbeWf] at h10 ⊢
    intro k hk hst dd hdd
    have hk0 : k < d.slots.length := by simpa [d'] using hk
    have hgk := hGet k hk
    have hst0 : ((d.slots[k]'hk0).state &&& 3#64) = 1#64 := by rwa [← hgk.1]
    have hlenEq : d'.slots.length = d.slots.length := by simp [d']
    have hprobe := h10 k hk0 hst0 dd (by simpa [hlenEq, hgk.2.2.1] using hdd)
    have hidxLt : ((d'.slots[k]'hk).hash.toNat % d'.slots.length + dd) % d'.slots.length <
        d'.slots.length := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
    rw [(hGet _ hidxLt).1]; simpa [hlenEq, hgk.2.2.1] using hprobe
  · intro x hx hxu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hgk := hGet k hk
    rw [hgk.1] at hxu; rw [hgk.2.1, hgk.2.2.1, hgk.2.2.2]
    exact h11 _ (List.getElem_mem _) hxu
  · intro x hx hxu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hgk := hGet k hk
    rw [hgk.1] at hxu; rw [hgk.2.1]
    exact h12 _ (List.getElem_mem _) hxu
  · intro i1 i2 hi1 hi2 hu1 hu2 nm hn1 hn2
    have hg1 := hGet i1 hi1; have hg2 := hGet i2 hi2
    rw [hg1.1] at hu1; rw [hg2.1] at hu2; rw [hg1.2.1] at hn1; rw [hg2.2.1] at hn2
    exact h13 i1 i2 (by simpa [d'] using hi1) (by simpa [d'] using hi2) hu1 hu2 nm hn1 hn2

@[expose] def lkEnvSetEntryCleanRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, envRaw, nm, ()) m Q _ =>
    ∃ (st : DecodeSt) (d : LkDecodeEnvData) (nmV : LkName) (mObj : Mem 64)
      (R1 R2 : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LkDecodeObjsRo st.1 mObj ∧ LiveNameIn st.1 nm nmV ∧
      (Eq mObj ⋆ R1) m ∧ (d.mem st envRaw ⋆ R2) m ∧
      ∀ (rc : BitVec 32) (d' : LkDecodeEnvData) (m' : Mem 64),
        d'.bag = d.bag → sfSafeEnvInv st envRaw d' →
        (d'.mem st envRaw ⋆ R2) m' → Q (rc, ()) m'

theorem lk_env_set_entry_clean_ro_wp (Γ : Env)
    (hCv : Γ.Has "lk_env_clean_valid" lkEnvCleanValidSpec)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hNeq : Γ.Has "lk_name_eq" lkNameEqRoSpec) :
    ∀ xs m Q X, lkEnvSetEntryCleanRoSpec xs m Q X →
      Func.wp Γ lk_env_set_entry_clean.body xs m Q X := by
  dsimp [lk_env_set_entry_clean]
  rintro ⟨pool, envRaw, nm, ⟨⟩⟩ m Q X ⟨st, d, nmV, mObj, R1, R2, hEnv, hRo, hnm, hmRo, hmEnv, hQ⟩
  unfold Func.wp lk_env_set_entry_clean_body
  have hev0 := hEnv.1; have hnm0 := ro_liveName_ne0 hnm
  obtain ⟨mE, mR2, hu, hd, hEm, hR2⟩ := sep_iff.mp hmEnv
  have hRet0 : Q (0#32, ()) m := hQ 0#32 d m rfl hEnv hmEnv
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mR2) m := by
      have t := sep_iff.mpr ⟨mE, mR2, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    unfold lkEnvFullMem lkEnvStructMem at hM0
    clear hmEnv hEm hmRo
    apply wp_call_of_spec; apply hCv; dsimp only [vals, Arg.val, lkEnvCleanValidSpec]
    rw [ite_eq_right hev0]
    refine ⟨0#64, _, by framecalc using hM0, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨d.qi, _, by framecalc using hM0, ?_⟩
    by_cases hq : (d.qi &&& 0x100#32) ≠ 0#32
    · rw [ite_eq_left hq]; sym => fsteps; ftactic => exact hRet0
    · rw [ite_eq_right hq]; sym => fsteps; ftactic => exact hRet0
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    cases htok' : d.tokEs with
    | none => rw [htok'] at htok; cases htok
    | some allocSz =>
    rw [htok'] at hEm; rcases hEm with ⟨htok1, htok2, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2)) m := by
      have t := sep_iff.mpr ⟨mE, mR2, hu, hd, hMemE, rfl⟩; framecalc using t
    have hUnf : (cell64 envRaw d.es ⋆ cell64 (envRaw + 8#64) d.cap ⋆
        cell64 (envRaw + 16#64) d.len ⋆ cell64 (envRaw + 24#64) d.tombs ⋆
        cell (t := i32) (envRaw + 32#64) d.qi ⋆ cell (t := i32) (envRaw + 36#64) d.tl ⋆
        cell64 (envRaw + 40#64) d.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
        cell64 (envRaw + 56#64) d.upGen ⋆ lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2) m := by
      unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll
    have hSave : True → _ := fun _ => And.intro hAll hmRo
    clear hAll hmEnv hmRo
    apply wp_call_of_spec; apply hCv; dsimp only [vals, Arg.val, lkEnvCleanValidSpec]
    rw [ite_eq_right hev0]
    refine ⟨0#64, _, by framecalc using hUnf, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨d.qi, _, by framecalc using hUnf, ?_⟩
    by_cases hq : (d.qi &&& 0x100#32) ≠ 0#32
    · rw [ite_eq_left hq]
      sym => fsteps_nogrp; ftactic =>
        have ⟨hAll, hmRo⟩ := hSave trivial; clear hSave hUnf
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
        refine ro_name_hash_step hRo hnm hmRo fun h0 => ?_
        let mask := d.cap - 1#64
        refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
          (fun s => (s.1, s.2, ())) (fun s => d.cap.toNat - s.2.toNat)
          (fun s => s.1.toNat < d.cap.toNat ∧ s.2.toNat ≤ d.cap.toNat)
          (fun _ => Eq m) emp
          (fun _L hL => hL (h0 &&& mask, 0#64) m
            ⟨bv64_and_mask_lt hcapNe hpow h0, Nat.zero_le _⟩ (by rw [sep_emp]))
          fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle⟩ hm1 ih => ?_
        rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hilt hsle ⊢
        by_cases hslt : step.toNat < d.cap.toNat
        · have hult : step.ult d.cap = true := by simp [BitVec.ult, hslt]
          have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hm32 := bv64_mul32_eq idx (by omega)
          have hidxLt : idx.toNat < d.slots.length := by omega
          have hsp := lkEnvSlots_split d.es d.slots idx.toNat hidxLt
          have hmSlot : ((d.slots[idx.toNat]'hidxLt).atPtr (d.es + idx * 32#64) ⋆
              (lkEnvSlots d.es (d.slots.take idx.toNat) ⋆
               lkEnvSlots (d.es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                 (d.slots.drop (idx.toNat + 1)) ⋆
               lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
               lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2)) m := by
            rw [hm32]; rw [hsp] at hAll; framecalc using hAll
          unfold LkEnvSlot.atPtr at hmSlot
          have hWriteOk : ∀ (m2 : Mem 64),
              (cell64 (d.es + idx * 32#64 + 24#64)
                 ((d.slots[idx.toNat]'hidxLt).state ||| 4294967296#64) ⋆
               cell64 (d.es + idx * 32#64) (d.slots[idx.toNat]'hidxLt).name ⋆
               cell64 (d.es + idx * 32#64 + 8#64) (d.slots[idx.toNat]'hidxLt).hash ⋆
               cell64 (d.es + idx * 32#64 + 16#64) (d.slots[idx.toNat]'hidxLt).cinfo ⋆
               lkEnvSlots d.es (d.slots.take idx.toNat) ⋆
               lkEnvSlots (d.es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                 (d.slots.drop (idx.toNat + 1)) ⋆
               lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
               lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2) m2 →
              Q (1#32, ()) m2 := fun m2 hm2 => by
            let s0 := d.slots[idx.toNat]'hidxLt
            let s1 : LkEnvSlot := { s0 with state := s0.state ||| 0x0000000100000000#64 }
            let d' : LkDecodeEnvData := { d with slots := d.slots.set idx.toNat s1 }
            obtain ⟨hbag', hEnv'⟩ := sfSafeEnvInv_set_clean_bit hidxLt hEnv
            have hS1 : (lkEnvSlots d.es d'.slots ⋆
                lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
                lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆ Eq mR2) m2 := by
              dsimp only [d']
              rw [lkEnvSlots_set d.es d.slots idx.toNat hidxLt s1, ← hm32]
              dsimp only [LkEnvSlot.atPtr, s1, s0]; framecalc using hm2
            have hEm' : (d'.mem st envRaw ⋆ R2) m2 := by
              have h2 : ((lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver
                  0#64 d.upGen ⋆ lkEnvSlots d.es d'.slots ⋆
                  lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆ Eq mR2) m2 := by
                framecalc using hS1
              obtain ⟨mx, my, hux, hdx, hmx, hmy⟩ := sep_iff.mp h2
              subst hmy
              refine sep_iff.mpr ⟨mx, mR2, hux, hdx, ?_, hR2⟩
              unfold LkDecodeEnvData.mem; dsimp only [d']
              rw [ite_eq_right hes, htok']; exact ⟨by simpa using htok1, htok2, hmx⟩
            exact hQ 1#32 d' m2 hbag' hEnv' hEm'
          have hNext : _L ((idx + 1#64) &&& mask, step + 1#64, ()) m :=
            ih ((idx + 1#64) &&& mask, step + 1#64) m (by dsimp only; rw [hs1]; omega)
              ⟨bv64_and_mask_lt hcapNe hpow _, by dsimp only; rw [hs1]; omega⟩ (by rw [sep_emp])
          have hSaveRo : True → _ := fun _ => hmRo; clear hAll hmRo
          by_cases hst0 : ((d.slots[idx.toNat]'hidxLt).state &&& 3#64) = 0#64
          · clear ih hNext hWriteOk hSaveRo; sym => fsteps; ftactic => exact hRet0
          · by_cases hst1 : ((d.slots[idx.toNat]'hidxLt).state &&& 3#64) = 1#64 ∧
                (d.slots[idx.toNat]'hidxLt).hash = h0
            · rcases hst1 with ⟨hs1eq, hheq⟩
              obtain ⟨snm, _, hSnm, _⟩ := hsnd _ (List.getElem_mem _) hs1eq
              by_cases hptrEq : (d.slots[idx.toNat]'hidxLt).name = nm
              · clear ih hNext hSaveRo; sym => fsteps; ftactic => apply hWriteOk; framecalc
              · clear ih; sym => fsteps; ftactic =>
                  have hmRo := hSaveRo trivial; clear hSaveRo
                  apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val]
                  refine ro_name_eq_step hRo hSnm hnm hmRo fun r hr => ?_
                  rcases hr with rfl | rfl
                  · clear hWriteOk hmRo; sym => fsteps
                  · clear hNext hmRo; sym => fsteps; ftactic => apply hWriteOk; framecalc
            · clear ih hWriteOk hSaveRo
              by_cases hs1eq : ((d.slots[idx.toNat]'hidxLt).state &&& 3#64) = 1#64
              · have hneH : (d.slots[idx.toNat]'hidxLt).hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩
                sym => fsteps
              · sym => fsteps
        · have hult : step.ult d.cap = false := by simp [BitVec.ult, hslt]
          clear ih hAll hmRo; sym => fsteps; ftactic => exact hRet0
    · rw [ite_eq_right hq]; clear hSave; sym => fsteps; ftactic => exact hRet0

/-! ## 2. Level-Closed & Level-List-Closed Total-Safety WPs -/

private theorem bv64_shl3_eq_mul8 (k : BitVec 64) (hk : k.toNat * 8 < 2 ^ 64) :
    (k <<< (3 : BitVec 64)) = BitVec.ofNat 64 (k.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem bv64_mul8_eq (k : BitVec 64) (hk : k.toNat * 8 < 2 ^ 64) :
    k * 8#64 = BitVec.ofNat 64 (k.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

private theorem lkSc_realloc_1word_step {live0 : AllocMap} {rt stk cap ncap : BitVec 64}
    {regs : List RegionEntry} {scap keep : Nat} {elems : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hstkNe : stk ≠ 0#64) (hstkNone : live0 stk = none)
    (hcapLe : cap.toNat < ncap.toNat) (hncapHi : ncap.toNat ≤ 65536)
    (hcapSc : cap.toNat * 8 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat) (hkeep : keep ≤ cap.toNat)
    (hm : (MultiHeapInv rt regs (AllocMap.insert live0 stk scap) ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ R) m)
    (hOom : ∀ m', (MultiHeapInv rt regs (AllocMap.insert live0 stk scap) ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ R) m' →
      Q (0#64, ()) m')
    (hOk : ∀ (np : BitVec 64) (regs' : List RegionEntry) (newScap : Nat)
      (newElems : List (BitVec 64)) (m' : Mem 64),
      np ≠ 0#64 → live0 np = none →
      ncap.toNat * 8 ≤ newScap → newScap ≤ 2 ^ 64 →
      newElems.length = ncap.toNat → newElems.take keep = elems.take keep →
      (MultiHeapInv rt regs' (AllocMap.insert live0 np newScap) ⋆ array64 np newElems ⋆
        region (np + BitVec.ofNat 64 (newElems.length * 8)) (newScap - newElems.length * 8) ⋆
        R) m' → Q (np, ()) m') :
    c0MheapReallocSpec (rt, stk, ncap <<< (3 : BitVec 64), ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [c0MheapReallocSpec]; rw [ite_eq_right hstkNe]
  have hszEq := bv64_shl3_eq_mul8 ncap (by omega)
  have hszNat : (ncap <<< (3 : BitVec 64)).toNat = ncap.toNat * 8 := by
    rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hszNe : (ncap <<< (3 : BitVec 64)) ≠ 0#64 := fun h => by
    have : (ncap <<< (3 : BitVec 64)).toNat = 0 := by rw [h]; rfl
    omega
  obtain ⟨bs, hbsLen, hbsPref, hmBs⟩ := array64_slack_to_bytes_exact (by omega) hscapFit
    (by framecalc using hm : (array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      (MultiHeapInv rt regs (AllocMap.insert live0 stk scap) ⋆ R)) m)
  refine ⟨regs, AllocMap.insert live0 stk scap, R, scap, bs,
    AllocMap.insert_self live0 stk scap, hbsLen, by framecalc using hmBs, ?_⟩
  rw [ite_eq_right hszNe]
  rintro np m' (⟨rfl, _, hmFail⟩ |
    ⟨regs', newScap, bs', _, hnpNe, _, hszLe, _, _, _, hnpLt64, hnpNoneE, hbs'Len, htakeEq, hmOk⟩)
  · have hprefK : bs.take (elems.length * 8) = array64Bytes (elems.take elems.length) := by
      rw [List.take_length]; exact hbsPref
    obtain ⟨vsF, hvsFLen, hvsFPref, hmF⟩ := realloc_bytes_to_array64_prefix
      (keepWords := elems.length) (totalWords := elems.length) (newCap := scap)
      (Nat.le_refl _) (Nat.le_refl _) (by omega) hscapFit hbsLen hprefK
      (by framecalc using hmFail :
        (bytes stk bs ⋆ (MultiHeapInv rt regs (AllocMap.insert live0 stk scap) ⋆ R)) m')
    have hvsEq : vsF = elems := by
      rw [List.take_length, List.take_of_length_le (by omega)] at hvsFPref; exact hvsFPref
    subst hvsEq; exact hOom m' (by framecalc using hmF)
  · have hliveE : (AllocMap.insert live0 stk scap).erase stk = live0 :=
      allocMap_erase_insert_self_of_none hstkNone
    rw [hliveE] at hnpNoneE hmOk
    have hkeepLeMin : keep * 8 ≤ min scap (ncap <<< (3 : BitVec 64)).toNat := by
      rw [hszNat]; omega
    have hprefK : bs'.take (keep * 8) = array64Bytes (elems.take keep) := by
      have h1 := congrArg (List.take (keep * 8)) htakeEq
      rw [List.take_take, Nat.min_eq_left hkeepLeMin, List.take_take,
        Nat.min_eq_left hkeepLeMin] at h1
      have h2 := congrArg (List.take (keep * 8)) hbsPref
      rw [List.take_take, Nat.min_eq_left (by omega), array64Bytes_take] at h2
      exact h1.trans h2
    obtain ⟨newElems, hlenN, htakeN, hmN⟩ := realloc_bytes_to_array64_prefix
      (keepWords := keep) (totalWords := ncap.toNat) (newCap := newScap)
      (by omega) (by omega) (by rw [hszNat] at hszLe; omega) (by omega) hbs'Len hprefK
      (by framecalc using hmOk :
        (bytes np bs' ⋆ (MultiHeapInv rt regs' (AllocMap.insert live0 np newScap) ⋆ R)) m')
    exact hOk np regs' newScap newElems m' hnpNe hnpNoneE (by rw [hszNat] at hszLe; omega)
      (by omega) hlenN htakeN (by framecalc using hmN)

@[expose] def lkScLevelClosedRoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, lv, lps, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (regs : List RegionEntry) (live0 : AllocMap)
      (uV : LkLevel) (lpsV : List LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveLevelIn H lv uV ∧
      LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) lpsV lps ∧
      (MultiHeapInv rt regs live0 ⋆ Eq mObj ⋆ R) m ∧
      ∀ (rc : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        (rc = 0#32 ∨ rc = 1#32) → (MultiHeapInv rt regs' live0 ⋆ Eq mObj ⋆ R) m' → Q (rc, ()) m'

private def LvlClosedInv (rt : BitVec 64) (H : LkHeapMap) (mObj : Mem 64) (live0 : AllocMap)
    (R : Mem 64 → Prop) (s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
    (m : Mem 64) : Prop :=
  let (cap, stk, sp, steps, ok) := s
  ∃ (regs : List RegionEntry) (scap : Nat) (elems : List (BitVec 64)),
    stk ≠ 0#64 ∧ live0 stk = none ∧
    32 ≤ cap.toNat ∧ cap.toNat ≤ 65536 ∧
    cap.toNat * 8 ≤ scap ∧ scap ≤ 2 ^ 64 ∧
    elems.length = cap.toNat ∧ sp.toNat ≤ cap.toNat ∧ steps.toNat ≤ 65536 ∧
    (ok = 0#32 ∨ ok = 1#32) ∧
    (∀ k, k < sp.toNat → ∃ u : LkLevel, LiveLevelIn H (elems.getD k 0#64) u) ∧
    (MultiHeapInv rt regs (AllocMap.insert live0 stk scap) ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      Eq mObj ⋆ R) m

private theorem bv64_shl1_nat (x : BitVec 64) (hx : x.toNat * 2 < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = x.toNat * 2 := by
  wnf; omega

private theorem bv64_shl1_bv (x : BitVec 64) (hx : x.toNat * 2 < 2 ^ 64) :
    (x <<< (1 : BitVec 64)).toNat = x.toNat * 2 := by
  wnf; omega

private c0_subexpr lvlMaxBody from lk_sc_level_closed_body at
  [after_call "c0_mheap_malloc", to_jnz, jnzF, to_group, entry, body 0,
   to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   after_call "lk_obj_tag", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]

private theorem lvl_bin_body_wp {Γ : Env} {Q : Post [i32]} {H : LkHeapMap} {mObj : Mem 64}
    {rt cap stk sp steps cur a b : BitVec 64} {ok : BitVec 32} {tag : Nat} {sc : List UInt8}
    {ua ub : LkLevel} {live0 : AllocMap} {R : Mem 64 → Prop} {regs : List RegionEntry}
    {scap : Nat} {elems : List (BitVec 64)} {mL : Mem 64}
    {_Jbrk _L : Cont [i64, i64, i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty cur tag [a, b] sc)
    (hua : LiveLevelIn H a ua) (hub : LiveLevelIn H b ub)
    (hstkNe : stk ≠ 0#64) (hstkNone : live0 stk = none)
    (hcapLo : 32 ≤ cap.toNat) (hcapHi : cap.toNat ≤ 65536)
    (hcapSc : cap.toNat * 8 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat) (hsp1 : (sp - 1#64).toNat = sp.toNat - 1)
    (hspLe : sp.toNat ≤ cap.toNat) (hspPos : 0 < sp.toNat) (hltSt : steps.toNat < 65536)
    (hst1 : (steps + 1#64).toNat = steps.toNat + 1) (hok : ok = 0#32 ∨ ok = 1#32)
    (hPopOk : ∀ k, k < (sp - 1#64).toNat → ∃ u, LiveLevelIn H (elems.getD k 0#64) u)
    (hmL : (MultiHeapInv rt regs (AllocMap.insert live0 stk scap) ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      Eq mObj ⋆ R) mL)
    (hBrk : ∀ (capB stkB spB stepsB : BitVec 64) (okB : BitVec 32)
      (regsB : List RegionEntry) (scapB : Nat) (elemsB : List (BitVec 64)) (mB : Mem 64),
      stkB ≠ 0#64 → live0 stkB = none → elemsB.length * 8 ≤ scapB → scapB ≤ 2 ^ 64 →
      (okB = 0#32 ∨ okB = 1#32) →
      (MultiHeapInv rt regsB (AllocMap.insert live0 stkB scapB) ⋆ array64 stkB elemsB ⋆
        region (stkB + BitVec.ofNat 64 (elemsB.length * 8)) (scapB - elemsB.length * 8) ⋆
        Eq mObj ⋆ R) mB →
      _Jbrk (capB, stkB, spB, stepsB, okB, ()) mB)
    (ih : ∀ (st' : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32) (ml' : Mem 64),
      65536 - st'.2.2.2.1.toNat < 65536 - steps.toNat →
      LvlClosedInv rt H mObj live0 R st' ml' →
      _L (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.1, st'.2.2.2.2, ()) ml') :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (lvlMaxBody rt (_Jbrk, ()) (_L, ()) cap stk ok (steps + 1#64) (sp - 1#64) cur) mL := by
  rintro ⟨_Jp, ⟨⟩⟩ ⟨hJp, _⟩; dsimp only [Blocks.get] at hJp
  have hPush2 : ∀ (capP stkP : BitVec 64) (regsP : List RegionEntry) (scapP : Nat)
      (elemsP : List (BitVec 64)) (mP : Mem 64),
      stkP ≠ 0#64 → live0 stkP = none → 32 ≤ capP.toNat → capP.toNat ≤ 65536 →
      capP.toNat * 8 ≤ scapP → scapP ≤ 2 ^ 64 → elemsP.length = capP.toNat →
      (sp - 1#64).toNat + 2 ≤ capP.toNat →
      (∀ k, k < (sp - 1#64).toNat → ∃ u, LiveLevelIn H (elemsP.getD k 0#64) u) →
      (MultiHeapInv rt regsP (AllocMap.insert live0 stkP scapP) ⋆ array64 stkP elemsP ⋆
        region (stkP + BitVec.ofNat 64 (elemsP.length * 8))
          (scapP - elemsP.length * 8) ⋆ Eq mObj ⋆ R) mP →
      _Jp (capP, stkP, ok, ()) mP := by
    intro capP stkP regsP scapP elemsP mP b1 b2 b3 b4 b5 b6 b7 b8 b9 hmP
    apply hJp; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC (by framecalc using hmP) ?_
    dsimp only [Prod.fst]
    obtain ⟨Ra, hca, hcla⟩ := array64_focus_lt (k := (sp - 1#64).toNat) (by omega)
      (by framecalc using hmP : (array64 stkP elemsP ⋆ _) mP)
    rw [← bv64_mul8_eq (sp - 1#64) (by omega)] at hca hcla
    clear hmP hJp
    sym => fsteps_nogrp; ftactic =>
      rename_i mA hmA
      have hmA' := hcla a mA (by framecalc using hmA)
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hC (by framecalc using hmA') ?_
      dsimp only [Prod.fst]
      have hsp01 : (sp - 1#64 + 1#64).toNat = (sp - 1#64).toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      obtain ⟨Rb, hcb, hclb⟩ := array64_focus_lt (k := (sp - 1#64 + 1#64).toNat)
        (by simp [List.length_set, b7]; omega)
        (by framecalc using hmA' : (array64 stkP (elemsP.set (sp - 1#64).toNat a) ⋆ _) mA)
      rw [← bv64_mul8_eq (sp - 1#64 + 1#64) (by omega)] at hcb hclb
      clear hmA' hmA hca
      sym => fsteps_nogrp; ftactic =>
        rename_i mB hmB
        have hmB' := hclb b mB (by framecalc using hmB)
        have hsp2 : (sp - 1#64 + 2#64).toNat = (sp - 1#64).toNat + 2 := by
          rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact ih (capP, stkP, sp - 1#64 + 2#64, steps + 1#64, ok) mB
          (by dsimp only; rw [hst1]; omega)
          ⟨regsP, scapP, (elemsP.set (sp - 1#64).toNat a).set (sp - 1#64 + 1#64).toNat b,
           b1, b2, b3, b4, b5, b6, by simp [List.length_set, b7], by omega, by rw [hst1]; omega,
           hok, fun k hk => by
             rw [hsp2] at hk
             by_cases hk2 : k = (sp - 1#64 + 1#64).toNat
             · subst hk2
               rw [List.getD_eq_getElem?_getD,
                 List.getElem?_set_self (by simp [List.length_set, b7]; omega), Option.getD_some]
               exact ⟨ub, hub⟩
             · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk2)]
               by_cases hk1 : k = (sp - 1#64).toNat
               · subst hk1
                 rw [List.getElem?_set_self (by omega), Option.getD_some]; exact ⟨ua, hua⟩
               · rw [List.getElem?_set_ne (Ne.symm hk1)]; exact b9 k (by omega),
           by simp only [List.length_set]; framecalc using hmB'⟩
  clear hJp
  by_cases hNeed : cap.toNat < (sp - 1#64).toNat + 2
  · have hgt : BitVec.ult cap (sp - 1#64 + 2#64) = true := by
      simp only [BitVec.ult]; rw [BitVec.toNat_add]
      exact decide_eq_true (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega)
    have hncap := bv64_shl1_bv cap (by omega)
    have hncapN := bv64_shl1_nat cap (by omega)
    by_cases hhi : 65536 < cap.toNat * 2
    · have hgt64 : BitVec.ult 65536#64 (cap <<< (1 : BitVec 64)) = true := by
        simp only [BitVec.ult]; exact decide_eq_true (by change 65536 < _; omega)
      have hbrk := hBrk cap stk (sp - 1#64) (steps + 1#64) 0#32 regs scap elems mL
        hstkNe hstkNone (by omega) hscapFit (Or.inl rfl) hmL
      sym => fsteps_nogrp; ftactic => exact hbrk
    · have hle64 : BitVec.ult 65536#64 (cap <<< (1 : BitVec 64)) = false := by
        simp only [BitVec.ult]; exact decide_eq_false (by change ¬ (65536 < _); omega)
      have hgtC : BitVec.ult cap (cap <<< (1 : BitVec 64)) = true := by
        simp only [BitVec.ult]; exact decide_eq_true (by omega)
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
        refine lkSc_realloc_1word_step (ncap := cap <<< (1 : BitVec 64))
          (keep := (sp - 1#64).toNat) hstkNe hstkNone (by omega) (by omega) hcapSc hscapFit
          helLen (by omega) (by framecalc using hmL)
          (fun mO hmO => by
            dsimp only [Prod.fst]
            have hbrk := hBrk cap stk (sp - 1#64) (steps + 1#64) 0#32 regs scap elems mO
              hstkNe hstkNone (by omega) hscapFit (Or.inl rfl) (by framecalc using hmO)
            sym => fsteps_nogrp; ftactic => exact hbrk)
          (fun np regs' newScap newElems mN hnpNe hnpNone hnewLe hnewFit hlenN htakeN hmN => by
            dsimp only [Prod.fst]
            have hgo := hPush2 (cap <<< (1 : BitVec 64)) np regs' newScap newElems mN
              hnpNe hnpNone (by omega) (by omega) hnewLe hnewFit hlenN (by omega)
              (fun k hk => by
                have h1 := congrArg (fun l => l.getD k 0#64) htakeN
                simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte] at h1
                rw [List.getD_eq_getElem?_getD, h1]; exact hPopOk k hk)
              (by framecalc using hmN)
            sym => fsteps_nogrp; ftactic => exact hgo)
  · have hle : BitVec.ult cap (sp - 1#64 + 2#64) = false := by
      simp only [BitVec.ult]; rw [BitVec.toNat_add]
      exact decide_eq_false (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega)
    have hgo := hPush2 cap stk regs scap elems mL hstkNe hstkNone hcapLo hcapHi hcapSc hscapFit
      helLen (by omega) hPopOk hmL
    sym => fsteps_nogrp; ftactic => exact hgo

theorem lk_sc_level_closed_ro_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInL : Γ.Has "lk_sc_name_in_list" lkScNameInListRoSpec) :
    ∀ xs m Q, lkScLevelClosedRoSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_sc_level_closed.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_sc_level_closed]
  rintro ⟨rt, pool, lv, lps, ⟨⟩⟩ m Q ⟨H, mObj, regs0, live0, uV, lpsV, R, hRo, hlv, hlps, hm0, hQ⟩
  unfold Func.wp lk_sc_level_closed_body
  by_cases hlv1 : lv = 1#64
  · rw [hlv1]; sym => fsteps; ftactic => exact hQ 1#32 regs0 m (Or.inr rfl) hm0
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
    refine ⟨regs0, live0, Eq mObj ⋆ R, by framecalc using hm0, fun sraw m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs1, scap0, _, hsNe, _, hsLe, _, _, _, hsLt, hsNone, hm1⟩
    · sym => fsteps; ftactic => exact hQ 0#32 regs0 m1 (Or.inl rfl) (by framecalc using hm1)
    change 256 ≤ scap0 at hsLe; have hsFit : scap0 ≤ 2 ^ 64 := by omega
    obtain ⟨elems0, helLen0, hmArr0⟩ := region_split_array64_lt (p := sraw) (m := m1) (n := 32)
      (by omega) hsFit
      (R := MultiHeapInv rt regs1 (AllocMap.insert live0 sraw scap0) ⋆ Eq mObj ⋆ R)
      (by framecalc using hm1)
    obtain ⟨R0, hc0, hcl0⟩ := array64_focus_lt (k := 0) (by omega)
      (by framecalc using hmArr0 : (array64 sraw elems0 ⋆ _) m1)
    simp only [Nat.zero_mul, BitVec.add_zero] at hc0 hcl0
    clear hmArr0 hm1 hm0
    sym => fsteps_nogrp; ftactic =>
      rename_i m2 hm2
      have hmStk0 := hcl0 lv m2 (by framecalc using hm2)
      let elemsInit := elems0.set 0 lv
      rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩; dsimp only [Blocks.get] at hJbrk
      have hFreeExit : ∀ (stk : BitVec 64) (ok : BitVec 32) (regs : List RegionEntry) (scap : Nat)
          (elems : List (BitVec 64)) (mE : Mem 64),
          stk ≠ 0#64 → live0 stk = none → elems.length * 8 ≤ scap → scap ≤ 2 ^ 64 →
          (ok = 0#32 ∨ ok = 1#32) →
          (MultiHeapInv rt regs (AllocMap.insert live0 stk scap) ⋆ array64 stk elems ⋆
            region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
            Eq mObj ⋆ R) mE →
          wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
            (.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
              (Arg.var (t := i64) rt, Arg.var (t := i64) stk, ()) fun _ =>
              .ret (Arg.var (t := i32) ok, PUnit.unit)) mE := by
        intro stk ok regs scap elems mE h1 h2 h3 h4 hok hmE
        have hmReg := array64_slack_to_region h3 h4
          (by framecalc using hmE : (array64 stk elems ⋆
            region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
            (MultiHeapInv rt regs (AllocMap.insert live0 stk scap) ⋆ Eq mObj ⋆ R)) mE)
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
        refine ⟨regs, AllocMap.insert live0 stk scap, Eq mObj ⋆ R, ?_⟩
        rw [ite_eq_right h1]
        refine ⟨scap, AllocMap.insert_self live0 stk scap, by framecalc using hmReg,
          fun regs' m' _ hm' => ?_⟩
        rw [allocMap_erase_insert_self_of_none h2] at hm'
        sym => fsteps; ftactic => exact hQ ok regs' m' hok (by framecalc using hm')
      have hBrk : ∀ (capB stkB spB stepsB : BitVec 64) (okB : BitVec 32)
          (regsB : List RegionEntry) (scapB : Nat) (elemsB : List (BitVec 64)) (mB : Mem 64),
          stkB ≠ 0#64 → live0 stkB = none → elemsB.length * 8 ≤ scapB → scapB ≤ 2 ^ 64 →
          (okB = 0#32 ∨ okB = 1#32) →
          (MultiHeapInv rt regsB (AllocMap.insert live0 stkB scapB) ⋆ array64 stkB elemsB ⋆
            region (stkB + BitVec.ofNat 64 (elemsB.length * 8)) (scapB - elemsB.length * 8) ⋆
            Eq mObj ⋆ R) mB →
          _Jbrk (capB, stkB, spB, stepsB, okB, ()) mB :=
        fun capB stkB spB stepsB okB regsB scapB elemsB mB a1 a2 a3 a4 hokB hmB =>
          hJbrk (capB, stkB, spB, stepsB, okB, ()) mB
            (hFreeExit stkB okB regsB scapB elemsB mB a1 a2 a3 a4 hokB hmB)
      clear hJbrk
      refine wp_while_record_mem (ts := [i64, i64, i64, i64, i32])
        (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
        (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, ()))
        (fun s => 65536 - s.2.2.2.1.toNat)
        (LvlClosedInv rt H mObj live0 R)
        (fun _L hL => hL (32#64, sraw, 1#64, 0#64, 1#32) m2
          ⟨regs1, scap0, elemsInit, hsNe, hsNone, by decide, by decide,
           by change 32 * 8 ≤ scap0; omega, hsFit, by simp [elemsInit, helLen0], by decide,
           by decide, Or.inr rfl, fun k hk => by
             have hk0 : k = 0 := by change k < 1 at hk; omega
             subst hk0; simp [elemsInit, List.getD_eq_getElem?_getD, helLen0]; exact ⟨uV, hlv⟩,
           by have hl : elemsInit.length * 8 = 256 := by simp [elemsInit, helLen0]
              rw [hl]; framecalc using hmStk0⟩)
        fun _L ⟨cap, stk, sp, steps, ok⟩ mL
          ⟨regs, scap, elems, hstkNe, hstkNone, hcapLo, hcapHi, hcapSc, hscapFit,
           helLen, hspLe, hstLe, hok, hStkOk, hmL⟩ ih => ?_
      dsimp only [Blocks.get]
      by_cases hsp0 : sp = 0#64
      · subst hsp0
        have hExit := hBrk cap stk 0#64 steps ok regs scap elems mL hstkNe hstkNone
          (by omega) hscapFit hok hmL
        clear ih hBrk; sym => fsteps_nogrp
      have hspPos : 0 < sp.toNat := Nat.pos_of_ne_zero fun h => hsp0 (BitVec.eq_of_toNat_eq h)
      have hspGt : BitVec.ult 0#64 sp = true := by simp [BitVec.ult, hspPos]
      by_cases hlim : 65536 ≤ steps.toNat
      · have hge : BitVec.ult steps 65536#64 = false := by simp [BitVec.ult]; omega
        have hExit := hBrk cap stk sp steps 0#32 regs scap elems mL hstkNe hstkNone
          (by omega) hscapFit (Or.inl rfl) hmL
        clear ih hBrk; sym => fsteps_nogrp
      have hltSt : steps.toNat < 65536 := by omega
      have hge : BitVec.ult steps 65536#64 = true := by simp [BitVec.ult, hltSt]
      have hst1 : (steps + 1#64).toNat = steps.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hsp1 : (sp - 1#64).toNat = sp.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ sp.toNat; omega)]; rfl
      have hsp1Lt : (sp - 1#64).toNat < elems.length := by omega
      obtain ⟨curU, hcurU⟩ := hStkOk (sp - 1#64).toNat (by omega)
      obtain ⟨Rpop, hcPop, _⟩ := array64_focus_lt (k := (sp - 1#64).toNat) hsp1Lt
        (by framecalc using hmL : (array64 stk elems ⋆ _) mL)
      have hcurEq : elems[(sp - 1#64).toNat]'hsp1Lt = elems.getD (sp - 1#64).toNat 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsp1Lt]; rfl
      rw [hcurEq] at hcPop
      generalize hcurG : elems.getD (sp - 1#64).toNat 0#64 = cur at hcPop hcurU
      rw [← bv64_mul8_eq (sp - 1#64) (by omega)] at hcPop
      have hPopOk : ∀ k, k < (sp - 1#64).toNat → ∃ u, LiveLevelIn H (elems.getD k 0#64) u :=
        fun k hk => hStkOk k (by omega)
      have hContPop : _L (cap, stk, sp - 1#64, steps + 1#64, ok, ()) mL :=
        ih (cap, stk, sp - 1#64, steps + 1#64, ok) mL (by dsimp only; rw [hst1]; omega)
          ⟨regs, scap, elems, hstkNe, hstkNone, hcapLo, hcapHi, hcapSc, hscapFit,
           helLen, by omega, by rw [hst1]; omega, hok, hPopOk, hmL⟩
      by_cases hcur1 : cur = 1#64
      · rw [hcur1] at hcPop; clear ih hBrk hmL; sym => fsteps_nogrp
      obtain ⟨hcurNe, hcurEven⟩ : cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64 := by
        obtain ⟨hn0, hns, _⟩ := liveLevel_nonZero_extract hcurU hcur1
        exact ⟨hn0, by unfold isTaggedScalar at hns; simpa using hns⟩
      have hSave : True → _ := fun _ => hmL; clear hmL
      sym => fsteps_nogrp; ftactic =>
        have hmL := hSave trivial; clear hSave hcPop
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_liveLevel_tag_spec hRo hcurU hcur1 (by framecalc using hmL) fun t ht => ?_
        rcases ht with ⟨rfl, a, ua, hC, hua⟩ | ⟨rfl, a, b, ua, ub, hC, hua, hub⟩ |
          ⟨rfl, a, b, ua, ub, hC, hua, hub⟩ | ⟨rfl, a, nm, hC, hnm⟩ | ⟨rfl, a, nm, hC, hnm⟩
        · have hNoRealloc : BitVec.ult cap (sp - 1#64 + 1#64) = false := by
            have hEq : sp - 1#64 + 1#64 = sp := by wnf; omega
            rw [hEq]; simp [BitVec.ult]; omega
          have hSpEq : sp - 1#64 + 1#64 = sp := by wnf; omega
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Js, ⟨⟩⟩ ⟨hJs, _⟩; dsimp only [Blocks.get] at hJs
            have hEnterS : _Js (cap, stk, ok, ()) mL := by
              apply hJs; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get0 hRo hC (by framecalc using hmL) ?_
              dsimp only [Prod.fst]
              obtain ⟨Rp1, hc1, hcl1⟩ := array64_focus_lt (k := (sp - 1#64).toNat) hsp1Lt
                (by framecalc using hmL : (array64 stk elems ⋆ _) mL)
              rw [← bv64_mul8_eq (sp - 1#64) (by omega)] at hc1 hcl1
              clear hmL hJs
              sym => fsteps_nogrp; ftactic =>
                rename_i mS hmS
                have hmNext := hcl1 a mS (by framecalc using hmS)
                have hgo : _L (cap, stk, sp - 1#64 + 1#64, steps + 1#64, ok, ()) mS :=
                  ih (cap, stk, sp - 1#64 + 1#64, steps + 1#64, ok) mS
                    (by dsimp only; rw [hst1]; omega)
                    ⟨regs, scap, elems.set (sp - 1#64).toNat a, hstkNe, hstkNone, hcapLo, hcapHi,
                     hcapSc, hscapFit, by simp [helLen], by rw [hSpEq]; omega, by rw [hst1]; omega,
                     hok, fun k hk => by
                       rw [hSpEq] at hk
                       by_cases hke : k = (sp - 1#64).toNat
                       · subst hke
                         simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hsp1Lt,
                           Option.getD_some]; exact ⟨ua, hua⟩
                       · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hke)]
                         exact hPopOk k (by omega),
                     by simp only [List.length_set]; framecalc using hmNext⟩
                exact hgo
            clear hJs; sym => fsteps_nogrp
        · -- MAX (tag 2)
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jm, ⟨⟩⟩ ⟨hJm, _⟩; dsimp only [Blocks.get] at hJm
            have hEnterM : _Jm () mL := hJm () mL
              (lvl_bin_body_wp hRealloc hGet hRo hC hua hub hstkNe hstkNone hcapLo hcapHi hcapSc
                hscapFit helLen hsp1 hspLe hspPos hltSt hst1 hok hPopOk hmL hBrk ih)
            clear hJm; sym => fsteps_nogrp
        · -- IMAX (tag 3)
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jm, ⟨⟩⟩ ⟨hJm, _⟩; dsimp only [Blocks.get] at hJm
            have hEnterM : _Jm () mL := hJm () mL
              (lvl_bin_body_wp hRealloc hGet hRo hC hua hub hstkNe hstkNone hcapLo hcapHi hcapSc
                hscapFit helLen hsp1 hspLe hspPos hltSt hst1 hok hPopOk hmL hBrk ih)
            clear hJm; sym => fsteps_nogrp
        · -- PARAM (tag 4)
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get0 hRo hC (by framecalc using hmL) ?_
            apply wp_call_of_spec; apply hInL; dsimp only [vals, Arg.val, lkScNameInListRoSpec]
            refine ⟨H, mObj, lpsV, nm, _, hRo, hlps, hnm, by framecalc using hmL, fun r hr => ?_⟩
            rcases hr with rfl | rfl
            · have hbrk := hBrk cap stk (sp - 1#64) (steps + 1#64) 0#32 regs scap elems mL
                hstkNe hstkNone (by omega) hscapFit (Or.inl rfl) hmL
              sym => fsteps_nogrp; ftactic => exact hbrk
            · sym => fsteps_nogrp; ftactic => exact hContPop
        · -- MVAR (tag 5)
          have hbrk := hBrk cap stk (sp - 1#64) (steps + 1#64) 0#32 regs scap elems mL
            hstkNe hstkNone (by omega) hscapFit (Or.inl rfl) hmL
          sym => fsteps; ftactic => exact hbrk

@[expose] def lkScLevelListClosedRoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, us, lps, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (regs : List RegionEntry) (live0 : AllocMap)
      (usV : List LkLevel) (lpsV : List LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) usV us ∧
      LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) lpsV lps ∧
      (MultiHeapInv rt regs live0 ⋆ Eq mObj ⋆ R) m ∧
      ∀ (rc : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        (rc = 0#32 ∨ rc = 1#32) → (MultiHeapInv rt regs' live0 ⋆ Eq mObj ⋆ R) m' → Q (rc, ()) m'

theorem lk_sc_level_list_closed_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hLc : Γ.Has "lk_sc_level_closed" lkScLevelClosedRoSpec) :
    ∀ xs m Q X, lkScLevelListClosedRoSpec xs m Q X →
      Func.wp Γ lk_sc_level_list_closed.body xs m Q X := by
  dsimp [lk_sc_level_list_closed]
  rintro ⟨rt, pool, us, lps, ⟨⟩⟩ m Q X
    ⟨H, mObj, regs0, live0, usV, lpsV, R, hRo, hus, hlps, hm0, hQ⟩
  unfold Func.wp lk_sc_level_list_closed_body
  refine wp_while_record_mem (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
    (fun s => (s.1, s.2, ())) (fun s => 256 - s.2.toNat)
    (fun s m1 => s.2.toNat ≤ 256 ∧
      ∃ (regs : List RegionEntry) (rem : List LkLevel),
        LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) rem s.1 ∧
        (MultiHeapInv rt regs live0 ⋆ Eq mObj ⋆ R) m1)
    (fun _L hL => hL (us, 0#32) m ⟨Nat.zero_le _, regs0, usV, hus, hm0⟩)
    fun _L ⟨cur, steps⟩ m1 ⟨hsle, regs, rem, hrem, hm1⟩ ih => ?_
  dsimp only [Blocks.get] at hsle ⊢
  by_cases hlt : steps.toNat < 256
  · have hult : steps.ult 256#32 = true := by simp [BitVec.ult, hlt]
    have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rcases ro_liveList_step hRo hrem (m := m1) (R := MultiHeapInv rt regs live0 ⋆ R)
        (by framecalc using hm1) with ⟨rfl, rfl⟩ |
      ⟨hd, tl, u0, us', rfl, hne0, hne1, hev, hC, hu0, hus'⟩
    · sym => fsteps; ftactic => exact hQ 1#32 regs m1 (Or.inr rfl) hm1
    · sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_ctor_tag hRo hC (by framecalc using hm1) ?_; sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC (by framecalc using hm1) ?_
        apply wp_call_of_spec; apply hLc; dsimp only [vals, Arg.val, lkScLevelClosedRoSpec]
        refine ⟨H, mObj, regs, live0, u0, lpsV, R, hRo, hu0, hlps, hm1,
          fun r regs2 m2 hr hm2 => ?_⟩
        rcases hr with rfl | rfl
        · sym => fsteps; ftactic => exact hQ 0#32 regs2 m2 (Or.inl rfl) hm2
        · sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hC (by framecalc using hm2) ?_
            have hNext : _L (tl, steps + 1#32, ()) m2 :=
              ih (tl, steps + 1#32) m2 (by dsimp only; rw [hs1]; omega)
                ⟨by dsimp only; rw [hs1]; omega, regs2, us', hus', hm2⟩
            clear ih; sym => fsteps_nogrp
  · have hult : steps.ult 256#32 = false := by simp [BitVec.ult, hlt]
    clear ih
    by_cases hc1 : cur = 1#64
    · rw [hc1]; sym => fsteps; ftactic => exact hQ 1#32 regs m1 (Or.inr rfl) hm1
    · sym => fsteps; ftactic => exact hQ 0#32 regs m1 (Or.inl rfl) hm1

/-! ## 3. `lk_sc_expr_deps_clean` (`blk = 0#64`) Total-Safety WP -/

@[expose] def DepsStkMatches (H : LkHeapMap) (elems : List (BitVec 64))
    (g : List (LkExpr × Bool)) : Prop :=
  g.length * 2 ≤ elems.length ∧
  ∀ (k : Nat) (hk : k < g.length),
    let cur := elems.getD (k * 2) 0#64
    let td := elems.getD (k * 2 + 1) 0#64
    let (e, isPost) := g[k]'hk
    LiveExprIn H cur e ∧ (td &&& 1#64) = (if isPost then 1#64 else 0#64)

private theorem depsStkMatches_take_prefix {H : LkHeapMap} {oldVs newVs : List (BitVec 64)}
    {g : List (LkExpr × Bool)} (hm : DepsStkMatches H oldVs g)
    (hlen : g.length * 2 ≤ newVs.length)
    (hpref : newVs.take (g.length * 2) = oldVs.take (g.length * 2)) :
    DepsStkMatches H newVs g := by
  refine ⟨hlen, fun k hk => ?_⟩
  have h1 := congrArg (fun l => l.getD (k * 2) 0#64) hpref
  have h2 := congrArg (fun l => l.getD (k * 2 + 1) 0#64) hpref
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show k * 2 < g.length * 2 by omega,
    show k * 2 + 1 < g.length * 2 by omega, ↓reduceIte] at h1 h2
  rw [List.getD_eq_getElem?_getD, h1, List.getD_eq_getElem?_getD, h2]
  exact hm.2 k hk

private theorem depsStkMatches_push {H : LkHeapMap} {elems : List (BitVec 64)}
    {g : List (LkExpr × Bool)} {cur td : BitVec 64} {e : LkExpr} {isPost : Bool}
    (hm : DepsStkMatches H elems g) (hfit : g.length * 2 + 1 < elems.length)
    (he : LiveExprIn H cur e) (htd : (td &&& 1#64) = (if isPost then 1#64 else 0#64)) :
    DepsStkMatches H ((elems.set (g.length * 2) cur).set (g.length * 2 + 1) td)
      (g ++ [(e, isPost)]) := by
  refine ⟨by simp; omega, fun k hk => ?_⟩
  have hk' : k < g.length + 1 := by simpa using hk
  by_cases hke : k = g.length
  · subst hke
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by simp; omega)]
    exact ⟨he, htd⟩
  · have hkl : k < g.length := by omega
    simp only [List.getElem_append_left hkl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hm.2 k hkl

private theorem depsStkMatches_pop {H : LkHeapMap} {elems : List (BitVec 64)}
    {g : List (LkExpr × Bool)} (hne : g ≠ []) (hm : DepsStkMatches H elems g) :
    ∃ (gInit : List (LkExpr × Bool)) (e : LkExpr) (isPost : Bool),
      g = gInit ++ [(e, isPost)] ∧ g.length = gInit.length + 1 ∧
      DepsStkMatches H elems gInit ∧
      LiveExprIn H (elems.getD (gInit.length * 2) 0#64) e ∧
      (elems.getD (gInit.length * 2 + 1) 0#64 &&& 1#64) = (if isPost then 1#64 else 0#64) ∧
      exprStkWeight g = exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight e) isPost := by
  obtain ⟨gInit, ⟨e, isPost⟩, rfl⟩ := list_snoc_of_ne_nil_lt hne
  have htop := hm.2 gInit.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_cons_zero] at htop
  exact ⟨gInit, e, isPost, rfl, by simp,
    ⟨by have := hm.1; simp at this; omega, fun k hk => by
      have h1 := hm.2 k (by simp; omega); simpa [List.getElem_append_left hk] using h1⟩,
    htop.1, htop.2, by rw [exprStkWeight_append]; simp [exprStkWeight]⟩

private theorem deps_cleanup_wp {Γ : Env} {rt mraw cap stk : BitVec 64} {ok : BitVec 32}
    {mcap scap : Nat} {live0 : AllocMap} {R : Mem 64 → Prop} {regs : List RegionEntry}
    {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {mL : Mem 64} {Q : Post [i32]}
    (hDestroy : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hmNe : mraw ≠ 0#64) (hmNone : live0 mraw = none) (hmLe : 32 ≤ mcap) (hmFit : mcap ≤ 2 ^ 64)
    (hstkNe : stk ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stk = none)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ R) mL)
    (hQ : ∀ (regs' : List RegionEntry) (m' : Mem 64),
      (MultiHeapInv rt regs' live0 ⋆ R) m' → Q (ok, ()) m') :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
        (Arg.var (t := i64) rt, Arg.var (t := i64) stk, ()) fun _ =>
        .call (as := [i64, i64]) (bs := []) "lk_hmap_destroy"
          (Arg.var (t := i64) rt, Arg.var (t := i64) mraw, ()) fun _ =>
          .call (as := [i64, i64]) (bs := []) "c0_mheap_free"
            (Arg.var (t := i64) rt, Arg.var (t := i64) mraw, ()) fun _ =>
            .ret (Arg.var (t := i32) ok, PUnit.unit)) mL := by
  have hmStkReg := array64_slack_to_region (by omega) hscapFit
    (by framecalc using hmL : (array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆ R)) mL)
  have hstkLive : sVis.live stk = some scap := by
    unfold LkLeafHmap.live
    by_cases he : sVis.entries = 0#64
    · rw [ite_eq_left he, AllocMap.insert_self]
    · rw [ite_eq_right he]
      have hne : sVis.entries ≠ stk := fun h => by
        have hnz := (sVis.nzWf he).2.2.2.2.2.2.1; rw [h, AllocMap.insert_self] at hnz; cases hnz
      rw [AllocMap.insert_ne _ hne.symm, AllocMap.insert_self]
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs, sVis.live, sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆ R, ?_⟩
  rw [ite_eq_right hstkNe]
  refine ⟨scap, hstkLive, by framecalc using hmStkReg, fun regs1 m1 _ hm1 => ?_⟩
  let sVis1 := sVis.dropInsert
  have hlive1 : AllocMap.erase sVis.live stk = sVis1.live := sVis.dropInsert_live hstkNone
  rw [hlive1] at hm1
  have hmem1 : sVis.mem mraw = sVis1.mem mraw := rfl
  rw [hmem1] at hm1
  apply wp_call_of_spec; apply hDestroy; dsimp only [vals, Arg.val]
  refine lkLeafHmap_destroy_step (s := sVis1) (R := region (mraw + 32#64) (mcap - 32) ⋆ R)
    (by framecalc using hm1) fun regs2 m2 hm2 => ?_
  have hmRegM := hmapHdr_slack_to_region hmLe hmFit
    (by framecalc using hm2 : (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
      region (mraw + 32#64) (mcap - 32) ⋆
      (MultiHeapInv rt regs2 (AllocMap.insert live0 mraw mcap) ⋆ R)) m2)
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs2, AllocMap.insert live0 mraw mcap, R, ?_⟩
  rw [ite_eq_right hmNe]
  refine ⟨mcap, AllocMap.insert_self live0 mraw mcap, by framecalc using hmRegM,
    fun regs3 m3 _ hm3 => ?_⟩
  rw [allocMap_erase_insert_self_of_none hmNone] at hm3
  sym => fsteps; ftactic => exact hQ regs3 m3 (by framecalc using hm3)

@[expose] def lkScExprDepsCleanNullSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, e, lps, blk, ()) m Q _ =>
    blk = 0#64 ∧
    ∃ (st : DecodeSt) (d : LkDecodeEnvData) (mObj : Mem 64) (regs : List RegionEntry)
      (live0 : AllocMap) (eV : LkExpr) (lpsV : List LkName) (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LkDecodeObjsRo st.1 mObj ∧ LiveExprIn st.1 e eV ∧
      LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty) lpsV lps ∧
      (MultiHeapInv rt regs live0 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ (rc : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        (rc = 0#32 ∨ rc = 1#32) →
        (MultiHeapInv rt regs' live0 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ R) m' → Q (rc, ()) m'

private def DepsLoopInv (rt mraw : BitVec 64) (mcap : Nat) (H : LkHeapMap) (live0 : AllocMap)
    (R : Mem 64 → Prop)
    (s : BitVec 64 × BitVec 64 × BitVec 64 × List (LkExpr × Bool)) (m : Mem 64) :
    Prop :=
  let (cap, stk, sp, g) := s
  ∃ (regs : List RegionEntry) (scap : Nat) (elems : List (BitVec 64))
    (sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)),
    stk ≠ 0#64 ∧ AllocMap.insert live0 mraw mcap stk = none ∧
    64 ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧
    cap.toNat * 16 ≤ scap ∧ scap ≤ 2 ^ 64 ∧
    elems.length = cap.toNat * 2 ∧ sp.toNat = g.length ∧ g.length ≤ cap.toNat ∧
    DepsStkMatches H elems g ∧
    (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ R) m

private theorem shl1_or1_and1 (d : BitVec 64) :
    (((d <<< (1 : BitVec 64)) ||| 1#64) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h1
  · simp [BitVec.getLsbD]
  · have h0 : (1#64 : BitVec 64).getLsbD i = false := by
      simp [BitVec.getLsbD]
      have hpow : 2 ≤ 2 ^ i := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
      exact Nat.testBit_lt_two_pow (by omega)
    simp [h0]

private theorem shl1_and1 (d : BitVec 64) : ((d <<< (1 : BitVec 64)) &&& 1#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h1
  · simp
  · have h0 : (1#64 : BitVec 64).getLsbD i = false := by
      simp [BitVec.getLsbD]
      have hpow : 2 ≤ 2 ^ i := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
      exact Nat.testBit_lt_two_pow (by omega)
    simp [h0]

private theorem deps_write_pair {base : BitVec 64} {vs : List (BitVec 64)} {idx : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : idx.toNat * 2 + 1 < vs.length)
    (hfit : (idx.toNat * 2 + 1) * 8 < 2 ^ 64) (hm : (array64 base vs ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (cell64 (base + (idx <<< (1 : BitVec 64)) * 8#64) (vs[idx.toNat * 2]'(by omega)) ⋆
       cell64 (base + ((idx <<< (1 : BitVec 64)) + 1#64) * 8#64)
         (vs[idx.toNat * 2 + 1]'h1) ⋆ R') m ∧
      ∀ (v0 v1 : BitVec 64) (m' : Mem 64),
        (cell64 (base + (idx <<< (1 : BitVec 64)) * 8#64) v0 ⋆
         cell64 (base + ((idx <<< (1 : BitVec 64)) + 1#64) * 8#64) v1 ⋆ R') m' →
        (array64 base ((vs.set (idx.toNat * 2) v0).set (idx.toNat * 2 + 1) v1) ⋆ R) m' := by
  obtain ⟨R', hp, hcl⟩ := array64_focus_pair_lt h1 hfit hm
  rw [← bv64_shl1_mul8_eq idx (by omega), ← bv64_shl1_add1_mul8_eq idx (by omega)] at hp hcl
  exact ⟨R', hp, hcl⟩

-- Compact 1-child, 2-child, 3-child stack push builders for compound expressions in
-- `lk_sc_expr_deps_clean`.
private theorem deps_push_step {H : LkHeapMap} {stk : BitVec 64} {elems : List (BitVec 64)}
    {g : List (LkExpr × Bool)} {sp ch tdCh : BitVec 64} {chV : LkExpr}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hsp : sp.toNat = g.length) (hfit : sp.toNat * 2 + 1 < elems.length)
    (hfit8 : (sp.toNat * 2 + 1) * 8 < 2 ^ 64) (hM : DepsStkMatches H elems g)
    (hCh : LiveExprIn H ch chV) (hTd : (tdCh &&& 1#64) = 0#64)
    (hm : (array64 stk elems ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (cell64 (stk + (sp <<< (1 : BitVec 64)) * 8#64) (elems[sp.toNat * 2]'(by omega)) ⋆
       cell64 (stk + ((sp <<< (1 : BitVec 64)) + 1#64) * 8#64)
         (elems[sp.toNat * 2 + 1]'hfit) ⋆ R') m ∧
      ∀ (m' : Mem 64),
        (cell64 (stk + (sp <<< (1 : BitVec 64)) * 8#64) ch ⋆
         cell64 (stk + ((sp <<< (1 : BitVec 64)) + 1#64) * 8#64) tdCh ⋆ R') m' →
        let elems' := (elems.set (sp.toNat * 2) ch).set (sp.toNat * 2 + 1) tdCh
        elems'.length = elems.length ∧
        DepsStkMatches H elems' (g ++ [(chV, false)]) ∧
        (array64 stk elems' ⋆ R) m' := by
  obtain ⟨R', hp, hcl⟩ := deps_write_pair (idx := sp) hfit hfit8 hm
  refine ⟨R', hp, fun m' hm' => ⟨by simp, ?_, hcl ch tdCh m' hm'⟩⟩
  simpa only [hsp] using
    depsStkMatches_push (isPost := false) hM (by omega) hCh hTd

private theorem comp_tag_props {e : LkExpr} (h : isCompoundExpr e = true) :
    lkExprTag e ≠ 0#32 ∧ lkExprTag e ≠ 9#32 ∧ lkExprTag e ≠ 1#32 ∧
    lkExprTag e ≠ 2#32 ∧ BitVec.ult 11#32 (lkExprTag e) = false ∧
    lkExprTag e ≠ 3#32 ∧ lkExprTag e ≠ 4#32 := by
  cases e <;> simp [isCompoundExpr, lkExprTag] at h ⊢

private c0_subexpr depsLoop from lk_sc_expr_deps_clean_body at
  [after_call "lk_hmap_init", after_call "c0_mheap_malloc", to_jnz, jnzF, to_group, entry, body 0]
private c0_subexpr depsTag from depsLoop at
  [to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, after_call "lk_hmap_get_or",
   to_jnz, jnzF, to_group, body 0]
private c0_subexpr depsCompGray from depsTag at
  [after_call "lk_obj_tag", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]
private c0_subexpr depsCompPush from depsCompGray at
  [after_call "lk_hmap_insert", to_jnz, jnzF, to_group, body 0]

private theorem deps_comp_push_head_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt} {mObj : Mem 64}
    {rt mraw capP stkP sp cur td : BitVec 64} {mcap scapP : Nat} {curE : LkExpr}
    {live0 : AllocMap} {Rtail : Mem 64 → Prop} {regsP : List RegionEntry}
    {elemsP : List (BitVec 64)} {gInit : List (LkExpr × Bool)}
    {sVisP : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkP scapP)}
    {mP : Mem 64} {_Jbrk : Cont [i64, i64, i64, i32]} {_L : Cont [i64, i64, i64]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hRo : LkDecodeObjsRo st.1 mObj)
    (hHead : match curE with | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ => True | _ => False)
    (hcurLive : LiveExprIn st.1 cur curE)
    (b1 : stkP ≠ 0#64) (b2 : AllocMap.insert live0 mraw mcap stkP = none)
    (b3 : 64 ≤ capP.toNat) (b4 : capP.toNat ≤ 0x01000000)
    (b5 : capP.toNat * 16 ≤ scapP) (b6 : scapP ≤ 2 ^ 64)
    (b7 : elemsP.length = capP.toNat * 2) (b8 : gInit.length + 4 ≤ capP.toNat)
    (hsp1 : (sp - 1#64).toNat = gInit.length) (b9 : DepsStkMatches st.1 elemsP gInit)
    (hmP : (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆ array64 stkP elemsP ⋆
      region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
      Eq mObj ⋆ Rtail) mP)
    (hClean : ∀ (cap stk spB : BitVec 64) (ok : BitVec 32) (regs : List RegionEntry)
      (scap : Nat) (elems : List (BitVec 64))
      (sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mC : Mem 64),
      stk ≠ 0#64 → AllocMap.insert live0 mraw mcap stk = none →
      cap.toNat * 16 ≤ scap → scap ≤ 2 ^ 64 → elems.length = cap.toNat * 2 →
      (ok = 0#32 ∨ ok = 1#32) →
      (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stk elems ⋆
        region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
        Eq mObj ⋆ Rtail) mC →
      _Jbrk (cap, stk, spB, ok, ()) mC)
    (hContP : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
      exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
      _L (capP, stkP, spN, ()) mN) :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (depsCompPush (_Jbrk, ()) (_L, ()) (sp - 1#64) cur (td >>> (1 : BitVec 64))
        (lkExprTag curE) capP stkP 1#32) mP := by
  let Rstk : Mem 64 → Prop :=
    MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
    region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
    Eq mObj ⋆ Rtail
  obtain ⟨R0, hp0, hcl0⟩ := deps_write_pair (base := stkP) (vs := elemsP) (idx := sp - 1#64)
    (R := Rstk) (m := mP) (by omega) (by omega) (by dsimp only [Rstk]; framecalc using hmP)
  clear hmP
  sym => fsteps_nogrp; ftactic =>
    rename_i mP1 hmP1
    let tdPost := ((td >>> (1 : BitVec 64)) <<< (1 : BitVec 64)) ||| 1#64
    let elems1 := (elemsP.set ((sp - 1#64).toNat * 2) cur).set ((sp - 1#64).toNat * 2 + 1) tdPost
    have hmP1' : (array64 stkP elems1 ⋆ Rstk) mP1 := hcl0 cur tdPost mP1 (by framecalc using hmP1)
    have hmM1 : DepsStkMatches st.1 elems1 (gInit ++ [(curE, true)]) := by
      simpa [elems1, tdPost, hsp1] using depsStkMatches_push (isPost := true) b9
        (by omega) hcurLive (shl1_or1_and1 _)
    have hL1 : elems1.length = capP.toNat * 2 := by simp [elems1, b7]
    have hspP1 : (sp - 1#64 + 1#64).toNat = gInit.length + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hspP2 : (sp - 1#64 + 1#64 + 1#64).toNat = gInit.length + 2 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hspP3 : (sp - 1#64 + 1#64 + 1#64 + 1#64).toNat = gInit.length + 3 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rintro ⟨_Jend, ⟨⟩⟩ ⟨hJend, _⟩; dsimp only [Blocks.get] at hJend
    have hEnd : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
        exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
        DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
        _Jend (spN, 1#32, ()) mN := fun spN gN mN hlt hInv =>
      hJend (spN, 1#32, ()) mN (by sym => fsteps_nogrp; ftactic => exact hContP spN gN mN hlt hInv)
    clear hJend hmP1 hp0
    cases curE with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _
    | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => cases hHead
    | app fV aV =>
      dsimp only [lkExprTag]; rcases hcurLive with ⟨fp, ap, hC, hf, ha⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC (by dsimp only [Rstk] at hmP1'; framecalc using hmP1') ?_
        dsimp only [Prod.fst]
        obtain ⟨Ra, hpa, hcla⟩ := deps_push_step (sp := sp - 1#64 + 1#64) (by simp [hspP1])
          (by omega) (by omega) hmM1 hf (shl1_and1 (td >>> (1 : BitVec 64))) hmP1'
        clear hmP1'
        sym => fsteps_nogrp; ftactic =>
          rename_i mP2 hmP2
          obtain ⟨hL2, hmM2, hmP2'⟩ := hcla mP2 (by framecalc using hmP2)
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get1 hRo hC (by dsimp only [Rstk] at hmP2'; framecalc using hmP2') ?_
          dsimp only [Prod.fst]
          obtain ⟨Rb, hpb, hclb⟩ := deps_push_step (sp := sp - 1#64 + 1#64 + 1#64)
            (by simp [hspP2]) (by omega) (by omega) hmM2 ha (shl1_and1 (td >>> (1 : BitVec 64)))
            hmP2'
          clear hmP2' hmP2 hpa
          sym => fsteps_nogrp; ftactic =>
            rename_i mP3 hmP3
            obtain ⟨hL3, hmM3, hmP3'⟩ := hclb mP3 (by framecalc using hmP3)
            exact hEnd (sp - 1#64 + 1#64 + 1#64 + 1#64) _ mP3
              (by simp only [exprStkWeight_append, exprStkWeight]
                  have := lkDfsFrameWeight_expand2 (w := lkExprWeight (.app fV aV))
                    (c1 := lkExprWeight fV) (c2 := lkExprWeight aV) rfl; omega)
              ⟨regsP, scapP, _, sVisP, b1, b2, b3, b4, b5, b6, by rw [hL3, hL2, hL1],
               by simp [hspP3], by simp; omega, hmM3,
               by rw [hL3, hL2, hL1, ← b7]; dsimp only [Rstk] at hmP3'; framecalc using hmP3'⟩
    | lam _ dV bV _ | forallE _ dV bV _ =>
      dsimp only [lkExprTag]; rcases hcurLive with ⟨_, dp, bp, hC, _, hd, hb⟩
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩; dsimp only [Blocks.get] at hJlf
        have hEndLf : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
            exprStkWeight gN <
              exprStkWeight gInit + lkDfsFrameWeight (1 + lkExprWeight dV + lkExprWeight bV) false →
            DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
            _Jlf (spN, 1#32, ()) mN := fun spN gN mN hlt hInv =>
          hJlf (spN, 1#32, ()) mN
            (by sym => fsteps_nogrp; ftactic =>
              exact hEnd spN gN mN (by simp only [lkExprWeight]; exact hlt) hInv)
        clear hJlf
        dsimp only
        rintro ⟨_Jlf2, ⟨⟩⟩ ⟨hJlf2, _⟩; dsimp only [Blocks.get] at hJlf2
        have hEnterLf : _Jlf2 () mP1 := by
          apply hJlf2
          by_cases hdep : BitVec.ule 0x3FFFFFFFFFFFFFFF#64 (td >>> (1 : BitVec 64)) = true
          · have hExit := hClean capP stkP (sp - 1#64 + 1#64) 0#32 regsP scapP elems1 sVisP mP1
              b1 b2 b5 b6 hL1 (Or.inl rfl)
              (by rw [hL1, ← b7]; dsimp only [Rstk] at hmP1'; framecalc using hmP1')
            sym => fsteps_nogrp; ftactic => exact hExit
          · have hdepLt : BitVec.ult (td >>> (1 : BitVec 64)) 0x3FFFFFFFFFFFFFFF#64 = true := by
              have hf := Bool.eq_false_iff.mpr hdep
              simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at hf
              simp only [BitVec.ult, decide_eq_true_eq]; exact hf
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get1 hRo hC (by dsimp only [Rstk] at hmP1'; framecalc using hmP1') ?_
              dsimp only [Prod.fst]
              obtain ⟨Ra, hpa, hcla⟩ := deps_push_step (sp := sp - 1#64 + 1#64) (by simp [hspP1])
                (by omega) (by omega) hmM1 hd (shl1_and1 (td >>> (1 : BitVec 64))) hmP1'
              clear hmP1' hJlf2
              sym => fsteps_nogrp; ftactic =>
                rename_i mP2 hmP2
                obtain ⟨hL2, hmM2, hmP2'⟩ := hcla mP2 (by framecalc using hmP2)
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get2 hRo hC
                  (by dsimp only [Rstk] at hmP2'; framecalc using hmP2') ?_
                dsimp only [Prod.fst]
                obtain ⟨Rb, hpb, hclb⟩ := deps_push_step (sp := sp - 1#64 + 1#64 + 1#64)
                  (by simp [hspP2]) (by omega) (by omega) hmM2 hb
                  (shl1_and1 ((td >>> (1 : BitVec 64)) + 1#64)) hmP2'
                clear hmP2' hmP2 hpa
                sym => fsteps_nogrp; ftactic =>
                  rename_i mP3 hmP3
                  obtain ⟨hL3, hmM3, hmP3'⟩ := hclb mP3 (by framecalc using hmP3)
                  exact hEndLf (sp - 1#64 + 1#64 + 1#64 + 1#64) _ mP3
                    (by simp only [exprStkWeight_append, exprStkWeight, lkExprWeight]
                        have := lkDfsFrameWeight_expand2
                          (w := 1 + lkExprWeight dV + lkExprWeight bV)
                          (c1 := lkExprWeight dV) (c2 := lkExprWeight bV) rfl; omega)
                    ⟨regsP, scapP, _, sVisP, b1, b2, b3, b4, b5, b6, by rw [hL3, hL2, hL1],
                     by simp [hspP3], by simp; omega, hmM3,
                     by rw [hL3, hL2, hL1, ← b7]; dsimp only [Rstk] at hmP3'; framecalc using hmP3'⟩
        clear hJlf2; sym => fsteps_nogrp

private theorem deps_comp_push_tail_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt} {mObj : Mem 64}
    {rt mraw capP stkP sp cur td : BitVec 64} {mcap scapP : Nat} {curE : LkExpr}
    {live0 : AllocMap} {Rtail : Mem 64 → Prop} {regsP : List RegionEntry}
    {elemsP : List (BitVec 64)} {gInit : List (LkExpr × Bool)}
    {sVisP : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkP scapP)}
    {mP : Mem 64} {_Jbrk : Cont [i64, i64, i64, i32]} {_L : Cont [i64, i64, i64]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hRo : LkDecodeObjsRo st.1 mObj)
    (hTail : match curE with | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False)
    (hcurLive : LiveExprIn st.1 cur curE)
    (b1 : stkP ≠ 0#64) (b2 : AllocMap.insert live0 mraw mcap stkP = none)
    (b3 : 64 ≤ capP.toNat) (b4 : capP.toNat ≤ 0x01000000)
    (b5 : capP.toNat * 16 ≤ scapP) (b6 : scapP ≤ 2 ^ 64)
    (b7 : elemsP.length = capP.toNat * 2) (b8 : gInit.length + 4 ≤ capP.toNat)
    (hsp1 : (sp - 1#64).toNat = gInit.length) (b9 : DepsStkMatches st.1 elemsP gInit)
    (hmP : (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆ array64 stkP elemsP ⋆
      region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
      Eq mObj ⋆ Rtail) mP)
    (hClean : ∀ (cap stk spB : BitVec 64) (ok : BitVec 32) (regs : List RegionEntry)
      (scap : Nat) (elems : List (BitVec 64))
      (sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mC : Mem 64),
      stk ≠ 0#64 → AllocMap.insert live0 mraw mcap stk = none →
      cap.toNat * 16 ≤ scap → scap ≤ 2 ^ 64 → elems.length = cap.toNat * 2 →
      (ok = 0#32 ∨ ok = 1#32) →
      (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stk elems ⋆
        region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
        Eq mObj ⋆ Rtail) mC →
      _Jbrk (cap, stk, spB, ok, ()) mC)
    (hContP : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
      exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
      _L (capP, stkP, spN, ()) mN) :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (depsCompPush (_Jbrk, ()) (_L, ()) (sp - 1#64) cur (td >>> (1 : BitVec 64))
        (lkExprTag curE) capP stkP 1#32) mP := by
  let Rstk : Mem 64 → Prop :=
    MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
    region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
    Eq mObj ⋆ Rtail
  obtain ⟨R0, hp0, hcl0⟩ := deps_write_pair (base := stkP) (vs := elemsP) (idx := sp - 1#64)
    (R := Rstk) (m := mP) (by omega) (by omega) (by dsimp only [Rstk]; framecalc using hmP)
  clear hmP
  sym => fsteps_nogrp; ftactic =>
    rename_i mP1 hmP1
    let tdPost := ((td >>> (1 : BitVec 64)) <<< (1 : BitVec 64)) ||| 1#64
    let elems1 := (elemsP.set ((sp - 1#64).toNat * 2) cur).set ((sp - 1#64).toNat * 2 + 1) tdPost
    have hmP1' : (array64 stkP elems1 ⋆ Rstk) mP1 := hcl0 cur tdPost mP1 (by framecalc using hmP1)
    have hmM1 : DepsStkMatches st.1 elems1 (gInit ++ [(curE, true)]) := by
      simpa [elems1, tdPost, hsp1] using depsStkMatches_push (isPost := true) b9
        (by omega) hcurLive (shl1_or1_and1 _)
    have hL1 : elems1.length = capP.toNat * 2 := by simp [elems1, b7]
    have hspP1 : (sp - 1#64 + 1#64).toNat = gInit.length + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hspP2 : (sp - 1#64 + 1#64 + 1#64).toNat = gInit.length + 2 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hspP3 : (sp - 1#64 + 1#64 + 1#64 + 1#64).toNat = gInit.length + 3 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hspP4 : (sp - 1#64 + 1#64 + 1#64 + 1#64 + 1#64).toNat = gInit.length + 4 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hNe5 : lkExprTag curE ≠ 5#32 := by
      cases curE <;> simp [lkExprTag] at hTail ⊢
    rintro ⟨_Jend, ⟨⟩⟩ ⟨hJend, _⟩; dsimp only [Blocks.get] at hJend
    have hEnd : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
        exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
        DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
        _Jend (spN, 1#32, ()) mN := fun spN gN mN hlt hInv =>
      hJend (spN, 1#32, ()) mN (by sym => fsteps_nogrp; ftactic => exact hContP spN gN mN hlt hInv)
    clear hJend hmP1 hp0
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩; dsimp only [Blocks.get] at hJlf
      have hEndLf : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
          exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
          DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
          _Jlf (spN, 1#32, ()) mN := fun spN gN mN hlt hInv =>
        hJlf (spN, 1#32, ()) mN
          (by sym => fsteps_nogrp; ftactic => exact hEnd spN gN mN hlt hInv)
      clear hJlf; dsimp only
      rintro ⟨_Jlf2, ⟨⟩⟩ ⟨hJlf2, _⟩; clear hJlf2
      cases curE with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _
      | app _ _ | lam _ _ _ _ | forallE _ _ _ _ => cases hTail
      | letE nmV tV vV bV ndV =>
        dsimp only [lkExprTag]; rcases hcurLive with ⟨_, tp, vp, bp, hC, _, ht, hv, hb⟩
        by_cases hdep : BitVec.ule 0x3FFFFFFFFFFFFFFF#64 (td >>> (1 : BitVec 64)) = true
        · have hExit := hClean capP stkP (sp - 1#64 + 1#64) 0#32 regsP scapP elems1 sVisP mP1
            b1 b2 b5 b6 hL1 (Or.inl rfl)
            (by rw [hL1, ← b7]; dsimp only [Rstk] at hmP1'; framecalc using hmP1')
          sym => fsteps; ftactic => exact hExit
        · have hdepLt : BitVec.ult (td >>> (1 : BitVec 64)) 0x3FFFFFFFFFFFFFFF#64 = true := by
            have hf := Bool.eq_false_iff.mpr hdep
            simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at hf
            simp only [BitVec.ult, decide_eq_true_eq]; exact hf
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hC (by dsimp only [Rstk] at hmP1'; framecalc using hmP1') ?_
            dsimp only [Prod.fst]
            obtain ⟨Ra, hpa, hcla⟩ := deps_push_step (sp := sp - 1#64 + 1#64) (by simp [hspP1])
              (by omega) (by omega) hmM1 ht (shl1_and1 (td >>> (1 : BitVec 64))) hmP1'
            clear hmP1'
            sym => fsteps_nogrp; ftactic =>
              rename_i mP2 hmP2
              obtain ⟨hL2, hmM2, hmP2'⟩ := hcla mP2 (by framecalc using hmP2)
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get2 hRo hC (by dsimp only [Rstk] at hmP2'; framecalc using hmP2') ?_
              dsimp only [Prod.fst]
              obtain ⟨Rb, hpb, hclb⟩ := deps_push_step (sp := sp - 1#64 + 1#64 + 1#64)
                (by simp [hspP2]) (by omega) (by omega) hmM2 hv (shl1_and1 (td >>> (1 : BitVec 64)))
                hmP2'
              clear hmP2' hmP2 hpa
              sym => fsteps_nogrp; ftactic =>
                rename_i mP3 hmP3
                obtain ⟨hL3, hmM3, hmP3'⟩ := hclb mP3 (by framecalc using hmP3)
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get3 hRo hC (by dsimp only [Rstk] at hmP3'; framecalc using hmP3') ?_
                dsimp only [Prod.fst]
                obtain ⟨Rc, hpc, hclc⟩ := deps_push_step (sp := sp - 1#64 + 1#64 + 1#64 + 1#64)
                  (by simp [hspP3]) (by omega) (by omega) hmM3 hb
                  (shl1_and1 ((td >>> (1 : BitVec 64)) + 1#64)) hmP3'
                clear hmP3' hmP3 hpb
                sym => fsteps_nogrp; ftactic =>
                  rename_i mP4 hmP4
                  obtain ⟨hL4, hmM4, hmP4'⟩ := hclc mP4 (by framecalc using hmP4)
                  exact hEndLf (sp - 1#64 + 1#64 + 1#64 + 1#64 + 1#64) _ mP4
                    (by simp only [exprStkWeight_append, exprStkWeight]
                        have := lkDfsFrameWeight_expand3
                          (w := lkExprWeight (.letE nmV tV vV bV ndV))
                          (c1 := lkExprWeight tV) (c2 := lkExprWeight vV) (c3 := lkExprWeight bV)
                          rfl
                        omega)
                    ⟨regsP, scapP, _, sVisP, b1, b2, b3, b4, b5, b6, by rw [hL4, hL3, hL2, hL1],
                     by simp [hspP4], by simp; omega, hmM4,
                     by rw [hL4, hL3, hL2, hL1, ← b7]; dsimp only [Rstk] at hmP4'
                        framecalc using hmP4'⟩
      | mdata mdV bV =>
        dsimp only [lkExprTag]; rcases hcurLive with ⟨_, bp, hC, _, hb⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get1 hRo hC (by dsimp only [Rstk] at hmP1'; framecalc using hmP1') ?_
          dsimp only [Prod.fst]
          obtain ⟨Ra, hpa, hcla⟩ := deps_push_step (sp := sp - 1#64 + 1#64) (by simp [hspP1])
            (by omega) (by omega) hmM1 hb (shl1_and1 (td >>> (1 : BitVec 64))) hmP1'
          clear hmP1'
          sym => fsteps_nogrp; ftactic =>
            rename_i mP2 hmP2
            obtain ⟨hL2, hmM2, hmP2'⟩ := hcla mP2 (by framecalc using hmP2)
            exact hEndLf (sp - 1#64 + 1#64 + 1#64) _ mP2
              (by simp only [exprStkWeight_append, exprStkWeight]
                  have := lkDfsFrameWeight_expand1 (w := lkExprWeight (.mdata mdV bV))
                    (c := lkExprWeight bV) rfl
                  omega)
              ⟨regsP, scapP, _, sVisP, b1, b2, b3, b4, b5, b6, by rw [hL2, hL1],
               by simp [hspP2], by simp; omega, hmM2,
               by rw [hL2, hL1, ← b7]; dsimp only [Rstk] at hmP2'; framecalc using hmP2'⟩
      | proj snmV idxV bV =>
        dsimp only [lkExprTag]; rcases hcurLive with ⟨_, _, bp, hC, _, _, hb⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get2 hRo hC (by dsimp only [Rstk] at hmP1'; framecalc using hmP1') ?_
          dsimp only [Prod.fst]
          obtain ⟨Ra, hpa, hcla⟩ := deps_push_step (sp := sp - 1#64 + 1#64) (by simp [hspP1])
            (by omega) (by omega) hmM1 hb (shl1_and1 (td >>> (1 : BitVec 64))) hmP1'
          clear hmP1'
          sym => fsteps_nogrp; ftactic =>
            rename_i mP2 hmP2
            obtain ⟨hL2, hmM2, hmP2'⟩ := hcla mP2 (by framecalc using hmP2)
            exact hEndLf (sp - 1#64 + 1#64 + 1#64) _ mP2
              (by simp only [exprStkWeight_append, exprStkWeight]
                  have := lkDfsFrameWeight_expand1 (w := lkExprWeight (.proj snmV idxV bV))
                    (c := lkExprWeight bV) rfl
                  omega)
              ⟨regsP, scapP, _, sVisP, b1, b2, b3, b4, b5, b6, by rw [hL2, hL1],
               by simp [hspP2], by simp; omega, hmM2,
               by rw [hL2, hL1, ← b7]; dsimp only [Rstk] at hmP2'; framecalc using hmP2'⟩

private theorem deps_comp_push_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt} {mObj : Mem 64}
    {rt mraw capP stkP sp cur td : BitVec 64} {mcap scapP : Nat} {curE : LkExpr}
    {live0 : AllocMap} {Rtail : Mem 64 → Prop} {regsP : List RegionEntry}
    {elemsP : List (BitVec 64)} {gInit : List (LkExpr × Bool)}
    {sVisP : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkP scapP)}
    {mP : Mem 64} {_Jbrk : Cont [i64, i64, i64, i32]} {_L : Cont [i64, i64, i64]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hRo : LkDecodeObjsRo st.1 mObj)
    (hComp : isCompoundExpr curE = true) (hcurLive : LiveExprIn st.1 cur curE)
    (b1 : stkP ≠ 0#64) (b2 : AllocMap.insert live0 mraw mcap stkP = none)
    (b3 : 64 ≤ capP.toNat) (b4 : capP.toNat ≤ 0x01000000)
    (b5 : capP.toNat * 16 ≤ scapP) (b6 : scapP ≤ 2 ^ 64)
    (b7 : elemsP.length = capP.toNat * 2) (b8 : gInit.length + 4 ≤ capP.toNat)
    (hsp1 : (sp - 1#64).toNat = gInit.length) (b9 : DepsStkMatches st.1 elemsP gInit)
    (hmP : (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆ array64 stkP elemsP ⋆
      region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
      Eq mObj ⋆ Rtail) mP)
    (hClean : ∀ (cap stk spB : BitVec 64) (ok : BitVec 32) (regs : List RegionEntry)
      (scap : Nat) (elems : List (BitVec 64))
      (sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mC : Mem 64),
      stk ≠ 0#64 → AllocMap.insert live0 mraw mcap stk = none →
      cap.toNat * 16 ≤ scap → scap ≤ 2 ^ 64 → elems.length = cap.toNat * 2 →
      (ok = 0#32 ∨ ok = 1#32) →
      (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stk elems ⋆
        region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
        Eq mObj ⋆ Rtail) mC →
      _Jbrk (cap, stk, spB, ok, ()) mC)
    (hContP : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
      exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
      _L (capP, stkP, spN, ()) mN) :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (depsCompPush (_Jbrk, ()) (_L, ()) (sp - 1#64) cur (td >>> (1 : BitVec 64))
        (lkExprTag curE) capP stkP 1#32) mP := by
  cases curE with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => simp [isCompoundExpr] at hComp
  | app _ _ | lam _ _ _ _ | forallE _ _ _ _ =>
    exact deps_comp_push_head_wp hGet hRo trivial hcurLive b1 b2 b3 b4 b5 b6 b7 b8 hsp1 b9 hmP
      hClean hContP
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    exact deps_comp_push_tail_wp hGet hRo trivial hcurLive b1 b2 b3 b4 b5 b6 b7 b8 hsp1 b9 hmP
      hClean hContP

private theorem deps_comp_gray_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt} {mObj : Mem 64}
    {rt mraw cap stk sp cur td : BitVec 64} {mcap scap : Nat} {curE : LkExpr}
    {live0 : AllocMap} {Rtail : Mem 64 → Prop} {regs : List RegionEntry}
    {elems : List (BitVec 64)} {gInit : List (LkExpr × Bool)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {mL : Mem 64} {_Jbrk : Cont [i64, i64, i64, i32]} {_L : Cont [i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hHins : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hRo : LkDecodeObjsRo st.1 mObj)
    (hComp : isCompoundExpr curE = true) (hcurLive : LiveExprIn st.1 cur curE)
    (hstkNe : stk ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stk = none)
    (hcapLo : 64 ≤ cap.toNat) (hcapHi : cap.toNat ≤ 0x01000000)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2) (hsp1 : (sp - 1#64).toNat = gInit.length)
    (hgLeCap : gInit.length + 1 ≤ cap.toNat) (hmatchInit : DepsStkMatches st.1 elems gInit)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      Eq mObj ⋆ Rtail) mL)
    (hClean : ∀ (capB stkB spB : BitVec 64) (ok : BitVec 32) (regsB : List RegionEntry)
      (scapB : Nat) (elemsB : List (BitVec 64))
      (sVisB : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkB scapB))
      (mC : Mem 64),
      stkB ≠ 0#64 → AllocMap.insert live0 mraw mcap stkB = none →
      capB.toNat * 16 ≤ scapB → scapB ≤ 2 ^ 64 → elemsB.length = capB.toNat * 2 →
      (ok = 0#32 ∨ ok = 1#32) →
      (MultiHeapInv rt regsB sVisB.live ⋆ sVisB.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stkB elemsB ⋆
        region (stkB + BitVec.ofNat 64 (elemsB.length * 8)) (scapB - elemsB.length * 8) ⋆
        Eq mObj ⋆ Rtail) mC →
      _Jbrk (capB, stkB, spB, ok, ()) mC)
    (ih : ∀ (st' : BitVec 64 × BitVec 64 × BitVec 64 × List (LkExpr × Bool)) (ml' : Mem 64),
      exprStkWeight st'.2.2.2 < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) st' ml' →
      _L (st'.1, st'.2.1, st'.2.2.1, ()) ml') :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (depsCompGray rt mraw (_Jbrk, ()) (_L, ()) cap stk
        (sp - 1#64) cur (td >>> (1 : BitVec 64)) (lkExprTag curE) 1#32) mL := by
  apply wp_call_of_spec; apply hHins; dsimp only [vals, Arg.val]
  refine lkLeafHmap_insert_step (s := sVis)
    (R := region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      Eq mObj ⋆ Rtail)
    (by framecalc using hmL) fun okG regs1 sVis1 m1 hm1 => ?_
  dsimp only [Prod.fst]
  by_cases hokG : okG = 0#64
  · rw [hokG]
    have hExit := hClean cap stk (sp - 1#64) 0#32 regs1 scap elems sVis1 m1 hstkNe hstkNone
      hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hm1)
    sym => fsteps_nogrp; ftactic => exact hExit
  · sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jrm, ⟨⟩⟩ ⟨hJrm, _⟩; dsimp only [Blocks.get] at hJrm
      have hRoom : ∀ (capP stkP : BitVec 64) (regsP : List RegionEntry) (scapP : Nat)
          (elemsP : List (BitVec 64))
          (sVisP : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkP scapP))
          (mP : Mem 64),
          stkP ≠ 0#64 → AllocMap.insert live0 mraw mcap stkP = none →
          64 ≤ capP.toNat → capP.toNat ≤ 0x01000000 →
          capP.toNat * 16 ≤ scapP → scapP ≤ 2 ^ 64 →
          elemsP.length = capP.toNat * 2 → gInit.length + 4 ≤ capP.toNat →
          DepsStkMatches st.1 elemsP gInit →
          (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
            array64 stkP elemsP ⋆
            region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
            Eq mObj ⋆ Rtail) mP →
          _Jrm (capP, stkP, 1#32, ()) mP :=
        fun capP stkP regsP scapP elemsP sVisP mP b1 b2 b3 b4 b5 b6 b7 b8 b9 hmP =>
          hJrm (capP, stkP, 1#32, ()) mP
            (deps_comp_push_wp hGet hRo hComp hcurLive b1 b2 b3 b4 b5 b6 b7 b8 hsp1 b9 hmP hClean
              (fun spN gN mN hlt hInv => ih (capP, stkP, spN, gN) mN hlt hInv))
      clear hJrm
      by_cases hNeed : cap.toNat < gInit.length + 4
      · have hgt : BitVec.ult cap (sp - 1#64 + 4#64) = true := by
          simp only [BitVec.ult]; rw [BitVec.toNat_add]
          exact decide_eq_true (by rw [show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega)
        have hncap := bv64_shl1_bv cap (by omega)
        have hncapN := bv64_shl1_nat cap (by omega)
        by_cases hhi : 0x01000000 < cap.toNat * 2
        · have hgtM : BitVec.ult 0x01000000#64 (cap <<< (1 : BitVec 64)) = true := by
            simp only [BitVec.ult]; exact decide_eq_true (by change 0x01000000 < _; omega)
          have hExit := hClean cap stk (sp - 1#64) 0#32 regs1 scap elems sVis1 m1 hstkNe hstkNone
            hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hm1)
          sym => fsteps_nogrp; ftactic => exact hExit
        · have hleM : BitVec.ult 0x01000000#64 (cap <<< (1 : BitVec 64)) = false := by
            simp only [BitVec.ult]; exact decide_eq_false (by change ¬ (0x01000000 < _); omega)
          have hgtC : BitVec.ult cap (cap <<< (1 : BitVec 64)) = true := by
            simp only [BitVec.ult]; exact decide_eq_true (by omega)
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
            refine lkLeafStk_realloc_2word_step (ncap := cap <<< (1 : BitVec 64))
              (keepPairs := gInit.length) hstkNe hstkNone (by omega) (by omega) hcapSc hscapFit
              helLen (by omega) (by framecalc using hm1)
              (fun mO hmO => by
                dsimp only [Prod.fst]
                have hExit := hClean cap stk (sp - 1#64) 0#32 regs1 scap elems sVis1 mO hstkNe
                  hstkNone hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hmO)
                sym => fsteps_nogrp; ftactic => exact hExit)
              (fun np regs' newScap newElems sVis' mN hnpNe hnpNone hnewLe hnewFit hlenN htakeN
                  hsEq hmN => by
                dsimp only [Prod.fst]
                have hgo := hRoom (cap <<< (1 : BitVec 64)) np regs' newScap newElems sVis' mN
                  hnpNe hnpNone (by omega) (by omega) hnewLe hnewFit hlenN (by omega)
                  (depsStkMatches_take_prefix hmatchInit (by omega) htakeN)
                  (by rw [hsEq mraw]; framecalc using hmN)
                sym => fsteps_nogrp; ftactic => exact hgo)
      · have hle : BitVec.ult cap (sp - 1#64 + 4#64) = false := by
          simp only [BitVec.ult]; rw [BitVec.toNat_add]
          exact decide_eq_false (by rw [show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega)
        have hgo := hRoom cap stk regs1 scap elems sVis1 m1 hstkNe hstkNone hcapLo hcapHi hcapSc
          hscapFit helLen (by omega) hmatchInit (by framecalc using hm1)
        sym => fsteps_nogrp; ftactic => exact hgo

private theorem deps_tag_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt} {d : LkDecodeEnvData}
    {mObj : Mem 64} {rt pool envRaw lps mraw cap stk sp cur td : BitVec 64}
    {mcap scap : Nat} {curE : LkExpr} {lpsV : List LkName} {live0 : AllocMap}
    {R : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {gInit : List (LkExpr × Bool)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {mL : Mem 64} {_Jbrk : Cont [i64, i64, i64, i32]} {_L : Cont [i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hHins : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNok : Γ.Has "lk_sc_name_ok" lkScNameOkNullRoSpec)
    (hLc : Γ.Has "lk_sc_level_closed" lkScLevelClosedRoSpec)
    (hLlc : Γ.Has "lk_sc_level_list_closed" lkScLevelListClosedRoSpec)
    (hEnv : sfSafeEnvInv st envRaw d) (hRo : LkDecodeObjsRo st.1 mObj)
    (hlps : LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty)
      lpsV lps) (hcurLive : LiveExprIn st.1 cur curE)
    (hstkNe : stk ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stk = none)
    (hcapLo : 64 ≤ cap.toNat) (hcapHi : cap.toNat ≤ 0x01000000)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2) (hsp1 : (sp - 1#64).toNat = gInit.length)
    (hspLe : gInit.length < cap.toNat) (hmatchInit : DepsStkMatches st.1 elems gInit)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      (Eq mObj ⋆ (d.mem st envRaw ⋆ R))) mL)
    (hClean : ∀ (capB stkB spB : BitVec 64) (ok : BitVec 32) (regsB : List RegionEntry)
      (scapB : Nat) (elemsB : List (BitVec 64))
      (sVisB : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkB scapB))
      (mC : Mem 64),
      stkB ≠ 0#64 → AllocMap.insert live0 mraw mcap stkB = none →
      capB.toNat * 16 ≤ scapB → scapB ≤ 2 ^ 64 → elemsB.length = capB.toNat * 2 →
      (ok = 0#32 ∨ ok = 1#32) →
      (MultiHeapInv rt regsB sVisB.live ⋆ sVisB.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stkB elemsB ⋆
        region (stkB + BitVec.ofNat 64 (elemsB.length * 8)) (scapB - elemsB.length * 8) ⋆
        (Eq mObj ⋆ (d.mem st envRaw ⋆ R))) mC →
      _Jbrk (capB, stkB, spB, ok, ()) mC)
    (hCont : ∀ (regsC : List RegionEntry)
      (sVisC : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mC : Mem 64),
      (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stk elems ⋆
        region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
        (Eq mObj ⋆ (d.mem st envRaw ⋆ R))) mC →
      _L (cap, stk, sp - 1#64, ()) mC)
    (ih : ∀ (st' : BitVec 64 × BitVec 64 × BitVec 64 × List (LkExpr × Bool)) (ml' : Mem 64),
      exprStkWeight st'.2.2.2 < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ (d.mem st envRaw ⋆ R)) st' ml' →
      _L (st'.1, st'.2.1, st'.2.2.1, ()) ml') :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (depsTag rt pool envRaw lps 0#64 mraw (_Jbrk, ()) (_L, ()) cap stk
        (sp - 1#64) cur (td >>> (1 : BitVec 64))) mL := by
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine ro_liveExpr_tag_spec hRo hcurLive (by framecalc using hmL) ?_
  dsimp only [Prod.fst]
  by_cases hComp : isCompoundExpr curE = true
  · obtain ⟨hn0, hn9, hn1, hn2, hle11, hn3, hn4⟩ := comp_tag_props hComp
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jgr, ⟨⟩⟩ ⟨hJgr, _⟩; dsimp only [Blocks.get] at hJgr
      have hEnterGr : _Jgr (1#32, ()) mL :=
        hJgr (1#32, ()) mL (deps_comp_gray_wp (Rtail := d.mem st envRaw ⋆ R)
          hRealloc hHins hGet hRo hComp hcurLive hstkNe hstkNone hcapLo hcapHi
          hcapSc hscapFit helLen hsp1 hspLe hmatchInit (by framecalc using hmL)
          (fun cB sB spB oB rB scB elB sVB mC a1 a2 a3 a4 a5 hokB hmC =>
            hClean cB sB spB oB rB scB elB sVB mC a1 a2 a3 a4 a5 hokB (by framecalc using hmC))
          ih)
      clear hJgr
      by_cases hProj : lkExprTag curE = 11#32
      · cases curE with
        | proj snmV _ _ =>
          rcases hcurLive with ⟨snmP, _, _, hC, hsnm, _, _⟩
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get0 hRo hC (by framecalc using hmL) ?_
            dsimp only [Prod.fst]
            apply wp_call_of_spec; apply hNok
            dsimp only [vals, Arg.val, lkScNameOkNullRoSpec]
            refine ⟨rfl, st, d, snmV, mObj, _, _, hEnv, hRo, hsnm,
              by framecalc using hmL, by framecalc using hmL, fun rP => ?_⟩
            by_cases hrP : rP = 0#32
            · rw [hrP]
              have hExit := hClean cap stk (sp - 1#64) 0#32 regs scap elems sVis mL
                hstkNe hstkNone hcapSc hscapFit helLen (Or.inl rfl) hmL
              sym => fsteps_nogrp; ftactic => exact hExit
            · sym => fsteps_nogrp
        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ =>
          simp [lkExprTag] at hProj
      · sym => fsteps_nogrp
  · cases curE with
    | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _
    | mdata _ _ | proj _ _ _ => simp [isCompoundExpr] at hComp
    | bvar idxV =>
      dsimp only [lkExprTag]; rcases hcurLive with ⟨idxp, hC, _⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC (by framecalc using hmL) ?_
        dsimp only [Prod.fst]
        by_cases hbad : (idxp &&& 1#64) = 0#64 ∨
            BitVec.ule (td >>> (1 : BitVec 64)) (idxp >>> (1 : BitVec 64)) = true
        · have hExit := hClean cap stk (sp - 1#64) 0#32 regs scap elems sVis mL hstkNe
            hstkNone hcapSc hscapFit helLen (Or.inl rfl) hmL
          rcases hbad with h0 | hge
          · sym => fsteps_nogrp; ftactic => exact hExit
          · by_cases h0 : (idxp &&& 1#64) = 0#64
            · sym => fsteps_nogrp; ftactic => exact hExit
            · sym => fsteps_nogrp; ftactic => exact hExit
        · obtain ⟨h1, hlt⟩ := not_or.mp hbad
          have hlt' : BitVec.ult (idxp >>> (1 : BitVec 64)) (td >>> (1 : BitVec 64)) = true := by
            have hf := Bool.eq_false_iff.mpr hlt
            simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at hf
            simp only [BitVec.ult, decide_eq_true_eq]; exact hf
          have hgo := hCont regs sVis mL hmL
          sym => fsteps_nogrp; ftactic => exact hgo
    | lit _ =>
      dsimp only [lkExprTag]; have hgo := hCont regs sVis mL hmL
      sym => fsteps_nogrp; ftactic => exact hgo
    | fvar _ | mvar _ =>
      dsimp only [lkExprTag]
      have hExit := hClean cap stk (sp - 1#64) 0#32 regs scap elems sVis mL hstkNe
        hstkNone hcapSc hscapFit helLen (Or.inl rfl) hmL
      sym => fsteps_nogrp; ftactic => exact hExit
    | sort u0 =>
      dsimp only [lkExprTag]; rcases hcurLive with ⟨up, hC, hu0⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC (by framecalc using hmL) ?_
        dsimp only [Prod.fst]
        apply wp_call_of_spec; apply hLc
        dsimp only [vals, Arg.val, lkScLevelClosedRoSpec]
        refine ⟨st.1, mObj, regs, sVis.live, u0, lpsV,
          sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
          region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
          d.mem st envRaw ⋆ R, hRo, hu0.1, hlps, by framecalc using hmL,
          fun r regs2 m2 hr hm2 => ?_⟩
        rcases hr with rfl | rfl
        · have hExit := hClean cap stk (sp - 1#64) 0#32 regs2 scap elems sVis m2
            hstkNe hstkNone hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hm2)
          sym => fsteps_nogrp; ftactic => exact hExit
        · have hgo := hCont regs2 sVis m2 (by framecalc using hm2)
          sym => fsteps_nogrp; ftactic => exact hgo
    | const nmV usV =>
      dsimp only [lkExprTag]; rcases hcurLive with ⟨nmp, usp, hC, hnm, hus⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC (by framecalc using hmL) ?_
        dsimp only [Prod.fst]
        apply wp_call_of_spec; apply hNok
        dsimp only [vals, Arg.val, lkScNameOkNullRoSpec]
        refine ⟨rfl, st, d, nmV, mObj, _, _, hEnv, hRo, hnm,
          by framecalc using hmL, by framecalc using hmL, fun r1 => ?_⟩
        by_cases hr1 : r1 = 0#32
        · rw [hr1]
          have hExit := hClean cap stk (sp - 1#64) 0#32 regs scap elems sVis mL hstkNe
            hstkNone hcapSc hscapFit helLen (Or.inl rfl) hmL
          sym => fsteps_nogrp; ftactic => exact hExit
        · sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hC (by framecalc using hmL) ?_
            dsimp only [Prod.fst]
            apply wp_call_of_spec; apply hLlc
            dsimp only [vals, Arg.val, lkScLevelListClosedRoSpec]
            refine ⟨st.1, mObj, regs, sVis.live, usV, lpsV,
              sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
              region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
              d.mem st envRaw ⋆ R, hRo, hus.1, hlps, by framecalc using hmL,
              fun r2 regs2 m2 hr2 hm2 => ?_⟩
            rcases hr2 with rfl | rfl
            · have hExit := hClean cap stk (sp - 1#64) 0#32 regs2 scap elems sVis m2
                hstkNe hstkNone hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hm2)
              sym => fsteps_nogrp; ftactic => exact hExit
            · have hgo := hCont regs2 sVis m2 (by framecalc using hm2)
              sym => fsteps_nogrp; ftactic => exact hgo

theorem lk_sc_expr_deps_clean_null_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hHinit : Γ.Has "lk_hmap_init" lkHmapInitSpec)
    (hHdest : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec)
    (hHget : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hHins : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNok : Γ.Has "lk_sc_name_ok" lkScNameOkNullRoSpec)
    (hLc : Γ.Has "lk_sc_level_closed" lkScLevelClosedRoSpec)
    (hLlc : Γ.Has "lk_sc_level_list_closed" lkScLevelListClosedRoSpec) :
    ∀ xs m Q, lkScExprDepsCleanNullSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_sc_expr_deps_clean.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_sc_expr_deps_clean]
  rintro ⟨rt, pool, envRaw, e, lps, blk, ⟨⟩⟩ m Q
    ⟨rfl, st, d, mObj, regs0, live0, eV, lpsV, R, hEnv, hRo, he, hlps, hm0, hQ⟩
  unfold Func.wp lk_sc_expr_deps_clean_body
  let Rf : Mem 64 → Prop := Eq mObj ⋆ (d.mem st envRaw ⋆ R)
  by_cases hrt0 : rt = 0#64
  · rw [hrt0]; sym => fsteps; ftactic => exact hQ 0#32 regs0 m (Or.inl rfl) hm0
  have henv0 := hEnv.1; obtain ⟨he0, heE⟩ := ro_liveExpr_ne0_even he
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
    refine ⟨regs0, live0, Rf, by dsimp only [Rf]; framecalc using hm0, fun mraw m1 hresM => ?_⟩
    rcases hresM with ⟨rfl, _, hm1⟩ |
      ⟨regs1, mcap, _, hmNe, _, hmLe, _, _, _, hmLt, hmNone, hm1⟩
    · sym => fsteps; ftactic =>
        exact hQ 0#32 regs0 m1 (Or.inl rfl) (by dsimp only [Rf] at hm1; framecalc using hm1)
    change 32 ≤ mcap at hmLe; have hmFit : mcap ≤ 2 ^ 64 := by omega
    obtain ⟨v0, v1, v2, v3, hmHdr⟩ := region_split_hmapHdr (p := mraw) (m := m1) hmLe hmFit
      (R := MultiHeapInv rt regs1 (AllocMap.insert live0 mraw mcap) ⋆ Rf) (by framecalc using hm1)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hHinit; dsimp only [vals, Arg.val, lkHmapInitSpec]
      refine ⟨v0, v1, v2, v3,
        region (mraw + 32#64) (mcap - 32) ⋆
        MultiHeapInv rt regs1 (AllocMap.insert live0 mraw mcap) ⋆
        Rf, by framecalc using hmHdr, fun m2 hm2 => ?_⟩
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
      refine ⟨regs1, AllocMap.insert live0 mraw mcap,
        lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆ region (mraw + 32#64) (mcap - 32) ⋆ Rf,
        by framecalc using hm2, fun sraw m3 hresS => ?_⟩
      rcases hresS with ⟨rfl, _, hm3⟩ |
        ⟨regs2, scap0, _, hsNe, _, hsLe, _, _, _, hsLt, hsNone, hm3⟩
      · sym => fsteps_nogrp; ftactic =>
          let sE : LkLeafHmap (AllocMap.insert live0 mraw mcap) := LkLeafHmap.empty _
          have hsm : sE.mem mraw = lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 := by
            funext mx; simp [sE, LkLeafHmap.mem, LkLeafHmap.empty, lkSlot24BufFoot, sep_emp]
          have hsl : sE.live = AllocMap.insert live0 mraw mcap := rfl
          apply wp_call_of_spec; apply hHdest; dsimp only [vals, Arg.val]
          refine lkLeafHmap_destroy_step (s := sE) (m := m3)
            (R := region (mraw + 32#64) (mcap - 32) ⋆ Rf)
            (by rw [hsl, hsm]; framecalc using hm3) fun regsD mD hmD => ?_
          have hmReg := hmapHdr_slack_to_region hmLe hmFit
            (by framecalc using hmD : (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
              region (mraw + 32#64) (mcap - 32) ⋆
              (MultiHeapInv rt regsD (AllocMap.insert live0 mraw mcap) ⋆ Rf)) mD)
          apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
          refine ⟨regsD, AllocMap.insert live0 mraw mcap, Rf, ?_⟩
          rw [ite_eq_right hmNe]
          refine ⟨mcap, AllocMap.insert_self live0 mraw mcap, by framecalc using hmReg,
            fun regsF mF _ hmF => ?_⟩
          rw [allocMap_erase_insert_self_of_none hmNone] at hmF
          sym => fsteps; ftactic =>
            exact hQ 0#32 regsF mF (Or.inl rfl) (by dsimp only [Rf] at hmF; framecalc using hmF)
      change 1024 ≤ scap0 at hsLe; have hsFit : scap0 ≤ 2 ^ 64 := by omega
      obtain ⟨elems0, helLen0, hmArr0⟩ := region_split_array64_lt (p := sraw) (m := m3) (n := 128)
        (by omega) hsFit
        (R := MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live0 mraw mcap) sraw scap0) ⋆
          lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆ region (mraw + 32#64) (mcap - 32) ⋆ Rf)
        (by framecalc using hm3)
      obtain ⟨Rp0, hp0, hcl0⟩ := array64_focus_pair_lt (idx := 0) (by omega) (by decide)
        (by framecalc using hmArr0 : (array64 sraw elems0 ⋆ _) m3)
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, BitVec.add_zero] at hp0 hcl0
      clear hmArr0 hm3 hm2 hmHdr hm1 hm0
      sym => fsteps_nogrp; ftactic =>
        rename_i m4 hm4
        have hmStk0 := hcl0 e 0#64 m4 (by framecalc using hm4)
        let elemsInit := (elems0.set 0 e).set 1 0#64
        have hmMatch0 : DepsStkMatches st.1 elemsInit [(eV, false)] := by
          have h0 : DepsStkMatches st.1 elems0 [] := ⟨by simp, fun _ hk => by cases hk⟩
          simpa [elemsInit] using
            depsStkMatches_push (isPost := false) h0 (by simp [helLen0]) he rfl
        let sVis0 : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) sraw scap0) :=
          LkLeafHmap.empty _
        rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩; dsimp only [Blocks.get] at hJbrk
        have hClean : ∀ (cap stk spB : BitVec 64) (ok : BitVec 32) (regs : List RegionEntry)
            (scap : Nat) (elems : List (BitVec 64))
            (sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
            (mC : Mem 64),
            stk ≠ 0#64 → AllocMap.insert live0 mraw mcap stk = none →
            cap.toNat * 16 ≤ scap → scap ≤ 2 ^ 64 → elems.length = cap.toNat * 2 →
            (ok = 0#32 ∨ ok = 1#32) →
            (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
              array64 stk elems ⋆
              region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ Rf) mC →
            _Jbrk (cap, stk, spB, ok, ()) mC := fun cap stk spB ok regs scap elems sVis mC
              a1 a2 a3 a4 a5 hok hmC =>
          hJbrk (cap, stk, spB, ok, ()) mC (deps_cleanup_wp hHdest hFree hmNe hmNone hmLe hmFit
            a1 a2 a3 a4 a5 hmC fun regs' m' hm' =>
              hQ ok regs' m' hok (by dsimp only [Rf] at hm'; framecalc using hm'))
        clear hJbrk
        refine wp_while_record_mem (ts := [i64, i64, i64])
          (α := BitVec 64 × BitVec 64 × BitVec 64 × List (LkExpr × Bool))
          (fun s => (s.1, s.2.1, s.2.2.1, ()))
          (fun s => exprStkWeight s.2.2.2)
          (DepsLoopInv rt mraw mcap st.1 live0 Rf)
          (fun _L hL => hL (64#64, sraw, 1#64, [(eV, false)]) m4
            ⟨regs2, scap0, elemsInit, sVis0, hsNe, hsNone, by decide, by decide,
             by change 64 * 16 ≤ scap0; omega, hsFit, by simp [elemsInit, helLen0], by simp,
             by simp, hmMatch0, by
               have hl : elemsInit.length * 8 = 1024 := by simp [elemsInit, helLen0]
               have h128 : (128 * 8 : Nat) = 1024 := rfl; rw [h128] at hmStk0
               have hsm : sVis0.mem mraw = lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 := by
                 funext mx; simp [sVis0, LkLeafHmap.mem, LkLeafHmap.empty, lkSlot24BufFoot, sep_emp]
               have hsl : sVis0.live =
                   AllocMap.insert (AllocMap.insert live0 mraw mcap) sraw scap0 := rfl
               rw [hl, hsm, hsl]; dsimp only [elemsInit, Rf] at hmStk0 ⊢; framecalc using hmStk0⟩)
          fun _L ⟨cap, stk, sp, g⟩ mL
            ⟨regs, scap, elems, sVis, hstkNe, hstkNone, hcapLo, hcapHi, hcapSc, hscapFit,
             helLen, hspEq, hgleCap, hmatch, hmL⟩ ih => ?_
        dsimp only [Blocks.get]
        by_cases hsp0 : sp = 0#64
        · subst hsp0; have hExit := hClean cap stk 0#64 1#32 regs scap elems sVis mL hstkNe hstkNone
            hcapSc hscapFit helLen (Or.inr rfl) hmL
          clear ih hClean; sym => fsteps_nogrp
        have hgNe : g ≠ [] := fun h =>
          hsp0 (BitVec.eq_of_toNat_eq (by rw [h] at hspEq; simpa using hspEq))
        obtain ⟨gInit, curE, isPost, hgEq, hgLen, hmatchInit, hcurLive, htdOk, hwtEq⟩ :=
          depsStkMatches_pop hgNe hmatch
        have hspPos : 0 < sp.toNat := by omega
        have hspGt : BitVec.ult 0#64 sp = true := by simp [BitVec.ult, hspPos]
        have hsp1 : (sp - 1#64).toNat = gInit.length := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ sp.toNat; omega)]
          change sp.toNat - 1 = gInit.length; omega
        have hltP : gInit.length * 2 + 1 < elems.length := by omega
        obtain ⟨Rpop, hpPop, _⟩ := deps_write_pair (idx := sp - 1#64) (by omega) (by omega)
          (by framecalc using hmL : (array64 stk elems ⋆ _) mL)
        have hcurAt : elems[(sp - 1#64).toNat * 2]'(by omega) =
            elems.getD (gInit.length * 2) 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          congr 1; omega
        have htdAt : elems[(sp - 1#64).toNat * 2 + 1]'(by omega) =
            elems.getD (gInit.length * 2 + 1) 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltP, Option.getD_some]
          congr 1; omega
        rw [hcurAt, htdAt] at hpPop
        generalize hcurG : elems.getD (gInit.length * 2) 0#64 = cur at hpPop hcurLive
        generalize htdG : elems.getD (gInit.length * 2 + 1) 0#64 = td at hpPop htdOk
        have hCont : ∀ (regsC : List RegionEntry)
            (sVisC : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
            (mC : Mem 64),
            (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
              array64 stk elems ⋆
              region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ Rf) mC →
            _L (cap, stk, sp - 1#64, ()) mC := fun regsC sVisC mC hmC =>
          ih (cap, stk, sp - 1#64, gInit) mC
            (by dsimp only; rw [hwtEq]; cases isPost <;> simp [lkDfsFrameWeight] <;>
                  have := lkExprWeight_pos curE <;> omega)
            ⟨regsC, scap, elems, sVisC, hstkNe, hstkNone, hcapLo, hcapHi, hcapSc, hscapFit,
             helLen, hsp1, by omega, hmatchInit, hmC⟩
        cases isPost with
        | true =>
          simp only [↓reduceIte] at htdOk
          have hSave : True → _ := fun _ => hmL; clear hmL
          sym => fsteps_nogrp; ftactic =>
            have hmL := hSave trivial; clear hSave hpPop
            apply wp_call_of_spec; apply hHins; dsimp only [vals, Arg.val]
            refine lkLeafHmap_insert_step (s := sVis)
              (R := region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
                region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ Rf)
              (by framecalc using hmL) fun okI regs' sVis' m' hm' => ?_
            dsimp only [Prod.fst]
            by_cases hokI : okI = 0#64
            · rw [hokI]
              have hExit := hClean cap stk (sp - 1#64) 0#32 regs' scap elems sVis' m' hstkNe
                hstkNone hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hm')
              sym => fsteps_nogrp; ftactic => exact hExit
            · have hgo := hCont regs' sVis' m' (by framecalc using hm')
              sym => fsteps_nogrp; ftactic => exact hgo
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at htdOk
          obtain ⟨hc0, hcE⟩ := ro_liveExpr_ne0_even hcurLive
          have hSave : True → _ := fun _ => hmL; clear hmL
          sym => fsteps_nogrp; ftactic =>
            have hmL := hSave trivial; clear hSave hpPop
            apply wp_call_of_spec; apply hHget; dsimp only [vals, Arg.val]
            refine lkLeafHmap_get_or_step (s := sVis)
              (R := MultiHeapInv rt regs sVis.live ⋆ region (mraw + 32#64) (mcap - 32) ⋆
                array64 stk elems ⋆
                region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ Rf)
              (by framecalc using hmL) fun seen => ?_
            dsimp only [Prod.fst]
            by_cases hgray : seen = 0xFFFFFFFFFFFFFFFF#64
            · rw [hgray]
              have hExit := hClean cap stk (sp - 1#64) 0#32 regs scap elems sVis mL hstkNe hstkNone
                hcapSc hscapFit helLen (Or.inl rfl) hmL
              clear ih hCont hClean; sym => fsteps_nogrp
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩; dsimp only [Blocks.get] at hJtag
              have hEnterTag : _Jtag () mL := hJtag () mL (deps_tag_wp hRealloc hHins hTag hGet
                hNok hLc hLlc hEnv hRo hlps hcurLive hstkNe hstkNone hcapLo hcapHi hcapSc hscapFit
                helLen hsp1 (by omega) hmatchInit hmL hClean hCont
                (fun st' ml' hlt hInv => ih st' ml' (by dsimp only; rw [hwtEq]; exact hlt) hInv))
              clear hJtag
              by_cases hskip : seen ≠ 0#64 ∧
                  BitVec.ule seen ((td >>> (1 : BitVec 64)) + 1#64) = true
              · rcases hskip with ⟨hs0, hsle⟩
                have hgo := hCont regs sVis mL hmL
                clear ih hClean hEnterTag; sym => fsteps_nogrp; ftactic => exact hgo
              · by_cases h0 : seen = 0#64
                · rw [h0]; clear ih hClean hCont; sym => fsteps_nogrp
                · have hf : BitVec.ule seen ((td >>> (1 : BitVec 64)) + 1#64) = false :=
                    Bool.eq_false_iff.mpr fun ht => hskip ⟨h0, ht⟩
                  clear ih hClean hCont; sym => fsteps_nogrp

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 ro_name_hash_step
#assert_std3 lkScEnvFindLocalRoSpec
#assert_std3 lk_sc_env_find_local_ro_wp
#assert_std3 lkScCinfoNamesOkSingleRoSpec
#assert_std3 lk_sc_cinfo_names_ok_single_ro_wp
#assert_std3 sfSafeEnvInv_set_clean_bit
#assert_std3 lkEnvSetEntryCleanRoSpec
#assert_std3 lk_env_set_entry_clean_ro_wp
#assert_std3 lkScLevelClosedRoSpec
#assert_std3 lk_sc_level_closed_ro_wp
#assert_std3 lkScLevelListClosedRoSpec
#assert_std3 lk_sc_level_list_closed_ro_wp
#assert_std3 DepsStkMatches
#assert_std3 lkScExprDepsCleanNullSpec
#assert_std3 lk_sc_expr_deps_clean_null_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdDeps
