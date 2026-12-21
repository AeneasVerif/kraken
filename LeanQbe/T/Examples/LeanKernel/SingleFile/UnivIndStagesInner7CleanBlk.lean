/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanDeps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpd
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
# Wave-E6 Stage 13 Real-C0 `lk_env_update_clean_induct_block` WP
(`SingleFile/UnivIndStagesInner7CleanBlk`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` `maxHeartbeats`) discharging Stage 13 (`lk_env_update_clean_induct_block`) directly from real
compiled C0 (`0` mocks, `0` `Env.override`) inside `sfCanonΓL1 lkSfRtLiveMod ro`:

1. **`lkScEnvFindLocalLiveRoSpec`** & **`lk_sc_env_find_local_live_ro_wp`**: strengthens MR 98's
   `lk_sc_env_find_local` read-only WP to expose `r = 0#64 ∨ ∃ ciV, LiveCInfoIn st.1 r ciV`.
2. **`lkEnvUpdateCleanInductBlockSafeSpec`** & **`lk_env_update_clean_induct_block_safe_wp`**:
   complete real-C0 WP for `lk_env_update_clean_induct_block(rt, pool, env, names, num_names)`
   handling early exits, `c0_mheap_malloc(16)` `LkCleanBlock` allocation + free, the full
   validation loop across `inductInfo`/`ctorInfo`/`recInfo` (including the 256-step recursor-rules
   `lk_sc_expr_deps_clean` loop), and the second `lk_env_set_entry_clean` commit loop!
3. **`sfCanonΓL1_has_env_update_clean_induct_block_safe`**: direct lift into
   `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanBlk

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsContainers Runtime.HashMap Runtime.ProofsHashMap
open Core.Abstract Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgCommon
open Env.Environment Env.Decl Env.Spec Env.ProofsUpstreamBase Env.ProofsDecl Env.ProofsEnv
open Env.ProofsEnvMut Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open TypeChecker.EngineWpState
open Kernel FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv
open UnivModeVTotalSafeRo
open UnivAddDeclLeafTotalSafeBase UnivAddDeclLeafTotalSafeLvl UnivAddDeclLeafTotalSafeStructBase
open UnivLeafUpdQuotSafeUpdRo UnivLeafUpdQuotSafeUpdDeps UnivLeafUpdQuotSafeUpd
open UnivIndStagesInner7CleanRo UnivIndStagesInner7CleanDeps
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesInner7CleanBlk leaked arch imports: {arch.toList}"

private theorem bv64_and_mask_lt_blk {cap : BitVec 64} (hne : cap ≠ 0#64)
    (_hpow : (cap &&& (cap - 1#64)) = 0#64) (x : BitVec 64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hpos : 0 < cap.toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
  have hle : (x &&& (cap - 1#64)).toNat ≤ (cap - 1#64).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ cap.toNat; omega)]; rfl
  omega

private theorem bv64_mul32_eq_blk (idx : BitVec 64) (_h : idx.toNat < 2 ^ 59) :
    idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat]

private theorem region_split_cleanBlk {p : BitVec 64} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : 16 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ R) m) :
    ∃ v0 v1 : BitVec 64,
      (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ region (p + 16#64) (cap - 16) ⋆ R) m := by
  obtain ⟨vs, hlen, h1⟩ := region_split_array64_lt (n := 2) (by omega) hfit hm
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> simp at hlen
  refine ⟨v0, v1, ?_⟩
  simp only [array64, sep_emp] at h1
  framecalc using h1

private theorem cleanBlk_slack_to_region {p v0 v1 : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hle : 16 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ region (p + 16#64) (cap - 16) ⋆ R) m) :
    (region p cap ⋆ R) m := by
  have h0 : (cell64 p v0 ⋆ (cell64 (p + 8#64) v1 ⋆ (region (p + 16#64) (cap - 16) ⋆ R))) m := by
    framecalc using hm
  have h1 : (region p 8 ⋆ (cell64 (p + 8#64) v1 ⋆ (region (p + 16#64) (cap - 16) ⋆ R))) m :=
    sep_mono (fun _ h => cell64_to_region h) h0
  have h2 : (cell64 (p + 8#64) v1 ⋆ (region p 8 ⋆ region (p + 16#64) (cap - 16) ⋆ R)) m := by
    framecalc using h1
  have h3 : (region (p + 8#64) 8 ⋆ (region p 8 ⋆ region (p + 16#64) (cap - 16) ⋆ R)) m :=
    sep_mono (fun _ h => cell64_to_region h) h2
  have h4 : ((region p 8 ⋆ region (p + 8#64) 8) ⋆ (region (p + 16#64) (cap - 16) ⋆ R)) m := by
    framecalc using h3
  have h16 := region_merge_eq (a := p) (n1 := 8) (n2 := 8) (n := 16) rfl (by omega)
  rw [show p + BitVec.ofNat 64 8 = p + 8#64 from rfl] at h16
  rw [h16] at h4
  have h5 : ((region p 16 ⋆ region (p + 16#64) (cap - 16)) ⋆ R) m := by framecalc using h4
  have hcap := region_merge_eq (a := p) (n1 := 16) (n2 := cap - 16) (n := cap)
    (by omega) (by omega)
  rw [show p + BitVec.ofNat 64 16 = p + 16#64 from rfl] at hcap
  rw [hcap] at h5; exact h5

private theorem array64_elem_cell64_blk {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (hfit : xs.length * 8 < 2 ^ 64)
    (hm : (array64 base xs ⋆ R) m) :
    ∃ R', (cell64 (base + BitVec.ofNat 64 i * 8#64) (xs[i]'hi) ⋆ R') m := by
  have hmul : BitVec.ofNat 64 i * 8#64 = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : i * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]
  rw [hmul]
  rw [array64_focus base xs hi] at hm
  exact ⟨_, by fperm hm⟩

private theorem ro_ctor_ne0_even_blk {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {vs : List (BitVec 64)} {sc : List UInt8}
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag vs sc) :
    p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 := by
  refine ⟨hC.1, ?_⟩
  have hns := hC.2.1; simp only [isTaggedScalar, bne_eq_false_iff_eq] at hns
  exact hns

private theorem ro_ctor_get6_blk {H : LkHeapMap} {mObj m : Mem 64}
    {p v0 v1 v2 v3 v4 v5 v6 : BitVec 64} {tag : Nat} {vs : List (BitVec 64)} {sc : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag
      (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: vs) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v6, ()) m) : lkCtorGetSpec (p, 6#32, ()) m Q X :=
  ro_ctor_get hRo hC hm 6 (by simp) (by decide) hQ

private theorem ro_cinfo_cval_field_blk {H : LkHeapMap} {mObj m : Mem 64}
    {ci vp cvp v : BitVec 64} {tag : Nat} {vs : List (BitVec 64)} {sc : List UInt8}
    {v0 v1 v2 : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hCi : LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [])
    (hV : LkTwoZoneCtor H LkPersistMap.empty vp 0 (cvp :: vs) sc)
    (hCv : LkTwoZoneCtor H LkPersistMap.empty cvp 0 [v0, v1, v2] [])
    (hm : (Eq mObj ⋆ R) m) (idx : Nat) (hidx : idx < 3) (hv : ([v0, v1, v2][idx]'hidx) = v)
    (hQ : Q (v, ()) m) : lkCinfoCValFieldSpec idx (ci, ()) m Q X := by
  have hc1 := ro_ctor_get0 hRo hCi hm (Q := fun (x, ()) _ => x = vp) (X := X) rfl
  have hc2 := ro_ctor_get0 hRo hV hm (Q := fun (x, ()) _ => x = cvp) (X := X) rfl
  have hc3 := ro_ctor_get hRo hCv hm idx hidx (by omega)
    (Q := fun (x, ()) _ => x = v) (X := X) hv
  dsimp only [lkCtorGetSpec] at hc1 hc2 hc3
  obtain ⟨v1, R1, h1, hv1⟩ := hc1
  obtain ⟨v2, R2, h2, hv2⟩ := hc2
  obtain ⟨v3, R3, h3, hv3⟩ := hc3
  dsimp only [lkCinfoCValFieldSpec]
  have ha1 : ci + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = ci + 8#64 := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  have ha2 : vp + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = vp + 8#64 := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  have ha3 : cvp + 8#64 + ((BitVec.ofNat 32 idx).setWidth 64 <<< 3) =
      cvp + BitVec.ofNat 64 (8 + idx * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  rw [ha1, hv1] at h1; rw [ha2, hv2] at h2; rw [ha3, hv3] at h3
  exact ⟨vp, cvp, v, R1, R2, R3, h1, h2, h3, hQ⟩

private theorem ro_rule_list_step_blk {H : LkHeapMap}
    {rs : List LkRecursorRule} {p : BitVec 64}
    (hl : LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rs p) :
    (rs = [] ∧ p = 1#64) ∨
    ∃ (rr tl : BitVec 64) (r0 : LkRecursorRule) (rest : List LkRecursorRule),
      rs = r0 :: rest ∧ p ≠ 0#64 ∧ p ≠ 1#64 ∧ (p &&& 1#64) = 0#64 ∧
      LkTwoZoneCtor H LkPersistMap.empty p 1 [rr, tl] [] ∧
      r0.Realizes H LkPersistMap.empty rr ∧
      LkListRealizes H LkPersistMap.empty
        (LkRecursorRule.Realizes H LkPersistMap.empty) rest tl := by
  cases rs with
  | nil => exact Or.inl ⟨rfl, hl⟩
  | cons r0 rest =>
    rcases hl with ⟨hd, tl, hC, hr0, hrest⟩
    obtain ⟨hp0, hpE⟩ := ro_ctor_ne0_even_blk hC
    have hp1 : p ≠ 1#64 := fun heq => by rw [heq] at hpE; cases hpE
    exact Or.inr ⟨hd, tl, r0, rest, rfl, hp0, hp1, hpE, hC, hr0, hrest⟩

private theorem ro_env_clean_valid_step_blk {st : DecodeSt} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEnv : sfSafeEnvInv st envRaw d) (hm : (d.mem st envRaw ⋆ R) m)
    (hQ : ∀ cv : BitVec 32, (cv = 0#32 ∨ cv = 1#32) → Q (cv, ()) m) :
    lkEnvCleanValidSpec (envRaw, ()) m Q X := by
  dsimp only [lkEnvCleanValidSpec]; rw [ite_eq_right hEnv.1]
  obtain ⟨mE, mR, hu, hd, hEm, _⟩ := sep_iff.mp hm
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hM : (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mR) m := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, rfl⟩
    refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM, ?_⟩
    by_cases h : (d.qi &&& 0x100#32) ≠ 0#32
    · rw [ite_eq_left h]; exact hQ 1#32 (Or.inr rfl)
    · rw [ite_eq_right h]; exact hQ 0#32 (Or.inl rfl)
  · rw [ite_eq_right hes] at hEm
    cases htok' : d.tokEs with
    | none =>
      have htok := (hEnv.2.2 hes).2.2.2.2.2.1; rw [htok'] at htok; cases htok
    | some allocSz =>
      rw [htok'] at hEm
      have hM : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
          lkEnvSlots d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆
          Eq mR) m := by
        have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, rfl⟩; framecalc using t
      refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM, ?_⟩
      rw [ite_eq_right (by decide)]
      refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM, ?_⟩
      by_cases h : (d.qi &&& 0x100#32) ≠ 0#32
      · rw [ite_eq_left h]; exact hQ 1#32 (Or.inr rfl)
      · rw [ite_eq_right h]; exact hQ 0#32 (Or.inl rfl)

public section

/-! ## 1. Live-Return `lk_sc_env_find_local` Read-Only WP -/

/-- Read-only spec for `lk_sc_env_find_local(pool, env, nm)` guaranteeing that any non-null return
pointer realizes a live `LkConstInfo` in `st.1` (`r = 0#64 ∨ ∃ ciV, LiveCInfoIn st.1 r ciV`). -/
@[expose] def lkScEnvFindLocalLiveRoSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, envRaw, nm, ()) m Q _ =>
    ∃ (st : DecodeSt) (d : LkDecodeEnvData) (nmV : LkName) (mObj : Mem 64)
      (R1 R2 : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LkDecodeObjsRo st.1 mObj ∧ LiveNameIn st.1 nm nmV ∧
      (Eq mObj ⋆ R1) m ∧ (d.mem st envRaw ⋆ R2) m ∧
      ∀ r : BitVec 64, (r = 0#64 ∨ ∃ ciV : LkConstInfo, LiveCInfoIn st.1 r ciV) → Q (r, ()) m

/-- Complete read-only WP for real compiled `lk_sc_env_find_local` exposing `LiveCInfoIn` on every
non-null hit. -/
theorem lk_sc_env_find_local_live_ro_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hNeq : Γ.Has "lk_name_eq" lkNameEqRoSpec) :
    ∀ xs m Q X, lkScEnvFindLocalLiveRoSpec xs m Q X →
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
    have hQ0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
    clear hmRo hmEnv; sym => fsteps; ftactic => exact hQ0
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
          ⟨bv64_and_mask_lt_blk hcapNe hpow h0, Nat.zero_le _⟩ (by rw [sep_emp]))
        fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hilt hsle ⊢
      have hQ0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
      by_cases hslt : step.toNat < d.cap.toNat
      · have hult : step.ult d.cap = true := by simp [BitVec.ult, hslt]
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm32 := bv64_mul32_eq_blk idx (by omega)
        have hsp := lkEnvSlots_split d.es d.slots idx.toNat (by omega)
        have hmSlot : ((d.slots[idx.toNat]'(by omega)).atPtr (d.es + idx * 32#64) ⋆
            (lkEnvSlots d.es (d.slots.take idx.toNat) ⋆
             lkEnvSlots (d.es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
               (d.slots.drop (idx.toNat + 1)) ⋆ Rsl)) m := by
          rw [hm32]; rw [hsp] at hms; framecalc using hms
        unfold LkEnvSlot.atPtr at hmSlot
        have hNext : _L ((idx + 1#64) &&& mask, step + 1#64, ()) m :=
          ih ((idx + 1#64) &&& mask, step + 1#64) m (by dsimp only; rw [hs1]; omega)
            ⟨bv64_and_mask_lt_blk hcapNe hpow _, by dsimp only; rw [hs1]; omega⟩ (by rw [sep_emp])
        have hSaveRo : True → _ := fun _ => hmRo; clear hms hmRo
        by_cases hst0 : ((d.slots[idx.toNat]'(by omega)).state &&& 3#64) = 0#64
        · clear ih hNext hSaveRo; sym => fsteps; ftactic => exact hQ0
        · by_cases hst1 : ((d.slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64 ∧
              (d.slots[idx.toNat]'(by omega)).hash = h0
          · rcases hst1 with ⟨hs1eq, hheq⟩
            obtain ⟨snm, sci, hSnm, _, hSci, _⟩ := hsnd _ (List.getElem_mem _) hs1eq
            have hQhit : Q ((d.slots[idx.toNat]'(by omega)).cinfo, ()) m :=
              hQ _ (Or.inr ⟨sci, hSci⟩)
            by_cases hptrEq : (d.slots[idx.toNat]'(by omega)).name = nm
            · clear ih hNext hSaveRo; sym => fsteps; ftactic => exact hQhit
            · clear ih; sym => fsteps; ftactic =>
                have hmRo := hSaveRo trivial; clear hSaveRo
                apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val]
                refine ro_name_eq_step hRo hSnm hnm hmRo fun r hr => ?_
                clear hmRo
                rcases hr with rfl | rfl
                · sym => fsteps
                · sym => fsteps; ftactic => exact hQhit
          · clear ih hSaveRo
            by_cases hs1eq : ((d.slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64
            · have hneH : (d.slots[idx.toNat]'(by omega)).hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩
              sym => fsteps
            · sym => fsteps
      · have hult : step.ult d.cap = false := by simp [BitVec.ult, hslt]
        clear ih hms hmRo; sym => fsteps; ftactic => exact hQ0

/-! ## 2. Master `lk_env_update_clean_induct_block` Total-Safety WP & `sfCanonΓL1` Lift -/

/-- Total-safety spec for real compiled `lk_env_update_clean_induct_block(rt, pool, env, names,
num_names)` supporting both empty/null early exit and non-empty live `LkName` arrays of length
`num_names`, preserving `lkDecodeModel.inv`, `sfSafeEnvInv`, `d'.bag = d.bag`, the names array,
and arbitrary disjoint frame `F`. -/
@[expose] def lkEnvUpdateCleanInductBlockSafeSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, namesPtr, numNames, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (d : LkDecodeEnvData) (nms : List (BitVec 64))
      (F : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧
      (namesPtr ≠ 0#64 → numNames ≠ 0#64 →
        nms.length = numNames.toNat ∧ nms.length * 8 < 2 ^ 64 ∧
        (∀ p ∈ nms, ∃ nmV : LkName, LiveNameIn st.1 p nmV)) ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag rest) ⋆ d.mem st envRaw ⋆
        (if namesPtr ≠ 0#64 ∧ numNames ≠ 0#64 then array64 namesPtr nms else emp) ⋆ F) m ∧
      ∀ (rc : BitVec 32) (d' : LkDecodeEnvData) (m' : Mem 64),
        (rc = 0#32 ∨ rc = 1#32) → d'.bag = d.bag → sfSafeEnvInv st envRaw d' →
        (lkDecodeModel.inv rt st (bagAdd d'.bag rest) ⋆ d'.mem st envRaw ⋆
          (if namesPtr ≠ 0#64 ∧ numNames ≠ 0#64 then array64 namesPtr nms else emp) ⋆ F) m' →
        Q (rc, ()) m'

/-- Monotonicity of `lkEnvUpdateCleanInductBlockSafeSpec`. -/
theorem lkEnvUpdateCleanInductBlockSafeSpec_mono :
    SpecMono lkEnvUpdateCleanInductBlockSafeSpec := by
  rintro ⟨rt, pool, envRaw, namesPtr, numNames, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨st, rest, d, nms, F, hE, hN, hm, hQ⟩ hi
  exact ⟨st, rest, d, nms, F, hE, hN, hm,
    fun rc d' m' hrc hb hE' hm' => hi _ _ (hQ rc d' m' hrc hb hE' hm')⟩

private c0_subexpr inductBlkAfter from lk_env_update_clean_induct_block_body at
  [after_call "c0_mheap_malloc", to_jnz, jnzF, to_group, body 0]

private c0_subexpr inductBlkChk from lk_env_update_clean_induct_block_body at
  [after_call "c0_mheap_malloc", to_jnz, jnzF, to_group, entry, to_group, body 0,
   after_call "lk_obj_tag", to_group, body 0]

private theorem induct_blk_after_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt}
    {d : LkDecodeEnvData} {mObj : Mem 64} {rt pool envRaw namesPtr numNames braw : BitVec 64}
    {ok : BitVec 32} {bcap : Nat} {nms : List (BitVec 64)} {wlive : AllocMap}
    {regsA : List RegionEntry} {Rmeta : Mem 64 → Prop} {mA : Mem 64}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hSet : Γ.Has "lk_env_set_entry_clean" lkEnvSetEntryCleanRoSpec)
    (hEnv : sfSafeEnvInv st envRaw d) (hRo : LkDecodeObjsRo st.1 mObj)
    (hLen : nms.length = numNames.toNat) (hFit : nms.length * 8 < 2 ^ 64)
    (hLiveNms : ∀ p ∈ nms, ∃ nmV : LkName, LiveNameIn st.1 p nmV)
    (hbNe : braw ≠ 0#64) (hbLe : 16 ≤ bcap) (hbFit : bcap ≤ 2 ^ 64)
    (hbNone : wlive braw = none) (hok : ok = 0#32 ∨ ok = 1#32)
    (hmA : (MultiHeapInv rt regsA (AllocMap.insert wlive braw bcap) ⋆ Eq mObj ⋆ d.mem st envRaw ⋆
      (cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
       region (braw + 16#64) (bcap - 16) ⋆ array64 namesPtr nms ⋆ Rmeta)) mA)
    (hRetAny : ∀ (rc : BitVec 32) (regs' : List RegionEntry) (d' : LkDecodeEnvData) (m' : Mem 64),
      (rc = 0#32 ∨ rc = 1#32) → d'.bag = d.bag → sfSafeEnvInv st envRaw d' →
      (MultiHeapInv rt regs' wlive ⋆ Eq mObj ⋆ d'.mem st envRaw ⋆
        array64 namesPtr nms ⋆ Rmeta) m' → Q (rc, ()) m') :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (inductBlkAfter rt pool envRaw namesPtr numNames braw ok) mA := by
  let live1 := AllocMap.insert wlive braw bcap
  let RblkMem : Mem 64 → Prop :=
    cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
    region (braw + 16#64) (bcap - 16) ⋆ array64 namesPtr nms ⋆ Rmeta
  dsimp only [inductBlkAfter]
  rintro ⟨_Jfree, ⟨⟩⟩ ⟨hJfree, _⟩; dsimp only [Blocks.get] at hJfree
  have hFreeDone : ∀ (d' : LkDecodeEnvData) (mF : Mem 64),
      d'.bag = d.bag → sfSafeEnvInv st envRaw d' →
      (MultiHeapInv rt regsA live1 ⋆ Eq mObj ⋆ d'.mem st envRaw ⋆ RblkMem) mF →
      _Jfree () mF := fun d' mF hbag hE' hmF => by
    apply hJfree
    have hMrg := cleanBlk_slack_to_region hbLe hbFit (by
      dsimp only [RblkMem] at hmF; framecalc using hmF :
      (cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
        region (braw + 16#64) (bcap - 16) ⋆ (MultiHeapInv rt regsA live1 ⋆ Eq mObj ⋆
          d'.mem st envRaw ⋆ array64 namesPtr nms ⋆ Rmeta)) mF)
    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
    refine ⟨regsA, live1, Eq mObj ⋆ d'.mem st envRaw ⋆ array64 namesPtr nms ⋆ Rmeta, ?_⟩
    rw [ite_eq_right hbNe]
    refine ⟨bcap, AllocMap.insert_self wlive braw bcap, by framecalc using hMrg,
      fun regsF mOut _ hmOut => ?_⟩
    rw [allocMap_erase_insert_self_of_none hbNone] at hmOut
    sym => fsteps; ftactic =>
      exact hRetAny ok regsF d' mOut hok hbag hE' (by framecalc using hmOut)
  clear hJfree
  rcases hok with rfl | rfl
  · sym => fsteps; ftactic => exact hFreeDone d mA rfl hEnv hmA
  · sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun j => (j, ())) (fun j => numNames.toNat - j.toNat)
        (fun j => j.toNat ≤ numNames.toNat)
        (fun _ mJ => ∃ dJ : LkDecodeEnvData, dJ.bag = d.bag ∧ sfSafeEnvInv st envRaw dJ ∧
          (MultiHeapInv rt regsA live1 ⋆ Eq mObj ⋆ dJ.mem st envRaw ⋆ RblkMem) mJ)
        emp
        (fun _L hL => hL 0#64 mA (Nat.zero_le _) (by rw [sep_emp]; exact ⟨d, rfl, hEnv, hmA⟩))
        fun _L j mJ hjle hmJ ih => ?_
      rw [sep_emp] at hmJ; rcases hmJ with ⟨dJ, hbagJ, hEnvJ, hmJ⟩
      dsimp only [Blocks.get] at hjle ⊢
      by_cases hjlt : j.toNat < numNames.toNat
      · have hult : j.ult numNames = true := by simp [BitVec.ult, hjlt]
        have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hjBv : BitVec.ofNat 64 j.toNat = j := by apply BitVec.eq_of_toNat_eq; simp
        have hjLtN : j.toNat < nms.length := by omega
        obtain ⟨Rcell, hCell⟩ := array64_elem_cell64_blk (m := mJ) hjLtN hFit
          (R := MultiHeapInv rt regsA live1 ⋆ Eq mObj ⋆ dJ.mem st envRaw ⋆
            cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
            region (braw + 16#64) (bcap - 16) ⋆ Rmeta)
          (by dsimp only [RblkMem] at hmJ; framecalc using hmJ)
        rw [hjBv] at hCell
        obtain ⟨nmV, hnmLive⟩ := hLiveNms (nms[j.toNat]'hjLtN) (List.getElem_mem hjLtN)
        have hSaveJ : True → _ := fun _ => hmJ; clear hmJ
        sym => fsteps; ftactic =>
          have hmJ := hSaveJ trivial; clear hSaveJ hCell
          apply wp_call_of_spec; apply hSet
          dsimp only [vals, Arg.val, lkEnvSetEntryCleanRoSpec]
          refine ⟨st, dJ, nmV, mObj, _, MultiHeapInv rt regsA live1 ⋆ Eq mObj ⋆ RblkMem,
            hEnvJ, hRo, hnmLive, by framecalc using hmJ, by framecalc using hmJ,
            fun _ dJ' mJ' hbag' hEnv' hmJ' => ?_⟩
          have hNext := ih (j + 1#64) mJ' (by rw [hj1]; omega) (by rw [hj1]; omega)
            (by rw [sep_emp]; exact ⟨dJ', hbag'.trans hbagJ, hEnv', by framecalc using hmJ'⟩)
          clear ih; sym => fsteps
      · have hult : j.ult numNames = false := by simp [BitVec.ult, hjlt]
        clear ih; sym => fsteps; ftactic => exact hFreeDone dJ mJ hbagJ hEnvJ hmJ

private theorem induct_blk_chk_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt}
    {d : LkDecodeEnvData} {mObj : Mem 64}
    {rt pool envRaw braw i nm ci : BitVec 64}
    {tag : BitVec 32} {nmV : LkName} {ciV : LkConstInfo} {lpsV : List LkName} {tyV : LkExpr}
    {vp cvp lpsp typ : BitVec 64} {vs : List (BitVec 64)} {sc : List UInt8} {cnp : BitVec 64}
    {live1 : AllocMap} {regsL : List RegionEntry} {RblkMem : Mem 64 → Prop} {mL : Mem 64}
    {_Jafter : Cont [i32, i64]} {_L : Cont [i32, i64]}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hClp : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1))
    (hCty : Γ.Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2))
    (hSafe : Γ.Has "lk_sc_cinfo_is_safe_decl" lkScCinfoIsSafeDeclRoSpec)
    (hNok : Γ.Has "lk_sc_cinfo_names_ok" lkScCinfoNamesOkAllRoSpec)
    (hDeps : Γ.Has "lk_sc_expr_deps_clean" lkScExprDepsCleanBlkSpec)
    (hEnv : sfSafeEnvInv st envRaw d) (hRo : LkDecodeObjsRo st.1 mObj)
    (hBlkRo : ∀ (F' : Mem 64 → Prop) (mx : Mem 64), (RblkMem ⋆ F') mx → LkCleanBlockRo st.1 braw mx)
    (hnmLive : LiveNameIn st.1 nm nmV) (hciLive : LiveCInfoIn st.1 ci ciV)
    (hCi : LkTwoZoneCtor st.1 LkPersistMap.empty ci tag.toNat [vp] [])
    (hV : LkTwoZoneCtor st.1 LkPersistMap.empty vp 0 (cvp :: vs) sc)
    (hCv : LkTwoZoneCtor st.1 LkPersistMap.empty cvp 0 [cnp, lpsp, typ] [])
    (hlpsp : LkListRealizes st.1 LkPersistMap.empty
      (LkName.Realizes st.1 LkPersistMap.empty) lpsV lpsp)
    (htyp : LiveExprIn st.1 typ tyV)
    (hRec : tag = 7#32 → ∃ (v1 v2 v3 v4 v5 rp : BitVec 64) (vs' : List (BitVec 64))
      (rulesV : List LkRecursorRule), vs = v1 :: v2 :: v3 :: v4 :: v5 :: rp :: vs' ∧
      LkListRealizes st.1 LkPersistMap.empty
        (LkRecursorRule.Realizes st.1 LkPersistMap.empty) rulesV rp)
    (hmL : (MultiHeapInv rt regsL live1 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ RblkMem) mL)
    (hFail : ∀ (regs' : List RegionEntry) (m' : Mem 64),
      (MultiHeapInv rt regs' live1 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ RblkMem) m' →
      _Jafter (0#32, i, ()) m')
    (hStep : ∀ (ok' : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
      (ok' = 0#32 ∨ ok' = 1#32) →
      (MultiHeapInv rt regs' live1 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ RblkMem) m' →
      _L (ok', i + 1#64, ()) m') :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (inductBlkChk rt pool envRaw braw (_Jafter, ()) (_L, ()) 1#32 i nm ci tag) mL := by
  dsimp only [inductBlkChk]
  apply wp_call_of_spec; apply hSafe; dsimp only [vals, Arg.val, lkScCinfoIsSafeDeclRoSpec]
  refine ⟨st.1, mObj, nmV, ciV, _, hRo, hnmLive, hciLive, by framecalc using hmL, fun rS hrS => ?_⟩
  rcases hrS with rfl | rfl
  · sym => fsteps; ftactic => exact hFail regsL mL hmL
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hNok; dsimp only [vals, Arg.val, lkScCinfoNamesOkAllRoSpec]
      refine ⟨st, d, nmV, ciV, mObj, _, _, hEnv, hRo, hBlkRo _ _ (by framecalc using hmL),
        hnmLive, hciLive, by framecalc using hmL, by framecalc using hmL, fun rN => ?_⟩
      by_cases hrN : rN = 0#32
      · rw [hrN]; sym => fsteps; ftactic => exact hFail regsL mL hmL
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hClp; dsimp only [vals, Arg.val]
          refine ro_cinfo_cval_field_blk hRo hCi hV hCv
            (by framecalc using hmL) 1 (by decide) rfl ?_
          apply wp_call_of_spec; apply hCty; dsimp only [vals, Arg.val]
          refine ro_cinfo_cval_field_blk hRo hCi hV hCv
            (by framecalc using hmL) 2 (by decide) rfl ?_
          apply wp_call_of_spec; apply hDeps; dsimp only [vals, Arg.val, lkScExprDepsCleanBlkSpec]
          refine ⟨st, d, mObj, regsL, live1, tyV, lpsV, RblkMem, hEnv, hRo, htyp, hlpsp, hBlkRo,
            hmL, fun rD regsD mD hrD hmD => ?_⟩
          rcases hrD with rfl | rfl
          · sym => fsteps; ftactic => exact hFail regsD mD hmD
          · sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jend, ⟨⟩⟩ ⟨hJend, _⟩; dsimp only [Blocks.get] at hJend
              have hEnd : ∀ (okE : BitVec 32) (regsE : List RegionEntry) (mE : Mem 64),
                  (okE = 0#32 ∨ okE = 1#32) →
                  (MultiHeapInv rt regsE live1 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ RblkMem) mE →
                  _Jend (okE, ()) mE := fun okE regsE mE hokE hmE => by
                apply hJend; sym => fsteps; ftactic => exact hStep okE regsE mE hokE hmE
              clear hJend
              by_cases htag7 : tag = 7#32
              · obtain ⟨v1, v2, v3, v4, v5, rp, vs', rulesV, hvsEq, hrules⟩ := hRec htag7
                subst htag7; subst hvsEq
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine ro_ctor_get0 hRo hCi (by framecalc using hmD) ?_
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine ro_ctor_get6_blk hRo hV (by framecalc using hmD) ?_
                  sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_Jrec, ⟨⟩⟩ ⟨hJrec, _⟩; dsimp only [Blocks.get] at hJrec
                    have hRecDone : ∀ (okR : BitVec 32) (rsR : BitVec 64) (stR : BitVec 32)
                        (regsR : List RegionEntry) (mR : Mem 64), (okR = 0#32 ∨ okR = 1#32) →
                        (MultiHeapInv rt regsR live1 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ RblkMem) mR →
                        _Jrec (okR, rsR, stR, ()) mR := fun okR rsR stR regsR mR hokR hmR => by
                      apply hJrec; dsimp only
                      by_cases hrs1 : rsR = 1#64
                      · rw [hrs1]; sym => fsteps; ftactic => exact hEnd okR regsR mR hokR hmR
                      · sym => fsteps; ftactic => exact hEnd 0#32 regsR mR (Or.inl rfl) hmR
                    clear hJrec
                    refine wp_while_record (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
                      (fun s => (s.1, s.2, ())) (fun s => 256 - s.2.toNat)
                      (fun s => s.2.toNat ≤ 256 ∧ ∃ rem : List LkRecursorRule,
                        LkListRealizes st.1 LkPersistMap.empty
                          (LkRecursorRule.Realizes st.1 LkPersistMap.empty) rem s.1)
                      (fun _ mR => ∃ regsR : List RegionEntry,
                        (MultiHeapInv rt regsR live1 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ RblkMem) mR)
                      emp
                      (fun _Lr hLr => hLr (rp, 0#32) mD ⟨Nat.zero_le _, rulesV, hrules⟩
                        (by rw [sep_emp]; exact ⟨regsD, hmD⟩))
                      fun _Lr ⟨cur, steps⟩ mR ⟨hsle, rem, hrem⟩ hmR ihR => ?_
                    rw [sep_emp] at hmR; rcases hmR with ⟨regsR, hmR⟩
                    dsimp only [Blocks.get] at hsle ⊢
                    by_cases hlt : steps.toNat < 256
                    · have hult : steps.ult 256#32 = true := by simp [BitVec.ult, hlt]
                      have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      rcases ro_rule_list_step_blk hrem with ⟨rfl, rfl⟩ |
                        ⟨rr, tl, ⟨_, _, rhsV⟩, restR, rfl, hne0, hne1, hev, hC,
                          ⟨_, _, rhsp, hRrC, _, _, hrhs⟩, hrest⟩
                      · clear ihR; sym => fsteps; ftactic =>
                          exact hRecDone 1#32 1#64 steps regsR mR (Or.inr rfl) hmR
                      · obtain ⟨hrr0, hrrE⟩ := ro_ctor_ne0_even_blk hRrC
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine ro_ctor_tag hRo hC (by framecalc using hmR) ?_
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                            refine ro_ctor_get0 hRo hC (by framecalc using hmR) ?_
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                              refine ro_ctor_get2 hRo hRrC (by framecalc using hmR) ?_
                              apply wp_call_of_spec; apply hDeps
                              dsimp only [vals, Arg.val, lkScExprDepsCleanBlkSpec]
                              refine ⟨st, d, mObj, regsR, live1, rhsV, lpsV, RblkMem,
                                hEnv, hRo, hrhs, hlpsp, hBlkRo, hmR,
                                fun r2 regs2 m2 hr2 hm2 => ?_⟩
                              rcases hr2 with rfl | rfl
                              · clear ihR; sym => fsteps; ftactic =>
                                  exact hRecDone 0#32 cur steps regs2 m2 (Or.inl rfl) hm2
                              · sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                  refine ro_ctor_get1 hRo hC (by framecalc using hm2) ?_
                                  have hNxtR := ihR (tl, steps + 1#32) m2
                                    (by dsimp only; rw [hs1]; omega)
                                    ⟨by dsimp only; rw [hs1]; omega, restR, hrest⟩
                                    (by rw [sep_emp]; exact ⟨regs2, hm2⟩)
                                  clear ihR; sym => fsteps
                    · have hult : steps.ult 256#32 = false := by simp [BitVec.ult, hlt]
                      clear ihR; sym => fsteps; ftactic =>
                        exact hRecDone 1#32 cur steps regsR mR (Or.inr rfl) hmR
              · sym => fsteps; ftactic => exact hEnd 1#32 regsD mD (Or.inr rfl) hmD

/-- Complete real-C0 total-safety WP for `lk_env_update_clean_induct_block`. -/
theorem lk_env_update_clean_induct_block_safe_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hCv : Γ.Has "lk_env_clean_valid" lkEnvCleanValidSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hClp : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1))
    (hCty : Γ.Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2))
    (hFind : Γ.Has "lk_sc_env_find_local" lkScEnvFindLocalLiveRoSpec)
    (hSafe : Γ.Has "lk_sc_cinfo_is_safe_decl" lkScCinfoIsSafeDeclRoSpec)
    (hNok : Γ.Has "lk_sc_cinfo_names_ok" lkScCinfoNamesOkAllRoSpec)
    (hDeps : Γ.Has "lk_sc_expr_deps_clean" lkScExprDepsCleanBlkSpec)
    (hSet : Γ.Has "lk_env_set_entry_clean" lkEnvSetEntryCleanRoSpec) :
    ∀ xs m Q, lkEnvUpdateCleanInductBlockSafeSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_env_update_clean_induct_block.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_env_update_clean_induct_block]
  rintro ⟨rt, pool, envRaw, namesPtr, numNames, ⟨⟩⟩ m Q
    ⟨st, rest, d, nms, F, hEnv, hNms, hm0, hQ⟩
  unfold Func.wp lk_env_update_clean_induct_block_body
  let A : Mem 64 → Prop :=
    if namesPtr ≠ 0#64 ∧ numNames ≠ 0#64 then array64 namesPtr nms else emp
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ :=
    lkDecodeInv_split_mObj (rt := rt) (st := st) (roots := bagAdd d.bag rest)
      (F := d.mem st envRaw ⋆ A ⋆ F) (m := m) (by dsimp only [A]; framecalc using hm0)
  let Rmeta : Mem 64 → Prop := lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ F
  have hmUnp : (MultiHeapInv rt w.regs w.live ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ A ⋆ Rmeta) m := by
    dsimp only [Rmeta]; framecalc using hmSp
  have hRetAny : ∀ (rc : BitVec 32) (regs' : List RegionEntry) (d' : LkDecodeEnvData) (m' : Mem 64),
      (rc = 0#32 ∨ rc = 1#32) → d'.bag = d.bag → sfSafeEnvInv st envRaw d' →
      (MultiHeapInv rt regs' w.live ⋆ Eq mObj ⋆ d'.mem st envRaw ⋆ A ⋆ Rmeta) m' →
      Q (rc, ()) m' := fun rc regs' d' m' hrc hbag hE' hm' => by
    have h2 := hRepack regs' (d'.mem st envRaw ⋆ A ⋆ F) m'
      (by dsimp only [Rmeta] at hm'; framecalc using hm')
    rw [← hbag] at h2
    exact hQ rc d' m' hrc hbag hE' (by dsimp only [A] at h2; framecalc using h2)
  have hmEnv0 : (d.mem st envRaw ⋆ (MultiHeapInv rt w.regs w.live ⋆ Eq mObj ⋆ A ⋆ Rmeta)) m := by
    framecalc using hmUnp
  apply wp_call_of_spec; apply hCv; dsimp only [vals, Arg.val]
  refine ro_env_clean_valid_step_blk hEnv hmEnv0 fun cv hcv => ?_
  rcases hcv with rfl | rfl
  · sym => fsteps; ftactic => exact hRetAny 0#32 w.regs d m (Or.inl rfl) rfl hEnv hmUnp
  by_cases hbad : rt = 0#64 ∨ namesPtr = 0#64 ∨ numNames = 0#64
  · rcases hbad with rfl | rfl | rfl
    · sym => fsteps; ftactic => exact hRetAny 0#32 w.regs d m (Or.inl rfl) rfl hEnv hmUnp
    · by_cases hrt0 : rt = 0#64
      · rw [hrt0]; sym => fsteps; ftactic =>
          exact hRetAny 0#32 w.regs d m (Or.inl rfl) rfl hEnv hmUnp
      · sym => fsteps; ftactic => exact hRetAny 0#32 w.regs d m (Or.inl rfl) rfl hEnv hmUnp
    · by_cases hrt0 : rt = 0#64
      · rw [hrt0]; sym => fsteps; ftactic =>
          exact hRetAny 0#32 w.regs d m (Or.inl rfl) rfl hEnv hmUnp
      · by_cases hnp0 : namesPtr = 0#64
        · rw [hnp0]; sym => fsteps; ftactic =>
            exact hRetAny 0#32 w.regs d m (Or.inl rfl) rfl hEnv hmUnp
        · sym => fsteps; ftactic => exact hRetAny 0#32 w.regs d m (Or.inl rfl) rfl hEnv hmUnp
  have hrtNe : rt ≠ 0#64 := fun h => hbad (Or.inl h)
  have hnpNe : namesPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
  have hnnNe : numNames ≠ 0#64 := fun h => hbad (Or.inr (Or.inr h))
  obtain ⟨hLen, hFit, hLiveNms⟩ := hNms hnpNe hnnNe
  have hAeq : A = array64 namesPtr nms := by
    dsimp only [A]; rw [ite_eq_left ⟨hnpNe, hnnNe⟩]
  rw [hAeq] at hmUnp hRetAny
  sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
      refine ⟨w.regs, w.live, Eq mObj ⋆ d.mem st envRaw ⋆ array64 namesPtr nms ⋆ Rmeta,
        by framecalc using hmUnp, fun braw m1 hres => ?_⟩
      rcases hres with ⟨rfl, _, hm1⟩ |
        ⟨regs1, bcap, _, hbNe, _, hbLe, _, _, _, hbLt, hbNone, hm1⟩
      · sym => fsteps; ftactic =>
          exact hRetAny 0#32 w.regs d m1 (Or.inl rfl) rfl hEnv (by framecalc using hm1)
      change 16 ≤ bcap at hbLe; have hbFit : bcap ≤ 2 ^ 64 := by omega
      obtain ⟨v0, v1, hmSpB⟩ := region_split_cleanBlk (p := braw) (m := m1) hbLe hbFit
        (R := MultiHeapInv rt regs1 (AllocMap.insert w.live braw bcap) ⋆
          Eq mObj ⋆ d.mem st envRaw ⋆ array64 namesPtr nms ⋆ Rmeta) (by framecalc using hm1)
      let live1 := AllocMap.insert w.live braw bcap
      let RblkMem : Mem 64 → Prop :=
        cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
        region (braw + 16#64) (bcap - 16) ⋆ array64 namesPtr nms ⋆ Rmeta
      have hBlkRo : ∀ (F' : Mem 64 → Prop) (mx : Mem 64),
          (RblkMem ⋆ F') mx → LkCleanBlockRo st.1 braw mx := fun F' mx hmx => by
        refine Or.inr ⟨namesPtr, nms,
          region (braw + 16#64) (bcap - 16) ⋆ array64 namesPtr nms ⋆ Rmeta ⋆ F',
          cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
            region (braw + 16#64) (bcap - 16) ⋆ Rmeta ⋆ F',
          hbNe, hFit, ?_, by dsimp only [RblkMem] at hmx; framecalc using hmx, hLiveNms⟩
        have hNumEq : BitVec.ofNat 64 nms.length = numNames := by
          apply BitVec.eq_of_toNat_eq; simp [hLen]
        rw [hNumEq]; dsimp only [RblkMem] at hmx; framecalc using hmx
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jafter, ⟨⟩⟩ ⟨hJafter, _⟩; dsimp only [Blocks.get] at hJafter
        have hAfter : ∀ (ok : BitVec 32) (iA : BitVec 64) (regsA : List RegionEntry) (mA : Mem 64),
            (ok = 0#32 ∨ ok = 1#32) →
            (MultiHeapInv rt regsA live1 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ RblkMem) mA →
            _Jafter (ok, iA, ()) mA := fun ok iA regsA mA hok hmA =>
          hJafter (ok, iA, ()) mA (induct_blk_after_wp hFree hSet hEnv hRo hLen hFit hLiveNms
            hbNe hbLe hbFit hbNone hok hmA hRetAny)
        clear hJafter
        refine wp_while_record (ts := [i32, i64]) (α := BitVec 32 × BitVec 64)
          (fun s => (s.1, s.2, ()))
          (fun s => numNames.toNat - s.2.toNat + if s.1 = 0#32 then 0 else 1)
          (fun s => (s.1 = 0#32 ∨ s.1 = 1#32) ∧ s.2.toNat ≤ numNames.toNat)
          (fun _ mL => ∃ regsL : List RegionEntry,
            (MultiHeapInv rt regsL live1 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ RblkMem) mL)
          emp
          (fun _L hL => hL (1#32, 0#64) _ ⟨Or.inr rfl, Nat.zero_le _⟩
            (by rw [sep_emp]; exact ⟨regs1, by dsimp only [RblkMem]; framecalc⟩))
          fun _L ⟨ok, i⟩ mL ⟨hok, hile⟩ hmL ih => ?_
        rw [sep_emp] at hmL; rcases hmL with ⟨regsL, hmL⟩
        dsimp only [Blocks.get] at hok hile ⊢
        by_cases hcond : i.toNat < numNames.toNat ∧ ok ≠ 0#32
        · rcases hcond with ⟨hilt, hokNe⟩
          have hok1 : ok = 1#32 := by rcases hok with rfl | rfl; exact absurd rfl hokNe; rfl
          subst hok1
          have hult : i.ult numNames = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hiBv : BitVec.ofNat 64 i.toNat = i := by apply BitVec.eq_of_toNat_eq; simp
          have hiLtN : i.toNat < nms.length := by omega
          have hStep : ∀ (ok' : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
              (ok' = 0#32 ∨ ok' = 1#32) →
              (MultiHeapInv rt regs' live1 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ RblkMem) m' →
              _L (ok', i + 1#64, ()) m' := fun ok' regs' m' hok' hm' =>
            ih (ok', i + 1#64) m' (by dsimp only; rw [hi1]; split <;> omega)
              ⟨hok', by dsimp only; rw [hi1]; omega⟩ (by rw [sep_emp]; exact ⟨regs', hm'⟩)
          have hFail : ∀ (regs' : List RegionEntry) (m' : Mem 64),
              (MultiHeapInv rt regs' live1 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ RblkMem) m' →
              _Jafter (0#32, i, ()) m' := fun regs' m' hm' =>
            hAfter 0#32 i regs' m' (Or.inl rfl) hm'
          clear ih
          obtain ⟨Rcell, hCell⟩ := array64_elem_cell64_blk (m := mL) hiLtN hFit
            (R := MultiHeapInv rt regsL live1 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆
              cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
              region (braw + 16#64) (bcap - 16) ⋆ Rmeta)
            (by dsimp only [RblkMem] at hmL; framecalc using hmL)
          rw [hiBv] at hCell
          obtain ⟨nmV, hnmLive⟩ := hLiveNms (nms[i.toNat]'hiLtN) (List.getElem_mem hiLtN)
          have hSaveL : True → _ := fun _ => hmL; clear hmL
          sym => fsteps_nogrp; ftactic =>
            have hmL := hSaveL trivial; clear hSaveL hCell
            apply wp_call_of_spec; apply hFind
            dsimp only [vals, Arg.val, lkScEnvFindLocalLiveRoSpec]
            refine ⟨st, d, nmV, mObj, _, _, hEnv, hRo, hnmLive,
              by framecalc using hmL, by framecalc using hmL, fun ci hciRes => ?_⟩
            rcases hciRes with rfl | ⟨ciV, hciLive⟩
            · sym => fsteps; ftactic => exact hFail regsL mL hmL
            obtain ⟨hci0, hciE⟩ := ro_liveCInfo_ne0_even hciLive
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
              cases ciV with
              | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ =>
                rcases hciLive with ⟨vp, hCi, _⟩
                refine ro_ctor_tag hRo hCi (by framecalc using hmL) ?_
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Jchk, ⟨⟩⟩ ⟨_, _⟩
                  sym => fsteps; ftactic => exact hFail regsL mL hmL
              | inductInfo iv =>
                have hciKeep : LiveCInfoIn st.1 ci (.inductInfo iv) := hciLive
                rcases iv with ⟨⟨_, lpsV, tyV⟩, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
                rcases hciLive with ⟨vp, hCi, _, cvp, _, _, _, _, _, hV,
                  ⟨cnp, lpsp, typ, hCv, _, hlpsp, htyp⟩, _, _, _, _, _⟩
                refine ro_ctor_tag hRo hCi (by framecalc using hmL) ?_
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Jchk, ⟨⟩⟩ ⟨hJchk, _⟩; dsimp only [Blocks.get] at hJchk
                  have hChk : _Jchk () mL := hJchk () mL (induct_blk_chk_wp (tag := 5#32)
                    hTag hGet hClp hCty hSafe hNok hDeps hEnv hRo hBlkRo hnmLive hciKeep hCi hV
                    hCv hlpsp htyp (fun h => by cases h) hmL hFail hStep)
                  clear hJchk; sym => fsteps
              | ctorInfo cv =>
                have hciKeep : LiveCInfoIn st.1 ci (.ctorInfo cv) := hciLive
                rcases cv with ⟨⟨_, lpsV, tyV⟩, _, _, _, _, _⟩
                rcases hciLive with ⟨vp, hCi, cvp, _, _, _, _, hV,
                  ⟨cnp, lpsp, typ, hCv, _, hlpsp, htyp⟩, _, _, _, _⟩
                refine ro_ctor_tag hRo hCi (by framecalc using hmL) ?_
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Jchk, ⟨⟩⟩ ⟨hJchk, _⟩; dsimp only [Blocks.get] at hJchk
                  have hChk : _Jchk () mL := hJchk () mL (induct_blk_chk_wp (tag := 6#32)
                    hTag hGet hClp hCty hSafe hNok hDeps hEnv hRo hBlkRo hnmLive hciKeep hCi hV
                    hCv hlpsp htyp (fun h => by cases h) hmL hFail hStep)
                  clear hJchk; sym => fsteps
              | recInfo rv =>
                have hciKeep : LiveCInfoIn st.1 ci (.recInfo rv) := hciLive
                rcases rv with ⟨⟨_, lpsV, tyV⟩, _, _, _, _, _, rulesV, _, _⟩
                rcases hciLive with ⟨vp, hCi, cvp, a1, a2, a3, a4, a5, rp, hV,
                  ⟨cnp, lpsp, typ, hCv, _, hlpsp, htyp⟩, _, _, _, _, _, hrules⟩
                refine ro_ctor_tag hRo hCi (by framecalc using hmL) ?_
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Jchk, ⟨⟩⟩ ⟨hJchk, _⟩; dsimp only [Blocks.get] at hJchk
                  have hChk : _Jchk () mL := hJchk () mL (induct_blk_chk_wp (tag := 7#32)
                    hTag hGet hClp hCty hSafe hNok hDeps hEnv hRo hBlkRo hnmLive hciKeep hCi hV
                    hCv hlpsp htyp (fun _ => ⟨a1, a2, a3, a4, a5, rp, [], rulesV, rfl, hrules⟩)
                    hmL hFail hStep)
                  clear hJchk; sym => fsteps
        · clear ih
          by_cases hilt : i.toNat < numNames.toNat
          · have hult : i.ult numNames = true := by simp [BitVec.ult, hilt]
            have hok0 : ok = 0#32 := by
              rcases hok with rfl | rfl
              · rfl
              · exact absurd ⟨hilt, by decide⟩ hcond
            rw [hok0]; sym => fsteps; ftactic => exact hAfter 0#32 i regsL mL (Or.inl rfl) hmL
          · have hult : i.ult numNames = false := by simp [BitVec.ult, hilt]
            sym => fsteps; ftactic => exact hAfter ok i regsL mL hok hmL

private abbrev blkCoreCallees : List Fn :=
  [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
   lk_name_hash, lk_name_eq, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]

private abbrev blkDeclCallees : List Fn :=
  [lk_cinfo_name, lk_cinfo_lparams, lk_cinfo_type]

private abbrev blkFlagsCallees : List Fn :=
  [lk_env_clean_valid, lk_env_is_entry_clean, lk_env_set_entry_clean]

private theorem blkCore_sub_lt : List.Sublist blkCoreCallees lkCoreFullMod.fns := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      (["c0_mheap_malloc", "c0_mheap_free", "c0_mheap_realloc"] : List Sym).contains f.name) rfl
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hH : List.Sublist [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      lkHashMap_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      (["lk_hmap_init", "lk_hmap_destroy", "lk_hmap_get_or",
        "lk_hmap_insert"] : List Sym).contains f.name) rfl
  have h := lkCore_sub_of_parts hM hO hN (List.nil_sublist _) (List.nil_sublist _) hH
    (List.nil_sublist _)
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

private theorem blkDecl_sub_lt : List.Sublist blkDeclCallees lkDecl_fns :=
  list_sublist_of_filter_eq_lt (fun f =>
    (["lk_cinfo_name", "lk_cinfo_lparams", "lk_cinfo_type"] : List Sym).contains f.name) rfl

private theorem blkFlags_sub_lt : List.Sublist blkFlagsCallees lkStd3CleanFlags_fns :=
  list_sublist_of_filter_eq_lt (fun f =>
    (["lk_env_clean_valid", "lk_env_is_entry_clean",
      "lk_env_set_entry_clean"] : List Sym).contains f.name) rfl

private theorem blkAx_sub_lt : List.Sublist [lk_sc_cinfo_is_safe_decl] lkStd3CleanAxiom_fns :=
  list_sublist_of_filter_eq_lt (fun f => f.name == "lk_sc_cinfo_is_safe_decl") rfl

private abbrev blkBaseCallees : List Fn :=
  blkCoreCallees ++ blkDeclCallees ++ blkFlagsCallees ++ [lk_sc_cinfo_is_safe_decl]

private theorem sfScChkBlk_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (k : Nat) {f : Fn} {S : Spec f.as f.rs}
    (htake : lkStd3CleanCheck_fns.take (k + 1) = lkStd3CleanCheck_fns.take k ++ [f])
    (hlive : (((blkBaseCallees ++ lkStd3CleanCheck_fns.take k) ++ [f]).map Fn.name).all
      FullWpEmbed.sfIsLiveName = true)
    (hwf : f.Wf)
    (hcalls : Module.checkFnsCallsOk []
      ((blkBaseCallees ++ lkStd3CleanCheck_fns.take k).map Fn.sig) [] [f] = true)
    (hnoind : fnNoCallInd f = true) (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub : List.Sublist ((blkBaseCallees ++ lkStd3CleanCheck_fns.take k) ++ [f])
      lkSfRtCoreEnv_fns := by
    have hSc := std3Clean_parts_sub blkFlags_sub_lt blkAx_sub_lt (List.take_sublist (k + 1) _)
    have hAll := std3Clean_sub_l1 blkCore_sub_lt blkDecl_sub_lt hSc
    rw [htake] at hAll; simpa only [blkBaseCallees, List.append_assoc] using hAll
  exact sfL1_has_of_sub_d2 ro hnd (callees := blkBaseCallees ++ lkStd3CleanCheck_fns.take k)
    (f := f) hSub hlive hwf hcalls hnoind hxf hwp

/-- Lifts `lk_sc_env_find_local` (`lkScEnvFindLocalLiveRoSpec`) directly into
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`). -/
theorem sfCanonΓL1_has_sc_env_find_local_live_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_env_find_local" lkScEnvFindLocalLiveRoSpec :=
  sfScChkBlk_has ro hnd 0 (f := lk_sc_env_find_local) rfl (by t_kernel_rfl)
    lk_sc_env_find_local_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_env_find_local_live_ro_wp _
      (sfCanonΓL1_has_name_hash ro hnd) (sfCanonΓL1_has_name_eq_ro_gen ro hnd) xs m Q _ hs)

/-- Lifts real compiled `lk_env_update_clean_induct_block` (`lkEnvUpdateCleanInductBlockSafeSpec`)
directly into `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`)! -/
theorem sfCanonΓL1_has_env_update_clean_induct_block_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_induct_block"
      lkEnvUpdateCleanInductBlockSafeSpec :=
  sfScChkBlk_has ro hnd 9 (f := lk_env_update_clean_induct_block) rfl (by t_kernel_rfl)
    lk_env_update_clean_induct_block_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_env_update_clean_induct_block_safe_wp _
        (sfCanonΓL1_has_mheap_malloc ro hnd)
        (sfCanonΓL1_has_mheap_free ro hnd)
        (sfCanonΓL1_has_env_clean_valid_full ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
        (sfCanonΓL1_has_cinfo_lparams_ro ro hnd)
        (sfCanonΓL1_has_cinfo_type_ro ro hnd)
        (sfCanonΓL1_has_sc_env_find_local_live_ro ro hnd)
        (sfCanonΓL1_has_sc_cinfo_is_safe_decl_ro ro hnd)
        (sfCanonΓL1_has_sc_cinfo_names_ok_all_ro ro hnd)
        (sfCanonΓL1_has_sc_expr_deps_clean_blk ro hnd)
        (sfCanonΓL1_has_env_set_entry_clean_ro ro hnd) xs m Q hs)

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkScEnvFindLocalLiveRoSpec
#assert_std3 lk_sc_env_find_local_live_ro_wp
#assert_std3 lkEnvUpdateCleanInductBlockSafeSpec
#assert_std3 lkEnvUpdateCleanInductBlockSafeSpec_mono
#assert_std3 lk_env_update_clean_induct_block_safe_wp
#assert_std3 sfCanonΓL1_has_sc_env_find_local_live_ro
#assert_std3 sfCanonΓL1_has_env_update_clean_induct_block_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanBlk
