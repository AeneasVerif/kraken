/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdDeps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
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
# Wave-E6 Stage 13 Read-Only Block WPs (`SingleFile/UnivIndStagesInner7CleanRo`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` `maxHeartbeats`) generalizing MR 98's `UnivLeafUpdQuotSafeUpdRo` to non-null `LkCleanBlock`
and ALL `8` `ConstantInfo` constructors (including `inductInfo`, `ctorInfo`, `recInfo`):

1. **`LkCleanBlockRo`**: read-only spatial invariant for a nullable `LkCleanBlock *blk` (`blk = 0`
   or `{ names, len }` with `array64 names nms` of live `LkName` pointers in `H`).
2. **`lk_sc_name_ok_blk_ro_wp`** & **`lk_sc_name_list_ok_blk_ro_wp`**: complete read-only WPs on
   real compiled `lk_sc_name_ok` (including the `while (i < blk->len)` scan!) and
   `lk_sc_name_list_ok`, leaving memory `m` 100% unchanged!
3. **`lk_sc_cinfo_names_ok_all_ro_wp`**: complete read-only WP on real compiled
   `lk_sc_cinfo_names_ok` covering ALL `8` `LkConstInfo` variants (`axInfo`, `defnInfo`, `thmInfo`,
   `opaqueInfo`, `quotInfo`, `inductInfo`, `ctorInfo`, `recInfo` with its `256`-step rules loop)!
4. Direct `sfCanonΓL1 lkSfRtLiveMod ro` lifts for all three (`0` mocks, `0` `Env.override`)! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanRo

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdRo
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
    throwError "SingleFile.UnivIndStagesInner7CleanRo leaked arch imports: {arch.toList}"

private theorem ro_ctor_get4_s7 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 v2 v3 v4 : BitVec 64}
    {tag : Nat} {vs : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: v2 :: v3 :: v4 :: vs) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v4, ()) m) : lkCtorGetSpec (p, 4#32, ()) m Q X :=
  ro_ctor_get hRo hC hm 4 (by simp) (by decide) hQ

private theorem ro_ctor_get6_s7 {H : LkHeapMap} {mObj m : Mem 64}
    {p v0 v1 v2 v3 v4 v5 v6 : BitVec 64} {tag : Nat} {vs : List (BitVec 64)} {sc : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag
      (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: vs) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v6, ()) m) : lkCtorGetSpec (p, 6#32, ()) m Q X :=
  ro_ctor_get hRo hC hm 6 (by simp) (by decide) hQ

private theorem ro_ctor_ne0_even_s7 {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {vs : List (BitVec 64)} {sc : List UInt8}
    (hC : LkTwoZoneCtor H LkPersistMap.empty p tag vs sc) :
    p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 := by
  refine ⟨hC.1, ?_⟩
  have hns := hC.2.1; simp only [isTaggedScalar, bne_eq_false_iff_eq] at hns
  exact hns

private theorem ro_rule_list_step_s7 {H : LkHeapMap}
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
    obtain ⟨hp0, hpE⟩ := ro_ctor_ne0_even_s7 hC
    have hp1 : p ≠ 1#64 := fun heq => by rw [heq] at hpE; cases hpE
    exact Or.inr ⟨hd, tl, r0, rest, rfl, hp0, hp1, hpE, hC, hr0, hrest⟩

private theorem array64_elem_cell64_s7 {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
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

public section

/-! ## 1. Nullable `LkCleanBlock` Read-Only Predicate & `lk_sc_name_ok` / `lk_sc_name_list_ok` -/

/-- Read-only spatial invariant for a nullable `LkCleanBlock *blk`: either `blk = 0#64` (single
declaration update), or `blk ≠ 0#64` pointing to `{ names, len }` with a live `array64 names nms`
of valid `LkName` pointers in `H`. -/
@[expose] def LkCleanBlockRo (H : LkHeapMap) (blk : BitVec 64) (m : Mem 64) : Prop :=
  blk = 0#64 ∨
  ∃ (namesPtr : BitVec 64) (nms : List (BitVec 64)) (Rblk Rarr : Mem 64 → Prop),
    blk ≠ 0#64 ∧ nms.length * 8 < 2 ^ 64 ∧
    (cell64 blk namesPtr ⋆ cell64 (blk + 8#64) (BitVec.ofNat 64 nms.length) ⋆ Rblk) m ∧
    (array64 namesPtr nms ⋆ Rarr) m ∧
    ∀ p ∈ nms, ∃ nmV : LkName, LiveNameIn H p nmV

/-- General read-only spec for `lk_sc_name_ok(pool, env, blk, nm)` supporting BOTH `blk = 0#64`
and non-null `LkCleanBlockRo`. -/
@[expose] def lkScNameOkBlkRoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, envRaw, blk, nm, ()) m Q _ =>
    ∃ (st : DecodeSt) (d : LkDecodeEnvData) (nmV : LkName) (mObj : Mem 64)
      (R1 R2 : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LkDecodeObjsRo st.1 mObj ∧ LiveNameIn st.1 nm nmV ∧
      LkCleanBlockRo st.1 blk m ∧
      (Eq mObj ⋆ R1) m ∧ (d.mem st envRaw ⋆ R2) m ∧ ∀ r : BitVec 32, Q (r, ()) m

/-- Complete read-only WP for real compiled `lk_sc_name_ok` (including the `while (i < blk->len)`
linear scan over `blk->names`!). -/
theorem lk_sc_name_ok_blk_ro_wp (Γ : Env)
    (hNeq : Γ.Has "lk_name_eq" lkNameEqRoSpec)
    (hCl : Γ.Has "lk_env_is_entry_clean" lkEnvIsEntryCleanRoSpec) :
    ∀ xs m Q X, lkScNameOkBlkRoSpec xs m Q X →
      Func.wp Γ lk_sc_name_ok.body xs m Q X := by
  dsimp [lk_sc_name_ok]
  rintro ⟨pool, envRaw, blk, nm, ⟨⟩⟩ m Q X
    ⟨st, d, nmV, mObj, R1, R2, hEnv, hRo, hnm, hBlk, hmRo, hmEnv, hQ⟩
  unfold Func.wp lk_sc_name_ok_body
  have hnm0 := ro_liveName_ne0 hnm
  rcases hBlk with rfl | ⟨namesPtr, nms, Rblk, Rarr, hblkNe, hfit, hmBlk, hmArr, hLiveNms⟩
  · sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hCl; dsimp only [vals, Arg.val]
      exact ro_env_is_entry_clean_step hEnv hRo hnm hmRo hmEnv hQ
  · have hLenToNat : (BitVec.ofNat 64 nms.length).toNat = nms.length := by
      simp [Nat.mod_eq_of_lt (by omega : nms.length < 2 ^ 64)]
    sym => fsteps; ftactic =>
      have hFall : J () m := by
        apply hJ; apply wp_call_of_spec; apply hCl; dsimp only [vals, Arg.val]
        exact ro_env_is_entry_clean_step hEnv hRo hnm hmRo hmEnv hQ
      clear hJ
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => nms.length - i.toNat)
        (fun i => i.toNat ≤ nms.length)
        (fun _ => Eq m) emp
        (fun _L hL => hL 0#64 m (Nat.zero_le _) (by rw [sep_emp]))
        fun _L i m1 hile hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hile ⊢
      by_cases hilt : i.toNat < nms.length
      · have hult : i.ult (BitVec.ofNat 64 nms.length) = true := by
          simp [BitVec.ult, hLenToNat, hilt]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hiBv : BitVec.ofNat 64 i.toNat = i := by apply BitVec.eq_of_toNat_eq; simp
        obtain ⟨Rcell, hCell⟩ := array64_elem_cell64_s7 hilt hfit hmArr
        rw [hiBv] at hCell
        have hNext : _L (i + 1#64, ()) m :=
          ih (i + 1#64) m (by rw [hi1]; omega) (by rw [hi1]; omega) (by rw [sep_emp])
        clear ih
        have hbnLive := hLiveNms (nms[i.toNat]'hilt) (List.getElem_mem hilt)
        rcases hbnLive with ⟨bnV, hbn⟩
        have hSave1 : True → _ := fun _ => And.intro hCell hmRo
        clear hmRo hmEnv hmArr hCell
        sym => fsteps; ftactic =>
          have ⟨hCell, hmRo⟩ := hSave1 trivial; clear hSave1 hmBlk
          have hSave2 : True → _ := fun _ => hmRo; clear hmRo
          by_cases hEq : nms[i.toNat]'hilt = nm
          · clear hSave2; sym => fsteps
          · sym => fsteps; ftactic =>
              have hmRo := hSave2 trivial; clear hSave2 hCell
              apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val]
              refine ro_name_eq_step hRo hbn hnm hmRo fun r hr => ?_
              rcases hr with rfl | rfl
              · sym => fsteps
              · sym => fsteps
      · have hult : i.ult (BitVec.ofNat 64 nms.length) = false := by
          simp [BitVec.ult, hLenToNat, hilt]
        clear ih hmRo hmEnv hmArr; sym => fsteps

/-- General read-only spec for `lk_sc_name_list_ok(pool, env, blk, self_nm, nms)` supporting
BOTH `blk = 0#64` and non-null `LkCleanBlockRo`. -/
@[expose] def lkScNameListOkBlkRoSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_pool, envRaw, blk, selfNm, nms, ()) m Q _ =>
    ∃ (st : DecodeSt) (d : LkDecodeEnvData) (nmsV : List LkName) (mObj : Mem 64)
      (R1 R2 : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LkDecodeObjsRo st.1 mObj ∧
      LkCleanBlockRo st.1 blk m ∧
      (selfNm = 0#64 ∨ ∃ sV : LkName, LiveNameIn st.1 selfNm sV) ∧
      LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty) nmsV nms ∧
      (Eq mObj ⋆ R1) m ∧ (d.mem st envRaw ⋆ R2) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

/-- Complete read-only WP for real compiled `lk_sc_name_list_ok` over nullable `LkCleanBlockRo`. -/
theorem lk_sc_name_list_ok_blk_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNeq : Γ.Has "lk_name_eq" lkNameEqRoSpec)
    (hOk : Γ.Has "lk_sc_name_ok" lkScNameOkBlkRoSpec) :
    ∀ xs m Q X, lkScNameListOkBlkRoSpec xs m Q X →
      Func.wp Γ lk_sc_name_list_ok.body xs m Q X := by
  dsimp [lk_sc_name_list_ok]
  rintro ⟨pool, envRaw, blk, selfNm, nms, ⟨⟩⟩ m Q X
    ⟨st, d, nmsV, mObj, R1, R2, hEnv, hRo, hBlk, hSelf, hnms, hmRo, hmEnv, hQ⟩
  unfold Func.wp lk_sc_name_list_ok_body
  refine wp_while_record (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
    (fun s => (s.1, s.2, ())) (fun s => 256 - s.2.toNat)
    (fun s => s.2.toNat ≤ 256 ∧
      ∃ rem : List LkName,
        LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty) rem s.1)
    (fun _ => Eq m) emp
    (fun _L hL => hL (nms, 0#32) m ⟨Nat.zero_le _, nmsV, hnms⟩ (by rw [sep_emp]))
    fun _L ⟨cur, steps⟩ m1 ⟨hsle, rem, hrem⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hsle ⊢
  by_cases hlt : steps.toNat < 256
  · have hult : steps.ult 256#32 = true := by simp [BitVec.ult, hlt]
    have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rcases ro_liveList_step hRo hrem hmRo with ⟨rfl, rfl⟩ |
      ⟨hd, tl, a, as, rfl, hne0, hne1, hev, hC, ha, has⟩
    · sym => fsteps; ftactic => exact Or.inr rfl
    · sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_ctor_tag hRo hC hmRo ?_; sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC hmRo ?_
        have hStep : _L (tl, steps + 1#32, ()) m :=
          ih (tl, steps + 1#32) m (by dsimp only; rw [hs1]; omega)
            ⟨by dsimp only; rw [hs1]; omega, as, has⟩ (by rw [sep_emp])
        clear ih
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jok, ⟨⟩⟩ ⟨hJok, _⟩; dsimp only [Blocks.get] at hJok
          have hPostOk : ∀ okv : BitVec 32, _Jok (okv, ()) m := fun okv => by
            apply hJok
            by_cases hok0 : okv = 0#32
            · rw [hok0]; sym => fsteps; ftactic => exact Or.inl rfl
            · sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get1 hRo hC hmRo ?_; sym => fsteps
          clear hJok
          have hOk1 := hPostOk 1#32
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jelse, ⟨⟩⟩ ⟨hJelse, _⟩; dsimp only [Blocks.get] at hJelse
            have hElse : _Jelse () m := by
              apply hJelse; apply wp_call_of_spec; apply hOk
              dsimp only [vals, Arg.val, lkScNameOkBlkRoSpec]
              exact ⟨st, d, a, mObj, R1, R2, hEnv, hRo, ha, hBlk, hmRo, hmEnv, fun r => hPostOk r⟩
            clear hJelse
            rcases hSelf with rfl | ⟨sV, hsV⟩
            · sym => fsteps_nogrp
            · have hsNe0 := ro_liveName_ne0 hsV
              by_cases heq : hd = selfNm
              · rw [heq]; sym => fsteps_nogrp; ftactic => exact hPostOk _
              · sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val]
                  refine ro_name_eq_step hRo ha hsV hmRo fun r hr => ?_
                  rcases hr with rfl | rfl
                  · sym => fsteps_nogrp
                  · sym => fsteps_nogrp; ftactic => exact hPostOk _
  · have hult : steps.ult 256#32 = false := by simp [BitVec.ult, hlt]
    clear ih
    by_cases hc1 : cur = 1#64
    · rw [hc1]; sym => fsteps; ftactic => exact Or.inr rfl
    · sym => fsteps; ftactic => exact Or.inl rfl

/-! ## 2. All-Variant `lk_sc_cinfo_names_ok` Read-Only WP (Including `induct`/`ctor`/`rec`) -/

/-- General read-only spec for `lk_sc_cinfo_names_ok(pool, env, blk, nm, ci)` supporting ALL `8`
`LkConstInfo` variants (including `inductInfo`, `ctorInfo`, `recInfo`) and nullable
`LkCleanBlockRo`. -/
@[expose] def lkScCinfoNamesOkAllRoSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_pool, envRaw, blk, nm, ci, ()) m Q _ =>
    ∃ (st : DecodeSt) (d : LkDecodeEnvData) (nmV : LkName) (ciV : LkConstInfo) (mObj : Mem 64)
      (R1 R2 : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LkDecodeObjsRo st.1 mObj ∧ LkCleanBlockRo st.1 blk m ∧
      LiveNameIn st.1 nm nmV ∧ LiveCInfoIn st.1 ci ciV ∧
      (Eq mObj ⋆ R1) m ∧ (d.mem st envRaw ⋆ R2) m ∧ ∀ r : BitVec 32, Q (r, ()) m

/-- Complete read-only WP for real compiled `lk_sc_cinfo_names_ok` covering ALL `8`
`LkConstInfo` tags (`axInfo`, `defnInfo`, `thmInfo`, `opaqueInfo`, `quotInfo`, `inductInfo`,
`ctorInfo`, and `recInfo` with its `256`-step recursor-rules loop!). -/
theorem lk_sc_cinfo_names_ok_all_ro_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOk : Γ.Has "lk_sc_name_ok" lkScNameOkBlkRoSpec)
    (hNls : Γ.Has "lk_sc_name_list_ok" lkScNameListOkBlkRoSpec) :
    ∀ xs m Q X, lkScCinfoNamesOkAllRoSpec xs m Q X →
      Func.wp Γ lk_sc_cinfo_names_ok.body xs m Q X := by
  dsimp [lk_sc_cinfo_names_ok]
  rintro ⟨pool, envRaw, blk, nm, ci, ⟨⟩⟩ m Q X
    ⟨st, d, nmV, ciV, mObj, R1, R2, hEnv, hRo, hBlk, hnm, hci, hmRo, hmEnv, hQ⟩
  unfold Func.wp lk_sc_cinfo_names_ok_body
  cases ciV with
  | axInfo av =>
    rcases hci with ⟨vp, hCi, _⟩
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hCi hmRo ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCi hmRo ?_; sym => fsteps
  | opaqueInfo ov =>
    rcases hci with ⟨vp, hCi, _⟩
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hCi hmRo ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCi hmRo ?_; sym => fsteps
  | quotInfo qv =>
    rcases hci with ⟨vp, hCi, _⟩
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hCi hmRo ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCi hmRo ?_; sym => fsteps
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
      apply wp_call_of_spec; apply hNls; dsimp only [vals, Arg.val, lkScNameListOkBlkRoSpec]
      exact ⟨st, d, allV, mObj, R1, R2, hEnv, hRo, hBlk, Or.inr ⟨nmV, hnm⟩, hall, hmRo, hmEnv,
        fun r _ => hQ r⟩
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
      apply wp_call_of_spec; apply hNls; dsimp only [vals, Arg.val, lkScNameListOkBlkRoSpec]
      exact ⟨st, d, allV, mObj, R1, R2, hEnv, hRo, hBlk, Or.inr ⟨nmV, hnm⟩, hall, hmRo, hmEnv,
        fun r _ => hQ r⟩
  | inductInfo iv =>
    rcases iv with ⟨_, _, _, allV, ctorsV, _, _, _, _, _, _, _, _, _⟩
    rcases hci with ⟨vp, hCi, _, cvp, npp, nip, ap, cp, nnp, hV, _, _, _, hall, hctors, _⟩
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hCi hmRo ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCi hmRo ?_; sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get3 hRo hV hmRo ?_
      apply wp_call_of_spec; apply hNls; dsimp only [vals, Arg.val, lkScNameListOkBlkRoSpec]
      refine ⟨st, d, allV, mObj, R1, R2, hEnv, hRo, hBlk, Or.inl rfl, hall, hmRo, hmEnv,
        fun r hr => ?_⟩
      rcases hr with rfl | rfl
      · sym => fsteps
      · sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get4_s7 hRo hV hmRo ?_
          apply wp_call_of_spec; apply hNls; dsimp only [vals, Arg.val, lkScNameListOkBlkRoSpec]
          exact ⟨st, d, ctorsV, mObj, R1, R2, hEnv, hRo, hBlk, Or.inl rfl, hctors, hmRo, hmEnv,
            fun r _ => hQ r⟩
  | ctorInfo cv =>
    rcases cv with ⟨_, indV, _, _, _, _⟩
    rcases hci with ⟨vp, hCi, cvp, ip, cip, npp, nfp, hV, _, hind, _, _, _⟩
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hCi hmRo ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCi hmRo ?_; sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hV hmRo ?_
      apply wp_call_of_spec; apply hOk; dsimp only [vals, Arg.val, lkScNameOkBlkRoSpec]
      exact ⟨st, d, indV, mObj, R1, R2, hEnv, hRo, hind, hBlk, hmRo, hmEnv, hQ⟩
  | recInfo rv =>
    rcases rv with ⟨_, allV, _, _, _, _, rulesV, _, _⟩
    rcases hci with ⟨vp, hCi, cvp, ap, npp, nip, nmp, nminp, rp, hV, _, hall, _, _, _, _, hrules⟩
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_ctor_tag hRo hCi hmRo ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCi hmRo ?_; sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hV hmRo ?_
      apply wp_call_of_spec; apply hNls; dsimp only [vals, Arg.val, lkScNameListOkBlkRoSpec]
      refine ⟨st, d, allV, mObj, R1, R2, hEnv, hRo, hBlk, Or.inl rfl, hall, hmRo, hmEnv,
        fun r hr => ?_⟩
      rcases hr with rfl | rfl
      · sym => fsteps
      · sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get6_s7 hRo hV hmRo ?_
          sym => fsteps; ftactic =>
            refine wp_while_record (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
              (fun s => (s.1, s.2, ())) (fun s => 256 - s.2.toNat)
              (fun s => s.2.toNat ≤ 256 ∧
                ∃ rem : List LkRecursorRule,
                  LkListRealizes st.1 LkPersistMap.empty
                    (LkRecursorRule.Realizes st.1 LkPersistMap.empty) rem s.1)
              (fun _ => Eq m) emp
              (fun _L hL => hL (rp, 0#32) m ⟨Nat.zero_le _, rulesV, hrules⟩ (by rw [sep_emp]))
              fun _L ⟨cur, steps⟩ m1 ⟨hsle, rem, hrem⟩ hm1 ih => ?_
            rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hsle ⊢
            by_cases hlt : steps.toNat < 256
            · have hult : steps.ult 256#32 = true := by simp [BitVec.ult, hlt]
              have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              rcases ro_rule_list_step_s7 hrem with ⟨rfl, rfl⟩ |
                ⟨rr, tl, ⟨cNm, _, _⟩, rest, rfl, hne0, hne1, hev, hC,
                  ⟨cp, nfp, rhsp, hRrC, hcp, _, _⟩, hrest⟩
              · sym => fsteps
              · obtain ⟨hrr0, hrrE⟩ := ro_ctor_ne0_even_s7 hRrC
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                  refine ro_ctor_tag hRo hC hmRo ?_; sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine ro_ctor_get0 hRo hC hmRo ?_; sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine ro_ctor_get0 hRo hRrC hmRo ?_
                  apply wp_call_of_spec; apply hOk; dsimp only [vals, Arg.val, lkScNameOkBlkRoSpec]
                  refine ⟨st, d, cNm, mObj, R1, R2, hEnv, hRo, hcp, hBlk, hmRo, hmEnv,
                    fun r1 => ?_⟩
                  by_cases hr1 : r1 = 0#32
                  · rw [hr1]; sym => fsteps
                  · sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ro_ctor_get1 hRo hC hmRo ?_
                      have hStep : _L (tl, steps + 1#32, ()) m :=
                        ih (tl, steps + 1#32) m (by dsimp only; rw [hs1]; omega)
                          ⟨by dsimp only; rw [hs1]; omega, rest, hrest⟩ (by rw [sep_emp])
                      clear ih; sym => fsteps
            · have hult : steps.ult 256#32 = false := by simp [BitVec.ult, hlt]
              clear ih
              by_cases hc1 : cur = 1#64
              · rw [hc1]; sym => fsteps
              · sym => fsteps

/-! ## 3. Direct `sfCanonΓL1 lkSfRtLiveMod ro` Lifts -/

/-- Lift `lk_sc_name_ok` (`lkScNameOkBlkRoSpec`) into `sfCanonΓL1 lkSfRtLiveMod ro`. -/
theorem sfCanonΓL1_has_sc_name_ok_blk_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_ok" lkScNameOkBlkRoSpec := by
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hN
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hF : List.Sublist [lk_env_is_entry_clean] lkStd3CleanFlags_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_is_entry_clean") rfl
  have hCk : List.Sublist [lk_sc_name_ok] lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_sc_name_ok") rfl
  have hSc : List.Sublist [lk_env_is_entry_clean, lk_sc_name_ok] lkStd3CleanCache_fns := by
    have h := std3Clean_parts_sub hF (List.nil_sublist _) hCk
    simpa only [List.append_nil, List.nil_append, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_eq, lk_env_is_entry_clean])
    (f := lk_sc_name_ok)
    (by simpa only [List.append_nil, List.nil_append, List.cons_append] using
      std3Clean_sub_l1 hCore (List.nil_sublist _) hSc)
    (by t_kernel_rfl) lk_sc_name_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_sc_name_ok_blk_ro_wp _ (sfCanonΓL1_has_name_eq_ro_gen ro hnd)
        (sfCanonΓL1_has_env_is_entry_clean_ro ro hnd) xs m Q _ hs)

/-- Lift `lk_sc_name_list_ok` (`lkScNameListOkBlkRoSpec`) into `sfCanonΓL1 lkSfRtLiveMod ro`. -/
theorem sfCanonΓL1_has_sc_name_list_ok_blk_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_list_ok" lkScNameListOkBlkRoSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hCk : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok] lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_sc_name_ok" || f.name == "lk_sc_name_list_ok") rfl
  have hSc : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok] lkStd3CleanCache_fns := by
    have h := std3Clean_parts_sub (List.nil_sublist _) (List.nil_sublist _) hCk
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_name_eq, lk_sc_name_ok])
    (f := lk_sc_name_list_ok)
    (by simpa only [List.append_nil, List.nil_append, List.cons_append] using
      std3Clean_sub_l1 hCore (List.nil_sublist _) hSc)
    (by t_kernel_rfl) lk_sc_name_list_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_sc_name_list_ok_blk_ro_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_name_eq_ro_gen ro hnd)
        (sfCanonΓL1_has_sc_name_ok_blk_ro ro hnd) xs m Q _ hs)

/-- Lift `lk_sc_cinfo_names_ok` (`lkScCinfoNamesOkAllRoSpec`) into `sfCanonΓL1 lkSfRtLiveMod ro`. -/
theorem sfCanonΓL1_has_sc_cinfo_names_ok_all_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_cinfo_names_ok" lkScCinfoNamesOkAllRoSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hCk : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok, lk_sc_cinfo_names_ok]
      lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      (["lk_sc_name_ok", "lk_sc_name_list_ok", "lk_sc_cinfo_names_ok"] : List Sym).contains
        f.name) rfl
  have hSc : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok, lk_sc_cinfo_names_ok]
      lkStd3CleanCache_fns := by
    have h := std3Clean_parts_sub (List.nil_sublist _) (List.nil_sublist _) hCk
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_name_ok, lk_sc_name_list_ok])
    (f := lk_sc_cinfo_names_ok)
    (by simpa only [List.append_nil, List.nil_append, List.cons_append] using
      std3Clean_sub_l1 hCore (List.nil_sublist _) hSc)
    (by t_kernel_rfl) lk_sc_cinfo_names_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_sc_cinfo_names_ok_all_ro_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
        (sfCanonΓL1_has_sc_name_ok_blk_ro ro hnd)
        (sfCanonΓL1_has_sc_name_list_ok_blk_ro ro hnd) xs m Q _ hs)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 LkCleanBlockRo
#assert_std3 lkScNameOkBlkRoSpec
#assert_std3 lk_sc_name_ok_blk_ro_wp
#assert_std3 lkScNameListOkBlkRoSpec
#assert_std3 lk_sc_name_list_ok_blk_ro_wp
#assert_std3 lkScCinfoNamesOkAllRoSpec
#assert_std3 lk_sc_cinfo_names_ok_all_ro_wp
#assert_std3 sfCanonΓL1_has_sc_name_ok_blk_ro
#assert_std3 sfCanonΓL1_has_sc_name_list_ok_blk_ro
#assert_std3 sfCanonΓL1_has_sc_cinfo_names_ok_all_ro

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanRo
