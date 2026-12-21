/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Reachability-Preserving `Level.max` & `Env/Decl` Constructors for `lk_env_add_quot`
(`SingleFile/UnivLeafQuotSafeDecl`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shard
providing reach-preserving total-safety WPs and Layer-1 `sfCanonΓL1` lifters (`0` mocks, `0`
`Env.override`) for:
- `lk_level_mk_max_raw`,
- `lk_cval_mk`, `lk_quot_val_mk`, `lk_cinfo_mk_quot`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeDecl

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.Cert Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Core.ProofsData Core.ProofsNameLevel Core.ProofsNameLevelCtors Core.ProofsReplaceUpdaters
open Env.Decl Env.Spec Env.ProofsDecl Env.ProofsDeclCtors
open Kernel FullWpCanon FullWpEmbed FullWpL1Env FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs
open UnivArenaDriverWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivAddDeclLeafTotalSafeBase UnivLeafQuotSafeBase UnivLeafQuotSafeCtors
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafQuotSafeDecl leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. `lk_level_mk_max_raw` Reach-Preserving WP -/

theorem lk_level_mk_max_raw_reach_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor2ReachSpec (fun a b c =>
        ∃ u v, a = .level u ∧ b = .level v ∧ c = .level (.max u v)) xs m Q X →
      Func.wp Γ lk_level_mk_max_raw.body xs m Q X := by
  dsimp [lk_level_mk_max_raw]
  rintro ⟨rt, u, v, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, R, ⟨uM, vM, rfl, rfl, rfl⟩, hd1, hd2, hm, hoom, hok⟩
  have hAtU := lkDecodeInv_levelDataAt hm hd1.2.1
  have hAtV := lkDecodeInv_levelDataAt hm hd2.2.1
  have hinvU := lkLevel_data_invariant uM hd1.2.2
  have hinvV := lkLevel_data_invariant vM hd2.2.2
  let du : BitVec 64 := uM.data >>> (40 : BitVec 64)
  let dv : BitVec 64 := vM.data >>> (40 : BitVec 64)
  let md : BitVec 64 := if dv.ult du then du else dv
  have hdu_tn : du.toNat = uM.structDepth := by
    have h := hinvU.2.2; unfold lkLvlDataDepth at h; exact h
  have hdv_tn : dv.toNat = vM.structDepth := by
    have h := hinvV.2.2; unfold lkLvlDataDepth at h; exact h
  have hmd_tn : md.toNat = Nat.max uM.structDepth vM.structDepth := by
    dsimp only [md]; by_cases hlt : dv.ult du = true
    · rw [ite_eq_left hlt, hdu_tn]
      simp only [BitVec.ult, hdu_tn, hdv_tn, decide_eq_true_eq] at hlt
      simp only [Nat.max_def]; split <;> omega
    · rw [ite_eq_right hlt, hdv_tn]
      simp only [BitVec.ult, hdu_tn, hdv_tn, decide_eq_true_eq] at hlt
      simp only [Nat.max_def]; split <;> omega
  have hdp_tn : (md + 1#64).toNat = Nat.max uM.structDepth vM.structDepth + 1 := by
    have h1 : uM.structDepth ≤ lkLevelMaxDepth := hd1.2.2
    have h2 : vM.structDepth ≤ lkLevelMaxDepth := hd2.2.2
    have hltM : Nat.max uM.structDepth vM.structDepth + 1 < 2 ^ 64 := by
      simp only [Nat.max_def]; unfold lkLevelMaxDepth at h1 h2; split <;> omega
    rw [BitVec.toNat_add, hmd_tn, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hltM]
  unfold Func.wp lk_level_mk_max_raw_body
  apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
  refine lkLevelDataSpec_of_at hAtU ?_
  apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
  refine lkLevelDataSpec_of_at hAtV ?_
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
      (fun x m0 => x = md ∧ m = m0) ?_ ?_
    · rintro _J x _ ⟨rfl, rfl⟩
      by_cases hgt : lkLevelMaxDepth < Nat.max uM.structDepth vM.structDepth + 1
      · have hult : (0xFFFFFF#64 : BitVec 64).ult (md + 1#64) = true := by
          simp only [BitVec.ult, hdp_tn]; unfold lkLevelMaxDepth at hgt; simp [hgt]
        sym => fsteps_nogrp; ftactic => exact lkDecReach_2_wp hDec hm hoom
      · have hult : (0xFFFFFF#64 : BitVec 64).ult (md + 1#64) = false := by
          simp only [BitVec.ult, hdp_tn]; unfold lkLevelMaxDepth at hgt; simp [hgt]
        have hdb' : (LkLevel.max uM vM).DepthBounded := by
          unfold LkLevel.DepthBounded LkLevel.structDepth; omega
        obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
        dsimp only at w hrl hnd hrc hwmem
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
          apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
            apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
            rw [ite_eq_right
              (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
            refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
              lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
              by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
                 dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
              fun p m1' hres => ?_⟩
            rcases hres with ⟨rfl, _, hm1⟩ |
              ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
            · sym => fsteps_nogrp; ftactic =>
                refine lkDecReach_2_wp hDec ?_ hoom
                have hm1' : (w.mem ⋆ R) m1' := by
                  dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
                exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
            · have hcap32 : 32 ≤ cap := hal_le
              obtain ⟨wd, hm2⟩ := lkCtorRegion_split8_q (p := p) (off := 24) (cap := cap)
                (by omega) (by omega)
                (by framecalc using hm1 : (region (p + 24#64) (cap - 24) ⋆ _) m1')
              simp only [show (2 : BitVec 32).toNat = 2 from rfl, List.replicate, array64,
                sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm2,
                  fun m3 hm3 => ?_⟩
                rw [add_off_q p 0 8#64 (by decide)] at hm3
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                  refine ⟨1#64, _, by rw [add_off_q p 1 16#64 (by decide)]; framecalc using hm3,
                    fun m4 hm4 => ?_⟩
                  rw [add_off_q p 1 16#64 (by decide)] at hm4
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU64
                    dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                    refine ⟨wd, _, by rw [add_u8_q p 16 24#64 (by decide)]; framecalc using hm4,
                      fun m5 hm5 => ?_⟩
                    rw [add_u8_q p 16 24#64 (by decide)] at hm5
                    have hbag : bagAdd (bagOfPtrList [u, v]) rest =
                        bagAdd (bagSingle u) (bagAdd (bagSingle v) rest) := by
                      funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
                    have hdOut : lkLevelMkData
                        (lkMixHash 2251#64 (lkMixHash (uM.data &&& 0xFFFFFFFF#64)
                          (vM.data &&& 0xFFFFFFFF#64)))
                        (md + 1#64).toNat
                        ((((uM.data ||| vM.data) >>> (32 : BitVec 64)) &&& 1#64).setWidth 32 &&&
                          1#32 == 1#32)
                        ((((uM.data ||| vM.data) >>> (33 : BitVec 64)) &&& 1#64).setWidth 32 &&&
                          1#32 == 1#32) = (LkLevel.max uM vM).data := by
                      dsimp only [LkLevel.data]
                      rw [hdp_tn, ← hinvU.2.2, ← hinvV.2.2]
                      change lkLevelMkData _ _
                        ((((uM.data ||| vM.data) >>> (32 : Nat)) &&& 1#64).setWidth 32 &&&
                          1#32 == 1#32)
                        ((((uM.data ||| vM.data) >>> (33 : Nat)) &&& 1#64).setWidth 32 &&&
                          1#32 == 1#32) = _
                      rw [lkLvlDataHasMVar_or_q uM.data vM.data,
                        lkLvlDataHasParam_or_q uM.data vM.data]
                      rfl
                    have hscLen : (scalarToBytes i64 (LkLevel.max uM vM).data).length = 8 :=
                      scalarToBytes_length i64 _
                    have hres := lkDecodeInv_alloc_ctor (m' := m5) (consumed := [u, v])
                      (objs := [u, v]) (sc := scalarToBytes i64 (LkLevel.max uM vM).data)
                      (tag := 2) (cap := cap) w (hbag ▸ hrl) hnd (hbag ▸ hrc)
                      (by unfold lkMaxCtorTag; decide) (by simp [lkMaxCtorNumObjs])
                      (by rw [hscLen]; unfold lkMaxCtorScalarsSize; decide)
                      hp_ne hp_ns hp_al
                      (by rw [List.length_cons, List.length_singleton, hscLen]; exact hal_le)
                      hnone (fun _ _ _ => rfl)
                      (fun c hc => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                        rcases hc with rfl | rfl
                        · exact lkDecodeDen_liveAt hd1.2
                        · exact lkDecodeDen_liveAt hd2.2)
                      (by
                        simp only [List.length_cons, List.length_nil, hscLen, array64,
                          sep_emp, bytes_scalarToBytes_i64_q, BitVec.add_assoc,
                          show (8#64 : BitVec 64) + 8 = 16#64 by decide]
                        rw [show (0 : Nat) + 1 + 1 = 2 from rfl,
                          show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
                          show BitVec.ofNat 64 (8 + 2 * 8 + 8) = 32#64 by decide,
                          show 8 + 2 * 8 + 8 = 32 by decide]
                        rw [← hdOut]; framecalc using hm5)
                    have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1
                      ⟨hp_ne, ⟨u, v, hres.2.2.1,
                        (lkDecodeDenNz_mono hres.2.1 hd1).2.1,
                        (lkDecodeDenNz_mono hres.2.1 hd2).2.1⟩, hdb'⟩ hres.2.2.2
                    clear hok hoom; sym => fsteps
    · intro _J _hJ; by_cases hlt : dv.ult du = true
      · have hbv : du = md := by dsimp only [md]; rw [ite_eq_left hlt]
        sym => fsteps; tactic => exact ⟨hbv, rfl⟩
      · have hbv : dv = md := by dsimp only [md]; rw [ite_eq_right hlt]
        sym => fsteps; tactic => exact ⟨hbv, rfl⟩

/-! ## 2. `Env/Decl` Constructors (`cval_mk`, `quot_val_mk`, `cinfo_mk_quot`) -/

theorem lk_cval_mk_reach_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkCtor3ReachSpec (fun a b c out =>
        ∃ nm lps ty, a = .name nm ∧ b = .nameList lps ∧ c = .expr ty ∧
          out = .cval ⟨nm, lps, ty⟩) xs m Q X →
      Func.wp Γ lk_cval_mk.body xs m Q X := by
  dsimp [lk_cval_mk]
  rintro ⟨rt, nmP, lpsP, tyP, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, _, R, ⟨nm, lps, ty, rfl, rfl, rfl, rfl⟩,
      hnm, hlps, hty, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_cval_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine lkDecReach_3_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1 := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt _ ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ _) m1 at hm1
    simp only [array64, sep_emp, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 8 = 16#64 by decide,
      show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hm1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm1,
        fun m2 hm2 => ?_⟩
      rw [add_off_q p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [add_off_q p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [add_off_q p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [add_off_q p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [add_off_q p 2 24#64 (by decide)] at hm4
          have hbag : bagAdd (bagOfPtrList [nmP, lpsP, tyP]) rest =
              bagAdd (bagSingle nmP) (bagAdd (bagSingle lpsP) (bagAdd (bagSingle tyP) rest)) := by
            funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
          have hres := lkDecodeInv_alloc_ctor (m' := m4) (consumed := [nmP, lpsP, tyP])
            (objs := [nmP, lpsP, tyP]) (sc := []) (tag := 0) (cap := cap) w
            (hbag ▸ hrl) hnd (hbag ▸ hrc) (by unfold lkMaxCtorTag; decide)
            (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
            hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl)
            (fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl | rfl
              · exact lkDecodeDen_liveAt hnm.2
              · exact lkDecodeDen_liveAt hlps.2
              · exact lkDecodeDen_liveAt hty.2)
            (by
              simp only [List.length_cons, List.length_nil, array64, sep_emp, bytes_nil,
                BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                show (16#64 : BitVec 64) + 8 = 24#64 by decide]
              rw [show (0 : Nat) + 1 + 1 + 1 = 3 from rfl,
                show BitVec.ofNat 64 (8 + 3 * 8 + 0) = 32#64 by decide,
                show 8 + 3 * 8 + 0 = 32 by decide]
              framecalc using hm4)
          have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1
            ⟨hp_ne, nmP, lpsP, tyP, hres.2.2.1,
              (lkDecodeDenNz_mono hres.2.1 hnm).2,
              (lkDecodeDenNz_mono hres.2.1 hlps).2,
              (lkDecodeDenNz_mono hres.2.1 hty).2⟩ hres.2.2.2
          clear hok hoom; sym => fsteps

theorem lk_quot_val_mk_reach_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkCtor1U32ReachSpec (fun a qk out =>
        ∃ cv, a = .cval cv ∧ out = .quotVal ⟨cv, univDecQuotKindClamp qk.toNat⟩) xs m Q X →
      Func.wp Γ lk_quot_val_mk.body xs m Q X := by
  dsimp [lk_quot_val_mk]
  rintro ⟨rt, cv, kind, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨cvM, rfl, rfl⟩, hcv, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_quot_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine lkDecReach_1_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1 := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    have hcap24 : 24 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ array64 (p + 8#64) [1#64] ⋆
      region (p + 16#64) (cap - 16) ⋆ _) m1 at hm1
    simp only [array64, sep_emp] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte_q (m := m1) (p := p + 16#64) (n := cap - 16)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_q p 16#64 1#64 17#64 (by decide), show cap - 16 - 1 = cap - 17 by omega] at hm1b
    let kb : BitVec 8 := if kind.toNat ≤ 3 then kind.setWidth 8 else 0#8
    have hkb : kb.toNat.toUInt8 = (univDecQuotKindClamp kind.toNat).toU8.toNat.toUInt8 := by
      unfold kb univDecQuotKindClamp
      by_cases h3 : kind.toNat ≤ 3
      · rw [ite_eq_left h3]
        have h4 : kind.toNat = 0 ∨ kind.toNat = 1 ∨ kind.toNat = 2 ∨ kind.toNat = 3 := by omega
        rcases h4 with h | h | h | h <;>
          simp [h, LkQuotKind.toU8, BitVec.toNat_setWidth]
      · rw [ite_eq_right h3]
        have hne : kind.toNat ≠ 0 ∧ kind.toNat ≠ 1 ∧ kind.toNat ≠ 2 ∧ kind.toNat ≠ 3 := by omega
        simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, LkQuotKind.toU8]
    have hfin : ∀ (m3 : Mem 64),
        (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ cell64 (p + 8#64) cv ⋆
          cell (t := i8) (p + 16#64) kb ⋆ region (p + 17#64) (cap - 17) ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m3 → Q (p, ()) m3 := by
      intro m3 hm3
      have hbag : bagAdd (bagOfPtrList [cv]) rest = bagAdd (bagSingle cv) rest := by
        funext q; simp [bagOfPtrList, bagAdd, bagSingle, bagEmpty]
      have hres := lkDecodeInv_alloc_ctor (m' := m3) (consumed := [cv]) (objs := [cv])
        (sc := [kb.toNat.toUInt8]) (tag := 0) (cap := cap) w (hbag ▸ hrl) hnd (hbag ▸ hrc)
        (by unfold lkMaxCtorTag; decide) (by simp [lkMaxCtorNumObjs])
        (by simp [lkMaxCtorScalarsSize]) hp_ne hp_ns hp_al (by simpa using hal_le) hnone
        (fun _ _ _ => rfl)
        (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hcv.2)
        (by
          have hbEq : bytes (p + 16#64) [kb.toNat.toUInt8] = cell (t := i8) (p + 16#64) kb := by
            rw [univ_bytes_singleton_eq_cell]; congr 1
            apply BitVec.eq_of_toNat_eq
            simp
          simp only [List.length_singleton, array64, sep_emp, hbEq]
          rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide,
            show BitVec.ofNat 64 (8 + 1 * 8 + 1) = 17#64 by decide,
            show 8 + 1 * 8 + 1 = 17 by decide]
          framecalc using hm3)
      exact finish_alloc_ctor_reach hok hp_ne hres.2.1
        ⟨hp_ne, cv, hkb ▸ hres.2.2.1, (lkDecodeDenNz_mono hres.2.1 hcv).2⟩ hres.2.2.2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [add_off_q p 0 8#64 (by decide)] at hm2
      by_cases hle3 : kind.toNat ≤ 3
      · have hule : kind.ule 3#32 = true := by simp [BitVec.ule, hle3]
        dsimp only [kb] at hfin; rw [ite_eq_left hle3] at hfin
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [add_u8_q p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [add_u8_q p 8 16#64 (by decide)] at hm3
          have hq := hfin m3 (by framecalc using hm3); clear hfin hok hoom; sym => fsteps
      · have hule : kind.ule 3#32 = false := by simp [BitVec.ule, hle3]
        dsimp only [kb] at hfin; rw [ite_eq_right hle3] at hfin
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [add_u8_q p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [add_u8_q p 8 16#64 (by decide)] at hm3
          have hq := hfin m3 (by framecalc using hm3); clear hfin hok hoom; sym => fsteps

private theorem lk_cinfo_mk_tag_quot_reach_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ (rt v : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      lkCtor1ReachSpec (fun a b => ∃ qv, a = .quotVal qv ∧ b = .cinfo (.quotInfo qv))
        (rt, v, ()) m Q X →
      Func.wp Γ lk_cinfo_mk_tag.body (rt, 4#32, v, ()) m Q X := by
  rintro rt v m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨qv, rfl, rfl⟩, hval, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  dsimp [lk_cinfo_mk_tag]; unfold Func.wp lk_cinfo_mk_tag_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
      fun p m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        refine lkDecReach_1_wp hDec ?_ hoom
        have hm1' : (w.mem ⋆ R) m1 := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
        exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
    · change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt _ ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 0) ⋆ array64 (p + 8#64) [1#64] ⋆
        region (p + 16#64) (cap - 16) ⋆ _) m1 at hm1
      simp only [array64, sep_emp] at hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm1,
          fun m2 hm2 => ?_⟩
        rw [add_off_q p 0 8#64 (by decide)] at hm2
        have hbag : bagAdd (bagOfPtrList [v]) rest = bagAdd (bagSingle v) rest := by
          funext q; simp [bagOfPtrList, bagAdd, bagSingle, bagEmpty]
        have hres := lkDecodeInv_alloc_ctor (m' := m2) (consumed := [v]) (objs := [v]) (sc := [])
          (tag := 4) (cap := cap) w (hbag ▸ hrl) hnd (hbag ▸ hrc) (by unfold lkMaxCtorTag; decide)
          (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
          hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl)
          (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hval.2)
          (by
            simp only [List.length_singleton, List.length_nil, array64, sep_emp, bytes_nil]
            rw [show BitVec.ofNat 64 (8 + 1 * 8 + 0) = 16#64 by decide,
              show 8 + 1 * 8 + 0 = 16 by decide]
            framecalc using hm2)
        have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1
          ⟨hp_ne, v, hres.2.2.1, (lkDecodeDenNz_mono hres.2.1 hval).2⟩ hres.2.2.2
        clear hok hoom; sym => fsteps

/-! ## 3. Layer-1 `sfCanonΓL1` Lifters -/

theorem sfCanonΓL1_has_level_mk_max_raw_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_max_raw"
      (lkCtor2ReachSpec (fun a b c =>
        ∃ u v, a = .level u ∧ b = .level v ∧ c = .level (.max u v))) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64") rfl
  have hN : List.Sublist [lk_mix_hash] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_mix_hash") rfl
  have hL : List.Sublist [lk_level_mk_data, lk_level_data, lk_level_mk_max_raw] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_level_mk_data" || f.name == "lk_level_data" ||
      f.name == "lk_level_mk_max_raw") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_level_mk_data, lk_level_data] ++ [lk_level_mk_max_raw])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_level_mk_data, lk_level_data]) (f := lk_level_mk_max_raw)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_level_mk_max_raw_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_mk_max_raw_reach_wp _ (sfCanonΓL1_has_level_data ro hnd)
      (sfCanonΓL1_has_dec_reach ro hnd) (sfCanonΓL1_has_mix_hash ro hnd)
      (sfCanonΓL1_has_level_mk_data_q ro hnd) (sfCanonΓL1_has_alloc_ctor_region ro hnd)
      (sfCanonΓL1_has_ctor_set ro hnd) (sfCanonΓL1_has_ctor_set_u64 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_cval_mk_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cval_mk"
      (lkCtor3ReachSpec (fun a b c out =>
        ∃ nm lps ty, a = .name nm ∧ b = .nameList lps ∧ c = .expr ty ∧
          out = .cval ⟨nm, lps, ty⟩)) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" || f.name == "lk_ctor_set") rfl
  have hCore : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hDecl : List.Sublist [lk_cval_mk] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_cval_mk") rfl
  have hSub : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set] ++ [lk_cval_mk])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hDecl (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
    (f := lk_cval_mk) hSub (by t_kernel_rfl) lk_cval_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_cval_mk_reach_wp _ (sfCanonΓL1_has_dec_reach ro hnd)
      (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_ctor_set ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_val_mk_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_val_mk"
      (lkCtor1U32ReachSpec (fun a qk out =>
        ∃ cv, a = .cval cv ∧ out = .quotVal ⟨cv, univDecQuotKindClamp qk.toNat⟩)) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint8") rfl
  have hCore : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8]
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hDecl : List.Sublist [lk_quot_val_mk] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_quot_val_mk") rfl
  have hSub : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8] ++
      [lk_quot_val_mk]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hDecl (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8]) (f := lk_quot_val_mk)
    hSub (by t_kernel_rfl) lk_quot_val_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_quot_val_mk_reach_wp _ (sfCanonΓL1_has_dec_reach ro hnd)
      (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_ctor_set ro hnd)
      (sfCanonΓL1_has_ctor_set_u8 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_cinfo_mk_quot_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_quot"
      (lkCtor1ReachSpec (fun a b => ∃ qv, a = .quotVal qv ∧ b = .cinfo (.quotInfo qv))) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" || f.name == "lk_ctor_set") rfl
  have hCore : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  let S_tag : Spec [i64, i32, i64] [i64] :=
    fun (rt, tag, v, ()) m Q _ => tag = 4#32 ∧
      lkCtor1ReachSpec (fun a b => ∃ qv, a = .quotVal qv ∧ b = .cinfo (.quotInfo qv))
        (rt, v, ()) m Q (fun _ _ _ _ => False)
  have hDecl1 : List.Sublist [lk_cinfo_mk_tag] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_cinfo_mk_tag") rfl
  have hSub1 : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set] ++ [lk_cinfo_mk_tag])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hDecl1 (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hTag : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_tag" S_tag :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
      (f := lk_cinfo_mk_tag) hSub1 (by t_kernel_rfl) lk_cinfo_mk_tag_wf
      (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, h2⟩) (by
        rintro ⟨rt, tag, v, ⟨⟩⟩ m Q ⟨ht, hs⟩; subst ht
        exact lk_cinfo_mk_tag_quot_reach_wp _ (sfCanonΓL1_has_dec_reach ro hnd)
          (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_ctor_set ro hnd)
          rt v m Q _ hs)
  have hDecl : List.Sublist [lk_cinfo_mk_tag, lk_cinfo_mk_quot] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_cinfo_mk_tag" || f.name == "lk_cinfo_mk_quot") rfl
  have hSub2 : List.Sublist ([lk_cinfo_mk_tag] ++ [lk_cinfo_mk_quot]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) hDecl (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_cinfo_mk_tag]) (f := lk_cinfo_mk_quot)
    hSub2 (by t_kernel_rfl) lk_cinfo_mk_quot_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (by
      rintro ⟨rt, v, ⟨⟩⟩ m Q hs
      dsimp [lk_cinfo_mk_quot]; unfold Func.wp lk_cinfo_mk_quot_body
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]; exact ⟨rfl, hs⟩)

end

#assert_std3 lk_level_mk_max_raw_reach_wp
#assert_std3 lk_cval_mk_reach_wp
#assert_std3 lk_quot_val_mk_reach_wp
#assert_std3 sfCanonΓL1_has_level_mk_max_raw_reach
#assert_std3 sfCanonΓL1_has_cval_mk_reach
#assert_std3 sfCanonΓL1_has_quot_val_mk_reach
#assert_std3 sfCanonΓL1_has_cinfo_mk_quot_reach

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeDecl
