/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof of `fill_cfg_words`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
open scoped LeanQbe.T.FC

/-- WP soundness proof for `fill_cfg_words` against `fillCfgWordsSpec`. -/
public theorem fill_cfg_words_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, fillCfgWordsSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ fill_cfg_words_body xs m Q X := by
  rintro ⟨cfg, keyPtr, keyLen, noncePtr, maxOut, withTag, ⟨⟩⟩ m Q X
    ⟨key, nonce, R, hkl, hnl, hfit, hm, hreadK, hreadN, hQ⟩
  dsimp only [Func.wpRoInd, fill_cfg_words_body]
  have hkeyOf : BitVec.ofNat 64 key.length = keyLen := by rw [hkl]; simp
  rcases sep_iff.mp hm with ⟨m0, mR, hu0, hd0, hreg0, hmR⟩
  have hmEq : (region cfg (key.length + (if withTag ≠ 0#32 then 36 else 28)) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨m0, mR, hu0, hd0, hreg0, rfl⟩
  by_cases hwt : withTag ≠ 0#32
  · rw [ite_eq_left hwt] at hfit hmEq
    rw [show key.length + 36 = key.length + (12 + (8 + (8 + 8))) by omega,
      region_split (by omega), region_split (by decide), region_split (by decide),
      region_split (by decide), show cfg + BitVec.ofNat 64 key.length + 12#64 + 8#64 + 8#64 =
        cfg + BitVec.ofNat 64 key.length + 12#64 + 16#64 from by rw [BitVec.add_assoc]; rfl]
      at hmEq
    have hspK : (region cfg key.length ⋆
        (region (cfg + BitVec.ofNat 64 key.length) 12 ⋆
         region (cfg + BitVec.ofNat 64 key.length + 12#64) 8 ⋆
         region (cfg + BitVec.ofNat 64 key.length + 12#64 + 8#64) 8 ⋆
         region (cfg + BitVec.ofNat 64 key.length + 12#64 + 16#64) 8 ⋆ Eq mR)) m := by
      fperm hmEq
    rcases sep_iff.mp hspK with ⟨mk0, mRK, huK, hdK, hregK, hmRK⟩
    have hmKeq : (region cfg key.length ⋆ Eq mRK) m := sep_iff.mpr ⟨mk0, mRK, huK, hdK, hregK, rfl⟩
    have hreadK1 : AeadFrameBytesReadable ro m (Eq mRK) keyPtr key := by
      rcases hreadK with hram | hro
      · exact Or.inl fun mr hmr => hmr ▸ (by
          have hsub0 : ((region (cfg + BitVec.ofNat 64 key.length) 12 ⋆
              region (cfg + BitVec.ofNat 64 key.length + 12#64) 8 ⋆
              region (cfg + BitVec.ofNat 64 key.length + 12#64 + 8#64) 8 ⋆
              region (cfg + BitVec.ofNat 64 key.length + 12#64 + 16#64) 8) ⋆ Eq mR) mRK := by
            fperm hmRK
          rcases sep_iff.mp hsub0 with ⟨ma, _, hua, hda, _, rfl⟩
          rcases hram mR hmR with ⟨R', hsub⟩
          have hj : (Eq ma ⋆ (Eq (key.At keyPtr) ⋆ R')) mRK :=
            sep_iff.mpr ⟨ma, mR, hua, hda, rfl, hsub⟩
          exact ⟨R' ⋆ Eq ma, by fperm hj⟩)
      · exact Or.inr hro
    refine wpRoInd_call_m hCopy (Or.inr (Or.inr ⟨key, Eq mRK, hkl,
      by dsimp only [Arg.val]; rw [← hkl]; exact hmKeq, hreadK1, fun m1 hm1 => ?_⟩))
    dsimp only [Arg.val] at hm1
    have hro1 : m.inter ro.mem = ∅ → m1.inter ro.mem = ∅ := fun hd =>
      region_replace_preserves_ro_disj rfl hmKeq hm1 hd
    have hm1' : (region (cfg + keyLen) 12 ⋆
        (Eq (key.At cfg) ⋆ region (cfg + keyLen + 12#64) 8 ⋆
         region (cfg + keyLen + 12#64 + 8#64) 8 ⋆
         region (cfg + keyLen + 12#64 + 16#64) 8 ⋆ Eq mR)) m1 := by
      have h1 : (Eq (key.At cfg) ⋆
          (region (cfg + BitVec.ofNat 64 key.length) 12 ⋆
           region (cfg + BitVec.ofNat 64 key.length + 12#64) 8 ⋆
           region (cfg + BitVec.ofNat 64 key.length + 12#64 + 8#64) 8 ⋆
           region (cfg + BitVec.ofNat 64 key.length + 12#64 + 16#64) 8 ⋆ Eq mR)) m1 :=
        Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => h ▸ hmRK) hm1
      rw [hkeyOf] at h1; fperm h1
    have hreadN1 : AeadFrameBytesReadable ro m1
        (Eq (key.At cfg) ⋆ region (cfg + keyLen + 12#64) 8 ⋆
         region (cfg + keyLen + 12#64 + 8#64) 8 ⋆
         region (cfg + keyLen + 12#64 + 16#64) 8 ⋆ Eq mR) noncePtr nonce := by
      rcases hreadN with hram | ⟨hdm, hroN⟩
      · exact aeadFrameBytes_weaken_sep (Or.inl fun mr hmr => hmr ▸ hram mR hmR)
      · exact Or.inr ⟨hro1 hdm, hroN⟩
    sym => fsteps_nogrp; tactic =>
      refine wpRoInd_call_m hCopy (Or.inr (Or.inr ⟨nonce, _, hnl,
        by dsimp only [Arg.val]; exact hm1', hreadN1, fun m2 hm2 => ?_⟩))
      dsimp only [Arg.val] at hm2
      have hc0 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
        (by fperm hm2 : (region (cfg + keyLen + 12#64) 8 ⋆ _) m2)
      rw [sep_ex_l] at hc0; obtain ⟨_, hc0⟩ := hc0
      have hc1 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
        (by fperm hc0 : (region (cfg + keyLen + 12#64 + 8#64) 8 ⋆ _) m2)
      rw [sep_ex_l] at hc1; obtain ⟨_, hc1⟩ := hc1
      have hc2 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
        (by fperm hc1 : (region (cfg + keyLen + 12#64 + 16#64) 8 ⋆ _) m2)
      rw [sep_ex_l] at hc2; obtain ⟨_, hc2⟩ := hc2
      sym => fsteps; tactic =>
        rename_i hm_end; have hmo := maxOut.isLt
        rw [FC.cell_i64_eq, FC.cell_i64_eq, FC.cell_i64_eq,
          show cell64 (cfg + keyLen + 12#64) 12#64 =
            Eq ((u64ToLEBytes 12).At (cfg + keyLen + 12#64)) from by
              rw [cell64_to_bytes_eq, ← int_toBytes8_eq_u64ToLE 12 (by decide)],
          show cell64 (cfg + keyLen + 12#64 + 8#64) 16#64 =
            Eq ((u64ToLEBytes 16).At (cfg + keyLen + 12#64 + 8#64)) from by
              rw [cell64_to_bytes_eq, ← int_toBytes8_eq_u64ToLE 16 (by decide)],
          show cell64 (cfg + keyLen + 12#64 + 16#64) maxOut =
            Eq ((u64ToLEBytes maxOut.toNat).At (cfg + keyLen + 12#64 + 16#64)) from by
              rw [cell64_to_bytes_eq, ← int_toBytes8_eq_u64ToLE maxOut.toNat hmo,
                BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hm_end
        have hm1m := sep_bytes_merge (p := cfg) (xs := key) (ys := nonce) (by omega)
          (by rw [hkeyOf]; fperm hm_end)
        have hm2m := sep_bytes_merge (p := cfg) (xs := key ++ nonce)
          (ys := u64ToLEBytes 12) (by simp [hnl, u64ToLEBytes_length]; omega)
          (by simp only [List.length_append, hnl, BitVec.ofNat_add, hkeyOf, ← BitVec.add_assoc]
              fperm hm1m)
        have hm3m := sep_bytes_merge (p := cfg)
          (xs := key ++ nonce ++ u64ToLEBytes 12) (ys := u64ToLEBytes 16)
          (by simp [hnl, u64ToLEBytes_length]; omega)
          (by simp only [List.length_append, hnl, u64ToLEBytes_length, BitVec.ofNat_add,
                hkeyOf, ← BitVec.add_assoc]; fperm hm2m)
        have hm4m := sep_bytes_merge (p := cfg)
          (xs := key ++ nonce ++ u64ToLEBytes 12 ++ u64ToLEBytes 16)
          (ys := u64ToLEBytes maxOut.toNat) (by simp [hnl, u64ToLEBytes_length]; omega)
          (by simp only [List.length_append, hnl, u64ToLEBytes_length, BitVec.ofNat_add,
                hkeyOf, BitVec.add_assoc, show (12#64 : BitVec 64) + (8#64 + 8#64) = 12#64 + 16#64
                  from rfl] at hm3m ⊢; simp only [← BitVec.add_assoc] at hm3m ⊢; fperm hm3m)
        refine Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun x (h : Eq mR x) => by cases h; exact hmR) ?_
        simp only [decide_eq_true hwt, aeadCfgBytes, ↓reduceIte]; fperm hm4m
  · have hwt0 : withTag = 0#32 := Classical.byContradiction hwt
    subst hwt0
    rw [ite_eq_right hwt] at hfit hmEq
    rw [show key.length + 28 = key.length + (12 + (8 + 8)) by omega,
      region_split (by omega), region_split (by decide), region_split (by decide)] at hmEq
    have hspK : (region cfg key.length ⋆
        (region (cfg + BitVec.ofNat 64 key.length) 12 ⋆
         region (cfg + BitVec.ofNat 64 key.length + 12#64) 8 ⋆
         region (cfg + BitVec.ofNat 64 key.length + 12#64 + 8#64) 8 ⋆ Eq mR)) m := by
      fperm hmEq
    rcases sep_iff.mp hspK with ⟨mk0, mRK, huK, hdK, hregK, hmRK⟩
    have hmKeq : (region cfg key.length ⋆ Eq mRK) m := sep_iff.mpr ⟨mk0, mRK, huK, hdK, hregK, rfl⟩
    have hreadK1 : AeadFrameBytesReadable ro m (Eq mRK) keyPtr key := by
      rcases hreadK with hram | hro
      · exact Or.inl fun mr hmr => hmr ▸ (by
          have hsub0 : ((region (cfg + BitVec.ofNat 64 key.length) 12 ⋆
              region (cfg + BitVec.ofNat 64 key.length + 12#64) 8 ⋆
              region (cfg + BitVec.ofNat 64 key.length + 12#64 + 8#64) 8) ⋆ Eq mR) mRK := by
            fperm hmRK
          rcases sep_iff.mp hsub0 with ⟨ma, _, hua, hda, _, rfl⟩
          rcases hram mR hmR with ⟨R', hsub⟩
          have hj : (Eq ma ⋆ (Eq (key.At keyPtr) ⋆ R')) mRK :=
            sep_iff.mpr ⟨ma, mR, hua, hda, rfl, hsub⟩
          exact ⟨R' ⋆ Eq ma, by fperm hj⟩)
      · exact Or.inr hro
    refine wpRoInd_call_m hCopy (Or.inr (Or.inr ⟨key, Eq mRK, hkl,
      by dsimp only [Arg.val]; rw [← hkl]; exact hmKeq, hreadK1, fun m1 hm1 => ?_⟩))
    dsimp only [Arg.val] at hm1
    have hro1 : m.inter ro.mem = ∅ → m1.inter ro.mem = ∅ := fun hd =>
      region_replace_preserves_ro_disj rfl hmKeq hm1 hd
    have hm1' : (region (cfg + keyLen) 12 ⋆
        (Eq (key.At cfg) ⋆ region (cfg + keyLen + 12#64) 8 ⋆
         region (cfg + keyLen + 12#64 + 8#64) 8 ⋆ Eq mR)) m1 := by
      have h1 : (Eq (key.At cfg) ⋆
          (region (cfg + BitVec.ofNat 64 key.length) 12 ⋆
           region (cfg + BitVec.ofNat 64 key.length + 12#64) 8 ⋆
           region (cfg + BitVec.ofNat 64 key.length + 12#64 + 8#64) 8 ⋆ Eq mR)) m1 :=
        Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => h ▸ hmRK) hm1
      rw [hkeyOf] at h1; fperm h1
    have hreadN1 : AeadFrameBytesReadable ro m1
        (Eq (key.At cfg) ⋆ region (cfg + keyLen + 12#64) 8 ⋆
         region (cfg + keyLen + 12#64 + 8#64) 8 ⋆ Eq mR) noncePtr nonce := by
      rcases hreadN with hram | ⟨hdm, hroN⟩
      · exact aeadFrameBytes_weaken_sep (Or.inl fun mr hmr => hmr ▸ hram mR hmR)
      · exact Or.inr ⟨hro1 hdm, hroN⟩
    sym => fsteps_nogrp; tactic =>
      refine wpRoInd_call_m hCopy (Or.inr (Or.inr ⟨nonce, _, hnl,
        by dsimp only [Arg.val]; exact hm1', hreadN1, fun m2 hm2 => ?_⟩))
      dsimp only [Arg.val] at hm2
      have hc0 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
        (by fperm hm2 : (region (cfg + keyLen + 12#64) 8 ⋆ _) m2)
      rw [sep_ex_l] at hc0; obtain ⟨_, hc0⟩ := hc0
      have hc1 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
        (by fperm hc0 : (region (cfg + keyLen + 12#64 + 8#64) 8 ⋆ _) m2)
      rw [sep_ex_l] at hc1; obtain ⟨_, hc1⟩ := hc1
      sym => fsteps; tactic =>
        rename_i hm_end; have hmo := maxOut.isLt
        rw [FC.cell_i64_eq, FC.cell_i64_eq,
          show cell64 (cfg + keyLen + 12#64) 12#64 =
            Eq ((u64ToLEBytes 12).At (cfg + keyLen + 12#64)) from by
              rw [cell64_to_bytes_eq, ← int_toBytes8_eq_u64ToLE 12 (by decide)],
          show cell64 (cfg + keyLen + 12#64 + 8#64) maxOut =
            Eq ((u64ToLEBytes maxOut.toNat).At (cfg + keyLen + 12#64 + 8#64)) from by
              rw [cell64_to_bytes_eq, ← int_toBytes8_eq_u64ToLE maxOut.toNat hmo,
                BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hm_end
        have hm1m := sep_bytes_merge (p := cfg) (xs := key) (ys := nonce) (by omega)
          (by rw [hkeyOf]; fperm hm_end)
        have hm2m := sep_bytes_merge (p := cfg) (xs := key ++ nonce)
          (ys := u64ToLEBytes 12) (by simp [hnl, u64ToLEBytes_length]; omega)
          (by simp only [List.length_append, hnl, BitVec.ofNat_add, hkeyOf, ← BitVec.add_assoc]
              fperm hm1m)
        have hm3m := sep_bytes_merge (p := cfg)
          (xs := key ++ nonce ++ u64ToLEBytes 12) (ys := u64ToLEBytes maxOut.toNat)
          (by simp [hnl, u64ToLEBytes_length]; omega)
          (by simp only [List.length_append, hnl, u64ToLEBytes_length, BitVec.ofNat_add,
                hkeyOf, ← BitVec.add_assoc]; fperm hm2m)
        refine Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun x (h : Eq mR x) => by cases h; exact hmR) ?_
        dsimp only [aeadCfgBytes]; fperm hm3m

#assert_std3 fill_cfg_words_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes
