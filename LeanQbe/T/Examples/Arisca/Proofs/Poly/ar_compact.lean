/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_compact
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_compact` (`Arisca.Proofs.Poly.ar_compact`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

private theorem monoTotalWords_congr {pool1 tm1 pool2 tm2 : List (BitVec 32)} {n : Nat}
    (h : ∀ p < n,
      (pool1.getD (tm1.getD p 0#32).toNat 0#32).toNat =
        (pool2.getD (tm2.getD p 0#32).toNat 0#32).toNat) :
    monoTotalWords pool1 tm1 n = monoTotalWords pool2 tm2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [monoTotalWords_succ, monoTotalWords_succ, ih (fun p hp => h p (Nat.lt_succ_of_lt hp)),
      h n (Nat.lt_succ_self n)]

/-- WP soundness proof for `ar_compact` against `arCompactSpec`. -/
public theorem ar_compact_wp (Γ : T.Env) :
    ∀ xs m Q X, arCompactSpec xs m Q X → Func.wp Γ ar_compact_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1, σ, R,
      hpc, htc, htn_le, htm0_len, htm1_len, hptop_le, hpcap32, hpool0_len, hpool1_len,
      hSlices, hTot, hm, hQ⟩
  let srcPool := if s.pc.toNat = 0 then pool0 else pool1
  let dstPool0 := if s.pc.toNat = 0 then pool1 else pool0
  let srcTm := if s.tc.toNat = 0 then tm0 else tm1
  have hpc_xor : (s.pc ^^^ 1#32).toNat = 1 - s.pc.toNat := by
    rcases bv32_lt2_cases hpc with h | h <;> rw [h] <;> decide
  have hsrcTm_len : s.tcap.toNat ≤ srcTm.length := by dsimp only [srcTm]; split <;> assumption
  have hsrcPool_len : s.pcap.toNat ≤ srcPool.length := by
    dsimp only [srcPool]; split <;> assumption
  have hdstPool_len : s.pcap.toNat ≤ dstPool0.length := by
    dsimp only [dstPool0]; split <;> assumption
  obtain ⟨restT, hm_split, hfoc_all⟩ := tMem_focus_eq s hpc htc tm0 tm1
    ts0 tl0 th0 ts1 tl1 th1 pool0 pool1
  let Rt0 := array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
    array (t := i32) (s.pool.getD (1 - s.pc.toNat) 0#64) dstPool0 ⋆
    array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆ restT ⋆ R
  have hm_arr : (arCtxMem cx s ⋆ Rt0) m := by
    rw [hm_split] at hm; exact sep_cast hm (by dsimp only [Rt0]; ac_rfl)
  have hl_s : ArCtxLengthsOk s := (sep_pure_l.mp hm_arr).1
  have hpool_pc : s.pool[s.pc.toNat]'(by rw [hl_s.pool]; exact hpc) =
      s.pool.getD s.pc.toNat 0#64 :=
    (getD_eq_getElem s.pool 0#64 (by rw [hl_s.pool]; exact hpc)).symm
  have hlt_xor : (s.pc ^^^ 1#32).toNat < 2 := by rw [hpc_xor]; omega
  have hpool_xor : s.pool[(s.pc ^^^ 1#32).toNat]'(by rw [hl_s.pool]; exact hlt_xor) =
      s.pool.getD (1 - s.pc.toNat) 0#64 := by
    rw [← getD_eq_getElem s.pool 0#64 (by rw [hl_s.pool]; exact hlt_xor), hpc_xor]
  have htm_tc : s.tm[s.tc.toNat]'(by rw [hl_s.tm]; exact htc) =
      s.tm.getD s.tc.toNat 0#64 := (getD_eq_getElem s.tm 0#64 (by rw [hl_s.tm]; exact htc)).symm
  ar_hsteps
  refine wp_loop_group (fun rem ⟨k, i, ⟨⟩⟩ m' => ∃ (tmCur dstCur : List (BitVec 32)),
      tmCur.length = srcTm.length ∧ dstCur.length = dstPool0.length ∧
      i.toNat ≤ s.tn.toNat ∧
      k.toNat = monoTotalWords srcPool srcTm i.toNat ∧
      k.toNat ≤ s.pcap.toNat ∧
      rem = s.tn.toNat - i.toNat ∧
      (∀ p < i.toNat,
        symListAt dstCur (tmCur.getD p 0#32).toNat = symListAt srcPool (srcTm.getD p 0#32).toNat ∧
        MonoSliceOk dstCur (tmCur.getD p 0#32).toNat k.toNat ∧
        (dstCur.getD (tmCur.getD p 0#32).toNat 0#32).toNat =
          (srcPool.getD (srcTm.getD p 0#32).toNat 0#32).toNat) ∧
      (∀ p, i.toNat ≤ p → tmCur.getD p 0#32 = srcTm.getD p 0#32) ∧
      (arCtxMem cx s ⋆
        array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
        array (t := i32) (s.pool.getD (1 - s.pc.toNat) 0#64) dstCur ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmCur ⋆ restT ⋆ R) m')
    ?_ ?_
  · intro J rem ⟨k, i, ⟨⟩⟩ m' hrec ⟨tmCur, dstCur, htmL, hdstL, hi_le, hk_eq, hk_cap, hrem,
      hPref, hTail, hm'⟩
    let Rtm := arCtxMem cx s ⋆ array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
      array (t := i32) (s.pool.getD (1 - s.pc.toNat) 0#64) dstCur ⋆ restT ⋆ R
    ar_hsteps
    · -- Loop body: `i < s.tn`
      have hi_lt : i.toNat < s.tn.toNat := hc
      have hi_tm : i.toNat < tmCur.length := by omega
      have hsrcTm_i : srcTm.getD i.toNat 0#32 = tmCur[i.toNat]'hi_tm := by
        rw [← getD_eq_getElem tmCur 0#32 hi_tm, hTail i.toNat (le_refl _)]
      let mOff := (srcTm.getD i.toNat 0#32).toNat
      have hmSlice := hSlices i.toNat hi_lt
      have hm0_lt : mOff < srcPool.length := hmSlice.1
      have hmSlice_tot : monoTotalWords srcPool srcTm (i.toNat + 1) ≤ s.pcap.toNat := by
        have hmono : ∀ n, i.toNat + 1 ≤ n → monoTotalWords srcPool srcTm (i.toNat + 1) ≤
            monoTotalWords srcPool srcTm n := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ih =>
            by_cases he : i.toNat + 1 = n + 1
            · rw [he]; exact le_refl _
            · rw [monoTotalWords_succ (n := n)]
              exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
        exact Nat.le_trans (hmono s.tn.toNat hi_lt) hTot
      have hk_len_cap : k.toNat + ((srcPool.getD mOff 0#32).toNat + 1) ≤ s.pcap.toNat := by
        rw [hk_eq, ← monoTotalWords_succ]; exact hmSlice_tot
      let Rsrc := arCtxMem cx s ⋆ array (t := i32) (s.pool.getD (1 - s.pc.toNat) 0#64) dstCur ⋆
        array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmCur ⋆ restT ⋆ R
      try ar_hsteps
      · exact wp_load_arr32_idx (base := s.tm.getD s.tc.toNat 0#64) (off := 0) (i := i)
          (R := Rtm) (by rw [htm_tc]; simp) (by simpa using hi_tm)
          (sep_cast hm' (by dsimp only [Rtm]; ac_rfl)) (by
          rw [show tmCur[0 + i.toNat]'(by simpa using hi_tm) = srcTm.getD i.toNat 0#32 from by
            simp [← hsrcTm_i]]
          have hm0_nat : (BitVec.setWidth 64 (srcTm.getD i.toNat 0#32)).toNat = mOff := by
            have hlt64 : (srcTm.getD i.toNat 0#32).toNat < 2 ^ 64 := by
              have := (srcTm.getD i.toNat 0#32).isLt; omega
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
          try ar_hsteps
          · exact wp_load_arr32_abs (base := s.pool.getD s.pc.toNat 0#64) (xs := srcPool)
              (i := BitVec.setWidth 64 (srcTm.getD i.toNat 0#32)) (R := Rsrc)
              (by rw [hpool_pc]; simp) (by rw [hm0_nat]; exact hm0_lt)
              (sep_cast hm' (by dsimp only [Rsrc]; ac_rfl)) (by
              let len := srcPool[(BitVec.setWidth 64 (srcTm.getD i.toNat 0#32)).toNat]'(by
                rw [hm0_nat]; exact hm0_lt)
              have hlen_eq : len.toNat = (srcPool.getD mOff 0#32).toNat := by
                dsimp only [len]
                simp only [hm0_nat]
                exact congrArg BitVec.toNat (getD_eq_getElem srcPool 0#32 hm0_lt).symm
              ar_hsteps
              refine wp_loop_group (fun jrem ⟨j, ⟨⟩⟩ m'' => ∃ dstIn : List (BitVec 32),
                  dstIn.length = dstCur.length ∧
                  j.toNat ≤ len.toNat + 1 ∧
                  jrem = len.toNat + 1 - j.toNat ∧
                  (∀ q < k.toNat, dstIn.getD q 0#32 = dstCur.getD q 0#32) ∧
                  (∀ t < j.toNat, dstIn.getD (k.toNat + t) 0#32 = srcPool.getD (mOff + t) 0#32) ∧
                  (arCtxMem cx s ⋆
                    array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
                    array (t := i32) (s.pool.getD (1 - s.pc.toNat) 0#64) dstIn ⋆
                    array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmCur ⋆ restT ⋆ R) m'')
                ?_ ?_
              · intro J2 jrem ⟨j, ⟨⟩⟩ m'' hrec2
                  ⟨dstIn, hdstIn_len, hj_le, hjrem, hOld, hCopied, hm''⟩
                let Rsrc2 := arCtxMem cx s ⋆
                  array (t := i32) (s.pool.getD (1 - s.pc.toNat) 0#64) dstIn ⋆
                  array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmCur ⋆ restT ⋆ R
                let Rdst2 := arCtxMem cx s ⋆
                  array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
                  array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmCur ⋆ restT ⋆ R
                let Rtm2 := arCtxMem cx s ⋆
                  array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
                  array (t := i32) (s.pool.getD (1 - s.pc.toNat) 0#64) dstIn ⋆ restT ⋆ R
                ar_hsteps
                · -- Inner loop step: `j <= len`
                  have hj_le_len : j.toNat ≤ len.toNat := hc
                  have hm_j : mOff + j.toNat < srcPool.length := by
                    have hm2 : mOff + 1 + (srcPool.getD mOff 0#32).toNat ≤ srcPool.length :=
                      hmSlice.2
                    rw [← hlen_eq] at hm2
                    omega
                  have hd_kj : k.toNat + j.toNat < dstIn.length := by omega
                  have hkj_nat : (k + BitVec.setWidth 64 j).toNat = k.toNat + j.toNat := by
                    have h2 : (2 ^ 32 : Nat) ≤ 2 ^ 64 := by decide
                    rw [BitVec.toNat_add, BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (by have := j.isLt; omega), Nat.mod_eq_of_lt (by omega)]
                  have hjp1 : (j + 1#32).toNat = j.toNat + 1 := by
                    have := len.isLt
                    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega : j.toNat + 1 < 2 ^ 32)]
                  try ar_hsteps
                  · exact wp_load_arr32_idx (base := s.pool.getD s.pc.toNat 0#64) (off := mOff)
                      (i := j) (R := Rsrc2)
                      (by
                        rw [hpool_pc]
                        apply BitVec.eq_of_toNat_eq
                        simp [mOff, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
                          BitVec.toNat_ofNat, Nat.mul_comm _ 4])
                      hm_j (sep_cast hm'' (by dsimp only [Rsrc2]; ac_rfl)) (by
                      try ar_hsteps
                      refine wp_store_arr32_abs (base := s.pool.getD (1 - s.pc.toNat) 0#64)
                        (idx := k + BitVec.setWidth 64 j) (R := Rdst2)
                        (val := srcPool[mOff + j.toNat]'hm_j)
                        rfl (by
                          rw [show s.pool[(s.pc ^^^ 1).toNat]'(by rw [hl_s.pool]; exact hlt_xor) =
                            s.pool.getD (1 - s.pc.toNat) 0#64 from hpool_xor]; rfl)
                        (by rw [hkj_nat]; exact hd_kj)
                        (sep_cast hm'' (by dsimp only [Rdst2]; ac_rfl)) (fun m3 hm3 => ?_)
                      ar_hsteps
                      refine hrec2 (len.toNat + 1 - (j + 1#32).toNat)
                        (j + 1#32, ⟨⟩) m3 (by omega)
                        ⟨dstIn.set (k + BitVec.setWidth 64 j).toNat (srcPool[mOff + j.toNat]'hm_j),
                          by simp [hdstIn_len], by omega, rfl, fun q hq => ?_, fun t ht => ?_,
                          sep_cast hm3 (by dsimp only [Rdst2]; ac_rfl)⟩
                      · rw [getD_set_eq dstIn 0#32 _ (by rw [hkj_nat]; exact hd_kj)]
                        simp only [hkj_nat, show q ≠ k.toNat + j.toNat by omega, ↓reduceIte]
                        exact hOld q hq
                      · rw [getD_set_eq dstIn 0#32 _ (by rw [hkj_nat]; exact hd_kj), hkj_nat]
                        by_cases htj : t = j.toNat
                        · subst htj; simp only [↓reduceIte]
                          exact (getD_eq_getElem srcPool 0#32 hm_j).symm
                        · simp only [show k.toNat + t ≠ k.toNat + j.toNat by omega, ↓reduceIte]
                          exact hCopied t (by omega))
                · -- Inner loop done: `j = len + 1`
                  have hj_eq : j.toNat = len.toNat + 1 := by
                    have hlt : (srcPool.getD mOff 0#32).toNat < j.toNat := by
                      rw [getD_eq_getElem srcPool 0#32 hm0_lt]; dsimp only [mOff]; omega
                    omega
                  have hk32 : (k.setWidth 32).toNat = k.toNat := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk_cap hpcap32)]
                  have hkn_add : (k + BitVec.setWidth 64 len + 1#64).toNat =
                      k.toNat + len.toNat + 1 := by
                    have hb : k.toNat + len.toNat + 1 ≤ s.pcap.toNat := by
                      have hkl := hk_len_cap; rw [← hlen_eq] at hkl; omega
                    have := len.isLt; have := s.pcap.isLt
                    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega : len.toNat < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : k.toNat + len.toNat < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : k.toNat + len.toNat + 1 < 2 ^ 64)]
                  have hip1 : (i + 1#32).toNat = i.toNat + 1 := by
                    have := s.tn.isLt
                    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 32)]
                  try ar_hsteps
                  refine wp_store_arr32_idx (base := s.tm.getD s.tc.toNat 0#64) (idx := i)
                    (R := Rtm2) (val := k.setWidth 32) rfl
                    (by rw [htm_tc]; simp) hi_tm
                    (sep_cast hm'' (by dsimp only [Rtm2]; ac_rfl)) (fun m3 hm3 => ?_)
                  ar_hsteps
                  refine hrec (s.tn.toNat - (i + 1#32).toNat)
                    (k + BitVec.setWidth 64 len + 1#64, i + 1#32, ⟨⟩) m3 (by omega)
                    ⟨tmCur.set i.toNat (k.setWidth 32), dstIn, by simp [htmL],
                      hdstIn_len.trans hdstL, by omega,
                      by rw [hip1, monoTotalWords_succ, hkn_add, hk_eq, ← hlen_eq, Nat.add_assoc],
                      by omega, rfl, fun p hp => ?_, fun p hp => ?_,
                      sep_cast hm3 (by dsimp only [Rtm2]; ac_rfl)⟩
                  · rw [getD_set_eq tmCur 0#32 (k.setWidth 32) hi_tm]
                    by_cases hpi : p = i.toNat
                    · subst hpi; simp only [↓reduceIte, hk32]
                      have hdst_k : dstIn.getD k.toNat 0#32 = len := by
                        have h0 := hCopied 0 (by omega)
                        simp only [Nat.add_zero] at h0
                        rw [h0, getD_eq_getElem srcPool 0#32 hm0_lt]
                        dsimp only [len]; simp only [hm0_nat]
                      refine ⟨?_, ⟨by omega, by rw [hdst_k, hkn_add]; omega⟩,
                        by rw [hdst_k, hlen_eq]⟩
                      simp only [symListAt, hdst_k, hlen_eq]
                      apply List.map_congr_left
                      intro t ht; rw [List.mem_range] at ht
                      rw [show k.toNat + 1 + t = k.toNat + (1 + t) by omega,
                        hCopied (1 + t) (by omega), show mOff + (1 + t) = mOff + 1 + t by omega]
                    · simp only [hpi, ↓reduceIte]
                      obtain ⟨hsym, ⟨hpm1, hpm2⟩, hlenp⟩ := hPref p (by omega)
                      have hkeep : ∀ t ≤ (dstCur.getD (tmCur.getD p 0#32).toNat 0#32).toNat,
                          dstIn.getD ((tmCur.getD p 0#32).toNat + t) 0#32 =
                            dstCur.getD ((tmCur.getD p 0#32).toNat + t) 0#32 :=
                        fun t ht => hOld _ (by omega)
                      have hkeep0 := hkeep 0 (Nat.zero_le _); rw [Nat.add_zero] at hkeep0
                      refine ⟨?_, ⟨by omega, by rw [hkeep0]; omega⟩, by rw [hkeep0]; exact hlenp⟩
                      rw [← hsym]; simp only [symListAt, hkeep0]
                      apply List.map_congr_left
                      intro t ht; rw [List.mem_range] at ht
                      rw [show (tmCur.getD p 0#32).toNat + 1 + t =
                        (tmCur.getD p 0#32).toNat + (1 + t) by omega, hkeep (1 + t) (by omega)]
                  · rw [getD_set_eq tmCur 0#32 (k.setWidth 32) hi_tm]
                    simp only [show p ≠ i.toNat by omega, ↓reduceIte]
                    exact hTail p (by omega)
              · intro J2 hJ2
                ar_hsteps
                exact hJ2 (len.toNat + 1 - 0) (0#32, ⟨⟩) m'
                  ⟨dstCur, rfl, Nat.zero_le _, by simp, fun q hq => rfl,
                    fun t ht => by rw [show (0#32 : BitVec 32).toNat = 0 from rfl] at ht; omega,
                    hm'⟩))
    · -- Exit loop: `i == tn`
      have hi_eq : i.toNat = s.tn.toNat := by
        have := BitVec.not_lt.mp hc; omega
      ar_hsteps
      let s' : ArCtxState := { s with pc := s.pc ^^^ 1#32, ptop := k }
      have hfoc2 := hfoc_all s' rfl rfl rfl rfl rfl tmCur dstCur htmL hdstL
      let tm0' := if s.tc.toNat = 0 then tmCur else tm0
      let tm1' := if s.tc.toNat = 0 then tm1 else tmCur
      let pool0' := if s.pc.toNat = 0 then pool0 else dstCur
      let pool1' := if s.pc.toNat = 0 then dstCur else pool1
      have hdst_eq : (if s.pc.toNat = 0 then pool1' else pool0') = dstCur := by
        dsimp only [pool0', pool1']; by_cases h : s.pc.toNat = 0 <;> simp [h]
      have htm_eq : (if s.tc.toNat = 0 then tm0' else tm1') = tmCur := by
        dsimp only [tm0', tm1']; by_cases h : s.tc.toNat = 0 <;> simp [h]
      refine hQ s' tm0' tm1' pool0' pool1' _ hpc_xor rfl (by rw [hk_eq, hi_eq]) hk_cap
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp only [tm0', srcTm] at htmL ⊢; by_cases h : s.tc.toNat = 0 <;> simp [h, htmL]
      · dsimp only [tm1', srcTm] at htmL ⊢; by_cases h : s.tc.toNat = 0 <;> simp [h, htmL]
      · dsimp only [pool0', dstPool0] at hdstL ⊢; by_cases h : s.pc.toNat = 0 <;> simp [h, hdstL]
      · dsimp only [pool1', dstPool0] at hdstL ⊢; by_cases h : s.pc.toNat = 0 <;> simp [h, hdstL]
      · dsimp only [pool0', pool1']; by_cases h : s.pc.toNat = 0 <;> simp [h]
      · dsimp only [tm0', tm1']; by_cases h : s.tc.toNat = 0 <;> simp [h]
      · intro p hp
        rw [hdst_eq, htm_eq]
        obtain ⟨hsym, hok, _⟩ := hPref p (by omega)
        exact ⟨hsym, hok.1, by simpa [s'] using hok.2⟩
      · rw [hdst_eq, htm_eq,
          monoTotalWords_congr (pool1 := dstCur) (tm1 := tmCur) (pool2 := srcPool) (tm2 := srcTm)
            (n := s.tn.toNat) (fun p hp => (hPref p (by omega)).2.2),
          ← hi_eq, ← hk_eq]
      · rw [hdst_eq, htm_eq]
        exact polyEval_congr_symListAt s.modW σ dstCur tmCur srcPool srcTm _ _ s.tn.toNat
          (fun p hp => (hPref p (by omega)).1)
      · dsimp only [tm0', tm1', pool0', pool1']
        rw [hfoc2]; exact sep_cast ‹_› (by ac_rfl)
  · intro J hJ
    ar_hsteps
    exact hJ s.tn.toNat (0#64, 0#32, ⟨⟩) m
      ⟨srcTm, dstPool0, rfl, rfl, Nat.zero_le _, rfl, Nat.zero_le _, by simp,
        fun p hp => by rw [show (0#32 : BitVec 32).toNat = 0 from rfl] at hp; omega,
        fun p _ => rfl, sep_cast hm_arr (by dsimp only [Rt0]; ac_rfl)⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
