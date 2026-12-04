/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Inv
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence Feature-ID Extraction WP Proofs (`WpExtractFid`)

Canonical `Func.wp` proofs for `kissat_congruence_extract_and_clause` and
`kissat_congruence_extract_gates`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Congruence

open Std.Sat
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
open Kraken.Bedrock2.Test

open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Congruence.CongTactics

private theorem andExtract_litNeg_invol (x : Nat) : litNeg (litNeg x) = x := by
  unfold litNeg; rw [Nat.xor_assoc, show 1 ^^^ 1 = 0 from rfl, Nat.xor_zero]

public theorem andExtract_not_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < 2 * n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  rw [bv32_xor1_eq_litNeg]; exact bv32_xor1_lt_even hx

private theorem idx_get_eq {α : Type _} {l : List α} {i1 i2 : Nat}
    (h1 : i1 < l.length) (h2 : i2 < l.length) (hi : i1 = i2) : l[i1] = l[i2] := by
  subst hi; rfl

public abbrev aeMem (c : FullCfg) (s : FullState) (tmp : List (BitVec 32)) (lm : List (BitVec 8))
    (mclr wsort scr : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (FullMem c { s with
    core := { s.core with tmp := tmp, lit_mark := lm, min_clr := mclr },
    scratch := { s.scratch with wsort := wsort, scratch_buf := scr } } ⋆ R) m

public abbrev aeMarkInv (c : FullCfg) (ws2 : List (BitVec 32)) (usz : Nat)
    (lm : List (BitVec 8)) : Prop :=
  ∀ l, l < 2 * c.max_vars → lm[l]?.getD 0#8 ≠ 0#8 →
    ∃ k, k < usz ∧ l = litNeg (ws2[k]?.getD 0#32).toNat

public abbrev aeBit1Pre (c : FullCfg) (ws2 : List (BitVec 32)) (m : Nat)
    (lm : List (BitVec 8)) : Prop :=
  (∀ j, j < m → lm[litNeg (ws2[j]?.getD 0#32).toNat]?.getD 0#8 = 1#8) ∧
  (∀ l, l < 2 * c.max_vars → lm[l]?.getD 0#8 = 0#8 ∨ lm[l]?.getD 0#8 = 1#8)

public abbrev aeBit0Ok (c : FullCfg) (ws2 : List (BitVec 32)) (usz : Nat)
    (lm : List (BitVec 8)) : Prop :=
  aeMarkInv c ws2 usz lm ∧
  (∀ k, k < usz → (lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
  (∀ l, l < 2 * c.max_vars → (lm[l]?.getD 0#8 &&& 4#8) = 0#8)

public abbrev aeCandsOk (ws2 cands : List (BitVec 32)) (usz ncand : Nat) : Prop :=
  ∀ q, q < ncand → ∃ idx, idx < usz ∧ cands[q]? = some (ws2[idx]?.getD 0#32)

public abbrev aeSurvOk (ws2 surv : List (BitVec 32)) (usz sn : Nat) : Prop :=
  ∀ r, r < sn → ∃ k, k < usz ∧ (surv[r]?.getD 0#32).toNat = litNeg (ws2[k]?.getD 0#32).toNat

public abbrev aeStateInv (maxA : Nat) (c : FullCfg) (F_cur : List (List Nat)) (s : FullState)
    (usz ncand : Nat) (g_len g_cap : BitVec 64) (R : Mem 64 → Prop) (g_cur : BitVec 64)
    (sn ci : BitVec 32) (tmp : List (BitVec 32)) (lm : List (BitVec 8))
    (mclr wsort scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  g_len.toNat ≤ g_cur.toNat ∧ g_cur.toNat ≤ g_cap.toNat ∧
  sn.toNat ≤ usz - 1 ∧ tmp.length = c.max_vars ∧ lm.length = 2 * c.max_vars ∧
  mclr.length = c.max_vars ∧ wsort.length = 2 * c.max_vars ∧ scr.length = c.scratch_cap ∧
  (∀ idx, idx < g_len.toNat → scr[idx]? = s.scratch.scratch_buf[idx]?) ∧
  (∀ idx, g_cap.toNat ≤ idx → scr[idx]? = s.scratch.scratch_buf[idx]?) ∧
  CongGateSeqOk maxA F_cur s.core.cur_vars scr g_cur.toNat 0 ∧
  aeCandsOk s.scratch.work_stk2 tmp usz ncand ∧ aeBit0Ok c s.scratch.work_stk2 usz lm ∧
  (ci = 0#32 → sn = 0#32 ∧
    ∀ k, k < usz → lm[litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8) ∧
  aeSurvOk s.scratch.work_stk2 mclr usz sn.toNat ∧ aeMem c s tmp lm mclr wsort scr R m

@[expose] public def andExtractMarkGood (lm : List (BitVec 8)) (ws2 : List (BitVec 32))
    (k : Nat) : Bool :=
  (lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 2#8) != 0#8

private def andExtractSeenGood (lm : List (BitVec 8)) (ws2 : List (BitVec 32)) (k : Nat) :
    Bool :=
  (lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 4#8) != 0#8

public abbrev aeScanInv (c : FullCfg) (F_cur : List (List Nat)) (s : FullState) (usz isel : Nat)
    (lhs : BitVec 32) (tmp mclr wsort scr : List (BitVec 32)) (R : Mem 64 → Prop)
    (sn : BitVec 32) (lmw : List (BitVec 8)) (mw : Mem 64) : Prop :=
  lmw.length = 2 * c.max_vars ∧ mclr.length = c.max_vars ∧ aeBit0Ok c s.scratch.work_stk2 usz lmw ∧
  aeSurvOk s.scratch.work_stk2 mclr usz sn.toNat ∧
  sn.toNat = (List.range usz).countP (fun k =>
    decide (k ≠ isel) && andExtractMarkGood lmw s.scratch.work_stk2 k) ∧
  (∀ k, k < usz → k ≠ isel → andExtractMarkGood lmw s.scratch.work_stk2 k = true →
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lhs.toNat, litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat])) ∧
  aeMem c s tmp lmw mclr wsort scr R mw

private abbrev aeScanKInv (c : FullCfg) (F_cur : List (List Nat)) (s : FullState) (usz isel : Nat)
    (lhs : BitVec 32) (tmp mclr _wsort scr : List (BitVec 32)) (R : Mem 64 → Prop)
    (seen_n : BitVec 32) (lmw : List (BitVec 8)) (wsortw : List (BitVec 32)) (mw : Mem 64) : Prop :=
  lmw.length = 2 * c.max_vars ∧ wsortw.length = 2 * c.max_vars ∧
  aeMarkInv c s.scratch.work_stk2 usz lmw ∧
  (∀ k, k < usz → (lmw[litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
  (∀ l, l < 2 * c.max_vars → (lmw[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
    ∃ r, r < seen_n.toNat ∧ (wsortw[r]?.getD 0#32).toNat = l) ∧
  aeSurvOk s.scratch.work_stk2 wsortw usz seen_n.toNat ∧
  seen_n.toNat = (List.range usz).countP (fun k =>
    decide (k ≠ isel) && andExtractSeenGood lmw s.scratch.work_stk2 k) ∧
  (∀ k, k < usz → k ≠ isel → andExtractSeenGood lmw s.scratch.work_stk2 k = true →
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lhs.toNat, litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat])) ∧
  aeMem c s tmp lmw mclr wsortw scr R mw

private abbrev aeGateWriteInv (c : FullCfg) (s : FullState) (usz isel : Nat)
    (g_cur g_cap : BitVec 64) (csel mword : BitVec 32) (scr2 : List (BitVec 32))
    (tmp : List (BitVec 32)) (lmw : List (BitVec 8)) (mclr wsort : List (BitVec 32))
    (R : Mem 64 → Prop) (oi k : BitVec 32) (mk : Mem 64) : Prop :=
  k.toNat ≤ usz ∧ oi.toNat = (if k.toNat ≤ isel then k.toNat else k.toNat - 1) ∧
  ∃ scrk : List (BitVec 32), scrk.length = c.scratch_cap ∧
    (∀ idx, idx < g_cur.toNat → scrk[idx]? = scr2[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scrk[idx]? = scr2[idx]?) ∧
    scrk[g_cur.toNat]? = some csel ∧ scrk[g_cur.toNat + 1]? = some mword ∧
    (∀ j, j < k.toNat → j ≠ isel → litNeg (s.scratch.work_stk2[j]?.getD 0#32).toNat ∈
      List.map BitVec.toNat (List.take oi.toNat (List.drop (g_cur.toNat + 2) scrk))) ∧
    (∀ t, t < oi.toNat → ∃ j, j < k.toNat ∧ j ≠ isel ∧
      scrk[g_cur.toNat + 2 + t]? = some (s.scratch.work_stk2[j]?.getD 0#32 ^^^ 1#32)) ∧
    aeMem c s tmp lmw mclr wsort scrk R mk

public theorem andExtract_fullDenseInvW {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState}
    (hd : FullDenseInvW c F0 F_cur s) {tmp' : List (BitVec 32)} {lm' : List (BitVec 8)}
    {mclr' wsort' scr' : List (BitVec 32)} (rsz' : BitVec 64)
    (htmp : tmp'.length = c.max_vars) (hlm : lm'.length = 2 * c.max_vars)
    (hmclr : mclr'.length = c.max_vars) (hws : wsort'.length = 2 * c.max_vars)
    (hscr : scr'.length = c.scratch_cap)
    (hclr : ∀ l, l < 2 * c.max_vars → lm'[l]?.getD 0#8 = 0#8) :
    FullDenseInvW c F0 F_cur
      { s with
        core := { s.core with tmp := tmp', lit_mark := lm', min_clr := mclr' },
        scratch := { s.scratch with wsort := wsort', scratch_buf := scr', res_sz := rsz' } } := by
  have hd1 := fullDenseInvW_with_scr (fullDenseInvW_with_rsz hd rsz') hscr
  rcases hd1 with ⟨hl1, hw1, hm1, hn1, he1, hc1, hd_mode⟩
  have hw' : FullWitnessInv c F0 F_cur
      { s.core with tmp := tmp', lit_mark := lm', min_clr := mclr' } :=
    { hw1 with
      arena := { hw1.arena with len_ok := hw1.arena.len_ok }
      watches := hw1.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
      bcp_ok := hw1.bcp_ok.with_eq rfl rfl rfl rfl rfl rfl }
  let hc := hl1.core_ok
  refine ⟨⟨⟨hc.vals_len, hlm, hc.mrk_len, hc.flags_len, hc.lvl_len, hc.rsns_len, hc.trl_len,
      hc.trail_pos_len, htmp, hmclr, hc.frame_trail_len, hc.frame_dec_len, hc.wvec_len,
      hc.repr_len, hc.min_stk_len, hc.arena_len_arr, hc.wstk_len_arr, hc.cur_vars_ge,
      hc.cur_vars_le, hc.arena_len_le, hc.wlen_le, hc.trail_end_le, hc.propagated_le,
      hc.tmp_len_le, hc.min_clr_len_le⟩,
    { hl1.scratch_ok with wsort_len := hws }⟩, hw', ⟨hm1.1, hclr⟩,
    fullArenaVarsNodup_of_eq hn1 rfl rfl, fullExtScratchOk_of_eq he1 rfl rfl rfl rfl,
    hc1, hd_mode⟩
private theorem andExtract_countP_inc {n i k : Nat} {f g : Nat → Bool}
    (hk : k < n) (hki : k ≠ i) (hf : f k = false) (hg : g k = true)
    (hother : ∀ j, j < n → j ≠ k → g j = f j) :
    (List.range n).countP (fun j => decide (j ≠ i) && g j) =
      (List.range n).countP (fun j => decide (j ≠ i) && f j) + 1 := by
  induction n with
  | zero => simp at hk
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_cons,
      List.countP_cons, List.countP_nil, List.countP_nil]
    by_cases hkm : k = m
    · subst hkm
      have heq : List.countP (fun j => decide (j ≠ i) && g j) (List.range k) =
          List.countP (fun j => decide (j ≠ i) && f j) (List.range k) := by
        apply List.countP_congr; intro j hj
        have hjk : j ≠ k := Nat.ne_of_lt (List.mem_range.mp hj)
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [hother j (Nat.lt_succ_of_lt (List.mem_range.mp hj)) hjk]
      rw [heq]; simp [hki, hf, hg]
    · have hk' : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      have ih' := ih hk' (fun j hj hjk => hother j (Nat.lt_succ_of_lt hj) hjk)
      have hmn := hother m (Nat.lt_succ_self m) (Ne.symm hkm)
      simp only [hmn]; rw [ih']; omega

public theorem andExtract_countP_le_excl (n i : Nat) (f : Nat → Bool) :
    (List.range n).countP (fun j => decide (j ≠ i) && f j) ≤ if i < n then n - 1 else n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    by_cases hmi : m = i
    · subst hmi
      rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl m))] at ih
      have hc0 : (if (decide (m ≠ m) && f m) = true then 1 else 0) = 0 := by simp
      rw [hc0, Nat.add_zero]
      rw [ite_eq_left_iff.mpr (fun h => absurd (Nat.lt_succ_self m) h), Nat.add_sub_cancel]
      exact ih
    · by_cases him : i < m
      · have hlt : i < m + 1 := Nat.lt_succ_of_lt him
        rw [ite_eq_left_iff.mpr (fun h => absurd him h)] at ih
        rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
        have hc1 : (if (decide (m ≠ i) && f m) = true then 1 else 0) ≤ 1 := by
          split <;> omega
        omega
      · have hn : ¬ i < m + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h him)] at ih
        rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
        have hc1 : (if (decide (m ≠ i) && f m) = true then 1 else 0) ≤ 1 := by
          split <;> omega
        omega

private theorem andExtract_countP_full {n i : Nat} {f : Nat → Bool}
    (hi : i < n) (hcnt : (List.range n).countP (fun j => decide (j ≠ i) && f j) = n - 1) :
    ∀ k, k < n → k ≠ i → f k = true := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil] at hcnt
    have hle := andExtract_countP_le_excl m i f
    intro k hk hki
    by_cases hmi : m = i
    · subst hmi
      rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl m))] at hle
      have hc0 : (if (decide (m ≠ m) && f m) = true then 1 else 0) = 0 := by simp
      rw [hc0, Nat.add_zero] at hcnt
      have hkm : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki
      have hall : (List.range m).countP (fun j => decide (j ≠ m) && f j) =
          (List.range m).length := by simpa [List.length_range] using hcnt
      have hmem := (List.countP_eq_length.mp hall) k (List.mem_range.mpr hkm)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
      exact hmem.2
    · have him : i < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (Ne.symm hmi)
      rw [ite_eq_left_iff.mpr (fun h => absurd him h)] at hle
      have hfm : f m = true := by
        cases hfv : f m
        · exfalso
          have hc0 : (if (decide (m ≠ i) && f m) = true then 1 else 0) = 0 := by simp [hfv]
          rw [hc0] at hcnt; omega
        · rfl
      have hc1 : (if (decide (m ≠ i) && f m) = true then 1 else 0) = 1 := by simp [hmi, hfm]
      have hsub : (List.range m).countP (fun j => decide (j ≠ i) && f j) = m - 1 := by
        rw [hc1] at hcnt; omega
      by_cases hkm : k = m
      · subst hkm; exact hfm
      · exact ih him hsub k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm) hki

private theorem andExtract_dense_slice_ok {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState}
    (hd : FullDenseInvW c F0 F_cur s) {l : Nat} (hl : l < 2 * s.core.cur_vars) :
    (if s.core.dense_mode = 0#64 then
      WatchSliceOk F_cur s.core l (fullWatchOffCore s.core l) (fullWatchSizeCore s.core l)
    else
      DenseWatchSliceOk F_cur s.core l (fullWatchOffCore s.core l)
        (fullWatchSizeCore s.core l)) := by
  have hw := hd.2.1.watches
  unfold ModeWatchesInv at hw
  have hdm : s.core.dense_mode ≠ 0#64 := hd.2.2.2.2.2.2
  rw [ite_eq_right_iff.mpr (fun h => absurd h hdm)] at hw ⊢
  exact hw.slices l hl

private theorem andExtract_mword_ok {usz : BitVec 32} (h3 : 3 ≤ usz.toNat)
    (hmax : usz.toNat - 1 ≤ congAndArityMax) :
    let rhs := usz - 1#32
    let mword := if rhs.ule 64#32 then rhs else (3#32 <<< 28) ||| rhs
    congGateArity mword = usz.toNat - 1 ∧
      ((mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
       (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword) := by
  intro rhs mword
  have h1 : rhs.toNat = usz.toNat - 1 := by dsimp only [rhs]; bv_omega
  have hbd : rhs.toNat ≤ 1000000 := by
    have : congAndArityMax = 1000000 := rfl
    omega
  by_cases h64 : rhs.ule 64#32 = true
  · have hle : rhs.toNat ≤ 64 := by simpa [BitVec.ule] using h64
    have hm : mword = rhs := by simp [mword, h64]
    have hs : rhs >>> 28 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
    have hand : rhs &&& 255#32 = rhs := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (255#32).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    have har : congGateArity mword = usz.toNat - 1 := by
      rw [hm, congGateArity_of_ne3 (by rw [hs]; decide), hand, h1]
    exact ⟨har, Or.inl ⟨by rw [hm, hs]; rfl, by omega, by omega⟩⟩
  · have hgt : 64 < rhs.toNat := by
      have hf : rhs.ule 64#32 = false := Bool.eq_false_iff.mpr h64
      simpa [BitVec.ule] using hf
    have hm : mword = (3#32 <<< 28) ||| rhs := by simp [mword, h64]
    have hlt28 : rhs.toNat < 2 ^ 28 := by omega
    have hbit_rhs : ∀ k, 28 ≤ k → rhs.getLsbD k = false := fun k hk =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt28 (Nat.pow_le_pow_right (by omega) hk))
    have hsh3 : ∀ x : Fin 4,
        (3#32 <<< 28 : BitVec 32).getLsbD (x.val + 28) = (3#32).getLsbD x.val := by
      decide
    have hsh0 : ∀ x : Fin 28, (3#32 <<< 28 : BitVec 32).getLsbD x.val = false := by decide
    have hs : mword >>> 28 = 3#32 := by
      rw [hm]; apply BitVec.eq_of_getLsbD_eq; intro k hk32
      rw [BitVec.getLsbD_ushiftRight]
      by_cases hk4 : k < 4
      · rw [BitVec.getLsbD_or, hbit_rhs _ (by omega), Bool.or_false]
        have q := hsh3 ⟨k, hk4⟩; rwa [Nat.add_comm] at q
      · rw [BitVec.getLsbD_or, hbit_rhs _ (by omega), Bool.or_false]
        have hge : (3#32 <<< 28 : BitVec 32).getLsbD (28 + k) = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hge]; symm
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (3#32).toNat < 2 ^ 4)
          (Nat.pow_le_pow_right (by omega) (by omega)))
    have hand : mword &&& 268435455#32 = rhs := by
      rw [hm]; apply BitVec.eq_of_getLsbD_eq; intro k hk32
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
      by_cases hk28 : k < 28
      · have hm1 : (268435455#32 : BitVec 32).getLsbD k = true := by
          change (2 ^ 28 - 1).testBit k = true
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk28
        rw [hsh0 ⟨k, hk28⟩, hm1, Bool.false_or, Bool.and_true]
      · have hm0 : (268435455#32 : BitVec 32).getLsbD k = false := by
          change (2 ^ 28 - 1).testBit k = false
          rw [Nat.testBit_two_pow_sub_one]; simp; omega
        rw [hbit_rhs _ (by omega), hm0, Bool.and_false]
    have har : congGateArity mword = usz.toNat - 1 := by
      rw [congGateArity_of_eq3 hs, hand, h1]
    exact ⟨har, Or.inr ⟨by rw [hs]; rfl, by omega⟩⟩

private theorem andExtract_mword_no_flag {usz : BitVec 32} (h3 : 3 ≤ usz.toNat)
    (hmax : usz.toNat - 1 ≤ congAndArityMax) :
    let rhs := usz - 1#32
    let mword := if rhs.ule 64#32 then rhs else (3#32 <<< 28) ||| rhs
    (mword &&& 0x08000000#32) = 0#32 := by
  intro rhs mword
  rw [show congAndArityMax = 1000000 from rfl] at hmax
  have h1 : rhs.toNat = usz.toNat - 1 := by dsimp only [rhs]; bv_omega
  have hbit : rhs.getLsbD 27 = false := Nat.testBit_lt_two_pow (by omega : rhs.toNat < 2 ^ 27)
  have hk_m : ∀ k < 32, k ≠ 27 → (0x08000000#32 : BitVec 32).getLsbD k = false := by decide
  have hm : mword = rhs ∨ mword = (3#32 <<< 28) ||| rhs := by
    dsimp only [mword]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  apply BitVec.eq_of_getLsbD_eq; intro k hk32
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hk27 : k = 27
  · subst hk27
    have h27 : mword.getLsbD 27 = false := by
      rcases hm with hm' | hm' <;> rw [hm']
      · exact hbit
      · rw [BitVec.getLsbD_or, hbit, Bool.or_false]; decide
    rw [h27, Bool.false_and]
  · simp [hk_m k hk32 hk27]

private theorem andExtract_andGateDef {F_cur : List (List Nat)}
    {ws2 : List (BitVec 32)} {usz isel : Nat} (hisel : isel < usz)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (List.map (fun j => (ws2[j]?.getD 0#32).toNat) (List.range usz))))
    (hm2 : ∀ k, k < usz → k ≠ isel →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [litNeg (ws2[isel]?.getD 0#32).toNat,
                    litNeg (ws2[k]?.getD 0#32).toNat]))
    {rhs : List Nat}
    (hrhs_mem : ∀ x, x ∈ rhs ↔ ∃ k, k < usz ∧ k ≠ isel ∧ x = litNeg (ws2[k]?.getD 0#32).toNat) :
    AndGateDef (cnfOfClauses F_cur) (ws2[isel]?.getD 0#32).toNat rhs := by
  refine ⟨?_, ?_⟩
  · apply entails_perm_clause _ hent
    intro lit hlit; rw [List.mem_map] at hlit
    rcases hlit with ⟨k, hk, rfl⟩; rw [List.mem_range] at hk
    by_cases hki : k = isel
    · subst hki; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨litNeg (ws2[k]?.getD 0#32).toNat, (hrhs_mem _).mpr ⟨k, hk, hki, rfl⟩,
          andExtract_litNeg_invol _⟩)
  · intro x hx; rcases (hrhs_mem x).mp hx with ⟨k, hk, hki, rfl⟩; exact hm2 k hk hki

private theorem andExtract_markInv_set {c : FullCfg} {ws2 : List (BitVec 32)}
    {usz idx k : Nat} {lm : List (BitVec 8)} (hinv : aeMarkInv c ws2 usz lm)
    (hk_usz : k < usz) (hidx : idx = litNeg (ws2[k]?.getD 0#32).toNat) (v : BitVec 8) :
    aeMarkInv c ws2 usz (lm.set idx v) := by
  subst hidx; intro l hl hne
  by_cases hlk : l = litNeg (ws2[k]?.getD 0#32).toNat
  · exact ⟨k, hk_usz, hlk⟩
  · rw [List.getElem?_set_ne (Ne.symm hlk)] at hne; exact hinv l hl hne

public theorem andExtract_cleanup_clear {c : FullCfg} {ws2 : List (BitVec 32)}
    {usz : Nat} {lm : List (BitVec 8)} (hinv : aeMarkInv c ws2 usz lm)
    (hdone : ∀ k, k < usz → lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 = 0#8) :
    ∀ l, l < 2 * c.max_vars → lm[l]?.getD 0#8 = 0#8 := by
  intro l hl; by_cases h0 : lm[l]?.getD 0#8 = 0#8
  · exact h0
  · rcases hinv l hl h0 with ⟨k, hk, hlk⟩; subst hlk; exact absurd (hdone k hk) h0

public theorem andExtract_clear_step {c : FullCfg} {ws2 : List (BitVec 32)}
    {usz k idx : Nat} {lm : List (BitVec 8)} (hk : k < usz)
    (hnd : ∀ j, j < usz → ∀ j2, j2 < usz → j ≠ j2 →
      (ws2[j]?.getD 0#32).toNat ≠ (ws2[j2]?.getD 0#32).toNat)
    (hnot_eq : idx = litNeg (ws2[k]?.getD 0#32).toNat) (hnot_lt : idx < lm.length)
    (hclr_k : ∀ j, j < k → lm[litNeg (ws2[j]?.getD 0#32).toNat]?.getD 0#8 = 0#8)
    (hinv_k : aeMarkInv c ws2 usz lm) :
    (∀ j, j < k + 1 → (lm.set idx 0#8)[litNeg (ws2[j]?.getD 0#32).toNat]?.getD 0#8 = 0#8) ∧
      aeMarkInv c ws2 usz (lm.set idx 0#8) := by
  subst hnot_eq; refine ⟨fun j hj => ?_, fun l hl hne => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      rw [List.getElem?_eq_getElem (by simp [hnot_lt]), Option.getD_some, List.getElem_set_self]
    · have hne : litNeg (ws2[j]?.getD 0#32).toNat ≠ litNeg (ws2[k]?.getD 0#32).toNat := by
        intro heq; have := congrArg litNeg heq
        rw [andExtract_litNeg_invol, andExtract_litNeg_invol] at this
        exact hnd j (by omega) k hk hjk this
      rw [List.getElem?_set_ne (Ne.symm hne)]; exact hclr_k j (by omega)
  · by_cases hlk : l = litNeg (ws2[k]?.getD 0#32).toNat
    · subst hlk
      rw [List.getElem?_eq_getElem (by simp [hnot_lt]),
        Option.getD_some, List.getElem_set_self] at hne
      exact absurd rfl hne
    · rw [List.getElem?_set_ne (Ne.symm hlk)] at hne; exact hinv_k l hl hne

private theorem andExtract_clear_bit1_step {c : FullCfg} {ws2 : List (BitVec 32)}
    {usz k idx : Nat} {lm : List (BitVec 8)} (hk : k < usz)
    (hnd : ∀ j, j < usz → ∀ j2, j2 < usz → j ≠ j2 →
      (ws2[j]?.getD 0#32).toNat ≠ (ws2[j2]?.getD 0#32).toNat)
    (hnot_eq : idx = litNeg (ws2[k]?.getD 0#32).toNat) (hnot_lt : idx < lm.length)
    (hclr : ∀ j, j < k → (lm[litNeg (ws2[j]?.getD 0#32).toNat]?.getD 0#8 &&& 2#8) = 0#8)
    (hinv : aeMarkInv c ws2 usz lm) {v : BitVec 8} (hv : v &&& 2#8 = 0#8) :
    (∀ j, j < k + 1 → ((lm.set idx v)[litNeg (ws2[j]?.getD 0#32).toNat]?.getD 0#8 &&& 2#8) = 0#8) ∧
      aeMarkInv c ws2 usz (lm.set idx v) := by
  refine ⟨fun j hj => ?_, andExtract_markInv_set hinv hk hnot_eq v⟩
  by_cases hjk : j = k
  · subst hjk; subst hnot_eq
    rw [List.getElem?_eq_getElem (by simp [hnot_lt]),
      Option.getD_some, List.getElem_set_self]; exact hv
  · have hne : litNeg (ws2[j]?.getD 0#32).toNat ≠ litNeg (ws2[k]?.getD 0#32).toNat := by
      intro heq; have := congrArg litNeg heq
      rw [andExtract_litNeg_invol, andExtract_litNeg_invol] at this
      exact hnd j (by omega) k hk hjk this
    rw [hnot_eq, List.getElem?_set_ne (Ne.symm hne)]; exact hclr j (by omega)

private theorem andExtract_bit1_of_mask3 : ∀ x : BitVec 8, x &&& 3#8 = 1#8 →
    (x &&& 2#8 != 0#8) = false ∧ ((x ||| 2#8) &&& 2#8 != 0#8) = true := by
  decide

private theorem andExtract_scan_step {c : FullCfg} {F_cur : List (List Nat)}
    {ws2 : List (BitVec 32)} {usz isel : Nat} (hisel : isel < usz)
    (hnd : ∀ j, j < usz → ∀ j2, j2 < usz → j ≠ j2 →
      (ws2[j]?.getD 0#32).toNat ≠ (ws2[j2]?.getD 0#32).toNat)
    {lmw : List (BitVec 8)} (hlmw : lmw.length = 2 * c.max_vars)
    (hinvw : aeMarkInv c ws2 usz lmw) {mcnt : BitVec 32}
    (hcntw : mcnt.toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && andExtractMarkGood lmw ws2 k))
    {lhs other : BitVec 32} (hlhs_eq : lhs = (ws2[isel]?.getD 0#32) ^^^ 1#32)
    (hot_lt : other.toNat < 2 * c.max_vars) (hot_ne : other ≠ lhs)
    (hot_lm : (BitVec.setWidth 64 other).toNat < lmw.length)
    (hmk3 : lmw[(BitVec.setWidth 64 other).toNat]'hot_lm &&& 3#8 = 1#8)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause (cnfClause [lhs.toNat, other.toNat]))
    (hentw : ∀ k, k < usz → k ≠ isel → andExtractMarkGood lmw ws2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (ws2[k]?.getD 0#32).toNat])) :
    let new_v := lmw[(BitVec.setWidth 64 other).toNat]'hot_lm ||| 2#8
    let lmw' := lmw.set (BitVec.setWidth 64 other).toNat new_v
    aeMarkInv c ws2 usz lmw' ∧
    (mcnt.toNat + 1 = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && andExtractMarkGood lmw' ws2 k)) ∧
    (∀ k, k < usz → k ≠ isel → andExtractMarkGood lmw' ws2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (ws2[k]?.getD 0#32).toNat])) := by
  intro new_v lmw'
  have hz : (BitVec.setWidth 64 other).toNat = other.toNat := bv_zext32_toNat other
  have hot_len : other.toNat < lmw.length := by rw [hlmw]; exact hot_lt
  have hget_eq : lmw[(BitVec.setWidth 64 other).toNat]'hot_lm = lmw[other.toNat]'hot_len :=
    idx_get_eq hot_lm hot_len hz
  have hmk_nz : lmw[other.toNat]?.getD 0#8 ≠ 0#8 := by
    intro h0; rw [List.getElem?_eq_getElem hot_len, Option.getD_some] at h0
    rw [hget_eq, h0] at hmk3; simp at hmk3
  rcases hinvw other.toNat hot_lt hmk_nz with ⟨kw, hkw_lt, hkw_eq⟩
  have hkw_ne : kw ≠ isel := by
    intro heq; subst heq; apply hot_ne; apply BitVec.eq_of_toNat_eq
    rw [hkw_eq, hlhs_eq, bv32_xor1_eq_litNeg]
  have hgood_f : andExtractMarkGood lmw ws2 kw = false := by
    dsimp only [andExtractMarkGood]; rw [← hkw_eq]
    rw [List.getElem?_eq_getElem hot_len, Option.getD_some]
    exact (andExtract_bit1_of_mask3 _ (hget_eq ▸ hmk3)).1
  have hinc := andExtract_countP_inc (n := usz) (i := isel) (k := kw)
    (g := andExtractMarkGood lmw' ws2) hkw_lt hkw_ne hgood_f ?_ (fun j hj hjk => ?_)
  · refine ⟨andExtract_markInv_set hinvw hkw_lt (by rw [hz, hkw_eq]) new_v,
      by rw [hcntw, hinc], fun k hk hki hg => ?_⟩
    by_cases hkk : k = kw
    · subst hkk; rw [← hkw_eq]; exact hent_bin
    · apply hentw k hk hki
      have hne2 : litNeg (ws2[k]?.getD 0#32).toNat ≠ other.toNat := by
        rw [hkw_eq]; intro heq; have := congrArg litNeg heq
        rw [andExtract_litNeg_invol, andExtract_litNeg_invol] at this
        exact hnd k hk kw hkw_lt hkk this
      dsimp only [andExtractMarkGood, lmw'] at hg ⊢
      rw [hz, List.getElem?_set_ne hne2.symm] at hg; exact hg
  · dsimp only [andExtractMarkGood]
    rw [← hkw_eq, List.getElem?_eq_getElem (by simp [lmw', hot_len]), Option.getD_some]
    have hget2 : (lmw.set (BitVec.setWidth 64 other).toNat new_v)[other.toNat]'(by
        simp [hot_len]) = new_v := by
      simp [hz]
    change ((lmw.set (BitVec.setWidth 64 other).toNat new_v)[other.toNat]'(by
      simp [hot_len]) &&& 2#8 != 0#8) = true
    rw [hget2]; dsimp only [new_v]; rw [hget_eq]
    exact (andExtract_bit1_of_mask3 _ (hget_eq ▸ hmk3)).2
  · dsimp only [andExtractMarkGood]
    have hne2 : litNeg (ws2[j]?.getD 0#32).toNat ≠ other.toNat := by
      rw [hkw_eq]; intro heq; have := congrArg litNeg heq
      rw [andExtract_litNeg_invol, andExtract_litNeg_invol] at this
      exact hnd j hj kw hkw_lt hjk this
    dsimp only [lmw']; rw [hz, List.getElem?_set_ne hne2.symm]

private theorem andExtract_gateLoop_write_step {c : FullCfg} {s : FullState}
    {usz isel g_cap_n : Nat} {g_cur : BitVec 64} {csel mword oi k5 : BitVec 32}
    {scr2 scrk : List (BitVec 32)}
    (hk5_lt : k5.toNat < usz) (hisel_lt : isel < usz) (husz_bd : usz ≤ 2 ^ 31)
    (hne_nat : k5.toNat ≠ isel)
    (hoi : oi.toNat = if k5.toNat ≤ isel then k5.toNat else k5.toNat - 1)
    (hscrk : scrk.length = c.scratch_cap)
    (hg_room : g_cur.toNat + 2 + (usz - 1) ≤ g_cap_n) (hg_cap : g_cap_n ≤ c.scratch_cap)
    (hk5_ws2 : k5.toNat < s.scratch.work_stk2.length)
    (hpk : ∀ idx, idx < g_cur.toNat → scrk[idx]? = scr2[idx]?)
    (hgk0 : scrk[g_cur.toNat]? = some csel) (hgk1 : scrk[g_cur.toNat + 1]? = some mword)
    (hk_has : ∀ j, j < k5.toNat → j ≠ isel →
      litNeg (s.scratch.work_stk2[j]?.getD 0#32).toNat ∈
        List.map BitVec.toNat (List.take oi.toNat (List.drop (g_cur.toNat + 2) scrk)))
    (hk_mem : ∀ t, t < oi.toNat → ∃ j, j < k5.toNat ∧ j ≠ isel ∧
      scrk[g_cur.toNat + 2 + t]? = some (s.scratch.work_stk2[j]?.getD 0#32 ^^^ 1#32))
    (hidx_eq : (g_cur + 2#64 + BitVec.setWidth 64 oi).toNat = g_cur.toNat + 2 + oi.toNat)
    (hpre_hi : ∀ idx, g_cap_n ≤ idx → scrk[idx]? = scr2[idx]?) :
    let wlit := s.scratch.work_stk2[k5.toNat]'hk5_ws2 ^^^ 1#32
    let scrk' := scrk.set (g_cur + 2#64 + BitVec.setWidth 64 oi).toNat wlit
    (oi + 1#32).toNat = (if k5.toNat + 1 ≤ isel then k5.toNat + 1 else k5.toNat) ∧
    scrk'.length = c.scratch_cap ∧
    (∀ idx, idx < g_cur.toNat → scrk'[idx]? = scr2[idx]?) ∧
    (∀ idx, g_cap_n ≤ idx → scrk'[idx]? = scr2[idx]?) ∧
    scrk'[g_cur.toNat]? = some csel ∧ scrk'[g_cur.toNat + 1]? = some mword ∧
    (∀ j, j < k5.toNat + 1 → j ≠ isel →
      litNeg (s.scratch.work_stk2[j]?.getD 0#32).toNat ∈
        List.map BitVec.toNat (List.take (oi + 1#32).toNat (List.drop (g_cur.toNat + 2) scrk'))) ∧
    (∀ t, t < (oi + 1#32).toNat → ∃ j, j < k5.toNat + 1 ∧ j ≠ isel ∧
      scrk'[g_cur.toNat + 2 + t]? = some (s.scratch.work_stk2[j]?.getD 0#32 ^^^ 1#32)) := by
  intro wlit scrk'
  have hoi_lt : oi.toNat < usz - 1 := by rw [hoi]; split <;> omega
  have hoi_u32 : oi.toNat + 1 < 2 ^ 32 := by omega
  have hoi1 : (oi + 1#32).toNat = oi.toNat + 1 := bv32_add1_lt_of hoi_u32
  refine ⟨by rw [hoi1, hoi]; split <;> split <;> omega, by simp [scrk', hscrk],
    fun idx hi => by rw [List.getElem?_set_ne (by rw [hidx_eq]; omega)]; exact hpk idx hi,
    fun idx hi => by rw [List.getElem?_set_ne (by rw [hidx_eq]; omega)]; exact hpre_hi idx hi,
    by rw [List.getElem?_set_ne (by rw [hidx_eq]; omega)]; exact hgk0,
    by rw [List.getElem?_set_ne (by rw [hidx_eq]; omega)]; exact hgk1,
    fun j hj1 hj2 => ?_, fun t ht => ?_⟩
  · have hsub : ∀ z ∈ List.map BitVec.toNat (List.take oi.toNat
        (List.drop (g_cur.toNat + 2) scrk)), z ∈ List.map
        BitVec.toNat (List.take (oi + 1#32).toNat (List.drop (g_cur.toNat + 2) scrk')) := by
      intro z hz; rw [List.mem_map] at hz ⊢; rcases hz with ⟨v, hv, rfl⟩; refine ⟨v, ?_, rfl⟩
      rcases List.mem_iff_getElem.mp hv with ⟨t, ht, rfl⟩
      simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop] at ht ⊢
      have ht_oi : t < oi.toNat := by omega
      have htake : t <
          (List.take (oi + 1#32).toNat (List.drop (g_cur.toNat + 2) scrk')).length := by
        simp [scrk', hscrk, hoi1]; omega
      have hget : (List.take (oi + 1#32).toNat (List.drop (g_cur.toNat + 2) scrk'))[t]'htake =
          scrk[g_cur.toNat + 2 + t] := by
        simp only [List.getElem_take, List.getElem_drop, scrk', hidx_eq]
        rw [List.getElem_set_ne (by omega)]
      rw [← hget]; exact List.getElem_mem _
    by_cases hjk : j = k5.toNat
    · subst hjk
      have htake : oi.toNat <
          (List.take (oi + 1#32).toNat (List.drop (g_cur.toNat + 2) scrk')).length := by
        simp [scrk', hscrk, hoi1]; omega
      have hget : (List.take (oi + 1#32).toNat
          (List.drop (g_cur.toNat + 2) scrk'))[oi.toNat]'htake = wlit := by
        simp only [List.getElem_take, List.getElem_drop, scrk', hidx_eq]
        rw [List.getElem_set_self]
      rw [List.mem_map]; refine ⟨wlit, by rw [← hget]; exact List.getElem_mem _, ?_⟩
      dsimp only [wlit]
      rw [bv32_xor1_eq_litNeg, List.getElem?_eq_getElem hk5_ws2, Option.getD_some]
    · exact hsub _ (hk_has j (by omega) hj2)
  · by_cases hto : t = oi.toNat
    · subst hto; refine ⟨k5.toNat, by omega, hne_nat, ?_⟩
      simp only [scrk', hidx_eq]
      rw [List.getElem?_eq_getElem (by simp [hscrk]; omega), List.getElem_set_self]
      dsimp only [wlit]; rw [List.getElem?_eq_getElem hk5_ws2, Option.getD_some]
    · have hto' : t < oi.toNat := by omega
      rcases hk_mem t hto' with ⟨j, hj1, hj2, hsq⟩
      refine ⟨j, by omega, hj2, ?_⟩
      rw [← hsq]; dsimp only [scrk']; rw [hidx_eq]; exact List.getElem?_set_ne (by omega)

private theorem andExtract_gate_post {maxA : Nat} {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} {usz isel : Nat} {g_len g_cur g_cap_n : BitVec 64}
    {mword : BitVec 32} {scr0 scr : List (BitVec 32)}
    (hisel : isel < usz) (hmax : usz - 1 ≤ maxA)
    (hcv : usz ≤ s.core.cur_vars) (hg_le : g_len.toNat ≤ g_cur.toNat)
    (hg_room : g_cur.toNat + 2 + (usz - 1) ≤ g_cap_n.toNat) (hg_cap : g_cap_n.toNat ≤ c.scratch_cap)
    (hscr : scr.length = c.scratch_cap)
    (hws2_lt : ∀ j, j < usz → (s.scratch.work_stk2[j]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause (List.map
      (fun j => (s.scratch.work_stk2[j]?.getD 0#32).toNat) (List.range usz))))
    (hm2 : ∀ k, k < usz → k ≠ isel → (cnfOfClauses F_cur).EntailsClause (cnfClause
      [litNeg (s.scratch.work_stk2[isel]?.getD 0#32).toNat,
       litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]))
    (har : congGateArity mword = usz - 1)
    (htag : (mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
      (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword)
    (hno_flag : (mword &&& 0x08000000#32) = 0#32)
    (hpre0 : ∀ idx, idx < g_len.toNat → scr0[idx]? = s.scratch.scratch_buf[idx]?)
    (hhi0 : ∀ idx, g_cap_n.toNat ≤ idx → scr0[idx]? = s.scratch.scratch_buf[idx]?)
    (hseq0 : CongGateSeqOk maxA F_cur s.core.cur_vars scr0 g_cur.toNat 0)
    (hpre : ∀ idx, idx < g_cur.toNat → scr[idx]? = scr0[idx]?)
    (hhi : ∀ idx, g_cap_n.toNat ≤ idx → scr[idx]? = scr0[idx]?)
    (hg0 : scr[g_cur.toNat]? = some (s.scratch.work_stk2[isel]?.getD 0#32))
    (hg1 : scr[g_cur.toNat + 1]? = some mword)
    (hrhs_has : ∀ j, j < usz → j ≠ isel → litNeg (s.scratch.work_stk2[j]?.getD 0#32).toNat ∈
      List.map BitVec.toNat (List.take (usz - 1) (List.drop (g_cur.toNat + 2) scr)))
    (hrhs_mem : ∀ t, t < usz - 1 → ∃ j, j < usz ∧ j ≠ isel ∧
      scr[g_cur.toNat + 2 + t]? = some (s.scratch.work_stk2[j]?.getD 0#32 ^^^ 1#32)) :
    (∀ idx, idx < g_len.toNat → scr[idx]? = s.scratch.scratch_buf[idx]?) ∧
    (∀ idx, g_cap_n.toNat ≤ idx → scr[idx]? = s.scratch.scratch_buf[idx]?) ∧
    CongGateSeqOk maxA F_cur s.core.cur_vars scr (g_cur.toNat + 2 + (usz - 1)) 0 := by
  have hpre_all : ∀ idx, idx < g_len.toNat → scr[idx]? = s.scratch.scratch_buf[idx]? :=
    fun idx hi => (hpre idx (Nat.lt_of_lt_of_le hi hg_le)).trans (hpre0 idx hi)
  have hhi_all : ∀ idx, g_cap_n.toNat ≤ idx → scr[idx]? = s.scratch.scratch_buf[idx]? :=
    fun idx hi => (hhi idx hi).trans (hhi0 idx hi)
  refine ⟨hpre_all, hhi_all, congGateSeqOk_append_gate hpre hseq0 ?_ (by omega)⟩
  have hdrop : List.take (usz - 1) (List.drop (g_cur.toNat + 2) scr) =
      List.map (fun t => scr[g_cur.toNat + 2 + t]?.getD 0#32) (List.range (usz - 1)) := by
    apply List.ext_getElem; simp; omega
    intro t ht1 _; have htu : t < usz - 1 := by simp at ht1; omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hrhs_lt : ∀ t, t < usz - 1 →
      (scr[g_cur.toNat + 2 + t]?.getD 0#32).toNat < 2 * s.core.cur_vars := by
    intro t ht; rcases hrhs_mem t ht with ⟨j, hj, _, hsq⟩
    rw [hsq, Option.getD_some]; exact andExtract_not_lt (hws2_lt j hj)
  have hiff : ∀ x, x ∈ List.map BitVec.toNat
      (List.take (usz - 1) (List.drop (g_cur.toNat + 2) scr)) ↔
      ∃ k, k < usz ∧ k ≠ isel ∧ x = litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat := by
    intro x; constructor
    · intro hx; rw [hdrop, List.mem_map] at hx; rcases hx with ⟨v, hv, rfl⟩
      rw [List.mem_map] at hv; rcases hv with ⟨t, ht, rfl⟩
      rcases hrhs_mem t (List.mem_range.mp ht) with ⟨j, hj, hji, hsq⟩
      exact ⟨j, hj, hji, by rw [hsq, Option.getD_some, bv32_xor1_eq_litNeg]⟩
    · rintro ⟨j, hj, hji, rfl⟩; exact hrhs_has j hj hji
  have hdp_eq := andExtract_andGateDef hisel hent hm2 hiff
  have hstride : congGateStride mword = usz - 1 := by simp [congGateStride, hno_flag, har]
  have hat : CongGateAt maxA F_cur s.core.cur_vars scr (g_cur.toNat + 2 + (usz - 1)) g_cur.toNat :=
    ⟨s.scratch.work_stk2[isel]?.getD 0#32, mword, hg0, hg1, hws2_lt isel hisel,
      ⟨by rw [hstride]; omega, by rw [hstride, har]; omega, by omega, by omega,
      fun hnz => absurd hno_flag hnz, fun k hk => by
        have hgk : g_cur.toNat + 2 + k < scr.length := by omega
        refine ⟨scr[g_cur.toNat + 2 + k], List.getElem?_eq_getElem hgk, ?_⟩
        have q := hrhs_lt k (by rw [← har]; exact hk)
        rwa [List.getElem?_eq_getElem hgk, Option.getD_some] at q,
      Or.inl ⟨htag, by simpa [har] using hdp_eq⟩⟩⟩
  refine CongGateSeqOk.step hat ?_; rw [hg1, Option.getD_some, hstride]; exact CongGateSeqOk.done

public theorem andExtract_not_idx {c : FullCfg} {ws2 : List (BitVec 32)} {usz s_cv : Nat}
    {lm : List (BitVec 8)} {k : BitVec 32}
    (hws2_lt : ∀ j, j < usz → (ws2[j]?.getD 0#32).toNat < 2 * s_cv)
    (hcv_le : s_cv ≤ c.max_vars) (hlml : lm.length = 2 * c.max_vars)
    (hk_nat : k.toNat < usz) (hk_ws2 : k.toNat < ws2.length) :
    let lit := ws2[k.toNat]'hk_ws2 ^^^ 1#32
    lit.toNat < 2 * s_cv ∧ (BitVec.setWidth 64 lit).toNat < lm.length ∧
      (BitVec.setWidth 64 lit).toNat = litNeg (ws2[k.toNat]?.getD 0#32).toNat := by
  intro lit
  have hc_lt : (ws2[k.toNat]'hk_ws2).toNat < 2 * s_cv := by
    have q := hws2_lt k.toNat hk_nat
    rwa [List.getElem?_eq_getElem hk_ws2, Option.getD_some] at q
  have h1 : lit.toNat < 2 * s_cv := andExtract_not_lt hc_lt
  refine ⟨h1, by rw [bv_zext32_toNat, hlml]; omega, ?_⟩
  rw [bv_zext32_toNat, bv32_xor1_eq_litNeg, List.getElem?_eq_getElem hk_ws2, Option.getD_some]

public abbrev aeScanSliceOk (F_cur : List (List Nat)) (s : FullState) (lhs : BitVec 32)
    (widx wend : BitVec 64) : Prop :=
  if s.core.dense_mode = 0#64 then
    WatchSliceOk F_cur s.core lhs.toNat widx.toNat (wend.toNat - widx.toNat)
  else DenseWatchSliceOk F_cur s.core lhs.toNat widx.toNat (wend.toNat - widx.toNat)

public theorem andExtract_wvec_bds {c : FullCfg} {s : FullState}
    (hwvl : s.core.wvec.length = 4 * c.max_vars) (hcv_le : s.core.cur_vars ≤ c.max_vars)
    (hmaxv : c.max_vars < 2 * dimacsBound) {l : BitVec 32} (hl : l.toNat < 2 * s.core.cur_vars) :
    (BitVec.setWidth 64 l <<< 1#64).toNat < s.core.wvec.length ∧
      (BitVec.setWidth 64 l <<< 1#64 + 1#64).toNat < s.core.wvec.length := by
  have hdv : 4 * s.core.cur_vars + 2 < 2 ^ 64 := by unfold dimacsBound at hmaxv; omega
  have h0 : 2 * (BitVec.setWidth 64 l).toNat < 2 ^ 64 := by rw [bv_zext32_toNat]; omega
  have h1 : 2 * (BitVec.setWidth 64 l).toNat + 1 < 2 ^ 64 := by rw [bv_zext32_toNat]; omega
  refine ⟨?_, ?_⟩
  · rw [bv64_shl1_lt h0, bv_zext32_toNat]; omega
  · rw [bv64_shl1_add1_lt h1, bv_zext32_toNat]; omega

public theorem andExtract_scan_bounds {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hd : FullDenseInvW c F0 F_cur s)
    {lhs : BitVec 32} (hlhs_lt : lhs.toNat < 2 * s.core.cur_vars)
    (hw0 : (BitVec.setWidth 64 lhs <<< 1#64).toNat < s.core.wvec.length)
    (hw1 : (BitVec.setWidth 64 lhs <<< 1#64 + 1#64).toNat < s.core.wvec.length) :
    let off64 := BitVec.setWidth 64 (s.core.wvec[(BitVec.setWidth 64 lhs <<< 1#64).toNat]'hw0)
    let wend64 := off64 + BitVec.setWidth 64
      (s.core.wvec[(BitVec.setWidth 64 lhs <<< 1#64 + 1#64).toNat]'hw1)
    off64.toNat ≤ wend64.toNat ∧ wend64.toNat ≤ c.wcap ∧
      aeScanSliceOk F_cur s lhs off64 wend64 := by
  intro off64 wend64
  have hdv : 4 * s.core.cur_vars + 2 < 2 ^ 64 := by
    have := hd.1.core_ok.cur_vars_le; have := c.hmaxv; unfold dimacsBound at *; omega
  have hw_bds := fullWatchBounds_of_dense hd lhs.toNat hlhs_lt
  have h0s : (BitVec.setWidth 64 lhs <<< 1#64).toNat = 2 * lhs.toNat := by
    have h0 : 2 * (BitVec.setWidth 64 lhs).toNat < 2 ^ 64 := by rw [bv_zext32_toNat]; omega
    rw [bv64_shl1_lt h0, bv_zext32_toNat]
  have h1s : (BitVec.setWidth 64 lhs <<< 1#64 + 1#64).toNat = 2 * lhs.toNat + 1 := by
    have h1 : 2 * (BitVec.setWidth 64 lhs).toNat + 1 < 2 ^ 64 := by rw [bv_zext32_toNat]; omega
    rw [bv64_shl1_add1_lt h1, bv_zext32_toNat]
  have hoff_eq : off64.toNat = fullWatchOffCore s.core lhs.toNat := by
    dsimp only [off64]; unfold fullWatchOffCore
    rw [bv_zext32_toNat, ← h0s, List.getElem?_eq_getElem hw0, Option.getD_some]
  have hsz_eq :
      (s.core.wvec[(BitVec.setWidth 64 lhs <<< 1#64 + 1#64).toNat]'hw1).toNat =
        fullWatchSizeCore s.core lhs.toNat := by
    unfold fullWatchSizeCore
    rw [← h1s, List.getElem?_eq_getElem hw1, Option.getD_some]
  have hwcap_lt : c.wcap < 2 * dimacsBound := c.hwcap
  have hwend_eq : wend64.toNat =
      off64.toNat + (s.core.wvec[(BitVec.setWidth 64 lhs <<< 1#64 + 1#64).toNat]'hw1).toNat := by
    dsimp only [wend64]; unfold dimacsBound at hwcap_lt; bv_omega
  have hrem : wend64.toNat - off64.toNat = fullWatchSizeCore s.core lhs.toNat := by
    rw [← hsz_eq]; omega
  refine ⟨by omega, by omega, ?_⟩
  dsimp only [aeScanSliceOk]; rw [hrem, hoff_eq]; exact andExtract_dense_slice_ok hd hlhs_lt

private theorem andExtract_gateLoop_done {maxA : Nat} {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} {usz k5 oi : BitVec 32} {isel : Nat} {g_len g_cur g_cap : BitVec 64}
    {mword : BitVec 32} {scr2 scrk : List (BitVec 32)}
    (hisel_lt : isel < usz.toNat) (husz3 : 3 ≤ usz.toNat)
    (husz_maxA : usz.toNat - 1 ≤ maxA) (husz_cv : usz.toNat ≤ s.core.cur_vars)
    (hg_c1 : g_len.toNat ≤ g_cur.toNat) (hg_room : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ c.scratch_cap) (hscrk : scrk.length = c.scratch_cap)
    (hws2_lt : ∀ j, j < usz.toNat →
      (s.scratch.work_stk2[j]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    (hisel_ws2 : isel < s.scratch.work_stk2.length)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause (List.map
      (fun j => (s.scratch.work_stk2[j]?.getD 0#32).toNat) (List.range usz.toNat))))
    (hall_m2 : ∀ k, k < usz.toNat → k ≠ isel →
      (cnfOfClauses F_cur).EntailsClause (cnfClause
        [litNeg (s.scratch.work_stk2[isel]?.getD 0#32).toNat,
         litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]))
    (hmok1 : congGateArity mword = usz.toNat - 1)
    (hmok2 : (mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
      (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword)
    (hno_flag : (mword &&& 0x08000000#32) = 0#32)
    (hpre2 : ∀ idx, idx < g_len.toNat → scr2[idx]? = s.scratch.scratch_buf[idx]?)
    (hhi2 : ∀ idx, g_cap.toNat ≤ idx → scr2[idx]? = s.scratch.scratch_buf[idx]?)
    (hseq2 : CongGateSeqOk maxA F_cur s.core.cur_vars scr2 g_cur.toNat 0)
    (hpk : ∀ idx, idx < g_cur.toNat → scrk[idx]? = scr2[idx]?)
    (hhi_k : ∀ idx, g_cap.toNat ≤ idx → scrk[idx]? = scr2[idx]?)
    (hgk0 : scrk[g_cur.toNat]? = some (s.scratch.work_stk2[isel]'hisel_ws2))
    (hgk1 : scrk[g_cur.toNat + 1]? = some mword)
    (hk5_eq : k5.toNat = usz.toNat)
    (hoi : oi.toNat = if k5.toNat ≤ isel then k5.toNat else k5.toNat - 1)
    (hk_has : ∀ j, j < k5.toNat → j ≠ isel → litNeg (s.scratch.work_stk2[j]?.getD 0#32).toNat ∈
      List.map BitVec.toNat (List.take oi.toNat (List.drop (g_cur.toNat + 2) scrk)))
    (hk_mem : ∀ t, t < oi.toNat → ∃ j, j < k5.toNat ∧ j ≠ isel ∧
      scrk[g_cur.toNat + 2 + t]? = some (s.scratch.work_stk2[j]?.getD 0#32 ^^^ 1#32)) :
    let g_nx := g_cur + 2#64 + BitVec.setWidth 64 (usz - 1#32)
    g_len.toNat ≤ g_nx.toNat ∧ g_nx.toNat ≤ g_cap.toNat ∧
      (∀ idx, idx < g_len.toNat → scrk[idx]? = s.scratch.scratch_buf[idx]?) ∧
      (∀ idx, g_cap.toNat ≤ idx → scrk[idx]? = s.scratch.scratch_buf[idx]?) ∧
      CongGateSeqOk maxA F_cur s.core.cur_vars scrk g_nx.toNat 0 := by
  intro g_nx
  have hoi_eq : oi.toNat = usz.toNat - 1 := by
    rw [hoi, hk5_eq, ite_eq_right_iff.mpr (fun h => by omega)]
  rw [hk5_eq, hoi_eq] at hk_has hk_mem
  have hgk0' : scrk[g_cur.toNat]? = some (s.scratch.work_stk2[isel]?.getD 0#32) := by
    rw [List.getElem?_eq_getElem hisel_ws2, Option.getD_some]; exact hgk0
  have hpost := andExtract_gate_post hisel_lt husz_maxA husz_cv hg_c1 (by omega) hg_cap hscrk
    hws2_lt hent hall_m2 hmok1 hmok2 hno_flag hpre2 hhi2 hseq2 hpk hhi_k hgk0' hgk1 hk_has hk_mem
  have hg_fin : g_nx.toNat = g_cur.toNat + 2 + (usz.toNat - 1) := by dsimp only [g_nx]; bv_omega
  exact ⟨by omega, by omega, hpost.1, hpost.2.1, hg_fin ▸ hpost.2.2⟩

private abbrev aeGateWriteBody (c : FullCfg) (s : FullState) (isel : Nat) (g_cur g_cap : BitVec 64)
    (csel mword : BitVec 32) (scr2 tmp : List (BitVec 32)) (lmw : List (BitVec 8))
    (mclr wsort : List (BitVec 32)) (R : Mem 64 → Prop) (oi : BitVec 32)
    (kBound : Nat) (mk : Mem 64) : Prop :=
  oi.toNat = (if kBound ≤ isel then kBound else kBound - 1) ∧
  ∃ scrk : List (BitVec 32), scrk.length = c.scratch_cap ∧
    (∀ idx, idx < g_cur.toNat → scrk[idx]? = scr2[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scrk[idx]? = scr2[idx]?) ∧
    scrk[g_cur.toNat]? = some csel ∧ scrk[g_cur.toNat + 1]? = some mword ∧
    (∀ j, j < kBound → j ≠ isel → litNeg (s.scratch.work_stk2[j]?.getD 0#32).toNat ∈
      List.map BitVec.toNat (List.take oi.toNat (List.drop (g_cur.toNat + 2) scrk))) ∧
    (∀ t, t < oi.toNat → ∃ j, j < kBound ∧ j ≠ isel ∧
      scrk[g_cur.toNat + 2 + t]? = some (s.scratch.work_stk2[j]?.getD 0#32 ^^^ 1#32)) ∧
    aeMem c s tmp lmw mclr wsort scrk R mk

public theorem andExtract_all_good_m2 {F_cur : List (List Nat)} {s : FullState}
    {usz isel : Nat} (hisel : isel < usz)
    (good : List (BitVec 8) → List (BitVec 32) → Nat → Bool)
    {lmw : List (BitVec 8)} {lhs : BitVec 32}
    (hlhs : lhs.toNat = litNeg (s.scratch.work_stk2[isel]?.getD 0#32).toNat)
    (hcnt : usz - 1 = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && good lmw s.scratch.work_stk2 k))
    (hentw : ∀ k, k < usz → k ≠ isel → good lmw s.scratch.work_stk2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat])) :
    ∀ k, k < usz → k ≠ isel → (cnfOfClauses F_cur).EntailsClause (cnfClause
      [litNeg (s.scratch.work_stk2[isel]?.getD 0#32).toNat,
       litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]) := fun k hk hki => by
  rw [← hlhs]; exact hentw k hk hki (andExtract_countP_full hisel hcnt.symm k hk hki)

private theorem andExtract_scan_init_mask_ok {c : FullCfg} {F_cur : List (List Nat)}
    {ws2 : List (BitVec 32)} {usz isel s_cv : Nat} (mask : BitVec 8)
    (good : List (BitVec 8) → List (BitVec 32) → Nat → Bool)
    (hgood : ∀ lm k, good lm ws2 k =
      ((lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& mask) != 0#8))
    (hws2_lt : ∀ k, k < usz → (ws2[k]?.getD 0#32).toNat < 2 * s_cv)
    (hle : s_cv ≤ c.max_vars) {lm2 : List (BitVec 8)}
    (hb : ∀ l, l < 2 * c.max_vars → (lm2[l]?.getD 0#8 &&& mask) = 0#8)
    (lhs : BitVec 32) :
    ((0#32 : BitVec 32).toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && good lm2 ws2 k)) ∧
    (∀ k, k < usz → k ≠ isel → good lm2 ws2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (ws2[k]?.getD 0#32).toNat])) := by
  have hcl : ∀ k, k < usz → good lm2 ws2 k = false := fun k hk => by
    have hlt : litNeg (ws2[k]?.getD 0#32).toNat < 2 * c.max_vars :=
      Nat.lt_of_lt_of_le (bv32_xor1_lt_even (hws2_lt k hk)) (by omega)
    rw [hgood, hb _ hlt]; decide
  refine ⟨?_, fun k hk _ hg => by simp [hcl k hk] at hg⟩
  symm; change (List.range usz).countP _ = 0
  rw [List.countP_eq_zero]; intro k hk; simp [hcl k (List.mem_range.mp hk)]

private theorem andExtract_bit0_of_eq1 : ∀ x : BitVec 8, x = 1#8 →
    (3#8 &&& 1#8 = 1#8) ∧ (3#8 &&& 4#8 = 0#8) ∧ (3#8 &&& 2#8 != 0#8) = true := by decide

private theorem andExtract_bit5_of_eq1 : ∀ x : BitVec 8,
    BitVec.setWidth 32 x &&& 5#32 = 1#32 →
    (x &&& 4#8 != 0#8) = false ∧ ((x ||| 4#8) &&& 4#8 != 0#8) = true ∧
    ((x ||| 4#8) &&& 1#8) = x &&& 1#8 := by decide

private theorem andExtract_bit3_mask : ∀ x : BitVec 8,
    ((x &&& 3#8) &&& 1#8) = (x &&& 1#8) ∧ ((x &&& 3#8) &&& 4#8) = 0#8 := by decide

private theorem andExtract_scan_join_step {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} {usz isel : Nat} {lhs : BitVec 32}
    {tmp mclr wsort scr2 : List (BitVec 32)} {R : Mem 64 → Prop} (hisel : isel < usz)
    (hnd : ∀ j, j < usz → ∀ j2, j2 < usz → j ≠ j2 →
      (s.scratch.work_stk2[j]?.getD 0#32).toNat ≠
        (s.scratch.work_stk2[j2]?.getD 0#32).toNat)
    {lmw : List (BitVec 8)} (hlmw : lmw.length = 2 * c.max_vars) (hmclrl : mclr.length = c.max_vars)
    {sn : BitVec 32} (hinvw : aeBit0Ok c s.scratch.work_stk2 usz lmw)
    (hsurvw : aeSurvOk s.scratch.work_stk2 mclr usz sn.toNat)
    (hcntw : sn.toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && andExtractMarkGood lmw s.scratch.work_stk2 k))
    (hlhs_eq : lhs = (s.scratch.work_stk2[isel]?.getD 0#32) ^^^ 1#32)
    (_husz_bd : usz < 2 ^ 31) (_husz_cv : usz ≤ c.max_vars)
    {other : BitVec 32} (hot_lt : other.toNat < 2 * c.max_vars) (hot_ne : other ≠ lhs)
    (hot_lm : (BitVec.setWidth 64 other).toNat < lmw.length)
    (hmk1 : lmw[(BitVec.setWidth 64 other).toNat]'hot_lm = 1#8)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause (cnfClause [lhs.toNat, other.toNat]))
    (hentw : ∀ k, k < usz → k ≠ isel → andExtractMarkGood lmw s.scratch.work_stk2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]))
    {mw : Mem 64}
    (hmw' : aeMem c s tmp (lmw.set (BitVec.setWidth 64 other).toNat 3#8)
      (mclr.set (BitVec.setWidth 64 sn).toNat other) wsort scr2 R mw) :
    (sn.setWidth 64).toNat < mclr.length ∧
    aeScanInv c F_cur s usz isel lhs tmp (mclr.set (BitVec.setWidth 64 sn).toNat other)
      wsort scr2 R (sn + 1#32) (lmw.set (BitVec.setWidth 64 other).toNat 3#8) mw := by
  have hot_lmo : lmw[(BitVec.setWidth 64 other).toNat]'hot_lm &&& 3#8 = 1#8 := by rw [hmk1]; decide
  have hot_val : (lmw[(BitVec.setWidth 64 other).toNat]'hot_lm ||| 2#8) = 3#8 := by
    rw [hmk1]; decide
  have hscan := andExtract_scan_step hisel hnd hlmw hinvw.1 hcntw hlhs_eq hot_lt hot_ne hot_lm
    hot_lmo hent_bin hentw
  rw [hot_val] at hscan
  have hz : (BitVec.setWidth 64 other).toNat = other.toNat := bv_zext32_toNat other
  have hot_len : other.toNat < lmw.length := by rw [hlmw]; exact hot_lt
  have hmk_nz : lmw[other.toNat]?.getD 0#8 ≠ 0#8 := by
    intro h0; rw [List.getElem?_eq_getElem hot_len, Option.getD_some,
      ← idx_get_eq hot_lm hot_len hz, hmk1] at h0; cases h0
  have hot_kw := hinvw.1 other.toNat hot_lt hmk_nz
  have hsn_lt : sn.toNat < usz - 1 := by
    rcases hot_kw with ⟨kw, hkw_lt, hkw_eq⟩
    have hkw_ne : kw ≠ isel := fun heq =>
      hot_ne (BitVec.eq_of_toNat_eq (by rw [hkw_eq, heq, hlhs_eq, bv32_xor1_eq_litNeg]))
    have hle := andExtract_countP_le_excl usz isel
      (andExtractMarkGood (lmw.set (BitVec.setWidth 64 other).toNat 3#8) s.scratch.work_stk2)
    rw [← hscan.2.1] at hle; simp [hisel] at hle; omega
  have hsn_mc : (sn.setWidth 64).toNat < mclr.length := by rw [bv_zext32_toNat, hmclrl]; omega
  have hsn1 : (sn + 1#32).toNat = sn.toNat + 1 := by bv_omega
  refine ⟨hsn_mc, by simp [hlmw], by simp [hmclrl], ⟨hscan.1, ?_, ?_⟩, ?_,
    by rw [hsn1]; exact hscan.2.1, hscan.2.2, hmw'⟩
  · intro k hk
    by_cases hke : litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat =
        (BitVec.setWidth 64 other).toNat
    · rw [hke, List.getElem?_set_self hot_lm, Option.getD_some]; decide
    · rw [List.getElem?_set_ne (Ne.symm hke)]; exact hinvw.2.1 k hk
  · intro l hl
    by_cases hle : l = (BitVec.setWidth 64 other).toNat
    · rw [hle, List.getElem?_set_self hot_lm, Option.getD_some]; decide
    · rw [List.getElem?_set_ne (Ne.symm hle)]; exact hinvw.2.2 l hl
  · intro r hr; rw [hsn1] at hr
    by_cases hrs : r = sn.toNat
    · subst hrs; rw [bv_zext32_toNat, List.getElem?_set_self (by rw [hmclrl]; omega),
        Option.getD_some]; exact hot_kw
    · rw [bv_zext32_toNat, List.getElem?_set_ne (Ne.symm hrs)]; exact hsurvw r (by omega)

private theorem andExtract_scank_join_step {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} {usz isel : Nat} {lhs : BitVec 32}
    {tmp mclr wsortw scr2 : List (BitVec 32)} {R : Mem 64 → Prop} (hisel : isel < usz)
    (hnd : ∀ j, j < usz → ∀ j2, j2 < usz → j ≠ j2 →
      (s.scratch.work_stk2[j]?.getD 0#32).toNat ≠
        (s.scratch.work_stk2[j2]?.getD 0#32).toNat)
    {lmw : List (BitVec 8)} (hlmw : lmw.length = 2 * c.max_vars)
    (hwsl : wsortw.length = 2 * c.max_vars)
    {seen_n : BitVec 32} (hmk : aeMarkInv c s.scratch.work_stk2 usz lmw)
    (hb0 : ∀ k, k < usz → (lmw[litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 &&&
      1#8) = 1#8)
    (hb4 : ∀ l, l < 2 * c.max_vars → (lmw[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, r < seen_n.toNat ∧ (wsortw[r]?.getD 0#32).toNat = l)
    (hseen_ok : aeSurvOk s.scratch.work_stk2 wsortw usz seen_n.toNat)
    (hcntw : seen_n.toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && andExtractSeenGood lmw s.scratch.work_stk2 k))
    (hlhs_eq : lhs = (s.scratch.work_stk2[isel]?.getD 0#32) ^^^ 1#32)
    (_husz_bd : usz < 2 ^ 31) (_husz_cv : usz ≤ c.max_vars)
    {other : BitVec 32} (hot_lt : other.toNat < 2 * c.max_vars) (hot_ne : other ≠ lhs)
    (hot_lm : (BitVec.setWidth 64 other).toNat < lmw.length)
    (hmk5 : BitVec.setWidth 32 (lmw[(BitVec.setWidth 64 other).toNat]'hot_lm) &&& 5#32 = 1#32)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause (cnfClause [lhs.toNat, other.toNat]))
    (hentw : ∀ k, k < usz → k ≠ isel → andExtractSeenGood lmw s.scratch.work_stk2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]))
    {mw : Mem 64}
    (hsn_ws : (seen_n.setWidth 64).toNat < wsortw.length)
    (hmw' : aeMem c s tmp (lmw.set (BitVec.setWidth 64 other).toNat
      (lmw[(BitVec.setWidth 64 other).toNat]'hot_lm ||| 4#8)) mclr
      (wsortw.set (BitVec.setWidth 64 seen_n).toNat other) scr2 R mw) :
    aeScanKInv c F_cur s usz isel lhs tmp mclr wsortw scr2 R (seen_n + 1#32)
      (lmw.set (BitVec.setWidth 64 other).toNat
        (lmw[(BitVec.setWidth 64 other).toNat]'hot_lm ||| 4#8))
      (wsortw.set (BitVec.setWidth 64 seen_n).toNat other) mw := by
  have hz : (BitVec.setWidth 64 other).toNat = other.toNat := bv_zext32_toNat other
  have hot_len : other.toNat < lmw.length := by rw [hlmw]; exact hot_lt
  have hget_eq := idx_get_eq hot_lm hot_len hz
  obtain ⟨hf, ht, hbit0⟩ := andExtract_bit5_of_eq1 _ hmk5
  have hmk_nz : lmw[other.toNat]?.getD 0#8 ≠ 0#8 := by
    intro h0; rw [List.getElem?_eq_getElem hot_len, Option.getD_some] at h0
    rw [hget_eq] at hmk5; rw [h0] at hmk5; revert hmk5; decide
  rcases hmk other.toNat hot_lt hmk_nz with ⟨kw, hkw_lt, hkw_eq⟩
  have hkw_ne : kw ≠ isel := fun heq => hot_ne (BitVec.eq_of_toNat_eq (by
    rw [hkw_eq, heq, hlhs_eq, bv32_xor1_eq_litNeg]))
  have hgood_f : andExtractSeenGood lmw s.scratch.work_stk2 kw = false := by
    dsimp only [andExtractSeenGood]; rw [← hkw_eq, List.getElem?_eq_getElem hot_len,
      Option.getD_some, ← hget_eq]; exact hf
  let new_v := lmw[(BitVec.setWidth 64 other).toNat]'hot_lm ||| 4#8
  let lmw' := lmw.set (BitVec.setWidth 64 other).toNat new_v
  have hinc := andExtract_countP_inc (n := usz) (i := isel) (k := kw)
    (g := andExtractSeenGood lmw' s.scratch.work_stk2) hkw_lt hkw_ne hgood_f (by
      dsimp only [andExtractSeenGood, lmw', new_v]
      rw [← hkw_eq, List.getElem?_eq_getElem (by simp [hot_len]), Option.getD_some]
      have hset : (lmw.set (BitVec.setWidth 64 other).toNat
          (lmw[(BitVec.setWidth 64 other).toNat]'hot_lm ||| 4#8))[other.toNat]'(by
          simp [hot_len]) =
          lmw[(BitVec.setWidth 64 other).toNat]'hot_lm ||| 4#8 := by
        simp [hz]
      rw [hset]; exact ht)
    (fun j hj hjk => by
      have hne2 : litNeg (s.scratch.work_stk2[j]?.getD 0#32).toNat ≠ other.toNat := by
        rw [hkw_eq]; intro heq; have := congrArg litNeg heq
        rw [andExtract_litNeg_invol, andExtract_litNeg_invol] at this
        exact hnd j hj kw hkw_lt hjk this
      dsimp only [andExtractSeenGood, lmw']
      rw [List.getElem?_set_ne (by rw [hz]; exact hne2.symm)])
  have hsn_le : seen_n.toNat + 1 ≤ usz - 1 := by
    have hle := andExtract_countP_le_excl usz isel (andExtractSeenGood lmw' s.scratch.work_stk2)
    rw [hinc, ← hcntw] at hle; simp [hisel] at hle; exact hle
  have hsn1 : (seen_n + 1#32).toNat = seen_n.toNat + 1 := by bv_omega
  refine ⟨by simp [hlmw], by simp [hwsl],
    andExtract_markInv_set hmk hkw_lt (by rw [hz, hkw_eq]) new_v, ?_, ?_, ?_,
    by rw [hsn1, hcntw, hinc], ?_, hmw'⟩
  · intro k hk
    by_cases hke : litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat =
        (BitVec.setWidth 64 other).toNat
    · rw [hke, List.getElem?_set_self hot_lm, Option.getD_some]
      rw [hbit0]; have := hb0 k hk
      rw [hke, List.getElem?_eq_getElem hot_lm, Option.getD_some] at this; exact this
    · rw [List.getElem?_set_ne (Ne.symm hke)]; exact hb0 k hk
  · intro l hl hne
    by_cases hle : l = (BitVec.setWidth 64 other).toNat
    · refine ⟨seen_n.toNat, by rw [hsn1]; omega, ?_⟩
      rw [hle, hz, bv_zext32_toNat,
        List.getElem?_set_self (by rw [bv_zext32_toNat] at hsn_ws; exact hsn_ws),
        Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hle)] at hne
      rcases hb4 l hl hne with ⟨r, hr, hgetr⟩
      refine ⟨r, by rw [hsn1]; omega, ?_⟩
      rw [bv_zext32_toNat, List.getElem?_set_ne (by rw [bv_zext32_toNat] at hsn_ws; omega)]
      exact hgetr
  · intro r hr; rw [hsn1] at hr
    by_cases hrs : r = seen_n.toNat
    · subst hrs; rw [bv_zext32_toNat,
        List.getElem?_set_self (by rw [bv_zext32_toNat] at hsn_ws; exact hsn_ws),
        Option.getD_some]; exact ⟨kw, hkw_lt, hkw_eq⟩
    · rw [bv_zext32_toNat, List.getElem?_set_ne (Ne.symm hrs)]; exact hseen_ok r (by omega)
  · intro k hk hki hg
    by_cases hkk : k = kw
    · subst hkk; rw [← hkw_eq]; exact hent_bin
    · apply hentw k hk hki
      have hne2 : litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat ≠ other.toNat := by
        rw [hkw_eq]; intro heq; have := congrArg litNeg heq
        rw [andExtract_litNeg_invol, andExtract_litNeg_invol] at this
        exact hnd k hk kw hkw_lt hkk this
      unfold andExtractSeenGood at hg ⊢
      rw [List.getElem?_set_ne (by rw [hz]; exact hne2.symm)] at hg; exact hg

private theorem andExtract_mword_scrm1 {c : FullCfg} {g_cur g_cap : BitVec 64}
    {csel mword : BitVec 32} {scr2 scrm : List (BitVec 32)}
    (hs_len : scrm.length = c.scratch_cap)
    (hs_pre : ∀ idx, idx < g_cur.toNat → scrm[idx]? = scr2[idx]?)
    (hs_hi : ∀ idx, g_cap.toNat ≤ idx → scrm[idx]? = scr2[idx]?)
    (hg_cap : (g_cur + 1#64).toNat < g_cap.toNat)
    (hs_g0 : scrm[g_cur.toNat]? = some csel) (hg_scr1 : (g_cur + 1#64).toNat < scrm.length)
    (hg1_eq : (g_cur + 1#64).toNat = g_cur.toNat + 1) :
    let scrm1 := scrm.set (g_cur + 1#64).toNat mword
    scrm1.length = c.scratch_cap ∧
      (∀ idx, idx < g_cur.toNat → scrm1[idx]? = scr2[idx]?) ∧
      (∀ idx, g_cap.toNat ≤ idx → scrm1[idx]? = scr2[idx]?) ∧
      scrm1[g_cur.toNat]? = some csel ∧ scrm1[g_cur.toNat + 1]? = some mword := by
  refine ⟨by simp [hs_len],
    fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hs_pre idx hi,
    fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hs_hi idx hi,
    by rw [List.getElem?_set_ne (by omega)]; exact hs_g0, by
    rw [← hg1_eq, List.getElem?_eq_getElem (by simp [hs_len] at hg_scr1 ⊢; exact hg_scr1),
      List.getElem_set_self]⟩

private theorem andExtract_mword_pre {c : FullCfg} {g_cur g_cap : BitVec 64} {csel : BitVec 32}
    {scr2 : List (BitVec 32)} (hscr2 : scr2.length = c.scratch_cap)
    (hg : g_cur.toNat < scr2.length) (hg_cap : g_cur.toNat < g_cap.toNat) :
    (scr2.set g_cur.toNat csel).length = c.scratch_cap ∧
      (∀ idx, idx < g_cur.toNat → (scr2.set g_cur.toNat csel)[idx]? = scr2[idx]?) ∧
      (∀ idx, g_cap.toNat ≤ idx → (scr2.set g_cur.toNat csel)[idx]? = scr2[idx]?) ∧
      (scr2.set g_cur.toNat csel)[g_cur.toNat]? = some csel :=
  ⟨by simp [hscr2], fun idx hi => by rw [List.getElem?_set_ne (by omega)],
   fun idx hi => by rw [List.getElem?_set_ne (by omega)],
   by rw [List.getElem?_eq_getElem (by simp [hscr2] at hg ⊢; exact hg), List.getElem_set_self]⟩

public abbrev aeScanOuterInv (c : FullCfg) (F_cur : List (List Nat)) (s : FullState)
    (usz isel : Nat) (lhs : BitVec 32) (tmp _mclr wsort scr2 : List (BitVec 32))
    (R : Mem 64 → Prop) (wend64 widx : BitVec 64) (sn : BitVec 32) (m : Mem 64) : Prop :=
  widx.toNat ≤ wend64.toNat ∧ aeScanSliceOk F_cur s lhs widx wend64 ∧
    ∃ lmw mclrw, aeScanInv c F_cur s usz isel lhs tmp mclrw wsort scr2 R sn lmw m

private abbrev aeScanKOuterInv (c : FullCfg) (F_cur : List (List Nat)) (s : FullState)
    (usz isel : Nat) (lhs : BitVec 32) (tmp mclr scr2 : List (BitVec 32))
    (R : Mem 64 → Prop) (wend64 widx : BitVec 64) (seen_n : BitVec 32) (m : Mem 64) : Prop :=
  widx.toNat ≤ wend64.toNat ∧ aeScanSliceOk F_cur s lhs widx wend64 ∧
    ∃ lmw wsortw, aeScanKInv c F_cur s usz isel lhs tmp mclr wsortw scr2 R seen_n lmw wsortw m

public theorem andExtract_watch_step {F_cur : List (List Nat)} {s : FullState}
    {lhs : BitVec 32} {w_idx w_nx wend64 : BitVec 64} {d : Nat} (hd : 0 < d)
    (hw_eq : w_nx.toNat = w_idx.toNat + d) (hwn_le : w_nx.toNat ≤ wend64.toNat)
    (hns : if s.core.dense_mode = 0#64 then
        WatchSliceOk F_cur s.core lhs.toNat (w_idx.toNat + d) (wend64.toNat - w_idx.toNat - d)
      else DenseWatchSliceOk F_cur s.core lhs.toNat (w_idx.toNat + d)
        (wend64.toNat - w_idx.toNat - d)) :
    w_idx.toNat < w_nx.toNat ∧ w_nx.toNat ≤ wend64.toNat ∧
      aeScanSliceOk F_cur s lhs w_nx wend64 :=
  ⟨by omega, hwn_le, by
    simpa [aeScanSliceOk, hw_eq, show wend64.toNat - (w_idx.toNat + d) =
      wend64.toNat - w_idx.toNat - d by omega] using hns⟩

private theorem ae_trunc8_and5 : ∀ x : BitVec 8,
    BitVec.setWidth 8 (BitVec.setWidth 32 x &&& 5#32) = x &&& 5#8 := by decide

private theorem ae_trunc8_or2 : ∀ x : BitVec 8,
    BitVec.setWidth 8 (BitVec.setWidth 32 x ||| 2#32) = x ||| 2#8 := by decide

private theorem ae_trunc8_mask3 : ∀ x : BitVec 8,
    BitVec.setWidth 32 x &&& 3#32 = 1#32 → x &&& 3#8 = 1#8 := by decide

private theorem andExtract_wend_eq_nl {s : FullState} {not_lhs : BitVec 32}
    (hw0 : (BitVec.setWidth 64 not_lhs <<< 1#64).toNat < s.core.wvec.length)
    (hw1 : (BitVec.setWidth 64 not_lhs <<< 1#64 + 1#64).toNat < s.core.wvec.length)
    (h0b : 2 * not_lhs.toNat % 2 ^ 64 < s.core.wvec.length)
    (h1b : (2 * not_lhs.toNat + BitVec.toNat (1#64)) % 2 ^ 64 < s.core.wvec.length) :
    (BitVec.setWidth 64 (s.core.wvec[(BitVec.setWidth 64 not_lhs <<< 1#64).toNat]'hw0) +
      BitVec.setWidth 64 (s.core.wvec[(BitVec.setWidth 64 not_lhs <<< 1#64 + 1#64).toNat]'
        hw1)).toNat =
      (s.core.wvec[2 * not_lhs.toNat % 2 ^ 64].toNat +
        s.core.wvec[(2 * not_lhs.toNat + BitVec.toNat (1#64)) % 2 ^ 64].toNat) % 2 ^ 64 := by
  have hzx := bv_zext32_toNat not_lhs
  have h0s : (BitVec.setWidth 64 not_lhs <<< 1#64).toNat = 2 * not_lhs.toNat % 2 ^ 64 := by
    rw [bv64_shl1_lt (by omega), hzx, Nat.mod_eq_of_lt (by omega)]
  have h1s : (BitVec.setWidth 64 not_lhs <<< 1#64 + 1#64).toNat =
      (2 * not_lhs.toNat + BitVec.toNat (1#64)) % 2 ^ 64 := by
    rw [BitVec.toNat_add, h0s, show BitVec.toNat (1#64) = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, bv_zext32_toNat, bv_zext32_toNat]; simp only [h0s, h1s]

public theorem andExtract_wend_lt_nl {s : FullState} {not_lhs : BitVec 32} {w_idx : BitVec 64}
    (hw0 : (BitVec.setWidth 64 not_lhs <<< 1#64).toNat < s.core.wvec.length)
    (hw1 : (BitVec.setWidth 64 not_lhs <<< 1#64 + 1#64).toNat < s.core.wvec.length)
    {h0b : 2 * not_lhs.toNat % 2 ^ 64 < s.core.wvec.length}
    {h1b : (2 * not_lhs.toNat + BitVec.toNat (1#64)) % 2 ^ 64 < s.core.wvec.length}
    (hc : w_idx.toNat < (s.core.wvec[2 * not_lhs.toNat % 2 ^ 64].toNat +
      s.core.wvec[(2 * not_lhs.toNat + BitVec.toNat (1#64)) % 2 ^ 64].toNat) % 2 ^ 64) :
    w_idx.toNat < (BitVec.setWidth 64 (s.core.wvec[(BitVec.setWidth 64 not_lhs <<<
      1#64).toNat]'hw0) + BitVec.setWidth 64 (s.core.wvec[(BitVec.setWidth 64 not_lhs <<< 1#64 +
        1#64).toNat]'hw1)).toNat := by rwa [andExtract_wend_eq_nl hw0 hw1 h0b h1b]

public theorem andExtract_wend_uge_false_nl {c : FullCfg} {s : FullState} {not_lhs : BitVec 32}
    {w_idx : BitVec 64}
    (hw0 : (BitVec.setWidth 64 not_lhs <<< 1#64).toNat < s.core.wvec.length)
    (hw1 : (BitVec.setWidth 64 not_lhs <<< 1#64 + 1#64).toNat < s.core.wvec.length)
    (hwend_bd : (BitVec.setWidth 64 (s.core.wvec[(BitVec.setWidth 64 not_lhs <<<
      1#64).toNat]'hw0) + BitVec.setWidth 64 (s.core.wvec[(BitVec.setWidth 64 not_lhs <<< 1#64 +
        1#64).toNat]'hw1)).toNat ≤ c.wcap) (hc_wcap : c.wcap < 2 * dimacsBound)
    (hrem2 : 2 ≤ (BitVec.setWidth 64 (s.core.wvec[(BitVec.setWidth 64 not_lhs <<<
      1#64).toNat]'hw0) + BitVec.setWidth 64 (s.core.wvec[(BitVec.setWidth 64 not_lhs <<< 1#64 +
        1#64).toNat]'hw1)).toNat - w_idx.toNat)
    {h0b : 2 * not_lhs.toNat % 2 ^ 64 < s.core.wvec.length}
    {h1b : (2 * not_lhs.toNat + BitVec.toNat (1#64)) % 2 ^ 64 < s.core.wvec.length}
    (huge : (s.core.wvec[2 * not_lhs.toNat % 2 ^ 64].toNat +
      s.core.wvec[(2 * not_lhs.toNat + BitVec.toNat (1#64)) % 2 ^ 64].toNat) % 2 ^ 64 ≤
      (w_idx.toNat + BitVec.toNat (1#64)) % 2 ^ 64) : False := by
  rw [← andExtract_wend_eq_nl hw0 hw1 h0b h1b] at huge; unfold dimacsBound at hc_wcap
  rw [show BitVec.toNat (1#64) = 1 from rfl] at huge; omega

private theorem andExtract_cands_set {ws2 tmp : List (BitVec 32)} {usz ncand q : Nat}
    {v : BitVec 32} (hca : aeCandsOk ws2 tmp usz ncand) (hq : q < tmp.length)
    (hv : ∃ i, i < usz ∧ v = ws2[i]?.getD 0#32) :
    aeCandsOk ws2 (tmp.set q v) usz ncand := by
  intro r hr; by_cases hrq : r = q
  · subst hrq; rcases hv with ⟨i, hi, rfl⟩
    exact ⟨i, hi, List.getElem?_set_self hq⟩
  · rw [List.getElem?_set_ne (Ne.symm hrq)]; exact hca r hr

private theorem andExtract_surv_step {c : FullCfg} {ws2 mclr : List (BitVec 32)}
    {usz sn sw sr : Nat} {_lm : List (BitVec 8)}
    (hsr : sr < sn) (hsw : sw ≤ sr) (hsn_bd : sn ≤ c.max_vars) (hmclrl : mclr.length = c.max_vars)
    (hsurv : aeSurvOk ws2 mclr usz sw)
    (htail : ∀ r, sr ≤ r → r < sn → ∃ k, k < usz ∧ (mclr[r]?.getD 0#32).toNat =
      litNeg (ws2[k]?.getD 0#32).toNat) :
    let sl := mclr[sr]'(by omega)
    (∃ k, k < usz ∧ sl.toNat = litNeg (ws2[k]?.getD 0#32).toNat) ∧
    (∀ r, sr + 1 ≤ r → r < sn → ∃ k, k < usz ∧
      ((mclr.set sw sl)[r]?.getD 0#32).toNat = litNeg (ws2[k]?.getD 0#32).toNat) ∧
    aeSurvOk ws2 (mclr.set sw sl) usz (sw + 1) := by
  have hsl_len : sr < mclr.length := by omega
  have hsl_ok := htail sr (Nat.le_refl _) hsr
  rw [List.getElem?_eq_getElem hsl_len, Option.getD_some] at hsl_ok
  refine ⟨hsl_ok, fun r hr1 hr2 => ?_, fun r hr => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact htail r (by omega) hr2
  · by_cases hrs : r = sw
    · subst hrs; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hsl_ok
    · rw [List.getElem?_set_ne (Ne.symm hrs)]; exact hsurv r (by omega)

private theorem andExtract_seen_clr_step {c : FullCfg} {ws2 wsort : List (BitVec 32)}
    {usz sr seen_n : Nat} {lm : List (BitVec 8)} (_hlm : lm.length = 2 * c.max_vars)
    (hmk : aeMarkInv c ws2 usz lm)
    (hb0 : ∀ k, k < usz → (lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8)
    (hb4 : ∀ l, l < 2 * c.max_vars → (lm[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, sr ≤ r ∧ r < seen_n ∧ (wsort[r]?.getD 0#32).toNat = l)
    {sl : BitVec 32} (hsl : ∃ k, k < usz ∧ sl.toNat = litNeg (ws2[k]?.getD 0#32).toNat)
    (hsl_lm : sl.toNat < lm.length) (hsl_ws : (wsort[sr]?.getD 0#32).toNat = sl.toNat) :
    let lm' := lm.set sl.toNat (lm[sl.toNat]'hsl_lm &&& 3#8)
    aeMarkInv c ws2 usz lm' ∧
    (∀ k, k < usz → (lm'[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
    (∀ l, l < 2 * c.max_vars → (lm'[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, sr + 1 ≤ r ∧ r < seen_n ∧ (wsort[r]?.getD 0#32).toNat = l) := by
  rcases hsl with ⟨k0, hk0, hsk⟩
  refine ⟨andExtract_markInv_set hmk hk0 hsk _, fun k hk => ?_, fun l hl hne => ?_⟩
  · by_cases hke : litNeg (ws2[k]?.getD 0#32).toNat = sl.toNat
    · rw [hke, List.getElem?_set_self hsl_lm, Option.getD_some,
        (andExtract_bit3_mask _).1]
      have := hb0 k hk
      rw [hke, List.getElem?_eq_getElem hsl_lm, Option.getD_some] at this; exact this
    · rw [List.getElem?_set_ne (Ne.symm hke)]; exact hb0 k hk
  · by_cases hle : l = sl.toNat
    · subst hle; rw [List.getElem?_set_self hsl_lm, Option.getD_some,
        (andExtract_bit3_mask _).2] at hne; exact absurd rfl hne
    · rw [List.getElem?_set_ne (Ne.symm hle)] at hne
      rcases hb4 l hl hne with ⟨r, hr1, hr2, hgr⟩
      have hne_r : r ≠ sr := fun heq => hle (by rw [← hgr, heq, hsl_ws])
      exact ⟨r, by omega, hr2, hgr⟩

public theorem andExtract_phase1_mark {c : FullCfg} {ws2 : List (BitVec 32)} {usz m idx : Nat}
    {lm : List (BitVec 8)} (_hlm : lm.length = 2 * c.max_vars)
    (hmk : aeMarkInv c ws2 usz lm) (hpre : aeBit1Pre c ws2 m lm) (hm : m < usz)
    (hidx : idx = litNeg (ws2[m]?.getD 0#32).toNat) (hidx_lt : idx < lm.length) :
    aeMarkInv c ws2 usz (lm.set idx 1#8) ∧ aeBit1Pre c ws2 (m + 1) (lm.set idx 1#8) := by
  refine ⟨andExtract_markInv_set hmk hm hidx 1#8, fun j hj => ?_, fun l hl => ?_⟩
  · by_cases hj_idx : litNeg (ws2[j]?.getD 0#32).toNat = idx
    · rw [hj_idx, List.getElem?_set_self hidx_lt, Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hj_idx)]
      have hjm : j ≠ m := fun h => hj_idx (by subst h; exact hidx.symm)
      exact hpre.1 j (by omega)
  · by_cases hl_idx : l = idx
    · subst hl_idx; right; rw [List.getElem?_set_self hidx_lt, Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hl_idx)]; exact hpre.2 l hl

private theorem ae_gw (g_cur : BitVec 64) (oi k5 : BitVec 32)
    (scr_len ws2_len : Nat)
    (h1 : g_cur.toNat + 2 + oi.toNat < scr_len) (hscr : scr_len < 2 ^ 30)
    (hk5 : k5.toNat < ws2_len) :
    (g_cur + 2#64 + BitVec.setWidth 64 oi).toNat < scr_len ∧
      (BitVec.setWidth 64 k5).toNat < ws2_len ∧
      (g_cur + 2#64 + BitVec.setWidth 64 oi).toNat = g_cur.toNat + 2 + oi.toNat := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

private theorem ae_mword_le (u : BitVec 32) (h : (u - 1#32).toNat ≤ 64) :
    u - 1#32 = if (u - 1#32).ule 64#32 = true then u - 1#32 else 3#32 <<< 28 ||| u - 1#32 := by
  have hu : (u - 1#32).ule 64#32 = true := by simp [BitVec.ule]; bv_omega
  rw [hu]; rfl

private theorem ae_mword_gt (u : BitVec 32) (h : ¬ (u - 1#32).toNat ≤ 64) :
    3#32 <<< 28 ||| u - 1#32 =
      if (u - 1#32).ule 64#32 = true then u - 1#32 else 3#32 <<< 28 ||| u - 1#32 := by
  have hu : (u - 1#32).ule 64#32 = false := by simp [BitVec.ule]; bv_omega
  rw [hu]; rfl

public abbrev aeEmitPost (maxA : Nat) (c : FullCfg) (F_cur : List (List Nat)) (s : FullState)
    (g_len g_cap : BitVec 64) (tmp : List (BitVec 32)) (lmw : List (BitVec 8))
    (mclr wsort : List (BitVec 32)) (R : Mem 64 → Prop) (g_nx : BitVec 64) (mg : Mem 64) : Prop :=
  g_len.toNat ≤ g_nx.toNat ∧ g_nx.toNat ≤ g_cap.toNat ∧
    ∃ scr3 : List (BitVec 32), scr3.length = c.scratch_cap ∧
      (∀ idx, idx < g_len.toNat → scr3[idx]? = s.scratch.scratch_buf[idx]?) ∧
      (∀ idx, g_cap.toNat ≤ idx → scr3[idx]? = s.scratch.scratch_buf[idx]?) ∧
      CongGateSeqOk maxA F_cur s.core.cur_vars scr3 g_nx.toNat 0 ∧
      aeMem c s tmp lmw mclr wsort scr3 R mg

public abbrev aePhase1Inv (c : FullCfg) (s : FullState) (usz : BitVec 32) (R : Mem 64 → Prop)
    (m ncand : BitVec 32) (m1 : Mem 64) : Prop :=
  m.toNat ≤ usz.toNat ∧ ncand.toNat ≤ m.toNat ∧
  ∃ tmp1 : List (BitVec 32), ∃ lm1 : List (BitVec 8), ∃ mclr1 : List (BitVec 32),
    tmp1.length = c.max_vars ∧ lm1.length = 2 * c.max_vars ∧ mclr1.length = c.max_vars ∧
    aeMarkInv c s.scratch.work_stk2 usz.toNat lm1 ∧
    aeBit1Pre c s.scratch.work_stk2 m.toNat lm1 ∧
    aeCandsOk s.scratch.work_stk2 tmp1 usz.toNat ncand.toNat ∧
    aeMem c s tmp1 lm1 mclr1 s.scratch.wsort s.scratch.scratch_buf R m1

private abbrev aeShellInv (c : FullCfg) (s : FullState) (usz ncand : Nat)
    (lm : List (BitVec 8)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ tmp mclr : List (BitVec 32), tmp.length = c.max_vars ∧ mclr.length = c.max_vars ∧
    aeCandsOk s.scratch.work_stk2 tmp usz ncand ∧
    aeMem c s tmp lm mclr s.scratch.wsort s.scratch.scratch_buf R m

public abbrev aeCleanInv (c : FullCfg) (s : FullState) (usz : Nat)
    (tmp mclr wsort scr : List (BitVec 32)) (R : Mem 64 → Prop)
    (m_c : BitVec 32) (mk : Mem 64) : Prop :=
  m_c.toNat ≤ usz ∧ ∃ lmc : List (BitVec 8), lmc.length = 2 * c.max_vars ∧
    (∀ j, j < m_c.toNat →
      lmc[litNeg (s.scratch.work_stk2[j]?.getD 0#32).toNat]?.getD 0#8 = 0#8) ∧
    aeMarkInv c s.scratch.work_stk2 usz lmc ∧
    aeMem c s tmp lmc mclr wsort scr R mk

public abbrev aeCiOut (maxA : Nat) (c : FullCfg) (F_cur : List (List Nat)) (s : FullState)
    (usz _ncand : Nat) (g_len g_cap : BitVec 64) (R : Mem 64 → Prop)
    (ret : BitVec 64) (mo : Mem 64) : Prop :=
  g_len.toNat ≤ ret.toNat ∧ ret.toNat ≤ g_cap.toNat ∧
  ∃ tmp lm mclr wsort scr,
    tmp.length = c.max_vars ∧ lm.length = 2 * c.max_vars ∧ mclr.length = c.max_vars ∧
    wsort.length = 2 * c.max_vars ∧ scr.length = c.scratch_cap ∧
    (∀ idx, idx < g_len.toNat → scr[idx]? = s.scratch.scratch_buf[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scr[idx]? = s.scratch.scratch_buf[idx]?) ∧
    CongGateSeqOk maxA F_cur s.core.cur_vars scr ret.toNat 0 ∧
    aeMarkInv c s.scratch.work_stk2 usz lm ∧
    aeMem c s tmp lm mclr wsort scr R mo

private abbrev aeSurvLoopInv (c : FullCfg) (s : FullState) (usz sn seen_n : Nat)
    (tmp wsort scr : List (BitVec 32)) (R : Mem 64 → Prop)
    (sw sr : BitVec 32) (mk : Mem 64) : Prop :=
  sr.toNat ≤ sn ∧ sw.toNat ≤ sr.toNat ∧
  ∃ lmw : List (BitVec 8), ∃ mclrw : List (BitVec 32),
    lmw.length = 2 * c.max_vars ∧ mclrw.length = c.max_vars ∧
    aeMarkInv c s.scratch.work_stk2 usz lmw ∧
    (∀ k, k < usz → (lmw[litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) =
      1#8) ∧
    (∀ l, l < 2 * c.max_vars → (lmw[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, r < seen_n ∧ (wsort[r]?.getD 0#32).toNat = l) ∧
    aeSurvOk s.scratch.work_stk2 mclrw usz sw.toNat ∧
    (∀ r, sr.toNat ≤ r → r < sn → ∃ k, k < usz ∧
      (mclrw[r]?.getD 0#32).toNat = litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat) ∧
    aeMem c s tmp lmw mclrw wsort scr R mk

public abbrev aeCiNextInv (maxA : Nat) (c : FullCfg) (F_cur : List (List Nat)) (s : FullState)
    (usz _ncand : Nat) (g_len g_cap : BitVec 64) (tmp : List (BitVec 32)) (R : Mem 64 → Prop)
    (g_nx : BitVec 64) (sn_nx : BitVec 32) (mn : Mem 64) : Prop :=
  g_len.toNat ≤ g_nx.toNat ∧ g_nx.toNat ≤ g_cap.toNat ∧ sn_nx.toNat ≤ usz - 1 ∧
  ∃ lmn mclrn wsortn scrn, lmn.length = 2 * c.max_vars ∧ mclrn.length = c.max_vars ∧
    wsortn.length = 2 * c.max_vars ∧ scrn.length = c.scratch_cap ∧
    (∀ idx, idx < g_len.toNat → scrn[idx]? = s.scratch.scratch_buf[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scrn[idx]? = s.scratch.scratch_buf[idx]?) ∧
    CongGateSeqOk maxA F_cur s.core.cur_vars scrn g_nx.toNat 0 ∧
    aeBit0Ok c s.scratch.work_stk2 usz lmn ∧
    aeSurvOk s.scratch.work_stk2 mclrn usz sn_nx.toNat ∧
    aeMem c s tmp lmn mclrn wsortn scrn R mn

private abbrev aeSeenClrInv (c : FullCfg) (s : FullState) (usz _sn seen_n : Nat)
    (tmp mclr wsort scr : List (BitVec 32)) (R : Mem 64 → Prop)
    (sr : BitVec 32) (m : Mem 64) : Prop :=
  sr.toNat ≤ seen_n ∧ ∃ lmc : List (BitVec 8), lmc.length = 2 * c.max_vars ∧
    aeMarkInv c s.scratch.work_stk2 usz lmc ∧
    (∀ k, k < usz → (lmc[litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 &&&
      1#8) = 1#8) ∧
    (∀ l, l < 2 * c.max_vars → (lmc[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, sr.toNat ≤ r ∧ r < seen_n ∧ (wsort[r]?.getD 0#32).toNat = l) ∧
    aeMem c s tmp lmc mclr wsort scr R m

public theorem andExtract_scan0_init_all {c : FullCfg} {F_cur : List (List Nat)}
    {ws2 : List (BitVec 32)} {usz isel s_cv : Nat}
    (hws2_lt : ∀ k, k < usz → (ws2[k]?.getD 0#32).toNat < 2 * s_cv) (hle : s_cv ≤ c.max_vars)
    {lm2 : List (BitVec 8)}
    (hb1 : ∀ k, k < usz → lm2[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hmk : aeMarkInv c ws2 usz lm2) (lhs : BitVec 32) :
    ((0#32 : BitVec 32).toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && andExtractMarkGood lm2 ws2 k)) ∧
    (∀ k, k < usz → k ≠ isel → andExtractMarkGood lm2 ws2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (ws2[k]?.getD 0#32).toNat])) :=
  andExtract_scan_init_mask_ok 2#8 andExtractMarkGood (fun _ _ => rfl) hws2_lt hle
    (fun l hl => by
      by_cases h0 : lm2[l]?.getD 0#8 = 0#8
      · rw [h0]; decide
      · rcases hmk l hl h0 with ⟨k, hk, rfl⟩; rw [hb1 k hk]; decide) lhs

public theorem andExtract_scan_step_ok {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} {usz isel : Nat} {lhs : BitVec 32}
    {tmp mclr wsort scr2 : List (BitVec 32)} {R : Mem 64 → Prop} (hisel : isel < usz)
    (hnd : ∀ j, j < usz → ∀ j2, j2 < usz → j ≠ j2 →
      (s.scratch.work_stk2[j]?.getD 0#32).toNat ≠
        (s.scratch.work_stk2[j2]?.getD 0#32).toNat)
    {lmw : List (BitVec 8)} (hlmw : lmw.length = 2 * c.max_vars) (hmclrl : mclr.length = c.max_vars)
    {sn : BitVec 32} (hbw : aeBit0Ok c s.scratch.work_stk2 usz lmw)
    (hsvw : aeSurvOk s.scratch.work_stk2 mclr usz sn.toNat)
    (hcntw : sn.toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && andExtractMarkGood lmw s.scratch.work_stk2 k))
    (hlhs_eq : lhs = (s.scratch.work_stk2[isel]?.getD 0#32) ^^^ 1#32)
    (husz_bd : usz < 2 ^ 31) (husz_cv : usz ≤ c.max_vars)
    {other : BitVec 32} (hot_lt : other.toNat < 2 * c.max_vars) (hot_ne : other ≠ lhs)
    (hot_lm : (other.setWidth 64).toNat < lmw.length)
    (hmk1 : lmw[(other.setWidth 64).toNat]'hot_lm = 1#8)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause (cnfClause [lhs.toNat, other.toNat]))
    (hentw : ∀ k, k < usz → k ≠ isel → andExtractMarkGood lmw s.scratch.work_stk2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]))
    {mw : Mem 64}
    (hmw' : aeMem c s tmp (lmw.set (other.setWidth 64).toNat 3#8)
      (mclr.set (sn.setWidth 64).toNat other) wsort scr2 R mw) :
    ∃ lmv mclrv, aeScanInv c F_cur s usz isel lhs tmp mclrv wsort scr2 R (sn + 1#32) lmv mw :=
  ⟨_, _, (andExtract_scan_join_step hisel hnd hlmw hmclrl hbw hsvw hcntw hlhs_eq husz_bd
    husz_cv hot_lt hot_ne hot_lm hmk1 hent_bin hentw hmw').2⟩

private theorem andExtract_scank_step_ok {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} {usz isel : Nat} {lhs : BitVec 32}
    {tmp mclr wsortw scr2 : List (BitVec 32)} {R : Mem 64 → Prop} (hisel : isel < usz)
    (hnd : ∀ j, j < usz → ∀ j2, j2 < usz → j ≠ j2 →
      (s.scratch.work_stk2[j]?.getD 0#32).toNat ≠
        (s.scratch.work_stk2[j2]?.getD 0#32).toNat)
    {lmw : List (BitVec 8)} (hlmw : lmw.length = 2 * c.max_vars)
    (hwsl : wsortw.length = 2 * c.max_vars)
    {seen_n : BitVec 32} (hmk : aeMarkInv c s.scratch.work_stk2 usz lmw)
    (hb0 : ∀ k, k < usz → (lmw[litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 &&&
      1#8) = 1#8)
    (hb4 : ∀ l, l < 2 * c.max_vars → (lmw[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, r < seen_n.toNat ∧ (wsortw[r]?.getD 0#32).toNat = l)
    (hseen_ok : aeSurvOk s.scratch.work_stk2 wsortw usz seen_n.toNat)
    (hcntw : seen_n.toNat = (List.range usz).countP (fun k =>
      decide (k ≠ isel) && andExtractSeenGood lmw s.scratch.work_stk2 k))
    (hlhs_eq : lhs = (s.scratch.work_stk2[isel]?.getD 0#32) ^^^ 1#32)
    (husz_bd : usz < 2 ^ 31) (husz_cv : usz ≤ c.max_vars)
    {other : BitVec 32} (hot_lt : other.toNat < 2 * c.max_vars) (hot_ne : other ≠ lhs)
    (hot_lm : (other.setWidth 64).toNat < lmw.length)
    (hmk5 : BitVec.setWidth 32 (lmw[(other.setWidth 64).toNat]'hot_lm) &&& 5#32 = 1#32)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause (cnfClause [lhs.toNat, other.toNat]))
    (hentw : ∀ k, k < usz → k ≠ isel → andExtractSeenGood lmw s.scratch.work_stk2 k = true →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lhs.toNat, litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]))
    {mw : Mem 64}
    (hmw' : aeMem c s tmp (lmw.set (other.setWidth 64).toNat
      (lmw[(other.setWidth 64).toNat]'hot_lm ||| 4#8)) mclr
      (wsortw.set (seen_n.setWidth 64).toNat other) scr2 R mw) :
    ∃ lmv wsortv, aeScanKInv c F_cur s usz isel lhs tmp mclr wsortv scr2 R (seen_n + 1#32) lmv
      wsortv mw := by
  have hz : (other.setWidth 64).toNat = other.toNat := bv_zext32_toNat other
  have hot_len : other.toNat < lmw.length := by rw [hlmw]; exact hot_lt
  have hmk_nz : lmw[other.toNat]?.getD 0#8 ≠ 0#8 := by
    intro h0; rw [List.getElem?_eq_getElem hot_len, Option.getD_some] at h0
    rw [idx_get_eq hot_lm hot_len hz] at hmk5; rw [h0] at hmk5; revert hmk5; decide
  rcases hmk other.toNat hot_lt hmk_nz with ⟨kw, hkw_lt, hkw_eq⟩
  have hkw_ne : kw ≠ isel := fun heq => hot_ne (BitVec.eq_of_toNat_eq (by
    rw [hkw_eq, heq, hlhs_eq, bv32_xor1_eq_litNeg]))
  have hgf : andExtractSeenGood lmw s.scratch.work_stk2 kw = false := by
    dsimp only [andExtractSeenGood]; rw [← hkw_eq, List.getElem?_eq_getElem hot_len,
      Option.getD_some, ← idx_get_eq hot_lm hot_len hz]
    exact (andExtract_bit5_of_eq1 _ hmk5).1
  have hsn_lt : seen_n.toNat < usz - 1 := by
    let lmw' := lmw.set (other.setWidth 64).toNat (lmw[(other.setWidth 64).toNat]'hot_lm ||| 4#8)
    have hle := andExtract_countP_le_excl usz isel (andExtractSeenGood lmw' s.scratch.work_stk2)
    have hinc := andExtract_countP_inc (n := usz) (i := isel) (k := kw)
      (g := andExtractSeenGood lmw' s.scratch.work_stk2) hkw_lt hkw_ne hgf (by
        dsimp only [andExtractSeenGood, lmw']
        rw [← hkw_eq, List.getElem?_eq_getElem (by simp [hot_len]), Option.getD_some]
        have hset : (lmw.set (other.setWidth 64).toNat
            (lmw[(other.setWidth 64).toNat]'hot_lm ||| 4#8))[other.toNat]'(by
            simp [hot_len]) =
            lmw[(other.setWidth 64).toNat]'hot_lm ||| 4#8 := by
          simp [hz]
        rw [hset]
        exact (andExtract_bit5_of_eq1 _ hmk5).2.1) (fun j hj hjk => by
        have hne2 : litNeg (s.scratch.work_stk2[j]?.getD 0#32).toNat ≠ other.toNat := by
          rw [hkw_eq]; intro heq; have := congrArg litNeg heq
          rw [andExtract_litNeg_invol, andExtract_litNeg_invol] at this
          exact hnd j hj kw hkw_lt hjk this
        dsimp only [andExtractSeenGood, lmw']
        rw [List.getElem?_set_ne (by rw [hz]; exact hne2.symm)])
    rw [hinc, ← hcntw] at hle; simp [hisel] at hle; omega
  have hsn_ws : (seen_n.setWidth 64).toNat < wsortw.length := by rw [bv_zext32_toNat, hwsl]; omega
  exact ⟨_, _, andExtract_scank_join_step hisel hnd hlmw hwsl hmk hb0 hb4 hseen_ok hcntw hlhs_eq
    husz_bd husz_cv hot_lt hot_ne hot_lm hmk5 hent_bin hentw hsn_ws hmw'⟩

private theorem andExtract_surv_else_ok {c : FullCfg} {ws2 : List (BitVec 32)} {usz seen_n : Nat}
    {lm : List (BitVec 8)} (_hlm : lm.length = 2 * c.max_vars) (hmk : aeMarkInv c ws2 usz lm)
    (hb0 : ∀ k, k < usz → (lm[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8)
    {wsort : List (BitVec 32)}
    (hb4 : ∀ l, l < 2 * c.max_vars → (lm[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, r < seen_n ∧ (wsort[r]?.getD 0#32).toNat = l)
    {sl : BitVec 32} (hsl : ∃ k, k < usz ∧ sl.toNat = litNeg (ws2[k]?.getD 0#32).toNat)
    (hsl_lm : sl.toNat < lm.length) (_hnot4 : (lm[sl.toNat]'hsl_lm &&& 4#8) = 0#8) :
    aeMarkInv c ws2 usz (lm.set sl.toNat 1#8) ∧
    (∀ k, k < usz → ((lm.set sl.toNat 1#8)[litNeg (ws2[k]?.getD 0#32).toNat]?.getD 0#8 &&&
      1#8) = 1#8) ∧
    (∀ l, l < 2 * c.max_vars → ((lm.set sl.toNat 1#8)[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, r < seen_n ∧ (wsort[r]?.getD 0#32).toNat = l) := by
  rcases hsl with ⟨k0, hk0, hsk⟩
  refine ⟨andExtract_markInv_set hmk hk0 hsk 1#8, fun k hk => ?_, fun l hl hne => ?_⟩
  · by_cases hke : litNeg (ws2[k]?.getD 0#32).toNat = sl.toNat
    · rw [hke, List.getElem?_set_self hsl_lm, Option.getD_some]; decide
    · rw [List.getElem?_set_ne (Ne.symm hke)]; exact hb0 k hk
  · by_cases hle : l = sl.toNat
    · subst hle; rw [List.getElem?_set_self hsl_lm, Option.getD_some] at hne; exact absurd rfl hne
    · rw [List.getElem?_set_ne (Ne.symm hle)] at hne; exact hb4 l hl hne

public abbrev aeL1 {V : Ty → Type} {L : List Ty → Type} {t1 t2 : Ty}
    (op : OpCode [t1] [t2]) (x : Arg V t1) (k : V t2 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨op, (x, ())⟩ fun (z, ()) => k z

public abbrev aeL2 {V : Ty → Type} {L : List Ty → Type} {t1 t2 t3 : Ty}
    (op : OpCode [t1, t2] [t3]) (x : Arg V t1) (y : Arg V t2)
    (k : V t3 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨op, (x, (y, ()))⟩ fun (z, ()) => k z

public abbrev aeCmp32 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i32) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.cmp op i32 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

public abbrev aeCmp64 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i64) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.cmp op i64 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

public abbrev aeLd32Idx {V : Ty → Type} {L : List Ty → Type}
    (arr idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  aeL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun b =>
  aeL2 (.add i64) (.var arr) (.var b) fun c => .load i32 (.var c) k

public abbrev aeLd32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var idx) fun a => aeLd32Idx arr a k

public abbrev aeSt32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (v : Arg V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var idx) fun a =>
  aeL2 (.mul i64) (.var a) (.imm (4 : BitVec 64)) fun b =>
  aeL2 (.add i64) (.var arr) (.var b) fun c => .store (t := i32) v (.var c) k

public abbrev aeSt32Idx {V : Ty → Type} {L : List Ty → Type}
    (arr idx : V i64) (v : Arg V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  aeL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun b =>
  aeL2 (.add i64) (.var arr) (.var b) fun c => .store (t := i32) v (.var c) k

public abbrev aeLd8 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i8 → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var idx) fun a =>
  aeL2 (.add i64) (.var arr) (.var a) fun b => .load i8 (.var b) k

public abbrev aeLdWvec {V : Ty → Type} {L : List Ty → Type}
    (wvec : V i64) (sl : V i32) (isLen : Bool) (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var sl) fun a =>
  aeL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun b =>
  aeL2 (.shl i64) (.var a) (.var b) fun c =>
  match isLen with
  | true => aeL2 (.add i64) (.var c) (.imm (1 : BitVec 64)) fun d =>
      aeLd32Idx wvec d fun ld => aeL1 (.zext 32 64) (.var ld) k
  | false => aeLd32Idx wvec c fun ld => aeL1 (.zext 32 64) (.var ld) k

public abbrev aeByteAndEq {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (b : V i8) (mask rhs : BitVec 32)
    (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.trunc 32 8) (.imm mask) fun m8 =>
  aeL1 (.zext 8 32) (.var b) fun b32 =>
  aeL1 (.zext 8 32) (.var m8) fun m32 =>
  aeL2 (.and i32) (.var b32) (.var m32) fun av =>
  aeL1 (.trunc 32 8) (.imm rhs) fun r8 =>
  aeL1 (.zext 8 32) (.var r8) fun r32 => aeCmp32 op (.var av) (.var r32) k

public abbrev aeEmitGateExpr {V : Ty → Type} {L : List Ty → Type}
    (g_cur : V i64) (lhs arity usz : V i32) (scr base : V i64)
    (J9 : L [i64]) : Expr V L [i64] :=
  aeSt32Idx scr g_cur (.var lhs) (
  aeL2 (.add i64) (.var g_cur) (.imm (1 : BitVec 64)) fun g1 =>
  aeL2 (.mul i64) (.var g1) (.imm (4 : BitVec 64)) fun off1 =>
  aeL2 (.add i64) (.var scr) (.var off1) fun p1 =>
  .group (sig := [[i32]]) (fun (_J10, ()) => .cons (fun (mw, ()) =>
    .store (t := i32) (.var mw) (.var p1) (
    .group (sig := [[i32, i32]]) (fun (J11, ()) =>
      .cons (fun (rk, (j, ())) => aeCmp32 .ult (.var j) (.var usz) fun hj => .jnz (.var hj) (
        aeLd32 base j fun bj =>
        .group (sig := [[i32]]) (fun (_J12, ()) => .cons (fun (rk', ()) =>
          aeL2 (.add i32) (.var j) (.imm (1 : BitVec 32)) fun j1 =>
            .jump J11 (.var rk', (.var j1, ())))
          .nil) fun (J12, ()) =>
        aeCmp32 .ne (.var bj) (.var lhs) fun hne => .jnz (.var hne) (
          aeL2 (.add i64) (.var g_cur) (.imm (2 : BitVec 64)) fun g2 =>
          aeL1 (.zext 32 64) (.var rk) fun rk64 =>
          aeL2 (.add i64) (.var g2) (.var rk64) fun g2r =>
          aeL2 (.xor i32) (.var bj) (.imm (1 : BitVec 32)) fun nbj =>
          aeSt32Idx scr g2r (.var nbj) (
            aeL2 (.add i32) (.var rk) (.imm (1 : BitVec 32)) fun rk1 => .jump J12 (.var rk1, ()))
        ) (.jump J12 (.var rk, ()))
      ) (aeL2 (.add i64) (.var g_cur) (.imm (2 : BitVec 64)) fun g2 =>
        aeL1 (.zext 32 64) (.var arity) fun ar64 =>
        aeL2 (.add i64) (.var g2) (.var ar64) fun gn => .jump J9 (.var gn, ())))
      .nil) fun (J11, ()) =>
        .jump J11 (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ())))) .nil) fun (J10, ()) =>
  aeCmp32 .ule (.var arity) (.imm (64 : BitVec 32)) fun hle =>
    .jnz (.var hle) (.jump J10 (.var arity, ())) (
    aeL2 (.shl i32) (.imm (3 : BitVec 32)) (.imm (28 : BitVec 32)) fun hi =>
    aeL2 (.or i32) (.var hi) (.var arity) fun mw => .jump J10 (.var mw, ())))

@[expose] public def ae_shellSortExpr {V : Ty → Type} {L : List Ty → Type}
    (ncand : V i32) (tmp mclr : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
  aeL2 (.udiv 32) (.var ncand) (.imm (3 : BitVec 32)) fun n3 =>
  .group (sig := [[i32]]) (fun (J2, ()) => .cons (fun (gap, ()) =>
    aeCmp32 .ult (.var gap) (.var n3) fun hlt => .jnz (.var hlt) (
      aeL2 (.mul i32) (.imm (3 : BitVec 32)) (.var gap) fun g3 =>
      aeL2 (.add i32) (.var g3) (.imm (1 : BitVec 32)) fun g31 => .jump J2 (.var g31, ())
    ) (.group (sig := [[i32]]) (fun (J3, ()) => .cons (fun (gap, ()) =>
      aeCmp32 .ugt (.var gap) (.imm (0 : BitVec 32)) fun hpos => .jnz (.var hpos) (
        .group (sig := [[i32]]) (fun (J4, ()) => .cons (fun (si, ()) =>
          aeCmp32 .ult (.var si) (.var ncand) fun hsi => .jnz (.var hsi) (
            aeLd32 tmp si fun vc => aeLd32 mclr si fun vd =>
            .group (sig := [[i32]]) (fun (_J5, ()) => .cons (fun (sj, ()) =>
              aeSt32 tmp sj (.var vc) (aeSt32 mclr sj (.var vd) (
              aeL2 (.add i32) (.var si) (.imm (1 : BitVec 32)) fun si1 => .jump J4 (.var si1, ()))))
              .nil) fun (J5, ()) =>
            .group (sig := [[i32]]) (fun (J6, ()) => .cons (fun (sj, ()) =>
              aeCmp32 .uge (.var sj) (.var gap) fun hsj => .jnz (.var hsj) (
                aeL2 (.sub i32) (.var sj) (.var gap) fun pj =>
                aeLd32 mclr pj fun pd => aeLd32 tmp pj fun pc =>
                aeCmp32 .ult (.var pd) (.var vd) fun hpd =>
                  .jnz (.var hpd) (.jump J5 (.var sj, ())) (
                .group (sig := [[]]) (fun (_J7, ()) => .cons (fun () =>
                  aeSt32 tmp sj (.var pc) (aeSt32 mclr sj (.var pd) (.jump J6 (.var pj, ()))))
                  .nil) fun (J7, ()) =>
                aeCmp32 .eq (.var pd) (.var vd) fun heq => .jnz (.var heq) (
                  aeCmp32 .ule (.var pc) (.var vc) fun hle => .jnz (.var hle)
                    (.jump J5 (.var sj, ())) (.jump J7 ())) (.jump J7 ()))
              ) (.jump J5 (.var sj, ()))) .nil) fun (J6, ()) => .jump J6 (.var si, ())
          ) (aeL2 (.udiv 32) (.var gap) (.imm (3 : BitVec 32)) fun g' => .jump J3 (.var g', ())))
          .nil) fun (J4, ()) => .jump J4 (.var gap, ())
      ) k) .nil) fun (J3, ()) => .jump J3 (.var gap, ()))) .nil) fun (J2, ()) =>
  .jump J2 (.imm (1 : BitVec 32), ())

@[expose] public def ae_cinzStepExpr {V : Ty → Type} {L : List Ty → Type}
    (g_cur ticks : V i64) (sn lhs not_lhs : V i32) (nlits : V i64) (arity : V i32)
    (tick_lim : V i64) (usz : V i32) (scr base mclr wsort wvec wstk lm : V i64)
    (J6 : L [i64, i64, i32]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i32]]) (fun (_J7, ()) =>
    .cons (fun (gx, (tx, (sx, ()))) => .jump J6 (.var gx, (.var tx, (.var sx, ()))))
    .nil) fun (J7, ()) =>
  aeLd8 lm not_lhs fun b => aeByteAndEq .ne b (2 : BitVec 32) (0 : BitVec 32) fun hb2 =>
  .jnz (.var hb2) (
    aeLdWvec wvec not_lhs false fun off64 => aeLdWvec wvec not_lhs true fun wlen64 =>
    aeL2 (.add i64) (.var off64) (.var wlen64) fun wend64 =>
    .group (sig := [[i64, i64, i32]]) (fun (_J8, ()) =>
      .cons (fun (tkw, (_wp, (seen_n, ()))) =>
        .group (sig := [[i64]]) (fun (_J9, ()) =>
          .cons (fun (gn, ()) => .group (sig := [[i32, i32]]) (fun (J10, ()) =>
            .cons (fun (sw, (sr, ())) => aeCmp32 .ult (.var sr) (.var sn) fun hsr =>
              .jnz (.var hsr) (
                aeLd32 mclr sr fun sl =>
                .group (sig := [[i32]]) (fun (_J11, ()) => .cons (fun (sw', ()) =>
                  aeL2 (.add i32) (.var sr) (.imm (1 : BitVec 32)) fun sr1 =>
                  .jump J10 (.var sw', (.var sr1, ()))) .nil) fun (J11, ()) =>
                aeLd8 lm sl fun lms => aeByteAndEq .ne lms (4 : BitVec 32) (0 : BitVec 32)
                  fun hb4 => .jnz (.var hb4) (
                  aeSt32 mclr sw (.var sl) (aeL2 (.add i32) (.var sw) (.imm (1 : BitVec 32))
                    fun sw1 => .jump J11 (.var sw1, ()))
                ) (aeL1 (.zext 32 64) (.var sl) fun sl64 =>
                  aeL2 (.add i64) (.var lm) (.var sl64) fun p =>
                  aeL1 (.trunc 32 8) (.imm (1 : BitVec 32)) fun u1 =>
                  .store (t := i8) (.var u1) (.var p) (.jump J11 (.var sw, ())))
              ) (.group (sig := [[i32]]) (fun (J11, ()) => .cons (fun (sc, ()) =>
                aeCmp32 .ult (.var sc) (.var seen_n) fun hsc => .jnz (.var hsc) (
                  aeLd32 wsort sc fun sl =>
                  aeL1 (.zext 32 64) (.var sl) fun p_d =>
                    aeL2 (.add i64) (.var lm) (.var p_d) fun p =>
                  aeLd8 lm sl fun lms => aeL1 (.trunc 32 8) (.imm (3 : BitVec 32)) fun m3 =>
                  aeL1 (.zext 8 32) (.var lms) fun b32 => aeL1 (.zext 8 32) (.var m3) fun m32 =>
                  aeL2 (.and i32) (.var b32) (.var m32) fun a32 =>
                    aeL1 (.trunc 32 8) (.var a32) fun v8 =>
                  .store (t := i8) (.var v8) (.var p) (
                    aeL2 (.add i32) (.var sc) (.imm (1 : BitVec 32)) fun sc1 =>
                      .jump J11 (.var sc1, ()))
                ) (.jump J7 (.var gn, (.var tkw, (.var sw, ()))))) .nil) fun (J11, ()) =>
                .jump J11 (.imm (0 : BitVec 32), ()))
            ) .nil) fun (J10, ()) =>
              .jump J10 (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ()))) .nil) fun (J9, ()) =>
        aeCmp32 .eq (.var seen_n) (.var arity) fun heq => .jnz (.var heq)
          (aeEmitGateExpr g_cur lhs arity usz scr base J9) (.jump J9 (.var g_cur, ())))
      .nil) fun (J8, ()) =>
    .group (sig := [[i64, i64, i32]]) (fun (J9, ()) =>
      .cons (fun (tki, (wi, (sc, ()))) => aeCmp64 .ult (.var wi) (.var wend64) fun hwi =>
        .jnz (.var hwi) (aeCmp64 .ult (.var tki) (.var tick_lim) fun htk => .jnz (.var htk) (
          aeLd32Idx wstk wi fun w0 => aeL2 (.add i64) (.var wi) (.imm (1 : BitVec 64)) fun w1 =>
          aeL2 (.add i64) (.var tki) (.imm (1 : BitVec 64)) fun t1 =>
          .group (sig := [[i64, i32]]) (fun (_J10, ()) => .cons (fun (wn, (sn', ())) =>
            .jump J9 (.var t1, (.var wn, (.var sn', ())))) .nil) fun (J10, ()) =>
          aeL2 (.and i32) (.var w0) (.imm (2147483648 : BitVec 32)) fun b =>
          aeCmp32 .ne (.var b) (.imm (0 : BitVec 32)) fun hb =>
          .jnz (.var hb) (
            aeL2 (.and i32) (.var w0) (.imm (2147483647 : BitVec 32)) fun ot =>
            .group (sig := [[i32]]) (fun (_J11, ()) =>
              .cons (fun (sn', ()) => .jump J10 (.var w1, (.var sn', ()))) .nil) fun (J11, ()) =>
            aeL1 (.zext 32 64) (.var ot) fun ot64 =>
              aeCmp64 .ult (.var ot64) (.var nlits) fun hol =>
            .jnz (.var hol) (aeCmp32 .ne (.var ot) (.var not_lhs) fun hne => .jnz (.var hne) (
              aeLd8 lm ot fun lmo => aeByteAndEq .eq lmo (5 : BitVec 32) (1 : BitVec 32) fun h5 =>
              .jnz (.var h5) (
                aeL1 (.zext 32 64) (.var ot) fun o64 =>
                  aeL2 (.add i64) (.var lm) (.var o64) fun p =>
                aeLd8 lm ot fun lmo2 => aeL1 (.trunc 32 8) (.imm (4 : BitVec 32)) fun f4 =>
                aeL1 (.zext 8 32) (.var lmo2) fun b32 => aeL1 (.zext 8 32) (.var f4) fun f32 =>
                aeL2 (.or i32) (.var b32) (.var f32) fun o32 =>
                  aeL1 (.trunc 32 8) (.var o32) fun v8 =>
                .store (t := i8) (.var v8) (.var p) (aeSt32 wsort sc (.var ot) (
                  aeL2 (.add i32) (.var sc) (.imm (1 : BitVec 32)) fun sc1 =>
                    .jump J11 (.var sc1, ())))
              ) (.jump J11 (.var sc, ()))
            ) (.jump J11 (.var sc, ()))) (.jump J11 (.var sc, ()))
          ) (aeCmp64 .uge (.var w1) (.var wend64) fun hge => .jnz (.var hge)
            (.jump J8 (.var t1, (.var w1, (.var sc, ()))))
            (aeL2 (.add i64) (.var w1) (.imm (1 : BitVec 64)) fun w2 =>
              .jump J10 (.var w2, (.var sc, ()))))
        ) (.jump J8 (.var tki, (.var wi, (.var sc, ())))))
        (.jump J8 (.var tki, (.var wi, (.var sc, ()))))) .nil) fun (J9, ()) =>
    .jump J9 (.var ticks, (.var off64, (.imm (0 : BitVec 32), ())))
  ) (.jump J7 (.var g_cur, (.var ticks, (.var sn, ()))))

local macro "ae_u" : tactic =>
  `(tactic| (
    (try dsimp only [aeL1, aeL2, aeCmp32, aeCmp64, aeLd32Idx, aeLd32, aeSt32, aeSt32Idx,
      aeLd8, aeLdWvec, aeByteAndEq, aeEmitGateExpr]);
    (try dsimp only [aeMem] at *)))

local macro "ae_straight" : tactic => `(tactic| (ae_u; c0_hstraight!))
local macro "ae_steps" : tactic => `(tactic| (ae_u; c0_hsteps!))
local macro "ae_steps_ng" : tactic => `(tactic| (ae_u; c0_hsteps_nogrp))
local macro "ae_split" : tactic => `(tactic| (ae_u; c0_hsplit))

public theorem ae_shell_sort_wp {Γ : Env} {c : FullCfg} {s : FullState}
    {usz ncand : BitVec 32} {tmp1 mclr1 : List (BitVec 32)} {lm1 : List (BitVec 8)}
    {R : Mem 64 → Prop} {m1 : Mem 64} {k : Expr Val Cont [i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hlen : FullState.LengthsOk c s) (husz_cv : usz.toNat ≤ s.core.cur_vars)
    (htl1 : tmp1.length = c.max_vars) (hmclrl1 : mclr1.length = c.max_vars)
    (_hlml1 : lm1.length = 2 * c.max_vars)
    (hnc_pos : 0 < ncand.toNat) (hnc_le : ncand.toNat ≤ usz.toNat)
    (hca1 : aeCandsOk s.scratch.work_stk2 tmp1 usz.toNat ncand.toNat)
    (hm1 : aeMem c s tmp1 lm1 mclr1 s.scratch.wsort s.scratch.scratch_buf R m1)
    (hk : ∀ tmps mclrs ms, tmps.length = c.max_vars → mclrs.length = c.max_vars →
      aeCandsOk s.scratch.work_stk2 tmps usz.toNat ncand.toNat →
      aeMem c s tmps lm1 mclrs s.scratch.wsort s.scratch.scratch_buf R ms →
      wp Γ Q X k ms) :
    wp Γ Q X (ae_shellSortExpr (V := Val) (L := Cont) ncand c.pTmp c.pMinClr k) m1 := by
  have hcv_le := hlen.core_ok.cur_vars_le; have hws2l := hlen.scratch_ok.work_stk2_len
  unfold ae_shellSortExpr; ae_straight
  let n3 := ncand / 3#32
  refine wp_loop_inv (ts := [i32]) (fun (gap, ()) mg => 1 ≤ gap.toNat ∧
      gap.toNat ≤ ncand.toNat ∧ mg = m1) (fun (gap, ()) _ => n3.toNat - gap.toNat)
    (fun Jg hJg => by ae_straight; exact hJg (1#32, ()) m1 ⟨by decide, hnc_pos, rfl⟩) ?_
  rintro _ ⟨gap, ⟨⟩⟩ mg ⟨hgp1, hgp_nc, hmg⟩ ihg
  subst hmg
  ae_straight; ae_split
  · have hlt : gap.toNat < n3.toNat := hc
    have hn3 : n3.toNat = ncand.toNat / 3 := by dsimp only [n3]; bv_omega
    have hlt2 : gap.toNat < ncand.toNat / 3 := hn3 ▸ hlt
    have hgp3 : (3#32 * gap + 1#32).toNat = 3 * gap.toNat + 1 := by bv_omega
    ae_straight; exact ihg (3#32 * gap + 1#32, ()) _ (by dsimp only; bv_omega)
      ⟨by bv_omega, by rw [hgp3]; omega, rfl⟩
  · clear hc; ae_straight
    refine wp_loop_inv (ts := [i32]) (fun (gap, ()) mo => gap.toNat ≤ ncand.toNat ∧
        aeShellInv c s usz.toNat ncand.toNat lm1 R mo) (fun (gap, ()) _ => gap.toNat)
      (fun Jo hJo => by
        ae_straight; exact hJo (gap, ()) _ ⟨hgp_nc, tmp1, mclr1, htl1, hmclrl1, hca1, hm1⟩)
      ?_
    rintro _ ⟨gap, ⟨⟩⟩ mo ⟨hgp_le, tmpo, mclro, hto, hmco, hcao, hmo⟩ iho
    ae_straight; ae_split
    · have hgp_pos : 0 < gap.toNat := hc; clear hc; ae_straight
      refine wp_loop_inv (ts := [i32]) (fun (si, ()) msi => gap.toNat ≤ si.toNat ∧
          si.toNat ≤ ncand.toNat ∧ aeShellInv c s usz.toNat ncand.toNat lm1 R msi)
        (fun (si, ()) _ => ncand.toNat - si.toNat) ?_ ?_
      · intro Jsi hJsi; ae_straight
        exact hJsi (gap, ()) mo ⟨Nat.le_refl _, hgp_le, tmpo, mclro, hto, hmco, hcao, hmo⟩
      rintro _ ⟨si, ⟨⟩⟩ msi ⟨hsi_ge, hsi_le, tmpsi, mclrsi, htsi, hmcsi, hcasi, hmsi⟩ ihsi
      ae_straight; ae_split
      · have hsi_lt : si.toNat < ncand.toNat := hc; clear hc
        have hsi_t : (si.setWidth 64).toNat < tmpsi.length := by rw [bv_zext32_toNat]; omega
        have hsi_m : (si.setWidth 64).toNat < mclrsi.length := by rw [bv_zext32_toNat]; omega
        let vc := tmpsi[(si.setWidth 64).toNat]'hsi_t
        let vd := mclrsi[(si.setWidth 64).toNat]'hsi_m
        obtain ⟨iv, hiv_lt, hiv_eq⟩ := hcasi si.toNat hsi_lt
        have hvc_ws : ∃ i, i < usz.toNat ∧ vc = s.scratch.work_stk2[i]?.getD 0#32 := by
          refine ⟨iv, hiv_lt, ?_⟩
          have h1 : tmpsi[si.toNat]? = some vc := by
            dsimp only [vc]; rw [← bv_zext32_toNat si, List.getElem?_eq_getElem hsi_t]
          rw [hiv_eq] at h1; exact Option.some.inj h1.symm
        ae_straight
        refine wp_loop_break_group (brkTs := [i32]) (lpTs := [i32])
          (fun (sj, ()) msj => sj.toNat ≤ si.toNat ∧ aeShellInv c s usz.toNat ncand.toNat lm1 R msj)
          (fun nj (sj, ()) msj => nj = sj.toNat ∧ sj.toNat ≤ si.toNat ∧
            aeShellInv c s usz.toNat ncand.toNat lm1 R msj) ?_ ?_ ?_
        · rintro _ ⟨sj, ⟨⟩⟩ msj ⟨hsj_le, tmpj, mclrj, htj, hmcj, hcaj, hmsj⟩
          have hsj_t : (sj.setWidth 64).toNat < tmpj.length := by rw [bv_zext32_toNat]; omega
          have hsj_m : (sj.setWidth 64).toNat < mclrj.length := by rw [bv_zext32_toNat]; omega
          have hsi1 : (si + 1#32).toNat = si.toNat + 1 := by bv_omega
          ae_straight; exact ihsi (si + 1#32, ()) m (by dsimp only; rw [hsi1]; omega)
            ⟨by rw [hsi1]; omega, by rw [hsi1]; omega,
              tmpj.set sj.toNat vc, mclrj.set sj.toNat vd,
              by simp [htj], by simp [hmcj],
              andExtract_cands_set hcaj (by omega) hvc_ws,
              by simpa [vc, vd, bv_zext32_toNat, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                (by decide : 2 ^ 32 < 2 ^ 64))] using hm⟩
        · rintro Bsj Lsj nj ⟨sj, ⟨⟩⟩ msj hBsj hLsj ⟨rfl, hsj_le, tmpj, mclrj, htj, hmcj, hcaj, hmsj⟩
          have hsj_exit : Bsj (sj, ()) msj :=
            hBsj (sj, ()) msj ⟨hsj_le, tmpj, mclrj, htj, hmcj, hcaj, hmsj⟩
          ae_straight; ae_split; rotate_left; · ae_straight; exact hsj_exit
          have hsj_ge : gap.toNat ≤ sj.toNat := hc
          have hpj_n : (sj - gap).toNat = sj.toNat - gap.toNat := by bv_omega
          have hpj_m : ((sj - gap).setWidth 64).toNat < mclrj.length := by
            rw [bv_zext32_toNat, hmcj]; omega
          have hpj_t : ((sj - gap).setWidth 64).toNat < tmpj.length := by
            rw [bv_zext32_toNat, htj]; omega
          have hsj_t : (sj.setWidth 64).toNat < tmpj.length := by rw [bv_zext32_toNat, htj]; omega
          have hsj_m : (sj.setWidth 64).toNat < mclrj.length := by rw [bv_zext32_toNat, hmcj]; omega
          clear hc; ae_straight; ae_split; · ae_straight; exact hsj_exit
          clear hc
          refine wp_join_group (ts := []) (fun () mem' => mem' = msj)
            (fun _ ⟨⟩ msj' hm_eq => by
              subst msj'; ae_straight
              obtain ⟨ip, hip_lt, hip_eq⟩ := hcaj (sj.toNat - gap.toNat) (by omega)
              have hpc_ws : ∃ i, i < usz.toNat ∧
                  tmpj[((sj - gap).setWidth 64).toNat]'hpj_t =
                    s.scratch.work_stk2[i]?.getD 0#32 := by
                refine ⟨ip, hip_lt, ?_⟩
                have h1 : some (tmpj[((sj - gap).setWidth 64).toNat]'hpj_t) =
                    tmpj[sj.toNat - gap.toNat]? := by
                  rw [← hpj_n, ← bv_zext32_toNat (sj - gap)]
                  exact (List.getElem?_eq_getElem hpj_t).symm
                rw [hip_eq] at h1; exact Option.some.inj h1
              exact hLsj (sj - gap).toNat (sj - gap, ()) m (by rw [hpj_n]; omega)
                ⟨rfl, by rw [hpj_n]; omega,
                  tmpj.set sj.toNat (tmpj[((sj - gap).setWidth 64).toNat]'hpj_t),
                  mclrj.set sj.toNat (mclrj[((sj - gap).setWidth 64).toNat]'hpj_m),
                  by simp [htj], by simp [hmcj],
                  andExtract_cands_set hcaj (by
                    have hcv_le := hlen.core_ok.cur_vars_le; omega) hpc_ws,
                  by simpa [bv_zext32_toNat, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                    (by decide : 2 ^ 32 < 2 ^ 64))] using hm⟩)
            (fun J7 hJ7 => by
              ae_split
              · clear hc; ae_split
                · ae_straight; exact hsj_exit
                · clear hc; ae_straight; exact hJ7 () msj rfl
              · clear hc; ae_straight; exact hJ7 () msj rfl)
        · intro _ Lsj _ hLsj; ae_straight; exact hLsj si.toNat (si, ()) msi
            ⟨rfl, Nat.le_refl _, tmpsi, mclrsi, htsi, hmcsi, hcasi, hmsi⟩
      · clear hc; ae_straight
        have hdiv_lt : (gap / 3#32).toNat < gap.toNat := by
          rw [BitVec.toNat_udiv]; change gap.toNat / 3 < gap.toNat; omega
        exact iho (gap / 3#32, ()) msi (by dsimp only; exact hdiv_lt)
          ⟨Nat.le_trans (Nat.le_of_lt hdiv_lt) hgp_le, tmpsi, mclrsi, htsi, hmcsi, hcasi, hmsi⟩
    · clear hc; ae_straight; exact hk tmpo mclro mo hto hmco hcao hmo

public theorem ae_emit_gate_wp {Γ : Env} {maxA : Nat} {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} {usz : BitVec 32} {g_len g_cap g_cur : BitVec 64} {lhs : BitVec 32}
    {isel : Nat} {tmpi mclrw wsortw scri : List (BitVec 32)} {lmw : List (BitVec 8)}
    {R : Mem 64 → Prop} {mw : Mem 64} {Jg : Cont [i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hlen : FullState.LengthsOk c s)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA) (hmaxA : maxA ≤ congAndArityMax)
    (husz_cv : usz.toNat ≤ s.core.cur_vars)
    (hg_c1 : g_len.toNat ≤ g_cur.toNat) (hg_room : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ c.scratch_cap)
    (hws2_nd : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
      (s.scratch.work_stk2[j]?.getD 0#32).toNat ≠ (s.scratch.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ i < usz.toNat, (s.scratch.work_stk2[i]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    (hisel_lt : isel < usz.toNat) (hisel_cv : isel < s.scratch.work_stk2.length)
    (hlhs_ws : lhs = s.scratch.work_stk2[isel]'hisel_cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range usz.toNat).map fun j => (s.scratch.work_stk2[j]?.getD 0#32).toNat)))
    (hall_m2 : ∀ k, k < usz.toNat → k ≠ isel →
      (cnfOfClauses F_cur).EntailsClause (cnfClause
        [litNeg (s.scratch.work_stk2[isel]?.getD 0#32).toNat,
         litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]))
    (hscri : scri.length = c.scratch_cap)
    (hprei : ∀ idx < g_len.toNat, scri[idx]? = s.scratch.scratch_buf[idx]?)
    (hhii : ∀ idx, g_cap.toNat ≤ idx → scri[idx]? = s.scratch.scratch_buf[idx]?)
    (hseqi : CongGateSeqOk maxA F_cur s.core.cur_vars scri g_cur.toNat 0)
    (hmw : aeMem c s tmpi lmw mclrw wsortw scri R mw)
    (hJg : ∀ g_nx mn, aeEmitPost maxA c F_cur s g_len g_cap tmpi lmw mclrw wsortw R g_nx mn →
      wp Γ Q X (.jump Jg (.var g_nx, ())) mn) :
    wp Γ Q X (aeEmitGateExpr (V := Val) (L := Cont) g_cur lhs (usz - 1#32) usz
      c.pScratchBuf c.pWorkStk2 Jg) mw := by
  have hscr_u30 : c.scratch_cap < 2 ^ 30 := by have := c.hscr; unfold dimacsBound at this; omega
  have hg_scr0 : g_cur.toNat < scri.length := by omega
  let mword := if (usz - 1#32).ule 64#32 then usz - 1#32 else (3#32 <<< 28) ||| (usz - 1#32)
  obtain ⟨hm_ar, hm_tag⟩ := andExtract_mword_ok husz3 (by omega)
  unfold aeEmitGateExpr; ae_straight
  refine wp_join_group (ts := [i32]) (fun (mw_v, ()) mm => mw_v = mword ∧
      ∃ scrm : List (BitVec 32), scrm.length = c.scratch_cap ∧
        (∀ idx, idx < g_cur.toNat → scrm[idx]? = scri[idx]?) ∧
        (∀ idx, g_cap.toNat ≤ idx → scrm[idx]? = scri[idx]?) ∧
        scrm[g_cur.toNat]? = some lhs ∧ aeMem c s tmpi lmw mclrw wsortw scrm R mm) ?_ ?_
  · rintro _ ⟨mw_val, ⟨⟩⟩ mm ⟨hmw_eq, scrm, hs_len, hs_pre, hs_hi, hs_g0, hmm⟩
    subst hmw_eq; have hg_scr1 : (g_cur + 1#64).toNat < scrm.length := by bv_omega
    ae_straight
    have hs1 := andExtract_mword_scrm1 (mword := mword) hs_len hs_pre hs_hi (by bv_omega)
      hs_g0 hg_scr1 (by bv_omega)
    refine wp_loop_inv (ts := [i32, i32]) (fun (oi, k5, ()) m5 =>
        aeGateWriteInv c s usz.toNat isel g_cur g_cap lhs mword scri tmpi lmw mclrw wsortw
          R oi k5 m5)
      (fun (_, k5, ()) _ => usz.toNat - k5.toNat) ?_ ?_
    · intro J5 hJ5; ae_straight; exact hJ5 (0#32, 0#32, ()) m
        ⟨Nat.zero_le _, by split <;> rfl, _, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1,
          hs1.2.2.2.2, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ h => absurd h (Nat.not_lt_zero _), by simpa [hlhs_ws] using hm⟩
    rintro _ ⟨oi, k5, ⟨⟩⟩ m5 ⟨hk5_le, hoi, scrk, hscrk, hpk, hhk, hgk0, hgk1, hk_has,
      hk_mem, hm5⟩ ih5
    ae_straight; ae_split
    · have hk5_lt : k5.toNat < usz.toNat := hc
      have hk5_ws2_lt : (k5.setWidth 64).toNat < s.scratch.work_stk2.length := by
        rw [bv_zext32_toNat]; have := hlen.scratch_ok.work_stk2_len
        have := hlen.core_ok.cur_vars_le; omega
      clear hc; ae_straight
      refine wp_join_group (ts := [i32]) (fun (oi', ()) mo =>
          aeGateWriteBody c s isel g_cur g_cap lhs mword scri tmpi lmw mclrw wsortw
            R oi' (k5.toNat + 1) mo)
        ?_ ?_
      rotate_left
      · intro Jo hJo; ae_straight; ae_split
        · have hne_nat : k5.toNat ≠ isel := by
            intro h; apply hc; rw [hlhs_ws]
            have hk_w : (k5.setWidth 64).toNat = k5.toNat := bv_zext32_toNat k5
            have hk_len : k5.toNat < s.scratch.work_stk2.length := by rw [← hk_w]; exact hk5_ws2_lt
            exact list_getElem_congr (hk_w.trans h) hk5_ws2_lt hisel_cv
          have hoi_lt : oi.toNat < usz.toNat - 1 := by rw [hoi]; split <;> omega
          have hk5_len : k5.toNat < s.scratch.work_stk2.length := by
            rwa [← bv_zext32_toNat k5]
          obtain ⟨hidx_scr, hk5_ws2, hidx_eq⟩ := ae_gw g_cur oi k5 scrk.length
            s.scratch.work_stk2.length (by omega) (hscrk ▸ hscr_u30) hk5_len
          ae_straight
          have hstep := andExtract_gateLoop_write_step hk5_lt hisel_lt
            (by have : congAndArityMax = 1000000 := rfl; omega) hne_nat hoi
            hscrk (by omega) hg_cap hk5_len hpk hgk0 hgk1 hk_has hk_mem hidx_eq hhk
          have hk5_mod := Nat.mod_eq_of_lt
            (Nat.lt_trans (BitVec.isLt k5) (by decide : 2 ^ 32 < 2 ^ 64))
          exact hJo (oi + 1#32, ()) _ ⟨hstep.1, _, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
            hstep.2.2.2.2.1, hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2,
            by simpa [bv_zext32_toNat, hk5_mod] using hm⟩
        · have hk5_is : k5.toNat = isel := by
            have hk5_len : k5.toNat < s.scratch.work_stk2.length := by
              rwa [← bv_zext32_toNat k5]
            have heq : (s.scratch.work_stk2[k5.toNat]?.getD 0#32).toNat =
                (s.scratch.work_stk2[isel]?.getD 0#32).toNat := by
              rw [List.getElem?_eq_getElem hk5_len, List.getElem?_eq_getElem hisel_cv,
                Option.getD_some, Option.getD_some]
              exact congrArg BitVec.toNat (by simpa [hlhs_ws] using hc)
            exact Classical.byContradiction fun hne => hws2_nd k5.toNat hk5_lt isel hisel_lt hne heq
          clear hc; ae_straight; exact hJo (oi, ()) _ ⟨by rw [hoi]; split <;> split <;> omega,
            scrk, hscrk, hpk, hhk, hgk0, hgk1, fun j hj1 hj2 => hk_has j (by omega) hj2,
            fun t ht => match hk_mem t ht with | ⟨j, hj1, hj2, hsq⟩ => ⟨j, by omega, hj2, hsq⟩, hm5⟩
      · rintro _ ⟨oi', ⟨⟩⟩ mo ⟨hoi', scrk', hs1', hs2', hs3', hs4', hs5', hs6', hs7', hmo⟩
        have hk5n : (k5 + 1#32).toNat = k5.toNat + 1 := by bv_omega
        ae_straight; exact ih5 (oi', k5 + 1#32, ()) mo (by dsimp only; rw [hk5n]; omega)
          ⟨by rw [hk5n]; omega, by rw [hk5n]; exact hoi', scrk', hs1', hs2', hs3',
            hs4', hs5', by rw [hk5n]; exact hs6', by rw [hk5n]; exact hs7', hmo⟩
    · have hk5_eq : k5.toNat = usz.toNat := by bv_omega
      have hdone := andExtract_gateLoop_done hisel_lt husz3 husz_maxA husz_cv hg_c1 hg_room
        hg_cap hscrk hws2_lt hisel_cv hent hall_m2 hm_ar hm_tag
        (andExtract_mword_no_flag husz3 (by omega)) hprei hhii hseqi hpk hhk
        (by simpa [hlhs_ws, List.getElem?_eq_getElem hisel_cv] using hgk0) hgk1 hk5_eq hoi
        hk_has hk_mem
      ae_straight; exact hJg (g_cur + 2#64 + (usz - 1#32).setWidth 64) _
        ⟨hdone.1, hdone.2.1, scrk, hscrk, hdone.2.2.1, hdone.2.2.2.1, hdone.2.2.2.2, hm5⟩
  · intro Jm hJm
    have hm_p := andExtract_mword_pre (g_cap := g_cap) (csel := lhs) hscri hg_scr0 (by omega)
    ae_straight; ae_split
    · have hle : (usz - 1#32).toNat ≤ 64 := by bv_omega
      clear hc; ae_straight; exact hJm (usz - 1#32, ()) _ ⟨ae_mword_le usz hle, _,
        hm_p.1, hm_p.2.1, hm_p.2.2.1, by simpa [hlhs_ws] using hm_p.2.2.2, by assumption⟩
    · have hgt : ¬ (usz - 1#32).toNat ≤ 64 := by bv_omega
      clear hc; ae_straight; exact hJm ((3#32 <<< 28) ||| (usz - 1#32), ()) _
        ⟨ae_mword_gt usz hgt, _, hm_p.1, hm_p.2.1, hm_p.2.2.1,
          by simpa [hlhs_ws] using hm_p.2.2.2, by assumption⟩

public theorem ae_cinz_step_wp {Γ : Env} {maxA : Nat} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} {usz ncand : BitVec 32}
    {g_len g_cap tick_lim g_cur ticks : BitVec 64} {sn lhs : BitVec 32} {isel : Nat}
    {tmpi mclri wsorti scri : List (BitVec 32)} {lmi : List (BitVec 8)} {R : Mem 64 → Prop}
    {mi : Mem 64} {J6 : Cont [i64, i64, i32]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hlen : FullState.LengthsOk c s) (hdense : FullDenseInvW c F0 F_cur s)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA) (hmaxA : maxA ≤ congAndArityMax)
    (husz_cv : usz.toNat ≤ s.core.cur_vars) (_hg_le : g_len.toNat ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ c.scratch_cap)
    (hws2_nd : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
      (s.scratch.work_stk2[j]?.getD 0#32).toNat ≠ (s.scratch.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ i < usz.toNat, (s.scratch.work_stk2[i]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range usz.toNat).map fun j => (s.scratch.work_stk2[j]?.getD 0#32).toNat)))
    (hisel_lt : isel < usz.toNat) (hlhs_ws : lhs = s.scratch.work_stk2[isel]'(by
      have := hlen.scratch_ok.work_stk2_len; have := hlen.core_ok.cur_vars_le; omega))
    (hg_c1 : g_len.toNat ≤ g_cur.toNat) (hg_c2 : g_cur.toNat ≤ g_cap.toNat)
    (hg_room : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat)
    (hsn_le : sn.toNat ≤ usz.toNat - 1) (_hti : tmpi.length = c.max_vars)
    (hlmi : lmi.length = 2 * c.max_vars) (hmci : mclri.length = c.max_vars)
    (hwsi : wsorti.length = 2 * c.max_vars) (hscri : scri.length = c.scratch_cap)
    (hprei : ∀ idx < g_len.toNat, scri[idx]? = s.scratch.scratch_buf[idx]?)
    (hhii : ∀ idx, g_cap.toNat ≤ idx → scri[idx]? = s.scratch.scratch_buf[idx]?)
    (hseqi : CongGateSeqOk maxA F_cur s.core.cur_vars scri g_cur.toNat 0)
    (hbi : aeBit0Ok c s.scratch.work_stk2 usz.toNat lmi)
    (hsurvi : ∀ r < sn.toNat, ∃ k < usz.toNat,
      mclri[r]?.getD 0#32 = (s.scratch.work_stk2[k]?.getD 0#32) ^^^ 1#32)
    (hmi : aeMem c s tmpi lmi mclri wsorti scri R mi)
    (hJ6 : ∀ g_nx tk_nx sn_nx mn,
      aeCiNextInv maxA c F_cur s usz.toNat ncand.toNat g_len g_cap tmpi R g_nx sn_nx mn →
      wp Γ Q X (.jump J6 (.var g_nx, (.var tk_nx, (.var sn_nx, ())))) mn) :
    wp Γ Q X (ae_cinzStepExpr (V := Val) (L := Cont) g_cur ticks sn lhs (lhs ^^^ 1#32)
      (BitVec.ofNat 64 s.core.cur_vars <<< 1#64) (usz - 1#32) tick_lim usz
      c.pScratchBuf c.pWorkStk2 c.pMinClr c.pWsort c.pWvec c.pWstk c.pLitMark J6) mi := by
  have hcl := hdense.1.core_ok; have hsc := hdense.1.scratch_ok
  have hcv_le := hcl.cur_vars_le; have hwvl := hcl.wvec_len; have hwsl := hcl.wstk_len_arr
  have hsl := hsc.scratch_buf_len; have hmaxv := c.hmaxv; have hws2l := hsc.work_stk2_len
  have hscr_u30 : c.scratch_cap < 2 ^ 30 := by have := c.hscr; unfold dimacsBound at this; omega
  have husz_u31 : usz.toNat < 2 ^ 31 := by have : congAndArityMax = 1000000 := rfl; omega
  have hisel_cv : isel < s.scratch.work_stk2.length := by omega
  let not_lhs := lhs ^^^ 1#32
  have hlhs_lt : lhs.toNat < 2 * s.core.cur_vars := by
    rw [hlhs_ws]; have q := hws2_lt isel hisel_lt
    rwa [List.getElem?_eq_getElem hisel_cv, Option.getD_some] at q
  have hnl_lt : not_lhs.toNat < 2 * s.core.cur_vars := andExtract_not_lt hlhs_lt
  have hnl_lm : (not_lhs.setWidth 64).toNat < lmi.length := by rw [bv_zext32_toNat, hlmi]; omega
  obtain ⟨hnl_w0, hnl_w1⟩ := andExtract_wvec_bds hwvl hcv_le hmaxv hnl_lt
  unfold ae_cinzStepExpr; dsimp only [aeMem] at hmi; ae_straight
  refine wp_join_group (ts := [i64, i64, i32]) (fun (g_nx, tk_nx, sn_nx, ()) mn =>
      aeCiNextInv maxA c F_cur s usz.toNat ncand.toNat g_len g_cap tmpi R g_nx sn_nx mn)
    (fun _ ⟨g_nx, tk_nx, sn_nx, ⟨⟩⟩ mn hinv => hJ6 g_nx tk_nx sn_nx mn hinv) ?_
  intro J7 hJ7; ae_split
  rotate_left
  · clear hc; ae_straight; exact hJ7 (g_cur, ticks, sn, ()) mi
      ⟨hg_c1, hg_c2, hsn_le, lmi, mclri, wsorti, scri, hlmi, hmci, hwsi, hscri,
        hprei, hhii, hseqi, hbi,
        (fun r hr => by
          obtain ⟨k, hk, heq⟩ := hsurvi r hr
          exact ⟨k, hk, by rw [heq, bv32_xor1_eq_litNeg]⟩),
        hmi⟩
  clear hc; ae_straight
  let off64 := BitVec.setWidth 64 (s.core.wvec[(not_lhs.setWidth 64 <<< 1#64).toNat]'hnl_w0)
  let wend64 := off64 +
    BitVec.setWidth 64 (s.core.wvec[(not_lhs.setWidth 64 <<< 1#64 + 1#64).toNat]'hnl_w1)
  have hw_ok := andExtract_scan_bounds hdense hnl_lt hnl_w0 hnl_w1
  have hwend_bd : wend64.toNat ≤ c.wcap := by dsimp only [wend64, off64]; exact hw_ok.2.1
  refine wp_join_group (ts := [i64, i64, i32]) (fun (tkw, _wp, seen_n, ()) mw =>
      seen_n.toNat ≤ usz.toNat - 1 ∧ ∃ lmw wsortw,
        aeScanKInv c F_cur s usz.toNat isel not_lhs tmpi mclri wsortw scri R seen_n lmw wsortw mw)
    ?_ ?_
  · rintro _ ⟨tkw, _, seen_n, ⟨⟩⟩ mw ⟨hsnw_le, lmw, wsortw, hlwm, hws_w, hmkw, hb0w,
      hb4w, hseen_ok, hcntw, hentw, hmw⟩
    ae_straight
    refine wp_join_group (ts := [i64]) (fun (g_nx, ()) mg =>
        aeEmitPost maxA c F_cur s g_len g_cap tmpi lmw mclri wsortw R g_nx mg)
      (fun _ ⟨g_nx, ⟨⟩⟩ mg ⟨hgna, hgnb, scr3, hscr3, hpre3, hhi3, hseq3, hmg⟩ => by
        ae_straight
        refine wp_loop_inv (ts := [i32, i32]) (fun (sw, sr, ()) mk =>
            aeSurvLoopInv c s usz.toNat sn.toNat seen_n.toNat tmpi wsortw scr3 R sw sr mk)
          (fun (_, sr, ()) _ => sn.toNat - sr.toNat) ?_ ?_
        · intro Jf hJf; ae_straight; exact hJf (0#32, 0#32, ()) mg
            ⟨Nat.zero_le _, Nat.zero_le _, lmw, mclri, hlwm, hmci, hmkw, hb0w, hb4w,
              fun _ h => absurd h (Nat.not_lt_zero _),
              (fun r _ hr => by obtain ⟨k, hk, heq⟩ := hsurvi r hr
                                exact ⟨k, hk, by rw [heq, bv32_xor1_eq_litNeg]⟩),
              hmg⟩
        rintro _ ⟨sw, sr, ⟨⟩⟩ mk ⟨hsr_le, hsw_le, lmf, mclrf, hlmf, hmcf, hmkf,
          hb0f, hb4f, hsvf, htailf, hmkf_m⟩ ihf
        ae_straight; ae_split
        · have hsr_lt : sr.toNat < sn.toNat := hc; clear hc
          have ⟨hsl_ok, htail_nx, hsv_nx⟩ :=
            andExtract_surv_step (_lm := lmf) hsr_lt hsw_le (by omega) hmcf hsvf htailf
          have hsr_mc : (sr.setWidth 64).toNat < mclrf.length := by
            rw [bv_zext32_toNat, hmcf]; omega
          have hsl_lm : ((mclrf[(sr.setWidth 64).toNat]'hsr_mc).setWidth 64).toNat <
              lmf.length := by
            rcases hsl_ok with ⟨k, hk, hsk⟩
            have := bv32_xor1_lt_even (hws2_lt k hk)
            change litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat < 2 * s.core.cur_vars at this
            rw [bv_zext32_toNat, list_getElem_congr (bv_zext32_toNat sr) hsr_mc (by omega),
              hsk, hlmf]
            omega
          have hsr1 : (sr + 1#32).toNat = sr.toNat + 1 := by bv_omega
          ae_straight
          refine wp_join_group (ts := [i32]) (fun (sw', ()) mk' =>
              sw'.toNat ≤ sr.toNat + 1 ∧ ∃ lmf' mclrf', lmf'.length = 2 * c.max_vars ∧
                mclrf'.length = c.max_vars ∧ aeMarkInv c s.scratch.work_stk2 usz.toNat lmf' ∧
                (∀ k, k < usz.toNat → (lmf'[litNeg (s.scratch.work_stk2[k]?.getD
                  0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
                (∀ l, l < 2 * c.max_vars → (lmf'[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
                  ∃ r, r < seen_n.toNat ∧ (wsortw[r]?.getD 0#32).toNat = l) ∧
                aeSurvOk s.scratch.work_stk2 mclrf' usz.toNat sw'.toNat ∧
                (∀ r, sr.toNat + 1 ≤ r → r < sn.toNat → ∃ k, k < usz.toNat ∧
                  (mclrf'[r]?.getD 0#32).toNat =
                    litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat) ∧
                aeMem c s tmpi lmf' mclrf' wsortw scr3 R mk')
            (fun _ ⟨sw', ⟨⟩⟩ mk' ⟨hsw', lmf', mclrf', h1, h2, h3, h4, h5, h6, h7, h8⟩ => by
              ae_straight; exact ihf (sw', sr + 1#32, ()) mk' (by dsimp only; rw [hsr1]; omega)
                ⟨by rw [hsr1]; omega, by rw [hsr1]; exact hsw', lmf', mclrf', h1, h2, h3, h4, h5,
                  h6, by rw [hsr1]; exact h7, h8⟩) ?_
          intro Js hJs; ae_straight; ae_split
          · have hsw_mc : (sw.setWidth 64).toNat < mclrf.length := by
              rw [bv_zext32_toNat, hmcf]; omega
            have hsw1 : (sw + 1#32).toNat = sw.toNat + 1 := by bv_omega
            let mclrf' := mclrf.set (sw.setWidth 64).toNat
              (mclrf[(sr.setWidth 64).toNat]'hsr_mc)
            clear hc; ae_straight; exact hJs (sw + 1#32, ()) m
              ⟨by rw [hsw1]; exact Nat.succ_le_succ hsw_le, lmf, mclrf', hlmf,
                by simp [mclrf', hmcf], hmkf, hb0f, hb4f,
                by simpa only [mclrf', bv_zext32_toNat, hsw1] using hsv_nx,
                by simpa only [mclrf', bv_zext32_toNat, hsr1] using htail_nx,
                by simpa only [mclrf', bv_zext32_toNat] using hm⟩
          · have hsl_lm0 : (mclrf[sr.toNat]'(by omega)).toNat < lmf.length := by
              rw [bv_zext32_toNat] at hsl_lm; exact hsl_lm
            have hnot4 : lmf[(mclrf[sr.toNat]'(by omega)).toNat]'hsl_lm0 &&& 4#8 = 0#8 := by
              apply BitVec.eq_of_toNat_eq
              have hm32 : lmf[(mclrf[sr.toNat]'(by omega)).toNat].toNat < 2 ^ 32 :=
                Nat.lt_trans (BitVec.isLt _) (by decide)
              simpa [BitVec.toNat_setWidth, BitVec.toNat_and, Nat.mod_eq_of_lt hm32] using
                congrArg BitVec.toNat hc
            have ⟨hmkf', hb0f', hb4f'⟩ := andExtract_surv_else_ok hlmf hmkf hb0f hb4f
              (by simpa [bv_zext32_toNat] using hsl_ok) _ hnot4
            let lmf' := lmf.set ((mclrf[(sr.setWidth 64).toNat]'hsr_mc).setWidth 64).toNat 1#8
            clear hc; ae_straight; exact hJs (sw, ()) m ⟨Nat.le_trans hsw_le (Nat.le_succ _),
              lmf', mclrf, by simp [lmf', hlmf], hmcf,
              by simpa only [lmf', bv_zext32_toNat] using hmkf',
              by simpa only [lmf', bv_zext32_toNat] using hb0f',
              by simpa only [lmf', bv_zext32_toNat] using hb4f',
              hsvf, fun r hr1 hr2 => htailf r (by omega) hr2,
              by simpa only [lmf', bv_zext32_toNat] using hm⟩
        · have hsr_eq : sr.toNat = sn.toNat := by omega
          have hsw_le' : sw.toNat ≤ usz.toNat - 1 := by omega
          clear hc; ae_straight
          refine wp_loop_inv (ts := [i32]) (fun (sc, ()) mc =>
              aeSeenClrInv c s usz.toNat sw.toNat seen_n.toNat tmpi mclrf wsortw scr3 R sc mc)
            (fun (sc, ()) _ => seen_n.toNat - sc.toNat)
            (fun Js hJs => by ae_straight; exact hJs (0#32, ()) mk ⟨Nat.zero_le _, lmf, hlmf,
              hmkf, hb0f,
              fun l hl hne => by
                rcases hb4f l hl hne with ⟨r, hr, hgr⟩; exact ⟨r, Nat.zero_le _, hr, hgr⟩,
              hmkf_m⟩) ?_
          rintro _ ⟨sc, ⟨⟩⟩ mc ⟨hsc_le, lmc, hlmc, hmkc, hb0c, hb4c, hmc⟩ ihs
          ae_straight; ae_split
          · have hsc_lt : sc.toNat < seen_n.toNat := hc; clear hc
            have hsc_ws : (sc.setWidth 64).toNat < wsortw.length := by
              rw [bv_zext32_toNat, hws_w]; omega
            have hsl_seen := hseen_ok sc.toNat hsc_lt
            rw [List.getElem?_eq_getElem (by rw [hws_w]; omega), Option.getD_some] at hsl_seen
            have hsl_lm : (wsortw[(sc.setWidth 64).toNat]'hsc_ws).toNat < lmc.length := by
              rcases hsl_seen with ⟨k, hk, hsk⟩
              have hlt := bv32_xor1_lt_even (hws2_lt k hk)
              unfold litNeg at hsk
              rw [list_getElem_congr (bv_zext32_toNat sc) hsc_ws (by omega), hsk, hlmc]; omega
            have hsc1 : (sc + 1#32).toNat = sc.toNat + 1 := by bv_omega
            have ⟨hmkc', hb0c', hb4c'⟩ :=
              andExtract_seen_clr_step hlmc hmkc hb0c hb4c hsl_seen hsl_lm
              (by rw [List.getElem?_eq_getElem (by rw [hws_w]; omega), Option.getD_some])
            ae_straight; exact ihs (sc + 1#32, ()) m (by dsimp only; rw [hsc1]; omega)
              ⟨by rw [hsc1]; omega, _, by simp [hlmc], hmkc', hb0c', by rw [hsc1]; exact hb4c',
                by simpa [bv_zext32_toNat, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                  (by decide : 2 ^ 32 < 2 ^ 64))] using hm⟩
          · have hsc_eq : sc.toNat = seen_n.toNat := by omega
            have hb4_all : ∀ l, l < 2 * c.max_vars → (lmc[l]?.getD 0#8 &&& 4#8) = 0#8 :=
              fun l hl => by
                refine Classical.byContradiction fun hne => ?_
                rcases hb4c l hl hne with ⟨r, hr1, hr2, _⟩; omega
            ae_straight; exact hJ7 (g_nx, tkw, sw, ()) mc ⟨hgna, hgnb, hsw_le', lmc, mclrf,
              wsortw, scr3, hlmc, hmcf, hws_w, hscr3, hpre3, hhi3, hseq3, ⟨hmkc, hb0c, hb4_all⟩,
              hsvf, hmc⟩) ?_
    · intro Jg hJg; ae_split
      · have hsn_eq : seen_n.toNat = usz.toNat - 1 := by bv_omega
        rw [hsn_eq] at hcntw
        have hnl_nat : not_lhs.toNat = litNeg (s.scratch.work_stk2[isel]?.getD 0#32).toNat := by
          dsimp only [not_lhs]
          rw [hlhs_ws, bv32_xor1_eq_litNeg, List.getElem?_eq_getElem hisel_cv, Option.getD_some]
        have hall_m2 := andExtract_all_good_m2 hisel_lt andExtractSeenGood hnl_nat hcntw hentw
        exact ae_emit_gate_wp hlen husz3 (by omega) hmaxA husz_cv hg_c1 hg_room hg_cap
          hws2_nd hws2_lt hisel_lt hisel_cv hlhs_ws hent hall_m2 hscri hprei hhii hseqi hmw
          (fun g_nx mn hpost => hJg (g_nx, ()) mn hpost)
      · clear hc; ae_straight; exact hJg (g_cur, ()) _
          ⟨hg_c1, hg_c2, scri, hscri, hprei, hhii, hseqi, hmw⟩
  · intro Jw hJw; ae_straight
    refine wp_loop_inv (ts := [i64, i64, i32])
      (fun (tkw, w_idx, seen_nc, ()) mw =>
        off64.toNat ≤ w_idx.toNat ∧ aeScanKOuterInv c F_cur s usz.toNat isel not_lhs
          tmpi mclri scri R wend64 w_idx seen_nc mw)
      (fun (_, w_idx, _, ()) _ => wend64.toNat - w_idx.toNat)
      (fun L0 hL0 => by
        ae_straight
        have hinit := andExtract_scan_init_mask_ok (F_cur := F_cur) (isel := isel) 4#8
          andExtractSeenGood (fun _ _ => rfl) hws2_lt hcv_le hbi.2.2 not_lhs
        exact hL0 (ticks, off64, 0#32, ()) mi
          ⟨Nat.le_refl _, hw_ok.1, hw_ok.2.2, lmi, wsorti, hlmi, hwsi, hbi.1, hbi.2.1,
            fun l hl hne => absurd (hbi.2.2 l hl) hne, fun _ h => absurd h (Nat.not_lt_zero _),
            hinit.1, hinit.2, hmi⟩)
        (fun _ ⟨tkw, w_idx, seen_nc, ⟨⟩⟩ mw ⟨hw_ge, hw_le, hslice, lmw, wsortw, hlmw, hwsw, hmkw,
            hb0w, hb4w, hsw, hcntw, hentw, hmw⟩ ihw => by
          have hsn_le_w : seen_nc.toNat ≤ usz.toNat - 1 := by
            have hle := andExtract_countP_le_excl usz.toNat isel
              (andExtractSeenGood lmw s.scratch.work_stk2)
            simp [hisel_lt] at hle; rw [hcntw]; exact hle
          have hw_exit := hJw (tkw, w_idx, seen_nc, ()) mw
            ⟨hsn_le_w, lmw, wsortw, hlmw, hwsw, hmkw, hb0w, hb4w, hsw, hcntw, hentw, hmw⟩
          ae_straight; ae_split; rotate_left; · ae_straight; exact hw_exit
          have hw_lt : w_idx.toNat < wend64.toNat := andExtract_wend_lt_nl hnl_w0 hnl_w1 hc
          clear hc; ae_straight; ae_split; rotate_left; · ae_straight; exact hw_exit
          clear hc; have hrem_pos : 0 < wend64.toNat - w_idx.toNat := by omega
          obtain ⟨w0, hw0_some, hw0_cases⟩ := slice_pop_step hslice hrem_pos
          have hw_wstk : w_idx.toNat < s.core.wstk.length := by omega
          have hw0_eq : s.core.wstk[w_idx.toNat]'hw_wstk = w0 :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact hw0_some)
          ae_straight
          refine wp_join_group (ts := [i64, i32]) (fun (w_nx, sn_nx, ()) mv =>
              w_idx.toNat < w_nx.toNat ∧ aeScanKOuterInv c F_cur s usz.toNat isel not_lhs
                tmpi mclri scri R wend64 w_nx sn_nx mv)
            (fun _ ⟨w_nx, sn_nx, ⟨⟩⟩ mv ⟨hwn_gt, hwn_le, hsn, lmv, wsortv, hlmv, hwsv,
                hmkv, hb0v, hb4v, hsvv, hcntv, hentv, hmv⟩ => by
              ae_straight; exact ihw (tkw + 1#64, w_nx, sn_nx, ()) mv (by dsimp only; omega)
                ⟨by dsimp only; omega, hwn_le, hsn, lmv, wsortv, hlmv, hwsv,
                  hmkv, hb0v, hb4v, hsvv, hcntv, hentv, hmv⟩) ?_
          intro Jv hJv; ae_split
          · have hbin := hc; clear hc
            rcases hw0_cases with ⟨_, hent_bin, hslice_nx⟩ | ⟨hzero, _⟩
            · rw [hw0_eq]
              have hst := andExtract_watch_step (w_nx := w_idx + 1#64) (d := 1) Nat.zero_lt_one
                (by bv_omega) (by bv_omega) hslice_nx
              refine wp_join_group (ts := [i32]) (fun (mc_nx, ()) mm => ∃ lmv wsortv,
                  aeScanKInv c F_cur s usz.toNat isel not_lhs tmpi mclri wsortv scri R
                    mc_nx lmv wsortv mm)
                (fun _ ⟨mc_nx, ⟨⟩⟩ mm ⟨lmv, wsortv, h⟩ => hJv (w_idx + 1#64, mc_nx, ()) mm
                  ⟨hst.1, hst.2.1, hst.2.2, lmv, wsortv, h⟩) ?_
              intro Jm hJm
              have hstay : Jm (seen_nc, ()) mw := hJm (seen_nc, ()) mw
                ⟨lmw, wsortw, hlmw, hwsw, hmkw, hb0w, hb4w, hsw, hcntw, hentw, hmw⟩
              ae_straight; ae_split
              · have hot_lt_nat : (w0 &&& 2147483647#32).toNat < 2 * s.core.cur_vars := by
                  have h1 : (w0 &&& 2147483647#32).toNat <
                      2 * (s.core.cur_vars % 2 ^ 64) % 2 ^ 64 := hc
                  have := hcv_le; omega
                clear hc; ae_straight; ae_split
                · have hot_ne := hc; clear hc; let other := w0 &&& 2147483647#32
                  have hot_lm : (other.setWidth 64).toNat < lmw.length := by
                    rw [bv_zext32_toNat, hlmw]; dsimp only [other]; omega
                  ae_straight; ae_split
                  · have hmk_eq5 : BitVec.setWidth 32 (lmw[(other.setWidth 64).toNat]'hot_lm) &&&
                        5#32 = 1#32 := hc
                    have hnl_eq : not_lhs = (s.scratch.work_stk2[isel]?.getD 0#32) ^^^ 1#32 := by
                      dsimp only [not_lhs]
                      rw [hlhs_ws, List.getElem?_eq_getElem hisel_cv, Option.getD_some]
                    ae_straight
                    have hot_lt_max : other.toNat < lmw.length := by
                      rw [hlmw]; exact Nat.lt_of_lt_of_le hot_lt_nat (Nat.mul_le_mul_left 2 hcv_le)
                    have hset8 : BitVec.setWidth 8 (BitVec.setWidth 32 lmw[other.toNat] |||
                        BitVec.ofNat 32 4) = lmw[(other.setWidth 64).toNat]'hot_lm ||| 4#8 := by
                      apply BitVec.eq_of_toNat_eq
                      rw [list_getElem_congr (bv_zext32_toNat other).symm hot_lt_max hot_lm]
                      simp [BitVec.toNat_or, BitVec.toNat_setWidth]
                    dsimp only [Arg.val, lift2] at hm
                    have hm' : aeMem c s tmpi (lmw.set (other.setWidth 64).toNat
                        (lmw[(other.setWidth 64).toNat]'hot_lm ||| 4#8)) mclri
                        (wsortw.set (seen_nc.setWidth 64).toNat other) scri R m := by
                      rw [← hset8, bv_zext32_toNat other, bv_zext32_toNat seen_nc]
                      dsimp only [aeMem, other]; exact hm
                    have hst_m := andExtract_scank_step_ok hisel_lt hws2_nd hlmw hwsw hmkw hb0w hb4w
                      hsw hcntw hnl_eq husz_u31 (by omega)
                      (Nat.lt_of_lt_of_le hot_lt_nat (Nat.mul_le_mul_left 2 hcv_le)) hot_ne hot_lm
                      hmk_eq5 hent_bin hentw hm'
                    exact hJm (seen_nc + 1#32, ()) _ hst_m
                  · clear hc; ae_straight; exact hstay
                · clear hc; ae_straight; exact hstay
              · clear hc; ae_straight; exact hstay
            · rw [hw0_eq] at hbin; exact absurd hzero (by simpa using hbin)
          · have hnonbin := hc; clear hc
            rcases hw0_cases with ⟨hne0, _⟩ | ⟨_, hrem2, _, _, _, hslice_nx⟩
            · rw [hw0_eq] at hnonbin; exact absurd (by simpa using hnonbin) hne0
            · ae_straight; ae_split
              · exact False.elim
                  (andExtract_wend_uge_false_nl hnl_w0 hnl_w1 hwend_bd c.hwcap hrem2 hc)
              · clear hc; ae_straight
                have hst := andExtract_watch_step (w_nx := w_idx + 1#64 + 1#64) (d := 2) (by decide)
                  (by bv_omega) (by bv_omega) hslice_nx
                exact hJv (w_idx + 1#64 + 1#64, seen_nc, ()) mw
                  ⟨hst.1, hst.2.1, hst.2.2, lmw, wsortw, hlmw, hwsw, hmkw, hb0w, hb4w, hsw, hcntw,
                    hentw, hmw⟩)

end LeanQbe.T.Examples.Kissat.Proof.Congruence
