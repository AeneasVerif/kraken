/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.Bmc.Src.Module
public import LeanQbe.T.Examples.Cec.Bmc.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
public import LeanQbe.T.Examples.Cec.Bmc.Proofs.Common
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for the BMC Frame Emitters (`Cec/Bmc/Proofs/Emit.lean`)

Proves `bmc_remap_wp`, `bmc_lmap0_wp`, `bmc_emit_ands_wp`, `bmc_emit_guard_wp`, and
`bmc_advance_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Bmc.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc

/-! ## 1. Pure `Bmc.remap` Branch Lemmas -/

private theorem u32_shr1_toNat_bv (l : BitVec 32) :
    ((⟨l⟩ : UInt32) >>> 1).toNat = l.toNat / 2 := by
  change (l >>> (1#32 % 32#32)).toNat = l.toNat / 2
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv_shr1_zero_iff (l : BitVec 32) : l >>> 1 = 0#32 ↔ l.toNat / 2 = 0 := by
  rw [BitVec.toNat_eq]; simp [Nat.shiftRight_eq_div_pow]

private theorem u32_and1_bv (l : BitVec 32) : ((⟨l⟩ : UInt32) &&& 1).toBitVec = l &&& 1#32 := rfl

private theorem remap_eq_c {I L : Nat} {lm : Array UInt32} {pib base : Nat} {l : BitVec 32}
    (h0 : l.toNat / 2 = 0) : (Bmc.remap I L lm pib base ⟨l⟩).toBitVec = l &&& 1#32 := by
  unfold Bmc.remap
  simp only [u32_shr1_toNat_bv, h0, ↓reduceIte]
  rfl

private theorem remap_eq_pi {I L : Nat} {lm : Array UInt32} {base : Nat} {pib l : BitVec 32}
    (h0 : ¬ l.toNat / 2 = 0) (h1 : l.toNat / 2 ≤ I) :
    (Bmc.remap I L lm pib.toNat base ⟨l⟩).toBitVec =
      2#32 * (pib + l >>> 1 - 1#32) ^^^ l &&& 1#32 := by
  unfold Bmc.remap
  simp only [u32_shr1_toNat_bv, h0, h1, ↓reduceIte, UInt32.toBitVec_xor, u32_and1_bv]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_sub,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UInt32.toNat_toBitVec,
    UInt32.toNat_ofNat', Nat.pow_one]
  omega

private theorem remap_eq_lm {I L : Nat} {lm : Array UInt32} {pib base : Nat} {l : BitVec 32}
    (h0 : ¬ l.toNat / 2 = 0) (h1 : ¬ l.toNat / 2 ≤ I) (h2 : l.toNat / 2 ≤ I + L) :
    (Bmc.remap I L lm pib base ⟨l⟩).toBitVec =
      (lm.getD (l.toNat / 2 - I - 1) 0).toBitVec ^^^ l &&& 1#32 := by
  unfold Bmc.remap
  simp only [u32_shr1_toNat_bv, h0, h1, h2, ↓reduceIte, UInt32.toBitVec_xor, u32_and1_bv]

private theorem remap_eq_base {L : Nat} {lm : Array UInt32} {pib : Nat}
    {sI sL base l : BitVec 32} (hL : sL.toNat = L)
    (h0 : ¬ l.toNat / 2 = 0) (h1 : ¬ l.toNat / 2 ≤ sI.toNat)
    (h2 : ¬ l.toNat / 2 ≤ sI.toNat + L) :
    (Bmc.remap sI.toNat L lm pib base.toNat ⟨l⟩).toBitVec =
      2#32 * (base + l >>> 1 - sI - sL - 1#32) ^^^ l &&& 1#32 := by
  unfold Bmc.remap
  simp only [u32_shr1_toNat_bv, h0, h1, h2, ↓reduceIte, UInt32.toBitVec_xor, u32_and1_bv]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_sub,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UInt32.toNat_toBitVec,
    UInt32.toNat_ofNat', Nat.pow_one]
  omega

private theorem wcU32List_getElem_eq (a : Array UInt32) (i : Nat)
    (h : i < (wcU32List a).length) : (wcU32List a)[i] = (a.getD i 0).toBitVec := by
  have hi : i < a.size := by simpa using h
  simp [wcU32List, Array.getD, hi, Array.getElem_toList]

private theorem u32_mk_getElem_wcU32List (a : Array UInt32) (i : Nat)
    (h : i < (wcU32List a).length) :
    ({ toBitVec := (wcU32List a)[i] } : UInt32) = a.getD i 0 := by
  rw [wcU32List_getElem_eq]

private theorem pref_set_step {α : Type} {xs : List α} {f : Nat → α} {j : Nat}
    (hj : j < xs.length) (hPref : ∀ k < j, xs[k]? = some (f k)) :
    ∀ k < j + 1, (xs.set j (f j))[k]? = some (f k) := by
  intro k hk
  by_cases hkj : k = j
  · subst hkj; rw [List.getElem?_set_self hj]
  · rw [List.getElem?_set_ne (Ne.symm hkj)]; exact hPref k (by omega)

private theorem eq_wcU32List_map {xs : List (BitVec 32)} {a : Array UInt32}
    {f : UInt32 → UInt32} (hLen : xs.length = a.size)
    (hPref : ∀ k < a.size, xs[k]? = some (f (a.getD k 0)).toBitVec) :
    xs = wcU32List (a.map f) := by
  apply List.ext_getElem
  · simp [wcU32List, hLen]
  · intro i h1 h2
    have hi : i < a.size := by omega
    have hP := hPref i hi
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hP
    rw [hP]
    simp [wcU32List, Array.getD, hi, Array.getElem_toList]

private theorem eq_wcU32List_ofFn {xs : List (BitVec 32)} {n : Nat} {f : Fin n → UInt32}
    (hLen : xs.length = n) (hPref : ∀ k (hk : k < n), xs[k]? = some (f ⟨k, hk⟩).toBitVec) :
    xs = wcU32List (Array.ofFn f) := by
  apply List.ext_getElem
  · simp [wcU32List, hLen]
  · intro i h1 h2
    have hi : i < n := by omega
    have hP := hPref i hi
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hP
    rw [hP]
    simp [wcU32List]

private theorem lrst_getD_eq (lrst : Array LatchReset) {j : Nat} (hj : j < lrst.size) :
    lrst.getD j .undef = lrst[j] := by
  simp [Array.getD, hj]

private theorem rst_zero {r : LatchReset} {b : BitVec 8} (hb : b = (wcRstByte r).toBitVec)
    (h : BitVec.setWidth 32 b = BitVec.ofNat 32 0) : r = .zero := by
  subst hb; cases r <;> first | rfl | (exfalso; revert h; decide)

private theorem rst_one {r : LatchReset} {b : BitVec 8} (hb : b = (wcRstByte r).toBitVec)
    (h : BitVec.setWidth 32 b = BitVec.ofNat 32 1) : r = .one := by
  subst hb; cases r <;> first | rfl | (exfalso; revert h; decide)

private theorem rst_undef {r : LatchReset} {b : BitVec 8} (hb : b = (wcRstByte r).toBitVec)
    (h0 : ¬ BitVec.setWidth 32 b = BitVec.ofNat 32 0)
    (h1 : ¬ BitVec.setWidth 32 b = BitVec.ofNat 32 1) : r = .undef := by
  subst hb; cases r <;> first | rfl | (exfalso; revert h0 h1; decide)

private theorem u32_mk_ands_even (ands : Array (UInt32 × UInt32)) {i j : Nat} (hij : i = 2 * j)
    (hj : j < ands.size) (h : i < (wcAndsFlat ands).length) :
    ({ toBitVec := (wcAndsFlat ands)[i] } : UInt32) = (ands.getD j (0, 0)).1 := by
  subst hij; rw [wcAndsFlat_get_even hj]; simp [Array.getD, hj]

private theorem u32_mk_ands_odd (ands : Array (UInt32 × UInt32)) {i j : Nat} (hij : i = 2 * j + 1)
    (hj : j < ands.size) (h : i < (wcAndsFlat ands).length) :
    ({ toBitVec := (wcAndsFlat ands)[i] } : UInt32) = (ands.getD j (0, 0)).2 := by
  subst hij; rw [wcAndsFlat_get_odd hj]; simp [Array.getD, hj]

private theorem pair_pref_step {α : Type} {xs : List α} {f g : Nat → α} {j : Nat}
    (hj : 2 * j + 1 < xs.length)
    (hPref : ∀ k < j, xs[2 * k]? = some (f k) ∧ xs[2 * k + 1]? = some (g k)) :
    ∀ k < j + 1, ((xs.set (2 * j) (f j)).set (2 * j + 1) (g j))[2 * k]? = some (f k) ∧
      ((xs.set (2 * j) (f j)).set (2 * j + 1) (g j))[2 * k + 1]? = some (g k) := by
  intro k hk
  by_cases hkj : k = j
  · subst hkj
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
    · rw [List.getElem?_set_self (by simp; omega)]
  · have ⟨h1, h2⟩ := hPref k (by omega)
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h1]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h2]

private theorem bmcPairsFlat_cons (p : UInt32 × UInt32) (ps : List (UInt32 × UInt32)) :
    bmcPairsFlat (p :: ps) = p.1.toBitVec :: p.2.toBitVec :: bmcPairsFlat ps := by
  rcases p with ⟨a, b⟩; simp [bmcPairsFlat]

private theorem bmcPairsFlat_length (ps : List (UInt32 × UInt32)) :
    (bmcPairsFlat ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [bmcPairsFlat_cons]; simp [ih]; omega

private theorem eq_bmcPairsFlat {ps : List (UInt32 × UInt32)} :
    ∀ {xs : List (BitVec 32)}, xs.length = 2 * ps.length →
      (∀ k (hk : k < ps.length),
        xs[2 * k]? = some (ps[k].1.toBitVec) ∧ xs[2 * k + 1]? = some (ps[k].2.toBitVec)) →
      xs = bmcPairsFlat ps := by
  induction ps with
  | nil => intro xs hLen _; simpa [bmcPairsFlat] using hLen
  | cons p ps ih =>
    intro xs hLen hPref
    rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hLen
    · simp at hLen; omega
    · rw [bmcPairsFlat_cons]
      have ⟨h0, h1⟩ := hPref 0 (by simp)
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, List.getElem_cons_zero] at h0 h1
      rw [h0, h1]
      congr 2
      refine ih (by simp at hLen; omega) (fun k hk => ?_)
      have ⟨e0, e1⟩ := hPref (k + 1) (by simp; omega)
      simp only [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        List.getElem?_cons_succ,
        List.getElem_cons_succ] at e0 e1
      exact ⟨e0, e1⟩

private theorem guardGates_length (A base : Nat) (gin : UInt32) (rm : UInt32 → UInt32)
    (cons : Array UInt32) : (Bmc.guardGates A base gin rm cons).length = cons.size := by
  simp [Bmc.guardGates]

private theorem guardGates_getElem (A base : Nat) (gin : UInt32) (rm : UInt32 → UInt32)
    (cons : Array UInt32) (k : Nat) (hk : k < (Bmc.guardGates A base gin rm cons).length) :
    (Bmc.guardGates A base gin rm cons)[k] = (Bmc.guardEnd A base gin k, rm (cons.getD k 0)) := by
  simp [Bmc.guardGates, Bmc.guardEnd]

private theorem guard_final_eq {xs : List (BitVec 32)} {C : Nat} {f g : Nat → BitVec 32}
    {a c : BitVec 32} {ps : List (UInt32 × UInt32)}
    (hLen : xs.length = 2 * (C + 1)) (hps : ps.length = C + 1)
    (hPref : ∀ k < C, xs[2 * k]? = some (f k) ∧ xs[2 * k + 1]? = some (g k))
    (hEl : ∀ k (hk : k < ps.length), k < C → ps[k].1.toBitVec = f k ∧ ps[k].2.toBitVec = g k)
    (hLast : ∀ (hk : C < ps.length), ps[C].1.toBitVec = a ∧ ps[C].2.toBitVec = c) :
    (xs.set (2 * C) a).set (2 * C + 1) c = bmcPairsFlat ps := by
  refine eq_bmcPairsFlat (by simp [hLen, hps]) (fun k hk => ?_)
  by_cases hkC : k = C
  · subst hkC
    obtain ⟨e1, e2⟩ := hLast hk
    rw [e1, e2, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
      List.getElem?_set_self (by simp; omega)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨e1, e2⟩ := hEl k hk (by omega)
    obtain ⟨h1, h2⟩ := hPref k (by omega)
    rw [e1, e2, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact ⟨h1, h2⟩

/-! ## 2. `bmc_remap_wp` -/

/-- FrameCalc V2 WP soundness for `bmc_remap`. -/
public theorem bmc_remap_wp (Γ : Env) :
    ∀ xs m Q X, bmcRemapSpec xs m Q X → Func.wp Γ bmc_remap_body xs m Q X := by
  rintro ⟨cx, lmPtr, pib, base, l, ⟨⟩⟩ m Q X ⟨s, lm, R, hLm, hIL, hm, hQ⟩
  simp only [wcCtxMem_eq_At] at hm
  sym =>
    fsteps
    · ftactic =>
        rw [remap_eq_c ((bv_shr1_zero_iff l).mp (by simpa using hc))] at hQ; exact hQ
    · ftactic =>
        rename_i h0
        have h0' : ¬ l.toNat / 2 = 0 := fun h => h0 (by simpa using (bv_shr1_zero_iff l).mpr h)
        have h1' : l.toNat / 2 ≤ s.I.toNat := by
          simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one] using hc
        rw [remap_eq_pi h0' h1'] at hQ; exact hQ
    · tactic =>
        rename_i h0 h1
        have h2 : l.toNat / 2 ≤ s.I.toNat + s.L.toNat := by
          simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
            Nat.mod_eq_of_lt hIL] using hc
        have h0' : ¬ l.toNat / 2 = 0 := fun h => h0 (by simpa using (bv_shr1_zero_iff l).mpr h)
        have h1' : ¬ l.toNat / 2 ≤ s.I.toNat := by
          simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one] using h1
        have hIdx : (l >>> 1 - s.I - 1#32).toNat = l.toNat / 2 - s.I.toNat - 1 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.pow_one, BitVec.toNat_ofNat]
          omega
        have hLt : (l >>> 1 - s.I - 1#32).toNat < (wcU32List lm).length := by
          rw [wcU32List_length, hIdx]; omega
        rw [remap_eq_lm h0' h1' h2] at hQ
        sym =>
          fsteps
          ftactic => rw [wcU32List_getElem_eq, hIdx]; exact hQ
    · ftactic =>
        rename_i h0 h1
        have h0' : ¬ l.toNat / 2 = 0 := fun h => h0 (by simpa using (bv_shr1_zero_iff l).mpr h)
        have h1' : ¬ l.toNat / 2 ≤ s.I.toNat := by
          simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one] using h1
        have h2' : ¬ l.toNat / 2 ≤ s.I.toNat + s.L.toNat := by
          simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
            Nat.mod_eq_of_lt hIL] using hc
        rw [remap_eq_base rfl h0' h1' h2'] at hQ; exact hQ

/-! ## 3. `bmc_advance_wp` -/

/-- FrameCalc V2 WP soundness for `bmc_advance`. -/
public theorem bmc_advance_wp (Γ : Env) (hRemap : Γ.Has "bmc_remap" bmcRemapSpec) :
    ∀ xs m Q X, bmcAdvanceSpec xs m Q X → Func.wp Γ bmc_advance_body xs m Q X := by
  rintro ⟨cx, lmPtr, pib, base, lnPtr, ⟨⟩⟩ m Q X
    ⟨s, lnxt, lm, ln0, R, hLm, hIL, hLnxt, hLn0, hm, hQ⟩
  have hm0 := hm
  simp only [wcCtxMem_eq_At] at hm0
  clear hm
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32)
      ghost (curLn : List (BitVec 32))
      inv
        (hJ : j.toNat ≤ s.L.toNat)
        (hLnLen : curLn.length = s.L.toNat)
        (hPref : ∀ k < j.toNat, curLn[k]? = some
          (Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat (lnxt.getD k 0)).toBitVec)
      mem (wcCtxMem cx s ⋆ array (t := i32) s.lnxt (wcU32List lnxt) ⋆
        array (t := i32) lmPtr (wcU32List lm) ⋆ array (t := i32) lnPtr curLn ⋆ R)
      decreasing (s.L.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨ln0, Nat.zero_le _, hLn0, fun _ hk => absurd hk (Nat.not_lt_zero _),
          by rw [wcCtxMem_eq_At]; exact hm0⟩
    · fsteps_nogrp
      · tactic =>
          have hjLt : j.toNat < (wcU32List lnxt).length := by rw [wcU32List_length]; omega
          have hjLn : j.toNat < curLn.length := by omega
          have hJAdd : (j + 1).toNat = j.toNat + 1 := by
            have := s.L.isLt; bv_omega
          sym =>
            fsteps
            fcall hRemap
            fsteps
            ftactic =>
              rename_i _ pk hpkEq _ hmk
              rw [u32_mk_getElem_wcU32List] at hpkEq
              subst hpkEq
              refine ⟨curLn.set j.toNat (Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat
                (lnxt.getD j.toNat 0)).toBitVec, ⟨by omega, by simp [hLnLen], ?_, by framecalc⟩,
                by omega⟩
              rw [hJAdd]
              exact pref_set_step hjLn hPref
      · ftactic =>
          have hEq : curLn = wcU32List (lnxt.map
              (Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat)) :=
            eq_wcU32List_map (by omega) (fun k hk => hPref k (by omega))
          rw [← hEq]; exact hm

/-! ## 4. `bmc_lmap0_wp` -/

/-- FrameCalc V2 WP soundness for `bmc_lmap0`. -/
public theorem bmc_lmap0_wp (Γ : Env) :
    ∀ xs m Q X, bmcLmap0Spec xs m Q X → Func.wp Γ bmc_lmap0_body xs m Q X := by
  rintro ⟨cx, bx, ⟨⟩⟩ m Q X ⟨s, b, lrst, lm0, R, hLr, hLm0, hLN, hN, hm, hQ⟩
  have hLrFit : (wcRstBytes lrst).length ≤ 2 ^ 64 := by
    have := s.L.isLt; simp only [wcRstBytes_length]; omega
  simp only [wcCtxMem_eq_At, bmcCtxMem_eq_At] at hm hQ
  rw [bytesMem_eq_bytes s.lrst _ hLrFit] at hm
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32)
      ghost (curLm : List (BitVec 32))
      inv
        (hJ : j.toNat ≤ s.L.toNat)
        (hLmLen : curLm.length = s.L.toNat)
        (hPref : ∀ k < j.toNat, curLm[k]? = some
          (Bmc.lmap0Lit (b.n_pi.toNat + 1 - s.L.toNat) k (lrst.getD k .undef)).toBitVec)
      mem (Eq ((toWcCtx s).At cx) ⋆ Eq ((toBmcCtx b).At bx) ⋆
        bytes s.lrst (wcRstBytes lrst) ⋆ array (t := i32) b.lm0 curLm ⋆ R)
      decreasing (s.L.toNat - j.toNat)
    · fsteps_nogrp
      ftactic => exact ⟨lm0, Nat.zero_le _, hLm0, fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩
    · fsteps_nogrp
      · tactic =>
          have hjLt : j.toNat < (wcRstBytes lrst).length := by
            rw [wcRstBytes_length]; omega
          have hjLm : j.toNat < curLm.length := by omega
          have hJAdd : (j + 1).toNat = j.toNat + 1 := by
            have := s.L.isLt; bv_omega
          have hjLr : j.toNat < lrst.size := by omega
          have hByte : BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop j.toNat
              (wcRstBytes lrst)))) = (wcRstByte (lrst[j.toNat]'hjLr)).toBitVec := by
            rw [FC.ofInt_ofBytes_take1 _ _ hjLt]; simp [wcRstBytes]
          sym =>
            fsteps
            · ftactic =>
                rename_i _ pk hpkEq _ hmk
                have hr := rst_zero hByte hc
                have hv : (Bmc.lmap0Lit (b.n_pi.toNat + 1 - s.L.toNat) j.toNat
                    (lrst.getD j.toNat .undef)).toBitVec = 0#32 := by
                  rw [lrst_getD_eq lrst hjLr, hr]; rfl
                refine ⟨pk, ⟨by omega, by simp [hpkEq, hLmLen], ?_, by framecalc⟩, by omega⟩
                rw [hJAdd, hpkEq, ← hv]
                exact pref_set_step hjLm hPref
            · ftactic =>
                rename_i _ _ pk hpkEq _ hmk
                have hr := rst_one hByte hc
                have hv : (Bmc.lmap0Lit (b.n_pi.toNat + 1 - s.L.toNat) j.toNat
                    (lrst.getD j.toNat .undef)).toBitVec = 1#32 := by
                  rw [lrst_getD_eq lrst hjLr, hr]; rfl
                refine ⟨pk, ⟨by omega, by simp [hpkEq, hLmLen], ?_, by framecalc⟩, by omega⟩
                rw [hJAdd, hpkEq, ← hv]
                exact pref_set_step hjLm hPref
            · ftactic =>
                rename_i h0 _ pk hpkEq _ hmk
                have hr := rst_undef hByte h0 hc
                have hv : (Bmc.lmap0Lit (b.n_pi.toNat + 1 - s.L.toNat) j.toNat
                    (lrst.getD j.toNat .undef)).toBitVec = 2#32 * (b.n_pi + 1#32 - s.L + j) := by
                  rw [lrst_getD_eq lrst hjLr, hr]
                  simp only [Bmc.lmap0Lit]
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_add,
                    BitVec.toNat_sub, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
                  omega
                refine ⟨pk, ⟨by omega, by simp [hpkEq, hLmLen], ?_, by framecalc⟩, by omega⟩
                rw [hJAdd, hpkEq, ← hv]
                exact pref_set_step hjLm hPref
      · ftactic =>
          have hEq : curLm = wcU32List (Bmc.lmap0Of (b.n_pi.toNat + 1 - s.L.toNat) lrst) :=
            eq_wcU32List_ofFn (by omega) (fun k hk => by
              rw [hPref k (by omega)]; simp [Array.getD, hk])
          rw [hEq, ← bytesMem_eq_bytes s.lrst _ hLrFit] at hm; exact hm

/-! ## 5. `bmc_emit_ands_wp` -/

/-- FrameCalc V2 WP soundness for `bmc_emit_ands`. -/
public theorem bmc_emit_ands_wp (Γ : Env) (hRemap : Γ.Has "bmc_remap" bmcRemapSpec) :
    ∀ xs m Q X, bmcEmitAndsSpec xs m Q X → Func.wp Γ bmc_emit_ands_body xs m Q X := by
  rintro ⟨cx, lmPtr, pib, base, dp, ⟨⟩⟩ m Q X
    ⟨s, ands, lm, dst0, R, hLm, hIL, hAnds, hA, hDst0, hm, hQ⟩
  have hm0 := hm
  simp only [wcCtxMem_eq_At] at hm0
  clear hm
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32)
      ghost (curDst : List (BitVec 32))
      inv
        (hJ : j.toNat ≤ s.A.toNat)
        (hDstLen : curDst.length = 2 * s.A.toNat)
        (hPref : ∀ k < j.toNat,
          curDst[2 * k]? = some (Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat
            (ands.getD k (0, 0)).1).toBitVec ∧
          curDst[2 * k + 1]? = some (Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat
            (ands.getD k (0, 0)).2).toBitVec)
      mem (wcCtxMem cx s ⋆ array (t := i32) s.ands (wcAndsFlat ands) ⋆
        array (t := i32) lmPtr (wcU32List lm) ⋆ array (t := i32) dp curDst ⋆ R)
      decreasing (s.A.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨dst0, Nat.zero_le _, hDst0, fun _ hk => absurd hk (Nat.not_lt_zero _),
          by rw [wcCtxMem_eq_At]; exact hm0⟩
    · fsteps_nogrp
      · tactic =>
          have hjA : j.toNat < ands.size := by omega
          have h2j : (2#32 * j).toNat = 2 * j.toNat := by bv_omega
          have h2j1 : (2#32 * j + 1#32).toNat = 2 * j.toNat + 1 := by
            bv_omega
          have hLt0 : (2#32 * j).toNat < (wcAndsFlat ands).length := by
            rw [wcAndsFlat_length, h2j]; omega
          have hLt1 : (2#32 * j + 1#32).toNat < (wcAndsFlat ands).length := by
            rw [wcAndsFlat_length, h2j1]; omega
          have hJAdd : (j + 1).toNat = j.toNat + 1 := by
            have := s.A.isLt; bv_omega
          sym =>
            fsteps
            fcall hRemap
            fcall hRemap
            fsteps
            ftactic =>
              rename_i _ pk1 hpk1 _ _ _ pk hpk _ _
              rw [u32_mk_ands_even ands h2j hjA, h2j] at hpk1
              rw [u32_mk_ands_odd ands h2j1 hjA, h2j1] at hpk
              refine ⟨pk, ⟨by omega, by simp [hpk, hpk1, hDstLen], ?_, by framecalc⟩, by omega⟩
              rw [hJAdd, hpk, hpk1]
              exact pair_pref_step (by omega) hPref
      · ftactic =>
          have hEq : curDst = bmcPairsFlat (Bmc.andGates
              (Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat) ands) :=
            eq_bmcPairsFlat (by simp [Bmc.andGates]; omega) (fun k hk => by
              simp only [Bmc.andGates, List.length_map, Array.length_toList] at hk
              have hP := hPref k (by omega)
              simpa [Bmc.andGates, Array.getD, hk] using hP)
          rw [← hEq]; exact hm

/-! ## 6. `bmc_emit_guard_wp` -/

/-- FrameCalc V2 WP soundness for `bmc_emit_guard`. -/
public theorem bmc_emit_guard_wp (Γ : Env) (hRemap : Γ.Has "bmc_remap" bmcRemapSpec) :
    ∀ xs m Q X, bmcEmitGuardSpec xs m Q X → Func.wp Γ bmc_emit_guard_body xs m Q X := by
  rintro ⟨cx, bx, lmPtr, pib, base, g, ⟨⟩⟩ m Q X ⟨s, b, cons, bad, lm, dst0, R, hAll⟩
  dsimp only at hAll
  obtain ⟨hLm, hIL, hCons, hProp, hC, hDst0, hBase, hBase2, hm, hQ⟩ := hAll
  have hm0 := hm
  simp only [wcCtxMem_eq_At, bmcCtxMem_eq_At] at hm0
  clear hm
  have hAddr : b.gate0 + 8 * BitVec.setWidth 64 (base - b.n_pi - 1 + s.A) =
      bmcGuardAddr s b base.toNat := by
    unfold bmcGuardAddr
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    have := b.n_pi.isLt
    have h8 : (8 : BitVec 64).toNat = 8 := rfl
    have h1 : (1 : BitVec 32).toNat = 1 := rfl
    rw [h8, h1]
    omega
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32) (cur : BitVec 32)
      ghost (curDst : List (BitVec 32))
      inv
        (hJ : j.toNat ≤ s.C.toNat)
        (hCur : cur = (Bmc.guardEnd s.A.toNat base.toNat ⟨g⟩ j.toNat).toBitVec)
        (hDstLen : curDst.length = 2 * (s.C.toNat + 1))
        (hPref : ∀ k < j.toNat,
          curDst[2 * k]? = some (Bmc.guardEnd s.A.toNat base.toNat ⟨g⟩ k).toBitVec ∧
          curDst[2 * k + 1]? = some (Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat
            (cons.getD k 0)).toBitVec)
      mem (wcCtxMem cx s ⋆ Eq ((toBmcCtx b).At bx) ⋆ array (t := i32) s.cons (wcU32List cons) ⋆
        array (t := i32) s.bad (wcU32List bad) ⋆ array (t := i32) lmPtr (wcU32List lm) ⋆
        array (t := i32) (bmcGuardAddr s b base.toNat) curDst ⋆ R)
      decreasing (s.C.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨dst0, Nat.zero_le _, by simp [Bmc.guardEnd], hDst0,
          fun _ hk => absurd hk (Nat.not_lt_zero _), by rw [wcCtxMem_eq_At]; exact hm0⟩
    · fsteps_nogrp
      · tactic =>
          have hjC : j.toNat < cons.size := by omega
          have hjLt : j.toNat < (wcU32List cons).length := by rw [wcU32List_length]; omega
          have h2j : (2#32 * j).toNat = 2 * j.toNat := by bv_omega
          have h2j1 : (2#32 * j + 1#32).toNat = 2 * j.toNat + 1 := by
            bv_omega
          have hJAdd : (j + 1).toNat = j.toNat + 1 := by
            have := s.C.isLt; bv_omega
          sym =>
            fsteps
            fcall hRemap
            fsteps
            ftactic =>
              rename_i _ pk1 hpk1 _ _ _ pk hpk _ _
              have hX : (base - b.n_pi - 1#32 + s.A).toNat = (base - b.n_pi - 1 + s.A).toNat :=
                rfl
              rw [hX, h2j, show ∀ x y : Nat, (8 * x + 4 * y - 8 * x) / 4 = y by intros; omega]
                at hpk1
              rw [hX, h2j1, show ∀ x y : Nat, (8 * x + 4 * y - 8 * x) / 4 = y by intros; omega,
                u32_mk_getElem_wcU32List] at hpk
              refine ⟨pk, ⟨by omega, ?_, by simp [hpk, hpk1, hDstLen], ?_, by framecalc⟩,
                by omega⟩
              · rw [hJAdd]
                simp only [Bmc.guardEnd, Nat.add_one_ne_zero, ↓reduceIte]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, BitVec.toNat_add, UInt32.toNat_toBitVec,
                  UInt32.toNat_ofNat']
                have h2 : (2 : BitVec 32).toNat = 2 := rfl
                rw [h2]
                omega
              · rw [hJAdd, hpk, hpk1, hCur]
                exact pair_pref_step (by omega) hPref
      · tactic =>
          have hJC : j.toNat = s.C.toNat := by omega
          have hPb : b.prop.toNat < (wcU32List bad).length := by rw [wcU32List_length]; omega
          have h2C : (2#32 * s.C).toNat = 2 * s.C.toNat := by bv_omega
          have h2C1 : (2#32 * s.C + 1#32).toNat = 2 * s.C.toNat + 1 := by
            bv_omega
          sym =>
            fsteps
            fcall hRemap
            fsteps
            ftactic =>
              rename_i _ pk1 hpk1 _ _ _ pk hpk _ hmk
              have hX : (base - b.n_pi - 1#32 + s.A).toNat = (base - b.n_pi - 1 + s.A).toNat :=
                rfl
              rw [hX, h2C, show ∀ x y : Nat, (8 * x + 4 * y - 8 * x) / 4 = y by intros; omega]
                at hpk1
              rw [hX, h2C1, show ∀ x y : Nat, (8 * x + 4 * y - 8 * x) / 4 = y by intros; omega,
                u32_mk_getElem_wcU32List] at hpk
              rw [hCur, hJC]
              apply hQ
              have hEq : pk = bmcPairsFlat (Bmc.guardGates s.A.toNat base.toNat ⟨g⟩
                  (Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat) cons ++
                  [(Bmc.guardEnd s.A.toNat base.toNat ⟨g⟩ s.C.toNat,
                    Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat
                      (bad.getD b.prop.toNat 0))]) := by
                rw [hpk, hpk1, hCur, hJC]
                refine guard_final_eq (by omega)
                  (by simp [guardGates_length, hCons]) (hJC ▸ hPref) (fun k hk hkC => ?_)
                  (fun hk => ?_)
                · rw [List.getElem_append_left (by simp [guardGates_length, hCons]; omega),
                    guardGates_getElem]
                  exact ⟨rfl, rfl⟩
                · rw [List.getElem_append_right (by simp [guardGates_length, hCons])]
                  simp [guardGates_length, hCons]
              rw [← hEq, bmcCtxMem_eq_At]
              framecalc

end LeanQbe.T.Examples.Cec.Bmc.Proofs
