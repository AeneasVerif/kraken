/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.Divsteps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.UpdateFg
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.UpdateFgPair
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.SafeGcdDe
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.SafeGcdFin
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.ShrinkingBounds
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Verified 20-Batch SafeGCD Driver (`P256.PhaseB.PhaseADriver`)

100% pure `Eventually byteStepCTPure` (`CtProfile.bao1x`) + `SeparationMem` (`wordsAt`) proof
for `main`'s entire SafeGCD inversion section (`0x0d70..0x0e80`):
- Initializes metadata at `sp + 204..232` (`m = -1, f_off = 0, d_off = 0, rem = 20, iter = 0`).
- Runs 19 shrinking-limb batches (`b = 0..18`) via `divsteps_n`, `sg_update_fg_pair`,
  `ct_de_unred` (batches 2..8) + `ct_promote_n` (batch 8) + `sg_update_de_n` (batches 9..19).
- Runs `.Lsg_last` (`b = 19`) via `sg_update_fg`, `sg_update_de_n`, and `sg_finalize_n`.
- Produces canonical `d_fin < n256` at `0x0f7c#32` (`d_buf0`) with `(d_fin * k) % n256 = 2^600 %
n256`
  and completely secret-independent CT leak trace `phaseADriverLeak`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Pure Mathematical Bridges (`evalSigned32_truncate`, `divstep2Iter` ↔ `mDivstep2N`) -/

private theorem evalWords32_take_mod {ws : List (BitVec 32)} {m n : Nat}
    (hmn : m ≤ n) (hn : n ≤ ws.length) :
    evalWords32 (ws.take n) % 2 ^ (32 * m) = evalWords32 (ws.take m) := by
  have hsplit : ws.take n = ws.take m ++ (ws.take n).drop m := by
    have h1 := (List.take_append_drop m (ws.take n)).symm
    rwa [List.take_take, Nat.min_eq_left hmn] at h1
  rw [hsplit, evalWords32_append, List.length_take_of_le (by omega), Nat.add_mul_mod_self_left]
  have hlt := evalWords32_lt_pow (ws.take m)
  rw [List.length_take_of_le (by omega)] at hlt
  exact Nat.mod_eq_of_lt hlt

private theorem evalSigned32_mod_pow {ws : List (BitVec 32)} {n : Nat}
    (hn1 : 1 ≤ n) (hn : n ≤ ws.length) :
    evalSigned32 (ws.take n) % (2 ^ (32 * n) : Int) = (evalWords32 (ws.take n) : Int) := by
  have hne : ws.take n ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take_of_le hn] at this
    simp at this
    omega
  have heq := evalSigned32_eq_evalWords32_sub (ws.take n) hne
  rw [List.length_take_of_le hn] at heq
  have hlt := evalWords32_lt_pow (ws.take n)
  rw [List.length_take_of_le hn] at hlt
  rw [heq]
  split
  · have hrew : (evalWords32 (ws.take n) : Int) - (2 ^ (32 * n) : Int) =
        (evalWords32 (ws.take n) : Int) + (-1) * (2 ^ (32 * n) : Int) := by omega
    rw [hrew, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
  · rw [Int.sub_zero, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]

theorem evalSigned32_truncate {ws : List (BitVec 32)} {m n : Nat}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ ws.length)
    (hfit : (evalSigned32 (ws.take n)).natAbs < 2 ^ (32 * m - 1)) :
    evalSigned32 (ws.take m) = evalSigned32 (ws.take n) := by
  have hdvd : (2 ^ (32 * m) : Int) ∣ (2 ^ (32 * n) : Int) := by
    refine ⟨(2 : Int) ^ (32 * (n - m)), ?_⟩
    rw [← Int.pow_add, show 32 * m + 32 * (n - m) = 32 * n by omega]
  have hmodN : evalSigned32 (ws.take n) % (2 ^ (32 * m) : Int) =
    (evalWords32 (ws.take m) : Int) := by
    rw [← Int.emod_emod_of_dvd _ hdvd, evalSigned32_mod_pow (by omega) hn,
      show (2 ^ (32 * m) : Int) = ((2 ^ (32 * m) : Nat) : Int) by simp,
      ← Int.natCast_emod, evalWords32_take_mod hmn hn]
  have hmodM : evalSigned32 (ws.take m) % (2 ^ (32 * m) : Int) = (evalWords32 (ws.take m) : Int) :=
    evalSigned32_mod_pow hm1 (by omega)
  have hneM : ws.take m ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take_of_le (by omega)] at this
    simp at this
    omega
  have hneN : ws.take n ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take_of_le hn] at this
    simp at this
    omega
  have hMsub := evalSigned32_eq_evalWords32_sub (ws.take m) hneM
  rw [List.length_take_of_le (by omega)] at hMsub
  have hMlt := evalWords32_lt_pow (ws.take m)
  rw [List.length_take_of_le (by omega)] at hMlt
  have hM_rng : -((2 : Int) ^ (32 * m - 1)) ≤ evalSigned32 (ws.take m) ∧
      evalSigned32 (ws.take m) < (2 : Int) ^ (32 * m - 1) := by
    have hM := evalSigned32_take_succ ws (n := m - 1) (by omega)
    rw [Nat.sub_add_cancel hm1] at hM
    have hprev := evalWords32_lt_pow (ws.take (m - 1))
    rw [List.length_take_of_le (by omega)] at hprev
    have htop0 := (ws[m - 1]'(by omega)).le_toInt
    have htop1 := (ws[m - 1]'(by omega)).toInt_lt
    have hpow : (2 : Int) ^ (32 * m - 1) = (2 : Int) ^ (32 * (m - 1)) * (2 ^ 31 : Int) := by
      rw [show 32 * m - 1 = 32 * (m - 1) + 31 by omega, Int.pow_add]
    have hpos : (0 : Int) < (2 : Int) ^ (32 * (m - 1)) := Int.pow_pos (by decide)
    have h1 : -((2 : Int) ^ (32 * (m - 1)) * (2 ^ 31 : Int)) ≤
        (2 : Int) ^ (32 * (m - 1)) * (ws[m - 1]'(by omega)).toInt := by
      have := Int.mul_le_mul_of_nonneg_left htop0 (Int.le_of_lt hpos)
      rw [Int.mul_neg] at this
      omega
    have h2 : (2 : Int) ^ (32 * (m - 1)) * (ws[m - 1]'(by omega)).toInt ≤
        (2 : Int) ^ (32 * (m - 1)) * ((2 ^ 31 : Int) - 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hpos)
    have hprevI : (evalWords32 (ws.take (m - 1)) : Int) < (2 : Int) ^ (32 * (m - 1)) := by
      exact_mod_cast hprev
    have hprevNn : (0 : Int) ≤ (evalWords32 (ws.take (m - 1)) : Int) := Int.natCast_nonneg _
    rw [hM, hpow]
    omega
  have hN_rng : -((2 : Int) ^ (32 * m - 1)) < evalSigned32 (ws.take n) ∧
      evalSigned32 (ws.take n) < (2 : Int) ^ (32 * m - 1) := by
    have hfitI : ((evalSigned32 (ws.take n)).natAbs : Int) < (2 : Int) ^ (32 * m - 1) := by
      exact_mod_cast hfit
    omega
  have hpow2 : (2 : Int) ^ (32 * m) = 2 * (2 : Int) ^ (32 * m - 1) := by
    have h := Int.pow_succ (2 : Int) (32 * m - 1)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)] at h
    omega
  have hdiff0 : (evalSigned32 (ws.take m) - evalSigned32 (ws.take n)) % (2 ^ (32 * m) : Int) =
    0 := by
    rw [Int.sub_emod, hmodM, hmodN, Int.sub_self, Int.zero_emod]
  have hdvdD : (2 ^ (32 * m) : Int) ∣ (evalSigned32 (ws.take m) - evalSigned32 (ws.take n)) :=
    Int.dvd_of_emod_eq_zero hdiff0
  rcases hdvdD with ⟨q, hq⟩
  have hq0 : q = 0 := by
    rcases (by omega : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q) with h1 | h0 | h1
    · have := Int.mul_le_mul_of_nonneg_left h1 (Int.pow_nonneg (n := (2 : Int)) (m := 32 * m) (by
      decide))
      simp only [Int.mul_neg, Int.mul_one] at this
      omega
    · exact h0
    · have := Int.mul_le_mul_of_nonneg_left h1 (Int.pow_nonneg (n := (2 : Int)) (m := 32 * m) (by
      decide))
      simp only [Int.mul_one] at this
      omega
  rw [hq0, Int.mul_zero] at hq
  omega

private theorem byDivstep2N_succ_right (k : Nat) (s : DivstepState) :
    byDivstep2N (k + 1) s = byDivstep2Step (byDivstep2N k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (byDivstep2Step s)

private theorem byDivstep2N_eq_divstep2Iter (k : Nat) (d f g : Int) (M : SwarMat) :
    let st := byDivstep2N k ⟨d, f, g, M⟩
    let res := divstep2Iter k d f g
    st.m = res.1 ∧ st.f = res.2.1 ∧ st.g = res.2.2.1 ∧
    st.mat.u = res.2.2.2.u * M.u + res.2.2.2.v * M.q ∧
    st.mat.v = res.2.2.2.u * M.v + res.2.2.2.v * M.r ∧
    st.mat.q = res.2.2.2.q * M.u + res.2.2.2.r * M.q ∧
    st.mat.r = res.2.2.2.q * M.v + res.2.2.2.r * M.r := by
  induction k with
  | zero => simp [byDivstep2N, divstep2Iter, DivstepMat.id]
  | succ k ih =>
    rw [byDivstep2N_succ_right]
    dsimp only [divstep2Iter] at ih ⊢
    rcases hIt : divstep2Iter k d f g with ⟨d1, f1, g1, m1⟩
    rw [hIt] at ih
    dsimp only [byDivstep2Step, divstep2Spec, divstep2MatStep, DivstepMat.mul] at ih ⊢
    rcases ih with ⟨hm, hf, hg, hu, hv, hq, hr⟩
    rw [hm, hf, hg]
    have hmod : g1 % 2 = 0 ∨ g1 % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp only [h0, show ¬((0 : Int) ≠ 0) by decide, show ¬((0 : Int) = 1) by decide,
        and_false, ↓reduceIte]
      grind
    · simp only [h1, and_true, ↓reduceIte]
      by_cases hd : 0 < d1
      · simp only [hd, ↓reduceIte]
        grind
      · simp only [hd, ↓reduceIte]
        grind

private theorem divstep2Iter_add (a b : Nat) (d f g : Int) :
    let r1 := divstep2Iter a d f g
    let r2 := divstep2Iter b r1.1 r1.2.1 r1.2.2.1
    divstep2Iter (a + b) d f g = (r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.mul r1.2.2.2) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, divstep2Iter]
    rcases divstep2Iter a d f g with ⟨d1, f1, g1, m1⟩
    simp [DivstepMat.mul, DivstepMat.id]
  | succ b ih =>
    rw [Nat.add_succ]
    dsimp only [divstep2Iter] at ih ⊢
    rcases h1 : divstep2Iter a d f g with ⟨d1, f1, g1, m1⟩
    rcases h2 : divstep2Iter b d1 f1 g1 with ⟨d2, f2, g2, m2⟩
    rw [h1, h2] at ih
    dsimp only at ih ⊢
    rw [show a.add b = a + b from rfl, ih]
    rcases divstep2Spec d2 f2 g2 with ⟨d3, f3, g3⟩
    dsimp only
    congr 1
    simp [DivstepMat.mul]
    grind

set_option maxRecDepth 2000 in
theorem batch_divstep_30_bridge (b : Nat) (k : Nat) (_hk1 : 1 ≤ k) (_hklt : k < n256)
    (m_b : Int) (hm_b : -(2 * m_b + 1) = (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).1) :
    let rb := divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)
    let rn := divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int)
    let s30 := mDivstep2N 30 ⟨m_b, rb.2.1, rb.2.2.1, SwarMat.id⟩
    (-(2 * s30.m + 1) = rn.1) ∧
    (2 ^ 30 : Int) ∣ (s30.mat.u * rb.2.1 + s30.mat.v * rb.2.2.1) ∧
    (2 ^ 30 : Int) ∣ (s30.mat.q * rb.2.1 + s30.mat.r * rb.2.2.1) ∧
    (s30.mat.u * rb.2.1 + s30.mat.v * rb.2.2.1) / 2 ^ 30 = rn.2.1 ∧
    (s30.mat.q * rb.2.1 + s30.mat.r * rb.2.2.1) / 2 ^ 30 = rn.2.2.1 ∧
    s30.mat.u * rb.2.2.2.v + s30.mat.v * rb.2.2.2.r = rn.2.2.2.v ∧
    s30.mat.q * rb.2.2.2.v + s30.mat.r * rb.2.2.2.r = rn.2.2.2.r := by
  have hadd := divstep2Iter_add (30 * b) 30 1 (n256 : Int) (k : Int)
  rw [← (show 30 * (b + 1) = 30 * b + 30 by omega)] at hadd
  rcases hb : divstep2Iter (30 * b) 1 (n256 : Int) (k : Int) with ⟨d_b, f_b, g_b, mat_b⟩
  rcases h30 : divstep2Iter 30 d_b f_b g_b with ⟨d_n, f_n, g_n, m30⟩
  dsimp only at hadd
  rw [hb] at hadd hm_b
  dsimp only at hadd hm_b ⊢
  rw [h30] at hadd
  dsimp only at hadd
  rw [hadd]
  have heqBY := mDivstep2N_equiv_byDivstep2N 30 ⟨m_b, f_b, g_b, SwarMat.id⟩
  have hby := byDivstep2N_eq_divstep2Iter 30 d_b f_b g_b SwarMat.id
  rw [h30] at hby
  have hto : (⟨m_b, f_b, g_b, SwarMat.id⟩ : DivstepState).toBY = ⟨d_b, f_b, g_b, SwarMat.id⟩ := by
    simp [DivstepState.toBY, hm_b]
  rw [hto] at heqBY
  have hinv30 := divstep2_iter_invariant 30 d_b f_b g_b (by
    have hinvB := divstep2_iter_invariant (30 * b) 1 (n256 : Int) (k : Int) (by decide)
    rw [hb] at hinvB
    exact hinvB.1)
  rw [h30] at hinv30
  have happ := hinv30.2.2
  simp only [DivstepMat.apply, Prod.mk.injEq] at happ
  have hsm : (mDivstep2N 30 ⟨m_b, f_b, g_b, SwarMat.id⟩).toBY.m = d_n := by
    rw [← heqBY]
    exact hby.1
  have hsu : (mDivstep2N 30 ⟨m_b, f_b, g_b, SwarMat.id⟩).mat.u = m30.u := by
    have h := congrArg (fun x : DivstepState => x.mat.u) heqBY.symm
    dsimp only [DivstepState.toBY] at h
    rw [h, hby.2.2.2.1]
    simp [SwarMat.id]
  have hsv : (mDivstep2N 30 ⟨m_b, f_b, g_b, SwarMat.id⟩).mat.v = m30.v := by
    have h := congrArg (fun x : DivstepState => x.mat.v) heqBY.symm
    dsimp only [DivstepState.toBY] at h
    rw [h, hby.2.2.2.2.1]
    simp [SwarMat.id]
  have hsq : (mDivstep2N 30 ⟨m_b, f_b, g_b, SwarMat.id⟩).mat.q = m30.q := by
    have h := congrArg (fun x : DivstepState => x.mat.q) heqBY.symm
    dsimp only [DivstepState.toBY] at h
    rw [h, hby.2.2.2.2.2.1]
    simp [SwarMat.id]
  have hsr : (mDivstep2N 30 ⟨m_b, f_b, g_b, SwarMat.id⟩).mat.r = m30.r := by
    have h := congrArg (fun x : DivstepState => x.mat.r) heqBY.symm
    dsimp only [DivstepState.toBY] at h
    rw [h, hby.2.2.2.2.2.2]
    simp [SwarMat.id]
  rw [hsu, hsv, hsq, hsr]
  refine ⟨hsm, ⟨f_n, by rw [happ.1]⟩, ⟨g_n, by rw [happ.2]⟩,
    by rw [happ.1, Int.mul_ediv_cancel_left _ (by decide)],
    by rw [happ.2, Int.mul_ediv_cancel_left _ (by decide)],
    by simp [DivstepMat.mul], by simp [DivstepMat.mul]⟩

theorem batch_bounds_at (b : Nat) (hb : b ≤ 20) (k : Nat)
    (hk1 : 1 ≤ k) (hklt : k < n256) :
    let rb := divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)
    (-(2 * (30 * b : Int) + 1) ≤ rb.1 ∧ rb.1 ≤ 2 * (30 * b : Int) + 1) ∧
    (1 ≤ b → rb.2.1.natAbs < 2 ^ (32 * (phaseBBatchT1 b + 1) - 1) ∧
      rb.2.2.1.natAbs < 2 ^ (32 * (phaseBBatchT1 b + 1) - 1)) ∧
    (b < 20 → rb.2.1.natAbs < 2 ^ (32 * (phaseBBatchT1 (b + 1) + 1) - 1) ∧
      rb.2.2.1.natAbs < 2 ^ (32 * (phaseBBatchT1 (b + 1) + 1) - 1)) := by
  have h := divstep2_n256_batch_bounds b hb k hk1 hklt
  rcases hr : divstep2Iter (30 * b) 1 (n256 : Int) (k : Int) with ⟨ds, fs, gs, _⟩
  rw [hr] at h
  exact h

private theorem phaseB_t1_calc (rem' : Nat) (h1 : 1 ≤ rem') (h19 : rem' ≤ 19) :
    let raw := (BitVec.ofNat 32 rem' >>> 1) + 3#32
    (raw.slt 8#32) = decide (rem' / 2 + 3 < 8) ∧
    (if raw.slt 8#32 then raw else 8#32) = BitVec.ofNat 32 (min 8 (rem' / 2 + 3)) := by
  match rem', h1, h19 with
  | 0, h1, _ => omega
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _
  | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _
  | 15, _, _ | 16, _, _ | 17, _, _ | 18, _, _ | 19, _, _ => decide
  | _ + 20, _, h19 => omega

theorem mat_vr_bound_step {u v q r d e : Int} {b : Nat}
    (huv : u.natAbs + v.natAbs ≤ 2 ^ 30) (hqr : q.natAbs + r.natAbs ≤ 2 ^ 30)
    (hd : d.natAbs ≤ 2 ^ (30 * b)) (he : e.natAbs ≤ 2 ^ (30 * b)) :
    (u * d + v * e).natAbs ≤ 2 ^ (30 * (b + 1)) ∧
    (q * d + r * e).natAbs ≤ 2 ^ (30 * (b + 1)) := by
  have h1 : ∀ a1 a2 : Int, a1.natAbs + a2.natAbs ≤ 2 ^ 30 →
      (a1 * d + a2 * e).natAbs ≤ 2 ^ (30 * (b + 1)) := fun a1 a2 ha => by
    have hle1 : (a1 * d).natAbs ≤ a1.natAbs * 2 ^ (30 * b) := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ hd
    have hle2 : (a2 * e).natAbs ≤ a2.natAbs * 2 ^ (30 * b) := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ he
    have htri : (a1 * d + a2 * e).natAbs ≤ (a1 * d).natAbs + (a2 * e).natAbs :=
      Int.natAbs_add_le _ _
    have hmul : (a1.natAbs + a2.natAbs) * 2 ^ (30 * b) ≤ 2 ^ 30 * 2 ^ (30 * b) :=
      Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul] at hmul
    rw [show 30 * (b + 1) = 30 + 30 * b by omega, Nat.pow_add]
    omega
  exact ⟨h1 u v huv, h1 q r hqr⟩

theorem bv32_ofInt_toInt_small {x : Int} (hx : x.natAbs ≤ 2 ^ 30) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  omega

private theorem evalSigned32_singleton_eq (w : BitVec 32) :
    evalSigned32 [w] = w.toInt := by
  simp [evalSigned32_singleton]

private theorem evalSigned32_lsb (ws : List (BitVec 32)) {n : Nat} (hn1 : 1 ≤ n)
  (hn : n ≤ ws.length) :
    BitVec.ofInt 32 (evalSigned32 (ws.take n)) = ws[0]'(by omega) := by
  have hne : ws.take n ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take_of_le hn] at this
    simp at this
    omega
  have hmod := evalSigned32_mod_pow32 (ws.take n) hne
  have hhd : (ws.take n).head hne = ws[0]'(by omega) := by
    cases ws with
    | nil =>
      simp at hn
      omega
    | cons _ _ =>
      cases n with
      | zero => omega
      | succ _ => rfl
  rw [hhd] at hmod
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) by decide,
    hmod, Int.toNat_natCast]

/-! ## 2. Stack Frame Layout & Public-Only CT Leak Trace -/

/-- The 9 disjoint stack buffers at `0x0f00..0x1000` (64 words = 256 bytes) during SafeGCD. -/
noncomputable def phaseAFrame (stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)) :
    Mem 32 → Prop :=
  wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
  wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆
  wordsAt 0x0fbc#32 eWs ⋆ wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1

noncomputable def phaseAHeadLeak (b : Nat) : LeakTrace 32 :=
  let fCurPtr : BitVec 32 := if b % 2 = 0 then 0x0f10#32 else 0x0f34#32
  [.fetch 0x0d80#32 2, .load 0x0fdc#32 .W32,
   .fetch 0x0d82#32 2, .load 0x0fe0#32 .W32,
   .fetch 0x0d84#32 4,
   .fetch 0x0d88#32 2, .load fCurPtr .W32,
   .fetch 0x0d8a#32 2, .load 0x0f58#32 .W32,
   .fetch 0x0d8c#32 4, .jump] ++
  divstepsNLeak 0x0f10#32 0x0d90#32 ++
  [.fetch 0x0d90#32 2, .store 0x0fdc#32 .W32,
   .fetch 0x0d92#32 2, .store 0x0fe8#32 .W32,
   .fetch 0x0d94#32 2, .store 0x0fec#32 .W32,
   .fetch 0x0d96#32 2, .load 0x0ff0#32 .W32,
   .fetch 0x0d98#32 2,
   .fetch 0x0d9a#32 2, .store 0x0ff0#32 .W32,
   .fetch 0x0d9c#32 2, .branch (b == 19)]

noncomputable def phaseAFgLeak (b : Nat) : LeakTrace 32 :=
  let rem' := 19 - b
  let fCurPtr : BitVec 32 := if b % 2 = 0 then 0x0f10#32 else 0x0f34#32
  let fNextPtr : BitVec 32 := if b % 2 = 0 then 0x0f34#32 else 0x0f10#32
  [.fetch 0x0d9e#32 4, .fetch 0x0da2#32 2, .fetch 0x0da4#32 2,
   .fetch 0x0da6#32 4, .branch (rem' / 2 + 3 < 8)] ++
  (if rem' / 2 + 3 < 8 then [] else [.fetch 0x0daa#32 2]) ++
  [.fetch 0x0dac#32 2, .load 0x0fe8#32 .W32,
   .fetch 0x0dae#32 2, .load 0x0fec#32 .W32,
   .fetch 0x0db0#32 2, .load 0x0fe0#32 .W32,
   .fetch 0x0db2#32 4, .fetch 0x0db6#32 4, .fetch 0x0dba#32 4, .fetch 0x0dbe#32 2,
   .fetch 0x0dc0#32 4, .jump] ++
  sgUpdateFgPairLeak 0x0f10#32 fNextPtr fCurPtr 0x0f58#32 (phaseBBatchT1 (b + 1)) 0x0dc4#32 ++
  [.fetch 0x0dc4#32 2, .load 0x0ff4#32 .W32, .fetch 0x0dc6#32 2,
   .fetch 0x0dc8#32 2, .store 0x0ff4#32 .W32,
   .fetch 0x0dca#32 2, .load 0x0fe4#32 .W32,
   .fetch 0x0dcc#32 2, .fetch 0x0dce#32 2, .fetch 0x0dd0#32 4,
   .fetch 0x0dd4#32 2, .fetch 0x0dd6#32 2, .fetch 0x0dd8#32 2, .fetch 0x0dda#32 2]

noncomputable def phaseADeLeak (b : Nat) : LeakTrace 32 :=
  let dCurPtr : BitVec 32 := if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32
  let dNextPtr : BitVec 32 := if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32
  if b = 0 then
    [.fetch 0x0ddc#32 4, .branch false,
     .fetch 0x0de0#32 2, .store dNextPtr .W32,
     .fetch 0x0de2#32 2, .load 0x0fec#32 .W32,
     .fetch 0x0de4#32 2, .store 0x0fbc#32 .W32,
     .fetch 0x0de6#32 2, .jump]
  else if b ≤ 7 then
    [.fetch 0x0ddc#32 4, .branch true,
     .fetch 0x0de8#32 2, .fetch 0x0dea#32 4, .branch false,
     .fetch 0x0dee#32 4, .fetch 0x0df2#32 2, .jump] ++
    ctDeUnredLeak dNextPtr dCurPtr 0x0fbc#32 b 0x0df4#32 ++
    [.fetch 0x0df4#32 2, .load 0x0fe8#32 .W32,
     .fetch 0x0df6#32 2, .load 0x0fec#32 .W32,
     .fetch 0x0df8#32 2, .load 0x0ff4#32 .W32,
     .fetch 0x0dfa#32 4,
     .fetch 0x0dfe#32 2, .load 0x0fe4#32 .W32,
     .fetch 0x0e00#32 2, .fetch 0x0e02#32 2, .fetch 0x0e04#32 2, .fetch 0x0e06#32 2,
     .fetch 0x0e08#32 2, .jump] ++
    ctDeUnredLeak 0x0fbc#32 dCurPtr 0x0fbc#32 b 0x0e0a#32 ++
    [.fetch 0x0e0a#32 2, .load 0x0ff4#32 .W32, .fetch 0x0e0c#32 2,
     .fetch 0x0e0e#32 4, .branch (b != 7)] ++
    (if b = 7 then
      [.fetch 0x0e12#32 2, .load 0x0fe4#32 .W32,
       .fetch 0x0e14#32 4, .fetch 0x0e18#32 2, .fetch 0x0e1a#32 2,
       .fetch 0x0e1c#32 2, .jump] ++
      ctPromoteNLeak dNextPtr 0x0e1e#32 ++
      [.fetch 0x0e1e#32 2, .fetch 0x0e20#32 2, .jump] ++
      ctPromoteNLeak 0x0fbc#32 0x0e22#32 ++
      [.fetch 0x0e22#32 2, .jump]
     else [])
  else
    [.fetch 0x0ddc#32 4, .branch true,
     .fetch 0x0de8#32 2, .fetch 0x0dea#32 4, .branch true,
     .fetch 0x0e24#32 2, .jump] ++
    sgUpdateDeNLeak dNextPtr dCurPtr 0x0fbc#32 0x0e26#32 ++
    [.fetch 0x0e26#32 2, .load 0x0fe8#32 .W32,
     .fetch 0x0e28#32 2, .load 0x0fec#32 .W32,
     .fetch 0x0e2a#32 2, .load 0x0fe4#32 .W32,
     .fetch 0x0e2c#32 2, .fetch 0x0e2e#32 2, .fetch 0x0e30#32 2, .fetch 0x0e32#32 2,
     .fetch 0x0e34#32 2, .jump] ++
    sgUpdateDeNLeak 0x0fbc#32 dCurPtr 0x0fbc#32 0x0e36#32

noncomputable def phaseABatchLeak (b : Nat) : LeakTrace 32 :=
  phaseAHeadLeak b ++ phaseAFgLeak b ++ phaseADeLeak b ++
  [.fetch 0x0e36#32 2, .load 0x0fe0#32 .W32, .fetch 0x0e38#32 4,
   .fetch 0x0e3c#32 2, .store 0x0fe0#32 .W32,
   .fetch 0x0e3e#32 2, .load 0x0fe4#32 .W32, .fetch 0x0e40#32 4,
   .fetch 0x0e44#32 2, .store 0x0fe4#32 .W32,
   .fetch 0x0e46#32 2, .jump]

noncomputable def phaseALastLeak : LeakTrace 32 :=
  [.fetch 0x0d80#32 2, .load 0x0fdc#32 .W32,
   .fetch 0x0d82#32 2, .load 0x0fe0#32 .W32,
   .fetch 0x0d84#32 4,
   .fetch 0x0d88#32 2, .load 0x0f34#32 .W32,
   .fetch 0x0d8a#32 2, .load 0x0f58#32 .W32,
   .fetch 0x0d8c#32 4, .jump] ++
  divstepsNLeak 0x0f10#32 0x0d90#32 ++
  [.fetch 0x0d90#32 2, .store 0x0fdc#32 .W32,
   .fetch 0x0d92#32 2, .store 0x0fe8#32 .W32,
   .fetch 0x0d94#32 2, .store 0x0fec#32 .W32,
   .fetch 0x0d96#32 2, .load 0x0ff0#32 .W32,
   .fetch 0x0d98#32 2,
   .fetch 0x0d9a#32 2, .store 0x0ff0#32 .W32,
   .fetch 0x0d9c#32 2, .branch true,
   .fetch 0x0e48#32 2, .load 0x0fe0#32 .W32,
   .fetch 0x0e4a#32 4, .fetch 0x0e4e#32 4, .fetch 0x0e52#32 4,
   .fetch 0x0e56#32 2, .fetch 0x0e58#32 2, .fetch 0x0e5a#32 4, .jump] ++
  sgUpdateFgLeak 0x0f10#32 0x0f34#32 0x0f58#32 2 0x0e5e#32 ++
  [.fetch 0x0e5e#32 2, .store 0x0fe8#32 .W32,
   .fetch 0x0e60#32 2, .load 0x0fe4#32 .W32,
   .fetch 0x0e62#32 2, .fetch 0x0e64#32 2, .fetch 0x0e66#32 4,
   .fetch 0x0e6a#32 2, .fetch 0x0e6c#32 2,
   .fetch 0x0e6e#32 2, .store 0x0ff0#32 .W32,
   .fetch 0x0e70#32 2, .fetch 0x0e72#32 2, .jump] ++
  sgUpdateDeNLeak 0x0f7c#32 0x0f9c#32 0x0fbc#32 0x0e74#32 ++
  [.fetch 0x0e74#32 2, .load 0x0ff0#32 .W32,
   .fetch 0x0e76#32 2, .load 0x0fe8#32 .W32,
   .fetch 0x0e78#32 2, .fetch 0x0e7a#32 2, .jump] ++
  sgFinalizeNLeak 0x0f7c#32 0x0f10#32 0x0e7c#32 ++
  [.fetch 0x0e7c#32 2, .load 0x0ff0#32 .W32,
   .fetch 0x0e7e#32 2, .fetch 0x0e80#32 2, .jump]

noncomputable def phaseALoopLeak : Nat → LeakTrace 32
  | 0 => phaseALastLeak
  | r + 1 => phaseABatchLeak (19 - (r + 1)) ++ phaseALoopLeak r

/-- Full secret-independent CT leak trace of `main`'s SafeGCD section (`0x0d70..0x0e80`,
stopping at entry to `mul_inv2_88_n` at `0x0bdc` with `x1 = 0x0e82#32`). -/
noncomputable def phaseADriverLeak : LeakTrace 32 :=
  [.fetch 0x0d70#32 2, .store 0x0ff8#32 .W32,
   .fetch 0x0d72#32 2, .fetch 0x0d74#32 2, .store 0x0fdc#32 .W32,
   .fetch 0x0d76#32 2, .store 0x0fe0#32 .W32,
   .fetch 0x0d78#32 2, .store 0x0fe4#32 .W32,
   .fetch 0x0d7a#32 2, .fetch 0x0d7c#32 2, .store 0x0ff0#32 .W32,
   .fetch 0x0d7e#32 2, .store 0x0ff4#32 .W32] ++
  phaseALoopLeak 19

/-! ## 3. Batch Invariant & Loop Proof (`0x0d80..0x0e80`) -/

/-- Exact SafeGCD batch invariant at `0x0d80` before batch `b ∈ 0..19` (`rem = 20 - b`). -/
def PhaseABatchInv (k : Nat) (startCyc : BitVec 32) (b : Nat)
    (stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)) : Prop :=
  stk4.length = 4 ∧ f0Ws.length = 9 ∧ f1Ws.length = 9 ∧ gWs.length = 9 ∧
  d0Ws.length = 8 ∧ d1Ws.length = 8 ∧ eWs.length = 8 ∧
  ∃ (_hmetaL : metaWs.length = 8), pad1.length = 1 ∧
  let rb := divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)
  let t1 := phaseBBatchT1 (b + 1)
  let fCur := if b % 2 = 0 then f0Ws else f1Ws
  let dCur := if b % 2 = 0 then d0Ws else d1Ws
  (∃ m_b : Int, -(2 * m_b + 1) = rb.1 ∧
    -(2 ^ 30 : Int) + 30 ≤ m_b ∧ m_b ≤ (2 ^ 30 : Int) - 30 ∧
    metaWs[0]'(by omega) = BitVec.ofInt 32 m_b) ∧
  metaWs[1]'(by omega) = (if b % 2 = 0 then 0#32 else 36#32) ∧
  metaWs[2]'(by omega) = (if b % 2 = 0 then 0#32 else 32#32) ∧
  metaWs[5]'(by omega) = BitVec.ofNat 32 (20 - b) ∧
  metaWs[6]'(by omega) = BitVec.ofNat 32 b ∧
  metaWs[7]'(by omega) = startCyc ∧
  evalSigned32 (fCur.take (t1 + 1)) = rb.2.1 ∧
  evalSigned32 (gWs.take (t1 + 1)) = rb.2.2.1 ∧
  (1 ≤ b → b ≤ 7 →
    evalSigned32 (dCur.take b) = rb.2.2.2.v ∧ evalSigned32 (eWs.take b) = rb.2.2.2.r ∧
    rb.2.2.2.v.natAbs ≤ 2 ^ (30 * b) ∧ rb.2.2.2.r.natAbs ≤ 2 ^ (30 * b)) ∧
  (8 ≤ b →
    (evalWords32 dCur : Int) % (n256 : Int) = rb.2.2.2.v % (n256 : Int) ∧
    (evalWords32 eWs : Int) % (n256 : Int) = rb.2.2.2.r % (n256 : Int))

theorem phaseA_lw_meta {off i : Nat} {rd rs1 : Reg} {imm : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    {stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)} {R : Mem 32 → Prop}
    (hlt : off + 2 < 2 ^ 32)
    (hfd : phaseBFetchDecodeFast off = some (2, ⟨.LW rd ⟨rs1, .int64 imm⟩⟩))
    (hpure : checkPureAndPrecondAtPc (BitVec.ofNat 32 off) = true)
    (haddr : d.regs.get rs1 + imm.toBitVec.setWidth 32 = 0x0fdc#32 + BitVec.ofNat 32 (4 * i))
    (hmetaL : metaWs.length = 8) (hi : i < 8)
    (hmem : d.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (hcont : Eventually byteStepCTPure Q
      ⟨⟨{ d with regs := d.regs.set rd (metaWs[i]'(by omega)) }, Int64.ofNat (off + 2)⟩,
        tr ++ [.fetch (BitVec.ofNat 32 off) 2,
               .load (0x0fdc#32 + BitVec.ofNat 32 (4 * i)) .W32]⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat off⟩, tr⟩ :=
  pure_step_lw (base := 0x0fdc#32) (ws := metaWs) (i := i)
    (R := wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
      wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆
      wordsAt 0x0fbc#32 eWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    hlt
    ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆ R, fperm% [phaseAFrame] hmem⟩
    hfd hpure haddr (by omega) (by omega)
    (isAligned_w32_of_mod (by wnf_omega)) (fperm% [phaseAFrame] hmem) hcont

theorem phaseA_sw_meta {off i : Nat} {rs2 rs1 : Reg} {imm : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    {stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)} {R : Mem 32 → Prop}
    (hlt : off + 2 < 2 ^ 32)
    (hfd : phaseBFetchDecodeFast off = some (2, ⟨.SW rs2 ⟨rs1, .int64 imm⟩⟩))
    (hpure : checkPureAndPrecondAtPc (BitVec.ofNat 32 off) = true)
    (haddr : d.regs.get rs1 + imm.toBitVec.setWidth 32 = 0x0fdc#32 + BitVec.ofNat 32 (4 * i))
    (hmetaL : metaWs.length = 8) (hi : i < 8)
    (hmem : d.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (hcont : ∀ dm',
      (dm' =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs (metaWs.set i (d.regs.get rs2)) pad1 ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure Q
        ⟨⟨{ d with dmem := dm' }, Int64.ofNat (off + 2)⟩,
          tr ++ [.fetch (BitVec.ofNat 32 off) 2,
                 .store (0x0fdc#32 + BitVec.ofNat 32 (4 * i)) .W32]⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat off⟩, tr⟩ :=
  pure_step_sw (base := 0x0fdc#32) (ws := metaWs) (i := i)
    (R := wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
      wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆
      wordsAt 0x0fbc#32 eWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    hlt hfd hpure haddr (by omega) (by omega)
    (isAligned_w32_of_mod (by wnf_omega)) (fperm% [phaseAFrame] hmem)
    fun dm' hdm' =>
      let hdmF : dm' =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs
          (metaWs.set i (d.regs.get rs2)) pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R :=
        fperm% [phaseAFrame] hdm'
      ⟨⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs (metaWs.set i (d.regs.get rs2)) pad1 ⋆ R,
        fperm% [phaseAFrame] hdmF⟩, hcont dm' hdmF⟩

theorem phaseA_toggle_loop {d : MachineData 32} {tr : LeakTrace 32}
    {stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)} {R : Mem 32 → Prop}
    {Q : MachineStateCT 32 → Prop} {b : Nat}
    (hmetaL : metaWs.length = 8) (hsp : d.regs.get .x2 = 0x0f10#32)
    (hfOff : metaWs[1]'(by omega) = if b % 2 = 0 then 0#32 else 36#32)
    (hdOff : metaWs[2]'(by omega) = if b % 2 = 0 then 0#32 else 32#32)
    (hmem : d.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (hcont : ∀ d',
      d'.regs.get .x2 = 0x0f10#32 →
      (d'.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs
        ((metaWs.set 1 (if (b + 1) % 2 = 0 then 0#32 else 36#32)).set 2
          (if (b + 1) % 2 = 0 then 0#32 else 32#32)) pad1 ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      Eventually byteStepCTPure Q
        ⟨⟨d', Int64.ofNat 0x0d80⟩,
          tr ++ [.fetch 0x0e36#32 2, .load 0x0fe0#32 .W32, .fetch 0x0e38#32 4,
                 .fetch 0x0e3c#32 2, .store 0x0fe0#32 .W32,
                 .fetch 0x0e3e#32 2, .load 0x0fe4#32 .W32, .fetch 0x0e40#32 4,
                 .fetch 0x0e44#32 2, .store 0x0fe4#32 .W32,
                 .fetch 0x0e46#32 2, .jump]⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat 0x0e36⟩, tr⟩ := by
  have hro : RodataInv d.dmem :=
    ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆ R, fperm% [phaseAFrame] hmem⟩
  have hfToggle : (if b % 2 = 0 then 0#32 else 36#32) ^^^ (36 : Int64).toBitVec.setWidth 32 =
      if (b + 1) % 2 = 0 then 0#32 else 36#32 := by
    by_cases he : b % 2 = 0
    · have hne : (b + 1) % 2 ≠ 0 := by omega
      simp only [he, hne, ↓reduceIte]
      decide
    · have he1 : (b + 1) % 2 = 0 := by omega
      simp only [he, he1, ↓reduceIte]
      decide
  have hdToggle : (if b % 2 = 0 then 0#32 else 32#32) ^^^ (32 : Int64).toBitVec.setWidth 32 =
      if (b + 1) % 2 = 0 then 0#32 else 32#32 := by
    by_cases he : b % 2 = 0
    · have hne : (b + 1) % 2 ≠ 0 := by omega
      simp only [he, hne, ↓reduceIte]
      decide
    · have he1 : (b + 1) % 2 = 0 := by omega
      simp only [he, he1, ↓reduceIte]
      decide
  refine phaseA_lw_meta (rd := .x13) (rs1 := .x2) (imm := 208) (i := 1)
    (by decide) (by decide) (by decide) (by
      rw [hsp]
      decide) hmetaL (by omega) hmem ?_
  refine aluBlockPure_sound (block := [(4, ⟨.XORI .x13 .x13 (.int64 36)⟩)]) hro (by decide) ?_
  rw [show blockBytes [(4, ⟨.XORI .x13 .x13 (.int64 36)⟩)] = 4 by decide]
  have hfVal : (evalAluBlock (0x0e36 + 2) [(4, ⟨.XORI .x13 .x13 (.int64 36)⟩)]
      (d.regs.set .x13 (metaWs[1]'(by omega)))).get .x13 =
      if (b + 1) % 2 = 0 then 0#32 else 36#32 := by
        rf_norm [hfOff]
        exact hfToggle
  refine phaseA_sw_meta (rs2 := .x13) (rs1 := .x2) (imm := 208) (i := 1)
    (by decide) (by decide) (by decide) (by
      rf_norm [hsp]
      decide) hmetaL (by omega) hmem
    fun dm1 hdm1 => ?_
  rw [hfVal] at hdm1
  let meta1 := metaWs.set 1 (if (b + 1) % 2 = 0 then 0#32 else 36#32)
  have hro1 : RodataInv dm1 :=
    ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs meta1 pad1 ⋆ R, fperm% [phaseAFrame] hdm1⟩
  refine phaseA_lw_meta (rd := .x13) (rs1 := .x2) (imm := 212) (i := 2)
    (by decide) (by decide) (by decide) (by
      rf_norm [hsp]
      decide) (by simp [hmetaL])
    (by omega) hdm1 ?_
  refine aluBlockPure_sound (block := [(4, ⟨.XORI .x13 .x13 (.int64 32)⟩)]) hro1 (by decide) ?_
  rw [show blockBytes [(4, ⟨.XORI .x13 .x13 (.int64 32)⟩)] = 4 by decide]
  have hdVal : (evalAluBlock (0x0e36 + 2 + 4 + 2 + 2) [(4, ⟨.XORI .x13 .x13 (.int64 32)⟩)]
      ((evalAluBlock (0x0e36 + 2) [(4, ⟨.XORI .x13 .x13 (.int64 36)⟩)]
        (d.regs.set .x13 (metaWs[1]'(by omega)))).set .x13
        (meta1[2]'(by simp [meta1, hmetaL])))).get .x13 =
      if (b + 1) % 2 = 0 then 0#32 else 32#32 := by
    rf_norm
    dsimp only [meta1]
    rw [List.getElem_set_ne (by decide), hdOff]
    exact hdToggle
  refine phaseA_sw_meta (rs2 := .x13) (rs1 := .x2) (imm := 212) (i := 2)
    (by decide) (by decide) (by decide) (by
      rf_norm [hsp]
      decide) (by simp [hmetaL])
    (by omega) hdm1 fun dm2 hdm2 => ?_
  rw [hdVal] at hdm2
  have hro2 : RodataInv dm2 :=
    ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs _ pad1 ⋆ R, fperm% [phaseAFrame] hdm2⟩
  refine pure_step_jal (sz := 2) (tgt := 0x0d80) (rd := .x0) (imm := -198)
    (by decide) hro2 (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  simp only [aluBlockLeak, List.append_assoc, List.cons_append, List.nil_append]
  exact hcont _ (by rf_norm [hsp]) hdm2

theorem phaseA_divsteps_header {k b : Nat} {startCyc : BitVec 32}
    {d : MachineData 32} {tr : LeakTrace 32}
    {stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)} {R : Mem 32 → Prop}
    (hb : b ≤ 19) (_hk1 : 1 ≤ k) (_hklt : k < n256)
    (hsp : d.regs.get .x2 = 0x0f10#32)
    (hinv : PhaseABatchInv k startCyc b stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1)
    (hmem : d.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    let rb := divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofNat (if b = 19 then 0x0e48 else 0x0d9e) ∧
        st.ms.data.regs.get .x2 = 0x0f10#32 ∧
        st.ms.data.regs.get .x13 = BitVec.ofNat 32 (19 - b) ∧
        (∃ (m_b : Int) (stk4' : List (BitVec 32)),
          -(2 * m_b + 1) = rb.1 ∧
          stk4'.length = 4 ∧
          let s30 := mDivstep2N 30 ⟨m_b, rb.2.1, rb.2.2.1, SwarMat.id⟩
          let meta' := (((metaWs.set 0 (BitVec.ofInt 32 s30.m)).set 3
            (BitVec.ofInt 32 s30.mat.q)).set 4 (BitVec.ofInt 32 s30.mat.r)).set 5
            (BitVec.ofNat 32 (19 - b))
          st.ms.data.regs.get .x8 = BitVec.ofInt 32 s30.mat.u ∧
          st.ms.data.regs.get .x9 = BitVec.ofInt 32 s30.mat.v ∧
          (BitVec.ofInt 32 s30.mat.u).toInt = s30.mat.u ∧
          (BitVec.ofInt 32 s30.mat.v).toInt = s30.mat.v ∧
          (BitVec.ofInt 32 s30.mat.q).toInt = s30.mat.q ∧
          (BitVec.ofInt 32 s30.mat.r).toInt = s30.mat.r ∧
          s30.mat.u.natAbs + s30.mat.v.natAbs ≤ 2 ^ 30 ∧
          s30.mat.q.natAbs + s30.mat.r.natAbs ≤ 2 ^ 30 ∧
          (st.ms.data.dmem =⋆ phaseAFrame stk4' f0Ws f1Ws gWs d0Ws d1Ws eWs meta' pad1 ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ phaseAHeadLeak b)
      ⟨⟨d, Int64.ofNat 0x0d80⟩, tr⟩ := by
  rcases hinv with ⟨hstkL, hf0L, hf1L, hgL, hd0L, hd1L, heL, hmetaL, hpadL, hrest⟩
  rcases hiter : divstep2Iter (30 * b) 1 (n256 : Int) (k : Int) with ⟨d_b, f_b, g_b, mat_b⟩
  rw [hiter] at hrest
  rcases hrest with ⟨⟨m_b, hm_b, hm_lo, hm_hi, hmeta0⟩, hmeta1, _, hmeta5, _, _, hfEv, hgEv, _, _⟩
  dsimp only at hfEv hgEv ⊢
  have hro : RodataInv d.dmem :=
    ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆ R, fperm% [phaseAFrame] hmem⟩
  refine phaseA_lw_meta (rd := .x10) (rs1 := .x2) (imm := 204) (i := 0)
    (by decide) (by decide) (by decide) (by
      rw [hsp]
      decide) hmetaL (by omega) hmem ?_
  refine phaseA_lw_meta (rd := .x13) (rs1 := .x2) (imm := 208) (i := 1)
    (by decide) (by decide) (by decide) (by
      rf_norm [hsp]
      decide) hmetaL (by omega) hmem ?_
  refine aluBlockPure_sound (block := [(4, ⟨.ADD .x11 .x2 .x13⟩)]) hro (by decide) ?_
  rw [show blockBytes [(4, ⟨.ADD .x11 .x2 .x13⟩)] = 4 by decide]
  have ht1pos : 1 ≤ phaseBBatchT1 (b + 1) + 1 := by omega
  have ht1le9 : phaseBBatchT1 (b + 1) + 1 ≤ 9 := by
    dsimp only [phaseBBatchT1]
    split <;> omega
  let Post : MachineStateCT 32 → Prop := fun st =>
    st.ms.pc = Int64.ofNat (if b = 19 then 0x0e48 else 0x0d9e) ∧
    st.ms.data.regs.get .x2 = 0x0f10#32 ∧
    st.ms.data.regs.get .x13 = BitVec.ofNat 32 (19 - b) ∧
    (∃ (m_b : Int) (stk4' : List (BitVec 32)),
      -(2 * m_b + 1) = d_b ∧ stk4'.length = 4 ∧
      let s30 := mDivstep2N 30 ⟨m_b, f_b, g_b, SwarMat.id⟩
      let meta' := (((metaWs.set 0 (BitVec.ofInt 32 s30.m)).set 3
        (BitVec.ofInt 32 s30.mat.q)).set 4 (BitVec.ofInt 32 s30.mat.r)).set 5
        (BitVec.ofNat 32 (19 - b))
      st.ms.data.regs.get .x8 = BitVec.ofInt 32 s30.mat.u ∧
      st.ms.data.regs.get .x9 = BitVec.ofInt 32 s30.mat.v ∧
      (BitVec.ofInt 32 s30.mat.u).toInt = s30.mat.u ∧
      (BitVec.ofInt 32 s30.mat.v).toInt = s30.mat.v ∧
      (BitVec.ofInt 32 s30.mat.q).toInt = s30.mat.q ∧
      (BitVec.ofInt 32 s30.mat.r).toInt = s30.mat.r ∧
      s30.mat.u.natAbs + s30.mat.v.natAbs ≤ 2 ^ 30 ∧
      s30.mat.q.natAbs + s30.mat.r.natAbs ≤ 2 ^ 30 ∧
      (st.ms.data.dmem =⋆ phaseAFrame stk4' f0Ws f1Ws gWs d0Ws d1Ws eWs meta' pad1 ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
    st.leak = tr ++ phaseAHeadLeak b
  change Eventually byteStepCTPure Post _
  have hdivCont : ∀ (f0Val : BitVec 32), f0Val = BitVec.ofInt 32 f_b →
      Eventually byteStepCTPure Post
        ⟨⟨{ d with regs := ((evalAluBlock (0x0d80 + 2 + 2) [(4, ⟨.ADD .x11 .x2 .x13⟩)]
            ((d.regs.set .x10 (metaWs[0]'(by omega))).set .x13 (metaWs[1]'(by
              omega)))).set .x11 f0Val) },
          Int64.ofNat (0x0d80 + 2 + 2 + 4 + 2)⟩,
          tr ++ [.fetch 0x0d80#32 2, .load (0x0fdc#32 + BitVec.ofNat 32 (4 * 0)) .W32] ++
            [.fetch 0x0d82#32 2, .load (0x0fdc#32 + BitVec.ofNat 32 (4 * 1)) .W32] ++
            aluBlockLeak (0x0d80 + 2 + 2) [(4, ⟨.ADD .x11 .x2 .x13⟩)] ++
            [.fetch 0x0d88#32 2, .load ((if b % 2 = 0 then 0x0f10#32 else 0x0f34#32) +
              BitVec.ofNat 32 (4 * 0)) .W32]⟩ := by
    intro f0Val hf0Val
    have hg0Val : gWs[0]'(by omega) = BitVec.ofInt 32 g_b := by
      rw [← hgEv]
      exact (evalSigned32_lsb gWs ht1pos (by omega)).symm
    refine pure_step_lw (sz := 2) (rd := .x12) (rs1 := .x2) (imm := 72)
      (base := 0x0f58#32) (ws := gWs)
      (R := wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
        wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆
        wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (i := 0) (by decide) hro (by decide) (by decide) (by
        rf_norm [hsp]
        decide)
      (by omega) (by omega) (by decide)
      (fperm% [phaseAFrame] hmem) ?_
    refine pure_step_jal (sz := 4) (tgt := 0x037c) (rd := .x1) (imm := -2576)
      (by decide) hro (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    have hstk0 : 0x0f10#32 - 16#32 = 0x0f00#32 := by decide
    refine eventually_bind (divsteps_n_spec (sp0 := 0x0f10#32) (retPc := 0x0d90#32)
      (stk4 := stk4) (m := m_b) (f := f_b) (g := g_b)
      (R := wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f58#32 gWs ⋆
        wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆
        wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R)
      hstkL (by decide) (by decide) (by rf_norm [hsp]) (by rf_norm)
      (by rf_norm [hmeta0]) (by rf_norm [hf0Val]) (by rf_norm [hg0Val])
      hm_lo hm_hi (by
        rw [hstk0]
        dsimp only [phaseAFrame] at hmem
        fperm [phaseAFrame] hmem))
      fun st1 hst1 => ?_
    rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
    rcases hst1 with ⟨hpc1, hdm1, hsp1, _, hm1, hu1, hv1, hq1, hr1, hl1u, hl1q, hlk1⟩
    dsimp only at hpc1 hdm1 hsp1 hm1 hu1 hv1 hq1 hr1 hl1u hl1q hlk1
    have hpc1Eq : pc1 = Int64.ofNat 0x0d90 :=
      hpc1.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
    subst hpc1Eq
    rw [hstk0] at hdm1
    let stk4' := stk4.set 0 0x0d90#32
    let Rmeta1 : Mem 32 → Prop :=
      wordsAt 0x0f00#32 stk4' ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f34#32 f1Ws ⋆
      wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆
      wordsAt 0x0fbc#32 eWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R
    obtain ⟨s30, hs30⟩ : ∃ s, s = mDivstep2N 30 ⟨m_b, f_b, g_b, SwarMat.id⟩ := ⟨_, rfl⟩
    rw [← hs30] at hm1 hu1 hv1 hq1 hr1 hl1u hl1q
    have hu1' : d1.regs.get .x8 = BitVec.ofInt 32 s30.mat.u := by rw [← hu1, BitVec.ofInt_toInt]
    have hv1' : d1.regs.get .x9 = BitVec.ofInt 32 s30.mat.v := by rw [← hv1, BitVec.ofInt_toInt]
    have hq1' : d1.regs.get .x5 = BitVec.ofInt 32 s30.mat.q := by rw [← hq1, BitVec.ofInt_toInt]
    have hr1' : d1.regs.get .x6 = BitVec.ofInt 32 s30.mat.r := by rw [← hr1, BitVec.ofInt_toInt]
    have huInt : (BitVec.ofInt 32 s30.mat.u).toInt = s30.mat.u := by rw [← hu1', hu1]
    have hvInt : (BitVec.ofInt 32 s30.mat.v).toInt = s30.mat.v := by rw [← hv1', hv1]
    have hqInt : (BitVec.ofInt 32 s30.mat.q).toInt = s30.mat.q := by rw [← hq1', hq1]
    have hrInt : (BitVec.ofInt 32 s30.mat.r).toInt = s30.mat.r := by rw [← hr1', hr1]
    have hdm1F : d1.dmem =⋆ phaseAFrame stk4' f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := by
      dsimp only [stk4']
      exact fperm% [phaseAFrame] hdm1
    refine phaseA_sw_meta (rs2 := .x10) (rs1 := .x2) (imm := 204) (i := 0)
      (by decide) (by decide) (by decide) (by
        rw [hsp1]
        decide) hmetaL (by omega) hdm1F
      fun dm2 hdm2 => ?_
    rw [hm1] at hdm2
    refine phaseA_sw_meta (rs2 := .x5) (rs1 := .x2) (imm := 216) (i := 3)
      (by decide) (by decide) (by decide) (by
        rw [hsp1]
        decide) (by simp [hmetaL]) (by omega) hdm2
      fun dm3 hdm3 => ?_
    rw [hq1'] at hdm3
    refine phaseA_sw_meta (rs2 := .x6) (rs1 := .x2) (imm := 220) (i := 4)
      (by decide) (by decide) (by decide) (by
        rw [hsp1]
        decide) (by simp [hmetaL]) (by omega) hdm3
      fun dm4 hdm4 => ?_
    rw [hr1'] at hdm4
    let meta3 := ((metaWs.set 0 (BitVec.ofInt 32 s30.m)).set 3 (BitVec.ofInt 32 s30.mat.q)).set 4
      (BitVec.ofInt 32 s30.mat.r)
    have hro4 : RodataInv dm4 :=
      ⟨phaseAFrame stk4' f0Ws f1Ws gWs d0Ws d1Ws eWs meta3 pad1 ⋆ R, fperm% [phaseAFrame] hdm4⟩
    refine phaseA_lw_meta (rd := .x13) (rs1 := .x2) (imm := 224) (i := 5)
      (by decide) (by decide) (by decide) (by
        rw [hsp1]
        decide) (by simp [hmetaL])
      (by omega) hdm4 ?_
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x13 .x13 (.int64 (-1))⟩)]) hro4 (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x13 .x13 (.int64 (-1))⟩)] = 2 by decide]
    have hremDec : (evalAluBlock (0x0d90 + 2 + 2 + 2 + 2) [(2, ⟨.ADDI .x13 .x13 (.int64 (-1))⟩)]
        (d1.regs.set .x13 (meta3[5]'(by simp [meta3, hmetaL])))).get .x13 =
        BitVec.ofNat 32 (19 - b) := by
      rf_norm
      dsimp only [meta3]
      simp only [List.getElem_set_ne (by decide : 4 ≠ 5), List.getElem_set_ne (by decide : 3 ≠ 5),
        List.getElem_set_ne (by decide : 0 ≠ 5), hmeta5]
      have h1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
      rw [h1]
      wnf_omega
    refine phaseA_sw_meta (rs2 := .x13) (rs1 := .x2) (imm := 224) (i := 5)
      (by decide) (by decide) (by decide) (by
        rf_norm [hsp1]
        decide) (by simp [hmetaL])
      (by omega) hdm4 fun dm5 hdm5 => ?_
    rw [hremDec] at hdm5
    have hro5 : RodataInv dm5 :=
      ⟨phaseAFrame stk4' f0Ws f1Ws gWs d0Ws d1Ws eWs _ pad1 ⋆ R, fperm% [phaseAFrame] hdm5⟩
    have hbeq : (BitVec.ofNat 32 (19 - b) == 0#32) = (b == 19) := by
      by_cases hb19 : b = 19
      · subst hb19
        decide
      · have h1 : (b == 19) = false := by simp [hb19]
        rw [h1, beq_eq_false_iff_ne]
        intro h0
        have hn := congrArg BitVec.toNat h0
        simp at hn
        omega
    refine pure_step_branch (sz := 2) (op := .BEQ .x13 .x0 (.int64 172))
      (taken := b == 19) (tgt := 0x0e48) (by decide) hro5 (by decide) (by decide)
      ⟨.x13, .x0, Or.inl ⟨rfl, by
        dsimp only
        rw [hremDec]
        have hx0 : ∀ rf, (evalAluBlock (0x0d90 + 2 + 2 + 2 + 2)
            [(2, ⟨.ADDI .x13 .x13 (.int64 (-1))⟩)] rf).get .x0 = 0#32 := fun _ => by rf_norm
        rw [hx0, hbeq]⟩⟩
      (fun _ => ⟨by decide, by decide, by decide⟩) (.done _ ?_)
    dsimp only [Post]
    refine ⟨by by_cases hb19 : b = 19 <;> simp [hb19], by rf_norm [hsp1], hremDec,
      ⟨m_b, stk4', hm_b, by simp [stk4', hstkL], ?_⟩, ?_⟩
    · rw [← hs30]
      exact ⟨by rf_norm [hu1'], by rf_norm [hv1'],
        huInt, hvInt, hqInt, hrInt, hl1u, hl1q,
        by
          dsimp only [phaseAFrame, Rmeta1, meta3] at hdm5 ⊢
          fperm [phaseAFrame] hdm5⟩
    rw [hlk1]
    dsimp only [phaseAHeadLeak]
    simp only [aluBlockLeak, List.append_assoc, List.cons_append, List.nil_append,
      show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
    rfl
  by_cases he : b % 2 = 0
  · simp only [he, ↓reduceIte] at hmeta1 hfEv hdivCont ⊢
    refine pure_step_lw (sz := 2) (rd := .x11) (rs1 := .x11) (imm := 0)
      (base := 0x0f10#32) (ws := f0Ws)
      (R := wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f58#32 gWs ⋆
        wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆
        wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (i := 0) (by decide) hro (by decide) (by decide) (by
        rf_norm [hsp, hmeta1]
        decide)
      (by omega) (by omega) (by decide)
      (fperm% [phaseAFrame] hmem) ?_
    exact hdivCont (f0Ws[0]'(by omega)) (by
      rw [← hfEv]
      exact (evalSigned32_lsb f0Ws ht1pos (by omega)).symm)
  · simp only [he, ↓reduceIte] at hmeta1 hfEv hdivCont ⊢
    refine pure_step_lw (sz := 2) (rd := .x11) (rs1 := .x11) (imm := 0)
      (base := 0x0f34#32) (ws := f1Ws)
      (R := wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f10#32 f0Ws ⋆ wordsAt 0x0f58#32 gWs ⋆
        wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆
        wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (i := 0) (by decide) hro (by decide) (by decide) (by
        rf_norm [hsp, hmeta1]
        decide)
      (by omega) (by omega) (by decide)
      (fperm% [phaseAFrame] hmem) ?_
    exact hdivCont (f1Ws[0]'(by omega)) (by
      rw [← hfEv]
      exact (evalSigned32_lsb f1Ws ht1pos (by omega)).symm)

theorem phaseA_batch_fg_step {k b : Nat} {_startCyc : BitVec 32} {m_b : Int}
    {d : MachineData 32} {tr : LeakTrace 32}
    {stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)} {R : Mem 32 → Prop}
    (hb : b ≤ 18) (hk1 : 1 ≤ k) (hklt : k < n256)
    (hstkL : stk4.length = 4) (hf0L : f0Ws.length = 9) (hf1L : f1Ws.length = 9) (hgL : gWs.length =
      9)
    (_hd0L : d0Ws.length = 8) (_hd1L : d1Ws.length = 8) (_heL : eWs.length = 8)
    (hmetaL : metaWs.length = 8) (_hpadL : pad1.length = 1)
    (hsp : d.regs.get .x2 = 0x0f10#32)
    (h13 : d.regs.get .x13 = BitVec.ofNat 32 (19 - b))
    (hm_b : -(2 * m_b + 1) = (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).1)
    (hmeta1 : metaWs[1]'(by omega) = if b % 2 = 0 then 0#32 else 36#32)
    (hmeta2 : metaWs[2]'(by omega) = if b % 2 = 0 then 0#32 else 32#32)
    (hmeta3 : metaWs[3]'(by omega) = BitVec.ofInt 32 (mDivstep2N 30 ⟨m_b,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.1,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.1, SwarMat.id⟩).mat.q)
    (hmeta4 : metaWs[4]'(by omega) = BitVec.ofInt 32 (mDivstep2N 30 ⟨m_b,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.1,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.1, SwarMat.id⟩).mat.r)
    (hmeta6 : metaWs[6]'(by omega) = BitVec.ofNat 32 b)
    (h8 : d.regs.get .x8 = BitVec.ofInt 32 (mDivstep2N 30 ⟨m_b,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.1,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.1, SwarMat.id⟩).mat.u)
    (h9 : d.regs.get .x9 = BitVec.ofInt 32 (mDivstep2N 30 ⟨m_b,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.1,
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.1, SwarMat.id⟩).mat.v)
    (hfEv : evalSigned32 ((if b % 2 = 0 then f0Ws else f1Ws).take (phaseBBatchT1 (b + 1) + 1)) =
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.1)
    (hgEv : evalSigned32 (gWs.take (phaseBBatchT1 (b + 1) + 1)) =
      (divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)).2.2.1)
    (hmem : d.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    let rb := divstep2Iter (30 * b) 1 (n256 : Int) (k : Int)
    let rn := divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int)
    let s30 := mDivstep2N 30 ⟨m_b, rb.2.1, rb.2.2.1, SwarMat.id⟩
    let dCurPtr : BitVec 32 := if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32
    let dNextPtr : BitVec 32 := if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofNat 0x0ddc ∧
        st.ms.data.regs.get .x2 = 0x0f10#32 ∧
        st.ms.data.regs.get .x8 = BitVec.ofInt 32 s30.mat.u ∧
        st.ms.data.regs.get .x9 = BitVec.ofInt 32 s30.mat.v ∧
        st.ms.data.regs.get .x10 = dNextPtr ∧
        st.ms.data.regs.get .x11 = dCurPtr ∧
        st.ms.data.regs.get .x12 = 0x0fbc#32 ∧
        st.ms.data.regs.get .x14 = 1#32 ∧
        st.ms.data.regs.get .x15 = BitVec.ofNat 32 (b + 1) ∧
        (∃ stk4' f0Ws' f1Ws' gWs',
          stk4'.length = 4 ∧ f0Ws'.length = 9 ∧ f1Ws'.length = 9 ∧ gWs'.length = 9 ∧
          evalSigned32 ((if (b + 1) % 2 = 0 then f0Ws' else f1Ws').take (phaseBBatchT1
            (b + 2) + 1)) = rn.2.1 ∧
          evalSigned32 (gWs'.take (phaseBBatchT1 (b + 2) + 1)) = rn.2.2.1 ∧
          (st.ms.data.dmem =⋆ phaseAFrame stk4' f0Ws' f1Ws' gWs' d0Ws d1Ws eWs
            (metaWs.set 6 (BitVec.ofNat 32 (b + 1))) pad1 ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = tr ++ phaseAFgLeak b)
      ⟨⟨d, Int64.ofNat 0x0d9e⟩, tr⟩ := by
  have hbr := batch_divstep_30_bridge b k hk1 hklt m_b hm_b
  have hbd := batch_bounds_at (b + 1) (by omega) k hk1 hklt
  rcases hiter : divstep2Iter (30 * b) 1 (n256 : Int) (k : Int) with ⟨d_b, f_b, g_b, mat_b⟩
  rcases hiterN : divstep2Iter (30 * (b + 1)) 1 (n256 : Int) (k : Int) with ⟨d_n, f_n, g_n, mat_n⟩
  dsimp only at hbr hbd
  rw [hiter, hiterN] at hbr
  rw [hiterN] at hbd
  rw [hiter] at hmeta3 hmeta4 h8 h9 hfEv hgEv
  dsimp only at hbr hbd hmeta3 hmeta4 h8 h9 hfEv hgEv ⊢
  have hro : RodataInv d.dmem :=
    ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆ R, fperm% [phaseAFrame] hmem⟩
  obtain ⟨s30, hs30⟩ : ∃ s, s = mDivstep2N 30 ⟨m_b, f_b, g_b, SwarMat.id⟩ := ⟨_, rfl⟩
  have hl1 := mDivstep2N_l1_bounds 30 m_b f_b g_b
  rw [← hs30] at hbr hmeta3 hmeta4 h8 h9 hl1 ⊢
  dsimp only [SwarMat.l1Row1, SwarMat.l1Row2] at hl1
  have huInt := bv32_ofInt_toInt_small (x := s30.mat.u) (by omega)
  have hvInt := bv32_ofInt_toInt_small (x := s30.mat.v) (by omega)
  have hqInt := bv32_ofInt_toInt_small (x := s30.mat.q) (by omega)
  have hrInt := bv32_ofInt_toInt_small (x := s30.mat.r) (by omega)
  -- 1. Compute `n = phaseBBatchT1 (b + 1) = min 8 ((19 - b) / 2 + 3)` (`0x0d9e..0x0dac`)
  let t1Blk : List (Nat × Instr) := [
    (4, ⟨.SRLI .x6 .x13 1⟩),
    (2, ⟨.ADDI .x6 .x6 (.int64 3)⟩),
    (2, ⟨.ADDI .x14 .x0 (.int64 8)⟩)
  ]
  refine aluBlockPure_sound (block := t1Blk) hro (by decide) ?_
  rw [show blockBytes t1Blk = 8 by decide]
  have ht1c := phaseB_t1_calc (19 - b) (by omega) (by omega)
  dsimp only at ht1c
  have ht1Def : phaseBBatchT1 (b + 1) = min 8 ((19 - b) / 2 + 3) := by
    dsimp only [phaseBBatchT1]
    have hrem : 20 - (b + 1) = 19 - b := by omega
    have hne : 19 - b ≠ 0 := by omega
    simp [hrem, hne]
  have h6raw : (evalAluBlock 0x0d9e t1Blk d.regs).get .x6 =
      (BitVec.ofNat 32 (19 - b) >>> 1) + 3#32 := by
    rf_norm [t1Blk, h13]
    rfl
  have h14_8 : (evalAluBlock 0x0d9e t1Blk d.regs).get .x14 = 8#32 := by
    rf_norm [t1Blk]
    decide
  -- Join continuation at `0x0dac` with `x6 = BitVec.ofNat 32 (phaseBBatchT1 (b + 1))`
  let Qfg : MachineStateCT 32 → Prop := fun st =>
    st.ms.pc = Int64.ofNat 0x0ddc ∧ st.ms.data.regs.get .x2 = 0x0f10#32 ∧
    st.ms.data.regs.get .x8 = BitVec.ofInt 32 s30.mat.u ∧
    st.ms.data.regs.get .x9 = BitVec.ofInt 32 s30.mat.v ∧
    st.ms.data.regs.get .x10 = (if b % 2 = 0 then 0x0f9c#32 else 0x0f7c#32) ∧
    st.ms.data.regs.get .x11 = (if b % 2 = 0 then 0x0f7c#32 else 0x0f9c#32) ∧
    st.ms.data.regs.get .x12 = 0x0fbc#32 ∧ st.ms.data.regs.get .x14 = 1#32 ∧
    st.ms.data.regs.get .x15 = BitVec.ofNat 32 (b + 1) ∧
    (∃ stk4' f0Ws' f1Ws' gWs',
      stk4'.length = 4 ∧ f0Ws'.length = 9 ∧ f1Ws'.length = 9 ∧ gWs'.length = 9 ∧
      evalSigned32 ((if (b + 1) % 2 = 0 then f0Ws' else f1Ws').take (phaseBBatchT1 (b + 2) + 1)) =
        f_n ∧
      evalSigned32 (gWs'.take (phaseBBatchT1 (b + 2) + 1)) = g_n ∧
      (st.ms.data.dmem =⋆ phaseAFrame stk4' f0Ws' f1Ws' gWs' d0Ws d1Ws eWs
        (metaWs.set 6 (BitVec.ofNat 32 (b + 1))) pad1 ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
    st.leak = tr ++ phaseAFgLeak b
  change Eventually byteStepCTPure Qfg _
  have hjoin : ∀ (d0 : MachineData 32) (tr0 : LeakTrace 32),
      d0.dmem = d.dmem →
      d0.regs.get .x2 = 0x0f10#32 →
      d0.regs.get .x6 = BitVec.ofNat 32 (phaseBBatchT1 (b + 1)) →
      d0.regs.get .x8 = BitVec.ofInt 32 s30.mat.u →
      d0.regs.get .x9 = BitVec.ofInt 32 s30.mat.v →
      tr0 = tr ++ [.fetch 0x0d9e#32 4, .fetch 0x0da2#32 2, .fetch 0x0da4#32 2,
        .fetch 0x0da6#32 4, .branch ((19 - b) / 2 + 3 < 8)] ++
        (if (19 - b) / 2 + 3 < 8 then [] else [.fetch 0x0daa#32 2]) →
      Eventually byteStepCTPure Qfg ⟨⟨d0, Int64.ofNat 0x0dac⟩, tr0⟩ := by
    intro d0 tr0 hdm0 hsp0 h60 h80 h90 htr0
    have hro0 : RodataInv d0.dmem := hdm0.symm ▸ hro
    have hmem0 : d0.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := hdm0.symm ▸ hmem
    refine phaseA_lw_meta (rd := .x26) (rs1 := .x2) (imm := 216) (i := 3)
      (by decide) (by decide) (by decide) (by
        rw [hsp0]
        decide) hmetaL (by omega) hmem0 ?_
    refine phaseA_lw_meta (rd := .x27) (rs1 := .x2) (imm := 220) (i := 4)
      (by decide) (by decide) (by decide) (by
        rf_norm [hsp0]
        decide) hmetaL (by omega) hmem0 ?_
    refine phaseA_lw_meta (rd := .x13) (rs1 := .x2) (imm := 208) (i := 1)
      (by decide) (by decide) (by decide) (by
        rf_norm [hsp0]
        decide) hmetaL (by omega) hmem0 ?_
    let ptrBlk : List (Nat × Instr) := [
      (4, ⟨.ADD .x11 .x2 .x13⟩),
      (4, ⟨.XORI .x14 .x13 (.int64 36)⟩),
      (4, ⟨.ADD .x10 .x2 .x14⟩),
      (2, ⟨.ADDI .x12 .x2 (.int64 72)⟩)
    ]
    refine aluBlockPure_sound (block := ptrBlk) hro0 (by decide) ?_
    rw [show blockBytes ptrBlk = 14 by decide]
    refine pure_step_jal (sz := 4) (tgt := 0x0460) (rd := .x1) (imm := -2400)
      (by decide) hro0 (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    have hn1 : 1 ≤ phaseBBatchT1 (b + 1) := by
      dsimp only [phaseBBatchT1]
      split <;> omega
    have hn8 : phaseBBatchT1 (b + 1) ≤ 8 := by
      dsimp only [phaseBBatchT1]
      split <;> omega
    have hstk0 : 0x0f10#32 - 16#32 = 0x0f00#32 := by decide
    have hAfterFg : ∀ (d1 : MachineData 32) (tr1 : LeakTrace 32)
        (stk4' f0Ws' f1Ws' gWs' : List (BitVec 32)),
        stk4'.length = 4 → f0Ws'.length = 9 → f1Ws'.length = 9 → gWs'.length = 9 →
        d1.regs.get .x2 = 0x0f10#32 →
        d1.regs.get .x8 = BitVec.ofInt 32 s30.mat.u →
        d1.regs.get .x9 = BitVec.ofInt 32 s30.mat.v →
        evalSigned32 ((if (b + 1) % 2 = 0 then f0Ws' else f1Ws').take (phaseBBatchT1 (b + 2) + 1)) =
          f_n →
        evalSigned32 (gWs'.take (phaseBBatchT1 (b + 2) + 1)) = g_n →
        (d1.dmem =⋆ phaseAFrame stk4' f0Ws' f1Ws' gWs' d0Ws d1Ws eWs metaWs pad1 ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
        tr1 = tr0 ++ [.fetch 0x0dac#32 2, .load 0x0fe8#32 .W32,
          .fetch 0x0dae#32 2, .load 0x0fec#32 .W32,
          .fetch 0x0db0#32 2, .load 0x0fe0#32 .W32,
          .fetch 0x0db2#32 4, .fetch 0x0db6#32 4, .fetch 0x0dba#32 4, .fetch 0x0dbe#32 2,
          .fetch 0x0dc0#32 4, .jump] ++
          sgUpdateFgPairLeak 0x0f10#32 (if b % 2 = 0 then 0x0f34#32 else 0x0f10#32)
            (if b % 2 = 0 then 0x0f10#32 else 0x0f34#32) 0x0f58#32 (phaseBBatchT1
              (b + 1)) 0x0dc4#32 →
        Eventually byteStepCTPure Qfg ⟨⟨d1, Int64.ofNat 0x0dc4⟩, tr1⟩ := by
      intro d1 tr1 stk4' f0Ws' f1Ws' gWs' hstk' hf0' hf1' hg' hsp1 hu1 hv1 hfN hgN hdm1 htr1
      have hro1 : RodataInv d1.dmem :=
        ⟨phaseAFrame stk4' f0Ws' f1Ws' gWs' d0Ws d1Ws eWs metaWs pad1 ⋆ R,
          fperm% [phaseAFrame] hdm1⟩
      refine phaseA_lw_meta (rd := .x15) (rs1 := .x2) (imm := 228) (i := 6)
        (by decide) (by decide) (by decide) (by
          rw [hsp1]
          decide) hmetaL (by omega) hdm1 ?_
      refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x15 .x15 (.int64 1)⟩)]) hro1 (by decide) ?_
      rw [show blockBytes [(2, ⟨.ADDI .x15 .x15 (.int64 1)⟩)] = 2 by decide]
      have hbInc : (evalAluBlock (0x0dc4 + 2) [(2, ⟨.ADDI .x15 .x15 (.int64 1)⟩)]
          (d1.regs.set .x15 (metaWs[6]'(by omega)))).get .x15 = BitVec.ofNat 32 (b + 1) := by
        rf_norm [hmeta6]
        wnf_omega
      refine phaseA_sw_meta (rs2 := .x15) (rs1 := .x2) (imm := 228) (i := 6)
        (by decide) (by decide) (by decide) (by
          rf_norm [hsp1]
          decide) hmetaL (by omega) hdm1
        fun dm2 hdm2 => ?_
      rw [hbInc] at hdm2
      let meta2 := metaWs.set 6 (BitVec.ofNat 32 (b + 1))
      have hro2 : RodataInv dm2 :=
        ⟨phaseAFrame stk4' f0Ws' f1Ws' gWs' d0Ws d1Ws eWs meta2 pad1 ⋆ R, fperm% [phaseAFrame] hdm2⟩
      refine phaseA_lw_meta (rd := .x13) (rs1 := .x2) (imm := 212) (i := 2)
        (by decide) (by decide) (by decide) (by
          rf_norm [hsp1]
          decide) (by simp [hmetaL])
        (by omega) hdm2 ?_
      let dPtrBlkA : List (Nat × Instr) := [
        (2, ⟨.ADDI .x11 .x2 (.int64 108)⟩),
        (2, ⟨.ADD .x11 .x11 .x13⟩),
        (4, ⟨.XORI .x14 .x13 (.int64 32)⟩),
        (2, ⟨.ADDI .x10 .x2 (.int64 108)⟩)
      ]
      let dPtrBlkB : List (Nat × Instr) := [
        (2, ⟨.ADD .x10 .x10 .x14⟩),
        (2, ⟨.ADDI .x12 .x2 (.int64 172)⟩),
        (2, ⟨.ADDI .x14 .x0 (.int64 1)⟩)
      ]
      refine aluBlockPure_sound (block := dPtrBlkA) hro2 (by decide) ?_
      rw [show blockBytes dPtrBlkA = 10 by decide]
      refine aluBlockPure_sound (block := dPtrBlkB) hro2 (by decide) ?_
      rw [show blockBytes dPtrBlkB = 6 by decide]
      have hdOff2 : (metaWs.set 6 (BitVec.ofNat 32 (b + 1)))[2]'(by simp [hmetaL]) =
          if b % 2 = 0 then 0#32 else 32#32 := by
        rw [List.getElem_set_ne (by decide)]
        exact hmeta2
      refine .done _ ⟨rfl,
        by rf_norm [dPtrBlkB, dPtrBlkA, hsp1],
        by rf_norm [dPtrBlkB, dPtrBlkA, hu1],
        by rf_norm [dPtrBlkB, dPtrBlkA, hv1],
        by
          rf_norm [dPtrBlkB, dPtrBlkA, hsp1, hdOff2]
          split <;> decide,
        by
          rf_norm [dPtrBlkB, dPtrBlkA, hsp1, hdOff2]
          split <;> decide,
        by
          rf_norm [dPtrBlkB, dPtrBlkA, hsp1]
          decide,
        by
          rf_norm [dPtrBlkB, dPtrBlkA]
          decide,
        by
          rf_norm [dPtrBlkB, dPtrBlkA, hmeta6]
          wnf_omega,
        ⟨stk4', f0Ws', f1Ws', gWs', hstk', hf0', hf1', hg', hfN, hgN, hdm2⟩, ?_⟩
      rw [htr1, htr0]
      dsimp only [phaseAFgLeak, dPtrBlkA, dPtrBlkB, aluBlockLeak]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl
    have hTrunc : ∀ (ws : List (BitVec 32)) (val : Int),
        ws.length = 9 →
        evalSigned32 (ws.take (phaseBBatchT1 (b + 1) + 1)) = val →
        val.natAbs < 2 ^ (32 * (phaseBBatchT1 (b + 2) + 1) - 1) →
        evalSigned32 (ws.take (phaseBBatchT1 (b + 2) + 1)) = val := fun ws val hlen hev hfit => by
      have hle : phaseBBatchT1 (b + 2) + 1 ≤ phaseBBatchT1 (b + 1) + 1 := by
        dsimp only [phaseBBatchT1]
        split <;> split <;> omega
      have hle9 : phaseBBatchT1 (b + 1) + 1 ≤ ws.length := by
        rw [hlen]
        dsimp only [phaseBBatchT1]
        split <;> omega
      rw [← hev] at hfit ⊢
      exact evalSigned32_truncate (by omega) hle hle9 hfit
    let fCurWs := if b % 2 = 0 then f0Ws else f1Ws
    let fOutWs := if b % 2 = 0 then f1Ws else f0Ws
    let fCurPtr : BitVec 32 := if b % 2 = 0 then 0x0f10#32 else 0x0f34#32
    let fOutPtr : BitVec 32 := if b % 2 = 0 then 0x0f34#32 else 0x0f10#32
    have hfCurL : fCurWs.length = 9 := by
      dsimp only [fCurWs]
      split <;> assumption
    have hfOutL : fOutWs.length = 9 := by
      dsimp only [fOutWs]
      split <;> assumption
    have hmemFg : d0.dmem =⋆ wordsAt (0x0f10#32 - 16#32) stk4 ⋆ wordsAt fOutPtr fOutWs ⋆
        wordsAt fCurPtr fCurWs ⋆ wordsAt 0x0f58#32 gWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆
        (wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆
          wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R) := by
      rw [hstk0]
      by_cases he : b % 2 = 0 <;> (
        simp only [fCurPtr, fOutPtr, fCurWs, fOutWs, he, ↓reduceIte]
        exact fperm% [phaseAFrame] hmem0)
    refine eventually_bind (sg_update_fg_pair_spec (sp0 := 0x0f10#32) (outPtr := fOutPtr)
      (fPtr := fCurPtr) (gPtr := 0x0f58#32) (retPc := 0x0dc4#32)
      (u := BitVec.ofInt 32 s30.mat.u) (v := BitVec.ofInt 32 s30.mat.v)
      (q := BitVec.ofInt 32 s30.mat.q) (r := BitVec.ofInt 32 s30.mat.r)
      (n := phaseBBatchT1 (b + 1)) (outWs := fOutWs) (fWs := fCurWs) (gWs := gWs) (stk4 := stk4)
      (R := wordsAt 0x0f7c#32 d0Ws ⋆ wordsAt 0x0f9c#32 d1Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆
        wordsAt 0x0fdc#32 metaWs ⋆ wordsAt 0x0ffc#32 pad1 ⋆ R)
      hn1 hn8 hstkL (by decide) (by
        dsimp only [fOutPtr]
        split <;> decide)
      (by
        dsimp only [fCurPtr]
        split <;> decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rf_norm [ptrBlk, hsp0]) (by rf_norm)
      (by
        rf_norm [ptrBlk, fOutPtr, hsp0, hmeta1]
        split <;> decide)
      (by
        rf_norm [ptrBlk, fCurPtr, hsp0, hmeta1]
        split <;> decide)
      (by
        rf_norm [ptrBlk, hsp0]
        decide)
      (by rf_norm [ptrBlk, h80]) (by rf_norm [ptrBlk, h90])
      (by rf_norm [ptrBlk, hmeta3]) (by rf_norm [ptrBlk, hmeta4])
      (by rf_norm [ptrBlk, h60])
      (by
        rw [huInt, hvInt]
        exact hl1.1) (by
          rw [hqInt, hrInt]
          exact hl1.2)
      (by
        rw [huInt, hvInt, hfEv, hgEv]
        exact hbr.2.1)
      (by
        rw [hqInt, hrInt, hfEv, hgEv]
        exact hbr.2.2.1)
      (by
        rw [huInt, hvInt, hfEv, hgEv, hbr.2.2.2.1]
        exact (hbd.2.1 (by omega)).1)
      (by
        rw [hqInt, hrInt, hfEv, hgEv, hbr.2.2.2.2.1]
        exact (hbd.2.1 (by omega)).2)
      hmemFg) fun st1 hst1 => ?_
    rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
    rcases hst1 with ⟨hpc1, hsp1, _, hu1, hv1, ⟨fOut', gWs', stk4', hfOut', hg', hstk', hEvF, hEvG,
      hdm1⟩, hlk1⟩
    dsimp only at hpc1 hsp1 hu1 hv1 hfOut' hg' hstk' hEvF hEvG hdm1 hlk1
    have hpc1Eq : pc1 = Int64.ofNat 0x0dc4 :=
      hpc1.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
    subst hpc1Eq
    rw [huInt, hvInt, hfEv, hgEv, hbr.2.2.2.1] at hEvF
    rw [hqInt, hrInt, hfEv, hgEv, hbr.2.2.2.2.1] at hEvG
    rw [hstk0] at hdm1
    by_cases he : b % 2 = 0
    · have hne1 : (b + 1) % 2 ≠ 0 := by omega
      simp only [fCurPtr, fOutPtr, fCurWs, fOutWs, he, ↓reduceIte] at hfOut' hdm1 hlk1
      exact hAfterFg d1 tr1 stk4' f0Ws fOut' gWs' hstk' hf0L (hfOut'.trans hf1L) (hg'.trans hgL)
        hsp1 hu1 hv1 (by
          simp only [hne1, ↓reduceIte]
          exact hTrunc fOut' f_n (hfOut'.trans hf1L)
            hEvF (hbd.2.2 (by omega)).1)
        (hTrunc gWs' g_n (hg'.trans hgL) hEvG (hbd.2.2 (by omega)).2)
        (fperm% [phaseAFrame] hdm1)
        (by
          rw [hlk1]
          dsimp only [ptrBlk, aluBlockLeak]
          simp only [he, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
          rfl)
    · have he1 : (b + 1) % 2 = 0 := by omega
      simp only [fCurPtr, fOutPtr, fCurWs, fOutWs, he, ↓reduceIte] at hfOut' hdm1 hlk1
      exact hAfterFg d1 tr1 stk4' fOut' f1Ws gWs' hstk' (hfOut'.trans hf0L) hf1L (hg'.trans hgL)
        hsp1 hu1 hv1 (by
          simp only [he1, ↓reduceIte]
          exact hTrunc fOut' f_n (hfOut'.trans hf0L)
            hEvF (hbd.2.2 (by omega)).1)
        (hTrunc gWs' g_n (hg'.trans hgL) hEvG (hbd.2.2 (by omega)).2)
        (fperm% [phaseAFrame] hdm1)
        (by
          rw [hlk1]
          dsimp only [ptrBlk, aluBlockLeak]
          simp only [he, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
          rfl)
  by_cases hlt8 : (19 - b) / 2 + 3 < 8
  · have hslt : ((BitVec.ofNat 32 (19 - b) >>> 1) + 3#32).slt 8#32 = true := by
      rw [ht1c.1]
      simp [hlt8]
    refine pure_step_branch (sz := 4) (op := .BLT .x6 .x14 (.int64 6))
      (taken := true) (tgt := 0x0dac) (by decide) hro (by decide) (by decide)
      ⟨.x6, .x14, Or.inr (Or.inr (Or.inl ⟨rfl, by rw [h6raw, h14_8, hslt]⟩))⟩
      (fun _ => ⟨by decide, by decide, by decide⟩) ?_
    exact hjoin _ _ rfl (by rf_norm [t1Blk, hsp])
      (by
        rw [h6raw, ht1Def, ← ht1c.2]
        simp only [hslt, ↓reduceIte])
      (by rf_norm [t1Blk, h8]) (by rf_norm [t1Blk, h9])
      (by simp [hlt8, t1Blk, aluBlockLeak, List.append_assoc])
  · have hslt : ((BitVec.ofNat 32 (19 - b) >>> 1) + 3#32).slt 8#32 = false := by
      rw [ht1c.1]
      simp [hlt8]
    refine pure_step_branch (sz := 4) (op := .BLT .x6 .x14 (.int64 6))
      (taken := false) (tgt := 0x0dac) (by decide) hro (by decide) (by decide)
      ⟨.x6, .x14, Or.inr (Or.inr (Or.inl ⟨rfl, by rw [h6raw, h14_8, hslt]⟩))⟩
      (fun h => absurd h (by decide)) ?_
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)]) hro (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)] = 2 by decide]
    exact hjoin _ _ rfl (by rf_norm [t1Blk, hsp])
      (by
        rf_norm [ht1Def, ← ht1c.2]
        simp only [hslt, Bool.false_eq_true, ↓reduceIte]
        decide)
      (by rf_norm [t1Blk, h8]) (by rf_norm [t1Blk, h9])
      (by simp [hlt8, t1Blk, aluBlockLeak, List.append_assoc])

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
