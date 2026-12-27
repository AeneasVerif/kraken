/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.DataflowMath

/-!
# 3-Core SafeGCD & Phase 5 End-to-End Mathematical Correctness
  (`Ed25519_3Bio.SafeGcdDataflow`)

Completes the full mathematical soundness chain from `DataflowMath.ed3Comb_correct` through
20-round 590-step SWAR SafeGCD and Phase 5 affine encoding:
1. `ed3SafeGcd_correct`: for any 8-word `zFin` with `limbs32Val zFin % p25519 ≠ 0`, the 20-round
   lockstep `ed3SgRun` matches `mDivstep2N` / `divstep2Iter`, proves `sgLimb0` agrees with
   `sgUpdateFg` limb 0 at every round (so `(c2SgLoopRun ...).2 = sgMats`), and proves
   `(limbs32Val zInv * limbs32Val zFin) % p25519 = 1`.
2. `ed3Run_outWords_eq_spec`: for EVERY 8-word scalar `rs`, `(ed3Run rs).outWs =
   edScalarmultBaseSpecWords rs` unconditionally!
3. `ed3_core0_exec`, `ed3_core1_exec`, `ed3_core2_exec`: direct `CoreIoExec` instantiations for
   all 3 cores on `ed3CoreTrace rs c`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val inv2_590 inv2_590_exact divstep2Iter safeGcdSteps590)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio (iabs)

/-! ## 1. SafeGCD Arithmetic & Bitvector Helpers -/

private theorem mDivstep2N_m_bound (k : Nat) (s : DivstepState) :
    let s' := mDivstep2N k s
    s'.m.natAbs ≤ s.m.natAbs + k := by
  induction k generalizing s with
  | zero => simp [mDivstep2N]
  | succ k ih =>
    have h1 : (mDivstep2Step s).m.natAbs ≤ s.m.natAbs + 1 := by
      unfold mDivstep2Step
      split
      · dsimp only; omega
      · split <;> (dsimp only; omega)
    have h2 := ih (mDivstep2Step s)
    simp only [mDivstep2N] at h2 ⊢
    omega

private theorem mDivstep2N_eq_divstep2Iter (k : Nat) (g0 : Int) :
    let s := mDivstep2N k ⟨-1, (p25519 : Int), g0, SwarMat.id⟩
    let (_, fk, gk, _) := divstep2Iter k 1 (p25519 : Int) g0
    s.f = fk ∧ s.g = gk := by
  have h1 := mDivstep2N_equiv_byDivstep2N k ⟨-1, (p25519 : Int), g0, SwarMat.id⟩
  have h2 := byDivstep2N_eq_divstep2Iter k 1 (p25519 : Int) g0
  have hInit : (⟨-1, (p25519 : Int), g0, SwarMat.id⟩ : DivstepState).toBY =
      ⟨1, (p25519 : Int), g0, SwarMat.id⟩ := by
    simp [DivstepState.toBY]
  rw [hInit] at h1
  rcases hit : divstep2Iter k 1 (p25519 : Int) g0 with ⟨dk, fk, gk, mat⟩
  rw [hit] at h2
  dsimp only at h2 ⊢
  rw [← h2.2.1, ← h2.2.2.1, h1]
  exact ⟨rfl, rfl⟩

private theorem limbsSigned_mod_two_pow_32 :
    ∀ {xs : List (BitVec 32)}, xs ≠ [] →
      limbsSigned xs % (2 ^ 32 : Int) = ((xs.getD 0 0#32).toNat : Int)
  | [], h => absurd rfl h
  | [x], _ => by
    simp only [limbsSigned, List.getD_cons_zero, BitVec.toInt]
    have hx := x.isLt
    split <;> omega
  | x :: y :: rest, _ => by
    simp only [limbsSigned, List.getD_cons_zero]
    have hx := x.isLt
    rw [Int.add_mul_emod_self_left]
    omega

private theorem limbsSigned_c1Phase4FInit :
    limbsSigned c1Phase4FInitWords = (p25519 : Int) := by
  decide +kernel

private theorem limbsSigned_zf_append_zero (zf : List (BitVec 32)) (hlen : zf.length = 8) :
    limbsSigned (zf ++ [0#32]) = (limbs32Val zf : Int) := by
  match zf, hlen with
  | [z0, z1, z2, z3, z4, z5, z6, z7], _ =>
    simp [limbsSigned, limbs32Val]

private theorem sgLimb0_eq_sgUpdateFg_head (u v : BitVec 32) (f g : List (BitVec 32))
    (hfl : f.length = 9) (hgl : g.length = 9)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hdvd : (2 ^ 30 : Int) ∣ u.toInt * limbsSigned f + v.toInt * limbsSigned g)
    (hlo : -(2 ^ (32 * (9 - 1) + 31) : Int) ≤
      (u.toInt * limbsSigned f + v.toInt * limbsSigned g) / (2 ^ 30 : Int))
    (hhi : (u.toInt * limbsSigned f + v.toInt * limbsSigned g) / (2 ^ 30 : Int) <
      (2 ^ (32 * (9 - 1) + 31) : Int)) :
    sgLimb0 u v (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32) =
      (sgUpdateFg u v f g).getD 0 0#32 := by
  have hf9 : ∃ f0 f1 fr, f = f0 :: f1 :: fr := by
    cases f with | nil => simp at hfl | cons f0 r1 =>
    cases r1 with | nil => simp at hfl | cons f1 fr => exact ⟨f0, f1, fr, rfl⟩
  have hg9 : ∃ g0 g1 gr, g = g0 :: g1 :: gr := by
    cases g with | nil => simp at hgl | cons g0 r1 =>
    cases r1 with | nil => simp at hgl | cons g1 gr => exact ⟨g0, g1, gr, rfl⟩
  rcases hf9 with ⟨f0, f1, fr, rfl⟩
  rcases hg9 with ⟨g0, g1, gr, rfl⟩
  have hf62 := limbsSigned_mod_two_pow_62 (xs := f0 :: f1 :: fr) (x0 := f0) (x1 := f1)
    (rest := fr) rfl
  have hg62 := limbsSigned_mod_two_pow_62 (xs := g0 :: g1 :: gr) (x0 := g0) (x1 := g1)
    (rest := gr) rfl
  have hL0 := sgLimb0_exact u v f0 f1 g0 g1 (limbsSigned (f0 :: f1 :: fr))
    (limbsSigned (g0 :: g1 :: gr)) hf62 hg62 hdvd
  have hFg := sgUpdateFg_exact u v (f0 :: f1 :: fr) (g0 :: g1 :: gr) (hfl.trans hgl.symm)
    (by omega) huv hdvd (by rw [hfl]; exact hlo) (by rw [hfl]; exact hhi)
  have hne : sgUpdateFg u v (f0 :: f1 :: fr) (g0 :: g1 :: gr) ≠ [] := by
    intro h; rw [h] at hFg; simp at hFg
  have hMod := limbsSigned_mod_two_pow_32 hne
  rw [hFg.2] at hMod
  have hEqInt : ((sgLimb0 u v f0 f1 g0 g1).toNat : Int) =
      (((sgUpdateFg u v (f0 :: f1 :: fr) (g0 :: g1 :: gr)).getD 0 0#32).toNat : Int) :=
    hL0.trans hMod
  exact BitVec.eq_of_toNat_eq (Int.ofNat.inj hEqInt)

private theorem limbsSigned_last_msb_of_val {xs : List (BitVec 32)} (hlen : xs.length = 3) :
    (limbsSigned xs = 0 → (xs.getLastD 0#32).toNat < 2 ^ 31) ∧
    (limbsSigned xs = -1 → 2 ^ 31 ≤ (xs.getLastD 0#32).toNat) := by
  match xs, hlen with
  | [a, b, c], _ =>
    change (limbsSigned [a, b, c] = 0 → c.toNat < 2 ^ 31) ∧
      (limbsSigned [a, b, c] = -1 → 2 ^ 31 ≤ c.toNat)
    simp only [limbsSigned, BitVec.toInt]
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    constructor <;> (intro h; split at h <;> omega)

private theorem ed3SgRun_last_step (zf : List (BitVec 32))
    (_hzfL : zf.length = 8) (hzfLt : limbs32Val zf < 2 ^ 255) (hzfNz : limbs32Val zf % p25519 ≠ 0)
    (d e f g : List (BitVec 32))
    (hdL : d.length = 8) (heL : e.length = 8) (hfL : f.length = 9) (hgL : g.length = 9)
    (hdB : sgDeBound (limbs32Val d)) (heB : sgDeBound (limbs32Val e))
    (n570 : Nat) (hn570Eq : n570 = 570)
    (s : DivstepState)
    (hsDef : mDivstep2N n570 ⟨-1, (p25519 : Int), (limbs32Val zf : Int), SwarMat.id⟩ = s)
    (hfS : limbsSigned f = s.f) (hgS : limbsSigned g = s.g)
    (hdM : ((limbs32Val d : Int) * (limbs32Val zf : Int)) % (p25519 : Int) =
      ((inv2_590 : Int) * (2 ^ n570 : Int) * s.f) % (p25519 : Int))
    (heM : ((limbs32Val e : Int) * (limbs32Val zf : Int)) % (p25519 : Int) =
      ((inv2_590 : Int) * (2 ^ n570 : Int) * s.g) % (p25519 : Int)) :
    let r := ed3SgRun 1 (BitVec.ofInt 32 s.m) d e f g
    r.2.2.1.length = 8 ∧
    (c2SgLoopRun (BitVec.ofInt 32 s.m) (f.getD 0 0#32) (g.getD 0 0#32) r.2.1).2 = r.1 ∧
    let zInv := c0CnegWords r.2.2.2 (feFreeze8 r.2.2.1)
    zInv.length = 8 ∧
    (limbs32Val zInv * limbs32Val zf) % p25519 = 1 := by
  rcases divstep2_590_lt_pow255 hzfLt hzfNz with ⟨hConv1, hConv2⟩
  generalize hN590Top : safeGcdSteps590 = N590Top at hConv2
  dsimp only [ed3SgRun]
  have hmBd : -(2 ^ 29 : Int) ≤ s.m ∧ s.m ≤ (2 ^ 29 : Int) := by
    have hM := mDivstep2N_m_bound n570 ⟨-1, (p25519 : Int), (limbs32Val zf : Int), SwarMat.id⟩
    rw [hsDef] at hM; dsimp only at hM; omega
  have hf0m : ((f.getD 0 0#32).toNat : Int) % (2 ^ (10 * 2) : Int) =
      s.f % (2 ^ (10 * 2) : Int) := by
    have h32 := limbsSigned_mod_two_pow_32 (xs := f) (by intro h; rw [h] at hfL; simp at hfL)
    rw [hfS] at h32
    have hdvd : (2 ^ (10 * 2) : Int) ∣ (2 ^ 32 : Int) :=
      Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by decide))
    rw [← h32, Int.emod_emod_of_dvd _ hdvd]
  have hg0m : ((g.getD 0 0#32).toNat : Int) % (2 ^ (10 * 2) : Int) =
      s.g % (2 ^ (10 * 2) : Int) := by
    have h32 := limbsSigned_mod_two_pow_32 (xs := g) (by intro h; rw [h] at hgL; simp at hgL)
    rw [hgS] at h32
    have hdvd : (2 ^ (10 * 2) : Int) ∣ (2 ^ 32 : Int) :=
      Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by decide))
    rw [← h32, Int.emod_emod_of_dvd _ hdvd]
  have hSound := divstepsN_bv32_sound 2 (by decide) (by decide) s.m s.f s.g hmBd.1 hmBd.2
    (f.getD 0 0#32) (g.getD 0 0#32) hf0m hg0m
  rcases hDv : divstepsN_bv32 2 (BitVec.ofInt 32 s.m) (f.getD 0 0#32) (g.getD 0 0#32) with
    ⟨m', u, v, q, r⟩
  rw [hDv] at hSound
  dsimp only at hSound
  generalize hn20 : 10 * 2 = n20 at hSound
  have hn20Eq : n20 = 20 := by rw [← hn20]
  generalize hs20Def : mDivstep2N n20 ⟨s.m, s.f, s.g, SwarMat.id⟩ = s20 at hSound
  obtain ⟨_, _, _, _, _, huI, hvI, _, _, hl1, _⟩ := hSound
  have huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30 := by
    have hL : u.toInt.natAbs + v.toInt.natAbs = s20.mat.l1Row1 := by
      unfold SwarMat.l1Row1; rw [huI, hvI]
    have : (2 ^ n20 : Nat) ≤ 2 ^ 30 := by rw [hn20Eq]; decide
    omega
  have hDe := sgUpdateDeBv_exact u v d e hdL heL hdB heB huv
  have hFodd : s.f % 2 ≠ 0 := by
    rw [← hsDef]
    exact (mDivstep2N_matrix_invariant n570 (-1) (p25519 : Int) (limbs32Val zf : Int) (by decide)).1
  have hMat := mDivstep2N_matrix_invariant n20 s.m s.f s.g hFodd
  rw [hs20Def] at hMat
  have hN590Eq : n570 + n20 = N590Top := by rw [hn570Eq, hn20Eq, ← hN590Top]; rfl
  have hf590Step : s20.f =
      (mDivstep2N N590Top ⟨-1, (p25519 : Int), (limbs32Val zf : Int), SwarMat.id⟩).f := by
    have hC := mDivstep2N_compose n570 n20 (-1) (p25519 : Int) (limbs32Val zf : Int)
    dsimp only at hC
    rw [hsDef, hs20Def, hN590Eq] at hC
    exact (congrArg DivstepState.f hC).symm
  have hf590Eq : s20.f =
      (divstep2Iter N590Top 1 (p25519 : Int) (limbs32Val zf : Int)).2.1 := by
    have hEq := mDivstep2N_eq_divstep2Iter N590Top (limbs32Val zf : Int)
    rcases hIt : divstep2Iter N590Top 1 (p25519 : Int) (limbs32Val zf : Int) with ⟨d5, f5, g5, m5⟩
    rw [hIt] at hEq; rw [hf590Step]; exact hEq.1
  have hf590Val : s20.f = 1 ∨ s20.f = -1 := by
    have h2 := hConv2
    rcases hIt : divstep2Iter N590Top 1 (p25519 : Int) (limbs32Val zf : Int) with ⟨d5, f5, g5, m5⟩
    rw [hIt] at h2 hf590Eq; rw [hf590Eq]; exact h2.1
  have hBd19 : iabs s.f < 2 ^ (32 * 3 - 1) ∧ iabs s.g < 2 ^ (32 * 3 - 1) := by
    obtain ⟨j, hj⟩ : ∃ j, j = 19 := ⟨19, rfl⟩
    have h1 := hConv1 j (by omega)
    have hEq := mDivstep2N_eq_divstep2Iter n570 (limbs32Val zf : Int)
    rw [hsDef] at hEq
    have hn570_j : 30 * j = n570 := by omega
    rw [hn570_j] at h1
    rcases hIt : divstep2Iter n570 1 (p25519 : Int) (limbs32Val zf : Int) with ⟨d19, f19, g19, m19⟩
    rw [hIt] at h1 hEq; dsimp only at h1 hEq; rw [hEq.1, hEq.2]
    have ht1 : min ((19 - j) / 2 + 2) 8 = 2 := by rw [hj]; decide
    rw [ht1] at h1
    exact h1
  have hfTake3 : limbsSigned (f.take 3) = s.f :=
    (limbsSigned_take_of_bounds (xs := f) (m := 3) (by decide) (by omega)
      (by rw [hfS]; unfold iabs at hBd19; omega)
      (by rw [hfS]; unfold iabs at hBd19; omega)).trans hfS
  have hgTake3 : limbsSigned (g.take 3) = s.g :=
    (limbsSigned_take_of_bounds (xs := g) (m := 3) (by decide) (by omega)
      (by rw [hgS]; unfold iabs at hBd19; omega)
      (by rw [hgS]; unfold iabs at hBd19; omega)).trans hgS
  have hComb20 : u.toInt * limbsSigned (f.take 3) + v.toInt * limbsSigned (g.take 3) =
      (2 ^ 20 : Int) * s20.f := by
    rw [hfTake3, hgTake3, huI, hvI, ← hn20Eq]; exact hMat.2.1.symm
  have hEdiv : (u.toInt * limbsSigned (f.take 3) + v.toInt * limbsSigned (g.take 3)) /
      (2 ^ 30 : Int) = if s20.f = 1 then 0 else -1 := by
    rw [hComb20]
    rcases hf590Val with h1 | hm1
    · rw [h1]; decide
    · rw [hm1]; decide
  have hFg3 := sgUpdateFg_ediv u v (f.take 3) (g.take 3) (by simp [hfL, hgL]) (by simp [hfL]) huv
    (by rw [hEdiv, show (f.take 3).length = 3 by simp [hfL]]; split <;> decide)
    (by rw [hEdiv, show (f.take 3).length = 3 by simp [hfL]]; split <;> decide)
  rw [hEdiv] at hFg3
  have hFg3Len : (sgUpdateFg u v (f.take 3) (g.take 3)).length = 3 := by rw [hFg3.1]; simp [hfL]
  have hSignBits := limbsSigned_last_msb_of_val hFg3Len
  have hD20Mod : ((limbs32Val (sgUpdateDeBv u v d e) : Int) * (limbs32Val zf : Int)) %
      (p25519 : Int) = s20.f % (p25519 : Int) := by
    have hStep : ((limbs32Val (sgUpdateDeBv u v d e) : Int) * (limbs32Val zf : Int)) %
        (p25519 : Int) =
        ((u.toInt * ((limbs32Val d : Int) * (limbs32Val zf : Int)) +
          v.toInt * ((limbs32Val e : Int) * (limbs32Val zf : Int)))) % (p25519 : Int) := by
      rw [Int.mul_emod, hDe.2.2.2, ← Int.mul_emod]; congr 1; grind
    rw [hStep, Int.add_emod, Int.mul_emod u.toInt, hdM, ← Int.mul_emod,
      Int.mul_emod v.toInt, heM, ← Int.mul_emod, ← Int.add_emod]
    have hFac : u.toInt * ((inv2_590 : Int) * (2 ^ n570 : Int) * s.f) +
        v.toInt * ((inv2_590 : Int) * (2 ^ n570 : Int) * s.g) =
        ((inv2_590 : Int) * (2 ^ n570 : Int)) * (u.toInt * s.f + v.toInt * s.g) := by grind
    rw [hFac, huI, hvI, ← hMat.2.1, hn20Eq]
    have hPow : ((inv2_590 : Int) * (2 ^ n570 : Int)) * ((2 ^ 20 : Int) * s20.f) =
        (((inv2_590 * 2 ^ 590 : Nat) : Int)) * s20.f := by
      have h590 : (2 ^ n570 : Int) * (2 ^ 20 : Int) = (2 ^ 590 : Int) := by
        rw [← Int.pow_add, hn570Eq]
      rw [Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl, ← h590]; grind
    rw [hPow, Int.mul_emod]
    have hInv590 : ((inv2_590 * 2 ^ 590 : Nat) : Int) % (p25519 : Int) = 1 := by
      rw [← Int.natCast_emod, Nat.mul_comm]
      have hEx : (2 ^ 590 * inv2_590) % p25519 = 1 := inv2_590_exact
      rw [hEx]; rfl
    rw [hInv590, Int.one_mul, Int.emod_emod]
  have hFrz := feFreeze8_exact hDe.1
  let fSignW := (sgUpdateFg u v (f.take 3) (g.take 3)).getLastD 0#32
  have hCneg := c0CnegWords_spec fSignW
    (feFreeze8 (sgUpdateDeBv u v d e)) hFrz.1
    (by rw [hFrz.2]; exact Nat.mod_lt _ (by decide))
  refine ⟨hDe.1, by dsimp only [c2SgLoopRun]; rw [hDv], hCneg.1, ?_⟩
  rcases hf590Val with hPos | hNeg
  · have hLt : fSignW.toNat < 2 ^ 31 :=
      hSignBits.1 (by rw [hFg3.2, hPos]; rfl)
    have hZmod : limbs32Val (c0CnegWords fSignW (feFreeze8 (sgUpdateDeBv u v d e))) % p25519 =
        limbs32Val (sgUpdateDeBv u v d e) % p25519 := by
      rw [hCneg.2, hFrz.2]; simp only [hLt, ↓reduceIte]
    rw [Nat.mul_mod, hZmod, ← Nat.mul_mod]
    rw [hPos] at hD20Mod
    have h1 : (((limbs32Val (sgUpdateDeBv u v d e) * limbs32Val zf) % p25519 : Nat) : Int) =
        ((1 : Nat) : Int) := by
      rw [Int.natCast_emod, Int.natCast_mul, hD20Mod]; rfl
    exact Int.ofNat.inj h1
  · have hGe : 2 ^ 31 ≤ fSignW.toNat :=
      hSignBits.2 (by rw [hFg3.2, hNeg]; rfl)
    have hZmod : limbs32Val (c0CnegWords fSignW (feFreeze8 (sgUpdateDeBv u v d e))) % p25519 =
        (p25519 - limbs32Val (feFreeze8 (sgUpdateDeBv u v d e))) % p25519 := by
      rw [hCneg.2]
      split
      · omega
      · rfl
    have hFlt : limbs32Val (feFreeze8 (sgUpdateDeBv u v d e)) < p25519 := by
      rw [hFrz.2]; exact Nat.mod_lt _ (by decide)
    have hZint : (limbs32Val (c0CnegWords fSignW (feFreeze8 (sgUpdateDeBv u v d e))) : Int) %
        (p25519 : Int) =
        (-(limbs32Val (sgUpdateDeBv u v d e) : Int)) % (p25519 : Int) := by
      rw [← Int.natCast_emod, hZmod, hFrz.2]
      let dv := limbs32Val (sgUpdateDeBv u v d e)
      have hdmI : (p25519 : Int) * ((dv / p25519 : Nat) : Int) + ((dv % p25519 : Nat) : Int) =
          (dv : Int) := by
        have := Nat.div_add_mod dv p25519
        exact_mod_cast this
      have hlt := Nat.mod_lt dv (by decide : 0 < p25519)
      by_cases hz0 : dv % p25519 = 0
      · have hL : ((p25519 - dv % p25519) % p25519 : Nat) = 0 := by rw [hz0]; simp
        have hR : -(dv : Int) = (p25519 : Int) * (-((dv / p25519 : Nat) : Int)) + 0 := by
          rw [hz0] at hdmI; grind
        rw [hL, hR, Int.mul_add_emod_self_left]; rfl
      · have hL : ((p25519 - dv % p25519) % p25519 : Nat) = p25519 - dv % p25519 :=
          Nat.mod_eq_of_lt (by omega)
        have hSubI : ((p25519 - dv % p25519 : Nat) : Int) =
            (p25519 : Int) - ((dv % p25519 : Nat) : Int) := by omega
        have hR : -(dv : Int) = (p25519 : Int) * (-((dv / p25519 : Nat) : Int) - 1) +
            ((p25519 - dv % p25519 : Nat) : Int) := by rw [hSubI]; grind
        rw [hL, hR, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hNeg] at hD20Mod
    have hProd : ((limbs32Val (c0CnegWords fSignW (feFreeze8 (sgUpdateDeBv u v d e))) *
        limbs32Val zf : Nat) : Int) % (p25519 : Int) = 1 := by
      rw [Int.natCast_mul, Int.mul_emod, hZint, ← Int.mul_emod, Int.neg_mul]
      let xy : Int := (limbs32Val (sgUpdateDeBv u v d e) : Int) * (limbs32Val zf : Int)
      have hdm : (p25519 : Int) * (xy / (p25519 : Int)) + xy % (p25519 : Int) = xy :=
        Int.mul_ediv_add_emod xy (p25519 : Int)
      have hm1 : (-1 : Int) % (p25519 : Int) = (p25519 : Int) - 1 := by decide
      have hxy : xy % (p25519 : Int) = (p25519 : Int) - 1 := hD20Mod.trans hm1
      have hNegEq : -xy = (p25519 : Int) * (-(xy / (p25519 : Int)) - 1) + 1 := by
        rw [hxy] at hdm; grind
      change (-xy) % (p25519 : Int) = 1
      rw [hNegEq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by decide) (by decide)]
    rw [← Int.natCast_emod] at hProd
    exact Int.ofNat.inj hProd

private theorem ed3SgRun_inv (zf : List (BitVec 32))
    (hzfL : zf.length = 8) (hzfLt : limbs32Val zf < 2 ^ 255) (hzfNz : limbs32Val zf % p25519 ≠ 0) :
    ∀ (k : Nat) (_hk : k ≤ 19),
      let rem := 20 - k
      let s := mDivstep2N (30 * k) ⟨-1, (p25519 : Int), (limbs32Val zf : Int), SwarMat.id⟩
      ∀ (d e f g : List (BitVec 32)),
        d.length = 8 → e.length = 8 → f.length = 9 → g.length = 9 →
        sgDeBound (limbs32Val d) → sgDeBound (limbs32Val e) →
        limbsSigned f = s.f → limbsSigned g = s.g →
        ((limbs32Val d : Int) * (limbs32Val zf : Int)) % (p25519 : Int) =
          ((inv2_590 : Int) * (2 ^ (30 * k) : Int) * s.f) % (p25519 : Int) →
        ((limbs32Val e : Int) * (limbs32Val zf : Int)) % (p25519 : Int) =
          ((inv2_590 : Int) * (2 ^ (30 * k) : Int) * s.g) % (p25519 : Int) →
        let r := ed3SgRun rem (BitVec.ofInt 32 s.m) d e f g
        r.2.2.1.length = 8 ∧
        (c2SgLoopRun (BitVec.ofInt 32 s.m) (f.getD 0 0#32) (g.getD 0 0#32) r.2.1).2 = r.1 ∧
        let zInv := c0CnegWords r.2.2.2 (feFreeze8 r.2.2.1)
        zInv.length = 8 ∧
        (limbs32Val zInv * limbs32Val zf) % p25519 = 1 := by
  have hConv1 := (divstep2_590_lt_pow255 hzfLt hzfNz).1
  have hFodd : ∀ n : Nat,
      (mDivstep2N n ⟨-1, (p25519 : Int), (limbs32Val zf : Int), SwarMat.id⟩).f % 2 ≠ 0 := by
    intro n
    exact (mDivstep2N_matrix_invariant n (-1) (p25519 : Int) (limbs32Val zf : Int) (by decide)).1
  have hMain : ∀ (rem : Nat), 1 ≤ rem → rem ≤ 20 →
      let k := 20 - rem
      let s := mDivstep2N (30 * k) ⟨-1, (p25519 : Int), (limbs32Val zf : Int), SwarMat.id⟩
      ∀ (d e f g : List (BitVec 32)),
        d.length = 8 → e.length = 8 → f.length = 9 → g.length = 9 →
        sgDeBound (limbs32Val d) → sgDeBound (limbs32Val e) →
        limbsSigned f = s.f → limbsSigned g = s.g →
        ((limbs32Val d : Int) * (limbs32Val zf : Int)) % (p25519 : Int) =
          ((inv2_590 : Int) * (2 ^ (30 * k) : Int) * s.f) % (p25519 : Int) →
        ((limbs32Val e : Int) * (limbs32Val zf : Int)) % (p25519 : Int) =
          ((inv2_590 : Int) * (2 ^ (30 * k) : Int) * s.g) % (p25519 : Int) →
        let r := ed3SgRun rem (BitVec.ofInt 32 s.m) d e f g
        r.2.2.1.length = 8 ∧
        (c2SgLoopRun (BitVec.ofInt 32 s.m) (f.getD 0 0#32) (g.getD 0 0#32) r.2.1).2 = r.1 ∧
        let zInv := c0CnegWords r.2.2.2 (feFreeze8 r.2.2.1)
        zInv.length = 8 ∧
        (limbs32Val zInv * limbs32Val zf) % p25519 = 1 := by
    intro rem
    induction rem with
    | zero => intro h1; omega
    | succ rem' ih =>
      intro _ hle20
      dsimp only
      intro d e f g hdL heL hfL hgL hdB heB hfS hgS hdM heM
      cases rem' with
      | zero =>
        generalize hn570 : 30 * (20 - (0 + 1)) = n570 at hfS hgS hdM heM ⊢
        exact ed3SgRun_last_step zf hzfL hzfLt hzfNz d e f g hdL heL hfL hgL hdB heB
          n570 (by rw [← hn570]) _ rfl hfS hgS hdM heM
      | succ rem'' =>
        -- Continuing round: rem = rem'' + 2, k = 18 - rem'' < 19 (30 steps, nBlocks = 3)
        dsimp only [ed3SgRun]
        let k := 20 - (rem'' + 2)
        have hkLe : k ≤ 18 := by omega
        generalize hsDef :
          mDivstep2N (30 * k) ⟨-1, (p25519 : Int), (limbs32Val zf : Int), SwarMat.id⟩ = s
          at hfS hgS hdM heM ⊢
        have hmBd : -(2 ^ 29 : Int) ≤ s.m ∧ s.m ≤ (2 ^ 29 : Int) := by
          have hM := mDivstep2N_m_bound (30 * k)
            ⟨-1, (p25519 : Int), (limbs32Val zf : Int), SwarMat.id⟩
          rw [hsDef] at hM
          dsimp only at hM
          omega
        have hf0m : ((f.getD 0 0#32).toNat : Int) % (2 ^ (10 * 3) : Int) =
            s.f % (2 ^ (10 * 3) : Int) := by
          have h32 := limbsSigned_mod_two_pow_32 (xs := f) (by intro h; rw [h] at hfL; simp at hfL)
          rw [hfS] at h32
          have hdvd : (2 ^ (10 * 3) : Int) ∣ (2 ^ 32 : Int) :=
            Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by decide))
          rw [← h32, Int.emod_emod_of_dvd _ hdvd]
        have hg0m : ((g.getD 0 0#32).toNat : Int) % (2 ^ (10 * 3) : Int) =
            s.g % (2 ^ (10 * 3) : Int) := by
          have h32 := limbsSigned_mod_two_pow_32 (xs := g) (by intro h; rw [h] at hgL; simp at hgL)
          rw [hgS] at h32
          have hdvd : (2 ^ (10 * 3) : Int) ∣ (2 ^ 32 : Int) :=
            Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by decide))
          rw [← h32, Int.emod_emod_of_dvd _ hdvd]
        have hSound := divstepsN_bv32_sound 3 (by decide) (by decide) s.m s.f s.g hmBd.1 hmBd.2
          (f.getD 0 0#32) (g.getD 0 0#32) hf0m hg0m
        rcases hDv : divstepsN_bv32 3 (BitVec.ofInt 32 s.m) (f.getD 0 0#32) (g.getD 0 0#32) with
          ⟨m', u, v, q, r⟩
        rw [hDv] at hSound
        dsimp only at hSound
        generalize hn30 : 10 * 3 = n30 at hSound
        have hn30Eq : n30 = 30 := by rw [← hn30]
        generalize hs30Def : mDivstep2N n30 ⟨s.m, s.f, s.g, SwarMat.id⟩ = s30 at hSound
        obtain ⟨hm'Eq, _, _, _, _, huI, hvI, hqI, hrI, hl1, hl2⟩ := hSound
        have huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30 := by
          have hL : u.toInt.natAbs + v.toInt.natAbs = s30.mat.l1Row1 := by
            unfold SwarMat.l1Row1; rw [huI, hvI]
          rw [hn30Eq] at hl1; omega
        have hqr : q.toInt.natAbs + r.toInt.natAbs ≤ 2 ^ 30 := by
          have hL : q.toInt.natAbs + r.toInt.natAbs = s30.mat.l1Row2 := by
            unfold SwarMat.l1Row2; rw [hqI, hrI]
          rw [hn30Eq] at hl2; omega
        have hMat := mDivstep2N_matrix_invariant n30 s.m s.f s.g
          (by rw [← hsDef]; exact hFodd (30 * k))
        rw [hs30Def] at hMat
        have hNextK : 20 - (rem'' + 1) = k + 1 := by omega
        have hComp :
            let sNext := mDivstep2N (30 * (k + 1))
              ⟨-1, (p25519 : Int), (limbs32Val zf : Int), SwarMat.id⟩
            s30.m = sNext.m ∧ s30.f = sNext.f ∧ s30.g = sNext.g := by
          have hC := mDivstep2N_compose (30 * k) n30 (-1) (p25519 : Int) (limbs32Val zf : Int)
          dsimp only at hC
          rw [hsDef, hs30Def, show 30 * k + n30 = 30 * (k + 1) by omega] at hC
          exact ⟨(congrArg DivstepState.m hC).symm, (congrArg DivstepState.f hC).symm,
            (congrArg DivstepState.g hC).symm⟩
        have hBdNext : iabs s30.f < 2 ^ (32 * 8 + 31) ∧ iabs s30.g < 2 ^ (32 * 8 + 31) := by
          obtain ⟨j, hj⟩ : ∃ j, j = k + 1 := ⟨k + 1, rfl⟩
          have h1 := hConv1 j (by omega)
          have hEq := mDivstep2N_eq_divstep2Iter (30 * j) (limbs32Val zf : Int)
          rcases hIt : divstep2Iter (30 * j) 1 (p25519 : Int) (limbs32Val zf : Int) with
            ⟨dn, fn, gn, mn⟩
          rw [hIt] at h1 hEq
          dsimp only at h1 hEq
          rw [hComp.2.1, hComp.2.2, ← hj, hEq.1, hEq.2]
          have ht1le : min ((19 - j) / 2 + 2) 8 ≤ 8 := Nat.min_le_right _ _
          have hpow : (2 : Int) ^ (32 * (min ((19 - j) / 2 + 2) 8 + 1) - 1) ≤
              2 ^ (32 * 8 + 31) := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          exact ⟨Int.lt_of_lt_of_le h1.1 hpow, Int.lt_of_lt_of_le h1.2 hpow⟩
        have hDvdF : (2 ^ 30 : Int) ∣ u.toInt * limbsSigned f + v.toInt * limbsSigned g := by
          rw [hfS, hgS, huI, hvI, ← hn30Eq, ← hMat.2.1]; exact Int.dvd_mul_right ..
        have hDvdG : (2 ^ 30 : Int) ∣ q.toInt * limbsSigned f + r.toInt * limbsSigned g := by
          rw [hfS, hgS, hqI, hrI, ← hn30Eq, ← hMat.2.2]; exact Int.dvd_mul_right ..
        have hQuoF : (u.toInt * limbsSigned f + v.toInt * limbsSigned g) / (2 ^ 30 : Int) =
            s30.f := by
          rw [hfS, hgS, huI, hvI, ← hn30Eq, ← hMat.2.1, hn30Eq,
            Int.mul_ediv_cancel_left _ (by decide)]
        have hQuoG : (q.toInt * limbsSigned f + r.toInt * limbsSigned g) / (2 ^ 30 : Int) =
            s30.g := by
          rw [hfS, hgS, hqI, hrI, ← hn30Eq, ← hMat.2.2, hn30Eq,
            Int.mul_ediv_cancel_left _ (by decide)]
        have hF' := sgUpdateFg_exact u v f g (hfL.trans hgL.symm) (by omega) huv hDvdF
          (by rw [hfL, hQuoF]; unfold iabs at hBdNext; omega)
          (by rw [hfL, hQuoF]; unfold iabs at hBdNext; omega)
        have hG' := sgUpdateFg_exact q r f g (hfL.trans hgL.symm) (by omega) hqr hDvdG
          (by rw [hfL, hQuoG]; unfold iabs at hBdNext; omega)
          (by rw [hfL, hQuoG]; unfold iabs at hBdNext; omega)
        have hL0F := sgLimb0_eq_sgUpdateFg_head u v f g hfL hgL huv hDvdF
          (by rw [hQuoF]; unfold iabs at hBdNext; omega)
          (by rw [hQuoF]; unfold iabs at hBdNext; omega)
        have hL0G := sgLimb0_eq_sgUpdateFg_head q r f g hfL hgL hqr hDvdG
          (by rw [hQuoG]; unfold iabs at hBdNext; omega)
          (by rw [hQuoG]; unfold iabs at hBdNext; omega)
        have hD' := sgUpdateDeBv_exact u v d e hdL heL hdB heB huv
        have hE' := sgUpdateDeBv_exact q r d e hdL heL hdB heB hqr
        have hP : (2 ^ (30 * k) : Int) * (2 ^ 30 : Int) = (2 ^ (30 * (k + 1)) : Int) := by
          rw [← Int.pow_add, show 30 * k + 30 = 30 * (k + 1) by omega]
        have hD'Mod : ((limbs32Val (sgUpdateDeBv u v d e) : Int) * (limbs32Val zf : Int)) %
            (p25519 : Int) =
            ((inv2_590 : Int) * (2 ^ (30 * (k + 1)) : Int) * s30.f) % (p25519 : Int) := by
          have hStep : ((limbs32Val (sgUpdateDeBv u v d e) : Int) * (limbs32Val zf : Int)) %
              (p25519 : Int) =
              ((u.toInt * ((limbs32Val d : Int) * (limbs32Val zf : Int)) +
                v.toInt * ((limbs32Val e : Int) * (limbs32Val zf : Int)))) % (p25519 : Int) := by
            rw [Int.mul_emod, hD'.2.2.2, ← Int.mul_emod]; congr 1; grind
          rw [hStep, Int.add_emod, Int.mul_emod u.toInt, hdM, ← Int.mul_emod,
            Int.mul_emod v.toInt, heM, ← Int.mul_emod, ← Int.add_emod]
          have hFac : u.toInt * ((inv2_590 : Int) * (2 ^ (30 * k) : Int) * s.f) +
              v.toInt * ((inv2_590 : Int) * (2 ^ (30 * k) : Int) * s.g) =
              ((inv2_590 : Int) * (2 ^ (30 * k) : Int)) * (u.toInt * s.f + v.toInt * s.g) := by
            grind
          rw [hFac, huI, hvI, ← hMat.2.1, hn30Eq]
          have hEq2 : ((inv2_590 : Int) * (2 ^ (30 * k) : Int)) * ((2 ^ 30 : Int) * s30.f) =
              (inv2_590 : Int) * (2 ^ (30 * (k + 1)) : Int) * s30.f := by
            rw [← hP]; grind
          rw [hEq2]
        have hE'Mod : ((limbs32Val (sgUpdateDeBv q r d e) : Int) * (limbs32Val zf : Int)) %
            (p25519 : Int) =
            ((inv2_590 : Int) * (2 ^ (30 * (k + 1)) : Int) * s30.g) % (p25519 : Int) := by
          have hStep : ((limbs32Val (sgUpdateDeBv q r d e) : Int) * (limbs32Val zf : Int)) %
              (p25519 : Int) =
              ((q.toInt * ((limbs32Val d : Int) * (limbs32Val zf : Int)) +
                r.toInt * ((limbs32Val e : Int) * (limbs32Val zf : Int)))) % (p25519 : Int) := by
            rw [Int.mul_emod, hE'.2.2.2, ← Int.mul_emod]; congr 1; grind
          rw [hStep, Int.add_emod, Int.mul_emod q.toInt, hdM, ← Int.mul_emod,
            Int.mul_emod r.toInt, heM, ← Int.mul_emod, ← Int.add_emod]
          have hFac : q.toInt * ((inv2_590 : Int) * (2 ^ (30 * k) : Int) * s.f) +
              r.toInt * ((inv2_590 : Int) * (2 ^ (30 * k) : Int) * s.g) =
              ((inv2_590 : Int) * (2 ^ (30 * k) : Int)) * (q.toInt * s.f + r.toInt * s.g) := by
            grind
          rw [hFac, hqI, hrI, ← hMat.2.2, hn30Eq]
          have hEq2 : ((inv2_590 : Int) * (2 ^ (30 * k) : Int)) * ((2 ^ 30 : Int) * s30.g) =
              (inv2_590 : Int) * (2 ^ (30 * (k + 1)) : Int) * s30.g := by
            rw [← hP]; grind
          rw [hEq2]
        have hRec := ih (by omega) (by omega) (sgUpdateDeBv u v d e) (sgUpdateDeBv q r d e)
          (sgUpdateFg u v f g) (sgUpdateFg q r f g) hD'.1 hE'.1 (hF'.1.trans hfL) (hG'.1.trans hfL)
          hD'.2.2.1 hE'.2.2.1
          (by rw [hF'.2, hQuoF, hNextK]; exact hComp.2.1)
          (by rw [hG'.2, hQuoG, hNextK]; exact hComp.2.2)
          (by rw [hNextK, ← hComp.2.1]; exact hD'Mod)
          (by rw [hNextK, ← hComp.2.2]; exact hE'Mod)
        rw [hNextK, ← hComp.1, ← hm'Eq] at hRec
        refine ⟨hRec.1, ?_, hRec.2.2.1, hRec.2.2.2⟩
        dsimp only [c2SgLoopRun]
        rw [hDv, hL0F, hL0G]
        exact congrArg (List.cons (u, v, q, r)) hRec.2.1
  intro k hk
  have h := hMain (20 - k) (by omega) (by omega)
  rwa [show 20 - (20 - k) = k by omega] at h

private theorem limbs32Val_append_local (a b : List (BitVec 32)) :
    limbs32Val (a ++ b) = limbs32Val a + 2 ^ (32 * a.length) * limbs32Val b := by
  induction a with
  | nil => simp [limbs32Val]
  | cons x rest ih =>
    simp only [List.cons_append, limbs32Val, List.length_cons, ih]
    have hP : 2 ^ 32 * 2 ^ (32 * rest.length) = 2 ^ (32 * (rest.length + 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    grind

private theorem addCarryLoop_val_le (xs : List (BitVec 32)) (cin : BitVec 32) :
    limbs32Val (addCarryLoop xs cin).1 ≤ limbs32Val xs + cin.toNat := by
  induction xs generalizing cin with
  | nil => simp [addCarryLoop, limbs32Val]
  | cons x rest ih =>
    dsimp only [addCarryLoop]
    have hRec := ih (if (x + cin).ult cin then 1#32 else 0#32)
    rcases hR : addCarryLoop rest (if (x + cin).ult cin then 1#32 else 0#32) with ⟨ws, co⟩
    rw [hR] at hRec
    dsimp only [limbs32Val] at hRec ⊢
    have hx := x.isLt; have hc := cin.isLt
    have hSum : (x + cin).toNat + 2 ^ 32 * (if (x + cin).ult cin then 1#32 else 0#32).toNat =
        x.toNat + cin.toNat := by
      split
      · next hlt =>
        have hlt' : (x.toNat + cin.toNat) % 2 ^ 32 < cin.toNat := by
          simpa [BitVec.ult, BitVec.toNat_add] using hlt
        rw [BitVec.toNat_add]; change _ + 2 ^ 32 * 1 = _; omega
      · next hge =>
        have hge' : ¬ ((x.toNat + cin.toNat) % 2 ^ 32 < cin.toNat) := by
          simpa [BitVec.ult, BitVec.toNat_add] using hge
        rw [BitVec.toNat_add]; change _ + 2 ^ 32 * 0 = _; omega
    omega

private theorem c2FoldZWords_lt_pow255 (z : List (BitVec 32)) (hz : z.length = 8)
    (hlt : limbs32Val z < 2 ^ 255 + 2 ^ 254) :
    limbs32Val (c2FoldZWords z) < 2 ^ 255 := by
  dsimp only [c2FoldZWords]
  let z7 := z.getD 7 0#32
  let z7' := (z7 <<< 1).ushiftRight 1
  let c0 := (z7.sshiftRight 31) &&& 19#32
  have hz7' : z7'.toNat = z7.toNat % 2 ^ 31 := by
    have hz7Lt := z7.isLt
    have hushr : z7'.toNat = (z7 <<< 1).toNat / 2 := by
      change ((z7 <<< 1) >>> 1).toNat = (z7 <<< 1).toNat / 2
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hushr, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hlo : limbs32Val (z.take 7) < 2 ^ 224 := by
    have := X25519_1Bio.limbs32Val_lt_pow (z.take 7)
    rwa [show (z.take 7).length = 7 by simp [hz]] at this
  have hzEq : z = z.take 7 ++ [z7] := by
    have h7 : 7 < z.length := by omega
    have hTake : z.take 7 ++ z.drop 7 = z := List.take_append_drop 7 z
    have hDrop : z.drop 7 = [z[7]'h7] := by
      have hlenD : (z.drop 7).length = 1 := by simp [hz]
      cases hd : z.drop 7 with
      | nil => rw [hd] at hlenD; simp at hlenD
      | cons a tl =>
        rw [hd] at hlenD
        cases tl with
        | cons _ _ => simp at hlenD
        | nil =>
          have h0 : (z.drop 7)[0]? = some a := by rw [hd]; rfl
          rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem h7] at h0
          rw [Option.some.inj h0]
    have hz7Eq : z7 = z[7]'h7 := by
      simp [z7, List.getElem?_eq_getElem h7]
    rw [hz7Eq, ← hDrop, hTake]
  have hzSplit : limbs32Val z = limbs32Val (z.take 7) + 2 ^ 224 * z7.toNat := by
    have h1 := congrArg limbs32Val hzEq
    rw [limbs32Val_append_local, show (z.take 7).length = 7 by simp [hz],
      show limbs32Val [z7] = z7.toNat by simp [limbs32Val]] at h1
    exact h1
  have hbase : limbs32Val (z.take 7 ++ [z7']) = limbs32Val (z.take 7) + 2 ^ 224 * z7'.toNat := by
    rw [limbs32Val_append_local, show (z.take 7).length = 7 by simp [hz],
      show limbs32Val [z7'] = z7'.toNat by simp [limbs32Val]]
  have hLe := addCarryLoop_val_le (z.take 7 ++ [z7']) c0
  have hz7Lt := z7.isLt
  change limbs32Val (addCarryLoop (z.take 7 ++ [z7']) c0).1 < 2 ^ 255
  have htoInt : (z7.sshiftRight 31).toInt = z7.toInt / 2 ^ 31 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  by_cases hmsb : z7.toNat < 2 ^ 31
  · have hc0 : c0.toNat = 0 := by
      dsimp only [c0]
      have hs : z7.sshiftRight 31 = 0#32 := by
        apply BitVec.eq_of_toInt_eq
        rw [htoInt, BitVec.toInt]
        have h2 : 2 * z7.toNat < 2 ^ 32 := by omega
        simp only [h2, ↓reduceIte]
        have : (z7.toNat : Int) / 2 ^ 31 = 0 := by omega
        rw [this]; decide
      rw [hs, BitVec.zero_and]; rfl
    have hmod : z7'.toNat = z7.toNat := by rw [hz7', Nat.mod_eq_of_lt hmsb]
    omega
  · have hc0 : c0.toNat = 19 := by
      dsimp only [c0]
      have hs : z7.sshiftRight 31 = 0xffffffff#32 := by
        apply BitVec.eq_of_toInt_eq
        rw [htoInt, BitVec.toInt]
        have h2 : ¬ (2 * z7.toNat < 2 ^ 32) := by omega
        simp only [h2, ↓reduceIte]
        have : ((z7.toNat : Int) - ((2 ^ 32 : Nat) : Int)) / 2 ^ 31 = -1 := by omega
        rw [this]; decide
      rw [hs]; decide
    have hmod : z7'.toNat = z7.toNat - 2 ^ 31 := by rw [hz7']; omega
    omega

private theorem ed3MaddStep_z_lt (cmd : BitVec 32) (x y d t : List (BitVec 32))
    (hc : isC2TblCmd cmd) (hd : d.length = 8) (ht : t.length = 8) :
    limbs32Val (ed3MaddStep cmd x y d t).2.2.1 < 2 ^ 255 + 2 ^ 254 := by
  dsimp only [ed3MaddStep]
  have htl := c2TblWords_length cmd hc
  have hcl := (feMulWords_spec t (c2TblWords cmd) ht htl).1
  have hfL := (pfSub8Words_spec d _ hd hcl).1
  have hgL := (pfAdd8Words_spec d _ hd hcl).1
  have hSpec := feMulWords_spec _ _ hfL hgL
  exact Nat.lt_trans hSpec.2.2.1 (by decide)

private theorem ed3CombRun_zFin_lt (b n : Nat) (x0 y0 z0 : List (BitVec 32))
    (hx : x0.length = 8) (hy : y0.length = 8) (hz : z0.length = 8)
    (hzLt : limbs32Val z0 < 2 ^ 255 + 2 ^ 254) :
    limbs32Val (ed3CombRun b n x0 y0 z0).2.2.2.2.2 < 2 ^ 255 + 2 ^ 254 := by
  induction n generalizing x0 y0 z0 with
  | zero => exact hzLt
  | succ k ih =>
    dsimp only [ed3CombRun]
    have hStep :
        let r := ed3CombIterStep b k x0 y0 z0
        r.2.2.2.1.length = 8 ∧ r.2.2.2.2.1.length = 8 ∧ r.2.2.2.2.2.length = 8 ∧
        limbs32Val r.2.2.2.2.2 < 2 ^ 255 + 2 ^ 254 := by
      dsimp only [ed3CombIterStep]
      have hch := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b k
      have hcl := combCmdWord_isC2TblCmd ⟨0, by decide⟩ b k
      have hA := (feMulWords_spec _ _ hx hx).1
      have hB := (feMulWords_spec _ _ hy hy).1
      have hH' := (pfAdd8_mod hA hB).1
      have hG' := (pfSub8_mod hA hB).1
      have hS :=
        (feMulWords_spec _ _ (pfAdd8Words_spec _ _ hx hy).1 (pfAdd8Words_spec _ _ hx hy).1).1
      have hE' := (pfSub8_mod hH' hS).1
      have hF' := (pfDblAdd8Words_spec _ _ (feMulWords_spec _ _ hz hz).1 hG').1
      have hT1 := (feMulWords_spec _ _ hE' hH').1
      have hX1 := (feMulWords_spec _ _ hE' hF').1
      have hY1 := (feMulWords_spec _ _ hG' hH').1
      have hZ1 := (feMulWords_spec _ _ hF' hG').1
      have hDh := (feDbl8Words_spec _ hZ1).1
      have hCh := (feMulWords_spec _ _ hT1 (c2TblWords_length _ hch)).1
      let dH := feDbl8Words (feMulWords
        (pfDblAdd8Words (feMulWords z0 z0) (pfSub8 (feMulWords x0 x0) (feMulWords y0 y0)))
        (pfSub8 (feMulWords x0 x0) (feMulWords y0 y0)))
      let cH := feMulWords
        (feMulWords
          (pfSub8 (pfAdd8 (feMulWords x0 x0) (feMulWords y0 y0))
            (feMulWords (pfAdd8Words x0 y0) (pfAdd8Words x0 y0)))
          (pfAdd8 (feMulWords x0 x0) (feMulWords y0 y0)))
        (c2TblWords (combCmdWord ⟨1, by decide⟩ b k))
      have hFh : (if (combCmdWord ⟨1, by decide⟩ b k).msb then pfAdd8Words dH cH
          else pfSub8Words dH cH).length = 8 := by
        cases (combCmdWord ⟨1, by decide⟩ b k).msb <;>
          simp [(pfAdd8Words_spec dH cH hDh hCh).1, (pfSub8Words_spec dH cH hDh hCh).1]
      have hGh : (if (combCmdWord ⟨1, by decide⟩ b k).msb then pfSub8Words dH cH
          else pfAdd8Words dH cH).length = 8 := by
        cases (combCmdWord ⟨1, by decide⟩ b k).msb <;>
          simp [(pfAdd8Words_spec dH cH hDh hCh).1, (pfSub8Words_spec dH cH hDh hCh).1]
      let x1 := feMulWords
        (pfSub8 (pfAdd8 (feMulWords x0 x0) (feMulWords y0 y0))
          (feMulWords (pfAdd8Words x0 y0) (pfAdd8Words x0 y0)))
        (pfDblAdd8Words (feMulWords z0 z0) (pfSub8 (feMulWords x0 x0) (feMulWords y0 y0)))
      let y1 := feMulWords (pfSub8 (feMulWords x0 x0) (feMulWords y0 y0))
        (pfAdd8 (feMulWords x0 x0) (feMulWords y0 y0))
      let cmdH := combCmdWord ⟨1, by decide⟩ b k
      have hM0h := (feMulWords_spec (c0AddSubCtOut cmdH.msb x1 y1) (c0TblWords cmdH)
        (c0AddSubCtOut_length cmdH.msb x1 y1 hX1 hY1) (c0TblWords_length cmdH hch)).1
      have hM1h := (feMulWords_spec (c1AddSubCtOut cmdH.msb y1 x1) (c1TblWords cmdH)
        (c1AddSubCtOut_length cmdH.msb y1 x1 hY1 hX1) (c1TblWords_length cmdH hch)).1
      have hEh := c0AddSubCtOut_length cmdH.msb _ _ hM0h hM1h
      have hHh := c1AddSubCtOut_length cmdH.msb _ _ hM1h hM0h
      have hX2 := (feMulWords_spec _ _ hEh hFh).1
      have hY2 := (feMulWords_spec _ _ hGh hHh).1
      have hZ2h := (feMulWords_spec _ _ (pfSub8Words_spec dH cH hDh hCh).1
        (pfAdd8Words_spec dH cH hDh hCh).1).1
      have hT2 := (feMulWords_spec _ _ hEh hHh).1
      have hDl := (feDbl8Words_spec _ hZ2h).1
      have hMl := ed3MaddStep_lengths (combCmdWord ⟨0, by decide⟩ b k) _ _ _ _ hcl hX2 hY2 hDl hT2
      have hZlt := ed3MaddStep_z_lt (combCmdWord ⟨0, by decide⟩ b k)
        (feMulWords (c0AddSubCtOut cmdH.msb
          (feMulWords (c0AddSubCtOut cmdH.msb x1 y1) (c0TblWords cmdH))
          (feMulWords (c1AddSubCtOut cmdH.msb y1 x1) (c1TblWords cmdH)))
          (if cmdH.msb then pfAdd8Words dH cH else pfSub8Words dH cH))
        (feMulWords (if cmdH.msb then pfSub8Words dH cH else pfAdd8Words dH cH)
          (c1AddSubCtOut cmdH.msb (feMulWords (c1AddSubCtOut cmdH.msb y1 x1) (c1TblWords cmdH))
            (feMulWords (c0AddSubCtOut cmdH.msb x1 y1) (c0TblWords cmdH))))
        _ _ hcl hDl hT2
      exact ⟨hMl.1, hMl.2.1, hMl.2.2.1, hZlt⟩
    rcases hs : ed3CombIterStep b k x0 y0 z0 with ⟨i0, i1, i2, x', y', z'⟩
    rw [hs] at hStep
    exact ih x' y' z' hStep.1 hStep.2.1 hStep.2.2.1 hStep.2.2.2

@[expose] public section

/-! ## 2. Headline SafeGCD, Phase 5 Spec, and Per-Core `CoreIoExec` Lifts -/

/-- **20-Round 590-Step SafeGCD Correctness (`ed3SafeGcd_correct`):**
For any 8-word `zFin` with `limbs32Val zFin < 2^255 + 2^254` and `limbs32Val zFin % p25519 ≠ 0`,
`ed3SgRun` produces `d20` and `fSign` such that `zInv := c0CnegWords fSign (feFreeze8 d20)`
satisfies `(limbs32Val zInv * limbs32Val zFin) % p25519 = 1`, AND Core 2's `c2SgLoopRun` produces
the exact same 20 matrices `sgMats`. -/
theorem ed3SafeGcd_correct (zFin : List (BitVec 32))
    (hzL : zFin.length = 8) (hzLt : limbs32Val zFin < 2 ^ 255 + 2 ^ 254)
    (hzNz : limbs32Val zFin % p25519 ≠ 0) :
    let zf := c2FoldZWords zFin
    let r := ed3SgRun 20 (-1#32) (List.replicate 8 0#32) c2ConstInv2Words
      c1Phase4FInitWords (zf ++ [0#32])
    let zInv := c0CnegWords r.2.2.2 (feFreeze8 r.2.2.1)
    r.2.2.1.length = 8 ∧ zInv.length = 8 ∧
    (c2SgLoopRun (-1#32) (-19#32) (zf.getD 0 0#32) r.2.1).2 = r.1 ∧
    (limbs32Val zInv * limbs32Val zFin) % p25519 = 1 := by
  have hFold := c2FoldZWords_spec zFin hzL
  have hzfLt : limbs32Val (c2FoldZWords zFin) < 2 ^ 255 := c2FoldZWords_lt_pow255 zFin hzL hzLt
  have hzfNz : limbs32Val (c2FoldZWords zFin) % p25519 ≠ 0 := by rw [hFold.2.2]; exact hzNz
  have hD0Bd : sgDeBound (limbs32Val (List.replicate 8 0#32)) := by
    have : limbs32Val (List.replicate 8 0#32) = 0 := by decide
    rw [this]; unfold sgDeBound; omega
  have hE0Bd : sgDeBound (limbs32Val c2ConstInv2Words) := by
    rw [c2ConstInv2Words_eq_inv2]; unfold sgDeBound inv2_590; omega
  have hD0M : ((limbs32Val (List.replicate 8 0#32) : Int) *
      (limbs32Val (c2FoldZWords zFin) : Int)) % (p25519 : Int) =
      ((inv2_590 : Int) * (2 ^ 0 : Int) * (p25519 : Int)) % (p25519 : Int) := by
    have : limbs32Val (List.replicate 8 0#32) = 0 := by decide
    rw [this]; simp
  have hE0M : ((limbs32Val c2ConstInv2Words : Int) *
      (limbs32Val (c2FoldZWords zFin) : Int)) % (p25519 : Int) =
      ((inv2_590 : Int) * (2 ^ 0 : Int) *
        (limbs32Val (c2FoldZWords zFin) : Int)) % (p25519 : Int) := by
    rw [c2ConstInv2Words_eq_inv2]; simp
  have h0 := ed3SgRun_inv (c2FoldZWords zFin) hFold.1 hzfLt hzfNz 0 (by decide)
    (List.replicate 8 0#32) c2ConstInv2Words c1Phase4FInitWords (c2FoldZWords zFin ++ [0#32])
    rfl (by decide +kernel) rfl (by simp [hFold.1]) hD0Bd hE0Bd
    limbsSigned_c1Phase4FInit (limbsSigned_zf_append_zero _ hFold.1) hD0M hE0M
  dsimp only [mDivstep2N] at h0
  have hZfGet0 : (c2FoldZWords zFin ++ [0#32]).getD 0 0#32 = (c2FoldZWords zFin).getD 0 0#32 := by
    cases h : c2FoldZWords zFin with
    | nil => rw [h] at hFold; simp at hFold
    | cons _ _ => rfl
  have hF0 : c1Phase4FInitWords.getD 0 0#32 = -19#32 := by decide
  have hM0 : BitVec.ofInt 32 (-1) = -1#32 := by decide
  rw [hM0, hF0, hZfGet0] at h0
  refine ⟨h0.1, h0.2.2.1, h0.2.1, ?_⟩
  rw [Nat.mul_mod, ← hFold.2.2, ← Nat.mul_mod]
  exact h0.2.2.2

/-- Fast non-unfolding projection equations for `ed3Run rs`. -/
theorem ed3Run_proj (rs : List (BitVec 32)) :
    let d := ed3Run rs
    let sg := ed3SgRun 20 (-1#32) (List.replicate 8 0#32) c2ConstInv2Words
      c1Phase4FInitWords (c2FoldZWords d.zFin ++ [0#32])
    d.zf = c2FoldZWords d.zFin ∧
    d.sgMats = sg.1 ∧ d.sgNexts = sg.2.1 ∧ d.d20 = sg.2.2.1 ∧ d.fSign = sg.2.2.2 ∧
    d.zInv = c0CnegWords sg.2.2.2 (feFreeze8 sg.2.2.1) ∧
    d.yOut = feMulWords d.yFin d.zInv ∧
    d.outWs = c0Phase5OutWords d.xFin d.d20 d.fSign d.yOut := by
  dsimp only [ed3Run]
  generalize combBits 264 (oddAdjustL (limbs32Val rs)) = b
  generalize ed3MaddStep (combCmdWord ⟨0, by decide⟩ b 21) _ _ c2InitDWords _ = ml21
  generalize ed3CombRun b 21 ml21.1 ml21.2.1 ml21.2.2.1 = cr
  generalize ed3SgRun 20 (-1#32) (List.replicate 8 0#32) c2ConstInv2Words
    c1Phase4FInitWords (c2FoldZWords cr.2.2.2.2.2 ++ [0#32]) = sg
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ed3Run_zFin_lt (rs : List (BitVec 32)) :
    limbs32Val (ed3Run rs).zFin < 2 ^ 255 + 2 ^ 254 := by
  dsimp only [ed3Run]
  generalize combBits 264 (oddAdjustL (limbs32Val rs)) = b
  have hch := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b 21
  have hcl := combCmdWord_isC2TblCmd ⟨0, by decide⟩ b 21
  have heI := (pfSub8_mod (c1TblWords_length _ hch) (c0TblWords_length _ hch)).1
  have hhI := (pfAdd8_mod (c1TblWords_length _ hch) (c0TblWords_length _ hch)).1
  have hx2I := (feDbl8Words_spec _ heI).1
  have hy2I := (feDbl8Words_spec _ hhI).1
  have ht2I := (feMulWords_spec _ _ heI hhI).1
  have hMlL := ed3MaddStep_lengths (combCmdWord ⟨0, by decide⟩ b 21) _ _ c2InitDWords _
    hcl hx2I hy2I rfl ht2I
  have hZ0Lt : limbs32Val (ed3MaddStep (combCmdWord ⟨0, by decide⟩ b 21)
      (feDbl8Words (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
        (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))))
      (feDbl8Words (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
        (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))))
      c2InitDWords
      (feMulWords (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
        (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))
        (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
          (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))))).2.2.1 < 2 ^ 255 + 2 ^ 254 :=
    ed3MaddStep_z_lt _ _ _ _ _ hcl rfl ht2I
  exact ed3CombRun_zFin_lt b 21 _ _ _ hMlL.1 hMlL.2.1 hMlL.2.2.1 hZ0Lt

/-- **End-to-End 3-Core Mathematical Refinement (`ed3Run_outWords_eq_spec`):**
For EVERY 8-word scalar `rs` (`0 ≤ limbs32Val rs < 2^256`), the final 8 words pushed to `FIFO2`
by Core 0 equal `edScalarmultBaseSpecWords rs` unconditionally! -/
theorem ed3Run_outWords_eq_spec (rs : List (BitVec 32)) (hrLen : rs.length = 8) :
    (ed3Run rs).outWs = edScalarmultBaseSpecWords rs := by
  have hComb := ed3Comb_correct rs hrLen
  rcases hComb with ⟨tf, hPV, hPEq, hxL, hyL, hzL, hzNz⟩
  have hSg := ed3SafeGcd_correct (ed3Run rs).zFin hzL (ed3Run_zFin_lt rs) hzNz
  have hP := ed3Run_proj rs
  rcases hP with ⟨_, _, _, hd20Eq, hfSignEq, hzInvEq, hyOutEq, houtEq⟩
  let d := ed3Run rs
  have hzInvL : d.zInv.length = 8 := by rw [hzInvEq]; exact hSg.2.1
  have hzInvMul : (limbs32Val d.zInv * limbs32Val d.zFin) % p25519 = 1 := by
    rw [hzInvEq]; exact hSg.2.2.2
  have hYout := feMulWords_spec d.yFin d.zInv hyL hzInvL
  have hXprod := feMulWords_spec d.xFin d.zInv hxL hzInvL
  have hXfrz := feFreeze8_exact hXprod.1
  have hYfrz := feFreeze8_exact hYout.1
  have hOutEq2 : d.outWs =
      c0PackWords (feFreeze8 (feMulWords d.xFin d.zInv))
        (feFreeze8 (feMulWords d.yFin d.zInv)) := by
    rw [houtEq]
    dsimp only [c0Phase5OutWords]
    rw [← hd20Eq, ← hfSignEq] at hzInvEq
    rw [← hzInvEq, hyOutEq]
  have hPack := c0PackWords_spec (feFreeze8 (feMulWords d.xFin d.zInv))
    (feFreeze8 (feMulWords d.yFin d.zInv)) hXfrz.1 hYfrz.1
    (by rw [hYfrz.2]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  refine ed3Phase5_encode_eq_spec rs d.outWs hPV hPEq
    (zInv := limbs32Val d.zInv)
    (x := limbs32Val (feFreeze8 (feMulWords d.xFin d.zInv)))
    (y := limbs32Val (feFreeze8 (feMulWords d.yFin d.zInv)))
    (by dsimp only; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; exact hzInvMul)
    (by dsimp only; rw [hXfrz.2, hXprod.2.2.2, Nat.mul_mod (limbs32Val d.xFin % p25519),
        Nat.mod_mod, ← Nat.mul_mod])
    (by dsimp only; rw [hYfrz.2, hYout.2.2.2, Nat.mul_mod (limbs32Val d.yFin % p25519),
        Nat.mod_mod, ← Nat.mul_mod])
    (by rw [hOutEq2]; exact hPack.1) (by rw [hOutEq2, hPack.2, Nat.mul_comm])

/-- Structural length and validity summary of `ed3Run rs` for instantiating all 3 drivers. -/
theorem ed3Run_valid_all (rs : List (BitVec 32)) (hrLen : rs.length = 8) :
    let d := ed3Run rs
    isC2TblCmd d.cmdHi21 ∧ isC2TblCmd d.cmdLo21 ∧
    d.ymx21.length = 8 ∧ d.ypx21.length = 8 ∧
    d.eInit.length = 8 ∧ d.hInit.length = 8 ∧
    d.x2Init.length = 8 ∧ d.y2Init.length = 8 ∧
    d.m0Lo21.length = 8 ∧ d.m1Lo21.length = 8 ∧
    d.fLo21.length = 8 ∧ d.gLo21.length = 8 ∧
    d.c0Iters.length = 21 ∧ d.c1Iters.length = 21 ∧ d.c2Iters.length = 21 ∧
    (∀ i ∈ d.c0Iters, i.Valid) ∧ (∀ i ∈ d.c1Iters, i.Valid) ∧ (∀ i ∈ d.c2Iters, i.Valid) ∧
    d.xFin.length = 8 ∧ d.yFin.length = 8 ∧ d.zFin.length = 8 ∧ d.zf.length = 8 ∧
    d.sgMats.length = 20 ∧ d.sgNexts.length = 19 ∧
    d.d20.length = 8 ∧ d.zInv.length = 8 ∧ d.yOut.length = 8 ∧ d.outWs.length = 8 := by
  have hComb := ed3Comb_correct rs hrLen
  rcases hComb with ⟨_, _, _, hxL, hyL, hzL, hzNz⟩
  have hSg := ed3SafeGcd_correct (ed3Run rs).zFin hzL (ed3Run_zFin_lt rs) hzNz
  have hP := ed3Run_proj rs
  rcases hP with ⟨hzfEq, hsgMEq, hsgNEq, hd20Eq, hfSignEq, hzInvEq, hyOutEq, houtEq⟩
  have hFold := c2FoldZWords_spec (ed3Run rs).zFin hzL
  have hSgL := ed3SgRun_lengths 20 (by decide) (-1#32) (List.replicate 8 0#32)
    c2ConstInv2Words c1Phase4FInitWords (c2FoldZWords (ed3Run rs).zFin ++ [0#32])
  have hzfL : (ed3Run rs).zf.length = 8 := by rw [hzfEq]; exact hFold.1
  have hsgML : (ed3Run rs).sgMats.length = 20 := by rw [hsgMEq]; exact hSgL.1
  have hsgNL : (ed3Run rs).sgNexts.length = 19 := by rw [hsgNEq]; exact hSgL.2.1
  have hd20L : (ed3Run rs).d20.length = 8 := by rw [hd20Eq]; exact hSg.1
  have hzInvL : (ed3Run rs).zInv.length = 8 := by rw [hzInvEq]; exact hSg.2.1
  have hyOutL : (ed3Run rs).yOut.length = 8 := by
    rw [hyOutEq]; exact (feMulWords_spec _ _ hyL hzInvL).1
  have houtL : (ed3Run rs).outWs.length = 8 := by
    rw [ed3Run_outWords_eq_spec rs hrLen]; exact edScalarmultBaseSpecWords_length rs
  have hCombL :
      let d := ed3Run rs
      isC2TblCmd d.cmdHi21 ∧ isC2TblCmd d.cmdLo21 ∧
      d.ymx21.length = 8 ∧ d.ypx21.length = 8 ∧
      d.eInit.length = 8 ∧ d.hInit.length = 8 ∧
      d.x2Init.length = 8 ∧ d.y2Init.length = 8 ∧
      d.m0Lo21.length = 8 ∧ d.m1Lo21.length = 8 ∧
      d.fLo21.length = 8 ∧ d.gLo21.length = 8 ∧
      d.c0Iters.length = 21 ∧ d.c1Iters.length = 21 ∧ d.c2Iters.length = 21 ∧
      (∀ i ∈ d.c0Iters, i.Valid) ∧ (∀ i ∈ d.c1Iters, i.Valid) ∧ (∀ i ∈ d.c2Iters, i.Valid) := by
    dsimp only [ed3Run]
    generalize combBits 264 (oddAdjustL (limbs32Val rs)) = b
    have hch := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b 21
    have hcl := combCmdWord_isC2TblCmd ⟨0, by decide⟩ b 21
    have hymx := c0TblWords_length _ hch
    have hypx := c1TblWords_length _ hch
    have heI := (pfSub8_mod hypx hymx).1
    have hhI := (pfAdd8_mod hypx hymx).1
    have hx2I := (feDbl8Words_spec _ heI).1
    have hy2I := (feDbl8Words_spec _ hhI).1
    have ht2I := (feMulWords_spec _ _ heI hhI).1
    have hMlL := ed3MaddStep_lengths (combCmdWord ⟨0, by decide⟩ b 21) _ _ c2InitDWords _
      hcl hx2I hy2I rfl ht2I
    have hRunV := ed3CombRun_valid b 21 _ _ _ hMlL.1 hMlL.2.1 hMlL.2.2.1
    exact ⟨hch, hcl, hymx, hypx, heI, hhI, hx2I, hy2I,
      hMlL.2.2.2.1, hMlL.2.2.2.2.1, hMlL.2.2.2.2.2.2.2.1, hMlL.2.2.2.2.2.2.2.2,
      hRunV.1, hRunV.2.1, hRunV.2.2.1, hRunV.2.2.2.1, hRunV.2.2.2.2.1, hRunV.2.2.2.2.2.1⟩
  rcases hCombL with ⟨hch, hcl, hymx, hypx, heI, hhI, hx2I, hy2I, hm0, hm1, hfL, hgL,
    hl0, hl1, hl2, ha0, ha1, ha2⟩
  exact ⟨hch, hcl, hymx, hypx, heI, hhI, hx2I, hy2I, hm0, hm1, hfL, hgL,
    hl0, hl1, hl2, ha0, ha1, ha2, hxL, hyL, hzL, hzfL, hsgML, hsgNL, hd20L, hzInvL, hyOutL, houtL⟩

/-- Direct `CoreIoExec` instantiation for all 3 cores on `ed3CoreTrace rs c`. -/
theorem ed3_core_full_exec (rs : List (BitVec 32)) (hrLen : rs.length = 8)
    (c : Fin 3) (st : BioCoreState) (im : Imem)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0#32) :
    CoreIoExec (activeCoreId c) (ed3CoreTrace rs c)
      (fun s m => s = st ∧ m = im)
      (fun s m => CoreEndState c s m ∧
        s.pc = match c.val with | 0 => 0x0736#32 | 1 => 0x06fa#32 | _ => 0x072a#32) := by
  have hV := ed3Run_valid_all rs hrLen
  rcases hV with ⟨hch, hcl, hymx, hypx, heI, hhI, hx2I, hy2I, hm0, hm1, hfL, hgL,
    hl0, hl1, hl2, ha0, ha1, ha2, _, _, _, hzf, hsgM, hsgN, _, hzInv, hyOut, _⟩
  let d := ed3Run rs
  rcases c with ⟨cv, hcv⟩
  match cv, hcv with
  | 0, _ =>
    exact c0_full_exec st im rs d.cmdHi21 d.cmdLo21 d.ypx21 d.x2Init d.y2Init d.m1Lo21 d.fLo21
      d.c0Iters c2ConstInv2Words d.sgMats d.fSign d.yOut hrLen hch hcl hypx hx2I hy2I hm1 hfL
      hl0 ha0 (by decide +kernel) hsgM hyOut hload hnt hnp hpc
  | 1, _ =>
    exact c1_full_exec st im rs d.ymx21 d.y2Init d.x2Init d.m0Lo21 d.gLo21
      d.c1Iters d.zf d.sgMats d.zInv hrLen hymx hy2I hx2I hm0 hgL
      hl1 ha1 hzf hsgM hzInv hload hnt hnp hpc
  | 2, _ =>
    exact c2_full_exec st im d.cmdLo21 d.eInit d.hInit d.c2Iters d.sgNexts
      hcl heI hhI hl2 ha2 hsgN hload hnt hnp hpc

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
