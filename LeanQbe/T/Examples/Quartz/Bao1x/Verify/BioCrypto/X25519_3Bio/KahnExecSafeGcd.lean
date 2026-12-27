/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.KahnExecLadder
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.SafeGcdBounds

/-!
# 3-Core 20-Round SafeGCD Execution Composition (`X25519_3Bio.KahnExecSafeGcd`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 3. Final Swap + 20-Round SafeGCD + Freeze + Finish Composition -/

@[expose] public section

/-- Payloads exchanged during one full SafeGCD round (`i ∈ [0, 19)`). -/
structure SgFullRoundData where
  u : BitVec 32
  v : BitVec 32
  q : BitVec 32
  r : BitVec 32
  f0' : BitVec 32
  g0' : BitVec 32

/-- All payloads exchanged during Final Swap + 20-round SafeGCD + Freeze + Finish. -/
structure SgFinishBundle where
  finalMask : BitVec 32
  x2W : List (BitVec 32)
  x3W : List (BitVec 32)
  z2W : List (BitVec 32)
  z3W : List (BitVec 32)
  z2Fin : List (BitVec 32)
  gW : List (BitVec 32)
  sgFull : Fin 19 → SgFullRoundData
  uLast : BitVec 32
  vLast : BitVec 32
  fSign : BitVec 32
  zInv : List (BitVec 32)
  outW : List (BitVec 32)
  outCanon : List (BitVec 32)

end

private theorem divstep2Iter_zero_g (k : Nat) (d f : Int) (_hf : f % 2 = 1) :
    divstep2Iter k d f 0 = (d + 2 * k, f, 0, ⟨2 ^ k, 0, 0, 1⟩) := by
  induction k with
  | zero => simp [divstep2Iter, DivstepMat.id]
  | succ k ih =>
    simp only [divstep2Iter, ih, divstep2Spec, divstep2MatStep, Int.zero_emod,
      show (0 : Int) = 1 ↔ False from by decide, and_false, ↓reduceIte, Int.zero_mul,
      Int.add_zero, Int.zero_ediv, DivstepMat.mul, Int.mul_zero, Int.mul_one, Int.zero_add,
      Int.pow_succ]
    refine Prod.ext (by omega) (Prod.ext rfl (Prod.ext rfl ?_))
    congr 1; grind

private theorem fdiv_eq_tdiv_of_dvd {a b : Int} (hb : 0 < b) (h : b ∣ a) :
    a.fdiv b = a / b := by
  rcases h with ⟨q, rfl⟩
  rw [Int.mul_fdiv_cancel_left q (by omega), Int.mul_ediv_cancel_left q (by omega)]

private theorem two_pow_int_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k :=
  Int.pow_pos (by decide)

private theorem two_pow_int_mono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  have hpos : (1 : Int) ≤ (2 : Int) ^ (b - a) := two_pow_int_pos (b - a)
  have hm := Int.mul_le_mul_of_nonneg_right hpos (Int.le_of_lt (two_pow_int_pos a))
  rw [Int.one_mul, ← Int.pow_add, Nat.sub_add_cancel h] at hm
  exact hm

private theorem limbsSigned_p25519_trunc {ws : List (BitVec 32)} {n : Nat}
    (hLen : ws.length = 9) (hVal : limbsSigned ws = (p25519 : Int)) (hn : 2 ≤ n) (hn6 : n ≤ 6) :
    limbsSigned (ws.take (n + 1)) = -19 := by
  have hMod : ∀ (k : Nat) (xs : List (BitVec 32)),
      k ≤ xs.length → 1 ≤ k →
      limbsSigned (xs.take k) % (2 ^ (32 * k) : Int) = limbsSigned xs % (2 ^ (32 * k) : Int) := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ k' ih =>
      intro xs hle _
      cases k' with
      | zero =>
        cases xs with
        | nil => simp at hle
        | cons w rest =>
          cases rest with
          | nil => rfl
          | cons w2 r2 =>
            simp only [List.take, limbsSigned, Int.add_mul_emod_self_left]
            rw [BitVec.toInt_eq_toNat_cond]
            have hw := w.isLt
            split <;> omega
      | succ k'' =>
        cases xs with
        | nil => simp at hle
        | cons w rest =>
          have hRestLen : k'' + 1 ≤ rest.length := by simp at hle; omega
          have hTail := ih rest hRestLen (by omega)
          have hTakeNe : rest.take (k'' + 1) ≠ [] := by
            intro h; have := congrArg List.length h
            rw [List.length_take, Nat.min_eq_left hRestLen] at this; cases this
          have hRestNe : rest ≠ [] := by intro h; subst h; simp at hRestLen
          rw [List.take_succ_cons, limbsSigned_cons_ne_nil w hTakeNe,
            limbsSigned_cons_ne_nil w hRestNe]
          have hPow : (2 : Int) ^ (32 * (k'' + 2)) = 2 ^ 32 * (2 : Int) ^ (32 * (k'' + 1)) := by
            rw [show 32 * (k'' + 2) = 32 + 32 * (k'' + 1) by omega, Int.pow_add]
          rw [hPow, Int.add_emod, Int.add_emod (w.toNat : Int),
            Int.mul_emod_mul_of_pos _ _ (by decide : (0 : Int) < 2 ^ 32),
            Int.mul_emod_mul_of_pos _ _ (by decide : (0 : Int) < 2 ^ 32), hTail]
  have hm := hMod (n + 1) ws (by omega) (by omega)
  rw [hVal] at hm
  have hPow255 : (2 : Int) ^ 255 = (2 : Int) ^ (32 * (n + 1)) * (2 : Int) ^ (255 - 32 * (n + 1)) :=
    by
    rw [← Int.pow_add, Nat.add_sub_of_le (by omega)]
  have hPmod : (p25519 : Int) % (2 ^ (32 * (n + 1)) : Int) = (-19 : Int) % (2 ^ (32 * (n +
    1)) : Int) := by
    have hP : (p25519 : Int) = (2 : Int) ^ 255 - 19 := rfl
    rw [hP, hPow255, show (2 : Int) ^ (32 * (n + 1)) * (2 : Int) ^ (255 - 32 * (n + 1)) - 19 =
      -19 + (2 : Int) ^ (32 * (n + 1)) * (2 : Int) ^ (255 - 32 * (n + 1)) by omega,
      Int.add_mul_emod_self_left]
  rw [hPmod] at hm
  have hTakeLen : (ws.take (n + 1)).length = n + 1 := by rw [List.length_take, hLen]; omega
  have hBnd := limbsSigned_bounds (ws := ws.take (n +
    1)) (by intro h; rw [h] at hTakeLen; cases hTakeLen)
  rw [hTakeLen] at hBnd
  have h2pow : (2 : Int) ^ (32 * (n + 1)) = 2 * (2 : Int) ^ (32 * (n + 1) - 1) := by
    conv => lhs; rw [show 32 * (n + 1) = 1 + (32 * (n + 1) - 1) by omega, Int.pow_add, Int.pow_one]
  have hGe32 : (19 : Int) < (2 : Int) ^ (32 * (n + 1) - 1) := by
    have h1 : (2 : Int) ^ 5 ≤ (2 : Int) ^ (32 * (n + 1) - 1) := two_pow_int_mono (by omega)
    omega
  have hNegMod : (-19 : Int) % (2 ^ (32 * (n + 1)) : Int) = (2 : Int) ^ (32 * (n + 1)) - 19 := by
    rw [← Int.add_emod_right (-19) ((2 : Int) ^ (32 * (n + 1)))]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hNegMod] at hm
  by_cases hNeg : limbsSigned (ws.take (n + 1)) < 0
  · have hEq : limbsSigned (ws.take (n + 1)) % (2 ^ (32 * (n + 1)) : Int) =
        limbsSigned (ws.take (n + 1)) + (2 : Int) ^ (32 * (n + 1)) := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega
  · have hEq : limbsSigned (ws.take (n + 1)) % (2 ^ (32 * (n + 1)) : Int) =
        limbsSigned (ws.take (n + 1)) := Int.emod_eq_of_lt (by omega) (by omega)
    omega

private theorem readWords_take_eq (im : Imem) (ptr : BitVec 32) :
    ∀ (m n : Nat), n ≤ m → (readWords im ptr m).take n = readWords im ptr n
  | _, 0, _ => rfl
  | 0, n + 1, h => by omega
  | m + 1, n + 1, h => by
    simp only [readWords, List.take_succ_cons, readWords_take_eq im (ptr + 4#32) m n (by omega)]

private theorem sg_de_step_mod {u v : Int} {d e : Nat} {mv mr : Int}
    (hd : (d : Int) % (p25519 : Int) = (mv * (inv2_590 : Int)) % (p25519 : Int))
    (he : (e : Int) % (p25519 : Int) = (mr * (inv2_590 : Int)) % (p25519 : Int)) :
    sgUpdateDe u v d e % (p25519 : Int) =
      ((u * mv + v * mr) * (inv2_590 : Int)) % (p25519 : Int) := by
  have hP : (p25519 : Int) = (LeanQbe.T.Examples.Crypto.Ed25519.p25519 : Int) := rfl
  rw [hP] at hd he ⊢
  rw [sgUpdateDe_mod_p25519, Int.add_emod, Int.mul_emod u, Int.mul_emod v, hd, he,
    ← Int.mul_emod u, ← Int.mul_emod v, ← Int.add_emod]
  congr 1; grind

/-- Irreducible wrapper around `divstep2Iter` so `isDefEq`/`rw` never unfold `divstep2Iter
30/570/590`. -/
private def dsIter (k : Nat) (d f g : Int) : Int × Int × Int × DivstepMat :=
  divstep2Iter k d f g

private theorem dsIter_def (k : Nat) (d f g : Int) : dsIter k d f g = divstep2Iter k d f g := rfl

attribute [irreducible] dsIter

private theorem dsIter_zero (d f g : Int) : dsIter 0 d f g = (d, f, g, DivstepMat.id) := by
  rw [dsIter_def]; rfl

private theorem dsIter_add_parts (k1 k2 : Nat) (d f g : Int) :
    let s1 := dsIter k1 d f g
    let s2 := dsIter k2 s1.1 s1.2.1 s1.2.2.1
    let s := dsIter (k1 + k2) d f g
    s.1 = s2.1 ∧ s.2.1 = s2.2.1 ∧ s.2.2.1 = s2.2.2.1 ∧
    s.2.2.2 = DivstepMat.mul s2.2.2.2 s1.2.2.2 := by
  have h := divstep2Iter_add3 k1 k2 d f g
  generalize h1 : divstep2Iter k1 d f g = s1 at h
  have hs1 : dsIter k1 d f g = s1 := (dsIter_def ..).trans h1
  rw [hs1]; dsimp only
  rcases s1 with ⟨d1, f1, g1, M1⟩
  dsimp only at h
  generalize h2 : divstep2Iter k2 d1 f1 g1 = s2 at h
  have hs2 : dsIter k2 d1 f1 g1 = s2 := (dsIter_def ..).trans h2
  rw [hs2]; dsimp only
  rcases s2 with ⟨d2, f2, g2, M2⟩
  dsimp only at h
  have hs : dsIter (k1 + k2) d f g = (d2, f2, g2, M2.mul M1) := (dsIter_def ..).trans h
  rw [hs]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem dsIter_add_v (k1 k2 : Nat) (d f g : Int) :
    let s1 := dsIter k1 d f g
    let s2 := dsIter k2 s1.1 s1.2.1 s1.2.2.1
    s2.2.2.2.u * s1.2.2.2.v + s2.2.2.2.v * s1.2.2.2.r =
      (dsIter (k1 + k2) d f g).2.2.2.v := by
  have h := (dsIter_add_parts k1 k2 d f g).2.2.2
  rw [h]; rfl

private theorem dsIter_add_r (k1 k2 : Nat) (d f g : Int) :
    let s1 := dsIter k1 d f g
    let s2 := dsIter k2 s1.1 s1.2.1 s1.2.2.1
    s2.2.2.2.q * s1.2.2.2.v + s2.2.2.2.r * s1.2.2.2.r =
      (dsIter (k1 + k2) d f g).2.2.2.r := by
  have h := (dsIter_add_parts k1 k2 d f g).2.2.2
  rw [h]; rfl

private theorem dsIter_mat_apply (k : Nat) (d f g : Int) (hf : f % 2 = 1) :
    let s := dsIter k d f g
    s.2.2.2.u * f + s.2.2.2.v * g = 2 ^ k * s.2.1 ∧
    s.2.2.2.q * f + s.2.2.2.r * g = 2 ^ k * s.2.2.1 := by
  have h := (divstep2_iter_invariant k d f g hf).2.2
  generalize hs : divstep2Iter k d f g = s at h
  rw [(dsIter_def k d f g).trans hs]
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private theorem dsIter_bounds3 (k : Nat) (d f g : Int) (hf : f % 2 = 1)
    (hfb : -(2 ^ 255 : Int) < f ∧ f < 2 ^ 255) (hgb : -(2 ^ 255 : Int) < g ∧ g < 2 ^ 255) :
    let s := dsIter k d f g
    s.2.1 % 2 = 1 ∧ (-(2 ^ 255 : Int) < s.2.1 ∧ s.2.1 < 2 ^ 255) ∧
    (-(2 ^ 255 : Int) < s.2.2.1 ∧ s.2.2.1 < 2 ^ 255) ∧
    -(d.natAbs : Int) - 2 * k ≤ s.1 ∧ s.1 ≤ (d.natAbs : Int) + 2 * k := by
  have h := divstep2Iter_bounds3 k d f g hf hfb hgb
  generalize hs : divstep2Iter k d f g = s at h
  rw [(dsIter_def k d f g).trans hs]
  rcases s with ⟨d', f', g', M⟩
  exact h

private theorem dsIter_3core_fits_at (z : Nat) (hz : z % p25519 ≠ 0) (i m : Nat)
    (hi : i < 19) (him : i ≤ m) (hm : m ≤ 19) :
    let n := min ((19 - i) / 2 + 2) 8
    let s := dsIter (30 * m) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
    (-(2 ^ (32 * n + 31) : Int) ≤ s.2.1 ∧ s.2.1 < (2 ^ (32 * n + 31) : Int)) ∧
    (-(2 ^ (32 * n + 31) : Int) ≤ s.2.2.1 ∧ s.2.2.1 < (2 ^ (32 * n + 31) : Int)) := by
  have h := divstep2Iter_3core_fits_at z hz i m hi him hm
  generalize hs : divstep2Iter (30 * m) 1 (p25519 : Int) ((z % p25519 : Nat) : Int) = s at h
  rw [(dsIter_def ..).trans hs]
  exact h

private theorem dsIter_590_converges (z : Nat) (hz : z % p25519 ≠ 0) :
    let s := dsIter 590 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
    (s.2.1 = 1 ∨ s.2.1 = -1) ∧ s.2.2.1 = 0 := by
  have hAux : ∀ (s : Int × Int × Int × DivstepMat),
      divstep2Iter safeGcdSteps590 1 (p25519 : Int) ((z % p25519 : Nat) : Int) = s →
      (s.2.1 = 1 ∨ s.2.1 = -1) ∧ s.2.2.1 = 0 := fun ⟨a, b, c, M⟩ hs =>
    divstep2_590_converges z hz a b c M hs
  exact hAux (dsIter 590 1 (p25519 : Int) ((z % p25519 : Nat) : Int))
    (dsIter_def safeGcdSteps590 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).symm

private theorem dsIter_zero_g (k : Nat) (d f : Int) (hf : f % 2 = 1) :
    dsIter k d f 0 = (d + 2 * k, f, 0, ⟨2 ^ k, 0, 0, 1⟩) := by
  rw [dsIter_def]; exact divstep2Iter_zero_g k d f hf

private theorem c1_sg_round_full_exec_ds {im : Imem} {c : BioCoreState} {rem : Nat}
    {m d f g : Int} {f0' g0' : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0f30#32) (hsp : c.regs.X2 = 0x0f9c#32)
    (hRemPos : 1 ≤ rem) (hRemLe : rem ≤ 19)
    (hIterMem : im.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = BitVec.ofNat 32 (rem + 1))
    (hd : -(2 * m + 1) = d) (hmEq : c.regs.X10 = BitVec.ofInt 32 m)
    (hmlo : -(2 ^ 30 : Int) + 30 ≤ m) (hmhi : m ≤ (2 ^ 30 : Int) - 30)
    (hf0 : (c.regs.X11.toNat : Int) % (2 ^ 30 : Int) = f % (2 ^ 30 : Int))
    (hg0 : (c.regs.X12.toNat : Int) % (2 ^ 30 : Int) = g % (2 ^ 30 : Int)) :
    let res := dsIter 30 d f g
    ∃ (m' : Int) (c' : BioCoreState) (im' : Imem),
      CoreExec c1Img 1 (c1SgRoundFullEvs (BitVec.ofInt 32 res.2.2.2.u)
        (BitVec.ofInt 32 res.2.2.2.v) (BitVec.ofInt 32 res.2.2.2.q)
        (BitVec.ofInt 32 res.2.2.2.r) f0' g0') c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0f30#32 ∧ c'.regs.X2 = 0x0f9c#32 ∧
      im'.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = BitVec.ofNat 32 rem ∧
      -(2 * m' + 1) = res.1 ∧ c'.regs.X10 = BitVec.ofInt 32 m' ∧
      c'.regs.X11 = f0' ∧ c'.regs.X12 = g0' ∧
      (BitVec.ofInt 32 res.2.2.2.u).toInt = res.2.2.2.u ∧
      (BitVec.ofInt 32 res.2.2.2.v).toInt = res.2.2.2.v ∧
      (BitVec.ofInt 32 res.2.2.2.q).toInt = res.2.2.2.q ∧
      (BitVec.ofInt 32 res.2.2.2.r).toInt = res.2.2.2.r ∧
      res.2.2.2.u.natAbs + res.2.2.2.v.natAbs ≤ 2 ^ 30 ∧
      res.2.2.2.q.natAbs + res.2.2.2.r.natAbs ≤ 2 ^ 30 := by
  subst hd
  with_reducible
    have h := @c1_sg_round_full_exec im c rem m f g f0' g0' hload hnt hnp hpc hsp
      hRemPos hRemLe hIterMem hmEq hmlo hmhi hf0 hg0
  generalize hres : divstep2Iter 30 (-(2 * m + 1)) f g = res at h
  rw [(dsIter_def 30 (-(2 * m + 1)) f g).trans hres]
  rcases res with ⟨d', f', g', mat⟩
  exact ⟨_, h⟩

private theorem c1_sg_round_last_exec_ds {im : Imem} {c : BioCoreState}
    {m d f g : Int}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0f30#32) (hsp : c.regs.X2 = 0x0f9c#32)
    (hIterMem : im.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = 1#32)
    (hd : -(2 * m + 1) = d) (hmEq : c.regs.X10 = BitVec.ofInt 32 m)
    (hmlo : -(2 ^ 30 : Int) + 20 ≤ m) (hmhi : m ≤ (2 ^ 30 : Int) - 20)
    (hf0 : (c.regs.X11.toNat : Int) % (2 ^ 20 : Int) = f % (2 ^ 20 : Int))
    (hg0 : (c.regs.X12.toNat : Int) % (2 ^ 20 : Int) = g % (2 ^ 20 : Int)) :
    let res := dsIter 20 d f g
    ∃ (c' : BioCoreState) (im' : Imem),
      CoreExec c1Img 1 (c1SgRoundLastEvs (BitVec.ofInt 32 res.2.2.2.u)
        (BitVec.ofInt 32 res.2.2.2.v)) c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0f58#32 ∧ c'.regs.X2 = 0x0f9c#32 ∧
      (BitVec.ofInt 32 res.2.2.2.u).toInt = res.2.2.2.u ∧
      (BitVec.ofInt 32 res.2.2.2.v).toInt = res.2.2.2.v ∧
      res.2.2.2.u.natAbs + res.2.2.2.v.natAbs ≤ 2 ^ 20 := by
  subst hd
  have h := c1_sg_round_last_exec hload hnt hnp hpc hsp hIterMem hmEq hmlo hmhi hf0 hg0
  generalize hres : divstep2Iter 20 (-(2 * m + 1)) f g = res at h
  rw [(dsIter_def 20 (-(2 * m + 1)) f g).trans hres]
  rcases res with ⟨d', f', g', mat⟩
  obtain ⟨c', im', h1, h2, h3, h4, h5, h6, _, h8, h9, h10⟩ := h
  exact ⟨c', im', h1, h2, h3, h4, h5, h6, h8, h9, h10⟩

private theorem sg_step01_nonzero
    {z : Nat} (hz : z % p25519 ≠ 0) {x2Fin : List (BitVec 32)} {clk0 : BitVec 30}
    (i : Nat) (hi : i < 19) (m : Int) (ca0 ca1 : BioCoreState) (ima0 ima1 : Imem)
    (hld0a : c0Img.Loaded ima0) (hld1a : c1Img.Loaded ima1)
    (ht0a : ca0.trapped = false) (hp0a : ca0.pendingWb = none)
    (hpc0a : ca0.pc = 0x0e50#32) (hsp0a : ca0.regs.X2 = 0x0f4c#32)
    (hX2a : readWords ima0 (0x0f4c#32 + 32#32) 8 = x2Fin)
    (hCyca : ima0.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) = 0#2 ++ clk0)
    (hIt0a : ima0.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = BitVec.ofNat 32 (20 - i))
    (hFa : limbsSigned (readWords ima0 (0x0f4c#32 + 64#32)
      ((if i = 0 then 8 else min ((20 - i) / 2 + 2) 8) + 1)) =
      (dsIter (30 * i) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).2.1)
    (hGa : limbsSigned (readWords ima0 (0x0f4c#32 + 100#32)
      ((if i = 0 then 8 else min ((20 - i) / 2 + 2) 8) + 1)) =
      (dsIter (30 * i) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).2.2.1)
    (ht1a : ca1.trapped = false) (hp1a : ca1.pendingWb = none)
    (hpc1a : ca1.pc = 0x0f30#32) (hsp1a : ca1.regs.X2 = 0x0f9c#32)
    (hIt1a : ima1.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = BitVec.ofNat 32 (20 - i))
    (hmEq : -(2 * m + 1) = (dsIter (30 * i) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).1)
    (hX10a : ca1.regs.X10 = BitVec.ofInt 32 m)
    (hX11a : (ca1.regs.X11.toNat : Int) % (2 ^ 30 : Int) =
      (dsIter (30 * i) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).2.1 % (2 ^ 30 : Int))
    (hX12a : (ca1.regs.X12.toNat : Int) % (2 ^ 30 : Int) =
      (dsIter (30 * i) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).2.2.1 % (2 ^ 30 : Int)) :
    let nCur := min ((19 - i) / 2 + 2) 8
    let stCur := dsIter (30 * i) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
    let stNext := dsIter (30 * (i + 1)) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
    let stepRes := dsIter 30 stCur.1 stCur.2.1 stCur.2.2.1
    ∃ (s : SgFullRoundData) (m' : Int) (cb0 cb1 : BioCoreState) (imb0 imb1 : Imem),
      s.u.toInt = stepRes.2.2.2.u ∧ s.v.toInt = stepRes.2.2.2.v ∧
      s.q.toInt = stepRes.2.2.2.q ∧ s.r.toInt = stepRes.2.2.2.r ∧
      s.u.toInt.natAbs + s.v.toInt.natAbs ≤ 2 ^ 30 ∧
      s.q.toInt.natAbs + s.r.toInt.natAbs ≤ 2 ^ 30 ∧
      CoreExec c0Img 0 (c0SgRoundFullEvs (19 - i) s.u s.v s.q s.r s.f0' s.g0') ca0 ima0 cb0 imb0 ∧
      CoreExec c1Img 1 (c1SgRoundFullEvs s.u s.v s.q s.r s.f0' s.g0') ca1 ima1 cb1 imb1 ∧
      c0Img.Loaded imb0 ∧ c1Img.Loaded imb1 ∧
      cb0.trapped = false ∧ cb0.pendingWb = none ∧ cb0.pc = 0x0e50#32 ∧ cb0.regs.X2 = 0x0f4c#32 ∧
      readWords imb0 (0x0f4c#32 + 32#32) 8 = x2Fin ∧
      imb0.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) = 0#2 ++ clk0 ∧
      imb0.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - i) ∧
      limbsSigned (readWords imb0 (0x0f4c#32 + 64#32) (nCur + 1)) = stNext.2.1 ∧
      limbsSigned (readWords imb0 (0x0f4c#32 + 100#32) (nCur + 1)) = stNext.2.2.1 ∧
      cb1.trapped = false ∧ cb1.pendingWb = none ∧ cb1.pc = 0x0f30#32 ∧ cb1.regs.X2 = 0x0f9c#32 ∧
      imb1.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = BitVec.ofNat 32 (19 - i) ∧
      -(2 * m' + 1) = stNext.1 ∧ cb1.regs.X10 = BitVec.ofInt 32 m' ∧
      (cb1.regs.X11.toNat : Int) % (2 ^ 30 : Int) = stNext.2.1 % (2 ^ 30 : Int) ∧
      (cb1.regs.X12.toNat : Int) % (2 ^ 30 : Int) = stNext.2.2.1 % (2 ^ 30 : Int) := by
  let nPrev := if i = 0 then 8 else min ((20 - i) / 2 + 2) 8
  let nCur := min ((19 - i) / 2 + 2) 8
  let stCur := dsIter (30 * i) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
  let stNext := dsIter (30 * (i + 1)) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
  let stepRes := dsIter 30 stCur.1 stCur.2.1 stCur.2.2.1
  have hParts := dsIter_add_parts (30 * i) 30 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
  rw [show 30 * i + 30 = 30 * (i + 1) by omega] at hParts
  have hNextD : stNext.1 = stepRes.1 := hParts.1
  have hNextF : stNext.2.1 = stepRes.2.1 := hParts.2.1
  have hNextG : stNext.2.2.1 = stepRes.2.2.1 := hParts.2.2.1
  have hBndCur := dsIter_bounds3 (30 * i) 1 (p25519 : Int) ((z % p25519 : Nat) : Int) rfl
    ⟨by have := p25519_pos3; omega, by unfold p25519; omega⟩
    ⟨by omega, by have := Nat.mod_lt z p25519_pos3; unfold p25519 at this ⊢; omega⟩
  have hMatApp := dsIter_mat_apply 30 stCur.1 stCur.2.1 stCur.2.2.1 hBndCur.1
  have hFdivF : (stepRes.2.2.2.u * stCur.2.1 + stepRes.2.2.2.v * stCur.2.2.1).fdiv (2 ^ 30) =
      stNext.2.1 := by
    rw [hMatApp.1, Int.mul_fdiv_cancel_left _ (by decide), hNextF]
  have hFdivG : (stepRes.2.2.2.q * stCur.2.1 + stepRes.2.2.2.r * stCur.2.2.1).fdiv (2 ^ 30) =
      stNext.2.2.1 := by
    rw [hMatApp.2, Int.mul_fdiv_cancel_left _ (by decide), hNextG]
  have hTdivF : (stepRes.2.2.2.u * stCur.2.1 + stepRes.2.2.2.v * stCur.2.2.1) / (2 ^ 30) =
      stNext.2.1 := by
    rw [hMatApp.1, Int.mul_ediv_cancel_left _ (by decide), hNextF]
  have hTdivG : (stepRes.2.2.2.q * stCur.2.1 + stepRes.2.2.2.r * stCur.2.2.1) / (2 ^ 30) =
      stNext.2.2.1 := by
    rw [hMatApp.2, Int.mul_ediv_cancel_left _ (by decide), hNextG]
  have hLeN : nCur ≤ nPrev := by dsimp only [nCur, nPrev]; split <;> omega
  have hFitCur := dsIter_3core_fits_at z hz i i hi (Nat.le_refl i) (by omega)
  have hFitNext := dsIter_3core_fits_at z hz i (i + 1) hi (by omega) (by omega)
  have hFCur : limbsSigned (readWords ima0 (0x0f4c#32 + 64#32) (nCur + 1)) = stCur.2.1 := by
    rw [← readWords_take_eq ima0 (0x0f4c#32 + 64#32) (nPrev + 1) (nCur + 1) (by omega)]
    exact (limbsSigned_take_eq (n := nCur) (by rw [readWords_length]; omega)
      (by rw [hFa, show 32 * (nCur + 1) - 1 = 32 * nCur + 31 by omega]; exact hFitCur.1.1)
      (by
        rw [hFa, show 32 * (nCur + 1) - 1 = 32 * nCur + 31 by omega]
        exact hFitCur.1.2)).trans hFa
  have hGCur : limbsSigned (readWords ima0 (0x0f4c#32 + 100#32) (nCur + 1)) = stCur.2.2.1 := by
    rw [← readWords_take_eq ima0 (0x0f4c#32 + 100#32) (nPrev + 1) (nCur + 1) (by omega)]
    exact (limbsSigned_take_eq (n := nCur) (by rw [readWords_length]; omega)
      (by rw [hGa, show 32 * (nCur + 1) - 1 = 32 * nCur + 31 by omega]; exact hFitCur.2.1)
      (by
        rw [hGa, show 32 * (nCur + 1) - 1 = 32 * nCur + 31 by omega]
        exact hFitCur.2.2)).trans hGa
  have hmLo : -(2 ^ 30 : Int) + 30 ≤ m := by have := hBndCur.2.2.2.1; omega
  have hmHi : m ≤ (2 ^ 30 : Int) - 30 := by have := hBndCur.2.2.2.2; omega
  let uBv := BitVec.ofInt 32 stepRes.2.2.2.u
  let vBv := BitVec.ofInt 32 stepRes.2.2.2.v
  let qBv := BitVec.ofInt 32 stepRes.2.2.2.q
  let rBv := BitVec.ofInt 32 stepRes.2.2.2.r
  have hC1Dum := c1_sg_round_full_exec_ds (c := ca1) (im := ima1) (rem := 19 - i)
    (m := m) (d := stCur.1) (f := stCur.2.1) (g := stCur.2.2.1) (f0' := 0#32) (g0' := 0#32)
    hld1a ht1a hp1a hpc1a hsp1a (by omega) (by omega)
    (by rwa [show 19 - i + 1 = 20 - i by omega]) hmEq hX10a hmLo hmHi hX11a hX12a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, huI, hvI, hqI, hrI, huvB, hqrB⟩ := hC1Dum
  have huvBv : uBv.toInt.natAbs + vBv.toInt.natAbs ≤ 2 ^ 30 := by
    change uBv.toInt.natAbs + vBv.toInt.natAbs ≤ 2 ^ 30; rw [huI, hvI]; exact huvB
  have hqrBv : qBv.toInt.natAbs + rBv.toInt.natAbs ≤ 2 ^ 30 := by
    change qBv.toInt.natAbs + rBv.toInt.natAbs ≤ 2 ^ 30; rw [hqI, hrI]; exact hqrB
  obtain ⟨f0', g0', cb0, imb0, hf0Eq, hg0Eq, he0, hld0b, ht0b, hp0b, hpc0b, hsp0b,
    hX2b, hCycb, hIt0b, hFb, hGb⟩ :=
    c0_sg_round_full_exec (c := ca0) (im := ima0) (rem := 19 - i)
      (u := uBv) (v := vBv) (q := qBv) (r := rBv)
      hld0a ht0a hp0a hpc0a hsp0a (by omega) (by omega)
      (by rwa [show 19 - i + 1 = 20 - i by omega]) huvBv hqrBv
      (by rw [hFCur, hGCur, huI, hvI, hFdivF]; exact hFitNext.1)
      (by rw [hFCur, hGCur, hqI, hrI, hFdivG]; exact hFitNext.2)
  rw [hFCur, hGCur, huI, hvI, hTdivF] at hf0Eq
  rw [hFCur, hGCur, hqI, hrI, hTdivG] at hg0Eq
  rw [hFCur, hGCur, huI, hvI, hFdivF] at hFb
  rw [hFCur, hGCur, hqI, hrI, hFdivG] at hGb
  have hC1Real := c1_sg_round_full_exec_ds (c := ca1) (im := ima1) (rem := 19 - i)
    (m := m) (d := stCur.1) (f := stCur.2.1) (g := stCur.2.2.1) (f0' := f0') (g0' := g0')
    hld1a ht1a hp1a hpc1a hsp1a (by omega) (by omega)
    (by rwa [show 19 - i + 1 = 20 - i by omega]) hmEq hX10a hmLo hmHi hX11a hX12a
  obtain ⟨m', cb1, imb1, he1, hld1b, ht1b, hp1b, hpc1b, hsp1b, hIt1b, hd1Eq, hm1Eq,
    hx11b, hx12b, _, _, _, _, _, _⟩ := hC1Real
  have hf0Mod30 : (f0'.toNat : Int) % (2 ^ 30 : Int) = stNext.2.1 % (2 ^ 30 : Int) := by
    rw [hf0Eq]
    have h32 : (2 ^ 32 : Int) = 2 ^ 30 * 4 := by decide
    have hDiv : stNext.2.1 = stNext.2.1 % (2 ^ 32 : Int) + (2 ^ 32 : Int) *
      (stNext.2.1 / 2 ^ 32) := by
      omega
    conv => rhs; rw [hDiv, h32, Int.mul_assoc, Int.add_mul_emod_self_left]
    rfl
  have hg0Mod30 : (g0'.toNat : Int) % (2 ^ 30 : Int) = stNext.2.2.1 % (2 ^ 30 : Int) := by
    rw [hg0Eq]
    have h32 : (2 ^ 32 : Int) = 2 ^ 30 * 4 := by decide
    have hDiv : stNext.2.2.1 = stNext.2.2.1 % (2 ^ 32 : Int) + (2 ^ 32 : Int) *
      (stNext.2.2.1 / 2 ^ 32) := by
      omega
    conv => rhs; rw [hDiv, h32, Int.mul_assoc, Int.add_mul_emod_self_left]
    rfl
  exact ⟨⟨uBv, vBv, qBv, rBv, f0', g0'⟩, m', cb0, cb1, imb0, imb1, huI, hvI, hqI, hrI,
    huvBv, hqrBv, he0, he1, hld0b, hld1b, ht0b, hp0b, hpc0b, hsp0b,
    hX2b.trans hX2a, hCycb.trans hCyca, hIt0b, hFb, hGb, ht1b, hp1b, hpc1b, hsp1b, hIt1b,
    hd1Eq.trans hNextD.symm, hm1Eq, by rw [hx11b]; exact hf0Mod30, by rw [hx12b]; exact hg0Mod30⟩

private theorem sg_c2_pairs_nonzero
    {z : Nat} {sgFull : Fin 19 → SgFullRoundData} {c2 : BioCoreState} {im2 : Imem}
    (hld2 : c2Img.Loaded im2) (ht2 : c2.trapped = false) (hp2 : c2.pendingWb = none)
    (hpc2 : c2.pc = 0x0d98#32) (hsp2 : c2.regs.X2 = 0x0f78#32)
    (hD2 : limbs32Val (readWords im2 0x0f78#32 8) = 0)
    (hE2 : limbs32Val (readWords im2 (0x0f78#32 + 32#32) 8) = inv2_590)
    (hBd2 : sgDeBound (limbs32Val (readWords im2 0x0f78#32 8)))
    (hBe2 : sgDeBound (limbs32Val (readWords im2 (0x0f78#32 + 32#32) 8)))
    (hIt2 : im2.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = 10#32)
    (hMats19 : ∀ j : Fin 19,
      let stJ := dsIter (30 * j.1) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
      let stepJ := dsIter 30 stJ.1 stJ.2.1 stJ.2.2.1
      (sgFull j).u.toInt = stepJ.2.2.2.u ∧ (sgFull j).v.toInt = stepJ.2.2.2.v ∧
      (sgFull j).q.toInt = stepJ.2.2.2.q ∧ (sgFull j).r.toInt = stepJ.2.2.2.r ∧
      (sgFull j).u.toInt.natAbs + (sgFull j).v.toInt.natAbs ≤ 2 ^ 30 ∧
      (sgFull j).q.toInt.natAbs + (sgFull j).r.toInt.natAbs ≤ 2 ^ 30) :
    ∀ p (hp : p ≤ 9),
      let stP := dsIter (60 * p) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
      ∃ (ca2 : BioCoreState) (ima2 : Imem),
        CoreExec c2Img 2 (List.ofFn fun j : Fin p =>
          let s0 := sgFull ⟨2 * j.1, by omega⟩
          let s1 := sgFull ⟨2 * j.1 + 1, by omega⟩
          c2SgPairFullEvs s0.u s0.v s0.q s0.r s1.u s1.v s1.q s1.r).flatten c2 im2 ca2 ima2 ∧
        c2Img.Loaded ima2 ∧ ca2.trapped = false ∧ ca2.pendingWb = none ∧
        ca2.pc = 0x0d98#32 ∧ ca2.regs.X2 = 0x0f78#32 ∧
        ima2.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 (10 - p) ∧
        (limbs32Val (readWords ima2 0x0f78#32 8) : Int) % (p25519 : Int) =
          (stP.2.2.2.v * (inv2_590 : Int)) % (p25519 : Int) ∧
        (limbs32Val (readWords ima2 (0x0f78#32 + 32#32) 8) : Int) % (p25519 : Int) =
          (stP.2.2.2.r * (inv2_590 : Int)) % (p25519 : Int) ∧
        sgDeBound (limbs32Val (readWords ima2 0x0f78#32 8)) ∧
        sgDeBound (limbs32Val (readWords ima2 (0x0f78#32 + 32#32) 8)) := by
  intro p
  induction p with
  | zero =>
    intro _
    refine ⟨c2, im2, .nil _ _, hld2, ht2, hp2, hpc2, hsp2, hIt2,
      by rw [hD2, Nat.mul_zero, dsIter_zero]; simp [DivstepMat.id],
      by rw [hE2, Nat.mul_zero, dsIter_zero]; simp [DivstepMat.id], hBd2, hBe2⟩
  | succ q ih =>
    intro hqLe
    obtain ⟨ca2, ima2, he2A, hld2A, ht2A, hp2A, hpc2A, hsp2A, hIt2A, hDA, hEA, hBdA, hBeA⟩ :=
      ih (by omega)
    let s0 := sgFull ⟨2 * q, by omega⟩
    let s1 := sgFull ⟨2 * q + 1, by omega⟩
    have hm0 := hMats19 ⟨2 * q, by omega⟩
    have hm1 := hMats19 ⟨2 * q + 1, by omega⟩
    obtain ⟨cb2, imb2, he2B, hld2B, ht2B, hp2B, hpc2B, hsp2B, hIt2B, hDB, hEB, hBdB, hBeB⟩ :=
      c2_sg_pair_full_exec (c := ca2) (im := ima2) (rem := 9 - q)
        (u0 := s0.u) (v0 := s0.v) (q0 := s0.q) (r0 := s0.r)
        (u1 := s1.u) (v1 := s1.v) (q1 := s1.q) (r1 := s1.r)
        hld2A ht2A hp2A hpc2A hsp2A (by omega) (by omega)
        (by rwa [show 9 - q + 1 = 10 - q by omega])
        hm0.2.2.2.2.1 hm0.2.2.2.2.2 hm1.2.2.2.2.1 hm1.2.2.2.2.2 hBdA hBeA
    have hModD1 : ((sgUpdateDe s0.u.toInt s0.v.toInt (limbs32Val (readWords ima2 0x0f78#32 8))
        (limbs32Val (readWords ima2 (0x0f78#32 + 32#32) 8))).toNat : Int) % (p25519 : Int) =
        ((dsIter (60 * q + 30) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).2.2.2.v *
          (inv2_590 : Int)) % (p25519 : Int) := by
      have hnn := (sgUpdateDe_no_overflow_and_preserves_bound s0.u.toInt s0.v.toInt _ _
        hBdA hBeA hm0.2.2.2.2.1).1
      rw [Int.toNat_of_nonneg (Int.le_of_lt hnn), sg_de_step_mod hDA hEA, hm0.1, hm0.2.1]
      refine congrArg (fun x : Int => (x * (inv2_590 : Int)) % (p25519 : Int)) ?_
      rw [show 30 * (2 * q) = 60 * q by omega]
      exact dsIter_add_v (60 * q) 30 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
    have hModE1 : ((sgUpdateDe s0.q.toInt s0.r.toInt (limbs32Val (readWords ima2 0x0f78#32 8))
        (limbs32Val (readWords ima2 (0x0f78#32 + 32#32) 8))).toNat : Int) % (p25519 : Int) =
        ((dsIter (60 * q + 30) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).2.2.2.r *
          (inv2_590 : Int)) % (p25519 : Int) := by
      have hnn := (sgUpdateDe_no_overflow_and_preserves_bound s0.q.toInt s0.r.toInt _ _
        hBdA hBeA hm0.2.2.2.2.2).1
      rw [Int.toNat_of_nonneg (Int.le_of_lt hnn), sg_de_step_mod hDA hEA, hm0.2.2.1, hm0.2.2.2.1]
      refine congrArg (fun x : Int => (x * (inv2_590 : Int)) % (p25519 : Int)) ?_
      rw [show 30 * (2 * q) = 60 * q by omega]
      exact dsIter_add_r (60 * q) 30 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
    have hModD2 : (limbs32Val (readWords imb2 0x0f78#32 8) : Int) % (p25519 : Int) =
        ((dsIter (60 * (q + 1)) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).2.2.2.v *
          (inv2_590 : Int)) % (p25519 : Int) := by
      rw [hDB, sg_de_step_mod hModD1 hModE1, hm1.1, hm1.2.1]
      refine congrArg (fun x : Int => (x * (inv2_590 : Int)) % (p25519 : Int)) ?_
      rw [show 30 * (2 * q + 1) = 60 * q + 30 by omega,
        show 60 * (q + 1) = (60 * q + 30) + 30 by omega]
      exact dsIter_add_v (60 * q + 30) 30 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
    have hModE2 : (limbs32Val (readWords imb2 (0x0f78#32 + 32#32) 8) : Int) % (p25519 : Int) =
        ((dsIter (60 * (q + 1)) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).2.2.2.r *
          (inv2_590 : Int)) % (p25519 : Int) := by
      rw [hEB, sg_de_step_mod hModD1 hModE1, hm1.2.2.1, hm1.2.2.2.1]
      refine congrArg (fun x : Int => (x * (inv2_590 : Int)) % (p25519 : Int)) ?_
      rw [show 30 * (2 * q + 1) = 60 * q + 30 by omega,
        show 60 * (q + 1) = (60 * q + 30) + 30 by omega]
      exact dsIter_add_r (60 * q + 30) 30 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
    refine ⟨cb2, imb2, ?_, hld2B, ht2B, hp2B, hpc2B, hsp2B,
      by rwa [show 10 - (q + 1) = 9 - q by omega], hModD2, hModE2, hBdB, hBeB⟩
    rw [ofFn_succ_append, List.flatten_append, List.flatten_singleton]
    exact he2A.trans he2B

public theorem sg_19_rounds_nonzero
    {z : Nat} (hz : z % p25519 ≠ 0) {x2Fin : List (BitVec 32)} {clk0 : BitVec 30}
    {c0 c1 c2 : BioCoreState} {im0 im1 im2 : Imem}
    (hld0 : c0Img.Loaded im0) (hld1 : c1Img.Loaded im1) (hld2 : c2Img.Loaded im2)
    (ht0 : c0.trapped = false) (hp0 : c0.pendingWb = none)
    (hpc0 : c0.pc = 0x0e50#32) (hsp0 : c0.regs.X2 = 0x0f4c#32)
    (hX2_0 : readWords im0 (0x0f4c#32 + 32#32) 8 = x2Fin)
    (hCyc0 : im0.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) = 0#2 ++ clk0)
    (hIt0 : im0.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = 20#32)
    (hF0 : limbsSigned (readWords im0 (0x0f4c#32 + 64#32) 9) = (p25519 : Int))
    (hG0 : limbsSigned (readWords im0 (0x0f4c#32 + 100#32) 9) = ((z % p25519 : Nat) : Int))
    (ht1 : c1.trapped = false) (hp1 : c1.pendingWb = none)
    (hpc1 : c1.pc = 0x0f30#32) (hsp1 : c1.regs.X2 = 0x0f9c#32)
    (hIt1 : im1.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = 20#32)
    (hM1 : c1.regs.X10 = BitVec.ofInt 32 (-1))
    (hF0_1 : c1.regs.X11 = BitVec.ofInt 32 (-19))
    (hG0_1 : (c1.regs.X12.toNat : Int) % (2 ^ 30 : Int) =
      ((z % p25519 : Nat) : Int) % (2 ^ 30 : Int))
    (ht2 : c2.trapped = false) (hp2 : c2.pendingWb = none)
    (hpc2 : c2.pc = 0x0d98#32) (hsp2 : c2.regs.X2 = 0x0f78#32)
    (hD2 : limbs32Val (readWords im2 0x0f78#32 8) = 0)
    (hE2 : limbs32Val (readWords im2 (0x0f78#32 + 32#32) 8) = inv2_590)
    (hBd2 : sgDeBound (limbs32Val (readWords im2 0x0f78#32 8)))
    (hBe2 : sgDeBound (limbs32Val (readWords im2 (0x0f78#32 + 32#32) 8)))
    (hIt2 : im2.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = 10#32) :
    ∃ (sgFull : Fin 19 → SgFullRoundData) (uLast vLast fSign : BitVec 32)
      (c0' c1' c2' : BioCoreState) (im0' im1' im2' : Imem),
      CoreExec c0Img 0
        ((List.ofFn fun i : Fin 19 =>
          let s := sgFull i
          c0SgRoundFullEvs (19 - i.1) s.u s.v s.q s.r s.f0' s.g0').flatten ++
          c0SgRoundLastEvs uLast vLast fSign) c0 im0 c0' im0' ∧
      CoreExec c1Img 1
        ((List.ofFn fun i : Fin 19 =>
          let s := sgFull i
          c1SgRoundFullEvs s.u s.v s.q s.r s.f0' s.g0').flatten ++
          c1SgRoundLastEvs uLast vLast) c1 im1 c1' im1' ∧
      CoreExec c2Img 2
        ((List.ofFn fun p : Fin 9 =>
          let s0 := sgFull ⟨2 * p.1, by omega⟩
          let s1 := sgFull ⟨2 * p.1 + 1, by omega⟩
          c2SgPairFullEvs s0.u s0.v s0.q s0.r s1.u s1.v s1.q s1.r).flatten ++
          let s18 := sgFull ⟨18, by decide⟩
          c2SgPairLastEvs s18.u s18.v s18.q s18.r uLast vLast) c2 im2 c2' im2' ∧
      c0Img.Loaded im0' ∧ c1Img.Loaded im1' ∧ c2Img.Loaded im2' ∧
      c0'.trapped = false ∧ c0'.pendingWb = none ∧ c0'.pc = 0x0ecc#32 ∧ c0'.regs.X2 = 0x0f6c#32 ∧
      readWords im0' 0x0f6c#32 8 = x2Fin ∧
      im0'.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) = 0#2 ++ clk0 ∧
      c1'.trapped = false ∧ c1'.pendingWb = none ∧ c1'.pc = 0x0f58#32 ∧
      c2'.trapped = false ∧ c2'.pendingWb = none ∧ c2'.pc = 0x0dd4#32 ∧ c2'.regs.X2 = 0x0f78#32 ∧
      ((limbs32Val (readWords im2' 0x0f78#32 8) % p25519 : Nat) : Int) % (p25519 : Int) =
        ((divstep2Iter 590 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).2.2.2.v *
          (inv2_590 : Int)) %
          (p25519 : Int) ∧
      (fSign.toInt < 0 ↔
        (divstep2Iter 590 1 (p25519 : Int) ((z % p25519 : Nat) : Int)).2.1 < 0) := by
  have hF0Mod : ((BitVec.ofInt 32 (-19)).toNat : Int) % (2 ^ 30 : Int) =
      (p25519 : Int) % (2 ^ 30 : Int) := by decide
  have hIter01 : ∀ k (hk : k ≤ 19),
      let nPrev := if k = 0 then 8 else min ((20 - k) / 2 + 2) 8
      let stCur := dsIter (30 * k) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
      ∃ (sgPre : Fin k → SgFullRoundData) (m : Int) (ca0 ca1 : BioCoreState) (ima0 ima1 : Imem),
        (∀ j : Fin k,
          let stJ := dsIter (30 * j.1) 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
          let stepJ := dsIter 30 stJ.1 stJ.2.1 stJ.2.2.1
          (sgPre j).u.toInt = stepJ.2.2.2.u ∧ (sgPre j).v.toInt = stepJ.2.2.2.v ∧
          (sgPre j).q.toInt = stepJ.2.2.2.q ∧ (sgPre j).r.toInt = stepJ.2.2.2.r ∧
          (sgPre j).u.toInt.natAbs + (sgPre j).v.toInt.natAbs ≤ 2 ^ 30 ∧
          (sgPre j).q.toInt.natAbs + (sgPre j).r.toInt.natAbs ≤ 2 ^ 30) ∧
        CoreExec c0Img 0 (List.ofFn fun j : Fin k =>
          let s := sgPre j
          c0SgRoundFullEvs (19 - j.1) s.u s.v s.q s.r s.f0' s.g0').flatten c0 im0 ca0 ima0 ∧
        CoreExec c1Img 1 (List.ofFn fun j : Fin k =>
          let s := sgPre j
          c1SgRoundFullEvs s.u s.v s.q s.r s.f0' s.g0').flatten c1 im1 ca1 ima1 ∧
        c0Img.Loaded ima0 ∧ c1Img.Loaded ima1 ∧
        ca0.trapped = false ∧ ca0.pendingWb = none ∧ ca0.pc = 0x0e50#32 ∧ ca0.regs.X2 = 0x0f4c#32 ∧
        readWords ima0 (0x0f4c#32 + 32#32) 8 = x2Fin ∧
        ima0.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) = 0#2 ++ clk0 ∧
        ima0.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = BitVec.ofNat 32 (20 - k) ∧
        limbsSigned (readWords ima0 (0x0f4c#32 + 64#32) (nPrev + 1)) = stCur.2.1 ∧
        limbsSigned (readWords ima0 (0x0f4c#32 + 100#32) (nPrev + 1)) = stCur.2.2.1 ∧
        ca1.trapped = false ∧ ca1.pendingWb = none ∧ ca1.pc = 0x0f30#32 ∧ ca1.regs.X2 = 0x0f9c#32 ∧
        ima1.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = BitVec.ofNat 32 (20 - k) ∧
        -(2 * m + 1) = stCur.1 ∧ ca1.regs.X10 = BitVec.ofInt 32 m ∧
        (ca1.regs.X11.toNat : Int) % (2 ^ 30 : Int) = stCur.2.1 % (2 ^ 30 : Int) ∧
        (ca1.regs.X12.toNat : Int) % (2 ^ 30 : Int) = stCur.2.2.1 % (2 ^ 30 : Int) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨(fun i => nomatch i), -1, c0, c1, im0, im1, (fun i => nomatch i), .nil _ _, .nil _ _,
        hld0, hld1, ht0, hp0, hpc0, hsp0, hX2_0, hCyc0, hIt0,
        by rw [Nat.mul_zero, dsIter_zero]; exact hF0,
        by rw [Nat.mul_zero, dsIter_zero]; exact hG0,
        ht1, hp1, hpc1, hsp1, hIt1,
        by rw [Nat.mul_zero, dsIter_zero]; rfl, hM1,
        by rw [Nat.mul_zero, dsIter_zero, hF0_1]; exact hF0Mod,
        by rw [Nat.mul_zero, dsIter_zero]; exact hG0_1⟩
    | succ r ih =>
      intro hrLe
      obtain ⟨sgPre, m, ca0, ca1, ima0, ima1, hMats, he0A, he1A, hld0A, hld1A,
        ht0A, hp0A, hpc0A, hsp0A, hX2A, hCycA, hIt0A, hFA, hGA,
        ht1A, hp1A, hpc1A, hsp1A, hIt1A, hmA, hX10A, hX11A, hX12A⟩ := ih (by omega)
      obtain ⟨sR, m', cb0, cb1, imb0, imb1, huR, hvR, hqR, hrR, huvR, hqrR, he0B, he1B,
        hld0B, hld1B, ht0B, hp0B, hpc0B, hsp0B, hX2B, hCycB, hIt0B, hFB, hGB,
        ht1B, hp1B, hpc1B, hsp1B, hIt1B, hmB, hX10B, hX11B, hX12B⟩ :=
        sg_step01_nonzero hz r (by omega) m ca0 ca1 ima0 ima1 hld0A hld1A ht0A hp0A hpc0A hsp0A
          hX2A hCycA hIt0A hFA hGA ht1A hp1A hpc1A hsp1A hIt1A hmA hX10A hX11A hX12A
      let sgPre' : Fin (r + 1) → SgFullRoundData := fun j =>
        if h : j.1 < r then sgPre ⟨j.1, h⟩ else sR
      refine ⟨sgPre', m', cb0, cb1, imb0, imb1, ?_, ?_, ?_, hld0B, hld1B,
        ht0B, hp0B, hpc0B, hsp0B, hX2B, hCycB,
        by rwa [show 20 - (r + 1) = 19 - r by omega],
        by
          simpa only [show r + 1 ≠ 0 by omega, ↓reduceIte,
            show 20 - (r + 1) = 19 - r by omega] using hFB,
        by
          simpa only [show r + 1 ≠ 0 by omega, ↓reduceIte,
            show 20 - (r + 1) = 19 - r by omega] using hGB,
        ht1B, hp1B, hpc1B, hsp1B, by rwa [show 20 - (r + 1) = 19 - r by omega],
        hmB, hX10B, hX11B, hX12B⟩
      · intro j
        dsimp only [sgPre']
        split
        · exact hMats _
        · rename_i hge
          have hEq : j.1 = r := by omega
          rw [hEq]; exact ⟨huR, hvR, hqR, hrR, huvR, hqrR⟩
      · rw [ofFn_succ_append, List.flatten_append, List.flatten_singleton]
        simp only [sgPre', Fin.is_lt, ↓reduceDIte, Nat.lt_irrefl]
        exact he0A.trans he0B
      · rw [ofFn_succ_append, List.flatten_append, List.flatten_singleton]
        simp only [sgPre', Fin.is_lt, ↓reduceDIte, Nat.lt_irrefl]
        exact he1A.trans he1B
  obtain ⟨sgFull, m19, c0_19, c1_19, im0_19, im1_19, hMats19, he0_19, he1_19,
    hld0_19, hld1_19, ht0_19, hp0_19, hpc0_19, hsp0_19, hX2_19, hCyc_19, hIt0_19, hF19, hG19,
    ht1_19, hp1_19, hpc1_19, hsp1_19, hIt1_19, hm19, hX10_19, hX11_19, hX12_19⟩ :=
    hIter01 19 (Nat.le_refl 19)
  rw [show 30 * 19 = 570 by decide] at hF19 hG19 hm19 hX11_19 hX12_19
  let st570 := dsIter 570 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
  let st590 := dsIter 590 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
  let step20 := dsIter 20 st570.1 st570.2.1 st570.2.2.1
  have hParts590 := dsIter_add_parts 570 20 1 (p25519 : Int) ((z % p25519 : Nat) : Int)
  have hBnd570 := dsIter_bounds3 570 1 (p25519 : Int) ((z % p25519 : Nat) : Int) rfl
    ⟨by have := p25519_pos3; omega, by unfold p25519; omega⟩
    ⟨by omega, by have := Nat.mod_lt z p25519_pos3; unfold p25519 at this ⊢; omega⟩
  have hInv20 := dsIter_mat_apply 20 st570.1 st570.2.1 st570.2.2.1 hBnd570.1
  have hX11_20 : (c1_19.regs.X11.toNat : Int) % (2 ^ 20 : Int) = st570.2.1 % (2 ^ 20 : Int) := by
    have h30 : (2 ^ 30 : Int) = 2 ^ 20 * 2 ^ 10 := by decide
    have h1 : (c1_19.regs.X11.toNat : Int) = (c1_19.regs.X11.toNat : Int) % (2 ^ 30 : Int) +
        (2 ^ 30 : Int) * ((c1_19.regs.X11.toNat : Int) / 2 ^ 30) := by omega
    have h2 : st570.2.1 = st570.2.1 % (2 ^ 30 : Int) + (2 ^ 30 : Int) * (st570.2.1 / 2 ^ 30) := by
      omega
    conv => lhs; rw [h1, h30, Int.mul_assoc, Int.add_mul_emod_self_left]
    conv => rhs; rw [h2, h30, Int.mul_assoc, Int.add_mul_emod_self_left]
    exact congrArg (· % (2 ^ 20 : Int)) hX11_19
  have hX12_20 : (c1_19.regs.X12.toNat : Int) % (2 ^ 20 : Int) = st570.2.2.1 % (2 ^ 20 : Int) := by
    have h30 : (2 ^ 30 : Int) = 2 ^ 20 * 2 ^ 10 := by decide
    have h1 : (c1_19.regs.X12.toNat : Int) = (c1_19.regs.X12.toNat : Int) % (2 ^ 30 : Int) +
        (2 ^ 30 : Int) * ((c1_19.regs.X12.toNat : Int) / 2 ^ 30) := by omega
    have h2 : st570.2.2.1 = st570.2.2.1 % (2 ^ 30 : Int) + (2 ^ 30 : Int) *
      (st570.2.2.1 / 2 ^ 30) := by
      omega
    conv => lhs; rw [h1, h30, Int.mul_assoc, Int.add_mul_emod_self_left]
    conv => rhs; rw [h2, h30, Int.mul_assoc, Int.add_mul_emod_self_left]
    exact congrArg (· % (2 ^ 20 : Int)) hX12_19
  have hC1Last := c1_sg_round_last_exec_ds (c := c1_19) (im := im1_19) (m := m19)
    (d := st570.1) (f := st570.2.1) (g := st570.2.2.1) hld1_19 ht1_19 hp1_19 hpc1_19 hsp1_19 hIt1_19
    hm19 hX10_19 (by have := hBnd570.2.2.2.1; omega) (by have := hBnd570.2.2.2.2; omega)
    hX11_20 hX12_20
  obtain ⟨c1End, im1End, he1Last, hld1End, ht1End, hp1End, hpc1End, _, hu20I, hv20I, huv20B⟩ :=
    hC1Last
  let uLast := BitVec.ofInt 32 step20.2.2.2.u
  let vLast := BitVec.ofInt 32 step20.2.2.2.v
  have hConv590 := dsIter_590_converges z hz
  have hApp20 : step20.2.2.2.u * st570.2.1 + step20.2.2.2.v * st570.2.2.1 = 2 ^ 20 * st590.2.1 := by
    rw [hParts590.2.1]
    exact hInv20.1
  have hFdiv20 : (uLast.toInt * st570.2.1 + vLast.toInt * st570.2.2.1).fdiv (2 ^ 30) =
      if st590.2.1 < 0 then -1 else 0 := by
    rw [hu20I, hv20I, hApp20]
    rcases hConv590.1 with h1 | hm1
    · rw [h1]; decide
    · rw [hm1]; decide
  have huvLastB : uLast.toInt.natAbs + vLast.toInt.natAbs ≤ 2 ^ 30 := by
    rw [hu20I, hv20I]; omega
  have hF19' : limbsSigned (readWords im0_19 (0x0f4c#32 + 64#32) 3) = st570.2.1 := hF19
  have hG19' : limbsSigned (readWords im0_19 (0x0f4c#32 + 100#32) 3) = st570.2.2.1 := hG19
  have hFitLast : -(2 ^ (32 * 2 + 31) : Int) ≤
      (uLast.toInt * limbsSigned (readWords im0_19 (0x0f4c#32 + 64#32) 3) +
       vLast.toInt * limbsSigned (readWords im0_19 (0x0f4c#32 + 100#32) 3)).fdiv (2 ^ 30) ∧
      (uLast.toInt * limbsSigned (readWords im0_19 (0x0f4c#32 + 64#32) 3) +
       vLast.toInt * limbsSigned (readWords im0_19 (0x0f4c#32 + 100#32) 3)).fdiv (2 ^ 30) <
      (2 ^ (32 * 2 + 31) : Int) := by
    rw [hF19', hG19', hFdiv20]
    split <;> decide
  obtain ⟨fSign, c0End, im0End, hfSignIff, he0Last, hld0End, ht0End, hp0End, hpc0End, hsp0End,
    hX2End, hCycEnd⟩ :=
    c0_sg_round_last_exec (c := c0_19) (im := im0_19) (u := uLast) (v := vLast)
      hld0_19 ht0_19 hp0_19 hpc0_19 hsp0_19 hIt0_19 huvLastB hFitLast
  rw [hF19', hG19', hFdiv20] at hfSignIff
  have hfSignSpec : fSign.toInt < 0 ↔ st590.2.1 < 0 := by
    rw [hfSignIff]
    by_cases hneg : st590.2.1 < 0 <;> simp [hneg]
  obtain ⟨c2_9, im2_9, he2_9, hld2_9, ht2_9, hp2_9, hpc2_9, hsp2_9, hIt2_9,
    hD9, hE9, hBd9, hBe9⟩ :=
    sg_c2_pairs_nonzero hld2 ht2 hp2 hpc2 hsp2 hD2 hE2 hBd2 hBe2 hIt2 hMats19 9 (Nat.le_refl 9)
  let s18 := sgFull ⟨18, by decide⟩
  have hm18 := hMats19 ⟨18, by decide⟩
  obtain ⟨c2End, im2End, he2Last, hld2End, ht2End, hp2End, hpc2End, hsp2End, hDEnd, _⟩ :=
    c2_sg_pair_last_exec (c := c2_9) (im := im2_9)
      (u0 := s18.u) (v0 := s18.v) (q0 := s18.q) (r0 := s18.r) (u1 := uLast) (v1 := vLast)
      hld2_9 ht2_9 hp2_9 hpc2_9 hsp2_9 hIt2_9 hm18.2.2.2.2.1 hm18.2.2.2.2.2 huvLastB hBd9 hBe9
  have hModD18 : ((sgUpdateDe s18.u.toInt s18.v.toInt (limbs32Val (readWords im2_9 0x0f78#32 8))
      (limbs32Val (readWords im2_9 (0x0f78#32 + 32#32) 8))).toNat : Int) % (p25519 : Int) =
      (st570.2.2.2.v * (inv2_590 : Int)) % (p25519 : Int) := by
    have hnn := (sgUpdateDe_no_overflow_and_preserves_bound s18.u.toInt s18.v.toInt _ _
      hBd9 hBe9 hm18.2.2.2.2.1).1
    rw [Int.toNat_of_nonneg (Int.le_of_lt hnn), sg_de_step_mod hD9 hE9, hm18.1, hm18.2.1]
    exact congrArg (fun x : Int => (x * (inv2_590 : Int)) % (p25519 : Int))
      (dsIter_add_v 540 30 1 (p25519 : Int) ((z % p25519 : Nat) : Int))
  have hModE18 : ((sgUpdateDe s18.q.toInt s18.r.toInt (limbs32Val (readWords im2_9 0x0f78#32 8))
      (limbs32Val (readWords im2_9 (0x0f78#32 + 32#32) 8))).toNat : Int) % (p25519 : Int) =
      (st570.2.2.2.r * (inv2_590 : Int)) % (p25519 : Int) := by
    have hnn := (sgUpdateDe_no_overflow_and_preserves_bound s18.q.toInt s18.r.toInt _ _
      hBd9 hBe9 hm18.2.2.2.2.2).1
    rw [Int.toNat_of_nonneg (Int.le_of_lt hnn), sg_de_step_mod hD9 hE9, hm18.2.2.1, hm18.2.2.2.1]
    exact congrArg (fun x : Int => (x * (inv2_590 : Int)) % (p25519 : Int))
      (dsIter_add_r 540 30 1 (p25519 : Int) ((z % p25519 : Nat) : Int))
  have hModD590 : ((limbs32Val (readWords im2End 0x0f78#32 8) % p25519 : Nat) : Int) % (p25519 :
    Int) =
      (st590.2.2.2.v * (inv2_590 : Int)) % (p25519 : Int) := by
    rw [Int.natCast_emod, Int.emod_emod, hDEnd, sg_de_step_mod hModD18 hModE18, hu20I, hv20I]
    exact congrArg (fun x : Int => (x * (inv2_590 : Int)) % (p25519 : Int))
      (dsIter_add_v 570 20 1 (p25519 : Int) ((z % p25519 : Nat) : Int))
  have hDs590 : st590 = divstep2Iter 590 1 (p25519 : Int) ((z % p25519 : Nat) : Int) :=
    dsIter_def ..
  rw [hDs590] at hModD590 hfSignSpec
  exact ⟨sgFull, uLast, vLast, fSign, c0End, c1End, c2End, im0End, im1End, im2End,
    he0_19.trans he0Last, he1_19.trans he1Last, he2_9.trans he2Last,
    hld0End, hld1End, hld2End, ht0End, hp0End, hpc0End, hsp0End, hX2End.trans hX2_19,
    hCycEnd.trans hCyc_19, ht1End, hp1End, hpc1End, ht2End, hp2End, hpc2End, hsp2End,
    hModD590, hfSignSpec⟩

public theorem sg_19_rounds_zero
    {x2Fin : List (BitVec 32)} {clk0 : BitVec 30}
    {c0 c1 c2 : BioCoreState} {im0 im1 im2 : Imem}
    (hld0 : c0Img.Loaded im0) (hld1 : c1Img.Loaded im1) (hld2 : c2Img.Loaded im2)
    (ht0 : c0.trapped = false) (hp0 : c0.pendingWb = none)
    (hpc0 : c0.pc = 0x0e50#32) (hsp0 : c0.regs.X2 = 0x0f4c#32)
    (hX2_0 : readWords im0 (0x0f4c#32 + 32#32) 8 = x2Fin)
    (hCyc0 : im0.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) = 0#2 ++ clk0)
    (hIt0 : im0.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = 20#32)
    (hF0 : limbsSigned (readWords im0 (0x0f4c#32 + 64#32) 9) = (p25519 : Int))
    (hG0 : limbsSigned (readWords im0 (0x0f4c#32 + 100#32) 9) = 0)
    (ht1 : c1.trapped = false) (hp1 : c1.pendingWb = none)
    (hpc1 : c1.pc = 0x0f30#32) (hsp1 : c1.regs.X2 = 0x0f9c#32)
    (hIt1 : im1.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = 20#32)
    (hM1 : c1.regs.X10 = BitVec.ofInt 32 (-1))
    (hF0_1 : c1.regs.X11 = BitVec.ofInt 32 (-19))
    (hG0_1 : (c1.regs.X12.toNat : Int) % (2 ^ 30 : Int) = 0)
    (ht2 : c2.trapped = false) (hp2 : c2.pendingWb = none)
    (hpc2 : c2.pc = 0x0d98#32) (hsp2 : c2.regs.X2 = 0x0f78#32)
    (hD2 : limbs32Val (readWords im2 0x0f78#32 8) = 0)
    (_hE2 : limbs32Val (readWords im2 (0x0f78#32 + 32#32) 8) = inv2_590)
    (hBd2 : sgDeBound (limbs32Val (readWords im2 0x0f78#32 8)))
    (hBe2 : sgDeBound (limbs32Val (readWords im2 (0x0f78#32 + 32#32) 8)))
    (hIt2 : im2.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = 10#32) :
    ∃ (sgFull : Fin 19 → SgFullRoundData) (uLast vLast fSign : BitVec 32)
      (c0' c1' c2' : BioCoreState) (im0' im1' im2' : Imem),
      CoreExec c0Img 0
        ((List.ofFn fun i : Fin 19 =>
          let s := sgFull i
          c0SgRoundFullEvs (19 - i.1) s.u s.v s.q s.r s.f0' s.g0').flatten ++
          c0SgRoundLastEvs uLast vLast fSign) c0 im0 c0' im0' ∧
      CoreExec c1Img 1
        ((List.ofFn fun i : Fin 19 =>
          let s := sgFull i
          c1SgRoundFullEvs s.u s.v s.q s.r s.f0' s.g0').flatten ++
          c1SgRoundLastEvs uLast vLast) c1 im1 c1' im1' ∧
      CoreExec c2Img 2
        ((List.ofFn fun p : Fin 9 =>
          let s0 := sgFull ⟨2 * p.1, by omega⟩
          let s1 := sgFull ⟨2 * p.1 + 1, by omega⟩
          c2SgPairFullEvs s0.u s0.v s0.q s0.r s1.u s1.v s1.q s1.r).flatten ++
          let s18 := sgFull ⟨18, by decide⟩
          c2SgPairLastEvs s18.u s18.v s18.q s18.r uLast vLast) c2 im2 c2' im2' ∧
      c0Img.Loaded im0' ∧ c1Img.Loaded im1' ∧ c2Img.Loaded im2' ∧
      c0'.trapped = false ∧ c0'.pendingWb = none ∧ c0'.pc = 0x0ecc#32 ∧ c0'.regs.X2 = 0x0f6c#32 ∧
      readWords im0' 0x0f6c#32 8 = x2Fin ∧
      im0'.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) = 0#2 ++ clk0 ∧
      c1'.trapped = false ∧ c1'.pendingWb = none ∧ c1'.pc = 0x0f58#32 ∧
      c2'.trapped = false ∧ c2'.pendingWb = none ∧ c2'.pc = 0x0dd4#32 ∧ c2'.regs.X2 = 0x0f78#32 ∧
      limbs32Val (readWords im2' 0x0f78#32 8) % p25519 = 0 := by
  let u30 : BitVec 32 := BitVec.ofInt 32 (2 ^ 30)
  let r1 : BitVec 32 := BitVec.ofInt 32 1
  have hu30I : u30.toInt = 2 ^ 30 := by decide
  have hr1I : r1.toInt = 1 := by decide
  have huv30 : u30.toInt.natAbs + (0#32 : BitVec 32).toInt.natAbs ≤ 2 ^ 30 := by decide
  have hqr30 : (0#32 : BitVec 32).toInt.natAbs + r1.toInt.natAbs ≤ 2 ^ 30 := by decide
  have hNeg19Mod : ((-19 : Int) % (2 ^ 30 : Int)) = (p25519 : Int) % (2 ^ 30 : Int) := by decide
  have hIter01 : ∀ k (hk : k ≤ 19),
      let nPrev := if k = 0 then 8 else min ((20 - k) / 2 + 2) 8
      let fVal : Int := if k ≤ 10 then (p25519 : Int) else -19
      ∃ (sgPre : Fin k → SgFullRoundData) (m : Int) (ca0 ca1 : BioCoreState) (ima0 ima1 : Imem),
        (∀ j : Fin k, (sgPre j).u = u30 ∧ (sgPre j).v = 0#32 ∧ (sgPre j).q = 0#32 ∧ (sgPre j).r =
          r1) ∧
        CoreExec c0Img 0 (List.ofFn fun j : Fin k =>
          let s := sgPre j
          c0SgRoundFullEvs (19 - j.1) s.u s.v s.q s.r s.f0' s.g0').flatten c0 im0 ca0 ima0 ∧
        CoreExec c1Img 1 (List.ofFn fun j : Fin k =>
          let s := sgPre j
          c1SgRoundFullEvs s.u s.v s.q s.r s.f0' s.g0').flatten c1 im1 ca1 ima1 ∧
        c0Img.Loaded ima0 ∧ c1Img.Loaded ima1 ∧
        ca0.trapped = false ∧ ca0.pendingWb = none ∧ ca0.pc = 0x0e50#32 ∧ ca0.regs.X2 = 0x0f4c#32 ∧
        readWords ima0 (0x0f4c#32 + 32#32) 8 = x2Fin ∧
        ima0.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) = 0#2 ++ clk0 ∧
        ima0.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = BitVec.ofNat 32 (20 - k) ∧
        limbsSigned (readWords ima0 (0x0f4c#32 + 64#32) (nPrev + 1)) = fVal ∧
        limbsSigned (readWords ima0 (0x0f4c#32 + 100#32) (nPrev + 1)) = 0 ∧
        ca1.trapped = false ∧ ca1.pendingWb = none ∧ ca1.pc = 0x0f30#32 ∧ ca1.regs.X2 = 0x0f9c#32 ∧
        ima1.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = BitVec.ofNat 32 (20 - k) ∧
        -(2 * m + 1) = 1 + 60 * (k : Int) ∧ ca1.regs.X10 = BitVec.ofInt 32 m ∧
        (ca1.regs.X11.toNat : Int) % (2 ^ 30 : Int) = (p25519 : Int) % (2 ^ 30 : Int) ∧
        (ca1.regs.X12.toNat : Int) % (2 ^ 30 : Int) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨(fun i => nomatch i), -1, c0, c1, im0, im1, (fun i => nomatch i), .nil _ _, .nil _ _,
        hld0, hld1, ht0, hp0, hpc0, hsp0, hX2_0, hCyc0, hIt0, hF0, hG0,
        ht1, hp1, hpc1, hsp1, hIt1, rfl, hM1, by rw [hF0_1]; decide, hG0_1⟩
    | succ r ih =>
      intro hrLe
      obtain ⟨sgPre, m, ca0, ca1, ima0, ima1, hMats, he0A, he1A, hld0A, hld1A,
        ht0A, hp0A, hpc0A, hsp0A, hX2A, hCycA, hIt0A, hFA, hGA,
        ht1A, hp1A, hpc1A, hsp1A, hIt1A, hmA, hX10A, hX11A, hX12A⟩ := ih (by omega)
      let nPrev := if r = 0 then 8 else min ((20 - r) / 2 + 2) 8
      let nCur := min ((19 - r) / 2 + 2) 8
      let fNext : Int := if r + 1 ≤ 10 then (p25519 : Int) else -19
      have hFCur : limbsSigned (readWords ima0 (0x0f4c#32 + 64#32) (nCur + 1)) = fNext := by
        rw [← readWords_take_eq ima0 (0x0f4c#32 + 64#32) (nPrev + 1) (nCur + 1)
          (by dsimp only [nCur, nPrev]; split <;> omega)]
        by_cases hr10 : r + 1 ≤ 10
        · have hFA' : limbsSigned (readWords ima0 (0x0f4c#32 + 64#32) (nPrev + 1)) =
            (p25519 : Int) := by
            simpa only [show r ≤ 10 by omega, ↓reduceIte] using hFA
          have hn7 : 7 ≤ nCur := Nat.le_min.mpr ⟨by omega, by decide⟩
          have hT := limbsSigned_take_eq (ws := readWords ima0 (0x0f4c#32 + 64#32) (nPrev + 1))
            (n := nCur) (by rw [readWords_length]; dsimp only [nCur, nPrev]; split <;> omega)
            (by
              rw [hFA']
              have := p25519_pos3
              have := two_pow_int_pos (32 * (nCur + 1) - 1)
              omega)
            (by rw [hFA']
                have h255 : (p25519 : Int) < 2 ^ 255 := by unfold p25519; omega
                have hle : (2 : Int) ^ 255 ≤ 2 ^ (32 * (nCur + 1) - 1) :=
                  two_pow_int_mono (by omega)
                omega)
          simp only [fNext, hr10, ↓reduceIte]; exact hT.trans hFA'
        · by_cases hrEq10 : r = 10
          · subst hrEq10
            have hFA' : limbsSigned (readWords ima0 (0x0f4c#32 + 64#32) 8) = (p25519 : Int) := hFA
            have hRwLen : (readWords ima0 (0x0f4c#32 + 64#32) 8).length = 8 := readWords_length ..
            have hNonNeg : ∀ (ws : List (BitVec 32)), ws ≠ [] → 0 ≤ limbsSigned ws →
                limbsSigned (ws ++ [0#32]) = limbsSigned ws := by
              intro ws
              induction ws with
              | nil => intro h; exact absurd rfl h
              | cons w rest ih =>
                intro _ hnn
                cases rest with
                | nil =>
                  simp only [List.cons_append, List.nil_append, limbsSigned, BitVec.toInt_zero,
                    Int.mul_zero, Int.add_zero] at hnn ⊢
                  rw [BitVec.toInt_eq_toNat_cond] at hnn ⊢
                  have hw := w.isLt; split at hnn <;> simp_all <;> omega
                | cons w2 r2 =>
                  simp only [List.cons_append]
                  rw [limbsSigned_cons_ne_nil w (List.cons_ne_nil w2 (r2 ++ [0#32])),
                    limbsSigned_cons_ne_nil w (List.cons_ne_nil w2 r2)]
                  rw [limbsSigned_cons_ne_nil w (List.cons_ne_nil w2 r2)] at hnn
                  have hw := w.isLt
                  rw [← List.cons_append, ih (List.cons_ne_nil w2 r2) (by omega)]
            have hPad : limbsSigned (readWords ima0 (0x0f4c#32 + 64#32) 8 ++ [0#32]) =
              (p25519 : Int) :=
              (hNonNeg _ (by intro h; rw [h] at hRwLen; cases hRwLen)
                (by rw [hFA']; exact Int.natCast_nonneg p25519)).trans hFA'
            have hTr := limbsSigned_p25519_trunc
              (ws := readWords ima0 (0x0f4c#32 + 64#32) 8 ++ [0#32]) (n := 6)
              (by simp [readWords_length]) hPad (by decide) (by decide)
            rw [List.take_append_of_le_length (by simp [readWords_length])] at hTr
            exact hTr
          · have hFA' : limbsSigned (readWords ima0 (0x0f4c#32 + 64#32) (nPrev + 1)) = -19 := by
              simpa only [show ¬(r ≤ 10) by omega, ↓reduceIte] using hFA
            have hT := limbsSigned_take_eq (ws := readWords ima0 (0x0f4c#32 + 64#32) (nPrev + 1))
              (n := nCur) (by rw [readWords_length]; dsimp only [nCur, nPrev]; split <;> omega)
              (by rw [hFA']; have : (2 : Int) ^ 5 ≤ 2 ^ (32 * (nCur + 1) - 1) :=
                    two_pow_int_mono (by dsimp only [nCur]; omega); omega)
              (by rw [hFA']; have := two_pow_int_pos (32 * (nCur + 1) - 1); omega)
            simp only [fNext, hr10, ↓reduceIte]; exact hT.trans hFA'
      have hGCur : limbsSigned (readWords ima0 (0x0f4c#32 + 100#32) (nCur + 1)) = 0 := by
        rw [← readWords_take_eq ima0 (0x0f4c#32 + 100#32) (nPrev + 1) (nCur + 1)
          (by dsimp only [nCur, nPrev]; split <;> omega)]
        exact (limbsSigned_take_eq (n := nCur)
          (by rw [readWords_length]; dsimp only [nCur, nPrev]; split <;> omega)
          (by rw [hGA]; have := two_pow_int_pos (32 * (nCur + 1) - 1); omega)
          (by rw [hGA]; exact two_pow_int_pos (32 * (nCur + 1) - 1))).trans hGA
      have hFitF : -(2 ^ (32 * nCur + 31) : Int) ≤ fNext ∧ fNext < (2 ^ (32 * nCur + 31) : Int) :=
        by
        dsimp only [fNext, nCur]
        by_cases h10 : r + 1 ≤ 10
        · simp only [h10, ↓reduceIte]
          have h255 : (p25519 : Int) < 2 ^ 255 := by unfold p25519; omega
          have h7 : 7 ≤ min ((19 - r) / 2 + 2) 8 := Nat.le_min.mpr ⟨by omega, by decide⟩
          have hle : (2 : Int) ^ 255 ≤ 2 ^ (32 * min ((19 - r) / 2 + 2) 8 + 31) :=
            two_pow_int_mono (by omega)
          have := p25519_pos3; omega
        · simp only [h10, ↓reduceIte]
          have h5 : (2 : Int) ^ 5 ≤ 2 ^ (32 * min ((19 - r) / 2 + 2) 8 + 31) :=
            two_pow_int_mono (by omega)
          omega
      obtain ⟨f0', g0', cb0, imb0, hf0Eq, hg0Eq, he0B, hld0B, ht0B, hp0B, hpc0B, hsp0B,
        hX2B, hCycB, hIt0B, hFB, hGB⟩ :=
        c0_sg_round_full_exec (c := ca0) (im := ima0) (rem := 19 - r)
          (u := u30) (v := 0#32) (q := 0#32) (r := r1)
          hld0A ht0A hp0A hpc0A hsp0A (by omega) (by omega)
          (by rwa [show 19 - r + 1 = 20 - r by omega]) huv30 hqr30
          (by rw [hFCur, hGCur, hu30I, BitVec.toInt_zero, Int.mul_zero, Int.add_zero,
                Int.mul_fdiv_cancel_left _ (by decide)]; exact hFitF)
          (by rw [hFCur, hGCur, hr1I, BitVec.toInt_zero, Int.zero_mul, Int.mul_zero, Int.add_zero,
                Int.zero_fdiv]
              have hp := two_pow_int_pos (32 * min ((19 - r) / 2 + 2) 8 + 31)
              exact ⟨by omega, hp⟩)
      rw [hFCur, hGCur, hu30I, BitVec.toInt_zero, Int.mul_zero, Int.add_zero,
        Int.mul_ediv_cancel_left _ (by decide)] at hf0Eq
      rw [hFCur, hGCur, hu30I, BitVec.toInt_zero, Int.mul_zero, Int.add_zero,
        Int.mul_fdiv_cancel_left _ (by decide)] at hFB
      rw [hFCur, hGCur, hr1I, BitVec.toInt_zero, Int.zero_mul, Int.mul_zero, Int.add_zero,
        Int.zero_ediv, Int.zero_emod] at hg0Eq
      rw [hFCur, hGCur, hr1I, BitVec.toInt_zero, Int.zero_mul, Int.mul_zero, Int.add_zero,
        Int.zero_fdiv] at hGB
      have hC1Step := c1_sg_round_full_exec_ds (c := ca1) (im := ima1) (rem := 19 - r)
        (m := m) (d := 1 + 60 * (r : Int)) (f := (p25519 : Int)) (g := 0) (f0' := f0') (g0' := g0')
        hld1A ht1A hp1A hpc1A hsp1A (by omega) (by omega)
        (by rwa [show 19 - r + 1 = 20 - r by omega]) hmA hX10A (by omega) (by omega)
        hX11A (by simpa using hX12A)
      rw [dsIter_zero_g 30 _ (p25519 : Int) rfl] at hC1Step
      obtain ⟨m', cb1, imb1, he1B, hld1B, ht1B, hp1B, hpc1B, hsp1B, hIt1B, hd1B, hm1B,
        hx11B, hx12B, _, _, _, _, _, _⟩ := hC1Step
      have hf0Mod30 : (f0'.toNat : Int) % (2 ^ 30 : Int) = (p25519 : Int) % (2 ^ 30 : Int) := by
        rw [hf0Eq]
        have hE : (fNext % (2 ^ 32 : Int)) % (2 ^ 30 : Int) = fNext % (2 ^ 30 : Int) := by omega
        rw [hE]
        dsimp only [fNext]; split
        · rfl
        · exact hNeg19Mod
      have hg0Mod30 : (g0'.toNat : Int) % (2 ^ 30 : Int) = 0 := by rw [hg0Eq]; rfl
      let sgPre' : Fin (r + 1) → SgFullRoundData := fun j =>
        if h : j.1 < r then sgPre ⟨j.1, h⟩ else ⟨u30, 0#32, 0#32, r1, f0', g0'⟩
      refine ⟨sgPre', m', cb0, cb1, imb0, imb1,
        ?_, ?_, ?_, hld0B, hld1B, ht0B, hp0B, hpc0B, hsp0B, hX2B.trans hX2A, hCycB.trans hCycA,
        by rwa [show 20 - (r + 1) = 19 - r by omega],
        by
          simpa only [show r + 1 ≠ 0 by omega, ↓reduceIte,
            show 20 - (r + 1) = 19 - r by omega] using hFB,
        by
          simpa only [show r + 1 ≠ 0 by omega, ↓reduceIte,
            show 20 - (r + 1) = 19 - r by omega] using hGB,
        ht1B, hp1B, hpc1B, hsp1B, by rwa [show 20 - (r + 1) = 19 - r by omega],
        by rw [hd1B]; omega, hm1B, by rw [hx11B]; exact hf0Mod30, by rw [hx12B]; exact hg0Mod30⟩
      · intro j; dsimp only [sgPre']; split
        · exact hMats _
        · exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [ofFn_succ_append, List.flatten_append, List.flatten_singleton]
        simp only [sgPre', Fin.is_lt, ↓reduceDIte, Nat.lt_irrefl]
        exact he0A.trans he0B
      · rw [ofFn_succ_append, List.flatten_append, List.flatten_singleton]
        simp only [sgPre', Fin.is_lt, ↓reduceDIte, Nat.lt_irrefl]
        exact he1A.trans he1B
  obtain ⟨sgFull, m19, c0_19, c1_19, im0_19, im1_19, hMats19, he0_19, he1_19,
    hld0_19, hld1_19, ht0_19, hp0_19, hpc0_19, hsp0_19, hX2_19, hCyc_19, hIt0_19, hF19, hG19,
    ht1_19, hp1_19, hpc1_19, hsp1_19, hIt1_19, hm19, hX10_19, hX11_19, hX12_19⟩ :=
    hIter01 19 (Nat.le_refl 19)
  let u20 : BitVec 32 := BitVec.ofInt 32 (2 ^ 20)
  have hu20I : u20.toInt = 2 ^ 20 := by decide
  have huv20 : u20.toInt.natAbs + (0#32 : BitVec 32).toInt.natAbs ≤ 2 ^ 30 := by decide
  have hX11_20 : (c1_19.regs.X11.toNat : Int) % (2 ^ 20 : Int) = (p25519 : Int) % (2 ^ 20 : Int) :=
    by
    have h30 : (2 ^ 30 : Int) = 2 ^ 20 * 2 ^ 10 := by decide
    have h1 : (c1_19.regs.X11.toNat : Int) = (c1_19.regs.X11.toNat : Int) % (2 ^ 30 : Int) +
        (2 ^ 30 : Int) * ((c1_19.regs.X11.toNat : Int) / 2 ^ 30) := by omega
    have h2 : (p25519 : Int) = (p25519 : Int) % (2 ^ 30 : Int) + (2 ^ 30 : Int) *
      ((p25519 : Int) / 2 ^ 30) := by
      omega
    conv => lhs; rw [h1, h30, Int.mul_assoc, Int.add_mul_emod_self_left]
    conv => rhs; rw [h2, h30, Int.mul_assoc, Int.add_mul_emod_self_left]
    exact congrArg (· % (2 ^ 20 : Int)) hX11_19
  have hX12_20 : (c1_19.regs.X12.toNat : Int) % (2 ^ 20 : Int) = 0 := by
    have h30 : (2 ^ 30 : Int) = 2 ^ 20 * 2 ^ 10 := by decide
    have h1 : (c1_19.regs.X12.toNat : Int) = (c1_19.regs.X12.toNat : Int) % (2 ^ 30 : Int) +
        (2 ^ 30 : Int) * ((c1_19.regs.X12.toNat : Int) / 2 ^ 30) := by omega
    conv => lhs; rw [h1, hX12_19, Int.zero_add, h30, Int.mul_assoc, Int.mul_emod_right]
  have hC1Last := c1_sg_round_last_exec_ds (c := c1_19) (im := im1_19) (m := m19)
    (d := 1 + 60 * (19 : Int)) (f := (p25519 : Int)) (g := 0) hld1_19 ht1_19 hp1_19 hpc1_19 hsp1_19
    hIt1_19 hm19 hX10_19 (by omega) (by omega) hX11_20 (by simpa using hX12_20)
  rw [dsIter_zero_g 20 _ (p25519 : Int) rfl] at hC1Last
  obtain ⟨c1End, im1End, he1Last, hld1End, ht1End, hp1End, hpc1End, _, _, _, _⟩ := hC1Last
  have hF19' : limbsSigned (readWords im0_19 (0x0f4c#32 + 64#32) 3) = -19 := hF19
  have hG19' : limbsSigned (readWords im0_19 (0x0f4c#32 + 100#32) 3) = 0 := hG19
  obtain ⟨fSign, c0End, im0End, _, he0Last, hld0End, ht0End, hp0End, hpc0End, hsp0End,
    hX2End, hCycEnd⟩ :=
    c0_sg_round_last_exec (c := c0_19) (im := im0_19) (u := u20) (v := 0#32)
      hld0_19 ht0_19 hp0_19 hpc0_19 hsp0_19 hIt0_19 huv20
      (by rw [hF19', hG19', hu20I, BitVec.toInt_zero, Int.mul_zero, Int.add_zero]; decide)
  have hPeq : (p25519 : Int) = (LeanQbe.T.Examples.Crypto.Ed25519.p25519 : Int) := rfl
  -- Core 2: `d` stays `0` modulo `p25519` across all 10 pairs!
  have hIter2 : ∀ p (hp : p ≤ 9),
      ∃ (ca2 : BioCoreState) (ima2 : Imem),
        CoreExec c2Img 2 (List.ofFn fun j : Fin p =>
          let s0 := sgFull ⟨2 * j.1, by omega⟩
          let s1 := sgFull ⟨2 * j.1 + 1, by omega⟩
          c2SgPairFullEvs s0.u s0.v s0.q s0.r s1.u s1.v s1.q s1.r).flatten c2 im2 ca2 ima2 ∧
        c2Img.Loaded ima2 ∧ ca2.trapped = false ∧ ca2.pendingWb = none ∧
        ca2.pc = 0x0d98#32 ∧ ca2.regs.X2 = 0x0f78#32 ∧
        ima2.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 (10 - p) ∧
        (limbs32Val (readWords ima2 0x0f78#32 8) : Int) % (p25519 : Int) = 0 ∧
        sgDeBound (limbs32Val (readWords ima2 0x0f78#32 8)) ∧
        sgDeBound (limbs32Val (readWords ima2 (0x0f78#32 + 32#32) 8)) := by
    intro p
    induction p with
    | zero =>
      intro _
      refine ⟨c2, im2, .nil _ _, hld2, ht2, hp2, hpc2, hsp2, hIt2,
        by rw [hD2]; exact Int.zero_emod _, hBd2, hBe2⟩
    | succ q ih =>
      intro hqLe
      obtain ⟨ca2, ima2, he2A, hld2A, ht2A, hp2A, hpc2A, hsp2A, hIt2A, hDA, hBdA, hBeA⟩ :=
        ih (by omega)
      have hm0 := hMats19 ⟨2 * q, by omega⟩
      have hm1 := hMats19 ⟨2 * q + 1, by omega⟩
      obtain ⟨cb2, imb2, he2B, hld2B, ht2B, hp2B, hpc2B, hsp2B, hIt2B, hDB, _, hBdB, hBeB⟩ :=
        c2_sg_pair_full_exec (c := ca2) (im := ima2) (rem := 9 - q)
          (u0 := u30) (v0 := 0#32) (q0 := 0#32) (r0 := r1)
          (u1 := u30) (v1 := 0#32) (q1 := 0#32) (r1 := r1)
          hld2A ht2A hp2A hpc2A hsp2A (by omega) (by omega)
          (by rwa [show 9 - q + 1 = 10 - q by omega]) huv30 hqr30 huv30 hqr30 hBdA hBeA
      have hD1Mod : ((sgUpdateDe u30.toInt 0
          (limbs32Val (readWords ima2 0x0f78#32 8))
          (limbs32Val (readWords ima2 (0x0f78#32 + 32#32) 8))).toNat : Int) % (p25519 : Int) = 0 :=
            by
        have hnn := (sgUpdateDe_no_overflow_and_preserves_bound u30.toInt 0 _ _
          hBdA hBeA (by simpa using huv30)).1
        rw [Int.toNat_of_nonneg (Int.le_of_lt hnn), hPeq, sgUpdateDe_mod_p25519, ← hPeq,
          Int.zero_mul, Int.add_zero, Int.mul_emod, hDA, Int.mul_zero, Int.zero_emod]
      have hD2Mod : (limbs32Val (readWords imb2 0x0f78#32 8) : Int) % (p25519 : Int) = 0 := by
        rw [hDB, hPeq, sgUpdateDe_mod_p25519, ← hPeq, BitVec.toInt_zero, Int.zero_mul,
          Int.add_zero, Int.mul_emod, hD1Mod, Int.mul_zero, Int.zero_emod]
      refine ⟨cb2, imb2, ?_, hld2B, ht2B, hp2B, hpc2B, hsp2B,
        by rwa [show 10 - (q + 1) = 9 - q by omega], hD2Mod, hBdB, hBeB⟩
      rw [ofFn_succ_append, List.flatten_append, List.flatten_singleton]
      dsimp only
      rw [hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2, hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2]
      exact he2A.trans he2B
  obtain ⟨c2_9, im2_9, he2_9, hld2_9, ht2_9, hp2_9, hpc2_9, hsp2_9, hIt2_9, hD9, hBd9, hBe9⟩ :=
    hIter2 9 (Nat.le_refl 9)
  have hm18 := hMats19 ⟨18, by decide⟩
  obtain ⟨c2End, im2End, he2Last, hld2End, ht2End, hp2End, hpc2End, hsp2End, hDEnd, _⟩ :=
    c2_sg_pair_last_exec (c := c2_9) (im := im2_9)
      (u0 := u30) (v0 := 0#32) (q0 := 0#32) (r0 := r1) (u1 := u20) (v1 := 0#32)
      hld2_9 ht2_9 hp2_9 hpc2_9 hsp2_9 hIt2_9 huv30 hqr30 huv20 hBd9 hBe9
  have hD18Mod : ((sgUpdateDe u30.toInt 0
      (limbs32Val (readWords im2_9 0x0f78#32 8))
      (limbs32Val (readWords im2_9 (0x0f78#32 + 32#32) 8))).toNat : Int) % (p25519 : Int) = 0 := by
    have hnn := (sgUpdateDe_no_overflow_and_preserves_bound u30.toInt 0 _ _
      hBd9 hBe9 (by simpa using huv30)).1
    rw [Int.toNat_of_nonneg (Int.le_of_lt hnn), hPeq, sgUpdateDe_mod_p25519, ← hPeq,
      Int.zero_mul, Int.add_zero, Int.mul_emod, hD9, Int.mul_zero, Int.zero_emod]
  have hDEndMod : limbs32Val (readWords im2End 0x0f78#32 8) % p25519 = 0 := by
    have hI : (limbs32Val (readWords im2End 0x0f78#32 8) : Int) % (p25519 : Int) = 0 := by
      rw [hDEnd, hPeq, sgUpdateDe_mod_p25519, ← hPeq, BitVec.toInt_zero, Int.zero_mul,
        Int.add_zero, Int.mul_emod, hD18Mod, Int.mul_zero, Int.zero_emod]
    omega
  refine ⟨sgFull, u20, 0#32, fSign, c0End, c1End, c2End, im0End, im1End, im2End,
    he0_19.trans he0Last, he1_19.trans he1Last, ?_,
    hld0End, hld1End, hld2End, ht0End, hp0End, hpc0End, hsp0End, hX2End.trans hX2_19,
    hCycEnd.trans hCyc_19, ht1End, hp1End, hpc1End, ht2End, hp2End, hpc2End, hsp2End, hDEndMod⟩
  dsimp only
  rw [hm18.1, hm18.2.1, hm18.2.2.1, hm18.2.2.2]
  exact he2_9.trans he2Last

public theorem x25519Nat_eq_feMul {k u : Nat} {st : LadderState}
    (hSt : ladderLoop (clampScalarNat k) (decodeUNat u) 255 ⟨1, 0, decodeUNat u, 1, 0⟩ = st) :
    x25519Nat k u =
      feMul (cswapNat st.swap st.x2 st.x3).1 (feInvChain (cswapNat st.swap st.z2 st.z3).1) := by
  rw [← hSt]
  rfl

public theorem feInvChain_mod (z : Nat) : feInvChain (z % p25519) = feInvChain z := by
  have hSqr : feSqr (z % p25519) = feSqr z := by
    unfold feSqr; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hMul : ∀ x, feMul x (z % p25519) = feMul x z := fun x => by
    unfold feMul; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  unfold feInvChain
  simp only [hSqr, hMul]

public theorem feInvChain_zero_eq : feInvChain 0 = 0 := by
  have hSqr0 : feSqr 0 = 0 := Nat.zero_mod p25519
  have hMul0 : feMul 0 0 = 0 := Nat.zero_mod p25519
  have hSqrN0 : ∀ n, feSqrN 0 n = 0 := fun n => by
    induction n with
    | zero => exact Nat.zero_mod p25519
    | succ k ih => rw [feSqrN, hSqr0, ih]
  unfold feInvChain
  simp only [hSqr0, hMul0, hSqrN0]


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
