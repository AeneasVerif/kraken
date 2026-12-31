/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1CallKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SafeGcdBoundsP256

/-!
# Core 1 SafeGCD `(f, g)` Worker Driver (`Ecdh4Bio.Core1SafeGcd`)

Proves `c1_safegcd_exec` (`0x02b4..0x036a`) for all 20 batches of Core 1's parallel SafeGCD
`(f, g)` worker, preserving `c1ShAddr` (word `904`) and `c1TblY 0..7` (words `912..975`).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. SafeGCD Matrix Identities & Signed-Limb Lemmas -/

private theorem sgStateAt_f_odd (zFr b : Nat) : (sgStateAt zFr b).f % 2 ≠ 0 := by
  unfold sgStateAt
  exact (mDivstep2N_matrix_invariant (30 * b) (-1) (p256 : Int) (zFr : Int) (by decide)).1

private theorem mDivstep2N_30_props (m f g : Int) (hf : f % 2 ≠ 0) :
    let s := mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩
    s.mat.u * f + s.mat.v * g = (2 : Int) ^ 30 * s.f ∧
    s.mat.q * f + s.mat.r * g = (2 : Int) ^ 30 * s.g ∧
    s.mat.u.natAbs + s.mat.v.natAbs ≤ 2 ^ 30 ∧
    s.mat.q.natAbs + s.mat.r.natAbs ≤ 2 ^ 30 ∧
    (BitVec.ofInt 32 s.mat.u).toInt = s.mat.u ∧
    (BitVec.ofInt 32 s.mat.v).toInt = s.mat.v ∧
    (BitVec.ofInt 32 s.mat.q).toInt = s.mat.q ∧
    (BitVec.ofInt 32 s.mat.r).toInt = s.mat.r := by
  have hm := mDivstep2N_matrix_invariant 30 m f g hf
  have hx := divsteps_30_s32_exact m f g
  exact ⟨hm.2.1.symm, hm.2.2.symm, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩

private theorem imemReadS32Limbs_shrink (im : Imem) (ptr : BitVec 32) {nu1 nu2 : Nat}
    (hle : nu1 ≤ nu2)
    (hfit : -(2 : Int) ^ (32 * nu1 + 31) ≤ imemReadS32Limbs im ptr nu2 ∧
      imemReadS32Limbs im ptr nu2 < (2 : Int) ^ (32 * nu1 + 31)) :
    imemReadS32Limbs im ptr nu1 = imemReadS32Limbs im ptr nu2 := by
  have hmod : ∀ n m, n ≤ m →
      (imemReadS32Limbs im ptr m - imemReadS32Limbs im ptr n) % (2 : Int) ^ (32 * n + 32) = 0 := by
    intro n m hnm
    have hlo : ∃ q : Int, imemReadS32Limbs im ptr m =
        (imemReadNatLimbs im ptr n : Int) + (2 : Int) ^ (32 * n) * q := by
      have hnat : ∀ k, n ≤ k → ∃ q : Nat,
          imemReadNatLimbs im ptr k = imemReadNatLimbs im ptr n + 2 ^ (32 * n) * q := by
        intro k hk
        induction k with
        | zero =>
          have hn0 : n = 0 := by omega
          subst hn0
          exact ⟨0, by simp [imemReadNatLimbs]⟩
        | succ k ih =>
          by_cases heq : k + 1 = n
          · subst heq
            exact ⟨0, by simp⟩
          · obtain ⟨q, hq⟩ := ih (by omega)
            have hpow : 2 ^ (32 * k) = 2 ^ (32 * n) * 2 ^ (32 * (k - n)) := by
              rw [← Nat.pow_add]
              congr 1
              omega
            refine ⟨q + 2 ^ (32 * (k - n)) *
              (im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * k)).toNat / 4))).toNat,
              ?_⟩
            dsimp only [imemReadNatLimbs]
            rw [hq, hpow]
            grind
      obtain ⟨q, hq⟩ := hnat m hnm
      have hpow : (2 : Int) ^ (32 * m) = (2 : Int) ^ (32 * n) * (2 : Int) ^ (32 * (m - n)) := by
        rw [← Int.pow_add]
        congr 1
        omega
      refine ⟨(q : Int) + (2 : Int) ^ (32 * (m - n)) *
        (im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * m)).toNat / 4))).toInt, ?_⟩
      unfold imemReadS32Limbs
      rw [hq, hpow]
      push_cast
      grind
    have hnat1 : ∃ q : Int, imemReadS32Limbs im ptr m =
        (imemReadNatLimbs im ptr (n + 1) : Int) + (2 : Int) ^ (32 * (n + 1)) * q := by
      by_cases hlt : n + 1 ≤ m
      · have hnat : ∀ k, n + 1 ≤ k → ∃ q : Nat,
            imemReadNatLimbs im ptr k =
              imemReadNatLimbs im ptr (n + 1) + 2 ^ (32 * (n + 1)) * q := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases heq : k + 1 = n + 1
            · rw [heq]; exact ⟨0, by simp⟩
            · obtain ⟨q, hq⟩ := ih (by omega)
              have hpow : 2 ^ (32 * k) = 2 ^ (32 * (n + 1)) * 2 ^ (32 * (k - (n + 1))) := by
                rw [← Nat.pow_add]; congr 1; omega
              refine ⟨q + 2 ^ (32 * (k - (n + 1))) *
                (im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * k)).toNat / 4))).toNat,
                ?_⟩
              have hstep : imemReadNatLimbs im ptr (k + 1) =
                  imemReadNatLimbs im ptr k + 2 ^ (32 * k) *
                    (im.readWord (BitVec.ofNat 10 ((ptr +
                      BitVec.ofNat 32 (4 * k)).toNat / 4))).toNat := rfl
              rw [hstep, hq, hpow, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
        obtain ⟨q, hq⟩ := hnat m hlt
        have hpow : (2 : Int) ^ (32 * m) =
            (2 : Int) ^ (32 * (n + 1)) * (2 : Int) ^ (32 * (m - (n + 1))) := by
          rw [← Int.pow_add]; congr 1; omega
        refine ⟨(q : Int) + (2 : Int) ^ (32 * (m - (n + 1))) *
          (im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * m)).toNat / 4))).toInt, ?_⟩
        unfold imemReadS32Limbs
        rw [hq, hpow]
        push_cast
        rw [Int.mul_add, ← Int.mul_assoc, Int.add_assoc]
      · have heq : m = n := by omega
        let wm := im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * n)).toNat / 4))
        have hwInt : wm.toInt = (wm.toNat : Int) -
          (if wm.toNat < 2 ^ 31 then 0 else (2 ^ 32 : Int)) := by
          rw [BitVec.toInt_eq_toNat_cond]
          split <;> omega
        refine ⟨if wm.toNat < 2 ^ 31 then 0 else -1, ?_⟩
        rw [heq]
        unfold imemReadS32Limbs
        dsimp only [imemReadNatLimbs]
        have hpow : (2 : Int) ^ (32 * (n + 1)) = (2 : Int) ^ (32 * n) * (2 ^ 32 : Int) := by
          rw [show 32 * (n + 1) = 32 * n + 32 by omega, Int.pow_add]
        rw [hpow]
        push_cast
        change (imemReadNatLimbs im ptr n : Int) + (2 : Int) ^ (32 * n) * wm.toInt = _
        rw [hwInt]
        split <;> grind
    obtain ⟨q, hq⟩ := hnat1
    let wn := im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * n)).toNat / 4))
    have hwInt : wn.toInt = (wn.toNat : Int) -
      (if wn.toNat < 2 ^ 31 then 0 else (2 ^ 32 : Int)) := by
      rw [BitVec.toInt_eq_toNat_cond]
      split <;> omega
    have hdiff : imemReadS32Limbs im ptr m - imemReadS32Limbs im ptr n =
        (2 : Int) ^ (32 * n + 32) * (q + if wn.toNat < 2 ^ 31 then 0 else 1) := by
      rw [hq]
      unfold imemReadS32Limbs
      dsimp only [imemReadNatLimbs]
      have hpow : (2 : Int) ^ (32 * (n + 1)) = (2 : Int) ^ (32 * n + 32) :=
        congrArg ((2 : Int) ^ ·) (by omega)
      have hpow2 : (2 : Int) ^ (32 * n + 32) = (2 : Int) ^ (32 * n) * (2 ^ 32 : Int) := by
        rw [Int.pow_add]
      rw [hpow]
      push_cast
      change (imemReadNatLimbs im ptr n : Int) + (2 : Int) ^ (32 * n) * (wn.toNat : Int) +
          (2 : Int) ^ (32 * n + 32) * q -
        ((imemReadNatLimbs im ptr n : Int) + (2 : Int) ^ (32 * n) * wn.toInt) = _
      rw [hwInt, hpow2]
      by_cases hltW : wn.toNat < 2 ^ 31
      · simp only [hltW, ↓reduceIte]
        grind
      · simp only [hltW, ↓reduceIte]
        grind
    rw [hdiff, Int.mul_emod_right]
  have hpowPos : ∀ k : Nat, (0 : Int) < (2 : Int) ^ k := fun k => by
    have : (0 : Nat) < 2 ^ k := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hbnd1 : -(2 : Int) ^ (32 * nu1 + 31) ≤ imemReadS32Limbs im ptr nu1 ∧
      imemReadS32Limbs im ptr nu1 < (2 : Int) ^ (32 * nu1 + 31) := by
    unfold imemReadS32Limbs
    have hnatLt : (imemReadNatLimbs im ptr nu1 : Int) < (2 : Int) ^ (32 * nu1) := by
      exact_mod_cast imemReadNatLimbs_lt im ptr nu1
    have hnatGe : (0 : Int) ≤ (imemReadNatLimbs im ptr nu1 : Int) := Int.natCast_nonneg _
    let w := im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * nu1)).toNat / 4))
    have hwLo : -(2 ^ 31 : Int) ≤ w.toInt := w.le_toInt
    have hwHi : w.toInt < (2 ^ 31 : Int) := w.toInt_lt
    have hpow : (2 : Int) ^ (32 * nu1 + 31) = (2 : Int) ^ (32 * nu1) * (2 ^ 31 : Int) := by
      rw [Int.pow_add]
    have hpos : (0 : Int) < (2 : Int) ^ (32 * nu1) := hpowPos (32 * nu1)
    rw [hpow]
    have h1 : (2 : Int) ^ (32 * nu1) * (-(2 ^ 31 : Int)) ≤ (2 : Int) ^ (32 * nu1) * w.toInt :=
      Int.mul_le_mul_of_nonneg_left hwLo (Int.le_of_lt hpos)
    have h2 : (2 : Int) ^ (32 * nu1) * w.toInt ≤ (2 : Int) ^ (32 * nu1) * (2 ^ 31 - 1 : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hpos)
    constructor <;> grind
  have hm := hmod nu1 nu2 hle
  have hpow2 : (2 : Int) ^ (32 * nu1 + 32) = 2 * (2 : Int) ^ (32 * nu1 + 31) := by
    rw [show 32 * nu1 + 32 = (32 * nu1 + 31) + 1 by omega, Int.pow_succ, Int.mul_comm]
  have hdvd : (2 : Int) ^ (32 * nu1 + 32) ∣
      imemReadS32Limbs im ptr nu2 - imemReadS32Limbs im ptr nu1 := Int.dvd_of_emod_eq_zero hm
  rcases hdvd with ⟨q, hq⟩
  have hpos : (0 : Int) < (2 : Int) ^ (32 * nu1 + 31) := hpowPos (32 * nu1 + 31)
  have hnn : (0 : Int) ≤ (2 : Int) ^ (32 * nu1 + 32) := Int.le_of_lt (hpowPos (32 * nu1 + 32))
  have hq0 : q = 0 := Classical.byContradiction fun hne => by
    rcases Int.lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 : Int) ^ (32 * nu1 + 32) * q ≤ -((2 : Int) ^ (32 * nu1 + 32)) := by
        have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) hnn
        simpa using this
      omega
    · have : (2 : Int) ^ (32 * nu1 + 32) ≤ (2 : Int) ^ (32 * nu1 + 32) * q := by
        have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ q by omega) hnn
        simpa using this
      omega
  rw [hq0, Int.mul_zero] at hq
  omega

private theorem imemReadS32Limbs_of_copyW {im₀ im₁ : Imem} {src dst : BitVec 32} {nu : Nat}
    (hsrc : isLocalWordAddr src ∧ src.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hdst : isLocalWordAddr dst ∧ dst.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hrw : imemReadWords im₁ dst (nu + 1) = imemReadWords im₀ src (nu + 1)) :
    imemReadS32Limbs im₁ dst nu = imemReadS32Limbs im₀ src nu := by
  have hword : ∀ k ≤ nu,
      im₁.readWord (BitVec.ofNat 10 ((dst + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
      im₀.readWord (BitVec.ofNat 10 ((src + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
    have hget : ∀ (im : Imem) (p : BitVec 32) (n k : Nat)
        (_ : p.toNat % 4 = 0) (_ : p.toNat + 4 * n ≤ 0x1000) (hk : k < n),
        (imemReadWords im p n)[k]'(by rw [imemReadWords_length]; exact hk) =
          im.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
      intro im p n
      induction n generalizing p with
      | zero => intro _ _ _ hk; cases hk
      | succ n ih =>
        intro k hal hfit hk
        cases k with
        | zero =>
          simp only [imemReadWords, List.getElem_cons_zero, Nat.mul_zero, BitVec.add_zero]
        | succ j =>
          simp only [imemReadWords, List.getElem_cons_succ]
          have hp4 : (p + 4#32).toNat = p.toNat + 4 := bv32_add_const_toNat (by omega)
          have hrec := ih (p + 4#32) j (by omega) (by omega) (by omega)
          rw [hrec]
          congr 2
          have ha : (p + 4#32 + BitVec.ofNat 32 (4 * j)).toNat = p.toNat + 4 + 4 * j := by
            rw [bv32_add_const_toNat (by omega), hp4]
          have hb : (p + BitVec.ofNat 32 (4 * (j + 1))).toNat = p.toNat + 4 * (j + 1) :=
            bv32_add_const_toNat (by omega)
          rw [ha, hb]
          congr 1
          omega
    intro k hk
    have h1 := hget im₁ dst (nu + 1) k hdst.1.2 hdst.2 (by omega)
    have h2 := hget im₀ src (nu + 1) k hsrc.1.2 hsrc.2 (by omega)
    rw [← h1, ← h2]
    exact congrArg (fun l => l[k]?) hrw |> fun h => by
      simp only [List.getElem?_eq_getElem
        (by rw [imemReadWords_length]; omega : k < (imemReadWords im₁ dst (nu + 1)).length),
        List.getElem?_eq_getElem
          (by rw [imemReadWords_length]; omega : k < (imemReadWords im₀ src (nu + 1)).length),
        Option.some.injEq] at h
      exact h
  have hnat : ∀ n ≤ nu, imemReadNatLimbs im₁ dst n = imemReadNatLimbs im₀ src n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ k ih =>
      dsimp only [imemReadNatLimbs]
      rw [ih (by omega), hword k (by omega)]
  unfold imemReadS32Limbs
  rw [hnat nu (Nat.le_refl nu), hword nu (Nat.le_refl nu)]

private theorem topWord_of_s32Limbs_pm1 (im : Imem) (ptr : BitVec 32) {v : Int}
    (hv : v = 1 ∨ v = -1) (h : imemReadS32Limbs im ptr 2 = v) :
    im.readWord (BitVec.ofNat 10 ((ptr + 8#32).toNat / 4)) =
      if v < 0 then 0xffffffff#32 else 0#32 := by
  let w := im.readWord (BitVec.ofNat 10 ((ptr + 8#32).toNat / 4))
  have hnatLt : (imemReadNatLimbs im ptr 2 : Int) < (2 ^ 64 : Int) := by
    exact_mod_cast imemReadNatLimbs_lt im ptr 2
  have hnatGe : (0 : Int) ≤ (imemReadNatLimbs im ptr 2 : Int) := Int.natCast_nonneg _
  have hEq : (imemReadNatLimbs im ptr 2 : Int) + (2 ^ 64 : Int) * w.toInt = v := by
    simpa [imemReadS32Limbs, w] using h
  rcases hv with rfl | rfl
  · have hw0 : w.toInt = 0 := by omega
    have hwN : w.toNat = 0 := by
      rw [BitVec.toInt_eq_toNat_cond] at hw0
      split at hw0 <;> omega
    have heq : w = 0#32 := BitVec.eq_of_toNat_eq (by simpa using hwN)
    simpa [w] using heq
  · have hwm1 : w.toInt = -1 := by omega
    have hwN : w.toNat = 2 ^ 32 - 1 := by
      rw [BitVec.toInt_eq_toNat_cond] at hwm1
      split at hwm1 <;> omega
    have heq : w = 0xffffffff#32 := BitVec.eq_of_toNat_eq (by simpa using hwN)
    simpa [w] using heq

/-! ## 2. SafeGCD `0x02b4..0x036a` Execution Theorem (`c1_safegcd_exec`) -/

private theorem sg_agree_pres (im₀ im₁ : Imem) {lo hi : Nat}
    (hag : imemAgreeOutside im₀ im₁ lo hi)
    (hlo : 905 ≤ lo ∧ (hi ≤ 912 ∨ 992 ≤ lo)) :
    ∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
      im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := by
  intro w hw
  apply hag w (by omega)
  rcases hw with rfl | ⟨h1, h2⟩ <;> omega

private theorem c1_sg_limbs_congr {im₀ im₁ : Imem} {ptr : BitVec 32} {base nu lo hi : Nat}
    (hag : imemAgreeOutside im₀ im₁ lo hi)
    (hptr : ptr.toNat = 4 * base) (hfit : 4 * base + 4 * nu < 2 ^ 32)
    (hdisj : ∀ k ≤ nu, base + k < 1024 ∧ (base + k < lo ∨ hi ≤ base + k)) :
    imemReadS32Limbs im₁ ptr nu = imemReadS32Limbs im₀ ptr nu := by
  apply imemReadS32Limbs_congr
  intro k hk
  have hidx : (ptr + BitVec.ofNat 32 (4 * k)).toNat / 4 = base + k := by
    have : (ptr + BitVec.ofNat 32 (4 * k)).toNat = 4 * base + 4 * k := by
      rw [bv32_add_const_toNat (by omega), hptr]
    omega
  rw [hidx]
  exact hag (base + k) (hdisj k hk).1 (hdisj k hk).2

private theorem c1_sg_batch_tail_exec (zRaw b : Nat) (s30 : DivstepState) (hlt19 : b < 19)
    (hzNz : ecdh4Freeze zRaw ≠ 0)
    (hs30 : s30 = mDivstep2N 30 ⟨(sgStateAt (ecdh4Freeze zRaw) b).m,
      (sgStateAt (ecdh4Freeze zRaw) b).f, (sgStateAt (ecdh4Freeze zRaw) b).g, SwarMat.id⟩)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x032c#32) (hsp : c₀.regs.get .sp = c1Sp)
    (ht1 : c₀.regs.get .t1 = BitVec.ofNat 32 (sgNuP256 b))
    (h905 : im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (19 - b))
    (h906 : im₀.readWord (BitVec.ofNat 10 906) = BitVec.ofInt 32 s30.mat.u)
    (h907 : im₀.readWord (BitVec.ofNat 10 907) = BitVec.ofInt 32 s30.mat.v)
    (h909 : im₀.readWord (BitVec.ofNat 10 909) = BitVec.ofInt 32 s30.mat.q)
    (h910 : im₀.readWord (BitVec.ofNat 10 910) = BitVec.ofInt 32 s30.mat.r)
    (hf2 : imemReadS32Limbs im₀ c1SgF (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).f)
    (hg2 : imemReadS32Limbs im₀ c1SgG (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).g) :
    let nu := sgNuP256 b
    CoreObsIoExec 1
      ([ [(0x032c#32, some (true, c1NuAddr, 4), .pure),
          (0x032e#32, some (false, c1ZeroQAddr, 4), .pure),
          (0x0330#32, some (false, c1MagAddr, 4), .pure),
          (0x0332#32, none, .pure), (0x0334#32, none, .pure),
          (0x0336#32, none, .pure), (0x0338#32, none, .pure)],
         sgUpdateFgC1Trace c1SgNf c1SgF c1SgG nu,
         [(0x033c#32, some (false, c1NuAddr, 4), .pure),
          (0x033e#32, some (false, c1CntAddr, 4), .pure),
          (0x0340#32, some (false, c1SgnAddr, 4), .pure),
          (0x0342#32, none, .pure), (0x0344#32, none, .pure),
          (0x0346#32, none, .pure), (0x0348#32, none, .pure)],
         sgUpdateFgC1Trace c1SgG c1SgF c1SgG nu,
         [(0x034c#32, none, .pure), (0x034e#32, none, .pure),
          (0x0350#32, some (false, c1NuAddr, 4), .pure),
          (0x0352#32, none, .pure), (0x0354#32, none, .pure)],
         copyWTrace 0x0c94 c1SgNf c1SgF (nu + 1),
         [(0x0358#32, none, .pure)] ].flatten)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x02e8#32 ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 908) = im₀.readWord (BitVec.ofNat 10 908) ∧
        (∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) ∧
        im'.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (20 - (b + 1)) ∧
        imemReadS32Limbs im' c1SgF (sgNuP256 (b + 1)) = (sgStateAt (ecdh4Freeze zRaw) (b + 1)).f ∧
        imemReadS32Limbs im' c1SgG (sgNuP256 (b + 1)) =
          (sgStateAt (ecdh4Freeze zRaw) (b + 1)).g) := by
  dsimp only
  let zFr := ecdh4Freeze zRaw
  have hzLt : zFr < p256 := ecdh4Freeze_lt zRaw
  have hzLt256 : zFr < 2 ^ 256 := Nat.lt_trans hzLt p256_lt_pow256
  have hzModNz : zFr % p256 ≠ 0 := by rwa [Nat.mod_eq_of_lt hzLt]
  let sb := sgStateAt zFr b
  have hsucc := sgStateAt_succ zFr b
  dsimp only at hsucc
  rw [← hs30] at hsucc
  have hrel := mDivstep2N_30_props sb.m sb.f sb.g (sgStateAt_f_odd zFr b)
  rw [← hs30] at hrel
  have huI := hrel.2.2.2.2.1
  have hvI := hrel.2.2.2.2.2.1
  have hqI := hrel.2.2.2.2.2.2.1
  have hrI := hrel.2.2.2.2.2.2.2
  have hdvdF : (2 ^ 30 : Int) ∣ (BitVec.ofInt 32 s30.mat.u).toInt * sb.f +
      (BitVec.ofInt 32 s30.mat.v).toInt * sb.g := by
    rw [huI, hvI, hrel.1]; exact ⟨s30.f, rfl⟩
  have hdvdG : (2 ^ 30 : Int) ∣ (BitVec.ofInt 32 s30.mat.q).toInt * sb.f +
      (BitVec.ofInt 32 s30.mat.r).toInt * sb.g := by
    rw [hqI, hrI, hrel.2.1]; exact ⟨s30.g, rfl⟩
  have hdivF : ((BitVec.ofInt 32 s30.mat.u).toInt * sb.f +
      (BitVec.ofInt 32 s30.mat.v).toInt * sb.g) / 2 ^ 30 = s30.f := by
    rw [huI, hvI, hrel.1, Int.mul_ediv_cancel_left _ (by decide)]
  have hdivG : ((BitVec.ofInt 32 s30.mat.q).toInt * sb.f +
      (BitVec.ofInt 32 s30.mat.r).toInt * sb.g) / 2 ^ 30 = s30.g := by
    rw [hqI, hrI, hrel.2.1, Int.mul_ediv_cancel_left _ (by decide)]
  have hnuLo : 2 ≤ sgNuP256 b := by unfold sgNuP256; split <;> omega
  have hnuHi : sgNuP256 b ≤ 8 := by unfold sgNuP256; split <;> omega
  have hcs := c1_cert_sg0
  unfold c1Chk_sg0 at hcs
  simp only [Bool.and_eq_true, beq_iff_eq] at hcs
  rcases hcs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    hd032c⟩, hd033c⟩, hd034c⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hj0338⟩, hj0348⟩, hj0354⟩, hj0358⟩
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
    List.nil_append]
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore 0x032c#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hr0sp : r₀.sp = c1Sp := hsp
  have hr0t1 : r₀.t1 = BitVec.ofNat 32 (sgNuP256 b) := ht1
  have h10 := (coreObsIoExec_of_slBlock4S hd032c r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him)
    (by
      dsimp only [SLBlock4PreS, c1B_032c, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr0sp]
      refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial⟩
      · unfold isCoreStackAddr coreStackBase c1Sp; decide
      · unfold isLocalWordAddr c1Sp; decide
      · unfold isLocalWordAddr c1Sp; decide)).1
  dsimp only [evalSLBlock4S, c1B_032c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at h10
  have hsp28 : r₀.sp + BitVec.setWidth 32 (28 : Int64).toBitVec = c1NuAddr := by rw [hr0sp]; decide
  have hsp8 : r₀.sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c1ZeroQAddr := by rw [hr0sp]; decide
  have hsp12 : r₀.sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c1MagAddr := by rw [hr0sp]; decide
  have hsp424 : r₀.sp + BitVec.setWidth 32 (424 : Int64).toBitVec = c1SgNf := by rw [hr0sp]; decide
  have hsp352 : r₀.sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c1SgF := by rw [hr0sp]; decide
  have hsp388 : r₀.sp + BitVec.setWidth 32 (388 : Int64).toBitVec = c1SgG := by rw [hr0sp]; decide
  rw [hr0t1, hsp28, hsp8, hsp12, hsp424, hsp352, hsp388] at h10
  simp only [show c1NuAddr.extractLsb' 2 10 = BitVec.ofNat 10 911 by decide,
    show c1ZeroQAddr.extractLsb' 2 10 = BitVec.ofNat 10 906 by decide,
    show c1MagAddr.extractLsb' 2 10 = BitVec.ofNat 10 907 by decide] at h10
  let im₃ := im₀.writeWord (BitVec.ofNat 10 911) (BitVec.ofNat 32 (sgNuP256 b))
  have hag3 : imemAgreeOutside im₀ im₃ 911 912 := c1_writeWord_agree im₀ 911 _ (by decide)
  have him3 : ImemMatchesImage im₃ (imgOfCore 1) := c1_imem_preserve him hag3 (by decide)
  have h911_3 : im₃.readWord (BitVec.ofNat 10 911) = BitVec.ofNat 32 (sgNuP256 b) :=
    WordMem.readWord_writeWord_same ..
  have h906_3 : im₃.readWord (BitVec.ofNat 10 906) = BitVec.ofInt 32 s30.mat.u :=
    (hag3 906 (by decide) (.inl (by decide))).trans h906
  have h907_3 : im₃.readWord (BitVec.ofNat 10 907) = BitVec.ofInt 32 s30.mat.v :=
    (hag3 907 (by decide) (.inl (by decide))).trans h907
  have h909_3 : im₃.readWord (BitVec.ofNat 10 909) = BitVec.ofInt 32 s30.mat.q :=
    (hag3 909 (by decide) (.inl (by decide))).trans h909
  have h910_3 : im₃.readWord (BitVec.ofNat 10 910) = BitVec.ofInt 32 s30.mat.r :=
    (hag3 910 (by decide) (.inl (by decide))).trans h910
  have h905_3 : im₃.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (19 - b) :=
    (hag3 905 (by decide) (.inl (by decide))).trans h905
  have h908_3 : im₃.readWord (BitVec.ofNat 10 908) = im₀.readWord (BitVec.ofNat 10 908) :=
    hag3 908 (by decide) (.inl (by decide))
  have hpres3 := sg_agree_pres im₀ im₃ hag3 ⟨by decide, .inl (by decide)⟩
  rw [h906_3, h907_3] at h10
  have hf3 : imemReadS32Limbs im₃ c1SgF (sgNuP256 b) = sb.f :=
    (c1_sg_limbs_congr hag3 (base := 992) (by decide) (by omega)
      (fun k hk => ⟨by omega, .inr (by omega)⟩)).trans hf2
  have hg3 : imemReadS32Limbs im₃ c1SgG (sgNuP256 b) = sb.g :=
    (c1_sg_limbs_congr hag3 (base := 1001) (by decide) (by omega)
      (fun k hk => ⟨by omega, .inr (by omega)⟩)).trans hg2
  have hnextB := divstep2_batch_next_bounds_p256 hzLt256 hzModNz b (by omega)
  rw [sgStateAt_to_divstep2Iter] at hnextB
  dsimp only at hnextB
  rw [hsucc] at hnextB
  have hnfStk : isCoreStackAddr 1 c1SgNf ∧ c1SgNf.toNat + 4 * (sgNuP256 b + 1) ≤ 0x1000 := by
    have : c1SgNf.toNat = 0x0fc8 := by decide
    have : coreStackBase 1 = 0x0dd0 := by decide
    refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  have hfLoc : isLocalWordAddr c1SgF ∧ c1SgF.toNat + 4 * (sgNuP256 b + 1) ≤ 0x1000 := by
    have : c1SgF.toNat = 0x0f80 := by decide
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hgLoc : isLocalWordAddr c1SgG ∧ c1SgG.toNat + 4 * (sgNuP256 b + 1) ≤ 0x1000 := by
    have : c1SgG.toNat = 0x0fa4 := by decide
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hgStk : isCoreStackAddr 1 c1SgG ∧ c1SgG.toNat + 4 * (sgNuP256 b + 1) ≤ 0x1000 := by
    have : c1SgG.toNat = 0x0fa4 := by decide
    have : coreStackBase 1 = 0x0dd0 := by decide
    refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  have hfStk : isCoreStackAddr 1 c1SgF ∧ c1SgF.toNat + 4 * (sgNuP256 b + 1) ≤ 0x1000 := by
    have : c1SgF.toNat = 0x0f80 := by decide
    have : coreStackBase 1 = 0x0dd0 := by decide
    refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  refine (h10.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨hc11, him11⟩ => ?_)
  subst hc11
  rw [him11]
  refine (c1_call_sgUpdFg hj0338 (by decide) (by decide)
    (outPtr := c1SgNf) (fPtr := c1SgF) (gPtr := c1SgG)
    (u := BitVec.ofInt 32 s30.mat.u) (v := BitVec.ofInt 32 s30.mat.v) (nu := sgNuP256 b)
    him3 rfl rfl rfl (by exact hr0sp) rfl rfl rfl rfl rfl rfl
    hnuLo hnuHi hnfStk (by decide) hfLoc hgLoc
    (.inr (.inl (by
      have h1 : c1SgF.toNat = 0x0f80 := by decide
      have h2 : c1SgNf.toNat = 0x0fc8 := by decide
      omega)))
    (.inr (.inl (by
      have h1 : c1SgG.toNat = 0x0fa4 := by decide
      have h2 : c1SgNf.toNat = 0x0fc8 := by decide
      omega)))
    (by rw [huI, hvI]; exact hrel.2.2.1)
    (by rw [hf3, hg3]; exact hdvdF)
    (by rw [hf3, hg3, hdivF]; exact hnextB.1)).trans
    (coreObsIoExec_pointwise fun c₁₂ im₁₂ h_pt => ?_)
  rcases h_pt with ⟨him12, hnt12, hnp12, hpc12, hsp12, _, hnf12, hag12⟩
  rw [hf3, hg3, hdivF] at hnf12
  have hnfLo : c1SgNf.toNat / 4 = 1010 := by decide
  rw [hnfLo] at hag12
  have h905_4 : im₁₂.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (19 - b) :=
    (hag12 905 (by decide) (.inl (by decide))).trans h905_3
  have h908_4 : im₁₂.readWord (BitVec.ofNat 10 908) = im₀.readWord (BitVec.ofNat 10 908) :=
    (hag12 908 (by decide) (.inl (by decide))).trans h908_3
  have h909_4 : im₁₂.readWord (BitVec.ofNat 10 909) = BitVec.ofInt 32 s30.mat.q :=
    (hag12 909 (by decide) (.inl (by decide))).trans h909_3
  have h910_4 : im₁₂.readWord (BitVec.ofNat 10 910) = BitVec.ofInt 32 s30.mat.r :=
    (hag12 910 (by decide) (.inl (by decide))).trans h910_3
  have h911_4 : im₁₂.readWord (BitVec.ofNat 10 911) = BitVec.ofNat 32 (sgNuP256 b) :=
    (hag12 911 (by decide) (.inl (by decide))).trans h911_3
  have hpres4 : ∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
      im₁₂.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw =>
    (sg_agree_pres im₃ im₁₂ hag12 ⟨by decide, .inr (by decide)⟩ w hw).trans (hpres3 w hw)
  have hf4 : imemReadS32Limbs im₁₂ c1SgF (sgNuP256 b) = sb.f :=
    (c1_sg_limbs_congr hag12 (base := 992) (by decide) (by omega)
      (fun k hk => ⟨by omega, .inl (by omega)⟩)).trans hf3
  have hg4 : imemReadS32Limbs im₁₂ c1SgG (sgNuP256 b) = sb.g :=
    (c1_sg_limbs_congr hag12 (base := 1001) (by decide) (by omega)
      (fun k hk => ⟨by omega, .inl (by omega)⟩)).trans hg3
  let r₁₂ := SRegs.ofCore c₁₂
  have hc12Eq : r₁₂.toCore 0x033c#32 = c₁₂ := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hr12sp : r₁₂.sp = c1Sp := hsp12
  have h12 := (coreObsIoExec_of_slBlock4S hd033c r₁₂ im₁₂ []
    (coreImemLoaded_of_imemMatchesImage 1 him12)
    (by
      dsimp only [SLBlock4PreS, c1B_033c, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr12sp]
      refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial⟩
      · unfold isLocalWordAddr c1Sp; decide
      · unfold isLocalWordAddr c1Sp; decide
      · unfold isLocalWordAddr c1Sp; decide)).1
  dsimp only [evalSLBlock4S, c1B_033c, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at h12
  have hsp28_12 : r₁₂.sp + BitVec.setWidth 32 (28 : Int64).toBitVec = c1NuAddr := by
    rw [hr12sp]; decide
  have hsp20_12 : r₁₂.sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c1CntAddr := by
    rw [hr12sp]; decide
  have hsp24_12 : r₁₂.sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c1SgnAddr := by
    rw [hr12sp]; decide
  have hsp388_12 : r₁₂.sp + BitVec.setWidth 32 (388 : Int64).toBitVec = c1SgG := by
    rw [hr12sp]; decide
  have hsp352_12 : r₁₂.sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c1SgF := by
    rw [hr12sp]; decide
  rw [hsp28_12, hsp20_12, hsp24_12, hsp388_12, hsp352_12] at h12
  simp only [show c1NuAddr.extractLsb' 2 10 = BitVec.ofNat 10 911 by decide,
    show c1CntAddr.extractLsb' 2 10 = BitVec.ofNat 10 909 by decide,
    show c1SgnAddr.extractLsb' 2 10 = BitVec.ofNat 10 910 by decide,
    h911_4, h909_4, h910_4, BitVec.zero_add] at h12
  refine (h12.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc12Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₃ im₁₃ ⟨hc13, him13⟩ => ?_)
  subst hc13 him13
  refine (c1_call_sgUpdFg hj0348 (by decide) (by decide)
    (outPtr := c1SgG) (fPtr := c1SgF) (gPtr := c1SgG)
    (u := BitVec.ofInt 32 s30.mat.q) (v := BitVec.ofInt 32 s30.mat.r) (nu := sgNuP256 b)
    him12 rfl rfl rfl (by exact hr12sp) rfl rfl rfl rfl rfl rfl
    hnuLo hnuHi hgStk (by decide) hfLoc hgLoc
    (.inr (.inl (by
      have h1 : c1SgF.toNat = 0x0f80 := by decide
      have h2 : c1SgG.toNat = 0x0fa4 := by decide
      omega)))
    (.inl rfl)
    (by rw [hqI, hrI]; exact hrel.2.2.2.1)
    (by rw [hf4, hg4]; exact hdvdG)
    (by rw [hf4, hg4, hdivG]; exact hnextB.2)).trans
    (coreObsIoExec_pointwise fun c₁₄ im₁₄ h_pt => ?_)
  rcases h_pt with ⟨him14, hnt14, hnp14, hpc14, hsp14, _, hg14, hag14⟩
  rw [hf4, hg4, hdivG] at hg14
  have hgLo : c1SgG.toNat / 4 = 1001 := by decide
  rw [hgLo] at hag14
  have h905_5 : im₁₄.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (19 - b) :=
    (hag14 905 (by decide) (.inl (by decide))).trans h905_4
  have h908_5 : im₁₄.readWord (BitVec.ofNat 10 908) = im₀.readWord (BitVec.ofNat 10 908) :=
    (hag14 908 (by decide) (.inl (by decide))).trans h908_4
  have h911_5 : im₁₄.readWord (BitVec.ofNat 10 911) = BitVec.ofNat 32 (sgNuP256 b) :=
    (hag14 911 (by decide) (.inl (by decide))).trans h911_4
  have hpres5 : ∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
      im₁₄.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw =>
    (sg_agree_pres im₁₃ im₁₄ hag14 ⟨by decide, .inr (by decide)⟩ w hw).trans (hpres4 w hw)
  have hnf14 : imemReadS32Limbs im₁₄ c1SgNf (sgNuP256 b) = s30.f :=
    (c1_sg_limbs_congr hag14 (base := 1010) (by decide) (by omega)
      (fun k hk => ⟨by omega, .inr (by omega)⟩)).trans hnf12
  let r₁₄ := SRegs.ofCore c₁₄
  have hc14Eq : r₁₄.toCore 0x034c#32 = c₁₄ := by rw [← hpc14]; exact SRegs.toCore_ofCore hnt14 hnp14
  have hr14sp : r₁₄.sp = c1Sp := hsp14
  have h14 := (coreObsIoExec_of_slBlock4S hd034c r₁₄ im₁₄ []
    (coreImemLoaded_of_imemMatchesImage 1 him14)
    (by
      dsimp only [SLBlock4PreS, c1B_034c, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr14sp]
      refine ⟨trivial, trivial, ?_, trivial, trivial⟩
      unfold isLocalWordAddr c1Sp; decide)).1
  dsimp only [evalSLBlock4S, c1B_034c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at h14
  have hsp424_14 : r₁₄.sp + BitVec.setWidth 32 (424 : Int64).toBitVec = c1SgNf := by
    rw [hr14sp]; decide
  have hsp352_14 : r₁₄.sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c1SgF := by
    rw [hr14sp]; decide
  have hsp28_14 : r₁₄.sp + BitVec.setWidth 32 (28 : Int64).toBitVec = c1NuAddr := by
    rw [hr14sp]; decide
  rw [hsp424_14, hsp352_14, hsp28_14] at h14
  simp only [show c1NuAddr.extractLsb' 2 10 = BitVec.ofNat 10 911 by decide, h911_5] at h14
  have hnu1 : BitVec.ofNat 32 (sgNuP256 b) + BitVec.setWidth 32 (1 : Int64).toBitVec =
      BitVec.ofNat 32 (sgNuP256 b + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1v : (BitVec.setWidth 32 (1 : Int64).toBitVec).toNat = 1 := by decide
    rw [h1v]
    omega
  rw [hnu1] at h14
  refine (h14.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc14Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₅ im₁₅ ⟨hc15, him15⟩ => ?_)
  subst hc15 him15
  refine (c1_call_copyW hj0354 (by decide) (by decide)
    (src := c1SgNf) (dst := c1SgF) (n := sgNuP256 b + 1)
    him14 rfl rfl rfl (by exact hr14sp) rfl rfl rfl (by omega) (by omega)
    ⟨c1_local_of_stack hnfStk.1, hnfStk.2⟩ hfStk (by decide)
    (.inr (by
      have h1 : c1SgF.toNat = 0x0f80 := by decide
      have h2 : c1SgNf.toNat = 0x0fc8 := by decide
      omega))).trans
    (coreObsIoExec_pointwise fun c₁₆ im₁₆ h_pt => ?_)
  rcases h_pt with ⟨him16, hnt16, hnp16, hpc16, hsp16, hrw16, hag16⟩
  have hfLo : c1SgF.toNat / 4 = 992 := by decide
  rw [hfLo] at hag16
  have hf16 : imemReadS32Limbs im₁₆ c1SgF (sgNuP256 b) = s30.f :=
    (imemReadS32Limbs_of_copyW ⟨c1_local_of_stack hnfStk.1, hnfStk.2⟩ hfLoc hrw16).trans hnf14
  have hg16 : imemReadS32Limbs im₁₆ c1SgG (sgNuP256 b) = s30.g :=
    (c1_sg_limbs_congr hag16 (base := 1001) (by decide) (by omega)
      (fun k hk => ⟨by omega, .inr (by omega)⟩)).trans hg14
  have hnuMono : sgNuP256 (b + 1) ≤ sgNuP256 b := by unfold sgNuP256; split <;> split <;> omega
  have hnextFit := divstep2_batch_bounds_p256 hzLt256 hzModNz (b + 1) (by omega)
  rw [sgStateAt_to_divstep2Iter] at hnextFit
  dsimp only at hnextFit
  rw [hsucc] at hnextFit
  have hf16' : imemReadS32Limbs im₁₆ c1SgF (sgNuP256 (b + 1)) = (sgStateAt zFr (b + 1)).f := by
    rw [hsucc]
    exact (imemReadS32Limbs_shrink im₁₆ c1SgF hnuMono (hf16.symm ▸ hnextFit.1)).trans hf16
  have hg16' : imemReadS32Limbs im₁₆ c1SgG (sgNuP256 (b + 1)) = (sgStateAt zFr (b + 1)).g := by
    rw [hsucc]
    exact (imemReadS32Limbs_shrink im₁₆ c1SgG hnuMono (hg16.symm ▸ hnextFit.2.1)).trans hg16
  have h905_6 : im₁₆.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (20 - (b + 1)) := by
    rw [show 20 - (b + 1) = 19 - b by omega]
    exact (hag16 905 (by decide) (.inl (by decide))).trans h905_5
  have h908_6 : im₁₆.readWord (BitVec.ofNat 10 908) = im₀.readWord (BitVec.ofNat 10 908) :=
    (hag16 908 (by decide) (.inl (by decide))).trans h908_5
  have hpres6 : ∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
      im₁₆.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw =>
    (sg_agree_pres im₁₅ im₁₆ hag16 ⟨by decide, .inr (by decide)⟩ w hw).trans (hpres5 w hw)
  let r₁₆ := SRegs.ofCore c₁₆
  have hc16Eq : r₁₆.toCore 0x0358#32 = c₁₆ := by rw [← hpc16]; exact SRegs.toCore_ofCore hnt16 hnp16
  have hj := jal0S_exec hj0358 r₁₆ im₁₆ (coreImemLoaded_of_imemMatchesImage 1 him16)
    (tgtPc := 0x02e8) (by decide)
  refine (hj.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc16Eq.symm, himx⟩)
    fun c' im' ⟨hc', him'⟩ => ?_)
  subst hc' him'
  exact ⟨him16, rfl, rfl, rfl, hsp16, h908_6, hpres6, h905_6, hf16', hg16'⟩

private theorem c1_mkSgRunAux_batches (n zRaw e0 b : Nat) :
    let sb := sgStateAt (ecdh4Freeze zRaw) b
    let s30 := mDivstep2N 30 ⟨sb.m, sb.f, sb.g, SwarMat.id⟩
    (mkSgRunAux n zRaw e0).batches b =
      { mIn := sb.m, fIn := sb.f, gIn := sb.g,
        mOut := s30.m, fOut := s30.f, gOut := s30.g,
        u := BitVec.ofInt 32 s30.mat.u, v := BitVec.ofInt 32 s30.mat.v,
        q := BitVec.ofInt 32 s30.mat.q, r := BitVec.ofInt 32 s30.mat.r,
        f0Out := BitVec.ofInt 32 s30.f, g0Out := BitVec.ofInt 32 s30.g } := rfl

private theorem c1_mkSgRun_batches (zRaw e0 b : Nat) :
    let sb := sgStateAt (ecdh4Freeze zRaw) b
    let s30 := mDivstep2N 30 ⟨sb.m, sb.f, sb.g, SwarMat.id⟩
    (mkSgRun zRaw e0).batches b =
      { mIn := sb.m, fIn := sb.f, gIn := sb.g,
        mOut := s30.m, fOut := s30.f, gOut := s30.g,
        u := BitVec.ofInt 32 s30.mat.u, v := BitVec.ofInt 32 s30.mat.v,
        q := BitVec.ofInt 32 s30.mat.q, r := BitVec.ofInt 32 s30.mat.r,
        f0Out := BitVec.ofInt 32 s30.f, g0Out := BitVec.ofInt 32 s30.g } := by
  rw [mkSgRun]
  exact c1_mkSgRunAux_batches 20 zRaw e0 b

private theorem c1_sg_batch_mid_exec (zRaw b : Nat) (s30 : DivstepState) (hlt19 : b < 19)
    (hs30 : s30 = mDivstep2N 30 ⟨(sgStateAt (ecdh4Freeze zRaw) b).m,
      (sgStateAt (ecdh4Freeze zRaw) b).f, (sgStateAt (ecdh4Freeze zRaw) b).g, SwarMat.id⟩)
    {c₀ : BioCoreState} {im₂ : Imem}
    (him2 : ImemMatchesImage im₂ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0306#32) (hsp : c₀.regs.get .sp = c1Sp)
    (ha1 : c₀.regs.get .a1 = c1SgF) (ha2 : c₀.regs.get .a2 = c1SgG)
    (hs0 : c₀.regs.get .s0 = BitVec.ofInt 32 s30.mat.u)
    (hs1 : c₀.regs.get .s1 = BitVec.ofInt 32 s30.mat.v)
    (h905_2 : im₂.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (19 - b))
    (h909_2 : im₂.readWord (BitVec.ofNat 10 909) = BitVec.ofInt 32 s30.mat.q)
    (h910_2 : im₂.readWord (BitVec.ofNat 10 910) = BitVec.ofInt 32 s30.mat.r)
    (hf2 : imemReadS32Limbs im₂ c1SgF (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).f)
    (hg2 : imemReadS32Limbs im₂ c1SgG (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).g) :
    CoreObsIoExec 1
      ([(0x0306#32, none, .pure)] ++
       sgLimb0C1Trace c1SgF c1SgG ++
       [(0x030a#32, none, .fifoPush 2 (BitVec.ofInt 32 s30.f)),
        (0x030c#32, some (false, c1CntAddr, 4), .pure),
        (0x030e#32, some (false, c1SgnAddr, 4), .pure), (0x0310#32, none, .pure)] ++
       sgLimb0C1Trace c1SgF c1SgG ++
       [(0x0314#32, none, .fifoPush 2 (BitVec.ofInt 32 s30.g)),
        (0x0316#32, some (false, c1IterAddr, 4), .pure),
        (0x0318#32, none, .pure), (0x031c#32, none, .pure),
        (0x031e#32, none, .pure), (0x0324#32, none, .pure),
        (0x0326#32, none, .pure)] ++
       if b < 12 then [(0x032a#32, none, .pure)] else [])
      (fun c im => c = c₀ ∧ im = im₂)
      (fun c' im' =>
        im' = im₂ ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x032c#32 ∧ c'.regs.get .sp = c1Sp ∧
        c'.regs.get .t1 = BitVec.ofNat 32 (sgNuP256 b)) := by
  let zFr := ecdh4Freeze zRaw
  let sb := sgStateAt zFr b
  have hrel := mDivstep2N_30_props sb.m sb.f sb.g (sgStateAt_f_odd zFr b)
  rw [← hs30] at hrel
  have huI := hrel.2.2.2.2.1
  have hvI := hrel.2.2.2.2.2.1
  have hqI := hrel.2.2.2.2.2.2.1
  have hrI := hrel.2.2.2.2.2.2.2
  have hnuLo : 2 ≤ sgNuP256 b := by unfold sgNuP256; split <;> omega
  have hfMod2 : sb.f % (2 ^ 64 : Int) =
      ((im₂.readWord (BitVec.ofNat 10 (c1SgF.toNat / 4))).toNat : Int) +
      2 ^ 32 * ((im₂.readWord (BitVec.ofNat 10 ((c1SgF + 4#32).toNat / 4))).toNat : Int) := by
    rw [← hf2]
    exact imemReadS32Limbs_mod64 im₂ c1SgF hnuLo
  have hgMod2 : sb.g % (2 ^ 64 : Int) =
      ((im₂.readWord (BitVec.ofNat 10 (c1SgG.toNat / 4))).toNat : Int) +
      2 ^ 32 * ((im₂.readWord (BitVec.ofNat 10 ((c1SgG + 4#32).toNat / 4))).toNat : Int) := by
    rw [← hg2]
    exact imemReadS32Limbs_mod64 im₂ c1SgG hnuLo
  have hdvdF : (2 ^ 30 : Int) ∣ (BitVec.ofInt 32 s30.mat.u).toInt * sb.f +
      (BitVec.ofInt 32 s30.mat.v).toInt * sb.g := by
    rw [huI, hvI, hrel.1]; exact ⟨s30.f, rfl⟩
  have hdvdG : (2 ^ 30 : Int) ∣ (BitVec.ofInt 32 s30.mat.q).toInt * sb.f +
      (BitVec.ofInt 32 s30.mat.r).toInt * sb.g := by
    rw [hqI, hrI, hrel.2.1]; exact ⟨s30.g, rfl⟩
  have hdivF : ((BitVec.ofInt 32 s30.mat.u).toInt * sb.f +
      (BitVec.ofInt 32 s30.mat.v).toInt * sb.g) / 2 ^ 30 = s30.f := by
    rw [huI, hvI, hrel.1, Int.mul_ediv_cancel_left _ (by decide)]
  have hdivG : ((BitVec.ofInt 32 s30.mat.q).toInt * sb.f +
      (BitVec.ofInt 32 s30.mat.r).toInt * sb.g) / 2 ^ 30 = s30.g := by
    rw [hqI, hrI, hrel.2.1, Int.mul_ediv_cancel_left _ (by decide)]
  have hcs := c1_cert_sg0
  unfold c1Chk_sg0 at hcs
  simp only [Bool.and_eq_true, beq_iff_eq] at hcs
  rcases hcs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hd030a⟩, hd0314⟩, _⟩,
    hd0324⟩, hd032a⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hj0306⟩, hj0310⟩, hb031e⟩,
    hb0326⟩, _⟩, _⟩, _⟩, _⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine (c1_call_sgLimb0 hj0306 (by decide) (by decide)
    (fPtr := c1SgF) (gPtr := c1SgG)
    (u := BitVec.ofInt 32 s30.mat.u) (v := BitVec.ofInt 32 s30.mat.v) (f := sb.f) (g := sb.g)
    him2 hnt hnp hpc hsp ha1 ha2 hs0 hs1
    (by unfold isLocalWordAddr c1SgF; decide) (by unfold isLocalWordAddr c1SgG; decide)
    hfMod2 hgMod2 hdvdF).trans
    (coreObsIoExec_pointwise fun c₄ im₄ h_pt => ?_)
  rcases h_pt with ⟨him4, _, hnt4, hnp4, hpc4, hsp4', ha1_4, ha2_4, ha3_4⟩
  rw [him4]
  rw [hdivF] at ha3_4
  let r₄ := SRegs.ofCore c₄
  have hc4Eq : r₄.toCore 0x030a#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hr4sp : r₄.sp = c1Sp := hsp4'
  have hr4a1 : r₄.a1 = c1SgF := ha1_4
  have hr4a2 : r₄.a2 = c1SgG := ha2_4
  have hr4a3 : r₄.a3 = BitVec.ofInt 32 s30.f := ha3_4
  have h4 := (coreObsIoExec_of_slBlock4S hd030a r₄ im₂ []
    (coreImemLoaded_of_imemMatchesImage 1 him2)
    (by
      dsimp only [SLBlock4PreS, c1B_030a, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr4sp]
      refine ⟨trivial, ?_, ?_, trivial⟩
      · unfold isLocalWordAddr c1Sp; decide
      · unfold isLocalWordAddr c1Sp; decide)).1
  dsimp only [evalSLBlock4S, c1B_030a, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at h4
  have hsp20_4 : r₄.sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c1CntAddr := by
    rw [hr4sp]; decide
  have hsp24_4 : r₄.sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c1SgnAddr := by
    rw [hr4sp]; decide
  rw [hr4a3, hsp20_4, hsp24_4] at h4
  simp only [show c1CntAddr.extractLsb' 2 10 = BitVec.ofNat 10 909 by decide,
    show c1SgnAddr.extractLsb' 2 10 = BitVec.ofNat 10 910 by decide, h909_2, h910_2] at h4
  refine (h4.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc4Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c1_call_sgLimb0 hj0310 (by decide) (by decide)
    (fPtr := c1SgF) (gPtr := c1SgG)
    (u := BitVec.ofInt 32 s30.mat.q) (v := BitVec.ofInt 32 s30.mat.r) (f := sb.f) (g := sb.g)
    him2 rfl rfl rfl (by exact hr4sp) (by exact hr4a1) (by exact hr4a2) rfl rfl
    (by unfold isLocalWordAddr c1SgF; decide) (by unfold isLocalWordAddr c1SgG; decide)
    hfMod2 hgMod2 hdvdG).trans
    (coreObsIoExec_pointwise fun c₆ im₆ h_pt => ?_)
  rcases h_pt with ⟨him6, _, hnt6, hnp6, hpc6, hsp6, _, _, ha3_6⟩
  rw [him6]
  rw [hdivG] at ha3_6
  let r₆ := SRegs.ofCore c₆
  have hc6Eq : r₆.toCore 0x0314#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hr6sp : r₆.sp = c1Sp := hsp6
  have hr6a3 : r₆.a3 = BitVec.ofInt 32 s30.g := ha3_6
  have h6 := (coreObsIoExec_of_slBlock4S hd0314 r₆ im₅ []
    (coreImemLoaded_of_imemMatchesImage 1 him2)
    (by
      dsimp only [SLBlock4PreS, c1B_0314, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr6sp]
      refine ⟨trivial, ?_, trivial, trivial, trivial⟩
      unfold isLocalWordAddr c1Sp; decide)).1
  dsimp only [evalSLBlock4S, c1B_0314, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at h6
  have hsp4_6 : r₆.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr := by
    rw [hr6sp]; decide
  have hidx905 : c1IterAddr.extractLsb' 2 10 = BitVec.ofNat 10 905 := by decide
  rw [hr6a3, hsp4_6, hidx905, h905_2] at h6
  have hinc : BitVec.ofNat 32 (19 - b) + BitVec.setWidth 32 (1 : Int64).toBitVec =
      BitVec.ofNat 32 (20 - b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1v : (BitVec.setWidth 32 (1 : Int64).toBitVec).toNat = 1 := by decide
    rw [h1v]
    omega
  rw [hinc] at h6
  simp only [BitVec.zero_add, show BitVec.setWidth 32 (2 : Int64).toBitVec = 2#32 from rfl] at h6
  refine (h6.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc6Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7 him7
  have ht1I : (BitVec.ofNat 32 (20 - b)).toInt = ((20 - b : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 20 - b < 2 ^ 32)]
    rw [ite_eq_left_iff.mpr (by omega)]
  have hbge1 : evalBrCond 3 (BitVec.ofNat 32 (20 - b)) 2#32 = true := by
    have h2I : (2#32 : BitVec 32).toInt = 2 := by decide
    simp only [evalBrCond, BitVec.slt_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  let r₇ : SRegs := { r₆ with
    a3 := BitVec.ofInt 32 s30.g, t0 := BitVec.ofNat 32 (19 - b),
    t1 := BitVec.ofNat 32 (20 - b), a4 := 2#32 }
  have hbr1 := branchS_exec hb031e r₇ im₇ (coreImemLoaded_of_imemMatchesImage 1 him2)
    (taken := true) (nextPc := 0x0324) hbge1 (by decide)
  refine hbr1.trans (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
  subst hc8 him8
  have h8 := (coreObsIoExec_of_slBlock4S hd0324 r₇ im₈ []
    (coreImemLoaded_of_imemMatchesImage 1 him2)
    ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c1B_0324, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set, r₇] at h8
  simp only [BitVec.zero_add, show BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 from rfl] at h8
  refine h8.trans (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9 him9
  let r₉ : SRegs := { r₆ with
    a3 := BitVec.ofInt 32 s30.g, t0 := BitVec.ofNat 32 (19 - b),
    t1 := BitVec.ofNat 32 (20 - b), a4 := 8#32 }
  have h8I : (8#32 : BitVec 32).toInt = 8 := by decide
  by_cases h12 : b < 12
  · have hnu8 : sgNuP256 b = 8 := by unfold sgNuP256; split <;> omega
    have hf : evalBrCond 3 8#32 (BitVec.ofNat 32 (20 - b)) = false := by
      simp only [evalBrCond, BitVec.slt_eq_decide, Bool.not_eq_false', decide_eq_true_eq]
      omega
    simp only [h12, ↓reduceIte]
    have hbr2 := branchS_exec hb0326 r₉ im₉
      (coreImemLoaded_of_imemMatchesImage 1 him2) (taken := false) (nextPc := 0x032a)
      hf (by decide)
    refine hbr2.trans (coreObsIoExec_pointwise fun ca ima ⟨hca, hima⟩ => ?_)
    subst hca hima
    have ha := (coreObsIoExec_of_slBlock4S hd032a r₉ ima []
      (coreImemLoaded_of_imemMatchesImage 1 him2)
      ⟨trivial, trivial⟩).1
    dsimp only [evalSLBlock4S, c1B_032a, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set, r₉] at ha
    refine ha.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    refine ⟨rfl, rfl, rfl, rfl, hr6sp, ?_⟩
    change 0#32 + _ = _; rw [BitVec.zero_add, hnu8]; rfl
  · have hnuB : sgNuP256 b = 20 - b := by unfold sgNuP256; split <;> omega
    have ht : evalBrCond 3 8#32 (BitVec.ofNat 32 (20 - b)) = true := by
      simp only [evalBrCond, BitVec.slt_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    simp only [h12, ↓reduceIte]
    have hbr2 := branchS_exec hb0326 r₉ im₉
      (coreImemLoaded_of_imemMatchesImage 1 him2) (taken := true) (nextPc := 0x032c)
      ht (by decide)
    refine hbr2.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    refine ⟨rfl, rfl, rfl, rfl, hr6sp, ?_⟩
    change _ = BitVec.ofNat 32 (sgNuP256 b); rw [hnuB]; rfl

private theorem sg_batch_flatten_split
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : List CoreStepSpec) :
    [p0, [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13].flatten].flatten =
    p0 ++ (p1 ++ ((p2 ++ p3 ++ p4 ++ p5 ++ p6) ++ [p7, p8, p9, p10, p11, p12, p13].flatten)) := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem c1_sg_batch_02f6_exec (zRaw b : Nat) (s30 : DivstepState)
    {c₀ : BioCoreState} {im₁ : Imem}
    (him1 : ImemMatchesImage im₁ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02f6#32) (hsp : c₀.regs.get .sp = c1Sp)
    (hs0 : c₀.regs.get .s0 = BitVec.ofInt 32 s30.mat.u)
    (hs1 : c₀.regs.get .s1 = BitVec.ofInt 32 s30.mat.v)
    (h905_1 : im₁.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (19 - b))
    (hf1 : imemReadS32Limbs im₁ c1SgF (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).f)
    (hg1 : imemReadS32Limbs im₁ c1SgG (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).g) :
    CoreObsIoExec 1
      [(0x02f6#32, none, .fifoPop 3 (BitVec.ofInt 32 s30.mat.q)),
       (0x02f8#32, none, .fifoPop 3 (BitVec.ofInt 32 s30.mat.r)),
       (0x02fa#32, some (true, c1ZeroQAddr, 4), .pure),
       (0x02fc#32, some (true, c1MagAddr, 4), .pure),
       (0x02fe#32, some (true, c1CntAddr, 4), .pure),
       (0x0300#32, some (true, c1SgnAddr, 4), .pure),
       (0x0302#32, none, .pure), (0x0304#32, none, .pure)]
      (fun c im => c = c₀ ∧ im = im₁)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0306#32 ∧ c'.regs.get .sp = c1Sp ∧
        c'.regs.get .a1 = c1SgF ∧ c'.regs.get .a2 = c1SgG ∧
        c'.regs.get .s0 = BitVec.ofInt 32 s30.mat.u ∧
        c'.regs.get .s1 = BitVec.ofInt 32 s30.mat.v ∧
        im'.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (19 - b) ∧
        im'.readWord (BitVec.ofNat 10 906) = BitVec.ofInt 32 s30.mat.u ∧
        im'.readWord (BitVec.ofNat 10 907) = BitVec.ofInt 32 s30.mat.v ∧
        im'.readWord (BitVec.ofNat 10 908) = im₁.readWord (BitVec.ofNat 10 908) ∧
        im'.readWord (BitVec.ofNat 10 909) = BitVec.ofInt 32 s30.mat.q ∧
        im'.readWord (BitVec.ofNat 10 910) = BitVec.ofInt 32 s30.mat.r ∧
        (∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
          im'.readWord (BitVec.ofNat 10 w) = im₁.readWord (BitVec.ofNat 10 w)) ∧
        imemReadS32Limbs im' c1SgF (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).f ∧
        imemReadS32Limbs im' c1SgG (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).g) := by
  have hcs := c1_cert_sg0
  unfold c1Chk_sg0 at hcs
  simp only [Bool.and_eq_true, beq_iff_eq] at hcs
  rcases hcs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hd02f6⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  let r₁ := SRegs.ofCore c₀
  have hc0Eq : r₁.toCore 0x02f6#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hr1sp : r₁.sp = c1Sp := hsp
  have hr1s0 : r₁.s0 = BitVec.ofInt 32 s30.mat.u := hs0
  have hr1s1 : r₁.s1 = BitVec.ofInt 32 s30.mat.v := hs1
  have h2 := (coreObsIoExec_of_slBlock4S hd02f6 r₁ im₁
    [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r]
    (coreImemLoaded_of_imemMatchesImage 1 him1)
    (by
      dsimp only [SLBlock4PreS, c1B_02f6, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr1sp]
      refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, trivial, trivial, trivial⟩
      · unfold isCoreStackAddr coreStackBase c1Sp; decide
      · unfold isCoreStackAddr coreStackBase c1Sp; decide
      · unfold isCoreStackAddr coreStackBase c1Sp; decide
      · unfold isCoreStackAddr coreStackBase c1Sp; decide)).1
  dsimp only [evalSLBlock4S, c1B_02f6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set, List.headD_cons, List.tail_cons] at h2
  have hsp8 : r₁.sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c1ZeroQAddr := by rw [hr1sp]; decide
  have hsp12 : r₁.sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c1MagAddr := by rw [hr1sp]; decide
  have hsp20 : r₁.sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c1CntAddr := by rw [hr1sp]; decide
  have hsp24 : r₁.sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c1SgnAddr := by rw [hr1sp]; decide
  have hsp352 : r₁.sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c1SgF := by rw [hr1sp]; decide
  have hsp388 : r₁.sp + BitVec.setWidth 32 (388 : Int64).toBitVec = c1SgG := by rw [hr1sp]; decide
  rw [hr1s0, hr1s1, hsp8, hsp12, hsp20, hsp24, hsp352, hsp388] at h2
  simp only [show c1ZeroQAddr.extractLsb' 2 10 = BitVec.ofNat 10 906 by decide,
    show c1MagAddr.extractLsb' 2 10 = BitVec.ofNat 10 907 by decide,
    show c1CntAddr.extractLsb' 2 10 = BitVec.ofNat 10 909 by decide,
    show c1SgnAddr.extractLsb' 2 10 = BitVec.ofNat 10 910 by decide] at h2
  let im₂ := (((im₁.writeWord (BitVec.ofNat 10 906) (BitVec.ofInt 32 s30.mat.u)).writeWord
    (BitVec.ofNat 10 907) (BitVec.ofInt 32 s30.mat.v)).writeWord
    (BitVec.ofNat 10 909) (BitVec.ofInt 32 s30.mat.q)).writeWord
    (BitVec.ofNat 10 910) (BitVec.ofInt 32 s30.mat.r)
  have hag2 : imemAgreeOutside im₁ im₂ 906 911 := by
    intro w hw hout
    have hw6 : BitVec.ofNat 10 906 ≠ BitVec.ofNat 10 w := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    have hw7 : BitVec.ofNat 10 907 ≠ BitVec.ofNat 10 w := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    have hw9 : BitVec.ofNat 10 909 ≠ BitVec.ofNat 10 w := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    have hw10 : BitVec.ofNat 10 910 ≠ BitVec.ofNat 10 w := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    simp only [im₂]
    rw [WordMem.readWord_writeWord_ne _ hw10, WordMem.readWord_writeWord_ne _ hw9,
      WordMem.readWord_writeWord_ne _ hw7, WordMem.readWord_writeWord_ne _ hw6]
  have him2 : ImemMatchesImage im₂ (imgOfCore 1) := c1_imem_preserve him1 hag2 (by decide)
  have h905_2 : im₂.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (19 - b) :=
    (hag2 905 (by decide) (.inl (by decide))).trans h905_1
  have h906_2 : im₂.readWord (BitVec.ofNat 10 906) = BitVec.ofInt 32 s30.mat.u := by
    simp only [im₂]
    rw [WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide),
      WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_same]
  have h907_2 : im₂.readWord (BitVec.ofNat 10 907) = BitVec.ofInt 32 s30.mat.v := by
    simp only [im₂]
    rw [WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide),
      WordMem.readWord_writeWord_same]
  have h908_2 : im₂.readWord (BitVec.ofNat 10 908) = im₁.readWord (BitVec.ofNat 10 908) := by
    simp only [im₂]
    rw [WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide),
      WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide)]
  have h909_2 : im₂.readWord (BitVec.ofNat 10 909) = BitVec.ofInt 32 s30.mat.q := by
    simp only [im₂]
    rw [WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_same]
  have h910_2 : im₂.readWord (BitVec.ofNat 10 910) = BitVec.ofInt 32 s30.mat.r := by
    simp only [im₂]
    rw [WordMem.readWord_writeWord_same]
  have hpres2 := sg_agree_pres im₁ im₂ hag2 ⟨by decide, .inl (by decide)⟩
  have hnuHi : sgNuP256 b ≤ 8 := by unfold sgNuP256; split <;> omega
  have hf2 : imemReadS32Limbs im₂ c1SgF (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).f :=
    (c1_sg_limbs_congr hag2 (base := 992) (by decide) (by omega)
      (fun k hk => ⟨by omega, .inr (by omega)⟩)).trans hf1
  have hg2 : imemReadS32Limbs im₂ c1SgG (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).g :=
    (c1_sg_limbs_congr hag2 (base := 1001) (by decide) (by omega)
      (fun k hk => ⟨by omega, .inr (by omega)⟩)).trans hg1
  refine h2.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0Eq.symm, himx⟩) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc'
  rw [him']
  exact ⟨him2, rfl, rfl, rfl, hr1sp, rfl, rfl, rfl, rfl,
    h905_2, h906_2, h907_2, h908_2, h909_2, h910_2, hpres2, hf2, hg2⟩

private theorem c1_sg_batch_02e8_exec (zRaw b : Nat) (s30 : DivstepState) (hb : b < 20)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02e8#32) (hsp : c₀.regs.get .sp = c1Sp)
    (hremW : im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (20 - b))
    (hfVal : imemReadS32Limbs im₀ c1SgF (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).f)
    (hgVal : imemReadS32Limbs im₀ c1SgG (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).g) :
    CoreObsIoExec 1
      [(0x02e8#32, none, .fifoPop 3 (BitVec.ofInt 32 s30.mat.u)),
       (0x02ea#32, none, .fifoPop 3 (BitVec.ofInt 32 s30.mat.v)),
       (0x02ec#32, some (false, c1IterAddr, 4), .pure),
       (0x02ee#32, none, .pure),
       (0x02f0#32, some (true, c1IterAddr, 4), .pure),
       (0x02f2#32, none, .pure)]
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if b = 19 then 0x035a#32 else 0x02f6#32) ∧ c'.regs.get .sp = c1Sp ∧
        c'.regs.get .s0 = BitVec.ofInt 32 s30.mat.u ∧
        c'.regs.get .s1 = BitVec.ofInt 32 s30.mat.v ∧
        im'.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (19 - b) ∧
        im'.readWord (BitVec.ofNat 10 908) = im₀.readWord (BitVec.ofNat 10 908) ∧
        (∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) ∧
        imemReadS32Limbs im' c1SgF (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).f ∧
        imemReadS32Limbs im' c1SgG (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).g) := by
  have hcs := c1_cert_sg0
  unfold c1Chk_sg0 at hcs
  simp only [Bool.and_eq_true, beq_iff_eq] at hcs
  rcases hcs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hd02e8⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hb02f2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore 0x02e8#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hr0sp : r₀.sp = c1Sp := hsp
  have h1 := (coreObsIoExec_of_slBlock4S hd02e8 r₀ im₀
    [BitVec.ofInt 32 s30.mat.u, BitVec.ofInt 32 s30.mat.v]
    (coreImemLoaded_of_imemMatchesImage 1 him)
    (by
      dsimp only [SLBlock4PreS, c1B_02e8, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr0sp]
      refine ⟨by simp, by simp, ?_, trivial, ?_, trivial⟩
      · unfold isLocalWordAddr c1Sp; decide
      · unfold isCoreStackAddr coreStackBase c1Sp; decide)).1
  dsimp only [evalSLBlock4S, c1B_02e8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set, List.headD_cons, List.tail_cons] at h1
  have hsp4 : r₀.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr := by rw [hr0sp]; decide
  rw [hsp4] at h1
  have hidx905 : c1IterAddr.extractLsb' 2 10 = BitVec.ofNat 10 905 := by decide
  rw [hidx905, hremW] at h1
  have hdec : BitVec.ofNat 32 (20 - b) + BitVec.setWidth 32 (-1 : Int64).toBitVec =
      BitVec.ofNat 32 (19 - b) := by
    rw [bv32_int64_neg1, show 19 - b = (20 - b) - 1 by omega]
    exact bv32_add_neg1 (by omega) (by omega)
  rw [hdec] at h1
  let im₁ := im₀.writeWord (BitVec.ofNat 10 905) (BitVec.ofNat 32 (19 - b))
  have hag1 : imemAgreeOutside im₀ im₁ 905 906 := c1_writeWord_agree im₀ 905 _ (by decide)
  have him1 : ImemMatchesImage im₁ (imgOfCore 1) := c1_imem_preserve him hag1 (by decide)
  have h905_1 : im₁.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (19 - b) :=
    WordMem.readWord_writeWord_same ..
  have h908_1 : im₁.readWord (BitVec.ofNat 10 908) = im₀.readWord (BitVec.ofNat 10 908) :=
    hag1 908 (by decide) (.inr (by decide))
  have hpres1 := sg_agree_pres im₀ im₁ hag1 ⟨by decide, .inl (by decide)⟩
  have hnuHi : sgNuP256 b ≤ 8 := by unfold sgNuP256; split <;> omega
  have hf1 : imemReadS32Limbs im₁ c1SgF (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).f :=
    (c1_sg_limbs_congr hag1 (base := 992) (by decide) (by omega)
      (fun k hk => ⟨by omega, .inr (by omega)⟩)).trans hfVal
  have hg1 : imemReadS32Limbs im₁ c1SgG (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).g :=
    (c1_sg_limbs_congr hag1 (base := 1001) (by decide) (by omega)
      (fun k hk => ⟨by omega, .inr (by omega)⟩)).trans hgVal
  let r₁ : SRegs := { r₀ with
    s0 := BitVec.ofInt 32 s30.mat.u, s1 := BitVec.ofInt 32 s30.mat.v,
    t0 := BitVec.ofNat 32 (19 - b) }
  refine (h1.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁' ⟨hc1, him1'⟩ => ?_)
  subst hc1
  rw [him1']
  by_cases hb19 : b = 19
  · have hsub19 : 19 - b = 0 := by omega
    have hcond19 : evalBrCond 0 (r₁.get .t0) (r₁.get .x0) = true := by
      simp only [r₁, SRegs.get, evalBrCond, hsub19]
      decide
    refine (branchS_exec hb02f2 r₁ im₁ (coreImemLoaded_of_imemMatchesImage 1 him1)
      (taken := true) (nextPc := 0x035a) hcond19 (by decide)).conseq
      (fun _ _ h => h) fun c₂ im₂ ⟨hc2, him2⟩ => ?_
    subst hc2 him2
    have hpcEq : (0x035a#32 : BitVec 32) = if b = 19 then 0x035a#32 else 0x02f6#32 := by
      rw [ite_eq_left_iff.mpr (fun h => absurd hb19 h)]
    exact ⟨him1, rfl, rfl, hpcEq, hr0sp, rfl, rfl, h905_1, h908_1, hpres1, hf1, hg1⟩
  · have hntak : evalBrCond 0 (BitVec.ofNat 32 (19 - b)) 0#32 = false := by
      simp only [evalBrCond, beq_eq_false_iff_ne]
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    refine (branchS_exec hb02f2 r₁ im₁ (coreImemLoaded_of_imemMatchesImage 1 him1)
      (taken := false) (nextPc := 0x02f6) hntak (by decide)).conseq
      (fun _ _ h => h) fun c₂ im₂ ⟨hc2, him2⟩ => ?_
    subst hc2 him2
    have hpcEq : (0x02f6#32 : BitVec 32) = if b = 19 then 0x035a#32 else 0x02f6#32 := by
      rw [ite_eq_right_iff.mpr (fun h => absurd h hb19)]
    exact ⟨him1, rfl, rfl, hpcEq, hr0sp, rfl, rfl, h905_1, h908_1, hpres1, hf1, hg1⟩

private theorem c1_sg_batch_exec_of (sg : Ecdh4SgRun) (zRaw b : Nat) (s30 : DivstepState)
    (hb : b < 20) (hzNz : ecdh4Freeze zRaw ≠ 0)
    (hs30 : s30 = mDivstep2N 30 ⟨(sgStateAt (ecdh4Freeze zRaw) b).m,
      (sgStateAt (ecdh4Freeze zRaw) b).f, (sgStateAt (ecdh4Freeze zRaw) b).g, SwarMat.id⟩)
    (hbt : sg.batches b =
      { mIn := (sgStateAt (ecdh4Freeze zRaw) b).m, fIn := (sgStateAt (ecdh4Freeze zRaw) b).f,
        gIn := (sgStateAt (ecdh4Freeze zRaw) b).g,
        mOut := s30.m, fOut := s30.f, gOut := s30.g,
        u := BitVec.ofInt 32 s30.mat.u, v := BitVec.ofInt 32 s30.mat.v,
        q := BitVec.ofInt 32 s30.mat.q, r := BitVec.ofInt 32 s30.mat.r,
        f0Out := BitVec.ofInt 32 s30.f, g0Out := BitVec.ofInt 32 s30.g })
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02e8#32) (hsp : c₀.regs.get .sp = c1Sp)
    (hremW : im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (20 - b))
    (hfVal : imemReadS32Limbs im₀ c1SgF (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).f)
    (hgVal : imemReadS32Limbs im₀ c1SgG (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).g) :
    let sb := sgStateAt (ecdh4Freeze zRaw) b
    CoreObsIoExec 1 (c1SgBatchTrace sg b (decide (b = 19)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if b = 19 then 0x035a#32 else 0x02e8#32) ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 908) = im₀.readWord (BitVec.ofNat 10 908) ∧
        (∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) ∧
        if b = 19 then
          c'.regs.get .s0 = BitVec.ofInt 32 s30.mat.u ∧
          c'.regs.get .s1 = BitVec.ofInt 32 s30.mat.v ∧
          imemReadS32Limbs im' c1SgF 2 = sb.f ∧
          imemReadS32Limbs im' c1SgG 2 = sb.g
        else
          im'.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (20 - (b + 1)) ∧
          imemReadS32Limbs im' c1SgF (sgNuP256 (b + 1)) = (sgStateAt (ecdh4Freeze zRaw) (b + 1)).f ∧
          imemReadS32Limbs im' c1SgG (sgNuP256 (b + 1)) =
            (sgStateAt (ecdh4Freeze zRaw) (b + 1)).g) := by
  dsimp only
  unfold c1SgBatchTrace
  rw [hbt]
  dsimp only
  by_cases hb19 : b = 19
  · have hdec19 : (decide (b = 19)) = true := decide_eq_true hb19
    have hnu19 : sgNuP256 b = 2 := by rw [hb19]; decide
    simp only [hdec19, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil,
      ite_eq_left_iff.mpr (fun h : ¬b = 19 => absurd hb19 h)]
    refine (c1_sg_batch_02e8_exec zRaw b s30 hb him hnt hnp hpc hsp hremW hfVal hgVal).conseq
      (fun _ _ h => h)
      fun c' im' ⟨him', hnt', hnp', hpc', hsp', hs0', hs1', _, h908', hpres', hf', hg'⟩ => ?_
    rw [ite_eq_left_iff.mpr (fun h : ¬b = 19 => absurd hb19 h)] at hpc'
    rw [hnu19] at hf' hg'
    exact ⟨him', hnt', hnp', hpc', hsp', h908', hpres', hs0', hs1', hf', hg'⟩
  · have hlt19 : b < 19 := by omega
    have hdecF : (decide (b = 19)) = false := decide_eq_false hb19
    simp only [hdecF, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h : b = 19 => absurd h hb19)]
    rw [sg_batch_flatten_split]
    have hsplit1 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 : CoreStepSpec) (rest : List CoreStepSpec),
        [a1, a2, a3, a4, a5, a6, a7, a8, a9] ++ rest =
          [a1, a2, a3, a4, a5, a6, a7, a8] ++ ([a9] ++ rest) :=
      fun _ _ _ _ _ _ _ _ _ _ => rfl
    have hsplitMid : ∀ (p2 p3 p4 p5 p6 tail : List CoreStepSpec) (a9 : CoreStepSpec),
        [a9] ++ ((p2 ++ p3 ++ p4 ++ p5 ++ p6) ++ tail) =
          (([a9] ++ p2 ++ p3 ++ p4 ++ p5 ++ p6) ++ tail) := by
      intros
      simp only [List.append_assoc]
    rw [hsplit1, hsplitMid]
    refine (c1_sg_batch_02e8_exec zRaw b s30 hb him hnt hnp hpc hsp hremW hfVal hgVal).trans
      (coreObsIoExec_pointwise fun c₂ im₁
        ⟨him1, hnt1, hnp1, hpc1, hsp1, hs0_1, hs1_1, h905_1, h908_1, hpres1, hf1, hg1⟩ => ?_)
    rw [ite_eq_right_iff.mpr (fun h : b = 19 => absurd h hb19)] at hpc1
    refine (c1_sg_batch_02f6_exec zRaw b s30 him1 hnt1 hnp1 hpc1 hsp1 hs0_1 hs1_1
      h905_1 hf1 hg1).trans
      (coreObsIoExec_pointwise fun c₃ im₃
        ⟨him3, hnt3, hnp3, hpc3, hsp3, ha1_3, ha2_3, hs0_3, hs1_3,
         h905_3, h906_3, h907_3, h908_3, h909_3, h910_3, hpres3, hf3, hg3⟩ => ?_)
    refine (c1_sg_batch_mid_exec zRaw b s30 hlt19 hs30
      him3 hnt3 hnp3 hpc3 hsp3 ha1_3 ha2_3 hs0_3 hs1_3 h905_3 h909_3 h910_3 hf3 hg3).trans
      (coreObsIoExec_pointwise fun c₁₀ im₁₀ h_pt => ?_)
    rcases h_pt with ⟨him10, hnt10, hnp10, hpc10, hsp10, ht1_10⟩
    rw [him10]
    refine (c1_sg_batch_tail_exec zRaw b s30 hlt19 hzNz hs30
      him3 hnt10 hnp10 hpc10 hsp10 ht1_10 h905_3 h906_3 h907_3 h909_3 h910_3 hf3 hg3).conseq
      (fun _ _ h => h)
      fun c' im' ⟨him', hnt', hnp', hpc', hsp', h908', hpres', h905', hf', hg'⟩ =>
        ⟨him', hnt', hnp', hpc', hsp', h908'.trans (h908_3.trans h908_1),
         fun w hw => (hpres' w hw).trans ((hpres3 w hw).trans (hpres1 w hw)), h905', hf', hg'⟩

private theorem c1_sg_batch_exec (zRaw e0 b : Nat) (hb : b < 20)
    (hzNz : ecdh4Freeze zRaw ≠ 0)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02e8#32) (hsp : c₀.regs.get .sp = c1Sp)
    (hremW : im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (20 - b))
    (hfVal : imemReadS32Limbs im₀ c1SgF (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).f)
    (hgVal : imemReadS32Limbs im₀ c1SgG (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).g) :
    let sg := mkSgRun zRaw e0
    let sb := sgStateAt (ecdh4Freeze zRaw) b
    let s30 := mDivstep2N 30 ⟨sb.m, sb.f, sb.g, SwarMat.id⟩
    CoreObsIoExec 1 (c1SgBatchTrace sg b (decide (b = 19)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if b = 19 then 0x035a#32 else 0x02e8#32) ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 908) = im₀.readWord (BitVec.ofNat 10 908) ∧
        (∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) ∧
        if b = 19 then
          c'.regs.get .s0 = BitVec.ofInt 32 s30.mat.u ∧
          c'.regs.get .s1 = BitVec.ofInt 32 s30.mat.v ∧
          imemReadS32Limbs im' c1SgF 2 = sb.f ∧
          imemReadS32Limbs im' c1SgG 2 = sb.g
        else
          im'.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (20 - (b + 1)) ∧
          imemReadS32Limbs im' c1SgF (sgNuP256 (b + 1)) = (sgStateAt (ecdh4Freeze zRaw) (b + 1)).f ∧
          imemReadS32Limbs im' c1SgG (sgNuP256 (b + 1)) =
            (sgStateAt (ecdh4Freeze zRaw) (b + 1)).g) :=
  c1_sg_batch_exec_of (mkSgRun zRaw e0) zRaw b _ hb hzNz rfl
    (c1_mkSgRun_batches zRaw e0 b) him hnt hnp hpc hsp hremW hfVal hgVal

private theorem c1_sg_loop_exec (zRaw e0 : Nat) (hzNz : ecdh4Freeze zRaw ≠ 0) :
    ∀ (rem b : Nat), b + rem = 19 →
    ∀ {c₀ : BioCoreState} {im₀ : Imem},
    ImemMatchesImage im₀ (imgOfCore 1) → c₀.trapped = false → c₀.pendingWb = none →
    c₀.pc = 0x02e8#32 → c₀.regs.get .sp = c1Sp →
    im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (20 - b) →
    imemReadS32Limbs im₀ c1SgF (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).f →
    imemReadS32Limbs im₀ c1SgG (sgNuP256 b) = (sgStateAt (ecdh4Freeze zRaw) b).g →
    let sg := mkSgRun zRaw e0
    let s19 := sgStateAt (ecdh4Freeze zRaw) 19
    let s30 := mDivstep2N 30 ⟨s19.m, s19.f, s19.g, SwarMat.id⟩
    CoreObsIoExec 1 (c1SgLoopTrace sg b (rem + 1))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x035a#32 ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 908) = im₀.readWord (BitVec.ofNat 10 908) ∧
        (∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) ∧
        c'.regs.get .s0 = BitVec.ofInt 32 s30.mat.u ∧
        c'.regs.get .s1 = BitVec.ofInt 32 s30.mat.v ∧
        imemReadS32Limbs im' c1SgF 2 = s19.f ∧
        imemReadS32Limbs im' c1SgG 2 = s19.g)
  | 0, b, hsum, _, _, him, hnt, hnp, hpc, hsp, hremW, hfV, hgV => by
    have hb19 : b = 19 := by omega
    subst hb19
    have h := c1_sg_batch_exec zRaw e0 19 (by decide) hzNz him hnt hnp hpc hsp hremW hfV hgV
    simpa [c1SgLoopTrace] using h
  | r + 1, b, hsum, _, _, him, hnt, hnp, hpc, hsp, hremW, hfV, hgV => by
    have hbNe : b ≠ 19 := by omega
    have h1 := c1_sg_batch_exec zRaw e0 b (by omega) hzNz him hnt hnp hpc hsp hremW hfV hgV
    simp only [hbNe, decide_false, ↓reduceIte] at h1
    dsimp only [c1SgLoopTrace]
    refine h1.trans (coreObsIoExec_pointwise fun c₁ im₁
      ⟨him1, hnt1, hnp1, hpc1, hsp1, h908_1, hpres1, hrem1, hf1, hg1⟩ => ?_)
    refine (c1_sg_loop_exec zRaw e0 hzNz r (b + 1) (by omega)
      him1 hnt1 hnp1 hpc1 hsp1 hrem1 hf1 hg1).conseq (fun _ _ h => h)
      fun c' im' ⟨him', hnt', hnp', hpc', hsp', h908', hpres', hs0', hs1', hf', hg'⟩ =>
        ⟨him', hnt', hnp', hpc', hsp', h908'.trans h908_1,
         fun w hw => (hpres' w hw).trans (hpres1 w hw), hs0', hs1', hf', hg'⟩

/-- **Core 1 SafeGCD `(f, g)` Worker Execution (`c1_safegcd_exec`):**
Executes `safegcd_fg_c1` (`0x02b4..0x036a`) for any `zRaw` with `ecdh4Freeze zRaw ≠ 0`,
returning to `ra` while preserving `c1ShAddr` (word `904`) and `c1TblY 0..7` (words `912..975`). -/
theorem c1_safegcd_exec (zRaw e0 : Nat) (hzNz : ecdh4Freeze zRaw ≠ 0)
    {c₀ : BioCoreState} {im₀ : Imem} {ra : BitVec 32}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x02b4#32) (hsp : c₀.regs.get .sp = c1Sp)
    (hra : c₀.regs.get .ra = ra) (hraAl : ra &&& ~~~1#32 = ra) :
    CoreObsIoExec 1 (c1SafeGcdTrace (mkSgRun zRaw e0))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra ∧ c'.regs.get .sp = c1Sp ∧
        (∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let zFr := ecdh4Freeze zRaw
  have hzLt : zFr < p256 := ecdh4Freeze_lt zRaw
  have hzLt256 : zFr < 2 ^ 256 := Nat.lt_trans hzLt p256_lt_pow256
  have hzModNz : zFr % p256 ≠ 0 := by rwa [Nat.mod_eq_of_lt hzLt]
  have hcs0 := c1_cert_sg0
  unfold c1Chk_sg0 at hcs0
  simp only [Bool.and_eq_true, beq_iff_eq] at hcs0
  rcases hcs0 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd02b4, hd02ba⟩, hd02d2⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, hd035a⟩, hd0366⟩, hj02b8⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hcs1 := c1_cert_sg1
  unfold c1Chk_sg1 at hcs1
  simp only [Bool.and_eq_true] at hcs1
  rcases hcs1 with ⟨hj0362, hr036a⟩
  unfold c1SafeGcdTrace
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
    List.nil_append]
  -- 1. 0x02b4..0x02b6: sw ra, 16(sp); addi a0, sp, 388
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore 0x02b4#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hr0sp : r₀.sp = c1Sp := hsp
  have hr0ra : r₀.ra = ra := hra
  have h1 := (coreObsIoExec_of_slBlock4S hd02b4 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him)
    (by
      dsimp only [SLBlock4PreS, c1B_02b4, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr0sp]
      refine ⟨?_, trivial, trivial⟩
      show isCoreStackAddr 1 (c1Sp + 16#32); unfold isCoreStackAddr coreStackBase c1Sp; decide)).1
  dsimp only [evalSLBlock4S, c1B_02b4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at h1
  have hsp16 : r₀.sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c1RaAddr := by rw [hr0sp]; decide
  have hsp388 : r₀.sp + BitVec.setWidth 32 (388 : Int64).toBitVec = c1SgG := by rw [hr0sp]; decide
  rw [hsp16, hsp388, hr0ra] at h1
  simp only [show c1RaAddr.extractLsb' 2 10 = BitVec.ofNat 10 908 by decide] at h1
  let im₁ := im₀.writeWord (BitVec.ofNat 10 908) ra
  have hag1 : imemAgreeOutside im₀ im₁ 908 909 := c1_writeWord_agree im₀ 908 ra (by decide)
  have him1 : ImemMatchesImage im₁ (imgOfCore 1) := c1_imem_preserve him hag1 (by decide)
  have h908_1 : im₁.readWord (BitVec.ofNat 10 908) = ra := WordMem.readWord_writeWord_same ..
  have hpres1 := sg_agree_pres im₀ im₁ hag1 ⟨by decide, .inl (by decide)⟩
  refine (h1.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁' ⟨hc1, him1'⟩ => ?_)
  subst hc1
  rw [him1']
  -- 2. 0x02b8: jal pop8_f0 -> c1SgG (words 1001..1008)
  refine (c1_call_pop8 c1_pop8_f0_cert hj02b8 (by decide) (by decide)
    (ptr := c1SgG) (ws := w8OfNat zFr) him1 rfl rfl rfl (by exact hr0sp) rfl (w8_len zFr)
    (by unfold isCoreStackAddr coreStackBase c1SgG; decide) (by decide)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ h_pt => ?_)
  rcases h_pt with ⟨him2, hnt2, hnp2, hpc2, hsp2, hrw2, hag2⟩
  have hgLo : c1SgG.toNat / 4 = 1001 := by decide
  rw [hgLo] at hag2
  have h908_2 : im₂.readWord (BitVec.ofNat 10 908) = ra :=
    (hag2 908 (by decide) (.inl (by decide))).trans h908_1
  have hpres2 : ∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
      im₂.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw =>
    (sg_agree_pres im₁ im₂ hag2 ⟨by decide, .inr (by decide)⟩ w hw).trans (hpres1 w hw)
  have hgVal2 : (imemReadFe8 im₂ c1SgG).val = zFr := c1_readFe8_of_words hrw2 hzLt256
  have hg0W : im₂.readWord (BitVec.ofNat 10 1001) = limb32 zFr 0 := by
    have h0 := congrArg (fun l => l.headD 0#32) hrw2
    simpa [imemReadWords, c1SgG, w8OfNat, ecdh4NatToWords32, limb32] using h0
  -- 3. 0x02ba..0x02e6: sw 0->420(sp); push g0->F2; write f=P256_P at c1SgF; rem=20
  let r₂ := SRegs.ofCore c₂
  have hc2Eq : r₂.toCore 0x02ba#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hr2sp : r₂.sp = c1Sp := hsp2
  have h2 := (coreObsIoExec_of_slBlock4S hd02ba r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 1 him2)
    (by
      dsimp only [SLBlock4PreS, c1B_02ba, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr2sp]
      refine ⟨?_, ?_, trivial, trivial, trivial, ?_, ?_, ?_, ?_, trivial⟩
      · show isCoreStackAddr 1 (c1Sp + 420#32); unfold isCoreStackAddr coreStackBase c1Sp; decide
      · show isLocalWordAddr (c1Sp + 388#32); unfold isLocalWordAddr c1Sp; decide
      · show isCoreStackAddr 1 (c1Sp + 352#32 + 0#32); unfold isCoreStackAddr coreStackBase c1Sp
        decide
      · show isCoreStackAddr 1 (c1Sp + 352#32 + 4#32); unfold isCoreStackAddr coreStackBase c1Sp
        decide
      · show isCoreStackAddr 1 (c1Sp + 352#32 + 8#32); unfold isCoreStackAddr coreStackBase c1Sp
        decide
      · show isCoreStackAddr 1 (c1Sp + 352#32 + 12#32); unfold isCoreStackAddr coreStackBase c1Sp
        decide)).1
  dsimp only [evalSLBlock4S, c1B_02ba, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at h2
  have hsp420_2 : r₂.sp + BitVec.setWidth 32 (420 : Int64).toBitVec = 0x0fc4#32 := by
    rw [hr2sp]; decide
  have hsp388_2 : r₂.sp + BitVec.setWidth 32 (388 : Int64).toBitVec = c1SgG := by rw [hr2sp]; decide
  have hsp352_2 : r₂.sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c1SgF := by rw [hr2sp]; decide
  rw [hsp420_2, hsp388_2, hsp352_2] at h2
  simp only [show (0x0fc4#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1009 by decide,
    show c1SgG.extractLsb' 2 10 = BitVec.ofNat 10 1001 by decide,
    show (c1SgF + BitVec.setWidth 32 (0 : Int64).toBitVec).extractLsb' 2 10 =
      BitVec.ofNat 10 992 by decide,
    show (c1SgF + BitVec.setWidth 32 (4 : Int64).toBitVec).extractLsb' 2 10 =
      BitVec.ofNat 10 993 by decide,
    show (c1SgF + BitVec.setWidth 32 (8 : Int64).toBitVec).extractLsb' 2 10 =
      BitVec.ofNat 10 994 by decide,
    show (c1SgF + BitVec.setWidth 32 (12 : Int64).toBitVec).extractLsb' 2 10 =
      BitVec.ofNat 10 995 by decide,
    BitVec.zero_add] at h2
  have hg0Read : (im₂.writeWord 1009#10 0#32).readWord 1001#10 = limb32 zFr 0 := by
    rw [WordMem.readWord_writeWord_ne _ (by decide), hg0W]
  rw [hg0Read] at h2
  let im₃ := ((((im₂.writeWord (BitVec.ofNat 10 1009) 0#32).writeWord
    (BitVec.ofNat 10 992) (BitVec.setWidth 32 (-1 : Int64).toBitVec)).writeWord
    (BitVec.ofNat 10 993) (BitVec.setWidth 32 (-1 : Int64).toBitVec)).writeWord
    (BitVec.ofNat 10 994) (BitVec.setWidth 32 (-1 : Int64).toBitVec)).writeWord
    (BitVec.ofNat 10 995) 0#32
  have hag3 : imemAgreeOutside im₂ im₃ 992 1010 := by
    intro w hw hout
    have hne : ∀ k : Nat, 992 ≤ k → k < 1010 → BitVec.ofNat 10 k ≠ BitVec.ofNat 10 w := by
      intro k hk1 hk2 heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at this
      omega
    simp only [im₃]
    rw [WordMem.readWord_writeWord_ne _ (hne 995 (by decide) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 994 (by decide) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 993 (by decide) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 992 (by decide) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 1009 (by decide) (by decide))]
  have him3 : ImemMatchesImage im₃ (imgOfCore 1) := c1_imem_preserve him2 hag3 (by decide)
  refine (h2.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc2Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃' ⟨hc3, him3'⟩ => ?_)
  subst hc3
  rw [him3']
  let r₃ : SRegs := { r₂ with a0 := c1SgF, a3 := BitVec.setWidth 32 (-1 : Int64).toBitVec }
  have h3 := (coreObsIoExec_of_slBlock4S hd02d2 r₃ im₃ []
    (coreImemLoaded_of_imemMatchesImage 1 him3)
    (by
      dsimp only [SLBlock4PreS, c1B_02d2, Mini4PreS, execMini4S, SRegs.get, SRegs.set, r₃]
      rw [hr2sp]
      refine ⟨?_, ?_, trivial, ?_, ?_, ?_, trivial, ?_, trivial⟩
      · unfold isCoreStackAddr coreStackBase c1SgF; decide
      · unfold isCoreStackAddr coreStackBase c1SgF; decide
      · unfold isCoreStackAddr coreStackBase c1SgF; decide
      · unfold isCoreStackAddr coreStackBase c1SgF; decide
      · unfold isCoreStackAddr coreStackBase c1SgF; decide
      · unfold isCoreStackAddr coreStackBase c1Sp; decide)).1
  dsimp only [evalSLBlock4S, c1B_02d2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set, r₃] at h3
  have hsp4_2 : r₂.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr := by
    rw [hr2sp]; decide
  rw [hsp4_2] at h3
  simp only [show (c1SgF + BitVec.setWidth 32 (16 : Int64).toBitVec).extractLsb' 2 10 =
      BitVec.ofNat 10 996 by decide,
    show (c1SgF + BitVec.setWidth 32 (20 : Int64).toBitVec).extractLsb' 2 10 =
      BitVec.ofNat 10 997 by decide,
    show (c1SgF + BitVec.setWidth 32 (24 : Int64).toBitVec).extractLsb' 2 10 =
      BitVec.ofNat 10 998 by decide,
    show (c1SgF + BitVec.setWidth 32 (28 : Int64).toBitVec).extractLsb' 2 10 =
      BitVec.ofNat 10 999 by decide,
    show (c1SgF + BitVec.setWidth 32 (32 : Int64).toBitVec).extractLsb' 2 10 =
      BitVec.ofNat 10 1000 by decide,
    show c1IterAddr.extractLsb' 2 10 = BitVec.ofNat 10 905 by decide,
    BitVec.zero_add] at h3
  let im₄ := (((((im₃.writeWord (BitVec.ofNat 10 996) 0#32).writeWord
    (BitVec.ofNat 10 997) 0#32).writeWord
    (BitVec.ofNat 10 998) (BitVec.setWidth 32 (1 : Int64).toBitVec)).writeWord
    (BitVec.ofNat 10 999) (BitVec.setWidth 32 (-1 : Int64).toBitVec)).writeWord
    (BitVec.ofNat 10 1000) 0#32).writeWord
    (BitVec.ofNat 10 905) (BitVec.setWidth 32 (20 : Int64).toBitVec)
  have hag4 : ∀ w : Nat, w < 1024 → (w < 905 ∨ 906 ≤ w) → (w < 996 ∨ 1001 ≤ w) →
      im₄.readWord (BitVec.ofNat 10 w) = im₃.readWord (BitVec.ofNat 10 w) := by
    intro w hw h1 h2
    have hne : ∀ k : Nat, k ≠ w → k < 1024 → BitVec.ofNat 10 k ≠ BitVec.ofNat 10 w := by
      intro k hne hk heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at this
      omega
    simp only [im₄]
    rw [WordMem.readWord_writeWord_ne _ (hne 905 (by omega) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 1000 (by omega) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 999 (by omega) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 998 (by omega) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 997 (by omega) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 996 (by omega) (by decide))]
  have him4 : ImemMatchesImage im₄ (imgOfCore 1) :=
    c1_imem_preserve_two him3 hag4 (by decide) (by decide)
  have h905_4 : im₄.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (20 - 0) :=
    WordMem.readWord_writeWord_same ..
  have h908_4 : im₄.readWord (BitVec.ofNat 10 908) = ra :=
    (hag4 908 (by decide) (.inr (by decide)) (.inl (by decide))).trans
      ((hag3 908 (by decide) (.inl (by decide))).trans h908_2)
  have hpres4 : ∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
      im₄.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw => by
    have h43 : im₄.readWord (BitVec.ofNat 10 w) = im₃.readWord (BitVec.ofNat 10 w) :=
      hag4 w (by omega) (by rcases hw with rfl | ⟨_, _⟩ <;> omega) (.inl (by omega))
    exact h43.trans ((sg_agree_pres im₂ im₃ hag3 ⟨by decide,
      .inr (by decide)⟩ w hw).trans (hpres2 w hw))
  have hfInit : imemReadS32Limbs im₄ c1SgF (sgNuP256 0) = (sgStateAt zFr 0).f := by
    rw [show sgNuP256 0 = 8 by decide, sgStateAt_zero]
    have hne : ∀ a b : Nat, a < 1024 → b < 1024 → a ≠ b →
        BitVec.ofNat 10 a ≠ BitVec.ofNat 10 b := by
      intro a b ha hb hne heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at this
      omega
    have hw0 : im₄.readWord (BitVec.ofNat 10 992) = 0xffffffff#32 := by
      rw [hag4 992 (by decide) (.inr (by decide)) (.inl (by decide))]
      simp only [im₃]
      rw [WordMem.readWord_writeWord_ne _ (hne 995 992 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 994 992 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 993 992 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same, bv32_int64_neg1]
    have hw1 : im₄.readWord (BitVec.ofNat 10 993) = 0xffffffff#32 := by
      rw [hag4 993 (by decide) (.inr (by decide)) (.inl (by decide))]
      simp only [im₃]
      rw [WordMem.readWord_writeWord_ne _ (hne 995 993 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 994 993 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same, bv32_int64_neg1]
    have hw2 : im₄.readWord (BitVec.ofNat 10 994) = 0xffffffff#32 := by
      rw [hag4 994 (by decide) (.inr (by decide)) (.inl (by decide))]
      simp only [im₃]
      rw [WordMem.readWord_writeWord_ne _ (hne 995 994 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same, bv32_int64_neg1]
    have hw3 : im₄.readWord (BitVec.ofNat 10 995) = 0#32 := by
      rw [hag4 995 (by decide) (.inr (by decide)) (.inl (by decide))]
      simp only [im₃, WordMem.readWord_writeWord_same]
    have hw4 : im₄.readWord (BitVec.ofNat 10 996) = 0#32 := by
      simp only [im₄]
      rw [WordMem.readWord_writeWord_ne _ (hne 905 996 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 1000 996 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 999 996 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 998 996 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 997 996 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same]
    have hw5 : im₄.readWord (BitVec.ofNat 10 997) = 0#32 := by
      simp only [im₄]
      rw [WordMem.readWord_writeWord_ne _ (hne 905 997 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 1000 997 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 999 997 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 998 997 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same]
    have hw6 : im₄.readWord (BitVec.ofNat 10 998) = 1#32 := by
      simp only [im₄]
      rw [WordMem.readWord_writeWord_ne _ (hne 905 998 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 1000 998 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 999 998 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same]
      rfl
    have hw7 : im₄.readWord (BitVec.ofNat 10 999) = 0xffffffff#32 := by
      simp only [im₄]
      rw [WordMem.readWord_writeWord_ne _ (hne 905 999 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 1000 999 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same, bv32_int64_neg1]
    have hw8 : im₄.readWord (BitVec.ofNat 10 1000) = 0#32 := by
      simp only [im₄]
      rw [WordMem.readWord_writeWord_ne _ (hne 905 1000 (by decide) (by decide) (by decide)),
        WordMem.readWord_writeWord_same]
    simp only [imemReadS32Limbs, imemReadNatLimbs,
      show (c1SgF + BitVec.ofNat 32 (4 * 0)).toNat / 4 = 992 by decide,
      show (c1SgF + BitVec.ofNat 32 (4 * 1)).toNat / 4 = 993 by decide,
      show (c1SgF + BitVec.ofNat 32 (4 * 2)).toNat / 4 = 994 by decide,
      show (c1SgF + BitVec.ofNat 32 (4 * 3)).toNat / 4 = 995 by decide,
      show (c1SgF + BitVec.ofNat 32 (4 * 4)).toNat / 4 = 996 by decide,
      show (c1SgF + BitVec.ofNat 32 (4 * 5)).toNat / 4 = 997 by decide,
      show (c1SgF + BitVec.ofNat 32 (4 * 6)).toNat / 4 = 998 by decide,
      show (c1SgF + BitVec.ofNat 32 (4 * 7)).toNat / 4 = 999 by decide,
      show (c1SgF + BitVec.ofNat 32 (4 * 8)).toNat / 4 = 1000 by decide,
      hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8]
    exact (by
      decide :
        (((((((((0 + 2 ^ (32 * 0) * (0xffffffff#32 : BitVec 32).toNat) +
        2 ^ (32 * 1) * (0xffffffff#32 : BitVec 32).toNat) +
        2 ^ (32 * 2) * (0xffffffff#32 : BitVec 32).toNat) +
        2 ^ (32 * 3) * (0#32 : BitVec 32).toNat) +
        2 ^ (32 * 4) * (0#32 : BitVec 32).toNat) +
        2 ^ (32 * 5) * (0#32 : BitVec 32).toNat) +
        2 ^ (32 * 6) * (1#32 : BitVec 32).toNat) +
        2 ^ (32 * 7) * (0xffffffff#32 : BitVec 32).toNat : Nat) : Int) +
        (2 : Int) ^ (32 * 8) * (0#32 : BitVec 32).toInt = (p256 : Int))
  have hgInit : imemReadS32Limbs im₄ c1SgG (sgNuP256 0) = (sgStateAt zFr 0).g := by
    rw [show sgNuP256 0 = 8 by decide, sgStateAt_zero]
    have htop : im₄.readWord (BitVec.ofNat 10 1009) = 0#32 := by
      have h1 := hag4 1009 (by decide) (.inr (by decide)) (.inr (by decide))
      rw [h1]
      simp only [im₃]
      rw [WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide),
        WordMem.readWord_writeWord_ne _ (by decide), WordMem.readWord_writeWord_ne _ (by decide),
        WordMem.readWord_writeWord_same]
    have hlo8 : ∀ k < 8, im₄.readWord (BitVec.ofNat 10 (1001 + k)) =
        im₂.readWord (BitVec.ofNat 10 (1001 + k)) := by
      intro k hk
      have h1 := hag4 (1001 + k) (by omega) (.inr (by omega)) (.inr (by omega))
      rw [h1]
      simp only [im₃]
      have hne : ∀ m : Nat, m ≠ 1001 + k → m < 1024 →
          BitVec.ofNat 10 m ≠ BitVec.ofNat 10 (1001 + k) := by
        intro m hm1 hm2 heq
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat] at this
        omega
      rw [WordMem.readWord_writeWord_ne _ (hne 995 (by omega) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 994 (by omega) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 993 (by omega) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 992 (by omega) (by decide)),
        WordMem.readWord_writeWord_ne _ (hne 1009 (by omega) (by decide))]
    unfold imemReadS32Limbs
    have htopIdx : (c1SgG + BitVec.ofNat 32 (4 * 8)).toNat / 4 = 1009 := by decide
    rw [htopIdx, htop]
    simp only [show (0#32 : BitVec 32).toInt = 0 by decide, Int.mul_zero, Int.add_zero]
    have hfe : imemReadNatLimbs im₄ c1SgG 8 = (imemReadFe8 im₂ c1SgG).val := by
      have hw0 : im₄.readWord 1001#10 = im₂.readWord 1001#10 := hlo8 0 (by decide)
      have hw1 : im₄.readWord 1002#10 = im₂.readWord 1002#10 := hlo8 1 (by decide)
      have hw2 : im₄.readWord 1003#10 = im₂.readWord 1003#10 := hlo8 2 (by decide)
      have hw3 : im₄.readWord 1004#10 = im₂.readWord 1004#10 := hlo8 3 (by decide)
      have hw4 : im₄.readWord 1005#10 = im₂.readWord 1005#10 := hlo8 4 (by decide)
      have hw5 : im₄.readWord 1006#10 = im₂.readWord 1006#10 := hlo8 5 (by decide)
      have hw6 : im₄.readWord 1007#10 = im₂.readWord 1007#10 := hlo8 6 (by decide)
      have hw7 : im₄.readWord 1008#10 = im₂.readWord 1008#10 := hlo8 7 (by decide)
      simp only [imemReadNatLimbs, imemReadFe8, Fe8.val,
        show c1SgG.toNat / 4 = 1001 by decide,
        show (c1SgG + BitVec.ofNat 32 (4 * 0)).toNat / 4 = 1001 by decide,
        show (c1SgG + BitVec.ofNat 32 (4 * 1)).toNat / 4 = 1002 by decide,
        show (c1SgG + BitVec.ofNat 32 (4 * 2)).toNat / 4 = 1003 by decide,
        show (c1SgG + BitVec.ofNat 32 (4 * 3)).toNat / 4 = 1004 by decide,
        show (c1SgG + BitVec.ofNat 32 (4 * 4)).toNat / 4 = 1005 by decide,
        show (c1SgG + BitVec.ofNat 32 (4 * 5)).toNat / 4 = 1006 by decide,
        show (c1SgG + BitVec.ofNat 32 (4 * 6)).toNat / 4 = 1007 by decide,
        show (c1SgG + BitVec.ofNat 32 (4 * 7)).toNat / 4 = 1008 by decide,
        hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      omega
    rw [hfe, hgVal2]
  refine h3.trans (coreObsIoExec_pointwise fun c₄ im₄' ⟨hc4, him4'⟩ => ?_)
  subst hc4
  rw [him4']
  -- 4. 20-batch loop at 0x02e8..0x0358 -> exits to 0x035a
  refine (c1_sg_loop_exec zRaw e0 hzNz 19 0 rfl
    him4 rfl rfl rfl (by exact hr2sp) h905_4 hfInit hgInit).trans
    (coreObsIoExec_pointwise fun c₅ im₅
      ⟨him5, hnt5, hnp5, hpc5, hsp5, h908_5, hpres5, hs0_5, hs1_5, hf5, hg5⟩ => ?_)
  -- 5. 0x035a..0x0360: li t1, 2; a0=c1SgNf, a1=c1SgF, a2=c1SgG
  let r₅ := SRegs.ofCore c₅
  have hc5Eq : r₅.toCore 0x035a#32 = c₅ := by rw [← hpc5]; exact SRegs.toCore_ofCore hnt5 hnp5
  have hr5sp : r₅.sp = c1Sp := hsp5
  have hr5s0 : r₅.s0 = BitVec.ofInt 32 (mDivstep2N 30 ⟨(sgStateAt zFr 19).m,
      (sgStateAt zFr 19).f, (sgStateAt zFr 19).g, SwarMat.id⟩).mat.u := hs0_5
  have hr5s1 : r₅.s1 = BitVec.ofInt 32 (mDivstep2N 30 ⟨(sgStateAt zFr 19).m,
      (sgStateAt zFr 19).f, (sgStateAt zFr 19).g, SwarMat.id⟩).mat.v := hs1_5
  have h5 := (coreObsIoExec_of_slBlock4S hd035a r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 1 him5)
    ⟨trivial, trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c1B_035a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at h5
  have hsp424_5 : r₅.sp + BitVec.setWidth 32 (424 : Int64).toBitVec = c1SgNf := by
    rw [hr5sp]; decide
  have hsp352_5 : r₅.sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c1SgF := by rw [hr5sp]; decide
  have hsp388_5 : r₅.sp + BitVec.setWidth 32 (388 : Int64).toBitVec = c1SgG := by rw [hr5sp]; decide
  rw [hsp424_5, hsp352_5, hsp388_5] at h5
  refine (h5.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc5Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨hc6, him6⟩ => ?_)
  subst hc6 him6
  -- 6. 0x0362: jal sg_update_fg (nu = 2) -> fFinal in c1SgNf, fSignW in a5
  let s19 := sgStateAt zFr 19
  obtain ⟨s30, hs30⟩ : ∃ s, s = mDivstep2N 30 ⟨s19.m, s19.f, s19.g, SwarMat.id⟩ := ⟨_, rfl⟩
  rw [← hs30] at hr5s0 hr5s1
  have hrel := mDivstep2N_30_props s19.m s19.f s19.g (sgStateAt_f_odd zFr 19)
  rw [← hs30] at hrel
  have huI := hrel.2.2.2.2.1
  have hvI := hrel.2.2.2.2.2.1
  have hsucc19 := sgStateAt_succ zFr 19
  dsimp only at hsucc19
  rw [← hs30] at hsucc19
  have hfEndEq : s30.f = (sgStateAt zFr 20).f := by rw [hsucc19]
  have hfPm1 : (sgStateAt zFr 20).f = 1 ∨ (sgStateAt zFr 20).f = -1 :=
    (divstep2_600_converges_p256_lazy hzLt256 hzModNz rfl _ _ _ _
      (sgStateAt_20_to_divstep2Iter zFr)).1
  have hdiv20 : ((BitVec.ofInt 32 s30.mat.u).toInt * s19.f +
      (BitVec.ofInt 32 s30.mat.v).toInt * s19.g) / 2 ^ 30 = (sgStateAt zFr 20).f := by
    rw [huI, hvI, hrel.1, Int.mul_ediv_cancel_left _ (by decide), hfEndEq]
  refine (c1_call_sgUpdFg hj0362 (by decide) (by decide)
    (outPtr := c1SgNf) (fPtr := c1SgF) (gPtr := c1SgG)
    (u := BitVec.ofInt 32 s30.mat.u) (v := BitVec.ofInt 32 s30.mat.v) (nu := 2)
    him5 rfl rfl rfl (by exact hr5sp) rfl rfl rfl (by exact hr5s0) (by exact hr5s1) rfl
    (by decide) (by decide)
    (by unfold isCoreStackAddr coreStackBase c1SgNf; decide) (by decide)
    (by unfold isLocalWordAddr c1SgF; decide) (by unfold isLocalWordAddr c1SgG; decide)
    (.inr (.inl (by decide))) (.inr (.inl (by decide)))
    (by rw [huI, hvI]; exact hrel.2.2.1)
    (by rw [hf5, hg5, huI, hvI, hrel.1]; exact ⟨s30.f, rfl⟩)
    (by rw [hf5, hg5, hdiv20]; rcases hfPm1 with h | h <;> rw [h] <;> decide)).trans
    (coreObsIoExec_pointwise fun c₇ im₇ h_pt => ?_)
  rcases h_pt with ⟨him7, hnt7, hnp7, hpc7, hsp7, ha5_7, hval7, hag7⟩
  rw [hf5, hg5, hdiv20] at hval7
  have ha5Eq : c₇.regs.get .a5 = (mkSgRun zRaw e0).fSignW := by
    rw [ha5_7]
    exact topWord_of_s32Limbs_pm1 im₇ c1SgNf hfPm1 hval7
  have hnfLo : c1SgNf.toNat / 4 = 1010 := by decide
  rw [hnfLo] at hag7
  have h908_7 : im₇.readWord (BitVec.ofNat 10 908) = ra :=
    (hag7 908 (by decide) (.inl (by decide))).trans (h908_5.trans h908_4)
  have hpres7 : ∀ w : Nat, w = 904 ∨ (912 ≤ w ∧ w < 992) →
      im₇.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw =>
    (sg_agree_pres im₆ im₇ hag7 ⟨by decide, .inr (by decide)⟩ w hw).trans
      ((hpres5 w hw).trans (hpres4 w hw))
  -- 7. 0x0366..0x036a: push fSignW -> F2; lw ra, 16(sp); ret
  let r₇ := SRegs.ofCore c₇
  have hc7Eq : r₇.toCore 0x0366#32 = c₇ := by rw [← hpc7]; exact SRegs.toCore_ofCore hnt7 hnp7
  have hr7sp : r₇.sp = c1Sp := hsp7
  have hr7a5 : r₇.a5 = (mkSgRun zRaw e0).fSignW := ha5Eq
  have h7 := (coreObsIoExec_of_slBlock4S hd0366 r₇ im₇ []
    (coreImemLoaded_of_imemMatchesImage 1 him7)
    (by
      dsimp only [SLBlock4PreS, c1B_0366, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr7sp]
      refine ⟨trivial, ?_, trivial⟩
      show isLocalWordAddr (c1Sp + 16#32); unfold isLocalWordAddr c1Sp; decide)).1
  dsimp only [evalSLBlock4S, c1B_0366, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at h7
  have hsp16_7 : r₇.sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c1RaAddr := by
    rw [hr7sp]; decide
  rw [hr7a5, hsp16_7] at h7
  simp only [show c1RaAddr.extractLsb' 2 10 = BitVec.ofNat 10 908 by decide, h908_7] at h7
  refine (h7.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc7Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
  subst hc8 him8
  refine (retS_exec hr036a _ im₈ (coreImemLoaded_of_imemMatchesImage 1 him7)).conseq
    (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  exact ⟨him7, rfl, rfl, hraAl, hr7sp, hpres7⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
