/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core0Subroutines
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

/-!
# General `(n + 1)`-Limb Signed `sg_update_fg` Specification (`X25519_3Bio.Core0SgN`)

Generalizes Core 0's `sg_update_fg` (`0x0aec..0x0b56`) to arbitrary `n : Nat` (`1 ≤ n ≤ 8`, used
in `x25519_3core_c0` for `n ∈ {8, 7, 6, 5, 4, 3, 2}`), returning both the exact `(n + 1)`-limb
two's-complement signed integer `(u * f + v * g).fdiv (2 ^ 30)` and the top sign limb `a5` (`X15`)
pushed to Core 2 on the final SafeGCD iteration (`n = 2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Signed Multi-Limb Representation & BitVec Helpers -/

@[expose] public section

/-- Two's-complement signed integer represented by a non-empty little-endian `List (BitVec 32)`. -/
def limbsSigned : List (BitVec 32) → Int
  | [] => 0
  | [w] => w.toInt
  | w :: rest => (w.toNat : Int) + 2 ^ 32 * limbsSigned rest

/-- Event list of `c0_sg_update_fg` for `n` middle+init steps (`1 ≤ n ≤ 8`, `n + 1` limbs). -/
def sgFgMidRepEvs : Nat → List (BitVec 32 × CommEvent)
  | 0 => []
  | k + 1 => sgFgIterMidEvs ++ sgFgMidRepEvs k

def c0SgUpdateFgNEvs (n : Nat) : List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0aec, 0x0aee] ++ sgFgIter0Evs ++ sgFgMidRepEvs (n - 1) ++ sgFgIterTopEvs

theorem limbsSigned_cons_ne_nil (w : BitVec 32) {rest : List (BitVec 32)} (h : rest ≠ []) :
    limbsSigned (w :: rest) = (w.toNat : Int) + 2 ^ 32 * limbsSigned rest := by
  cases rest with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem limbsSigned_bounds : ∀ (ws : List (BitVec 32)) (_h : ws ≠ []),
    -(2 ^ (32 * ws.length - 1) : Int) ≤ limbsSigned ws ∧
    limbsSigned ws < (2 ^ (32 * ws.length - 1) : Int)
  | [], h => absurd rfl h
  | [w], _ => by
    simp only [limbsSigned, List.length_singleton]
    exact ⟨w.le_toInt, w.toInt_lt⟩
  | w :: w2 :: rest, _ => by
    have ⟨hlo, hhi⟩ := limbsSigned_bounds (w2 :: rest) (List.cons_ne_nil _ _)
    simp only [limbsSigned, List.length_cons] at hlo hhi ⊢
    have hw := w.isLt
    have hpow : (2 : Int) ^ (32 * (rest.length + 1 + 1) - 1) =
        2 ^ 32 * (2 : Int) ^ (32 * (rest.length + 1) - 1) := by
      rw [← Int.pow_add]
      congr 1
      omega
    rw [hpow]
    have h1 : -(2 ^ 32 * (2 : Int) ^ (32 * (rest.length + 1) - 1)) ≤
        2 ^ 32 * limbsSigned (w2 :: rest) := by
      rw [← Int.mul_neg]
      exact Int.mul_le_mul_of_nonneg_left hlo (by decide)
    have h2 : 2 ^ 32 * limbsSigned (w2 :: rest) + 2 ^ 32 ≤
        2 ^ 32 * (2 : Int) ^ (32 * (rest.length + 1) - 1) := by
      rw [show 2 ^ 32 * limbsSigned (w2 :: rest) + 2 ^ 32 =
          2 ^ 32 * (limbsSigned (w2 :: rest) + 1) by omega]
      exact Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
    omega

/-- Sign-truncation theorem: if a `(m + 1)`-limb signed integer fits in `(n + 1)` signed limbs
(`n ≤ m`), then taking the low `n + 1` limbs preserves its exact signed integer value. -/
theorem limbsSigned_take_eq {ws : List (BitVec 32)} {n : Nat}
    (hLen : n + 1 ≤ ws.length)
    (hLo : -(2 ^ (32 * (n + 1) - 1) : Int) ≤ limbsSigned ws)
    (hHi : limbsSigned ws < (2 ^ (32 * (n + 1) - 1) : Int)) :
    limbsSigned (ws.take (n + 1)) = limbsSigned ws := by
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
            intro h
            have := congrArg List.length h
            rw [List.length_take, Nat.min_eq_left hRestLen] at this
            cases this
          have hRestNe : rest ≠ [] := by
            intro h
            subst h
            simp at hRestLen
          simp only [List.take]
          rw [limbsSigned_cons_ne_nil w hTakeNe, limbsSigned_cons_ne_nil w hRestNe]
          have hpow : (2 : Int) ^ (32 * (k'' + 1 + 1)) = 2 ^ 32 * (2 : Int) ^ (32 * (k'' + 1)) := by
            rw [← Int.pow_add]; congr 1; omega
          rw [hpow, Int.add_emod, Int.add_emod (w.toNat : Int),
            Int.mul_emod_mul_of_pos _ _ (by decide : (0 : Int) < 2 ^ 32), hTail,
            ← Int.mul_emod_mul_of_pos _ _ (by decide : (0 : Int) < 2 ^ 32)]
  have hM := hMod (n + 1) ws hLen (by omega)
  have hTakeLen : (ws.take (n + 1)).length = n + 1 := by simp [List.length_take]; omega
  have hTakeNe : ws.take (n + 1) ≠ [] := by
    intro h; rw [h] at hTakeLen; cases hTakeLen
  have ⟨hTLo, hTHi⟩ := limbsSigned_bounds (ws.take (n + 1)) hTakeNe
  rw [hTakeLen] at hTLo hTHi
  have hPow2 : (2 : Int) ^ (32 * (n + 1)) = 2 * (2 : Int) ^ (32 * (n + 1) - 1) := by
    conv => lhs; rw [show 32 * (n + 1) = (32 * (n + 1) - 1) + 1 by omega]
    rw [Int.pow_succ, Int.mul_comm]
  rw [hPow2] at hM
  have hSub0 : (limbsSigned (ws.take (n + 1)) - limbsSigned ws) %
      (2 * (2 : Int) ^ (32 * (n + 1) - 1)) = 0 := by
    rw [Int.sub_emod, hM, Int.sub_self, Int.zero_emod]
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hSub0
  have hPPos : (0 : Int) < (2 : Int) ^ (32 * (n + 1) - 1) := Int.pow_pos (by decide)
  have hq0 : q = 0 := by
    by_cases hgt : 1 ≤ q
    · have h1 := Int.mul_le_mul_of_nonneg_left hgt
        (show (0 : Int) ≤ 2 * (2 : Int) ^ (32 * (n + 1) - 1) by omega)
      omega
    · by_cases hlt : q ≤ -1
      · have h1 := Int.mul_le_mul_of_nonneg_left hlt
          (show (0 : Int) ≤ 2 * (2 : Int) ^ (32 * (n + 1) - 1) by omega)
        omega
      · omega
  rw [hq0, Int.mul_zero] at hq
  omega

theorem limbsSigned_top_neg_iff {ws : List (BitVec 32)} {top : BitVec 32}
    (hne : ws ≠ []) (hLast : ws.getLast hne = top) :
    top.toInt < 0 ↔ limbsSigned ws < 0 := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hLast
      subst hLast
      simp [limbsSigned]
    | cons w2 r2 =>
      have hLast' : (w2 :: r2).getLast (List.cons_ne_nil _ _) = top := by
        simpa [List.getLast_cons] using hLast
      have hrec := ih (List.cons_ne_nil _ _) hLast'
      rw [limbsSigned_cons_ne_nil w (List.cons_ne_nil _ _)]
      have hw := w.isLt
      constructor <;> intro h <;> omega

end

/-! ## 2. Private Decode & Per-Iteration `CoreExec` Helpers -/

private theorem c0_coreExec_of_sl_eq (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : c0Img.decodeSLBlock pc n = some ops)
    {c : BioCoreState} {im : Imem} {inVals : List (BitVec 32)}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre3 c0Img 0 ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 0 ops c im inVals
    CoreExec c0Img 0 evs c im c' im' ∧ c0Img.Loaded im' ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hs : (c0Img.decodeSLBlock pc n).isSome = true := by rw [hdec]; rfl
  have hg : (c0Img.decodeSLBlock pc n).get hs = ops := by simp [hdec]
  have h := coreExec_of_sl c0Img 0 pc n hload hnt hnp hpc hs (by rw [hg]; exact hpre)
  rw [hg] at h
  exact h

private theorem coreExec_castEvs {ci : CoreImg} {cid : CoreId}
    {e1 e2 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (h : CoreExec ci cid e1 c0 im0 c1 im1) (heq : e1 = e2) :
    CoreExec ci cid e2 c0 im0 c1 im1 :=
  heq ▸ h

private def isPureMiniOp3 : MiniOp3 → Bool
  | .nop | .bin _ _ _ _ | .imm _ _ _ _ | .fifoPush _ _ | .fifoPushZero _ | .evSet _ | .evClr _ =>
    true
  | _ => false

private theorem slBlockPre3_of_pure (ci : CoreImg) (cid : CoreId)
    (ops : List (Nat × MiniOp3 × Nat)) (hp : ops.all (fun t => isPureMiniOp3 t.2.1) = true)
    (c : BioCoreState) (im : Imem) (inVals : List (BitVec 32)) :
    SLBlockPre3 ci cid ops c im inVals := by
  induction ops generalizing c im inVals with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨pc, op, sz⟩
    simp only [List.all_cons, Bool.and_eq_true] at hp
    refine ⟨?_, ih hp.2 _ _ _⟩
    cases op <;> simp [isPureMiniOp3] at hp <;> trivial

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind

private theorem bv32_sub_one_eq_ofNat {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  rw [show n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv32_srli30_toNat (x : BitVec 32) :
    (x.ushiftRight 30).toNat = x.toNat / 2 ^ 30 := by
  simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_srai31_toInt (x : BitVec 32) :
    (x.sshiftRight 31).toInt = if x.toInt < 0 then -1 else 0 := by
  have hlo := x.le_toInt
  have hhi := x.toInt_lt
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split <;> omega

private theorem bv32_toInt_eq_toNat_add_srai31 (x : BitVec 32) :
    x.toInt = (x.toNat : Int) + 2 ^ 32 * (x.sshiftRight 31).toInt := by
  rw [bv32_srai31_toInt, BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt
  split <;> split <;> omega

private theorem bv32_add_carry_nat (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1 else 0) = a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · have hadd : (a + b).toNat = a.toNat + b.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
    have hult : (a + b).ult b = false := by
      simp only [BitVec.ult, hadd, decide_eq_false_iff_not]
      omega
    simp only [hult, Bool.false_eq_true, ↓reduceIte, hadd]
    omega
  · have hadd : (a + b).toNat = a.toNat + b.toNat - 2 ^ 32 := by
      rw [BitVec.toNat_add]
      omega
    have hult : (a + b).ult b = true := by
      simp only [BitVec.ult, hadd, decide_eq_true_eq]
      omega
    simp only [hult, ↓reduceIte, hadd]
    omega

private theorem int_mul_nonneg_bound {a b A B : Int}
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : 0 ≤ b) (hb2 : b ≤ B) (hA : 0 ≤ A) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 := Int.mul_le_mul_of_nonneg_right ha2 hb1
  have h2 := Int.mul_le_mul_of_nonneg_left hb2 hA
  have h3 := Int.mul_le_mul_of_nonneg_right ha1 hb1
  rw [Int.neg_mul] at h3
  exact ⟨by omega, by omega⟩

private theorem int_mul_sym_bound {a b A B : Int}
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B) (hA : 0 ≤ A) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  by_cases hb : 0 ≤ b
  · exact int_mul_nonneg_bound ha1 ha2 hb hb2 hA
  · have h := int_mul_nonneg_bound (a := -a) (b := -b) (A := A) (B := B)
      (by omega) (by omega) (by omega) (by omega) hA
    rw [Int.neg_mul_neg] at h
    exact h

private theorem bv32_mul_mulhsu_eq (s u : BitVec 32) :
    ((s * u).toNat : Int) + 2 ^ 32 * (Kraken.RISCV.rvMulhsu s u).toInt = s.toInt *
      (u.toNat : Int) := by
  have hs := s.le_toInt
  have hs2 := s.toInt_lt
  have hu := u.isLt
  have hlo : ((s * u).toNat : Int) = (s.toInt * (u.toNat : Int)) % (2 ^ 32 : Int) := by
    have hms : (s.toNat : Int) % (2 ^ 32 : Int) = s.toInt % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hmul : ((s * u).toNat : Int) = ((s.toNat : Int) * (u.toNat : Int)) % (2 ^ 32 : Int) := by
      simp [BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul]
    rw [hmul, Int.mul_emod, hms, ← Int.mul_emod]
  have hhi : (Kraken.RISCV.rvMulhsu s u).toInt = (s.toInt * (u.toNat : Int)) / (2 ^ 32 : Int) := by
    have ⟨hprod_lo', hprod_hi'⟩ := int_mul_nonneg_bound (a := s.toInt) (b := (u.toNat : Int))
      (A := 2 ^ 31) (B := 2 ^ 32 - 1) (by omega) (by omega) (by omega) (by omega) (by decide)
    have hprod_lo : (-2 ^ 63 : Int) ≤ s.toInt * (u.toNat : Int) := by omega
    have hprod_hi : s.toInt * (u.toNat : Int) < 2 ^ 63 := by omega
    simp only [Kraken.RISCV.rvMulhsu]
    have hse : (s.signExtend 64).toInt = s.toInt := BitVec.toInt_signExtend_of_le (by omega)
    have hze : (u.zeroExtend 64).toInt = (u.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]
      split <;> omega
    have hpm : (s.signExtend (32 + 32) * u.zeroExtend (32 + 32)).toInt =
        s.toInt * (u.toNat : Int) := by
      rw [BitVec.toInt_mul, hse, hze, Int.bmod_eq_of_le (by omega) (by omega)]
    let P := s.signExtend (32 + 32) * u.zeroExtend (32 + 32)
    have hPNat : (P.extractLsb' 32 32).toNat = P.toNat / 2 ^ 32 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      have := P.isLt
      exact Nat.mod_eq_of_lt (by omega)
    have hPI : P.toInt = s.toInt * (u.toNat : Int) := hpm
    rw [BitVec.toInt_eq_toNat_cond, hPNat]
    rw [BitVec.toInt_eq_toNat_cond] at hPI
    have hPLt := P.isLt
    split at hPI <;> split <;> omega
  rw [hlo, hhi]
  omega

private theorem bv32_mul_mulh_eq (s t : BitVec 32) :
    ((s * t).toNat : Int) + 2 ^ 32 * (Kraken.RISCV.rvMulh s t).toInt = s.toInt * t.toInt := by
  have hs := s.le_toInt
  have hs2 := s.toInt_lt
  have ht := t.le_toInt
  have ht2 := t.toInt_lt
  have hlo : ((s * t).toNat : Int) = (s.toInt * t.toInt) % (2 ^ 32 : Int) := by
    have hms : (s.toNat : Int) % (2 ^ 32 : Int) = s.toInt % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hmt : (t.toNat : Int) % (2 ^ 32 : Int) = t.toInt % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hmul : ((s * t).toNat : Int) = ((s.toNat : Int) * (t.toNat : Int)) % (2 ^ 32 : Int) := by
      simp [BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul]
    rw [hmul, Int.mul_emod, hms, hmt, ← Int.mul_emod]
  have hhi : (Kraken.RISCV.rvMulh s t).toInt = (s.toInt * t.toInt) / (2 ^ 32 : Int) := by
    have ⟨hprod_lo', hprod_hi'⟩ := int_mul_sym_bound (a := s.toInt) (b := t.toInt)
      (A := 2 ^ 31) (B := 2 ^ 31) (by omega) (by omega) (by omega) (by omega) (by decide)
    have hprod_lo : (-2 ^ 63 : Int) ≤ s.toInt * t.toInt := by omega
    have hprod_hi : s.toInt * t.toInt < 2 ^ 63 := by omega
    simp only [Kraken.RISCV.rvMulh]
    have hse1 : (s.signExtend 64).toInt = s.toInt := BitVec.toInt_signExtend_of_le (by omega)
    have hse2 : (t.signExtend 64).toInt = t.toInt := BitVec.toInt_signExtend_of_le (by omega)
    have hpm : (s.signExtend (32 + 32) * t.signExtend (32 + 32)).toInt = s.toInt * t.toInt := by
      rw [BitVec.toInt_mul, hse1, hse2, Int.bmod_eq_of_le (by omega) (by omega)]
    let P := s.signExtend (32 + 32) * t.signExtend (32 + 32)
    have hPNat : (P.extractLsb' 32 32).toNat = P.toNat / 2 ^ 32 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      have := P.isLt
      exact Nat.mod_eq_of_lt (by omega)
    have hPI : P.toInt = s.toInt * t.toInt := hpm
    rw [BitVec.toInt_eq_toNat_cond, hPNat]
    rw [BitVec.toInt_eq_toNat_cond] at hPI
    have hPLt := P.isLt
    split at hPI <;> split <;> omega
  rw [hlo, hhi]
  omega

private theorem bv32_sum5_toInt (a b c d e : BitVec 32) :
    (a + (b + c) + d + e).toInt =
      (a.toInt + b.toInt + c.toInt + d.toInt + e.toInt).bmod (2 ^ 32) := by
  have hbmL : ∀ x y : Int, (x.bmod (2 ^ 32) + y).bmod (2 ^ 32) = (x + y).bmod (2 ^ 32) := by
    intro x y; simp only [Int.bmod]; omega
  have hbmR : ∀ x y : Int, (x + y.bmod (2 ^ 32)).bmod (2 ^ 32) = (x + y).bmod (2 ^ 32) := by
    intro x y; simp only [Int.bmod]; omega
  rw [BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_add,
    hbmL, hbmR, ← Int.add_assoc, Int.add_assoc _ d.toInt e.toInt, hbmL, ← Int.add_assoc]

private theorem sg_mac_u_arith (u v f g c : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let p0 := u * f
    let h0 := Kraken.RISCV.rvMulhsu u f
    let p1 := v * g
    let h1 := Kraken.RISCV.rvMulhsu v g
    let s1 := p0 + p1
    let k1 : BitVec 32 := if s1.ult p1 then 1#32 else 0#32
    let s := s1 + c
    let k2 : BitVec 32 := if s.ult c then 1#32 else 0#32
    let cOut := c.sshiftRight 31 + (h0 + h1) + k1 + k2
    cOut.toInt.natAbs ≤ 2 ^ 30 ∧
    (s.toNat : Int) + 2 ^ 32 * cOut.toInt =
      u.toInt * (f.toNat : Int) + v.toInt * (g.toNat : Int) + c.toInt := by
  have hm0 := bv32_mul_mulhsu_eq u f
  have hm1 := bv32_mul_mulhsu_eq v g
  have hcs := bv32_toInt_eq_toNat_add_srai31 c
  have h1a := bv32_add_carry_nat (u * f) (v * g)
  have h1b := bv32_add_carry_nat (u * f + v * g) c
  have hAbsU : (u.toInt * (f.toNat : Int)).natAbs ≤ u.toInt.natAbs * (2 ^ 32 - 1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt f.isLt)
  have hAbsV : (v.toInt * (g.toNat : Int)).natAbs ≤ v.toInt.natAbs * (2 ^ 32 - 1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt g.isLt)
  have hSumB : (u.toInt * (f.toNat : Int) + v.toInt * (g.toNat : Int) + c.toInt).natAbs ≤
      2 ^ 62 := by
    have h1 : (u.toInt.natAbs + v.toInt.natAbs) * (2 ^ 32 - 1) ≤ 2 ^ 30 * (2 ^ 32 - 1) :=
      Nat.mul_le_mul_right _ huv
    have h2 : u.toInt.natAbs * (2 ^ 32 - 1) + v.toInt.natAbs * (2 ^ 32 - 1) =
        (u.toInt.natAbs + v.toInt.natAbs) * (2 ^ 32 - 1) := (Nat.add_mul _ _ _).symm
    omega
  have hk1 : (if (u * f + v * g).ult (v * g) then (1#32 : BitVec 32) else 0#32).toInt =
      if (u * f + v * g).ult (v * g) then 1 else 0 := by split <;> rfl
  have hk2 : (if (u * f + v * g + c).ult c then (1#32 : BitVec 32) else 0#32).toInt =
      if (u * f + v * g + c).ult c then 1 else 0 := by split <;> rfl
  let hSum : Int := (c.sshiftRight 31).toInt + (Kraken.RISCV.rvMulhsu u f).toInt +
    (Kraken.RISCV.rvMulhsu v g).toInt +
    (if (u * f + v * g).ult (v * g) then (1#32 : BitVec 32) else 0#32).toInt +
    (if (u * f + v * g + c).ult c then (1#32 : BitVec 32) else 0#32).toInt
  have hExact : ((u * f + v * g + c).toNat : Int) + 2 ^ 32 * hSum =
      u.toInt * (f.toNat : Int) + v.toInt * (g.toNat : Int) + c.toInt := by
    clear hAbsU hAbsV hSumB huv hc
    dsimp only [hSum]
    rw [hk1, hk2]
    by_cases hc1 : (u * f + v * g).ult (v * g) = true <;>
      by_cases hc2 : (u * f + v * g + c).ult c = true <;>
      simp only [hc1, hc2, ↓reduceIte, Bool.false_eq_true] at h1a h1b ⊢ <;>
      omega
  have hSumFit : hSum.natAbs ≤ 2 ^ 30 := by
    have hsLt := (u * f + v * g + c).isLt
    have hSlo : -(2 ^ 62 : Int) ≤ u.toInt * (f.toNat : Int) + v.toInt * (g.toNat : Int) +
      c.toInt := by
      omega
    have hShi : u.toInt * (f.toNat : Int) + v.toInt * (g.toNat : Int) + c.toInt ≤ 2 ^ 62 := by
      omega
    omega
  have hModEq :
      (c.sshiftRight 31 + (Kraken.RISCV.rvMulhsu u f + Kraken.RISCV.rvMulhsu v g) +
        (if (u * f + v * g).ult (v * g) then 1#32 else 0#32) +
        (if (u * f + v * g + c).ult c then 1#32 else 0#32)).toInt = hSum := by
    rw [bv32_sum5_toInt]
    change hSum.bmod (2 ^ 32) = hSum
    exact Int.bmod_eq_of_le (by omega) (by omega)
  dsimp only
  rw [hModEq]
  exact ⟨hSumFit, hExact⟩

private theorem sg_mac_s_arith (u v f g c : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let p0 := u * f
    let h0 := Kraken.RISCV.rvMulh u f
    let p1 := v * g
    let h1 := Kraken.RISCV.rvMulh v g
    let s1 := p0 + p1
    let k1 : BitVec 32 := if s1.ult p1 then 1#32 else 0#32
    let s := s1 + c
    let k2 : BitVec 32 := if s.ult c then 1#32 else 0#32
    let cOut := c.sshiftRight 31 + (h0 + h1) + k1 + k2
    cOut.toInt.natAbs ≤ 2 ^ 30 ∧
    (s.toNat : Int) + 2 ^ 32 * cOut.toInt =
      u.toInt * f.toInt + v.toInt * g.toInt + c.toInt := by
  have hm0 := bv32_mul_mulh_eq u f
  have hm1 := bv32_mul_mulh_eq v g
  have hcs := bv32_toInt_eq_toNat_add_srai31 c
  have h1a := bv32_add_carry_nat (u * f) (v * g)
  have h1b := bv32_add_carry_nat (u * f + v * g) c
  have hAbsU : (u.toInt * f.toInt).natAbs ≤ u.toInt.natAbs * 2 ^ 31 := by
    rw [Int.natAbs_mul]
    have := f.le_toInt; have := f.toInt_lt
    exact Nat.mul_le_mul_left _ (by omega)
  have hAbsV : (v.toInt * g.toInt).natAbs ≤ v.toInt.natAbs * 2 ^ 31 := by
    rw [Int.natAbs_mul]
    have := g.le_toInt; have := g.toInt_lt
    exact Nat.mul_le_mul_left _ (by omega)
  have hSumB : (u.toInt * f.toInt + v.toInt * g.toInt + c.toInt).natAbs ≤ 2 ^ 61 + 2 ^ 30 := by
    have h1 : (u.toInt.natAbs + v.toInt.natAbs) * 2 ^ 31 ≤ 2 ^ 30 * 2 ^ 31 :=
      Nat.mul_le_mul_right _ huv
    have h2 : u.toInt.natAbs * 2 ^ 31 + v.toInt.natAbs * 2 ^ 31 =
        (u.toInt.natAbs + v.toInt.natAbs) * 2 ^ 31 := (Nat.add_mul _ _ _).symm
    omega
  have hk1 : (if (u * f + v * g).ult (v * g) then (1#32 : BitVec 32) else 0#32).toInt =
      if (u * f + v * g).ult (v * g) then 1 else 0 := by split <;> rfl
  have hk2 : (if (u * f + v * g + c).ult c then (1#32 : BitVec 32) else 0#32).toInt =
      if (u * f + v * g + c).ult c then 1 else 0 := by split <;> rfl
  let hSum : Int := (c.sshiftRight 31).toInt + (Kraken.RISCV.rvMulh u f).toInt +
    (Kraken.RISCV.rvMulh v g).toInt +
    (if (u * f + v * g).ult (v * g) then (1#32 : BitVec 32) else 0#32).toInt +
    (if (u * f + v * g + c).ult c then (1#32 : BitVec 32) else 0#32).toInt
  have hExact : ((u * f + v * g + c).toNat : Int) + 2 ^ 32 * hSum =
      u.toInt * f.toInt + v.toInt * g.toInt + c.toInt := by
    clear hAbsU hAbsV hSumB huv hc
    dsimp only [hSum]
    rw [hk1, hk2]
    by_cases hc1 : (u * f + v * g).ult (v * g) = true <;>
      by_cases hc2 : (u * f + v * g + c).ult c = true <;>
      simp only [hc1, hc2, ↓reduceIte, Bool.false_eq_true] at h1a h1b ⊢ <;>
      omega
  have hSumFit : hSum.natAbs ≤ 2 ^ 30 := by
    have hsLt := (u * f + v * g + c).isLt
    have hSlo : -(2 ^ 61 + 2 ^ 30 : Int) ≤ u.toInt * f.toInt + v.toInt * g.toInt + c.toInt := by
      omega
    have hShi : u.toInt * f.toInt + v.toInt * g.toInt + c.toInt ≤ 2 ^ 61 + 2 ^ 30 := by omega
    omega
  have hModEq :
      (c.sshiftRight 31 + (Kraken.RISCV.rvMulh u f + Kraken.RISCV.rvMulh v g) +
        (if (u * f + v * g).ult (v * g) then 1#32 else 0#32) +
        (if (u * f + v * g + c).ult c then 1#32 else 0#32)).toInt = hSum := by
    rw [bv32_sum5_toInt]
    change hSum.bmod (2 ^ 32) = hSum
    exact Int.bmod_eq_of_le (by omega) (by omega)
  dsimp only
  rw [hModEq]
  exact ⟨hSumFit, hExact⟩

private theorem bv32_splice30_toNat (s prev : BitVec 32) (hprev : prev.toNat < 4) :
    ((s <<< 2) ||| prev).toNat + 2 ^ 32 * (s.ushiftRight 30).toNat =
      4 * s.toNat + prev.toNat := by
  have hs := s.isLt
  have hshl : (s <<< 2).toNat = (4 * s.toNat) % 2 ^ 32 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hsr : (s.ushiftRight 30).toNat = s.toNat / 2 ^ 30 := bv32_srli30_toNat s
  have hEqAdd : (s <<< 2) ||| prev = (s <<< 2) + prev := by
    have hp4 : prev = 0#32 ∨ prev = 1#32 ∨ prev = 2#32 ∨ prev = 3#32 := by
      rcases (by omega : prev.toNat = 0 ∨ prev.toNat = 1 ∨ prev.toNat = 2 ∨ prev.toNat = 3) with
        h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_add, hshl]
    have hDiv4 : (4 * s.toNat) % 2 ^ 32 % 4 = 0 := by omega
    have hLt32 : (4 * s.toNat) % 2 ^ 32 + prev.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hLt32]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, show (4 * s.toNat) % 2 ^ 32 = 4 * ((4 * s.toNat) % 2 ^ 32 / 4) by omega]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have h4m : (4 * ((4 * s.toNat) % 2 ^ 32 / 4)) % 2 = 0 := by omega
      have h4a : (4 * ((4 * s.toNat) % 2 ^ 32 / 4) + prev.toNat) % 2 = prev.toNat % 2 := by omega
      rw [h4m, h4a]
      simp
    | succ k =>
      cases k with
      | zero =>
        simp only [Nat.testBit_succ, Nat.testBit_zero]
        have h4d : (4 * ((4 * s.toNat) % 2 ^ 32 / 4)) / 2 % 2 = 0 := by omega
        have h4a : (4 * ((4 * s.toNat) % 2 ^ 32 / 4) + prev.toNat) / 2 % 2 =
            prev.toNat / 2 % 2 := by omega
        rw [h4d, h4a]
        simp
      | succ k' =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
          Nat.testBit_succ, Nat.testBit_succ]
        have hlt4 : prev.toNat / 2 / 2 = 0 := by omega
        have hq : (4 * ((4 * s.toNat) % 2 ^ 32 / 4) + prev.toNat) / 2 / 2 =
            (4 * s.toNat) % 2 ^ 32 / 4 := by omega
        have hq0 : (4 * ((4 * s.toNat) % 2 ^ 32 / 4)) / 2 / 2 =
            (4 * s.toNat) % 2 ^ 32 / 4 := by omega
        rw [hlt4, hq, hq0, Nat.zero_testBit, Bool.or_false]
  rw [hEqAdd, BitVec.toNat_add, hshl, hsr]
  have hModLt : (4 * s.toNat) % 2 ^ 32 + prev.toNat < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hModLt]
  omega

private theorem bv32_top_or_shl2_toInt (c prev : BitVec 32)
    (hprev : prev.toNat < 4) (hFit : -(2 ^ 31 : Int) ≤ 4 * c.toInt + (prev.toNat : Int))
    (hFitHi : 4 * c.toInt + (prev.toNat : Int) < 2 ^ 31) :
    (prev ||| (c <<< 2)).toInt = 4 * c.toInt + (prev.toNat : Int) := by
  have hComm : prev ||| (c <<< 2) = (c <<< 2) ||| prev := BitVec.or_comm _ _
  have hsp := bv32_splice30_toNat c prev hprev
  have hsr := bv32_srli30_toNat c
  have hToInt : ((c <<< 2) ||| prev).toInt =
      (((c <<< 2) ||| prev).toNat : Int).bmod (2 ^ 32) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt := ((c <<< 2) ||| prev).isLt
    simp only [Int.bmod]
    split <;> omega
  have hMod : (((c <<< 2) ||| prev).toNat : Int) % (2 ^ 32 : Int) =
      (4 * c.toInt + (prev.toNat : Int)) % (2 ^ 32 : Int) := by
    have hcMod : (c.toNat : Int) % (2 ^ 32 : Int) = c.toInt % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; have := c.isLt; split <;> omega
    have h1 : (((c <<< 2) ||| prev).toNat : Int) % (2 ^ 32 : Int) =
        (4 * (c.toNat : Int) + (prev.toNat : Int)) % (2 ^ 32 : Int) := by omega
    rw [h1, Int.add_emod, Int.mul_emod, hcMod, ← Int.mul_emod, ← Int.add_emod]
  rw [hComm, hToInt]
  have hBmodEq : (((c <<< 2) ||| prev).toNat : Int).bmod (2 ^ 32) =
      (4 * c.toInt + (prev.toNat : Int)).bmod (2 ^ 32) := by
    unfold Int.bmod
    simp only [Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl, hMod]
  rw [hBmodEq, Int.bmod_eq_of_le hFit hFitHi]

/-! ## 3. Decode Certificates & Parametric Iteration Proofs -/

private noncomputable def sgFgProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0aec, .imm .addi .x5 .x0 0, 2), (0x0aee, .imm .addi .x7 .x0 (-1), 2)]

private noncomputable def sgFgHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0af0, .lw .x13 .x11 0, 2), (0x0af2, .lw .x14 .x12 0, 2),
   (0x0af4, .bin .mul .x15 .x8 .x13, 4)]

private noncomputable def sgFgUOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0afc, .bin .mulhsu .x3 .x8 .x13, 4), (0x0b00, .bin .mul .x13 .x9 .x14, 4),
   (0x0b04, .bin .mulhsu .x4 .x9 .x14, 4)]

private noncomputable def sgFgSOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b4a, .bin .mulh .x3 .x8 .x13, 4), (0x0b4e, .bin .mul .x13 .x9 .x14, 4),
   (0x0b52, .bin .mulh .x4 .x9 .x14, 4)]

private noncomputable def sgFgAcc1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0b08, .bin .add .x15 .x15 .x13, 2), (0x0b0a, .imm .addi .x11 .x11 4, 2),
   (0x0b0c, .bin .sltu .x13 .x15 .x13, 4), (0x0b10, .bin .add .x15 .x15 .x5, 2),
   (0x0b12, .imm .addi .x12 .x12 4, 2), (0x0b14, .bin .sltu .x14 .x15 .x5, 4)]

private noncomputable def sgFgAcc2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0b18, .imm .srai .x5 .x5 31, 4), (0x0b1c, .bin .add .x3 .x3 .x4, 2),
   (0x0b1e, .bin .add .x5 .x5 .x3, 2), (0x0b20, .bin .add .x5 .x5 .x13, 2),
   (0x0b22, .bin .add .x5 .x5 .x14, 2)]

private noncomputable def sgFgStoreOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b28, .imm .slli .x13 .x15 2, 4), (0x0b2c, .bin .or .x13 .x13 .x7, 4),
   (0x0b30, .sw .x13 .x10 0, 2), (0x0b32, .imm .addi .x10 .x10 4, 2)]

private noncomputable def sgFgFootOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b34, .imm .srli .x7 .x15 30, 4), (0x0b38, .imm .addi .x6 .x6 (-1), 4)]

private noncomputable def sgFgEpiOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b40, .imm .slli .x5 .x5 2, 2), (0x0b42, .bin .or .x15 .x7 .x5, 4),
   (0x0b46, .sw .x15 .x10 0, 2)]

private theorem sgFgPro_chk : c0Img.decodeSLBlock 0x0aec 2 = some sgFgProOps := by decide
private theorem sgFgHead_chk : c0Img.decodeSLBlock 0x0af0 3 = some sgFgHeadOps := by decide
private theorem sgFgBeq_chk : c0Img.checkBranchAt 0x0af8 0 .x6 .x0 82 4 = true := by decide
private theorem sgFgU_chk : c0Img.decodeSLBlock 0x0afc 3 = some sgFgUOps := by decide
private theorem sgFgS_chk : c0Img.decodeSLBlock 0x0b4a 3 = some sgFgSOps := by decide
private theorem sgFgSJal_chk : c0Img.checkJalAt 0x0b56 .x0 (-78) 2 = true := by decide
private theorem sgFgAcc1_chk : c0Img.decodeSLBlock 0x0b08 6 = some sgFgAcc1Ops := by decide
private theorem sgFgAcc2_chk : c0Img.decodeSLBlock 0x0b18 5 = some sgFgAcc2Ops := by decide
private theorem sgFgBlt_chk : c0Img.checkBranchAt 0x0b24 2 .x7 .x0 16 4 = true := by decide
private theorem sgFgStore_chk : c0Img.decodeSLBlock 0x0b28 4 = some sgFgStoreOps := by decide
private theorem sgFgFoot_chk : c0Img.decodeSLBlock 0x0b34 2 = some sgFgFootOps := by decide
private theorem sgFgBge_chk : c0Img.checkBranchAt 0x0b3c 3 .x6 .x0 (-76) 4 = true := by decide
private theorem sgFgEpi_chk : c0Img.decodeSLBlock 0x0b40 3 = some sgFgEpiOps := by decide
private theorem sgFgRet_chk : c0Img.checkRetAt 0x0b48 = true := by decide

private theorem bv32_ofNat_not_beq0 {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 31) :
    (BitVec.ofNat 32 n == 0#32) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this
  omega

private theorem branchTaken3_ofNat {n : Nat} (h2 : n < 2 ^ 31) :
    branchTaken 3 (BitVec.ofNat 32 n) 0#32 = true := by
  have hToInt : (BitVec.ofNat 32 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
    split <;> omega
  simp only [branchTaken, BitVec.slt, hToInt, show (0#32 : BitVec 32).toInt = 0 from rfl,
    decide_eq_false (by omega : ¬((n : Int) < 0)), Bool.not_false]

private theorem bv32_lt4_not_slt0 {x : BitVec 32} (hx : x.toNat < 4) :
    x.slt 0#32 = false := by
  have hToInt : x.toInt = (x.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  simp only [BitVec.slt, hToInt, decide_eq_false_iff_not]
  have h0 : (0#32 : BitVec 32).toInt = 0 := rfl
  omega

private theorem sg_fg_iter0_n_exec {im : Imem} {ra sp x3 x4 u v dst fPtr gPtr x13 x14 x15 x26 x27 :
    BitVec 32} {n : Nat} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hload : c0Img.Loaded im)
    (hfHi : fPtr.toNat < 0x1000) (hfAl : fPtr.toNat % 4 = 0)
    (hgHi : gPtr.toNat < 0x1000) (hgAl : gPtr.toNat % 4 = 0)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    let f0 := im.readWord (fPtr.extractLsb' 2 10)
    let g0 := im.readWord (gPtr.extractLsb' 2 10)
    ∃ s0 c1 x3' x4' x13' x14' : BitVec 32,
      CoreExec c0Img 0 sgFgIter0Evs
        ⟨0x0af0#32, ⟨ra, sp, x3, x4, 0#32, BitVec.ofNat 32 n, 0xffffffff#32, u, v, dst, fPtr, gPtr,
          x13, x14, x15⟩, x26, x27, false, none⟩ im
        ⟨0x0af0#32, ⟨ra, sp, x3', x4', c1, BitVec.ofNat 32 (n - 1), s0.ushiftRight 30, u, v, dst,
          fPtr + 4#32, gPtr + 4#32, x13', x14', s0⟩, x26, x27, false, none⟩ im ∧
      c1.toInt.natAbs ≤ 2 ^ 30 ∧
      (s0.toNat : Int) + 2 ^ 32 * c1.toInt =
        u.toInt * (f0.toNat : Int) + v.toInt * (g0.toNat : Int) := by
  have hf0 : isLocalWordAddr (fPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hfHi, hfAl⟩
  have hg0 : isLocalWordAddr (gPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hgHi, hgAl⟩
  obtain ⟨heH, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0af0 3 sgFgHeadOps sgFgHead_chk
    (c := ⟨0x0af0#32, ⟨ra, sp, x3, x4, 0#32, BitVec.ofNat 32 n, 0xffffffff#32, u, v, dst, fPtr,
      gPtr, x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgHeadOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨hf0, hg0, trivial, trivial⟩)
  dsimp only [sgFgHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heH
  simp only [show (0x0af0#32 : BitVec 32) + 2#32 + 2#32 + 4#32 = 0x0af8#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero] at heH
  let f0 := im.readWord (fPtr.extractLsb' 2 10)
  let g0 := im.readWord (gPtr.extractLsb' 2 10)
  have heBeq := coreExec_branch_tgt c0Img 0 0x0af8 0 .x6 .x0 82 4 0x0b4a#32 0x0afc#32 sgFgBeq_chk
    rfl rfl hload (c := ⟨0x0af8#32, ⟨ra, sp, x3, x4, 0#32, BitVec.ofNat 32 n, 0xffffffff#32, u, v,
      dst, fPtr, gPtr, f0, g0, u * f0⟩, x26, x27, false, none⟩) rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get, bv32_ofNat_not_beq0 (n := n) (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte] at heBeq
  obtain ⟨heU, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0afc 3 sgFgUOps sgFgU_chk
    (c := ⟨0x0afc#32, ⟨ra, sp, x3, x4, 0#32, BitVec.ofNat 32 n, 0xffffffff#32, u, v, dst, fPtr,
      gPtr, f0, g0, u * f0⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgUOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heU
  simp only [show (0x0afc#32 : BitVec 32) + 4#32 + 4#32 + 4#32 = 0x0b08#32 from rfl] at heU
  let h0 := Kraken.RISCV.rvMulhsu u f0
  let h1 := Kraken.RISCV.rvMulhsu v g0
  obtain ⟨heA1, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b08 6 sgFgAcc1Ops sgFgAcc1_chk
    (c := ⟨0x0b08#32, ⟨ra, sp, h0, h1, 0#32, BitVec.ofNat 32 n, 0xffffffff#32, u, v, dst, fPtr,
      gPtr, v * g0, g0, u * f0⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgAcc1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heA1
  simp only [show (0x0b08#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 = 0x0b18#32
    from rfl, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl] at heA1
  let s1 := u * f0 + v * g0
  let k1 : BitVec 32 := if s1.ult (v * g0) then 1#32 else 0#32
  let s0 := s1 + 0#32
  let k2 : BitVec 32 := if s0.ult 0#32 then 1#32 else 0#32
  obtain ⟨heA2, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b18 5 sgFgAcc2Ops sgFgAcc2_chk
    (c := ⟨0x0b18#32, ⟨ra, sp, h0, h1, 0#32, BitVec.ofNat 32 n, 0xffffffff#32, u, v, dst,
      fPtr + 4#32, gPtr + 4#32, k1, k2, s0⟩, x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgAcc2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heA2
  simp only [show (0x0b18#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0b24#32 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl] at heA2
  let c1 := (0#32 : BitVec 32).sshiftRight 31 + (h0 + h1) + k1 + k2
  have heBlt := coreExec_branch_tgt c0Img 0 0x0b24 2 .x7 .x0 16 4 0x0b34#32 0x0b28#32 sgFgBlt_chk
    rfl rfl hload (c := ⟨0x0b24#32, ⟨ra, sp, h0 + h1, h1, c1, BitVec.ofNat 32 n, 0xffffffff#32, u,
      v, dst, fPtr + 4#32, gPtr + 4#32, k1, k2, s0⟩, x26, x27, false, none⟩) rfl rfl rfl
  simp only [getSReg, BioRegs.get, show branchTaken 2 0xffffffff#32 0#32 = true from rfl,
    ↓reduceIte] at heBlt
  obtain ⟨heF, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b34 2 sgFgFootOps sgFgFoot_chk
    (c := ⟨0x0b34#32, ⟨ra, sp, h0 + h1, h1, c1, BitVec.ofNat 32 n, 0xffffffff#32, u, v, dst,
      fPtr + 4#32, gPtr + 4#32, k1, k2, s0⟩, x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgFootOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heF
  simp only [show (0x0b34#32 : BitVec 32) + 4#32 + 4#32 = 0x0b3c#32 from rfl,
    show (30 : Int64).toBitVec.toNat = 30 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    bv32_sub_one_eq_ofNat (n := n) (by omega) (by omega)] at heF
  have heBge := coreExec_branch_tgt c0Img 0 0x0b3c 3 .x6 .x0 (-76) 4 0x0af0#32 0x0b40#32 sgFgBge_chk
    rfl rfl hload (c := ⟨0x0b3c#32, ⟨ra, sp, h0 + h1, h1, c1, BitVec.ofNat 32 (n - 1),
      s0.ushiftRight 30, u, v, dst, fPtr + 4#32, gPtr + 4#32, k1, k2, s0⟩,
      x26, x27, false, none⟩) rfl rfl rfl
  simp only [getSReg, BioRegs.get, branchTaken3_ofNat (n := n - 1) (by omega), ↓reduceIte] at heBge
  have ⟨hc1, hEq⟩ := sg_mac_u_arith u v f0 g0 0#32 huv (by decide)
  rw [show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero] at hEq
  refine ⟨s0, c1, h0 + h1, h1, k1, k2,
    coreExec_castEvs (heH.trans (heBeq.trans (heU.trans (heA1.trans (heA2.trans (heBlt.trans
      (heF.trans heBge))))))) ?_, hc1, hEq⟩
  simp only [sgFgIter0Evs, c0LocEvs, List.map, List.cons_append, List.nil_append]

private theorem sg_fg_iterMid_n_exec {im : Imem} {ra sp x3 x4 c prev u v dst fPtr gPtr x13 x14 x15
    x26 x27 : BitVec 32} {rem : Nat} (hrem1 : 1 ≤ rem) (hrem8 : rem ≤ 8) (hload : c0Img.Loaded im)
    (hprev : prev.toNat < 4)
    (hdLo : 0x0F30 ≤ dst.toNat) (hdHi : dst.toNat + 4 ≤ 0x1000) (hdAl : dst.toNat % 4 = 0)
    (hfHi : fPtr.toNat < 0x1000) (hfAl : fPtr.toNat % 4 = 0)
    (hgHi : gPtr.toNat < 0x1000) (hgAl : gPtr.toNat % 4 = 0)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let fi := im.readWord (fPtr.extractLsb' 2 10)
    let gi := im.readWord (gPtr.extractLsb' 2 10)
    ∃ si cNext outW x3' x4' x14' : BitVec 32,
      CoreExec c0Img 0 sgFgIterMidEvs
        ⟨0x0af0#32, ⟨ra, sp, x3, x4, c, BitVec.ofNat 32 rem, prev, u, v, dst, fPtr, gPtr,
          x13, x14, x15⟩, x26, x27, false, none⟩ im
        ⟨0x0af0#32, ⟨ra, sp, x3', x4', cNext, BitVec.ofNat 32 (rem - 1), si.ushiftRight 30, u, v,
          dst + 4#32, fPtr + 4#32, gPtr + 4#32, outW, x14', si⟩, x26, x27, false, none⟩
        (im.writeWord (dst.extractLsb' 2 10) outW) ∧
      c0Img.Loaded (im.writeWord (dst.extractLsb' 2 10) outW) ∧
      cNext.toInt.natAbs ≤ 2 ^ 30 ∧
      outW.toNat + 2 ^ 32 * (si.ushiftRight 30).toNat = 4 * si.toNat + prev.toNat ∧
      (si.toNat : Int) + 2 ^ 32 * cNext.toInt =
        u.toInt * (fi.toNat : Int) + v.toInt * (gi.toNat : Int) + c.toInt := by
  have hf0 : isLocalWordAddr (fPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hfHi, hfAl⟩
  have hg0 : isLocalWordAddr (gPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hgHi, hgAl⟩
  have hd0 : c0Img.isStackAddr (dst + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨by dsimp [c0Img]; omega, by omega, hdAl⟩
  obtain ⟨heH, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0af0 3 sgFgHeadOps sgFgHead_chk
    (c := ⟨0x0af0#32, ⟨ra, sp, x3, x4, c, BitVec.ofNat 32 rem, prev, u, v, dst, fPtr, gPtr,
      x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgHeadOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨hf0, hg0, trivial, trivial⟩)
  dsimp only [sgFgHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heH
  simp only [show (0x0af0#32 : BitVec 32) + 2#32 + 2#32 + 4#32 = 0x0af8#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero] at heH
  let fi := im.readWord (fPtr.extractLsb' 2 10)
  let gi := im.readWord (gPtr.extractLsb' 2 10)
  have heBeq := coreExec_branch_tgt c0Img 0 0x0af8 0 .x6 .x0 82 4 0x0b4a#32 0x0afc#32 sgFgBeq_chk
    rfl rfl hload (c := ⟨0x0af8#32, ⟨ra, sp, x3, x4, c, BitVec.ofNat 32 rem, prev, u, v, dst, fPtr,
      gPtr, fi, gi, u * fi⟩, x26, x27, false, none⟩) rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get,
    bv32_ofNat_not_beq0 (n := rem) (by omega) (by omega), Bool.false_eq_true, ↓reduceIte] at heBeq
  obtain ⟨heU, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0afc 3 sgFgUOps sgFgU_chk
    (c := ⟨0x0afc#32, ⟨ra, sp, x3, x4, c, BitVec.ofNat 32 rem, prev, u, v, dst, fPtr, gPtr, fi, gi,
      u * fi⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgUOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heU
  simp only [show (0x0afc#32 : BitVec 32) + 4#32 + 4#32 + 4#32 = 0x0b08#32 from rfl] at heU
  let h0 := Kraken.RISCV.rvMulhsu u fi
  let h1 := Kraken.RISCV.rvMulhsu v gi
  obtain ⟨heA1, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b08 6 sgFgAcc1Ops sgFgAcc1_chk
    (c := ⟨0x0b08#32, ⟨ra, sp, h0, h1, c, BitVec.ofNat 32 rem, prev, u, v, dst, fPtr, gPtr,
      v * gi, gi, u * fi⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgAcc1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heA1
  simp only [show (0x0b08#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 = 0x0b18#32
    from rfl, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl] at heA1
  let s1 := u * fi + v * gi
  let k1 : BitVec 32 := if s1.ult (v * gi) then 1#32 else 0#32
  let si := s1 + c
  let k2 : BitVec 32 := if si.ult c then 1#32 else 0#32
  obtain ⟨heA2, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b18 5 sgFgAcc2Ops sgFgAcc2_chk
    (c := ⟨0x0b18#32, ⟨ra, sp, h0, h1, c, BitVec.ofNat 32 rem, prev, u, v, dst,
      fPtr + 4#32, gPtr + 4#32, k1, k2, si⟩, x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgAcc2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heA2
  simp only [show (0x0b18#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0b24#32 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl] at heA2
  let cNext := c.sshiftRight 31 + (h0 + h1) + k1 + k2
  have heBlt := coreExec_branch_tgt c0Img 0 0x0b24 2 .x7 .x0 16 4 0x0b34#32 0x0b28#32 sgFgBlt_chk
    rfl rfl hload (c := ⟨0x0b24#32, ⟨ra, sp, h0 + h1, h1, cNext, BitVec.ofNat 32 rem, prev, u, v,
      dst, fPtr + 4#32, gPtr + 4#32, k1, k2, si⟩, x26, x27, false, none⟩) rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get, bv32_lt4_not_slt0 hprev, Bool.false_eq_true,
    ↓reduceIte] at heBlt
  obtain ⟨heSt, hldSt, _, _⟩ := c0_coreExec_of_sl_eq 0x0b28 4 sgFgStoreOps sgFgStore_chk
    (c := ⟨0x0b28#32, ⟨ra, sp, h0 + h1, h1, cNext, BitVec.ofNat 32 rem, prev, u, v, dst,
      fPtr + 4#32, gPtr + 4#32, k1, k2, si⟩, x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgStoreOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, hd0, trivial, trivial⟩)
  dsimp only [sgFgStoreOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heSt hldSt
  simp only [show (0x0b28#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 = 0x0b34#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl, BitVec.add_zero] at heSt hldSt
  let outW := (si <<< 2) ||| prev
  let im1 := im.writeWord (dst.extractLsb' 2 10) outW
  obtain ⟨heF, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b34 2 sgFgFootOps sgFgFoot_chk
    (c := ⟨0x0b34#32, ⟨ra, sp, h0 + h1, h1, cNext, BitVec.ofNat 32 rem, prev, u, v, dst + 4#32,
      fPtr + 4#32, gPtr + 4#32, outW, k2, si⟩, x26, x27, false, none⟩)
    (im := im1) (inVals := []) hldSt rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgFootOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heF
  simp only [show (0x0b34#32 : BitVec 32) + 4#32 + 4#32 = 0x0b3c#32 from rfl,
    show (30 : Int64).toBitVec.toNat = 30 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    bv32_sub_one_eq_ofNat (n := rem) (by omega) (by omega)] at heF
  have heBge := coreExec_branch_tgt c0Img 0 0x0b3c 3 .x6 .x0 (-76) 4 0x0af0#32 0x0b40#32 sgFgBge_chk
    rfl rfl hldSt (c := ⟨0x0b3c#32, ⟨ra, sp, h0 + h1, h1, cNext, BitVec.ofNat 32 (rem - 1),
      si.ushiftRight 30, u, v, dst + 4#32, fPtr + 4#32, gPtr + 4#32, outW, k2, si⟩,
      x26, x27, false, none⟩) rfl rfl rfl
  simp only [getSReg, BioRegs.get, branchTaken3_ofNat (n := rem - 1) (by omega),
    ↓reduceIte] at heBge
  have ⟨hcNext, hEq⟩ := sg_mac_u_arith u v fi gi c huv hc
  have hsp := bv32_splice30_toNat si prev hprev
  refine ⟨si, cNext, outW, h0 + h1, h1, k2,
    coreExec_castEvs (heH.trans (heBeq.trans (heU.trans (heA1.trans (heA2.trans (heBlt.trans
      (heSt.trans (heF.trans heBge)))))))) ?_, hldSt, hcNext, hsp, hEq⟩
  simp only [sgFgIterMidEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]

private theorem sg_fg_iterTop_n_exec {im : Imem} {ra sp x3 x4 c prev u v dst fPtr gPtr x13 x14 x15
    x26 x27 : BitVec 32} (hload : c0Img.Loaded im) (hprev : prev.toNat < 4)
    (hdLo : 0x0F30 ≤ dst.toNat) (hdHi : dst.toNat + 8 ≤ 0x1000) (hdAl : dst.toNat % 4 = 0)
    (hfHi : fPtr.toNat < 0x1000) (hfAl : fPtr.toNat % 4 = 0)
    (hgHi : gPtr.toNat < 0x1000) (hgAl : gPtr.toNat % 4 = 0)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let fn := im.readWord (fPtr.extractLsb' 2 10)
    let gn := im.readWord (gPtr.extractLsb' 2 10)
    ∃ sn cTop outLo outHi x3' x4' x14' : BitVec 32,
      let im' := (im.writeWord (dst.extractLsb' 2 10) outLo).writeWord
        ((dst + 4#32).extractLsb' 2 10) outHi
      CoreExec c0Img 0 sgFgIterTopEvs
        ⟨0x0af0#32, ⟨ra, sp, x3, x4, c, 0#32, prev, u, v, dst, fPtr, gPtr, x13, x14, x15⟩,
          x26, x27, false, none⟩ im
        ⟨ra &&& ~~~1#32, ⟨ra, sp, x3', x4', cTop <<< 2, 0xffffffff#32, sn.ushiftRight 30, u, v,
          dst + 4#32, fPtr + 4#32, gPtr + 4#32, outLo, x14', outHi⟩, x26, x27, false, none⟩ im' ∧
      c0Img.Loaded im' ∧
      outHi = sn.ushiftRight 30 ||| (cTop <<< 2) ∧
      outLo.toNat + 2 ^ 32 * (sn.ushiftRight 30).toNat = 4 * sn.toNat + prev.toNat ∧
      (sn.toNat : Int) + 2 ^ 32 * cTop.toInt = u.toInt * fn.toInt + v.toInt * gn.toInt + c.toInt :=
        by
  have hf0 : isLocalWordAddr (fPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hfHi, hfAl⟩
  have hg0 : isLocalWordAddr (gPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hgHi, hgAl⟩
  have hd0 : c0Img.isStackAddr (dst + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨by dsimp [c0Img]; omega, by omega, hdAl⟩
  have hd4 : c0Img.isStackAddr (dst + 4#32 + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have h4 : (dst + 4#32).toNat = dst.toNat + 4 := addr_add_toNat (by omega)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [c0Img]
      rw [h4]
      omega
    · rw [h4]
      omega
    · rw [h4]
      omega
  obtain ⟨heH, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0af0 3 sgFgHeadOps sgFgHead_chk
    (c := ⟨0x0af0#32, ⟨ra, sp, x3, x4, c, 0#32, prev, u, v, dst, fPtr, gPtr, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgHeadOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨hf0, hg0, trivial, trivial⟩)
  dsimp only [sgFgHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heH
  simp only [show (0x0af0#32 : BitVec 32) + 2#32 + 2#32 + 4#32 = 0x0af8#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero] at heH
  let fn := im.readWord (fPtr.extractLsb' 2 10)
  let gn := im.readWord (gPtr.extractLsb' 2 10)
  have heBeq := coreExec_branch_tgt c0Img 0 0x0af8 0 .x6 .x0 82 4 0x0b4a#32 0x0afc#32 sgFgBeq_chk
    rfl rfl hload (c := ⟨0x0af8#32, ⟨ra, sp, x3, x4, c, 0#32, prev, u, v, dst, fPtr, gPtr,
      fn, gn, u * fn⟩, x26, x27, false, none⟩) rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get, beq_self_eq_true, ↓reduceIte] at heBeq
  obtain ⟨heS, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b4a 3 sgFgSOps sgFgS_chk
    (c := ⟨0x0b4a#32, ⟨ra, sp, x3, x4, c, 0#32, prev, u, v, dst, fPtr, gPtr, fn, gn, u * fn⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgSOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heS
  simp only [show (0x0b4a#32 : BitVec 32) + 4#32 + 4#32 + 4#32 = 0x0b56#32 from rfl] at heS
  let h0 := Kraken.RISCV.rvMulh u fn
  let h1 := Kraken.RISCV.rvMulh v gn
  have heJal := coreExec_jal_tgt c0Img 0 0x0b56 .x0 (-78) 2 0x0b58#32 0x0b08#32 sgFgSJal_chk
    rfl rfl hload (c := ⟨0x0b56#32, ⟨ra, sp, h0, h1, c, 0#32, prev, u, v, dst, fPtr, gPtr,
      v * gn, gn, u * fn⟩, x26, x27, false, none⟩) rfl rfl rfl
  dsimp only [setSReg] at heJal
  obtain ⟨heA1, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b08 6 sgFgAcc1Ops sgFgAcc1_chk
    (c := ⟨0x0b08#32, ⟨ra, sp, h0, h1, c, 0#32, prev, u, v, dst, fPtr, gPtr, v * gn, gn, u * fn⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgAcc1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heA1
  simp only [show (0x0b08#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 = 0x0b18#32
    from rfl, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl] at heA1
  let s1 := u * fn + v * gn
  let k1 : BitVec 32 := if s1.ult (v * gn) then 1#32 else 0#32
  let sn := s1 + c
  let k2 : BitVec 32 := if sn.ult c then 1#32 else 0#32
  obtain ⟨heA2, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b18 5 sgFgAcc2Ops sgFgAcc2_chk
    (c := ⟨0x0b18#32, ⟨ra, sp, h0, h1, c, 0#32, prev, u, v, dst, fPtr + 4#32, gPtr + 4#32,
      k1, k2, sn⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgAcc2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heA2
  simp only [show (0x0b18#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0b24#32 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl] at heA2
  let cTop := c.sshiftRight 31 + (h0 + h1) + k1 + k2
  have heBlt := coreExec_branch_tgt c0Img 0 0x0b24 2 .x7 .x0 16 4 0x0b34#32 0x0b28#32 sgFgBlt_chk
    rfl rfl hload (c := ⟨0x0b24#32, ⟨ra, sp, h0 + h1, h1, cTop, 0#32, prev, u, v, dst,
      fPtr + 4#32, gPtr + 4#32, k1, k2, sn⟩, x26, x27, false, none⟩) rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get, bv32_lt4_not_slt0 hprev, Bool.false_eq_true,
    ↓reduceIte] at heBlt
  obtain ⟨heSt, hldSt, _, _⟩ := c0_coreExec_of_sl_eq 0x0b28 4 sgFgStoreOps sgFgStore_chk
    (c := ⟨0x0b28#32, ⟨ra, sp, h0 + h1, h1, cTop, 0#32, prev, u, v, dst, fPtr + 4#32, gPtr + 4#32,
      k1, k2, sn⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [sgFgStoreOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, hd0, trivial, trivial⟩)
  dsimp only [sgFgStoreOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heSt hldSt
  simp only [show (0x0b28#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 = 0x0b34#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl, BitVec.add_zero] at heSt hldSt
  let outLo := (sn <<< 2) ||| prev
  let im1 := im.writeWord (dst.extractLsb' 2 10) outLo
  obtain ⟨heF, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b34 2 sgFgFootOps sgFgFoot_chk
    (c := ⟨0x0b34#32, ⟨ra, sp, h0 + h1, h1, cTop, 0#32, prev, u, v, dst + 4#32, fPtr + 4#32,
      gPtr + 4#32, outLo, k2, sn⟩, x26, x27, false, none⟩)
    (im := im1) (inVals := []) hldSt rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgFootOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heF
  simp only [show (0x0b34#32 : BitVec 32) + 4#32 + 4#32 = 0x0b3c#32 from rfl,
    show (30 : Int64).toBitVec.toNat = 30 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.zero_add] at heF
  have heBge := coreExec_branch_tgt c0Img 0 0x0b3c 3 .x6 .x0 (-76) 4 0x0af0#32 0x0b40#32 sgFgBge_chk
    rfl rfl hldSt (c := ⟨0x0b3c#32, ⟨ra, sp, h0 + h1, h1, cTop, 0xffffffff#32, sn.ushiftRight 30, u,
      v, dst + 4#32, fPtr + 4#32, gPtr + 4#32, outLo, k2, sn⟩, x26, x27, false, none⟩) rfl rfl rfl
  simp only [getSReg, BioRegs.get, show branchTaken 3 0xffffffff#32 0#32 = false from rfl,
    Bool.false_eq_true, ↓reduceIte] at heBge
  obtain ⟨heE, hldE, _, _⟩ := c0_coreExec_of_sl_eq 0x0b40 3 sgFgEpiOps sgFgEpi_chk
    (c := ⟨0x0b40#32, ⟨ra, sp, h0 + h1, h1, cTop, 0xffffffff#32, sn.ushiftRight 30, u, v, dst +
      4#32,
      fPtr + 4#32, gPtr + 4#32, outLo, k2, sn⟩, x26, x27, false, none⟩)
    (im := im1) (inVals := []) hldSt rfl rfl rfl
    (by dsimp only [sgFgEpiOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, hd4, trivial⟩)
  dsimp only [sgFgEpiOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heE hldE
  simp only [show (0x0b40#32 : BitVec 32) + 2#32 + 4#32 + 2#32 = 0x0b48#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl, BitVec.add_zero] at heE hldE
  let outHi := sn.ushiftRight 30 ||| (cTop <<< 2)
  have heRet := coreExec_ret_at c0Img 0 0x0b48 sgFgRet_chk hldE (c := ⟨0x0b48#32,
    ⟨ra, sp, h0 + h1, h1, cTop <<< 2, 0xffffffff#32, sn.ushiftRight 30, u, v, dst + 4#32,
      fPtr + 4#32, gPtr + 4#32, outLo, k2, outHi⟩, x26, x27, false, none⟩) rfl rfl rfl
  have hmac := sg_mac_s_arith u v fn gn c huv hc
  have hsp := bv32_splice30_toNat sn prev hprev
  refine ⟨sn, cTop, outLo, outHi, h0 + h1, h1, k2,
    coreExec_castEvs (heH.trans (heBeq.trans (heS.trans (heJal.trans (heA1.trans (heA2.trans
      (heBlt.trans (heSt.trans (heF.trans (heBge.trans (heE.trans heRet))))))))))) ?_,
    hldE, rfl, hsp, hmac.2⟩
  simp only [sgFgIterTopEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]

/-! ## 4. Inductive Tail Loop & General `(n + 1)`-Limb `c0_sg_update_fg_n_spec` -/

private theorem sg_fg_tail_exec {ra sp u v x26 x27 : BitVec 32}
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    ∀ (m : Nat) (_hm8 : m ≤ 8) (im : Imem) (dst fPtr gPtr c prev x3 x4 x13 x14 x15 : BitVec 32)
      (_hload : c0Img.Loaded im) (_hprev : prev.toNat < 4) (_hc : c.toInt.natAbs ≤ 2 ^ 30)
      (_hdLo : 0x0F30 ≤ dst.toNat) (_hdHi : dst.toNat + 4 * (m + 2) ≤ 0x1000)
      (_hdAl : dst.toNat % 4 = 0)
      (_hfHi : fPtr.toNat + 4 * (m + 1) ≤ 0x1000) (_hfAl : fPtr.toNat % 4 = 0)
      (_hgHi : gPtr.toNat + 4 * (m + 1) ≤ 0x1000) (_hgAl : gPtr.toNat % 4 = 0)
      (_hDF : dst + 4#32 = fPtr ∨ dst.toNat + 4 * (m + 2) ≤ fPtr.toNat ∨
        fPtr.toNat + 4 * (m + 1) ≤ dst.toNat)
      (_hDG : dst + 4#32 = gPtr ∨ dst.toNat + 4 * (m + 2) ≤ gPtr.toNat ∨
        gPtr.toNat + 4 * (m + 1) ≤ dst.toNat),
    ∃ (c' : BioCoreState) (im' : Imem) (cTop qTop : BitVec 32),
      CoreExec c0Img 0 (sgFgMidRepEvs m ++ sgFgIterTopEvs)
        ⟨0x0af0#32, ⟨ra, sp, x3, x4, c, BitVec.ofNat 32 m, prev, u, v, dst, fPtr, gPtr,
          x13, x14, x15⟩, x26, x27, false, none⟩ im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧ c'.regs.X1 = ra ∧ c'.regs.X2 = sp ∧
      c'.regs.X8 = u ∧ c'.regs.X9 = v ∧ c'.gpioMask = x26 ∧ c'.eventMask = x27 ∧
      imemAgreeOutside im im' (dst.toNat / 4) (dst.toNat / 4 + (m + 2)) ∧
      qTop.toNat < 4 ∧
      c'.regs.X15 = qTop ||| (cTop <<< 2) ∧
      im'.readWord ((dst + BitVec.ofNat 32 (4 * (m + 1))).extractLsb' 2 10) = c'.regs.X15 ∧
      (limbs32Val (readWords im' dst (m + 1)) : Int) +
        2 ^ (32 * (m + 1)) * (4 * cTop.toInt + (qTop.toNat : Int)) =
        4 * (u.toInt * limbsSigned (readWords im fPtr (m + 1)) +
          v.toInt * limbsSigned (readWords im gPtr (m + 1)) + c.toInt) + (prev.toNat : Int) := by
  intro m
  induction m with
  | zero =>
    intro _ im dst fPtr gPtr c prev x3 x4 x13 x14 x15 hload hprev hc hdLo hdHi hdAl hfHi hfAl
      hgHi hgAl _ _
    obtain ⟨sn, cTop, outLo, outHi, x3', x4', x14', heTop, hld', hHiEq, hSp, hMac⟩ :=
      sg_fg_iterTop_n_exec (ra := ra) (sp := sp) (x3 := x3) (x4 := x4) (c := c) (prev := prev)
        (u := u) (v := v) (dst := dst) (fPtr := fPtr) (gPtr := gPtr) (x13 := x13) (x14 := x14)
        (x15 := x15) (x26 := x26) (x27 := x27) hload hprev hdLo (by omega) hdAl (by omega) hfAl
        (by omega) hgAl huv hc
    let im' := (im.writeWord (dst.extractLsb' 2 10) outLo).writeWord
      ((dst + 4#32).extractLsb' 2 10) outHi
    have h4 : (dst + 4#32).toNat = dst.toNat + 4 := addr_add_toNat (by omega)
    have hNe4 : (dst.extractLsb' 2 10) ≠ ((dst + 4#32).extractLsb' 2 10) := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by rw [h4]; omega), h4] at h1
      omega
    have hAg : imemAgreeOutside im im' (dst.toNat / 4) (dst.toNat / 4 + 2) := by
      intro idx hOut
      dsimp only [im']
      rw [WordMem.readWord_writeWord_ne _ (by
        intro heq; have h1 := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by rw [h4]; omega), h4] at h1; omega)]
      apply WordMem.readWord_writeWord_ne
      intro heq; have h1 := congrArg BitVec.toNat heq
      rw [addr_wordIdx_toNat (by omega)] at h1; omega
    have hRw0 : readWords im' dst 1 = [outLo] := by
      rw [readWords]
      dsimp only [im']
      rw [WordMem.readWord_writeWord_ne _ hNe4.symm, WordMem.readWord_writeWord_same]
      rfl
    have hRwTop : im'.readWord ((dst + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10) = outHi := by
      simpa only [im', show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl] using
        WordMem.readWord_writeWord_same (im.writeWord (dst.extractLsb' 2 10) outLo) _ outHi
    have hqLt : (sn.ushiftRight 30).toNat < 4 := by
      rw [bv32_srli30_toNat]; have := sn.isLt; omega
    refine ⟨_, im', cTop, sn.ushiftRight 30, heTop, hld', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, hAg, hqLt, hHiEq, hRwTop, ?_⟩
    rw [hRw0]
    simp only [readWords, limbs32Val, limbsSigned, Nat.mul_zero, Nat.add_zero]
    omega
  | succ k ih =>
    intro hm8 im dst fPtr gPtr c prev x3 x4 x13 x14 x15 hload hprev hc hdLo hdHi hdAl hfHi hfAl
      hgHi hgAl hDF hDG
    obtain ⟨si, cNext, outW, x3a, x4a, x14a, heMid, hld1, hcNext, hSp, hMac⟩ :=
      sg_fg_iterMid_n_exec (ra := ra) (sp := sp) (x3 := x3) (x4 := x4) (c := c) (prev := prev)
        (u := u) (v := v) (dst := dst) (fPtr := fPtr) (gPtr := gPtr) (x13 := x13) (x14 := x14)
        (x15 := x15) (x26 := x26) (x27 := x27) (Nat.succ_pos k) (by omega) hload hprev
        hdLo (by omega) hdAl (by omega) hfAl (by omega) hgAl huv hc
    let im1 := im.writeWord (dst.extractLsb' 2 10) outW
    have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := addr_add_toNat (by omega)
    have hf4 : (fPtr + 4#32).toNat = fPtr.toNat + 4 := addr_add_toNat (by omega)
    have hg4 : (gPtr + 4#32).toNat = gPtr.toNat + 4 := addr_add_toNat (by omega)
    have hDF' : dst + 4#32 + 4#32 = fPtr + 4#32 ∨
        (dst + 4#32).toNat + 4 * (k + 2) ≤ (fPtr + 4#32).toNat ∨
        (fPtr + 4#32).toNat + 4 * (k + 1) ≤ (dst + 4#32).toNat := by
      rcases hDF with hE | hL | hR
      · exact Or.inl (congrArg (· + 4#32) hE)
      · exact Or.inr (Or.inl (by rw [hd4, hf4]; omega))
      · exact Or.inr (Or.inr (by rw [hd4, hf4]; omega))
    have hDG' : dst + 4#32 + 4#32 = gPtr + 4#32 ∨
        (dst + 4#32).toNat + 4 * (k + 2) ≤ (gPtr + 4#32).toNat ∨
        (gPtr + 4#32).toNat + 4 * (k + 1) ≤ (dst + 4#32).toNat := by
      rcases hDG with hE | hL | hR
      · exact Or.inl (congrArg (· + 4#32) hE)
      · exact Or.inr (Or.inl (by rw [hd4, hg4]; omega))
      · exact Or.inr (Or.inr (by rw [hd4, hg4]; omega))
    have hqLt : (si.ushiftRight 30).toNat < 4 := by
      rw [bv32_srli30_toNat]; have := si.isLt; omega
    obtain ⟨c', im', cTop, qTop, heRest, hld', hnt', hnp', hpc', hra', hsp', hu', hv', hgm', hem',
      hAgRest, hqTop, hX15, hTopRd, hValRest⟩ :=
      ih (by omega) im1 (dst + 4#32) (fPtr + 4#32) (gPtr + 4#32) cNext (si.ushiftRight 30)
        x3a x4a outW x14a si hld1 hqLt hcNext (by rw [hd4]; omega) (by rw [hd4]; omega)
        (by rw [hd4]; omega) (by rw [hf4]; omega) (by rw [hf4]; omega) (by rw [hg4]; omega)
        (by rw [hg4]; omega) hDF' hDG'
    have hAg : imemAgreeOutside im im' (dst.toNat / 4) (dst.toNat / 4 + (k + 1 + 2)) := by
      intro idx hOut
      rw [hAgRest idx (by rw [hd4]; omega)]
      dsimp only [im1]
      apply WordMem.readWord_writeWord_ne
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [addr_wordIdx_toNat (by omega)] at h1
      omega
    have hRwF : readWords im1 (fPtr + 4#32) (k + 1) = readWords im (fPtr + 4#32) (k + 1) := by
      apply readWords_eq_of_agreeOutside (im₀ := im) (im₁ := im1) (lo := dst.toNat / 4)
        (hi := dst.toNat / 4 + 1)
      · intro idx hOut
        dsimp only [im1]
        apply WordMem.readWord_writeWord_ne
        intro heq
        have h1 := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by omega)] at h1
        omega
      · rw [hf4]; omega
      · rw [hf4]; omega
      · rcases hDF with hE | hL | hR
        · have hFN : fPtr.toNat = dst.toNat + 4 := by rw [← hE, hd4]
          exact Or.inr (by rw [hf4, hFN]; omega)
        · exact Or.inr (by rw [hf4]; omega)
        · exact Or.inl (by rw [hf4]; omega)
    have hRwG : readWords im1 (gPtr + 4#32) (k + 1) = readWords im (gPtr + 4#32) (k + 1) := by
      apply readWords_eq_of_agreeOutside (im₀ := im) (im₁ := im1) (lo := dst.toNat / 4)
        (hi := dst.toNat / 4 + 1)
      · intro idx hOut
        dsimp only [im1]
        apply WordMem.readWord_writeWord_ne
        intro heq
        have h1 := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by omega)] at h1
        omega
      · rw [hg4]; omega
      · rw [hg4]; omega
      · rcases hDG with hE | hL | hR
        · have hGN : gPtr.toNat = dst.toNat + 4 := by rw [← hE, hd4]
          exact Or.inr (by rw [hg4, hGN]; omega)
        · exact Or.inr (by rw [hg4]; omega)
        · exact Or.inl (by rw [hg4]; omega)
    rw [hRwF, hRwG] at hValRest
    have hHeadDst : im'.readWord (dst.extractLsb' 2 10) = outW := by
      rw [hAgRest (dst.extractLsb' 2 10)
        (Or.inl (by rw [addr_wordIdx_toNat (by omega), hd4]; omega))]
      exact WordMem.readWord_writeWord_same im _ outW
    have hTopPtr : dst + 4#32 + BitVec.ofNat 32 (4 * (k + 1)) =
        dst + BitVec.ofNat 32 (4 * (k + 1 + 1)) := by
      rw [bv32_add_assoc_const]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hTopPtr] at hTopRd
    refine ⟨c', im', cTop, qTop, coreExec_castEvs (heMid.trans heRest) ?_, hld', hnt', hnp',
      hpc', hra', hsp', hu', hv', hgm', hem', hAg, hqTop, hX15, hTopRd, ?_⟩
    · simp only [sgFgMidRepEvs, List.append_assoc]
    · have hRwDst : readWords im' dst (k + 1 + 1) = outW :: readWords im' (dst + 4#32) (k + 1) := by
        rw [readWords, hHeadDst]
      have hRwF2 : readWords im fPtr (k + 1 + 1) =
          im.readWord (fPtr.extractLsb' 2 10) :: readWords im (fPtr + 4#32) (k + 1) := rfl
      have hRwG2 : readWords im gPtr (k + 1 + 1) =
          im.readWord (gPtr.extractLsb' 2 10) :: readWords im (gPtr + 4#32) (k + 1) := rfl
      rw [hRwDst, limbs32Val, hRwF2, hRwG2]
      have hNeF : readWords im (fPtr + 4#32) (k + 1) ≠ [] := by
        intro h; have := readWords_length im (fPtr + 4#32) (k + 1); rw [h] at this; cases this
      have hNeG : readWords im (gPtr + 4#32) (k + 1) ≠ [] := by
        intro h; have := readWords_length im (gPtr + 4#32) (k + 1); rw [h] at this; cases this
      rw [limbsSigned_cons_ne_nil _ hNeF, limbsSigned_cons_ne_nil _ hNeG]
      have hPow : (2 : Int) ^ (32 * (k + 1 + 1)) = 2 ^ 32 * (2 : Int) ^ (32 * (k + 1)) := by
        rw [← Int.pow_add]; congr 1; omega
      rw [hPow, Int.mul_assoc (2 ^ 32 : Int)]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl]
      have hM : 2 ^ 32 * (limbs32Val (readWords im' (dst + 4#32) (k + 1)) : Int) +
          2 ^ 32 * ((2 : Int) ^ (32 * (k + 1)) * (4 * cTop.toInt + (qTop.toNat : Int))) =
          2 ^ 32 * (4 * (u.toInt * limbsSigned (readWords im (fPtr + 4#32) (k + 1)) +
            v.toInt * limbsSigned (readWords im (gPtr + 4#32) (k + 1)) + cNext.toInt) +
            ((si.ushiftRight 30).toNat : Int)) := by
        rw [← Int.mul_add, hValRest]
      have hComb : u.toInt * ((im.readWord (fPtr.extractLsb' 2 10)).toNat +
            2 ^ 32 * limbsSigned (readWords im (fPtr + 4#32) (k + 1))) +
          v.toInt * ((im.readWord (gPtr.extractLsb' 2 10)).toNat +
            2 ^ 32 * limbsSigned (readWords im (gPtr + 4#32) (k + 1))) + c.toInt =
          (u.toInt * (im.readWord (fPtr.extractLsb' 2 10)).toNat +
            v.toInt * (im.readWord (gPtr.extractLsb' 2 10)).toNat + c.toInt) +
          2 ^ 32 * (u.toInt * limbsSigned (readWords im (fPtr + 4#32) (k + 1)) +
            v.toInt * limbsSigned (readWords im (gPtr + 4#32) (k + 1))) := by grind
      rw [hComb, ← hMac]
      have hSpI : (outW.toNat : Int) + 2 ^ 32 * ((si.ushiftRight 30).toNat : Int) =
          4 * (si.toNat : Int) + (prev.toNat : Int) := by exact_mod_cast hSp
      omega

private theorem limbsSigned_snoc (ws : List (BitVec 32)) (w : BitVec 32) :
    limbsSigned (ws ++ [w]) = (limbs32Val ws : Int) + 2 ^ (32 * ws.length) * w.toInt := by
  induction ws with
  | nil => simp [limbsSigned, limbs32Val]
  | cons a rest ih =>
    have hNe : rest ++ [w] ≠ [] := by intro h; simp at h
    rw [List.cons_append, limbsSigned_cons_ne_nil a hNe, ih, limbs32Val, List.length_cons]
    have hPow : (2 : Int) ^ (32 * (rest.length + 1)) = 2 ^ 32 * (2 : Int) ^ (32 * rest.length) := by
      rw [← Int.pow_add]; congr 1; omega
    rw [hPow]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl]
    grind

public section

/-- **General `(n + 1)`-Limb Core 0 `sg_update_fg` (`0x0aec`):**
Works for ANY `1 ≤ n ≤ 8` (used with `n ∈ {8, 7, 6, 5, 4, 3, 2}`), supporting both disjoint and
in-place `dst = fPtr` / `dst = gPtr`, returning the exact signed `(n + 1)`-limb result
`(u * f + v * g).fdiv (2 ^ 30)` AND the top sign word in `c'.regs.X15` (`a5`). -/
theorem c0_sg_update_fg_n_spec {c : BioCoreState} {im : Imem} {dst fPtr gPtr u v : BitVec 32}
    {n : Nat} (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0aec#32) (hx6 : c.regs.X6 = BitVec.ofNat 32 n)
    (hu : c.regs.X8 = u) (hv : c.regs.X9 = v)
    (hd : c.regs.X10 = dst) (hf : c.regs.X11 = fPtr) (hg : c.regs.X12 = gPtr)
    (hdLo : 0x0F30 ≤ dst.toNat) (hdHi : dst.toNat + 4 * (n + 1) ≤ 0x1000) (hdAl : dst.toNat % 4 = 0)
    (hfHi : fPtr.toNat + 4 * (n + 1) ≤ 0x1000) (hfAl : fPtr.toNat % 4 = 0)
    (hgHi : gPtr.toNat + 4 * (n + 1) ≤ 0x1000) (hgAl : gPtr.toNat % 4 = 0)
    (hDF : dst = fPtr ∨ dst.toNat + 4 * (n + 1) ≤ fPtr.toNat ∨ fPtr.toNat + 4 * (n + 1) ≤ dst.toNat)
    (hDG : dst = gPtr ∨ dst.toNat + 4 * (n + 1) ≤ gPtr.toNat ∨ gPtr.toNat + 4 * (n + 1) ≤ dst.toNat)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hres : -(2 ^ (32 * n + 31) : Int) ≤
        (u.toInt * limbsSigned (readWords im fPtr (n + 1)) +
          v.toInt * limbsSigned (readWords im gPtr (n + 1))).fdiv (2 ^ 30) ∧
      (u.toInt * limbsSigned (readWords im fPtr (n + 1)) +
        v.toInt * limbsSigned (readWords im gPtr (n + 1))).fdiv (2 ^ 30) <
        (2 ^ (32 * n + 31) : Int)) :
    ∃ c' im',
      CoreExec c0Img 0 (c0SgUpdateFgNEvs n) c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.regs.X8 = u ∧ c'.regs.X9 = v ∧ c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside im im' (dst.toNat / 4) (dst.toNat / 4 + (n + 1)) ∧
      c'.regs.X15 = im'.readWord ((dst + BitVec.ofNat 32 (4 * n)).extractLsb' 2 10) ∧
      limbsSigned (readWords im' dst (n + 1)) =
        (u.toInt * limbsSigned (readWords im fPtr (n + 1)) +
         v.toInt * limbsSigned (readWords im gPtr (n + 1))).fdiv (2 ^ 30) := by
  rcases c with ⟨cpc, ⟨ra, sp, x3, x4, x5, cx6, x7, cx8, cx9, cx10, cx11, cx12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hx6 hu hv hd hf hg ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hx6 with rfl
  rcases hu.symm with rfl; rcases hv.symm with rfl; rcases hd.symm with rfl
  rcases hf.symm with rfl; rcases hg.symm with rfl
  obtain ⟨heP, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0aec 2 sgFgProOps sgFgPro_chk
    (c := ⟨0x0aec#32, ⟨ra, sp, x3, x4, x5, BitVec.ofNat 32 n, x7, u, v, dst, fPtr, gPtr,
      x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [sgFgProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP
  simp only [show (0x0aec#32 : BitVec 32) + 2#32 + 2#32 = 0x0af0#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.zero_add] at heP
  obtain ⟨s0, c1, x3a, x4a, x13a, x14a, he0, hc1, hM0⟩ :=
    sg_fg_iter0_n_exec (ra := ra) (sp := sp) (x3 := x3) (x4 := x4) (u := u) (v := v) (dst := dst)
      (fPtr := fPtr) (gPtr := gPtr) (x13 := x13) (x14 := x14) (x15 := x15) (x26 := x26)
      (x27 := x27) hn1 hn8 hload (by omega) hfAl (by omega) hgAl huv
  have hf4 : (fPtr + 4#32).toNat = fPtr.toNat + 4 := addr_add_toNat (by omega)
  have hg4 : (gPtr + 4#32).toNat = gPtr.toNat + 4 := addr_add_toNat (by omega)
  have hq0Lt : (s0.ushiftRight 30).toNat < 4 := by
    rw [bv32_srli30_toNat]; have := s0.isLt; omega
  have hDF' : dst + 4#32 = fPtr + 4#32 ∨ dst.toNat + 4 * (n - 1 + 2) ≤ (fPtr + 4#32).toNat ∨
      (fPtr + 4#32).toNat + 4 * (n - 1 + 1) ≤ dst.toNat := by
    rcases hDF with rfl | hL | hR
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by rw [hf4]; omega))
    · exact Or.inr (Or.inr (by rw [hf4]; omega))
  have hDG' : dst + 4#32 = gPtr + 4#32 ∨ dst.toNat + 4 * (n - 1 + 2) ≤ (gPtr + 4#32).toNat ∨
      (gPtr + 4#32).toNat + 4 * (n - 1 + 1) ≤ dst.toNat := by
    rcases hDG with rfl | hL | hR
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by rw [hg4]; omega))
    · exact Or.inr (Or.inr (by rw [hg4]; omega))
  obtain ⟨c', im', cTop, qTop, heTail, hld', hnt', hnp', hpc', hra', hsp', hu', hv', hgm', hem',
    hAg, hqTop, hX15, hTopRd, hValTail⟩ :=
    sg_fg_tail_exec huv (n - 1) (by omega) im dst (fPtr + 4#32) (gPtr + 4#32) c1 (s0.ushiftRight 30)
      x3a x4a x13a x14a s0 hload hq0Lt hc1 hdLo (by omega) hdAl (by rw [hf4]; omega)
      (by rw [hf4]; omega) (by rw [hg4]; omega) (by rw [hg4]; omega) hDF' hDG'
  have hnEq1 : n - 1 + 1 = n := by omega
  have hnEq2 : n - 1 + 2 = n + 1 := by omega
  rw [hnEq1] at hTopRd hValTail
  rw [hnEq2] at hAg
  -- Combine iter 0 and tail to get exact 2^30 * Q + r0 = u * F + v * G
  let F := limbsSigned (readWords im fPtr (n + 1))
  let G := limbsSigned (readWords im gPtr (n + 1))
  let Q : Int := (limbs32Val (readWords im' dst n) : Int) +
    2 ^ (32 * n) * (4 * cTop.toInt + (qTop.toNat : Int))
  have hFDecomp : F = ((im.readWord (fPtr.extractLsb' 2 10)).toNat : Int) +
      2 ^ 32 * limbsSigned (readWords im (fPtr + 4#32) n) := by
    dsimp only [F]
    rw [readWords]
    have hNe : readWords im (fPtr + 4#32) n ≠ [] := by
      intro h; have := readWords_length im (fPtr + 4#32) n; rw [h, List.length_nil] at this; omega
    exact limbsSigned_cons_ne_nil _ hNe
  have hGDecomp : G = ((im.readWord (gPtr.extractLsb' 2 10)).toNat : Int) +
      2 ^ 32 * limbsSigned (readWords im (gPtr + 4#32) n) := by
    dsimp only [G]
    rw [readWords]
    have hNe : readWords im (gPtr + 4#32) n ≠ [] := by
      intro h; have := readWords_length im (gPtr + 4#32) n; rw [h, List.length_nil] at this; omega
    exact limbsSigned_cons_ne_nil _ hNe
  have hFull : u.toInt * F + v.toInt * G = (s0.toNat % 2 ^ 30 : Nat) + 2 ^ 30 * Q := by
    have hs0Split : (s0.toNat : Int) = (s0.toNat % 2 ^ 30 : Nat) +
        2 ^ 30 * ((s0.ushiftRight 30).toNat : Int) := by
      rw [bv32_srli30_toNat]; omega
    have hScale := congrArg (2 ^ 30 * ·) hValTail
    have hComb : u.toInt * F + v.toInt * G =
        (u.toInt * ((im.readWord (fPtr.extractLsb' 2 10)).toNat : Int) +
         v.toInt * ((im.readWord (gPtr.extractLsb' 2 10)).toNat : Int)) +
        2 ^ 32 * (u.toInt * limbsSigned (readWords im (fPtr + 4#32) n) +
          v.toInt * limbsSigned (readWords im (gPtr + 4#32) n)) := by
      rw [hFDecomp, hGDecomp]; grind
    rw [hComb, ← hM0, hs0Split]
    dsimp only [Q]
    omega
  have hQEq : Q = (u.toInt * F + v.toInt * G).fdiv (2 ^ 30) := by
    rw [hFull, Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : Int) ≤ 2 ^ 30),
      Int.add_mul_ediv_left _ _ (by decide : (2 ^ 30 : Int) ≠ 0),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
        (by exact_mod_cast Nat.mod_lt s0.toNat (by decide : 0 < 2 ^ 30)),
      Int.zero_add]
  have hLoBnd : limbs32Val (readWords im' dst n) < 2 ^ (32 * n) := by
    simpa [readWords_length] using limbs32Val_lt_pow (readWords im' dst n)
  have hLoBndI : (limbs32Val (readWords im' dst n) : Int) < 2 ^ (32 * n) := by exact_mod_cast hLoBnd
  have hPowSplit : (2 : Int) ^ (32 * n + 31) = 2 ^ (32 * n) * 2 ^ 31 := Int.pow_add _ _ _
  have hTopFit : -(2 ^ 31 : Int) ≤ 4 * cTop.toInt + (qTop.toNat : Int) ∧
      4 * cTop.toInt + (qTop.toNat : Int) < 2 ^ 31 := by
    have hQLo : -(2 ^ (32 * n) * (2 ^ 31 : Int)) ≤ Q := by rw [hQEq, ← hPowSplit]; exact hres.1
    have hQHi : Q < 2 ^ (32 * n) * (2 ^ 31 : Int) := by rw [hQEq, ← hPowSplit]; exact hres.2
    have hPos : (0 : Int) < 2 ^ (32 * n) := Int.pow_pos (by decide)
    dsimp only [Q] at hQLo hQHi
    constructor
    · by_cases h : -(2 ^ 31 : Int) ≤ 4 * cTop.toInt + (qTop.toNat : Int)
      · exact h
      · exfalso
        have h1 : 2 ^ (32 * n) * (4 * cTop.toInt + (qTop.toNat : Int)) ≤
            2 ^ (32 * n) * (-(2 ^ 31 : Int) - 1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h2 : 2 ^ (32 * n) * (-(2 ^ 31 : Int) - 1) =
            -(2 ^ (32 * n) * (2 ^ 31 : Int)) - 2 ^ (32 * n) := by grind
        omega
    · by_cases h : 4 * cTop.toInt + (qTop.toNat : Int) < 2 ^ 31
      · exact h
      · exfalso
        have h1 : 2 ^ (32 * n) * (2 ^ 31 : Int) ≤
            2 ^ (32 * n) * (4 * cTop.toInt + (qTop.toNat : Int)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
  have hTopInt : c'.regs.X15.toInt = 4 * cTop.toInt + (qTop.toNat : Int) := by
    rw [hX15]
    exact bv32_top_or_shl2_toInt cTop qTop hqTop hTopFit.1 hTopFit.2
  have hRwFull : readWords im' dst (n + 1) = readWords im' dst n ++ [c'.regs.X15] := by
    rw [readWords_append im' dst n 1 (by omega), readWords, hTopRd]
    rfl
  have hSigned : limbsSigned (readWords im' dst (n + 1)) =
      (u.toInt * F + v.toInt * G).fdiv (2 ^ 30) := by
    rw [hRwFull, limbsSigned_snoc, readWords_length, hTopInt, ← hQEq]
  refine ⟨c', im', coreExec_castEvs ((heP.trans he0).trans heTail) ?_, hld', hnt', hnp', hpc',
    hra', hsp', hu', hv', hgm', hem', hAg, hTopRd.symm, hSigned⟩
  simp only [c0SgUpdateFgNEvs, c0LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
