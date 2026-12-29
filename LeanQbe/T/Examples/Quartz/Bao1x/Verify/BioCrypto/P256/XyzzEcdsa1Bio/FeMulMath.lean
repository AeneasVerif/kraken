/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FieldBasic

/-!
# Straight-Line Block PC Helper & 4×1 Limb MAC Math (`P256.XyzzEcdsa1Bio.FeMulMath`)

Pure algebraic and execution helpers shared by `FeMulPass`, `FeMulRed`, and downstream modules:
1. `execXyzzBlock0_pc`: O(N) straight-line block final PC formula (zero nested `decide`!).
2. `bv32_add_toNat_carry`, `bv32_add_toNat_carryL`, `bv32_not_toNat`: 32-bit carry/NOT identities.
3. `mac4x1Step`, `mac4x1J0`, `mac4x8Loop` and their exact radix-`2^32` value theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. O(N) Straight-Line Block PC Formula -/

theorem execXyzzBlock0_pc :
    ∀ (steps : List (Nat × XyzzFastOp)) (pc : Nat) (fs : XyzzFastState),
      fs.pc = BitVec.ofNat 32 pc → pc % 2 = 0 →
      steps.all (fun p => isStraightXyzzOp p.2 && (p.1 == 2 || p.1 == 4)) = true →
      (execXyzzBlock0 steps fs).pc = BitVec.ofNat 32 (pc + (steps.map Prod.fst).sum)
  | [], pc, fs, hpc, _, _ => by simpa [execXyzzBlock0, execXyzzBlock] using hpc
  | (sz, fop) :: rest, pc, fs, hpc, hev, hall => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with ⟨⟨hstr, hsz⟩, hrest⟩
    have hmask : (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 (pc + sz) := by
      rw [← BitVec.ofNat_add]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases i with
      | zero =>
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero]
        have hmod : (pc + sz) % 2 ^ 32 % 2 = 0 := by rcases hsz with rfl | rfl <;> omega
        rw [hmod]; rfl
      | succ k =>
        have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
            Nat.testBit, Nat.shiftRight_eq_div_pow]
          have := Nat.le_self_pow (Nat.succ_ne_zero k) 2
          rw [Nat.div_eq_of_lt (by omega)]; rfl
        simp [h1]
    have hpc1 : (execXyzzOp 0#30 fop sz fs).pc = BitVec.ofNat 32 (pc + sz) := by
      cases fop <;> (try exact absurd hstr Bool.false_ne_true) <;>
        (dsimp only [execXyzzOp]; rw [hpc, hmask])
    have hev1 : (pc + sz) % 2 = 0 := by rcases hsz with rfl | rfl <;> omega
    have hrec := execXyzzBlock0_pc rest (pc + sz) (execXyzzOp 0#30 fop sz fs) hpc1 hev1 hrest
    simpa only [execXyzzBlock0, execXyzzBlock, List.length_cons, List.replicate, List.map_cons,
      List.sum_cons, Nat.add_assoc] using hrec

/-! ## 2. 32-Bit Carry & 4×1 Limb MAC Algebraic Identities -/

theorem bv32_add_toNat_carry (a b : BitVec 32) :
    (a + b).toNat + (if a + b < b then (1#32 : BitVec 32) else 0#32).toNat * 2 ^ 32 =
      a.toNat + b.toNat := by
  have h := bv32_add_carry b a
  rw [BitVec.add_comm] at h
  have hc : (if a + b < b then (1#32 : BitVec 32) else 0#32).toNat =
      if a + b < b then 1 else 0 := by
    split <;> rfl
  rw [hc]; omega

theorem bv32_add_toNat_carryL (a b : BitVec 32) :
    (a + b).toNat + (if a + b < a then (1#32 : BitVec 32) else 0#32).toNat * 2 ^ 32 =
      a.toNat + b.toNat := by
  have h := bv32_add_carry a b
  have hc : (if a + b < a then (1#32 : BitVec 32) else 0#32).toNat =
      if a + b < a then 1 else 0 := by
    split <;> rfl
  rw [hc]; exact h

theorem bv32_not_toNat (x : BitVec 32) :
    (x ^^^ 0xffffffff#32).toNat + x.toNat = 2 ^ 32 - 1 := by
  have h : x ^^^ 0xffffffff#32 = ~~~x := by
    rw [show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.xor_allOnes]
  rw [h, BitVec.toNat_not]
  have hx := x.isLt
  omega

/-- One 4×1 MAC step: `(s_out, t0', t1', t2', t3')` for `w + T + A4 * b`. -/
noncomputable def mac4x1Step (a0 a1 a2 a3 b w t0 t1 t2 t3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let p0 := a0 * b
  let h0 := rvMulhu a0 b
  let s0a := p0 + w
  let c0a : BitVec 32 := if s0a < p0 then 1#32 else 0#32
  let s0 := s0a + t0
  let c0b : BitVec 32 := if s0 < t0 then 1#32 else 0#32
  let cr0 := (h0 + c0a) + c0b
  let p1 := a1 * b
  let h1 := rvMulhu a1 b
  let u1 := p1 + cr0
  let c1a : BitVec 32 := if u1 < cr0 then 1#32 else 0#32
  let nt0 := t1 + u1
  let c1b : BitVec 32 := if nt0 < u1 then 1#32 else 0#32
  let cr1 := (h1 + c1a) + c1b
  let p2 := a2 * b
  let h2 := rvMulhu a2 b
  let u2 := p2 + cr1
  let c2a : BitVec 32 := if u2 < cr1 then 1#32 else 0#32
  let nt1 := t2 + u2
  let c2b : BitVec 32 := if nt1 < u2 then 1#32 else 0#32
  let cr2 := (h2 + c2a) + c2b
  let p3 := a3 * b
  let h3 := rvMulhu a3 b
  let u3 := p3 + cr2
  let c3a : BitVec 32 := if u3 < cr2 then 1#32 else 0#32
  let nt2 := t3 + u3
  let c3b : BitVec 32 := if nt2 < u3 then 1#32 else 0#32
  let nt3 := (h3 + c3a) + c3b
  (s0, nt0, nt1, nt2, nt3)

private theorem bv32_add3_toNat {x y z : BitVec 32} (h : x.toNat + y.toNat + z.toNat < 2 ^ 32) :
    ((x + y) + z).toNat = x.toNat + y.toNat + z.toNat := by
  have h1 : (x + y).toNat = x.toNat + y.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]

private theorem nat_mul_add2_lt {a b c d p q r h k1 k2 : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hd : d < 2 ^ 32)
    (hm : p + h * 2 ^ 32 = a * b) (h1 : q + k1 * 2 ^ 32 = p + c) (h2 : r + k2 * 2 ^ 32 = q + d) :
    h + k1 + k2 < 2 ^ 32 ∧ r + (h + k1 + k2) * 2 ^ 32 = a * b + c + d := by
  have hsum : r + (h + k1 + k2) * 2 ^ 32 = a * b + c + d := by
    calc r + (h + k1 + k2) * 2 ^ 32
        = (r + k2 * 2 ^ 32) + k1 * 2 ^ 32 + h * 2 ^ 32 := by
            rw [Nat.add_mul, Nat.add_mul]; ac_rfl
      _ = (q + k1 * 2 ^ 32) + h * 2 ^ 32 + d := by rw [h2]; ac_rfl
      _ = (p + h * 2 ^ 32) + c + d := by rw [h1]; ac_rfl
      _ = a * b + c + d := by rw [hm]
  have hprod : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hcap : (2 ^ 32 - 1) * (2 ^ 32 - 1) + (2 ^ 32 - 1) + (2 ^ 32 - 1) < 2 ^ 32 * 2 ^ 32 := by
    decide
  have hltM : (h + k1 + k2) * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ r)
      (hsum ▸ Nat.add_le_add (Nat.add_le_add hprod (Nat.le_sub_one_of_lt hc))
        (Nat.le_sub_one_of_lt hd))) hcap
  exact ⟨Nat.lt_of_mul_lt_mul_right hltM, hsum⟩

private theorem bv32_mul_add2_no_overflow (a b c d : BitVec 32) :
    let h := rvMulhu a b
    let c1 : BitVec 32 := if a * b + c < a * b then 1#32 else 0#32
    let c2 : BitVec 32 := if a * b + c + d < d then 1#32 else 0#32
    (a * b + c + d).toNat + ((h + c1) + c2).toNat * 2 ^ 32 =
      a.toNat * b.toNat + c.toNat + d.toNat := by
  dsimp only
  have ⟨hlt, hsum⟩ := nat_mul_add2_lt a.isLt b.isLt c.isLt d.isLt
    (bv32_mul_mulhu a b) (bv32_add_toNat_carryL (a * b) c) (bv32_add_toNat_carry (a * b + c) d)
  rw [bv32_add3_toNat hlt]
  exact hsum

private theorem bv32_mul_add2_comm_no_overflow (a b c d : BitVec 32) :
    let h := rvMulhu a b
    let c1 : BitVec 32 := if a * b + c < c then 1#32 else 0#32
    let c2 : BitVec 32 := if d + (a * b + c) < a * b + c then 1#32 else 0#32
    (d + (a * b + c)).toNat + ((h + c1) + c2).toNat * 2 ^ 32 =
      a.toNat * b.toNat + c.toNat + d.toNat := by
  dsimp only
  have h2 := bv32_add_toNat_carry d (a * b + c)
  rw [Nat.add_comm d.toNat] at h2
  have ⟨hlt, hsum⟩ := nat_mul_add2_lt a.isLt b.isLt c.isLt d.isLt
    (bv32_mul_mulhu a b) (bv32_add_toNat_carry (a * b) c) h2
  rw [bv32_add3_toNat hlt]
  exact hsum

theorem mac4x1Step_val (a0 a1 a2 a3 b w t0 t1 t2 t3 : BitVec 32) :
    let (s0, nt0, nt1, nt2, nt3) := mac4x1Step a0 a1 a2 a3 b w t0 t1 t2 t3
    s0.toNat + 2 ^ 32 * xyzzWordsVal [nt0, nt1, nt2, nt3] =
      w.toNat + xyzzWordsVal [t0, t1, t2, t3] + xyzzWordsVal [a0, a1, a2, a3] * b.toNat := by
  dsimp only [mac4x1Step]
  let cr0 := (rvMulhu a0 b + if a0 * b + w < a0 * b then 1#32 else 0#32) +
    if a0 * b + w + t0 < t0 then 1#32 else 0#32
  let cr1 := (rvMulhu a1 b + if a1 * b + cr0 < cr0 then 1#32 else 0#32) +
    if t1 + (a1 * b + cr0) < a1 * b + cr0 then 1#32 else 0#32
  let cr2 := (rvMulhu a2 b + if a2 * b + cr1 < cr1 then 1#32 else 0#32) +
    if t2 + (a2 * b + cr1) < a2 * b + cr1 then 1#32 else 0#32
  let cr3 := (rvMulhu a3 b + if a3 * b + cr2 < cr2 then 1#32 else 0#32) +
    if t3 + (a3 * b + cr2) < a3 * b + cr2 then 1#32 else 0#32
  have h0 : (a0 * b + w + t0).toNat + cr0.toNat * 2 ^ 32 = a0.toNat * b.toNat + w.toNat +
    t0.toNat :=
    bv32_mul_add2_no_overflow a0 b w t0
  have h1 : (t1 + (a1 * b + cr0)).toNat + cr1.toNat * 2 ^ 32 = a1.toNat * b.toNat + cr0.toNat +
    t1.toNat :=
    bv32_mul_add2_comm_no_overflow a1 b cr0 t1
  have h2 : (t2 + (a2 * b + cr1)).toNat + cr2.toNat * 2 ^ 32 = a2.toNat * b.toNat + cr1.toNat +
    t2.toNat :=
    bv32_mul_add2_comm_no_overflow a2 b cr1 t2
  have h3 : (t3 + (a3 * b + cr2)).toNat + cr3.toNat * 2 ^ 32 = a3.toNat * b.toNat + cr2.toNat +
    t3.toNat :=
    bv32_mul_add2_comm_no_overflow a3 b cr2 t3
  simp only [xyzzWordsVal, Nat.mul_zero, Nat.add_zero]
  have hA : (a0.toNat + 2 ^ 32 * (a1.toNat + 2 ^ 32 * (a2.toNat + 2 ^ 32 * a3.toNat))) * b.toNat =
      a0.toNat * b.toNat + 2 ^ 32 * (a1.toNat * b.toNat + 2 ^ 32 *
        (a2.toNat * b.toNat + 2 ^ 32 * (a3.toNat * b.toNat))) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [hA]
  change (a0 * b + w + t0).toNat + 2 ^ 32 * ((t1 + (a1 * b + cr0)).toNat +
      2 ^ 32 * ((t2 + (a2 * b + cr1)).toNat + 2 ^ 32 * ((t3 + (a3 * b + cr2)).toNat +
      2 ^ 32 * cr3.toNat))) = _
  omega

/-- Peeled `j = 0` step (same as `mac4x1Step` with `t0 = t1 = t2 = t3 = 0#32`). -/
noncomputable def mac4x1J0 (a0 a1 a2 a3 b w : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let p0 := a0 * b
  let h0 := rvMulhu a0 b
  let s0 := p0 + w
  let c0 : BitVec 32 := if s0 < p0 then 1#32 else 0#32
  let cr0 := h0 + c0
  let nt0 := a1 * b + cr0
  let c1 : BitVec 32 := if nt0 < cr0 then 1#32 else 0#32
  let cr1 := rvMulhu a1 b + c1
  let nt1 := a2 * b + cr1
  let c2 : BitVec 32 := if nt1 < cr1 then 1#32 else 0#32
  let cr2 := rvMulhu a2 b + c2
  let nt2 := a3 * b + cr2
  let c3 : BitVec 32 := if nt2 < cr2 then 1#32 else 0#32
  let nt3 := rvMulhu a3 b + c3
  (s0, nt0, nt1, nt2, nt3)

theorem mac4x1J0_eq (a0 a1 a2 a3 b w : BitVec 32) :
    mac4x1J0 a0 a1 a2 a3 b w = mac4x1Step a0 a1 a2 a3 b w 0#32 0#32 0#32 0#32 := by
  have hlt0 : ∀ x : BitVec 32, ¬ (x < 0#32) := fun x => by simp
  have hltSelf : ∀ x : BitVec 32, ¬ (x < x) := fun x => by simp
  simp only [mac4x1J0, mac4x1Step, BitVec.add_zero, BitVec.zero_add, hlt0, hltSelf, ↓reduceIte]

/-- Iterated `mac4x1Step` over `bs` and `ws`, accumulating `S` limbs and `(t0..t3)`. -/
noncomputable def mac4x8Loop (a0 a1 a2 a3 : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) →
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 →
    List (BitVec 32) × (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
  | [], _, acc => ([], acc)
  | _, [], acc => ([], acc)
  | b :: bs, w :: ws, (t0, t1, t2, t3) =>
    let (s, nt0, nt1, nt2, nt3) := mac4x1Step a0 a1 a2 a3 b w t0 t1 t2 t3
    let (ss, acc') := mac4x8Loop a0 a1 a2 a3 bs ws (nt0, nt1, nt2, nt3)
    (s :: ss, acc')

theorem mac4x8Loop_append (a0 a1 a2 a3 : BitVec 32) (bs ws : List (BitVec 32))
    (b w : BitVec 32) (acc : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
    (hlen : bs.length = ws.length) :
    let r1 := mac4x8Loop a0 a1 a2 a3 bs ws acc
    let step := mac4x1Step a0 a1 a2 a3 b w r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2
    mac4x8Loop a0 a1 a2 a3 (bs ++ [b]) (ws ++ [w]) acc = (r1.1 ++ [step.1], step.2) := by
  induction bs generalizing ws acc with
  | nil =>
    cases ws with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons bh bt ih =>
    cases ws with
    | nil => simp at hlen
    | cons wh wt =>
      rcases acc with ⟨t0, t1, t2, t3⟩
      simp only [List.cons_append, mac4x8Loop]
      have hsub := ih wt (mac4x1Step a0 a1 a2 a3 bh wh t0 t1 t2 t3).2 (Nat.succ.inj hlen)
      dsimp only at hsub
      rw [hsub]

theorem mac4x8Loop_spec (a0 a1 a2 a3 : BitVec 32) (bs ws : List (BitVec 32))
    (t0 t1 t2 t3 : BitVec 32) (hlen : bs.length = ws.length) :
    let r := mac4x8Loop a0 a1 a2 a3 bs ws (t0, t1, t2, t3)
    r.1.length = bs.length ∧
    xyzzWordsVal r.1 + 2 ^ (32 * bs.length) *
        xyzzWordsVal [r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2] =
      xyzzWordsVal ws + xyzzWordsVal [t0, t1, t2, t3] +
        xyzzWordsVal [a0, a1, a2, a3] * xyzzWordsVal bs := by
  induction bs generalizing ws t0 t1 t2 t3 with
  | nil =>
    cases ws with
    | nil => simp [mac4x8Loop, xyzzWordsVal]
    | cons _ _ => simp at hlen
  | cons b bt ih =>
    cases ws with
    | nil => simp at hlen
    | cons w wt =>
      simp only [mac4x8Loop, List.length_cons]
      have hstep := mac4x1Step_val a0 a1 a2 a3 b w t0 t1 t2 t3
      let st := mac4x1Step a0 a1 a2 a3 b w t0 t1 t2 t3
      have hrec := ih wt st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 (Nat.succ.inj hlen)
      dsimp only at hrec
      refine ⟨by rw [hrec.1], ?_⟩
      change st.1.toNat + 2 ^ 32 * xyzzWordsVal (mac4x8Loop a0 a1 a2 a3 bt wt st.2).1 +
          2 ^ (32 * (bt.length + 1)) * _ =
        w.toNat + 2 ^ 32 * xyzzWordsVal wt + xyzzWordsVal [t0, t1, t2, t3] +
          xyzzWordsVal [a0, a1, a2, a3] * (b.toNat + 2 ^ 32 * xyzzWordsVal bt)
      have hpow : 2 ^ (32 * (bt.length + 1)) = 2 ^ 32 * 2 ^ (32 * bt.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      have hrec2 : xyzzWordsVal (mac4x8Loop a0 a1 a2 a3 bt wt st.2).1 +
          2 ^ (32 * bt.length) * xyzzWordsVal
            [(mac4x8Loop a0 a1 a2 a3 bt wt st.2).2.1, (mac4x8Loop a0 a1 a2 a3 bt wt st.2).2.2.1,
             (mac4x8Loop a0 a1 a2 a3 bt wt st.2).2.2.2.1,
               (mac4x8Loop a0 a1 a2 a3 bt wt st.2).2.2.2.2] =
          xyzzWordsVal wt + xyzzWordsVal [st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2] +
            xyzzWordsVal [a0, a1, a2, a3] * xyzzWordsVal bt := hrec.2
      rw [hpow, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hrec2,
        Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc (xyzzWordsVal [a0, a1, a2, a3]),
        Nat.mul_comm (xyzzWordsVal [a0, a1, a2, a3]) (2 ^ 32), Nat.mul_assoc]
      have hstep' : st.1.toNat + 2 ^ 32 * xyzzWordsVal [st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2] =
          w.toNat + xyzzWordsVal [t0, t1, t2, t3] + xyzzWordsVal [a0, a1, a2, a3] * b.toNat :=
        hstep
      omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
