/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.ScalarSBase

/-!
# Assembly-Level Functional & CT Verification of `ed25519_4core_scalar_s` (`Ed25519_1Bio.ScalarS`)

Full zero-Kraken-TCB verification directly on the **exact linked bytes** of
`ImageDataEd25519.ed25519_4core_scalar_s`:
- For ANY 8-word inputs `(r, h, a)` with `limbs32Val r + limbs32Val h * limbs32Val a < 2^508`
  (covering all Ed25519 signing inputs `r < 2^256, h < edL, a < 2^255`), running
  `ed25519_4core_scalar_s` on `BioIsa.stepCore` executes **1,518 exact steps** along the
  secret-independent fixed PC trace `scalarS_pcs`, pushes exact `(r + h * a) % edL`
  (`Ed25519.edScalarMulAddBytes`) to FIFO2, pushes the 30-bit cycle delta to FIFO3, traps at
  `0xea0`, and preserves `.text`/`.rodata` & shared frame.
- **Top-level ZERO-Kraken headlines:**
  1. `ed25519_4core_scalar_s_bioCoreExec`
  2. `ed25519_4core_scalar_s_uniform_pc_ct`
  3. `ed25519_4core_scalar_s_bioSystemSteps`
  4. `ed25519_4core_scalar_s_qPicoRv32`
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val words32ToBytes)

@[expose] public section

/-! ## 1. Pure `Nat` / `Int` Multi-Limb Chain Helpers -/

private theorem limbs4_mac_chain {B H w0 w1 w2 w3 w4 o0 o1 o2 o3 r0 r1 r2 r3 y0 y1 y2 y3 : Nat}
    (h0 : o0 + B * w1 = r0 + w0 + H * y0) (h1 : o1 + B * w2 = r1 + w1 + H * y1)
    (h2 : o2 + B * w3 = r2 + w2 + H * y2) (h3 : o3 + B * w4 = r3 + w3 + H * y3) :
    (o0 + B * (o1 + B * (o2 + B * (o3 + B * 0)))) + B ^ 4 * w4 =
      (r0 + B * (r1 + B * (r2 + B * (r3 + B * 0)))) + w0 +
      H * (y0 + B * (y1 + B * (y2 + B * (y3 + B * 0)))) := by
  grobner

theorem limbs4_p1_chain {B H w0 w1 w2 w3 w4 o0 o1 o2 o3 y0 y1 y2 y3 : Nat}
    (h0 : o0 + B * w1 = w0 + H * y0) (h1 : o1 + B * w2 = w1 + H * y1)
    (h2 : o2 + B * w3 = w2 + H * y2) (h3 : o3 + B * w4 = w3 + H * y3) :
    (o0 + B * (o1 + B * (o2 + B * (o3 + B * 0)))) + B ^ 4 * w4 =
      w0 + H * (y0 + B * (y1 + B * (y2 + B * (y3 + B * 0)))) := by
  grobner

theorem bv32_sub2_borrow (x y b : BitVec 32) (hb : b = 0#32 ∨ b = 1#32) :
    let b1 : BitVec 32 := if x < y then 1#32 else 0#32
    let d1 := x - y
    let b2 : BitVec 32 := if d1 < b then 1#32 else 0#32
    let bout := b1 + b2
    (bout = 0#32 ∨ bout = 1#32) ∧
    (d1 - b).toNat + y.toNat + b.toNat = x.toNat + bout.toNat * 2 ^ 32 := by
  have h1 := bv32_sub_borrow x y
  have h2 := bv32_sub_borrow (x - y) b
  have hx := x.isLt
  have hy := y.isLt
  by_cases c1 : x < y <;> by_cases c2 : x - y < b <;> rcases hb with rfl | rfl <;>
    (simp only [c1, c2, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 ⊢
     simp only [BitVec.lt_def, BitVec.toNat_ofNat] at c1 c2
     first | exact ⟨Or.inl rfl, by omega⟩ | exact ⟨Or.inr rfl, by omega⟩ | omega)

private theorem limbs4_sub_chain {B x0 x1 x2 x3 y0 y1 y2 y3 d0 d1 d2 d3 b0 b1 b2 b3 : Nat}
    (h0 : d0 + y0 = x0 + b0 * B) (h1 : d1 + y1 + b0 = x1 + b1 * B)
    (h2 : d2 + y2 + b1 = x2 + b2 * B) (h3 : d3 + y3 + b2 = x3 + b3 * B) :
    (d0 + B * (d1 + B * (d2 + B * (d3 + B * 0)))) +
    (y0 + B * (y1 + B * (y2 + B * (y3 + B * 0)))) =
    (x0 + B * (x1 + B * (x2 + B * (x3 + B * 0)))) + b3 * B ^ 4 := by
  grobner

theorem limbs8_signed_chain {B : Int}
    {r0 r1 r2 r3 r4 r5 r6 r7 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 s0 s1 s2 s3 s4
     c0 c1 c2 c3 c4 c5 c6 c7 c8 : Int}
    (h0 : r0 + B * c1 = a0 + b0 - s0 + c0) (h1 : r1 + B * c2 = a1 + b1 - s1 + c1)
    (h2 : r2 + B * c3 = a2 + b2 - s2 + c2) (h3 : r3 + B * c4 = a3 + b3 - s3 + c3)
    (h4 : r4 + B * c5 = a4 + 0 - s4 + c4) (h5 : r5 + B * c6 = a5 + 0 - 0 + c5)
    (h6 : r6 + B * c7 = a6 + 0 - 0 + c6) (h7 : r7 + B * c8 = a7 + 0 - 0 + c7) :
    (r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * (r7 + B * 0)))))))) +
      B ^ 8 * c8 =
    (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 + B * 0)))))))) +
    (b0 + B * (b1 + B * (b2 + B * (b3 + B * 0)))) -
    (s0 + B * (s1 + B * (s2 + B * (s3 + B * (s4 + B * 0))))) + c0 := by
  grobner

theorem bv32_signed_carry_step_0sub (a sub c : BitVec 32)
    (hc : c = 0#32 ∨ c = 1#32 ∨ c = BitVec.ofInt 32 (-1) ∨ c = BitVec.ofInt 32 (-2)) :
    let tp := if a < sub then 1#32 else 0#32
    let sgn := BitVec.sshiftRight c 31
    let res := (a - sub) + c
    let t2 := if res < c then 1#32 else 0#32
    let c' := (sgn + t2) - tp
    (c' = 0#32 ∨ c' = 1#32 ∨ c' = BitVec.ofInt 32 (-1) ∨ c' = BitVec.ofInt 32 (-2)) ∧
    (res.toNat : Int) + 2 ^ 32 * c'.toInt = (a.toNat : Int) + 0 - (sub.toNat : Int) + c.toInt := by
  have h := bv32_signed_carry_step a 0#32 sub c hc
  have h0 : ¬(a < 0#32) := by simp [BitVec.lt_def]
  simpa [h0] using h

theorem bv32_signed_carry_step_00 (a c : BitVec 32)
    (hc : c = 0#32 ∨ c = 1#32 ∨ c = BitVec.ofInt 32 (-1) ∨ c = BitVec.ofInt 32 (-2)) :
    let sgn := BitVec.sshiftRight c 31
    let res := a + c
    let t2 := if res < c then 1#32 else 0#32
    let c' := sgn + t2
    (c' = 0#32 ∨ c' = 1#32 ∨ c' = BitVec.ofInt 32 (-1) ∨ c' = BitVec.ofInt 32 (-2)) ∧
    (res.toNat : Int) + 2 ^ 32 * c'.toInt = (a.toNat : Int) + 0 - 0 + c.toInt := by
  have h := bv32_signed_carry_step_0sub a 0#32 c hc
  have h0 : ¬(a < 0#32) := by simp [BitVec.lt_def]
  simpa [h0] using h

theorem clk_delta_30bit (cid : CoreId) (c0 c1 : BitVec 30) :
    let w0 : BitVec 32 := BitVec.ofNat 2 cid.val ++ c0
    let w1 : BitVec 32 := BitVec.ofNat 2 cid.val ++ c1
    ((w1 - w0) <<< 2) >>> 2 = (0#2 : BitVec 2) ++ (c1 - c0) := by
  have hcat (c : BitVec 30) :
      (BitVec.ofNat 2 cid.val ++ c).toNat = (BitVec.ofNat 2 cid.val).toNat * 2 ^ 30 + c.toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.mul_comm _ (2 ^ 30), Nat.testBit_two_pow_mul_add _ c.isLt,
      Nat.testBit_two_pow_mul]
    by_cases hi : i < 30
    · simp [hi, show ¬(30 ≤ i) by omega]
    · simp [hi, show 30 ≤ i by omega, Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 30 ≤ i)))]
  apply BitVec.eq_of_toNat_eq
  have := c0.isLt
  have := c1.isLt
  have := (BitVec.ofNat 2 cid.val).isLt
  simp only [BitVec.toNat_append, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_sub, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hcat c0, hcat c1,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_or]
  omega

private theorem limbs8_shr252_exact
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : BitVec 32)
    (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 32)
    (ht15 : t15.toNat < 2 ^ 28)
    (hq0 : q0.toNat = t7.toNat / 2 ^ 28 + (t8.toNat % 2 ^ 28) * 16)
    (hq1 : q1.toNat = t8.toNat / 2 ^ 28 + (t9.toNat % 2 ^ 28) * 16)
    (hq2 : q2.toNat = t9.toNat / 2 ^ 28 + (t10.toNat % 2 ^ 28) * 16)
    (hq3 : q3.toNat = t10.toNat / 2 ^ 28 + (t11.toNat % 2 ^ 28) * 16)
    (hq4 : q4.toNat = t11.toNat / 2 ^ 28 + (t12.toNat % 2 ^ 28) * 16)
    (hq5 : q5.toNat = t12.toNat / 2 ^ 28 + (t13.toNat % 2 ^ 28) * 16)
    (hq6 : q6.toNat = t13.toNat / 2 ^ 28 + (t14.toNat % 2 ^ 28) * 16)
    (hq7 : q7.toNat = t14.toNat / 2 ^ 28 + (t15.toNat % 2 ^ 28) * 16) :
    limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] =
      limbs32Val
        [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] / 2 ^ 252 := by
  have hlo : limbs32Val [t0, t1, t2, t3, t4, t5, t6] < 2 ^ 224 := by
    simpa using limbs32Val_lt [t0, t1, t2, t3, t4, t5, t6]
  have hsplit : limbs32Val [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] =
      limbs32Val [t0, t1, t2, t3, t4, t5, t6] +
      2 ^ 224 * limbs32Val [t7, t8, t9, t10, t11, t12, t13, t14, t15] := by
    simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] using
      limbs32Val_append [t0, t1, t2, t3, t4, t5, t6] [t7, t8, t9, t10, t11, t12, t13, t14, t15]
  have hhi : limbs32Val [t7, t8, t9, t10, t11, t12, t13, t14, t15] =
      t7.toNat % 2 ^ 28 + 2 ^ 28 * limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] := by
    have hstep (x y q qr tr : Nat) (htr : y + 2 ^ 32 * tr = y % 2 ^ 28 + 2 ^ 28 * qr)
        (hq : q = x / 2 ^ 28 + (y % 2 ^ 28) * 16) :
        x + 2 ^ 32 * (y + 2 ^ 32 * tr) = x % 2 ^ 28 + 2 ^ 28 * (q + 2 ^ 32 * qr) := by
      have := Nat.div_add_mod x (2 ^ 28)
      omega
    dsimp only [limbs32Val]
    simp only [Nat.mul_zero, Nat.add_zero]
    exact hstep _ _ _ _ _ (hstep _ _ _ _ _ (hstep _ _ _ _ _ (hstep _ _ _ _ _
      (hstep _ _ _ _ _ (hstep _ _ _ _ _ (hstep _ _ _ _ _ (by omega) hq6) hq5) hq4) hq3) hq2) hq1)
        hq0
  have hrem : limbs32Val [t0, t1, t2, t3, t4, t5, t6] + 2 ^ 224 *
    (t7.toNat % 2 ^ 28) < 2 ^ 252 := by
    have : 2 ^ 224 * (t7.toNat % 2 ^ 28) + 2 ^ 224 ≤ 2 ^ 252 := by
      rw [show (2 ^ 252 : Nat) = 2 ^ 224 * 2 ^ 28 by rw [← Nat.pow_add], ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.mod_lt _ (by decide)))
    omega
  rw [hsplit, hhi, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.pow_add,
    Nat.add_comm _ (2 ^ 252 * _), Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrem, Nat.add_zero]

/-! ## 2. Fast `FastState` Simp Lemmas & Straight-Line Phase Lemmas on `execOpsPure` -/

theorem getR_setR_ite (fs : FastState) (r1 r2 : SReg) (v : BitVec 32) :
    (fs.setR r1 v).getR r2 = if r1 = r2 then (if r1 = .x0 then 0#32 else v) else fs.getR r2 := by
  cases r1 <;> cases r2 <;> rfl

theorem getR_x0 (fs : FastState) : fs.getR .x0 = 0#32 := rfl

theorem mem_writeMem_ite (fs : FastState) (a a' : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).mem a' = if a' = a then v else fs.mem a' := by
  by_cases h : a' = a
  · subst h
    simp [mem_writeMem_same]
  · simp [mem_writeMem_ne _ _ _ _ h, h]

theorem scalarS_imgBytes_le : ed25519_4core_scalar_s.imageBytes ≤ 3824 := by decide

theorem stack_addr_eq (k : Nat) (_hk : k < 68) :
    (0x00000ef0#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 = a10 (956 + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [a10, BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
    Nat.shiftRight_eq_div_pow]
  omega

theorem stack_addr_ok (k : Nat) (hk : k < 68) :
    ed25519_4core_scalar_s.imageBytes ≤ (0x00000ef0#32 + BitVec.ofNat 32 (4 * k)).toNat ∧
    (0x00000ef0#32 + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 ∧
    (0x00000ef0#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 0 2 = 0#2 := by
  have hImg := scalarS_imgBytes_le
  have hAdd : (0x00000ef0#32 + BitVec.ofNat 32 (4 * k)).toNat = 3824 + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨by omega, by omega, BitVec.eq_of_toNat_eq ?_⟩
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, hAdd]
  omega

/-- One 6-op `initTripleOps` step: pops one word each from FIFO0/1/2 into `sp+4*idx, sp+160+4*idx,
sp+192+4*idx`. -/
private theorem execOpsPure_initTriple (idx : Nat) (hidx : idx < 8) (fs : FastState)
    (hsp : fs.getR .x2 = 0x00000ef0#32)
    (w0 w1 w2 : BitVec 32) (r0 r1 r2 : List (BitVec 32))
    (hf0 : fs.f0.entries = w0 :: r0) (hf1 : fs.f1.entries = w1 :: r1)
      (hf2 : fs.f2.entries = w2 :: r2) :
    let fs' := execOpsPure (initTripleOps idx) fs
    opsReady ed25519_4core_scalar_s.imageBytes (initTripleOps idx) fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.f0.entries = r0 ∧ fs'.f1.entries = r1 ∧ fs'.f2.entries = r2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, fs'.mem a =
      if a = a10 (1004 + idx) then w2 else if a = a10 (996 + idx) then w1
      else if a = a10 (956 + idx) then w0 else fs.mem a) := by
  have ha1 : (0x00000ef0#32 + BitVec.ofNat 32 (160 + 4 * idx)).extractLsb' 2 10 =
    a10 (996 + idx) := by
    simpa only [show 160 + 4 * idx = 4 * (40 + idx) by omega,
      show 956 + (40 + idx) = 996 + idx by omega] using
      stack_addr_eq (40 + idx) (by omega)
  have ha2 : (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * idx)).extractLsb' 2 10 =
    a10 (1004 + idx) := by
    simpa only [show 192 + 4 * idx = 4 * (48 + idx) by omega,
      show 956 + (48 + idx) = 1004 + idx by omega] using
      stack_addr_eq (48 + idx) (by omega)
  have hok0 := stack_addr_ok idx (by omega)
  have hok1 := stack_addr_ok (40 + idx) (by omega)
  rw [show 4 * (40 + idx) = 160 + 4 * idx by omega] at hok1
  have hok2 := stack_addr_ok (48 + idx) (by omega)
  rw [show 4 * (48 + idx) = 192 + 4 * idx by omega] at hok2
  have hStepF (fid : Fin 4) (off w : BitVec 32) (rt : List (BitVec 32)) (s : FastState)
      (hspS : s.getR .x2 = 0x00000ef0#32) (hfS : (s.getFifo fid).entries = w :: rt)
      (hokS : ed25519_4core_scalar_s.imageBytes ≤ (0x00000ef0#32 + off).toNat ∧
        (0x00000ef0#32 + off).toNat < 0x1000 ∧ (0x00000ef0#32 + off).extractLsb' 0 2 = 0#2) :
      let s' := execOpsPure [.fifoPop .x14 fid, .sw .x14 .x2 off] s
      opsReady ed25519_4core_scalar_s.imageBytes [.fifoPop .x14 fid, .sw .x14 .x2 off] s ∧
      s'.getR .x2 = 0x00000ef0#32 ∧ (s'.getFifo fid).entries = rt ∧
      (∀ fid' : Fin 4, fid' ≠ fid → s'.getFifo fid' = s.getFifo fid') ∧
      (∀ a : BitVec 10,
        s'.mem a = if a = (0x00000ef0#32 + off).extractLsb' 2 10 then w else s.mem a) := by
    dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady, BioFifo.pop, BioFifo.readable]
    rw [hfS]
    simp only [List.isEmpty_cons, Bool.not_false, getR_writeMem, getR_setR_ite, reduceCtorEq,
      ↓reduceIte, getR_setFifo, hspS, mem_writeMem_ite, mem_setR, mem_setFifo]
    refine ⟨⟨trivial, hokS, trivial⟩, trivial, ?_, ?_, fun _ => trivial⟩
    · rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp [FastState.getFifo, FastState.setFifo, f0_writeMem, f1_writeMem, f2_writeMem,
          f3_writeMem, f0_setR, f1_setR, f2_setR, f3_setR]
    · intro fid' hne
      rcases fid with ⟨n, hn⟩
      rcases fid' with ⟨m, hm⟩
      match n, hn, m, hm with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hne
      | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
        simp [FastState.getFifo, FastState.setFifo, f0_writeMem, f1_writeMem, f2_writeMem,
          f3_writeMem, f0_setR, f1_setR, f2_setR, f3_setR]
  have hsplit : initTripleOps idx =
      [.fifoPop .x14 0, .sw .x14 .x2 (BitVec.ofNat 32 (4 * idx))] ++
      [.fifoPop .x14 1, .sw .x14 .x2 (BitVec.ofNat 32 (160 + 4 * idx))] ++
      [.fifoPop .x14 2, .sw .x14 .x2 (BitVec.ofNat 32 (192 + 4 * idx))] := rfl
  rw [hsplit, execOpsPure_append, execOpsPure_append, opsReady_append, opsReady_append]
  let t1 := execOpsPure [.fifoPop .x14 0, .sw .x14 .x2 (BitVec.ofNat 32 (4 * idx))] fs
  let t2 := execOpsPure [.fifoPop .x14 1, .sw .x14 .x2 (BitVec.ofNat 32 (160 + 4 * idx))] t1
  let t3 := execOpsPure [.fifoPop .x14 2, .sw .x14 .x2 (BitVec.ofNat 32 (192 + 4 * idx))] t2
  have ⟨hr1, hsp1, hf1e, hf1o, hm1⟩ := hStepF 0 _ w0 r0 fs hsp hf0 hok0
  have ⟨hr2, hsp2, hf2e, hf2o, hm2⟩ := hStepF 1 _ w1 r1 t1 hsp1 (hf1o 1 (by decide) ▸ hf1) hok1
  have ⟨hr3, hsp3, hf3e, hf3o, hm3⟩ :=
    hStepF 2 _ w2 r2 t2 hsp2 (hf2o 2 (by decide) ▸ hf1o 2 (by decide) ▸ hf2) hok2
  rw [stack_addr_eq idx (by omega)] at hm1
  rw [ha1] at hm2
  rw [ha2] at hm3
  refine ⟨⟨⟨hr1, hr2⟩, hr3⟩, hsp3,
    by
      change (t3.getFifo 0).entries = r0
      rw [hf3o 0 (by decide), hf2o 0 (by decide)]
      exact hf1e,
    by
      change (t3.getFifo 1).entries = r1
      rw [hf3o 1 (by decide)]
      exact hf2e,
    hf3e,
    by
      change t3.getFifo 3 = fs.getFifo 3
      rw [hf3o 3 (by decide), hf2o 3 (by decide), hf1o 3 (by decide)],
    fun a => by
      change t3.mem a = _
      rw [hm3 a, hm2 a, hm1 a]⟩

/-- 4 consecutive `initTripleOps` ops (0..3 or 4..7). -/
def initHalfOps (base : Nat) : List FastOp :=
  initTripleOps base ++ initTripleOps (base + 1) ++
    initTripleOps (base + 2) ++ initTripleOps (base + 3)

/-- 4 consecutive `initTripleOps` steps (0..3 or 4..7) via functional memory update. -/
private theorem execOpsPure_initHalf (base : Nat) (hb : base = 0 ∨ base = 4) (fs : FastState)
    (hsp : fs.getR .x2 = 0x00000ef0#32)
    (r0 r1 r2 r3 h0 h1 h2 h3 a0 a1 a2 a3 : BitVec 32)
    (rTail hTail aTail : List (BitVec 32))
    (hf0 : fs.f0.entries = r0 :: r1 :: r2 :: r3 :: rTail)
    (hf1 : fs.f1.entries = h0 :: h1 :: h2 :: h3 :: hTail)
    (hf2 : fs.f2.entries = a0 :: a1 :: a2 :: a3 :: aTail) :
    let fs' := execOpsPure (initHalfOps base) fs
    opsReady ed25519_4core_scalar_s.imageBytes (initHalfOps base) fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.f0.entries = rTail ∧ fs'.f1.entries = hTail ∧ fs'.f2.entries = aTail ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, fs'.mem a =
      if a = a10 (1004 + (base + 3)) then a3 else if a = a10 (996 + (base + 3)) then h3 else if a =
        a10 (956 + (base + 3)) then r3 else
      if a = a10 (1004 + (base + 2)) then a2 else if a = a10 (996 + (base + 2)) then h2 else if a =
        a10 (956 + (base + 2)) then r2 else
      if a = a10 (1004 + (base + 1)) then a1 else if a = a10 (996 + (base + 1)) then h1 else if a =
        a10 (956 + (base + 1)) then r1 else
      if a = a10 (1004 + base) then a0 else if a = a10 (996 + base) then h0 else if a =
        a10 (956 + base) then r0 else fs.mem a) := by
  dsimp only [initHalfOps]
  rw [opsReady_append, opsReady_append, opsReady_append]
  simp only [execOpsPure_append]
  have hbLe : base ≤ 4 := by rcases hb with rfl | rfl <;> decide
  have ⟨hr1, hsp1, hf10, hf11, hf12, hf13, hm1⟩ :=
    execOpsPure_initTriple base (by omega) fs hsp r0 h0 a0 _ _ _ hf0 hf1 hf2
  obtain ⟨s1, hs1⟩ : ∃ s, s = execOpsPure (initTripleOps base) fs := ⟨_, rfl⟩
  rw [← hs1] at hsp1 hf10 hf11 hf12 hf13 hm1 ⊢
  have ⟨hr2, hsp2, hf20, hf21, hf22, hf23, hm2⟩ :=
    execOpsPure_initTriple (base + 1) (by omega) s1 hsp1 r1 h1 a1 _ _ _ hf10 hf11 hf12
  obtain ⟨s2, hs2⟩ : ∃ s, s = execOpsPure (initTripleOps (base + 1)) s1 := ⟨_, rfl⟩
  rw [← hs2] at hsp2 hf20 hf21 hf22 hf23 hm2 ⊢
  have ⟨hr3, hsp3, hf30, hf31, hf32, hf33, hm3⟩ :=
    execOpsPure_initTriple (base + 2) (by omega) s2 hsp2 r2 h2 a2 _ _ _ hf20 hf21 hf22
  obtain ⟨s3, hs3⟩ : ∃ s, s = execOpsPure (initTripleOps (base + 2)) s2 := ⟨_, rfl⟩
  rw [← hs3] at hsp3 hf30 hf31 hf32 hf33 hm3 ⊢
  have ⟨hr4, hsp4, hf40, hf41, hf42, hf43, hm4⟩ :=
    execOpsPure_initTriple (base + 3) (by omega) s3 hsp3 r3 h3 a3 _ _ _ hf30 hf31 hf32
  obtain ⟨s4, hs4⟩ : ∃ s, s = execOpsPure (initTripleOps (base + 3)) s3 := ⟨_, rfl⟩
  rw [← hs4] at hsp4 hf40 hf41 hf42 hf43 hm4 ⊢
  exact ⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, hsp4, hf40, hf41, hf42,
    hf43.trans (hf33.trans (hf23.trans hf13)), fun a => by rw [hm4 a, hm3 a, hm2 a, hm1 a]⟩

/-- Phase 0 (`initPureOps`): adjusts `sp = 0xef0` and pops 8 words each from FIFO0/1/2 into stack.
-/
theorem execOpsPure_initPure (fs : FastState)
    (hsp : fs.getR .x2 = 0x00001000#32)
    (r h a : List (BitVec 32)) (rTail hTail aTail : List (BitVec 32))
    (hrL : r.length = 8) (hhL : h.length = 8) (haL : a.length = 8)
    (hf0 : fs.f0.entries = r ++ rTail) (hf1 : fs.f1.entries = h ++ hTail)
      (hf2 : fs.f2.entries = a ++ aTail) :
    let fs' := execOpsPure initPureOps fs
    opsReady ed25519_4core_scalar_s.imageBytes initPureOps fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.f0.entries = rTail ∧ fs'.f1.entries = hTail ∧ fs'.f2.entries = aTail ∧ fs'.f3 = fs.f3 ∧
    (∀ i : Nat, i < 8 → fs'.mem (BitVec.ofNat 10 (956 + i)) = r.getD i 0#32) ∧
    (∀ i : Nat, i < 8 → fs'.mem (BitVec.ofNat 10 (996 + i)) = h.getD i 0#32) ∧
    (∀ i : Nat, i < 8 → fs'.mem (BitVec.ofNat 10 (1004 + i)) = a.getD i 0#32) ∧
    (∀ addr : BitVec 10, addr.toNat < 956 → fs'.mem addr = fs.mem addr) := by
  rcases r with _ |
    ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hrL
  rcases h with _ |
    ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hhL
  rcases a with _ |
    ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at haL
  simp only [List.cons_append, List.nil_append] at hf0 hf1 hf2
  rw [show initPureOps = ([.addi .x2 .x2 0xfffffef0#32] ++ initHalfOps 0) ++ initHalfOps 4 by
    simp [initPureOps, initHalfOps, List.append_assoc], opsReady_append, opsReady_append]
  simp only [execOpsPure_append]
  obtain ⟨s0, hs0⟩ : ∃ s, s = execOpsPure [.addi .x2 .x2 0xfffffef0#32] fs := ⟨_, rfl⟩
  have h0sp : s0.getR .x2 = 0x00000ef0#32 := by
    rw [hs0]
    change (fs.setR .x2 (fs.getR .x2 + 0xfffffef0#32)).getR .x2 = _
    rw [getR_setR_same _ .x2 _ (by decide), hsp]
    rfl
  have h0m : s0.mem = fs.mem := hs0 ▸ mem_setR _ _ _
  have h0F : FifosEq s0 fs := hs0 ▸ FifosEq.of_setR _ _ _
  rw [← hs0]
  have ⟨hr1, hsp1, hf10, hf11, hf12, hf13, hm1⟩ :=
    execOpsPure_initHalf 0 (.inl rfl) s0 h0sp r0 r1 r2 r3 h0 h1 h2 h3 a0 a1 a2 a3 _ _ _
      ((congrArg BioFifo.entries h0F.1).trans hf0)
      ((congrArg BioFifo.entries h0F.2.1).trans hf1)
      ((congrArg BioFifo.entries h0F.2.2.1).trans hf2)
  obtain ⟨q1, hq1⟩ : ∃ s, s = execOpsPure (initHalfOps 0) s0 := ⟨_, rfl⟩
  rw [← hq1] at hsp1 hf10 hf11 hf12 hf13 hm1 ⊢
  have ⟨hr2, hsp2, hf20, hf21, hf22, hf23, hm2⟩ :=
    execOpsPure_initHalf 4
      (.inr rfl) q1 hsp1 r4 r5 r6 r7 h4 h5 h6 h7 a4 a5 a6 a7 _ _ _ hf10 hf11 hf12
  obtain ⟨q2, hq2⟩ : ∃ s, s = execOpsPure (initHalfOps 4) q1 := ⟨_, rfl⟩
  rw [← hq2] at hsp2 hf20 hf21 hf22 hf23 hm2 ⊢
  refine ⟨⟨⟨⟨trivial, trivial⟩, hr1⟩, hr2⟩, hsp2, hf20, hf21, hf22,
    hf23.trans (hf13.trans h0F.2.2.2),
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hm2, hm1] <;> rfl)
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hm2, hm1] <;> rfl)
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hm2, hm1] <;> rfl)
  · intro addr hlt
    have hne (k : Nat) (h1 : 956 ≤ k) (h2 : k < 1024) : addr ≠ a10 k := by
      rintro rfl
      simp only [a10, BitVec.toNat_ofNat] at hlt
      omega
    rw [hm2 addr, hm1 addr, h0m]
    repeat rw [ite_eq_right (fun h => absurd h (hne _ (by decide) (by decide)))]

private theorem scalarS_word_addr_ok (w k : Nat) (hwk : w + k < 1024) :
    (w32 w + w32 k).extractLsb' 2 10 = a10 (w + k) ∧ (w32 w + w32 k).toNat = 4 * (w + k) ∧
    (w32 w + w32 k).extractLsb' 0 2 = 0#2 := by
  have hto : (w32 w + w32 k).toNat = 4 * (w + k) := by
    simp only [w32, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨BitVec.eq_of_toNat_eq ?_, hto, BitVec.eq_of_toNat_eq ?_⟩
  · simp only [a10, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto]
    omega
  · simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, hto]
    omega

/-- Shared 4-step MAC loop proof unifying `p2Loop4Ops` (`isP2 = true`) and `p1Loop4Ops`. -/
private theorem execOpsPure_macLoop4_aux (isP2 : Bool) (fs : FastState) (dstW srcW : Nat)
    (ha0 : fs.getR .x10 = w32 dstW) (ha2 : fs.getR .x12 = w32 srcW)
    (hdstLo : 956 ≤ dstW) (hdstHi : dstW + 4 ≤ 1024)
    (hsrcHi : srcW + 4 ≤ 1024) (hdisj : dstW + 4 ≤ srcW ∨ srcW + 4 ≤ dstW) :
    let ops := if isP2 then p2Loop4Ops else p1Loop4Ops
    let fs' := execOpsPure ops fs
    let out4 :=
      [fs'.mem (a10 dstW), fs'.mem (a10 (dstW + 1)), fs'.mem (a10 (dstW + 2)),
        fs'.mem (a10 (dstW + 3))]
    let in4  :=
      [fs.mem (a10 dstW), fs.mem (a10 (dstW + 1)), fs.mem (a10 (dstW + 2)), fs.mem (a10 (dstW + 3))]
    let y4   :=
      [fs.mem (a10 srcW), fs.mem (a10 (srcW + 1)), fs.mem (a10 (srcW + 2)), fs.mem (a10 (srcW + 3))]
    opsReady ed25519_4core_scalar_s.imageBytes ops fs ∧
    limbs32Val out4 + 2 ^ 128 *
      limbs32Val [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7, fs'.getR .x26] =
      (if isP2 then limbs32Val in4 else 0) +
      limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * limbs32Val y4 ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
    fs'.getR .x3 = fs.getR .x3 ∧ fs'.getR .x4 = fs.getR .x4 ∧ fs'.getR .x10 = fs.getR .x10 ∧
    fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 4 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  have hImg := scalarS_imgBytes_le
  let stepOps (off : BitVec 32) (w0 w1 w2 w3 : SReg) : List FastOp :=
    if isP2 then p2StepOps off w0 w1 w2 w3 else p1StepOps off w0 w1 w2 w3
  have hOpsEq : (if isP2 then p2Loop4Ops else p1Loop4Ops) =
      stepOps 0#32 .x5 .x6 .x7 .x26 ++ stepOps 4#32 .x6 .x7 .x26 .x5 ++
      stepOps 8#32 .x7 .x26 .x5 .x6 ++ stepOps 12#32 .x26 .x5 .x6 .x7 := by cases isP2 <;> rfl
  have hStep (k : Nat) (w0 w1 w2 w3 : SReg) (s : FastState) (hperm : IsRot4 w0 w1 w2 w3)
      (hk : k < 4) (h10 : s.getR .x10 = w32 dstW) (h12 : s.getR .x12 = w32 srcW) :
      let off := w32 k
      let s' := execOpsPure (stepOps off w0 w1 w2 w3) s
      opsReady ed25519_4core_scalar_s.imageBytes (stepOps off w0 w1 w2 w3) s ∧
      (s'.mem (a10 (dstW + k))).toNat + 2 ^ 32 *
        limbs32Val [s'.getR w1, s'.getR w2, s'.getR w3, s'.getR w0] =
        (if isP2 then (s.mem (a10 (dstW + k))).toNat else 0) +
        limbs32Val [s.getR w0, s.getR w1, s.getR w2, s.getR w3] +
        limbs32Val [s.getR .x8, s.getR .x9, s.getR .x3, s.getR .x4] *
          (s.mem (a10 (srcW + k))).toNat ∧
      s'.getR .x2 = s.getR .x2 ∧ s'.getR .x8 = s.getR .x8 ∧ s'.getR .x9 = s.getR .x9 ∧
      s'.getR .x3 = s.getR .x3 ∧ s'.getR .x4 = s.getR .x4 ∧ s'.getR .x10 = s.getR .x10 ∧
      s'.getR .x11 = s.getR .x11 ∧ s'.getR .x12 = s.getR .x12 ∧ FifosEq s' s ∧
      (∀ a, a ≠ a10 (dstW + k) → s'.mem a = s.mem a) := by
    have hd := scalarS_word_addr_ok dstW k (by omega)
    have hs := scalarS_word_addr_ok srcW k (by omega)
    have hdt : (s.getR .x10 + w32 k).toNat = 4 * (dstW + k) := h10.symm ▸ hd.2.1
    have hst : (s.getR .x12 + w32 k).toNat = 4 * (srcW + k) := h12.symm ▸ hs.2.1
    cases isP2
    · have ⟨a, b, c, d, e, f, g, h, i, j, f0, f1, f2, f3, m⟩ :=
        execOpsPure_p1Step (w32 k) w0 w1 w2 w3 s hperm (by omega) (by omega) (h10.symm ▸ hd.2.2)
          (by omega) (h12.symm ▸ hs.2.2)
      exact ⟨a, by simpa [stepOps, h10, h12, hd.1, hs.1] using b, c, d, e, f, g, h, i, j,
        ⟨f0, f1, f2, f3⟩, by simpa [stepOps, h10, hd.1] using m⟩
    · have ⟨a, b, c, d, e, f, g, h, i, j, f0, f1, f2, f3, m⟩ :=
        execOpsPure_p2Step (w32 k) w0 w1 w2 w3 s hperm (by omega) (by omega) (h10.symm ▸ hd.2.2)
          (by omega) (h12.symm ▸ hs.2.2)
      exact ⟨a, by simpa [stepOps, h10, h12, hd.1, hs.1] using b, c, d, e, f, g, h, i, j,
        ⟨f0, f1, f2, f3⟩, by simpa [stepOps, h10, hd.1] using m⟩
  dsimp only
  rw [hOpsEq]
  simp only [execOpsPure_append, opsReady_append]
  let s1 := execOpsPure (stepOps 0#32 .x5 .x6 .x7 .x26) fs
  let s2 := execOpsPure (stepOps 4#32 .x6 .x7 .x26 .x5) s1
  let s3 := execOpsPure (stepOps 8#32 .x7 .x26 .x5 .x6) s2
  let s4 := execOpsPure (stepOps 12#32 .x26 .x5 .x6 .x7) s3
  have ⟨hr1, heq1, h1x2, h1x8, h1x9, h1x3, h1x4, h1x10, h1x11, h1x12, h1F, h1m⟩ :=
    hStep 0 .x5 .x6 .x7 .x26 fs (.inl rfl) (by decide) ha0 ha2
  have ⟨hr2, heq2, h2x2, h2x8, h2x9, h2x3, h2x4, h2x10, h2x11, h2x12, h2F, h2m⟩ :=
    hStep 1 .x6 .x7 .x26 .x5 s1 (.inr (.inl rfl)) (by decide) (h1x10.trans ha0) (h1x12.trans ha2)
  have ⟨hr3, heq3, h3x2, h3x8, h3x9, h3x3, h3x4, h3x10, h3x11, h3x12, h3F, h3m⟩ :=
    hStep 2 .x7 .x26 .x5 .x6 s2 (.inr (.inr (.inl rfl))) (by decide)
      (h2x10.trans (h1x10.trans ha0)) (h2x12.trans (h1x12.trans ha2))
  have ⟨hr4, heq4, h4x2, h4x8, h4x9, h4x3, h4x4, h4x10, h4x11, h4x12, h4F, h4m⟩ :=
    hStep 3 .x26 .x5 .x6 .x7 s3 (.inr (.inr (.inr rfl))) (by decide)
      (h3x10.trans (h2x10.trans (h1x10.trans ha0))) (h3x12.trans (h2x12.trans (h1x12.trans ha2)))
  have hF := h4F.trans (h3F.trans (h2F.trans h1F))
  refine ⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, ?_,
    by rw [h4x2, h3x2, h2x2, h1x2], by rw [h4x8, h3x8, h2x8, h1x8],
    by rw [h4x9, h3x9, h2x9, h1x9], by rw [h4x3, h3x3, h2x3, h1x3],
    by rw [h4x4, h3x4, h2x4, h1x4], by rw [h4x10, h3x10, h2x10, h1x10],
    by rw [h4x11, h3x11, h2x11, h1x11], by rw [h4x12, h3x12, h2x12, h1x12],
    hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, fun a ha => ?_⟩
  · simp only [Nat.add_zero] at heq1 h1m
    have hm1 (x : Nat) (hx : x < 1024) (hne : x ≠ dstW) : s1.mem (a10 x) = fs.mem (a10 x) :=
      h1m _ (bv10_ne hx (by omega) hne)
    have hm2 (x : Nat) (hx : x < 1024) (hne : x ≠ dstW + 1) : s2.mem (a10 x) = s1.mem (a10 x) :=
      h2m _ (bv10_ne hx (by omega) hne)
    have hm3 (x : Nat) (hx : x < 1024) (hne : x ≠ dstW + 2) : s3.mem (a10 x) = s2.mem (a10 x) :=
      h3m _ (bv10_ne hx (by omega) hne)
    have hm4 (x : Nat) (hx : x < 1024) (hne : x ≠ dstW + 3) : s4.mem (a10 x) = s3.mem (a10 x) :=
      h4m _ (bv10_ne hx (by omega) hne)
    change (s1.mem (a10 dstW)).toNat + 2 ^ 32 *
      limbs32Val [s1.getR .x6, s1.getR .x7, s1.getR .x26, s1.getR .x5] = _ at heq1
    change (s2.mem (a10 (dstW + 1))).toNat + 2 ^ 32 *
      limbs32Val [s2.getR .x7, s2.getR .x26, s2.getR .x5, s2.getR .x6] = _ at heq2
    change (s3.mem (a10 (dstW + 2))).toNat + 2 ^ 32 *
      limbs32Val [s3.getR .x26, s3.getR .x5, s3.getR .x6, s3.getR .x7] = _ at heq3
    change (s4.mem (a10 (dstW + 3))).toNat + 2 ^ 32 *
      limbs32Val [s4.getR .x5, s4.getR .x6, s4.getR .x7, s4.getR .x26] = _ at heq4
    rw [h1x8, h1x9, h1x3, h1x4, hm1 (dstW + 1) (by omega) (by omega),
      hm1 (srcW + 1) (by omega) (by omega)] at heq2
    rw [h2x8, h1x8, h2x9, h1x9, h2x3, h1x3, h2x4, h1x4,
      hm2 (dstW + 2) (by omega) (by omega), hm1 (dstW + 2) (by omega) (by omega),
      hm2 (srcW + 2) (by omega) (by omega), hm1 (srcW + 2) (by omega) (by omega)] at heq3
    rw [h3x8, h2x8, h1x8, h3x9, h2x9, h1x9, h3x3, h2x3, h1x3, h3x4, h2x4, h1x4,
      hm3 (dstW + 3) (by omega) (by omega), hm2 (dstW + 3) (by omega) (by omega),
        hm1 (dstW + 3) (by omega) (by omega),
      hm3 (srcW + 3) (by omega) (by omega), hm2 (srcW + 3) (by omega) (by omega),
        hm1 (srcW + 3) (by omega) (by omega)] at heq4
    change limbs32Val
      [s4.mem (a10 dstW), s4.mem (a10 (dstW + 1)), s4.mem (a10 (dstW + 2)),
        s4.mem (a10 (dstW + 3))] +
      2 ^ 128 * limbs32Val [s4.getR .x5, s4.getR .x6, s4.getR .x7, s4.getR .x26] = _
    rw [hm4 dstW (by omega) (by omega), hm3 dstW (by omega) (by omega),
      hm2 dstW (by omega) (by omega),
      hm4 (dstW + 1) (by omega) (by omega), hm3 (dstW + 1) (by omega) (by omega),
        hm4 (dstW + 2) (by omega) (by omega)]
    cases isP2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, limbs32Val] at heq1 heq2 heq3 heq4 ⊢
    · exact limbs4_p1_chain (B := 2 ^ 32) heq1 heq2 heq3 heq4
    · exact limbs4_mac_chain (B := 2 ^ 32) heq1 heq2 heq3 heq4
  · have hneA (k : Nat) (hk : k < 4) : a ≠ a10 (dstW + k) := by
      rintro rfl
      simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 2 ^ 10)] at ha
      omega
    rw [h4m a (hneA 3 (by decide)), h3m a (hneA 2 (by decide)), h2m a (hneA 1 (by decide)),
      h1m a (hneA 0 (by decide))]

/-- 4-step `P2_STEP` loop body (`p2Loop4Ops`, 140 pure ops): processes 4 consecutive words at `(a0,
a2)`. -/
theorem execOpsPure_p2Loop4 (fs : FastState) (dstW srcW : Nat)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * srcW))
    (hdstLo : 956 ≤ dstW) (hdstHi : dstW + 4 ≤ 1024)
    (hsrcHi : srcW + 4 ≤ 1024) (hdisj : dstW + 4 ≤ srcW ∨ srcW + 4 ≤ dstW) :
    let fs' := execOpsPure p2Loop4Ops fs
    let out4 := [fs'.mem (BitVec.ofNat 10 dstW), fs'.mem (BitVec.ofNat 10 (dstW + 1)),
                 fs'.mem (BitVec.ofNat 10 (dstW + 2)), fs'.mem (BitVec.ofNat 10 (dstW + 3))]
    let in4  := [fs.mem (BitVec.ofNat 10 dstW), fs.mem (BitVec.ofNat 10 (dstW + 1)),
                 fs.mem (BitVec.ofNat 10 (dstW + 2)), fs.mem (BitVec.ofNat 10 (dstW + 3))]
    let y4   := [fs.mem (BitVec.ofNat 10 srcW), fs.mem (BitVec.ofNat 10 (srcW + 1)),
                 fs.mem (BitVec.ofNat 10 (srcW + 2)), fs.mem (BitVec.ofNat 10 (srcW + 3))]
    opsReady ed25519_4core_scalar_s.imageBytes p2Loop4Ops fs ∧
    limbs32Val out4 + 2 ^ 128 * limbs32Val [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7,
      fs'.getR .x26] =
      limbs32Val in4 + limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * limbs32Val y4 ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
    fs'.getR .x3 = fs.getR .x3 ∧ fs'.getR .x4 = fs.getR .x4 ∧ fs'.getR .x10 = fs.getR .x10 ∧
    fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 4 ≤ a.toNat → fs'.mem a = fs.mem a) :=
  execOpsPure_macLoop4_aux true fs dstW srcW ha0 ha2 hdstLo hdstHi hsrcHi hdisj

/-- 4-step `P1_STEP` loop body (`p1Loop4Ops`, 124 pure ops): overwrites 4 consecutive words at `a0`.
-/
theorem execOpsPure_p1Loop4 (fs : FastState) (dstW srcW : Nat)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * srcW))
    (hdstLo : 956 ≤ dstW) (hdstHi : dstW + 4 ≤ 1024)
    (hsrcHi : srcW + 4 ≤ 1024) (hdisj : dstW + 4 ≤ srcW ∨ srcW + 4 ≤ dstW) :
    let fs' := execOpsPure p1Loop4Ops fs
    let out4 := [fs'.mem (BitVec.ofNat 10 dstW), fs'.mem (BitVec.ofNat 10 (dstW + 1)),
                 fs'.mem (BitVec.ofNat 10 (dstW + 2)), fs'.mem (BitVec.ofNat 10 (dstW + 3))]
    let y4   := [fs.mem (BitVec.ofNat 10 srcW), fs.mem (BitVec.ofNat 10 (srcW + 1)),
                 fs.mem (BitVec.ofNat 10 (srcW + 2)), fs.mem (BitVec.ofNat 10 (srcW + 3))]
    opsReady ed25519_4core_scalar_s.imageBytes p1Loop4Ops fs ∧
    limbs32Val out4 + 2 ^ 128 * limbs32Val [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7,
      fs'.getR .x26] =
      limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * limbs32Val y4 ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
    fs'.getR .x3 = fs.getR .x3 ∧ fs'.getR .x4 = fs.getR .x4 ∧ fs'.getR .x10 = fs.getR .x10 ∧
    fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 4 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using
    execOpsPure_macLoop4_aux false fs dstW srcW ha0 ha2 hdstLo hdstHi hsrcHi hdisj

/-- Phase 2 (`p2Q1Ops`): computes `q1 = T >> 252` into `160..191(sp)` (words `996..1003`). -/
theorem execOpsPure_p2Q1 (fs : FastState) (hsp : fs.getR .x2 = 0x00000ef0#32)
    (hT : limbs32Val ((List.range 12).map (fun i => fs.mem (BitVec.ofNat 10 (956 + i))) ++
        [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26]) < 2 ^ 508) :
    let fs' := execOpsPure p2Q1Ops fs
    opsReady ed25519_4core_scalar_s.imageBytes p2Q1Ops fs ∧
    limbs32Val ((List.range 8).map fun i => fs'.mem (BitVec.ofNat 10 (996 + i))) =
      limbs32Val ((List.range 12).map (fun i => fs.mem (BitVec.ofNat 10 (956 + i))) ++
        [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26]) / 2 ^ 252 ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < 996 ∨ 1004 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  have hMemStep (idx : Nat) (s : FastState) (hidx : idx < 4) (hsp' : s.getR .x2 = 0x00000ef0#32) :
      let s' := execOpsPure (q1MemStepOps idx) s
      opsReady ed25519_4core_scalar_s.imageBytes (q1MemStepOps idx) s ∧
      s'.mem (a10 (996 + idx)) = (s.mem (a10 (964 + idx)) <<< 4) ||| s.getR .x8 ∧
      s'.getR .x8 = s.mem (a10 (964 + idx)) >>> 28 ∧
      RegsFrame [.x8, .x13, .x14] s' s ∧ (∀ a, a ≠ a10 (996 + idx) → s'.mem a = s.mem a) ∧
        FifosEq s' s := by
    have h1 := stack_addr_eq (8 + idx) (by omega)
    have h2 := stack_addr_eq (40 + idx) (by omega)
    have hok1 := stack_addr_ok (8 + idx) (by omega)
    have hok2 := stack_addr_ok (40 + idx) (by omega)
    refine ⟨?_, ?_, ?_, execOpsPure_getR_frame _ s _ rfl, ?_, execOpsPure_fifos_of_noFifo _ s rfl⟩
    all_goals
      dsimp only [q1MemStepOps, execOpsPure, execOpPure, opsReady, fastOpReady]
      simp only [show 32 + 4 * idx = 4 * (8 + idx) by omega,
        show 160 + 4 * idx = 4 * (40 + idx) by omega,
        getR_setR_ite, getR_writeMem, mem_setR, mem_writeMem_ite, reduceCtorEq, ↓reduceIte,
        hsp', h1, h2, show 956 + (8 + idx) = 964 + idx by
          omega, show 956 + (40 + idx) = 996 + idx by omega]
    · exact ⟨⟨hok1.2.1, hok1.2.2⟩, trivial, trivial, hok2, trivial, trivial⟩
    · intro a ha
      simp [ha]
  have hRegStep (k : Nat) (reg : SReg) (s : FastState) (hk : k < 4) (h8 : reg ≠ .x8)
    (h14 : reg ≠ .x14)
      (hsp' : s.getR .x2 = 0x00000ef0#32) :
      let s' := execOpsPure (q1RegStepOps (176 + 4 * k) reg) s
      opsReady ed25519_4core_scalar_s.imageBytes (q1RegStepOps (176 + 4 * k) reg) s ∧
      s'.mem (a10 (1000 + k)) = (s.getR reg <<< 4) ||| s.getR .x8 ∧
      s'.getR .x8 = s.getR reg >>> 28 ∧
      RegsFrame [.x8, .x14] s' s ∧ (∀ a, a ≠ a10 (1000 + k) → s'.mem a = s.mem a) ∧
        FifosEq s' s := by
    have h2 := stack_addr_eq (44 + k) (by omega)
    have hok2 := stack_addr_ok (44 + k) (by omega)
    refine ⟨?_, ?_, ?_, execOpsPure_getR_frame _ s _ rfl, ?_, execOpsPure_fifos_of_noFifo _ s rfl⟩
    all_goals
      dsimp only [q1RegStepOps, execOpsPure, execOpPure, opsReady, fastOpReady]
      simp only [show 176 + 4 * k = 4 * (44 + k) by omega, getR_setR_ite, getR_writeMem, mem_setR,
        mem_writeMem_ite, reduceCtorEq, ↓reduceIte, h14.symm, hsp', h2,
          show 956 + (44 + k) = 1000 + k by omega]
    · exact ⟨trivial, trivial, hok2, trivial, trivial⟩
    · intro a ha
      simp [ha]
  dsimp only [p2Q1Ops]
  simp only [execOpsPure_append, opsReady_append]
  let s0 := execOpsPure [.lw .x15 .x2 28#32, .srli .x8 .x15 28] fs
  let s1 := execOpsPure (q1MemStepOps 0) s0
  let s2 := execOpsPure (q1MemStepOps 1) s1
  let s3 := execOpsPure (q1MemStepOps 2) s2
  let s4 := execOpsPure (q1MemStepOps 3) s3
  let s5 := execOpsPure (q1RegStepOps 176 .x5) s4
  let s6 := execOpsPure (q1RegStepOps 180 .x6) s5
  let s7 := execOpsPure (q1RegStepOps 184 .x7) s6
  let s8 := execOpsPure [.slli .x14 .x26 4, .or_ .x14 .x14 .x8, .sw .x14 .x2 188#32] s7
  have h0R : opsReady ed25519_4core_scalar_s.imageBytes
    [.lw .x15 .x2 28#32, .srli .x8 .x15 28] fs := by
    simp only [opsReady, fastOpReady, hsp]
    decide
  have h0_x8 : s0.getR .x8 = fs.mem (a10 963) >>> 28 := by
    dsimp only [s0, execOpsPure, execOpPure]
    simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hsp]
    rfl
  have h0_keep : RegsFrame [.x8, .x15] s0 fs := execOpsPure_getR_frame _ fs _ rfl
  have h0_mem : s0.mem = fs.mem := execOpsPure_mem_of_noMem _ fs rfl
  have h0_F : FifosEq s0 fs := execOpsPure_fifos_of_noFifo _ fs rfl
  have ⟨hr1, hm1s, h1x8, hk1, hm1o, h1F⟩ :=
    hMemStep 0 s0 (by decide) ((h0_keep .x2 (by decide)).trans hsp)
  have h1sp : s1.getR .x2 = 0x00000ef0#32 :=
    (hk1 .x2 (by decide)).trans ((h0_keep .x2 (by decide)).trans hsp)
  have ⟨hr2, hm2s, h2x8, hk2, hm2o, h2F⟩ := hMemStep 1 s1 (by decide) h1sp
  have h2sp : s2.getR .x2 = 0x00000ef0#32 := (hk2 .x2 (by decide)).trans h1sp
  have ⟨hr3, hm3s, h3x8, hk3, hm3o, h3F⟩ := hMemStep 2 s2 (by decide) h2sp
  have h3sp : s3.getR .x2 = 0x00000ef0#32 := (hk3 .x2 (by decide)).trans h2sp
  have ⟨hr4, hm4s, h4x8, hk4, hm4o, h4F⟩ := hMemStep 3 s3 (by decide) h3sp
  have h4sp : s4.getR .x2 = 0x00000ef0#32 := (hk4 .x2 (by decide)).trans h3sp
  have ⟨hr5, hm5s, h5x8, hk5, hm5o, h5F⟩ :=
    hRegStep 0 .x5 s4 (by decide) (by decide) (by decide) h4sp
  have h5sp : s5.getR .x2 = 0x00000ef0#32 := (hk5 .x2 (by decide)).trans h4sp
  have ⟨hr6, hm6s, h6x8, hk6, hm6o, h6F⟩ :=
    hRegStep 1 .x6 s5 (by decide) (by decide) (by decide) h5sp
  have h6sp : s6.getR .x2 = 0x00000ef0#32 := (hk6 .x2 (by decide)).trans h5sp
  have ⟨hr7, hm7s, h7x8, hk7, hm7o, h7F⟩ :=
    hRegStep 2 .x7 s6 (by decide) (by decide) (by decide) h6sp
  have h7sp : s7.getR .x2 = 0x00000ef0#32 := (hk7 .x2 (by decide)).trans h6sp
  have hLast3 (s : FastState) (hs2 : s.getR .x2 = 0x00000ef0#32) :
      let s' := execOpsPure [.slli .x14 .x26 4, .or_ .x14 .x14 .x8, .sw .x14 .x2 188#32] s
      opsReady ed25519_4core_scalar_s.imageBytes
        [.slli .x14 .x26 4, .or_ .x14 .x14 .x8, .sw .x14 .x2 188#32] s ∧
      s'.getR .x2 = 0x00000ef0#32 ∧ s'.mem (a10 1003) = (s.getR .x26 <<< 4) ||| s.getR .x8 ∧
      (∀ a, a ≠ a10 1003 → s'.mem a = s.mem a) ∧ FifosEq s' s := by
    refine ⟨?_, ?_, ?_, ?_, execOpsPure_fifos_of_noFifo _ s rfl⟩
    all_goals
      dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady]
      simp only [getR_writeMem, getR_setR_ite, mem_setR, mem_writeMem_ite, reduceCtorEq,
        ↓reduceIte, hs2,
        show (0x00000ef0#32 + 188#32).extractLsb' 2 10 = a10 1003 from rfl]
    · decide
    · intro a ha
      simp [ha]
  have ⟨h8R, h8sp, h8ms, h8mo, h8F⟩ := hLast3 s7 h7sp
  have hAllF :=
    h8F.trans
      (h7F.trans (h6F.trans (h5F.trans (h4F.trans (h3F.trans (h2F.trans (h1F.trans h0_F)))))))
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0R, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩, h8R⟩, ?_, h8sp,
    hAllF.1, hAllF.2.1, hAllF.2.2.1, hAllF.2.2.2, fun a ha => ?_⟩
  · have hq0 : s8.mem (a10 996) = (fs.mem (a10 964) <<< 4) ||| (fs.mem (a10 963) >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6o _ (by decide), hm5o _ (by decide),
        hm4o _ (by decide), hm3o _ (by decide), hm2o _ (by decide), hm1s, h0_mem, h0_x8]
    have hq1 : s8.mem (a10 997) = (fs.mem (a10 965) <<< 4) ||| (fs.mem (a10 964) >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6o _ (by decide), hm5o _ (by decide),
        hm4o _ (by decide), hm3o _ (by decide), hm2s, hm1o _ (by decide), h1x8, h0_mem]
    have hq2 : s8.mem (a10 998) = (fs.mem (a10 966) <<< 4) ||| (fs.mem (a10 965) >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6o _ (by decide), hm5o _ (by decide),
        hm4o _ (by decide), hm3s, hm2o _ (by decide), hm1o _ (by decide), h2x8, hm1o _ (by decide),
          h0_mem]
    have hq3 : s8.mem (a10 999) = (fs.mem (a10 967) <<< 4) ||| (fs.mem (a10 966) >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6o _ (by decide), hm5o _ (by decide),
        hm4s, hm3o _ (by decide), hm2o _ (by decide), hm1o _ (by decide), h3x8, hm2o _ (by decide),
          hm1o _ (by decide), h0_mem]
    have h4k : RegsFrame [.x8, .x13, .x14, .x15] s4 fs := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hk4 r (by simp [hr.1, hr.2.1, hr.2.2.1]), hk3 r (by simp [hr.1, hr.2.1, hr.2.2.1]),
        hk2 r (by simp [hr.1, hr.2.1, hr.2.2.1]), hk1 r (by simp [hr.1, hr.2.1, hr.2.2.1]),
        h0_keep r (by simp [hr.1, hr.2.2.2])]
    have h4x5 : s4.getR .x5 = fs.getR .x5 := h4k .x5 (by decide)
    have h5x6 : s5.getR .x6 = fs.getR .x6 := (hk5 .x6 (by decide)).trans (h4k .x6 (by decide))
    have h6x7 : s6.getR .x7 = fs.getR .x7 :=
      (hk6 .x7 (by decide)).trans ((hk5 .x7 (by decide)).trans (h4k .x7 (by decide)))
    have h7x26 : s7.getR .x26 = fs.getR .x26 :=
      (hk7 .x26 (by decide)).trans
        ((hk6 .x26 (by decide)).trans ((hk5 .x26 (by decide)).trans (h4k .x26 (by decide))))
    have hq4 : s8.mem (a10 1000) = (fs.getR .x5 <<< 4) ||| (fs.mem (a10 967) >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6o _ (by decide), hm5s, h4x5, h4x8,
        hm3o _ (by decide), hm2o _ (by decide), hm1o _ (by decide), h0_mem]
    have hq5 : s8.mem (a10 1001) = (fs.getR .x6 <<< 4) ||| (fs.getR .x5 >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6s, h5x6, h5x8, h4x5]
    have hq6 : s8.mem (a10 1002) = (fs.getR .x7 <<< 4) ||| (fs.getR .x6 >>> 28) := by
      rw [h8mo _ (by decide), hm7s, h6x7, h6x8, h5x6]
    have hq7 : s8.mem (a10 1003) = (fs.getR .x26 <<< 4) ||| (fs.getR .x7 >>> 28) := by
      rw [h8ms, h7x26, h7x8, h6x7]
    have ht15 : (fs.getR .x26).toNat < 2 ^ 28 := by
      have hsp15 := limbs32Val_append ((List.range 12).map (fun i => fs.mem (a10 (956 + i))) ++
        [fs.getR .x5, fs.getR .x6, fs.getR .x7]) [fs.getR .x26]
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
        List.length_map, List.length_range, List.length_cons, List.length_nil, limbs32Val,
        Nat.mul_zero, Nat.add_zero] at hsp15
      have hle : 2 ^ (32 * 15) * (fs.getR .x26).toNat < 2 ^ (32 * 15) * 2 ^ 28 := by
        rw [← Nat.pow_add]
        exact Nat.lt_of_le_of_lt (hsp15 ▸ Nat.le_add_left _ _) hT
      exact Nat.lt_of_mul_lt_mul_left hle
    change limbs32Val [s8.mem (a10 996), s8.mem (a10 997), s8.mem (a10 998), s8.mem (a10 999),
      s8.mem (a10 1000), s8.mem (a10 1001), s8.mem (a10 1002), s8.mem (a10 1003)] = _
    exact limbs8_shr252_exact (fs.mem (a10 956)) (fs.mem (a10 957)) (fs.mem (a10 958))
      (fs.mem (a10 959))
      (fs.mem (a10 960)) (fs.mem (a10 961)) (fs.mem (a10 962)) (fs.mem (a10 963))
      (fs.mem (a10 964)) (fs.mem (a10 965)) (fs.mem (a10 966)) (fs.mem (a10 967))
      (fs.getR .x5) (fs.getR .x6) (fs.getR .x7) (fs.getR .x26) _ _ _ _ _ _ _ _ ht15
      (hq0 ▸ bv32_shl4_or_shr28 _ _) (hq1 ▸ bv32_shl4_or_shr28 _ _)
      (hq2 ▸ bv32_shl4_or_shr28 _ _) (hq3 ▸ bv32_shl4_or_shr28 _ _)
      (hq4 ▸ bv32_shl4_or_shr28 _ _) (hq5 ▸ bv32_shl4_or_shr28 _ _)
      (hq6 ▸ bv32_shl4_or_shr28 _ _) (hq7 ▸ bv32_shl4_or_shr28 _ _)
  · have hne (k : Nat) (hk : k < 8) : a ≠ a10 (996 + k) := fun he => by
      subst he
      simp only [a10, BitVec.toNat_ofNat] at ha
      omega
    rw [h8mo a (hne 7 (by decide)), hm7o a (hne 6 (by decide)), hm6o a (hne 5 (by decide)),
      hm5o a (hne 4 (by decide)), hm4o a (hne 3 (by decide)), hm3o a (hne 2 (by decide)),
      hm2o a (hne 1 (by decide)), hm1o a (hne 0 (by decide)), h0_mem]

/-! ## 3. Phases 1/3 Setup, Sparse Barrett Quotient (`qLo`/`qHi`), `q*L`, `T-P`, Epilogue -/

theorem execOpsPure_p1aSet (fs : FastState) (hsp : fs.getR .x2 = 0x00000ef0#32) :
    let fs' := execOpsPure p1aSetOps fs
    opsReady ed25519_4core_scalar_s.imageBytes p1aSetOps fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.getR .x8 = fs.mem (BitVec.ofNat 10 996) ∧ fs'.getR .x9 = fs.mem (BitVec.ofNat 10 997) ∧
    fs'.getR .x3 = fs.mem (BitVec.ofNat 10 998) ∧ fs'.getR .x4 = fs.mem (BitVec.ofNat 10 999) ∧
    fs'.getR .x5 = 0#32 ∧ fs'.getR .x6 = 0#32 ∧ fs'.getR .x7 = 0#32 ∧ fs'.getR .x26 = 0#32 ∧
    fs'.getR .x10 = 0x00000ef0#32 ∧ fs'.getR .x12 = 0x00000fb0#32 ∧ fs'.getR .x11 = 0x00000fd0#32 ∧
    fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  dsimp only [p1aSetOps, execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_x0, hsp, mem_setR,
    f0_setR, f1_setR, f2_setR, f3_setR]
  refine ⟨by decide, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    trivial, trivial, trivial, trivial, trivial⟩

private theorem execOpsPure_store4 (fs : FastState) (baseW : Nat)
    (hlo : 956 ≤ baseW) (hhi : baseW + 4 ≤ 1024) (ha0 : fs.getR .x10 = w32 baseW) :
    let ops := [.sw .x5 .x10 0#32, .sw .x6 .x10 4#32, .sw .x7 .x10 8#32, .sw .x26 .x10 12#32]
    let fs' := execOpsPure ops fs
    opsReady ed25519_4core_scalar_s.imageBytes ops fs ∧ (∀ r, fs'.getR r = fs.getR r) ∧
    fs'.mem (a10 baseW) = fs.getR .x5 ∧ fs'.mem (a10 (baseW + 1)) = fs.getR .x6 ∧
    fs'.mem (a10 (baseW + 2)) = fs.getR .x7 ∧ fs'.mem (a10 (baseW + 3)) = fs.getR .x26 ∧
    (∀ a : BitVec 10, a.toNat < baseW ∨ baseW + 4 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hImg := scalarS_imgBytes_le
  have h0 := scalarS_word_addr_ok baseW 0 (by omega)
  have h1 := scalarS_word_addr_ok baseW 1 (by omega)
  have h2 := scalarS_word_addr_ok baseW 2 (by omega)
  have h3 := scalarS_word_addr_ok baseW 3 (by omega)
  have h0e : (w32 baseW + 0#32).extractLsb' 2 10 = a10 baseW := by
    simpa only [Nat.add_zero] using h0.1
  dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_writeMem, ha0, mem_writeMem_ite, h0e, h1.1, h2.1, h3.1,
    h0.2.1, h1.2.1, h2.2.1, h3.2.1, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem]
  have hne (k j : Nat) (hk : k < 4) (hj : j < 4) (h : k ≠ j) : a10 (baseW + k) ≠ a10 (baseW + j) :=
    bv10_ne (by omega) (by omega) (by omega)
  have hne0 (j : Nat) (hj : 1 ≤ j) (hj4 : j < 4) : a10 baseW ≠ a10 (baseW + j) :=
    bv10_ne (by omega) (by omega) (by omega)
  refine ⟨⟨⟨by omega, by omega, h0.2.2⟩, ⟨by omega, by omega, h1.2.2⟩,
      ⟨by omega, by omega, h2.2.2⟩, ⟨by omega, by omega, h3.2.2⟩, trivial⟩,
    fun _ => trivial,
    by simp [hne0 3 (by decide) (by decide), hne0 2 (by decide) (by decide),
      hne0 1 (by decide) (by decide)],
    by simp [hne 1 3 (by decide) (by decide) (by decide),
      hne 1 2 (by decide) (by decide) (by decide)],
    by simp [hne 2 3 (by decide) (by decide) (by decide)],
    by simp, fun a ha => ?_, trivial, trivial, trivial, trivial⟩
  have hna (k : Nat) (hk : k < 4) : a ≠ a10 (baseW + k) := by
    rintro rfl
    simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : baseW + k < 2 ^ 10)] at ha
    omega
  simp only [hna 3 (by decide), hna 2 (by decide), hna 1 (by decide),
    show a ≠ a10 baseW from by simpa using hna 0 (by decide), ↓reduceIte]

theorem execOpsPure_p1bSet (fs : FastState)
    (hsp : fs.getR .x2 = 0x00000ef0#32) (ha0 : fs.getR .x10 = 0x00000f10#32) :
    let fs' := execOpsPure p1bSetOps fs
    opsReady ed25519_4core_scalar_s.imageBytes p1bSetOps fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.getR .x8 = fs.mem (BitVec.ofNat 10 1000) ∧ fs'.getR .x9 = fs.mem (BitVec.ofNat 10 1001) ∧
    fs'.getR .x3 = fs.mem (BitVec.ofNat 10 1002) ∧ fs'.getR .x4 = fs.mem (BitVec.ofNat 10 1003) ∧
    fs'.getR .x5 = 0#32 ∧ fs'.getR .x6 = 0#32 ∧ fs'.getR .x7 = 0#32 ∧ fs'.getR .x26 = 0#32 ∧
    fs'.getR .x10 = 0x00000f00#32 ∧ fs'.getR .x12 = 0x00000fb0#32 ∧ fs'.getR .x11 = 0x00000fd0#32 ∧
    fs'.mem (BitVec.ofNat 10 964) = fs.getR .x5 ∧ fs'.mem (BitVec.ofNat 10 965) = fs.getR .x6 ∧
    fs'.mem (BitVec.ofNat 10 966) = fs.getR .x7 ∧ fs'.mem (BitVec.ofNat 10 967) = fs.getR .x26 ∧
    (∀ a : BitVec 10, a.toNat < 964 ∨ 968 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hspSplit : p1bSetOps =
      [.sw .x5 .x10 0#32, .sw .x6 .x10 4#32, .sw .x7 .x10 8#32, .sw .x26 .x10 12#32] ++
      [.lw .x8 .x2 176#32, .lw .x9 .x2 180#32, .lw .x3 .x2 184#32, .lw .x4 .x2 188#32,
       .addi .x5 .x0 0#32, .addi .x6 .x0 0#32, .addi .x7 .x0 0#32, .addi .x26 .x0 0#32,
       .addi .x10 .x2 16#32, .addi .x12 .x2 192#32, .addi .x11 .x12 32#32] := rfl
  rw [hspSplit, execOpsPure_append, opsReady_append]
  have ⟨hr1, hk1, hm4, hm5, hm6, hm7, hmo, hf10, hf11, hf12, hf13⟩ :=
    execOpsPure_store4 fs 964 (by decide) (by decide) ha0
  obtain ⟨sm, hsm⟩ : ∃ s, s =
      execOpsPure [.sw .x5 .x10 0#32, .sw .x6 .x10 4#32, .sw .x7 .x10 8#32,
        .sw .x26 .x10 12#32] fs := ⟨_, rfl⟩
  rw [← hsm] at hk1 hm4 hm5 hm6 hm7 hmo hf10 hf11 hf12 hf13 ⊢
  have hsp1 : sm.getR .x2 = 0x00000ef0#32 := (hk1 .x2).trans hsp
  dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_x0, hsp1, mem_setR,
    f0_setR, f1_setR, f2_setR, f3_setR]
  exact ⟨⟨hr1, by decide⟩, trivial,
    hmo _ (by decide), hmo _ (by decide), hmo _ (by decide), hmo _ (by decide),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm4, hm5, hm6, hm7, hmo, hf10, hf11, hf12, hf13⟩

theorem execOpsPure_p3Set (fs : FastState) (hsp : fs.getR .x2 = 0x00000ef0#32) :
    let fs' := execOpsPure p3SetOps fs
    opsReady ed25519_4core_scalar_s.imageBytes p3SetOps fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.getR .x8 = fs.mem (BitVec.ofNat 10 945) ∧ fs'.getR .x9 = fs.mem (BitVec.ofNat 10 946) ∧
    fs'.getR .x3 = fs.mem (BitVec.ofNat 10 947) ∧ fs'.getR .x4 = fs.mem (BitVec.ofNat 10 948) ∧
    fs'.getR .x5 = 0#32 ∧ fs'.getR .x6 = 0#32 ∧ fs'.getR .x7 = 0#32 ∧ fs'.getR .x26 = 0#32 ∧
    fs'.getR .x10 = 0x00000f30#32 ∧ fs'.getR .x12 = 0x00000f90#32 ∧ fs'.getR .x11 = 0x00000fb0#32 ∧
    fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  dsimp only [p3SetOps, execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_x0, hsp, mem_setR,
    f0_setR, f1_setR, f2_setR, f3_setR]
  exact ⟨by decide, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    trivial, trivial, trivial, trivial, trivial⟩

theorem execOpsPure_p3Store (fs : FastState) (ha0 : fs.getR .x10 = 0x00000f50#32) :
    let fs' := execOpsPure p3StoreOps fs
    opsReady ed25519_4core_scalar_s.imageBytes p3StoreOps fs ∧
    (∀ r, fs'.getR r = fs.getR r) ∧
    fs'.mem (BitVec.ofNat 10 980) = fs.getR .x5 ∧ fs'.mem (BitVec.ofNat 10 981) = fs.getR .x6 ∧
    fs'.mem (BitVec.ofNat 10 982) = fs.getR .x7 ∧ fs'.mem (BitVec.ofNat 10 983) = fs.getR .x26 ∧
    (∀ a : BitVec 10, a.toNat < 980 ∨ 984 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 :=
  execOpsPure_store4 fs 980 (by decide) (by decide) ha0

/-- Phase 3b-low (`qLoOps`): computes exact 1-bit borrow `t0 ∈ {0, 1}` of
`M[4..7] - (q1[0..3] << 1)` and leaves `a4 = q1[3]`. -/
theorem execOpsPure_qLo (fs : FastState) (hsp : fs.getR .x2 = 0x00000ef0#32) :
    let fs' := execOpsPure qLoOps fs
    let m47 := [fs.mem (BitVec.ofNat 10 976), fs.mem (BitVec.ofNat 10 977),
                fs.mem (BitVec.ofNat 10 978), fs.mem (BitVec.ofNat 10 979)]
    let q03 := [fs.mem (BitVec.ofNat 10 996), fs.mem (BitVec.ofNat 10 997),
                fs.mem (BitVec.ofNat 10 998), fs.mem (BitVec.ofNat 10 999)]
    opsReady ed25519_4core_scalar_s.imageBytes qLoOps fs ∧
    (fs'.getR .x5 = 0#32 ∨ fs'.getR .x5 = 1#32) ∧
    (∃ rem : Nat, rem < 2 ^ 128 ∧
      rem + (limbs32Val q03 * 2) % 2 ^ 128 = limbs32Val m47 + (fs'.getR .x5).toNat * 2 ^ 128) ∧
    fs'.getR .x14 = fs.mem (BitVec.ofNat 10 999) ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hStep (idx : Nat) (s : FastState) (hidx : idx ∈ [1, 2, 3])
      (hspS : s.getR .x2 = 0x00000ef0#32) (hb : s.getR .x5 = 0#32 ∨ s.getR .x5 = 1#32) :
      let s' := execOpsPure (qLoStepOps idx) s
      let sub := (s.mem (a10 (996 + idx)) <<< 1) ||| (s.getR .x14 >>> 31)
      let x := s.mem (a10 (976 + idx))
      opsReady ed25519_4core_scalar_s.imageBytes (qLoStepOps idx) s ∧
      (s'.getR .x5 = 0#32 ∨ s'.getR .x5 = 1#32) ∧
      ((x - sub - s.getR .x5).toNat + sub.toNat + (s.getR .x5).toNat =
        x.toNat + (s'.getR .x5).toNat * 2 ^ 32) ∧
      s'.getR .x14 = s.mem (a10 (996 + idx)) ∧ s'.getR .x2 = 0x00000ef0#32 ∧
      s'.mem = s.mem ∧ FifosEq s' s := by
    have hIdxLt : idx < 4 := by
      simp at hidx
      omega
    have ha (b : Nat) (hb : b + idx < 68) :
        (0x00000ef0#32 + BitVec.ofNat 32 (4 * b + 4 * idx)).extractLsb' 2 10 =
          a10 (956 + b + idx) := by
      simpa only [show 4 * b + 4 * idx = 4 * (b + idx) by omega, Nat.add_assoc] using stack_addr_eq
        (b + idx) hb
    have hokM := stack_addr_ok (20 + idx) (by omega)
    rw [show 4 * (20 + idx) = 80 + 4 * idx by omega] at hokM
    have hokQ := stack_addr_ok (40 + idx) (by omega)
    rw [show 4 * (40 + idx) = 160 + 4 * idx by omega] at hokQ
    refine ⟨?_, ?_, ?_, ?_, ?_, execOpsPure_mem_of_noMem _ s rfl,
      execOpsPure_fifos_of_noFifo _ s rfl⟩
    all_goals
      dsimp only [qLoStepOps, execOpsPure, execOpPure, opsReady, fastOpReady]
      simp only [getR_setR_ite, mem_setR, reduceCtorEq, ↓reduceIte, hspS, ha 20 (by omega),
        ha 40 (by omega), BitVec.add_zero]
    · exact ⟨⟨hokM.2.1, hokM.2.2⟩, ⟨hokQ.2.1, hokQ.2.2⟩, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩
    · exact (bv32_sub2_borrow _ _ _ hb).1
    · exact (bv32_sub2_borrow _ _ _ hb).2
  dsimp only [qLoOps]
  rw [execOpsPure_append, execOpsPure_append, execOpsPure_append, opsReady_append, opsReady_append,
    opsReady_append]
  let s0 :=
    execOpsPure [.lw .x13 .x2 80#32, .lw .x14 .x2 160#32, .slli .x15 .x14 1, .sltu .x5 .x13 .x15] fs
  let s1 := execOpsPure (qLoStepOps 1) s0
  let s2 := execOpsPure (qLoStepOps 2) s1
  let s3 := execOpsPure (qLoStepOps 3) s2
  have h0P : opsReady ed25519_4core_scalar_s.imageBytes
    [.lw .x13 .x2 80#32, .lw .x14 .x2 160#32, .slli .x15 .x14 1, .sltu .x5 .x13 .x15] fs ∧
      (s0.getR .x5 = 0#32 ∨ s0.getR .x5 = 1#32) ∧
      ((fs.mem (a10 976) - (fs.mem (a10 996) <<< 1)).toNat + (fs.mem (a10 996) <<< 1).toNat =
        (fs.mem (a10 976)).toNat + (s0.getR .x5).toNat * 2 ^ 32) ∧
      s0.getR .x14 = fs.mem (a10 996) ∧ s0.getR .x2 = 0x00000ef0#32 ∧ s0.mem = fs.mem ∧
        FifosEq s0 fs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, execOpsPure_mem_of_noMem _ fs rfl,
      execOpsPure_fifos_of_noFifo _ fs rfl⟩
    all_goals
      dsimp only [s0, execOpsPure, execOpPure, opsReady, fastOpReady]
      simp only [getR_setR_ite, mem_setR, reduceCtorEq, ↓reduceIte, hsp,
        show (0x00000ef0#32 + 80#32).extractLsb' 2 10 = a10 976 from rfl,
        show (0x00000ef0#32 + 160#32).extractLsb' 2 10 = a10 996 from rfl]
    · decide
    · split <;> simp
    · have h := bv32_sub_borrow (fs.mem (a10 976)) (fs.mem (a10 996) <<< 1)
      by_cases c : fs.mem (a10 976) < fs.mem (a10 996) <<< 1 <;>
        ( simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢
          omega )
  have ⟨hr0, hb0, heq0, h014, h0sp, h0m, h0F⟩ := h0P
  have ⟨hr1, hb1, heq1, h114, h1sp, h1m, h1F⟩ := hStep 1 s0 (by simp) h0sp hb0
  have ⟨hr2, hb2, heq2, h214, h2sp, h2m, h2F⟩ := hStep 2 s1 (by simp) h1sp hb1
  have ⟨hr3, hb3, heq3, h314, h3sp, h3m, h3F⟩ := hStep 3 s2 (by simp) h2sp hb2
  have hF := h3F.trans (h2F.trans (h1F.trans h0F))
  refine ⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩, hb3, ?_, h314.trans (by rw [h2m, h1m, h0m]), h3sp,
    h3m.trans (h2m.trans (h1m.trans h0m)), hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩
  change _ + _ + (s0.getR .x5).toNat = _ + (s1.getR .x5).toNat * 2 ^ 32 at heq1
  change _ + _ + (s1.getR .x5).toNat = _ + (s2.getR .x5).toNat * 2 ^ 32 at heq2
  change _ + _ + (s2.getR .x5).toNat = _ + (s3.getR .x5).toNat * 2 ^ 32 at heq3
  rw [h0m, h014] at heq1
  rw [h1m, h0m, h114, h0m] at heq2
  rw [h2m, h1m, h0m, h214, h1m, h0m] at heq3
  let q (i : Nat) := fs.mem (a10 (996 + i))
  let sub0 := q 0 <<< 1
  let sub1 := (q 1 <<< 1) ||| (q 0 >>> 31)
  let sub2 := (q 2 <<< 1) ||| (q 1 >>> 31)
  let sub3 := (q 3 <<< 1) ||| (q 2 >>> 31)
  have hch := limbs4_sub_chain (B := 2 ^ 32) heq0 heq1 heq2 heq3
  have hsubEq : limbs32Val [sub0, sub1, sub2, sub3] =
    (limbs32Val [q 0, q 1, q 2, q 3] * 2) % 2 ^ 128 := by
    have hs0 : sub0.toNat = ((q 0).toNat % 2 ^ 31) * 2 := by
      simpa [sub0, show (0#32 : BitVec 32) >>> 31 = 0#32 from rfl] using bv32_shl1_or_shr31 0#32
        (q 0)
    have hlt : limbs32Val [sub0, sub1, sub2, sub3] < 2 ^ 128 := by
      simpa using limbs32Val_lt [sub0, sub1, sub2, sub3]
    have hfull : limbs32Val [q 0, q 1, q 2, q 3] * 2 =
        limbs32Val [sub0, sub1, sub2, sub3] + ((q 3).toNat / 2 ^ 31) * 2 ^ 128 := by
      have d0 := Nat.div_add_mod (q 0).toNat (2 ^ 31)
      have d1 := Nat.div_add_mod (q 1).toNat (2 ^ 31)
      have d2 := Nat.div_add_mod (q 2).toNat (2 ^ 31)
      have d3 := Nat.div_add_mod (q 3).toNat (2 ^ 31)
      dsimp only [limbs32Val]
      rw [hs0, bv32_shl1_or_shr31 (q 0) (q 1), bv32_shl1_or_shr31 (q 1) (q 2),
        bv32_shl1_or_shr31 (q 2) (q 3)]
      omega
    rw [hfull, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  refine ⟨limbs32Val [fs.mem (a10 976) - sub0, fs.mem (a10 977) - sub1 - s0.getR .x5,
      fs.mem (a10 978) - sub2 - s1.getR .x5, fs.mem (a10 979) - sub3 - s2.getR .x5],
    by simpa using limbs32Val_lt [fs.mem (a10 976) - sub0, fs.mem (a10 977) - sub1 - s0.getR .x5,
      fs.mem (a10 978) - sub2 - s1.getR .x5, fs.mem (a10 979) - sub3 - s2.getR .x5],
    by
      rw [← hsubEq]
      dsimp only [limbs32Val]
      exact hch⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
