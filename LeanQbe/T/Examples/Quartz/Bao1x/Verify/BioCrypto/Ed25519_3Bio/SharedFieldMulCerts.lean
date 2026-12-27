/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Shared `fe_mul` / `fe_sqr` / `fe_mul_a_fifo` Decode Certificates & BitVec Bridges
(Internal proof helper module — imported privately by `SharedFieldMul`.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_add_carry_eq bv32_mul_mulhu_eq)

@[expose] public section

/-! ## 2. Private `BitVec` Arithmetic Bridges to `FeMulWin4Math` -/

theorem ite_bv1_toNat (b : Bool) :
    (if b then (1#32 : BitVec 32) else 0#32).toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem wmac_bv_eq_wmacPP (ai bj w cin : BitVec 32) :
    let a3 := ai * bj + cin
    let w' := w + a3
    let cOut := Kraken.RISCV.rvMulhu ai bj +
      (if a3.ult cin then 1#32 else 0#32) + (if w'.ult a3 then 1#32 else 0#32)
    w'.toNat = (wmacPP ai.toNat bj.toNat w.toNat cin.toNat).1 ∧
    cOut.toNat = (wmacPP ai.toNat bj.toNat w.toNat cin.toNat).2 := by
  dsimp only [wmacPP]
  have hmul := bv32_mul_mulhu_eq ai bj
  have hc1 := bv32_add_carry_eq (ai * bj) cin
  have hc2 := bv32_add_carry_eq w (ai * bj + cin)
  have hai := ai.isLt; have hbj := bj.isLt; have hw := w.isLt; have hcin := cin.isLt
  have hlo : (ai * bj).toNat = (ai.toNat * bj.toNat) % 2 ^ 32 := by simp [BitVec.toNat_mul]
  have hhi : (Kraken.RISCV.rvMulhu ai bj).toNat = (ai.toNat * bj.toNat) / 2 ^ 32 := by omega
  have hs1 : (ai * bj + cin).toNat = ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_add, hlo]
  have hs2 : (w + (ai * bj + cin)).toNat =
      (w.toNat + ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32) % 2 ^ 32 := by
    rw [BitVec.toNat_add, hs1]
  have hu1 : (ai * bj + cin).ult cin = decide ((ai * bj + cin).toNat < cin.toNat) := by
    simp [BitVec.ult]
  have hu2 : (w + (ai * bj + cin)).ult (ai * bj + cin) =
      decide ((w + (ai * bj + cin)).toNat < (ai * bj + cin).toNat) := by
    simp [BitVec.ult]
  have hprod : ai.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine ⟨hs2, ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_add, ite_bv1_toNat, ite_bv1_toNat, hu1, hu2, hhi, hs1, hs2]
  have hlt1 : (ai.toNat * bj.toNat) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
  split <;> split <;> simp_all <;> omega

theorem p1_first_bv_eq_wmacPP (a0 bj w0 : BitVec 32) :
    let a3 := a0 * bj + w0
    let cOut := Kraken.RISCV.rvMulhu a0 bj + (if a3.ult w0 then 1#32 else 0#32)
    a3.toNat = (wmacPP a0.toNat bj.toNat 0 w0.toNat).1 ∧
    cOut.toNat = (wmacPP a0.toNat bj.toNat 0 w0.toNat).2 := by
  have h := wmac_bv_eq_wmacPP a0 bj 0#32 w0
  dsimp only at h
  have hz : (0#32 + (a0 * bj + w0)) = a0 * bj + w0 := BitVec.zero_add _
  have hu : (a0 * bj + w0).ult (a0 * bj + w0) = false := by simp [BitVec.ult]
  rw [hz, hu] at h
  simpa using h

theorem p2_first_bv_eq_wmacPP (a0 bj prev w0 : BitVec 32) :
    let s1 := a0 * bj + prev
    let s2 := s1 + w0
    let cOut := Kraken.RISCV.rvMulhu a0 bj +
      (if s1.ult prev then 1#32 else 0#32) + (if s2.ult w0 then 1#32 else 0#32)
    s2.toNat = (wmacPP a0.toNat bj.toNat prev.toNat w0.toNat).1 ∧
    cOut.toNat = (wmacPP a0.toNat bj.toNat prev.toNat w0.toNat).2 := by
  have h1 := wmac_bv_eq_wmacPP a0 bj prev w0
  have h2 := wmacPP_exact a0.toNat bj.toNat prev.toNat w0.toNat a0.isLt bj.isLt prev.isLt w0.isLt
  have hmul := bv32_mul_mulhu_eq a0 bj
  have hc1 := bv32_add_carry_eq (a0 * bj) prev
  have hc2 := bv32_add_carry_eq (a0 * bj + prev) w0
  have ha0 := a0.isLt; have hbj := bj.isLt; have hp := prev.isLt; have hw := w0.isLt
  have hprod : a0.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hs2 : (a0 * bj + prev + w0).toNat + 2 ^ 32 *
      ((Kraken.RISCV.rvMulhu a0 bj).toNat +
        (if (a0 * bj + prev).ult prev then (1#32 : BitVec 32) else 0#32).toNat +
        (if (a0 * bj + prev + w0).ult w0 then (1#32 : BitVec 32) else 0#32).toNat) =
      a0.toNat * bj.toNat + prev.toNat + w0.toNat := by
    rw [ite_bv1_toNat, ite_bv1_toNat]; omega
  have hlt : (Kraken.RISCV.rvMulhu a0 bj).toNat +
      (if (a0 * bj + prev).ult prev then (1#32 : BitVec 32) else 0#32).toNat +
      (if (a0 * bj + prev + w0).ult w0 then (1#32 : BitVec 32) else 0#32).toNat < 2 ^ 32 := by
    omega
  have hcN : (Kraken.RISCV.rvMulhu a0 bj +
      (if (a0 * bj + prev).ult prev then 1#32 else 0#32) +
      (if (a0 * bj + prev + w0).ult w0 then 1#32 else 0#32)).toNat =
      (Kraken.RISCV.rvMulhu a0 bj).toNat +
      (if (a0 * bj + prev).ult prev then (1#32 : BitVec 32) else 0#32).toNat +
      (if (a0 * bj + prev + w0).ult w0 then (1#32 : BitVec 32) else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; omega
  have hltS := (a0 * bj + prev + w0).isLt
  omega

theorem red_step_bv_eq (lo hi cin : BitVec 32) (hcin : cin.toNat ≤ 1463) :
    let a5 := hi * 38#32 + cin
    let out := lo + a5
    let cout := (if a5.ult cin then 1#32 else 0#32) + Kraken.RISCV.rvMulhu hi 38#32 +
      (if out.ult a5 then 1#32 else 0#32)
    out.toNat = (lo.toNat + 38 * hi.toNat + cin.toNat) % 2 ^ 32 ∧
    cout.toNat = (lo.toNat + 38 * hi.toNat + cin.toNat) / 2 ^ 32 ∧
    cout.toNat ≤ 39 := by
  have h := wmac_bv_eq_wmacPP hi 38#32 lo cin
  have he := wmacPP_exact hi.toNat 38 lo.toNat cin.toNat hi.isLt (by decide) lo.isLt cin.isLt
  have hlo := lo.isLt; have hhi := hi.isLt
  have h38 : (38#32 : BitVec 32).toNat = 38 := rfl
  rw [h38] at h
  have hcomm : ((if (hi * 38#32 + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
      Kraken.RISCV.rvMulhu hi 38#32 +
      (if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then 1#32 else 0#32)) =
      (Kraken.RISCV.rvMulhu hi 38#32 +
      (if (hi * 38#32 + cin).ult cin then 1#32 else 0#32) +
      (if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then 1#32 else 0#32)) := by grind
  dsimp only
  rw [hcomm]
  refine ⟨by omega, by omega, by omega⟩

theorem red_top_bv_eq (t7 t15 : BitVec 32) :
    let a5 := t15 * 38#32
    let a4 := t7 + a5
    let c0 := Kraken.RISCV.rvMulhu t15 38#32 + (if a4.ult a5 then 1#32 else 0#32)
    let top := (c0 <<< 1) ||| (a4.ushiftRight 31)
    let rem7 := (a4 <<< 1).ushiftRight 1
    let cIn := top * 19#32
    rem7.toNat = (t7.toNat + 38 * t15.toNat) % 2 ^ 31 ∧
    cIn.toNat = 19 * ((t7.toNat + 38 * t15.toNat) / 2 ^ 31) ∧
    cIn.toNat ≤ 1463 := by
  have hmul := bv32_mul_mulhu_eq t15 38#32
  have hc := bv32_add_carry_eq t7 (t15 * 38#32)
  have ht7 := t7.isLt; have ht15 := t15.isLt
  have h38 : (38#32 : BitVec 32).toNat = 38 := rfl
  rw [h38] at hmul
  have hc0 : (Kraken.RISCV.rvMulhu t15 38#32 +
      (if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32)).toNat =
      (t7.toNat + 38 * t15.toNat) / 2 ^ 32 := by
    have hu : (t7 + t15 * 38#32).ult (t15 * 38#32) =
        decide ((t7 + t15 * 38#32).toNat < (t15 * 38#32).toNat) := by simp [BitVec.ult]
    have hlo : (t15 * 38#32).toNat = (t15.toNat * 38) % 2 ^ 32 := by simp [BitVec.toNat_mul]
    rw [BitVec.toNat_add, ite_bv1_toNat, hu]
    have hhi : (Kraken.RISCV.rvMulhu t15 38#32).toNat ≤ 37 := by omega
    split <;> simp_all <;> omega
  have ha4 : (t7 + t15 * 38#32).toNat = (t7.toNat + 38 * t15.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_add, show (t15 * 38#32).toNat = (38 * t15.toNat) % 2 ^ 32 by
      simp [BitVec.toNat_mul, Nat.mul_comm]]
    omega
  have hrem : (((t7 + t15 * 38#32) <<< 1).ushiftRight 1).toNat =
      (t7.toNat + 38 * t15.toNat) % 2 ^ 31 := by
    have h1 : (((t7 + t15 * 38#32) <<< 1).ushiftRight 1).toNat =
        (t7 + t15 * 38#32).toNat % 2 ^ 31 := by
      simp [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
      omega
    rw [h1, ha4]
    omega
  have htop : (((Kraken.RISCV.rvMulhu t15 38#32 +
      (if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32)) <<< 1) |||
      (t7 + t15 * 38#32).ushiftRight 31).toNat = (t7.toNat + 38 * t15.toNat) / 2 ^ 31 := by
    let x := Kraken.RISCV.rvMulhu t15 38#32 +
      (if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32)
    let y := (t7 + t15 * 38#32).ushiftRight 31
    change (x <<< 1 ||| y).toNat = (t7.toNat + 38 * t15.toNat) / 2 ^ 31
    have hx : x.toNat ≤ 38 := by dsimp only [x]; omega
    have hy : y.toNat = (t7 + t15 * 38#32).toNat / 2 ^ 31 := by
      simp [y, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hy2 : y.toNat < 2 := by omega
    have hor : (x <<< 1 ||| y).toNat = 2 * x.toNat + y.toNat := by
      have hsh : (x <<< 1).toNat = 2 * x.toNat := by
        simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        omega
      have hand : (x <<< 1 &&& y) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
        cases i with
        | zero => simp
        | succ k =>
          have hbit : y.getLsbD (k + 1) = false := by
            rw [BitVec.getLsbD]
            apply Nat.testBit_lt_two_pow
            have : 2 ≤ 2 ^ (k + 1) := by
              rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by decide); omega
            omega
          simp [hbit]
      have hadd := BitVec.add_eq_or_of_and_eq_zero (x <<< 1) y hand
      rw [← hadd, BitVec.toNat_add, hsh]
      omega
    rw [hor, show x.toNat = (t7.toNat + 38 * t15.toNat) / 2 ^ 32 from hc0, hy, ha4]
    omega
  dsimp only
  refine ⟨hrem, ?_, ?_⟩
  · simp only [BitVec.toNat_mul, htop]
    have h19 : (19#32 : BitVec 32).toNat = 19 := rfl
    rw [h19, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  · simp only [BitVec.toNat_mul, htop]
    have h19 : (19#32 : BitVec 32).toNat = 19 := rfl
    rw [h19, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## 3. Cross-Core Byte-Identity Transfer (`Core 0 → Cores 0, 1, 2`) & Fast Block Decoders -/

theorem fin3_eq (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

theorem fin4_eq (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rcases j with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

noncomputable def checkMulHwsEq (c : Fin 3) : Bool :=
  (List.range 402).all fun k =>
    coreHwAt c (sqrBase c / 2 + k) == coreHwAt 0 (sqrBase 0 / 2 + k)

theorem checkMulHwsEq_1 : checkMulHwsEq 1 = true := by decide +kernel
theorem checkMulHwsEq_2 : checkMulHwsEq 2 = true := by decide +kernel

theorem coreHwAt_mul_eq (c : Fin 3) {k : Nat} (hk : k < 402) :
    coreHwAt c (sqrBase c / 2 + k) = coreHwAt 0 (sqrBase 0 / 2 + k) := by
  rcases fin3_eq c with rfl | rfl | rfl
  · rfl
  · exact beq_iff_eq.mp (List.all_eq_true.mp checkMulHwsEq_1 k (List.mem_range.mpr hk))
  · exact beq_iff_eq.mp (List.all_eq_true.mp checkMulHwsEq_2 k (List.mem_range.mpr hk))

theorem mulBase_bounds (c : Fin 3) :
    mulBase c % 2 = 0 ∧ sqrBase c + 2 = mulBase c ∧ mulBase c + 0x324 ≤ coreTextBytes c := by
  rcases fin3_eq c with rfl | rfl | rfl <;> decide

theorem coreDecodeAt_mul_eq (c : Fin 3) {off : Nat} (heven : off % 2 = 0)
    (hlt : off < 0x320) :
    coreDecodeAt c (mulBase c + off) = coreDecodeAt 0 (mulBase 0 + off) := by
  have hb := mulBase_bounds c
  have h1 : (mulBase c + off) / 2 = sqrBase c / 2 + (off / 2 + 1) := by omega
  have h0 : (mulBase 0 + off) / 2 = sqrBase 0 / 2 + (off / 2 + 1) := by
    have : mulBase 0 = 0x12c := rfl
    have : sqrBase 0 = 0x12a := rfl
    omega
  unfold coreDecodeAt
  dsimp only
  rw [h1, h0,
    show sqrBase c / 2 + (off / 2 + 1) + 1 = sqrBase c / 2 + (off / 2 + 2) by omega,
    show sqrBase 0 / 2 + (off / 2 + 1) + 1 = sqrBase 0 / 2 + (off / 2 + 2) by omega,
    coreHwAt_mul_eq c (by omega), coreHwAt_mul_eq c (by omega)]

theorem decodeMiniAt_mul_eq (c : Fin 3) {off : Nat} (heven : off % 2 = 0)
    (hlt : off < 0x320) :
    decodeMiniAt c (mulBase c + off) = decodeMiniAt 0 (mulBase 0 + off) := by
  have hbc := mulBase_bounds c
  have hb0 := mulBase_bounds 0
  unfold decodeMiniAt
  simp only [show (mulBase c + off) % 2 = 0 by omega, show (mulBase 0 + off) % 2 = 0 by omega,
    show mulBase c + off < coreTextBytes c by omega,
    show mulBase 0 + off < coreTextBytes 0 by omega,
    show mulBase c + off + 2 < coreTextBytes c by omega,
    show mulBase 0 + off + 2 < coreTextBytes 0 by omega,
    decide_true, Bool.true_or, coreDecodeAt_mul_eq c heven hlt]

noncomputable def shiftOps (b : Nat) (ops : List (Nat × MiniOp × Nat)) :
    List (Nat × MiniOp × Nat) :=
  ops.map fun x => (b + x.1, x.2)

theorem decodeSLBlock_mul_transfer (c : Fin 3) :
    ∀ (off n : Nat) (rel : List (Nat × MiniOp × Nat)),
      off % 2 = 0 → off + 4 * n ≤ 0x320 →
      decodeSLBlock 0 (mulBase 0 + off) n = some (shiftOps (mulBase 0) rel) →
      decodeSLBlock c (mulBase c + off) n = some (shiftOps (mulBase c) rel)
  | _, 0, rel, _, _, h0 => by
    simp only [decodeSLBlock, shiftOps] at h0 ⊢
    cases rel <;> simp_all
  | off, k + 1, rel, hev, hlt, h0 => by
    unfold decodeSLBlock at h0 ⊢
    rw [decodeMiniAt_mul_eq c hev (by omega)]
    cases hd : decodeMiniAt 0 (mulBase 0 + off) with
    | none => rw [hd] at h0; cases h0
    | some p =>
      rcases p with ⟨op, sz⟩
      rw [hd] at h0
      dsimp only at h0 ⊢
      have hsz : sz = 2 ∨ sz = 4 := by
        unfold decodeMiniAt at hd
        split at hd <;> try cases hd
        cases hcd : coreDecodeAt 0 (mulBase 0 + off) with
        | none => rw [hcd] at hd; cases hd
        | some d =>
          rw [hcd] at hd; dsimp only at hd
          split at hd <;> try cases hd
          cases hmo : opToMini? d.instr.op with
          | none => rw [hmo] at hd; cases hd
          | some _ =>
            rw [hmo] at hd; cases hd
            unfold coreDecodeAt at hcd
            unfold bioDecode at hcd
            cases h3 : ((coreHwAt 0 ((mulBase 0 + off) / 2)).extractLsb' 0 2 == 3#2) <;>
              simp only [h3, Bool.false_eq_true, ↓reduceIte] at hcd
            · cases hd16 : Kraken.RISCV.decode16 .RV32 _ <;> rw [hd16] at hcd <;> try cases hcd
              dsimp only at hcd; split at hcd <;> cases hcd; exact .inl rfl
            · cases hd32 : Kraken.RISCV.decode32 .RV32 _ <;> rw [hd32] at hcd <;> try cases hcd
              dsimp only at hcd; split at hcd <;> cases hcd; exact .inr rfl
      cases hr : decodeSLBlock 0 (mulBase 0 + off + sz) k with
      | none => rw [hr] at h0; cases h0
      | some rest =>
        rw [hr] at h0; dsimp only at h0
        cases rel with
        | nil => simp [shiftOps] at h0
        | cons x xs =>
          simp only [shiftOps, List.map_cons, Option.some.injEq, List.cons.injEq] at h0
          rcases h0 with ⟨hx, hrest⟩
          have hx1 : mulBase 0 + x.1 = mulBase 0 + off := by
            have := congrArg Prod.fst hx; omega
          have hx1' : x.1 = off := by omega
          have hx2 : x.2 = (op, sz) := (congrArg Prod.snd hx).symm
          rw [Nat.add_assoc] at hr ⊢
          have ih := decodeSLBlock_mul_transfer c (off + sz) k xs
            (by rcases hsz with rfl | rfl <;> omega) (by rcases hsz with rfl | rfl <;> omega)
            (by rw [hr, hrest]; rfl)
          rw [ih]
          simp only [shiftOps, List.map_cons, hx1', hx2]

theorem checkBranchAt_mul_eq (c : Fin 3) {off kind sz : Nat} {r1 r2 : Kraken.RISCV.Reg}
    {ofs : Int64} (hev : off % 2 = 0) (hlt : off < 0x320) :
    checkBranchAt c (mulBase c + off) kind r1 r2 ofs sz =
      checkBranchAt 0 (mulBase 0 + off) kind r1 r2 ofs sz := by
  have hbc := mulBase_bounds c
  have hb0 := mulBase_bounds 0
  unfold checkBranchAt
  simp only [show (mulBase c + off) % 2 = 0 by omega, show (mulBase 0 + off) % 2 = 0 by omega,
    show mulBase c + off + 2 < coreTextBytes c by omega,
    show mulBase 0 + off + 2 < coreTextBytes 0 by omega,
    decide_true, coreDecodeAt_mul_eq c hev hlt]

theorem checkJalAt_mul_eq (c : Fin 3) {off sz : Nat} {rd : Kraken.RISCV.Reg} {ofs : Int64}
    (hev : off % 2 = 0) (hlt : off < 0x320) :
    checkJalAt c (mulBase c + off) rd ofs sz = checkJalAt 0 (mulBase 0 + off) rd ofs sz := by
  have hbc := mulBase_bounds c
  have hb0 := mulBase_bounds 0
  unfold checkJalAt
  simp only [show (mulBase c + off) % 2 = 0 by omega, show (mulBase 0 + off) % 2 = 0 by omega,
    show mulBase c + off < coreTextBytes c by omega,
    show mulBase 0 + off < coreTextBytes 0 by omega,
    show mulBase c + off + 2 < coreTextBytes c by omega,
    show mulBase 0 + off + 2 < coreTextBytes 0 by omega,
    decide_true, Bool.true_or, coreDecodeAt_mul_eq c hev hlt]

theorem checkRetAt_mul_eq (c : Fin 3) {off : Nat} (hev : off % 2 = 0) (hlt : off < 0x320) :
    checkRetAt c (mulBase c + off) = checkRetAt 0 (mulBase 0 + off) := by
  have hbc := mulBase_bounds c
  have hb0 := mulBase_bounds 0
  unfold checkRetAt
  simp only [show (mulBase c + off) % 2 = 0 by omega, show (mulBase 0 + off) % 2 = 0 by omega,
    show mulBase c + off < coreTextBytes c by omega,
    show mulBase 0 + off < coreTextBytes 0 by omega,
    show mulBase c + off + 2 < coreTextBytes c by omega,
    show mulBase 0 + off + 2 < coreTextBytes 0 by omega,
    decide_true, Bool.true_or, coreDecodeAt_mul_eq c hev hlt]

noncomputable def mulPrologueRel : List (Nat × MiniOp × Nat) :=
  [(0x000, .imm .addi .x2 .x2 (-64), 2), (0x002, .sw .x1 .x2 48, 2),
   (0x004, .sw .x10 .x2 52, 2), (0x006, .sw .x11 .x2 56, 2),
   (0x008, .sw .x0 .x2 0, 2), (0x00a, .sw .x0 .x2 4, 2),
   (0x00c, .sw .x0 .x2 8, 2), (0x00e, .sw .x0 .x2 12, 2),
   (0x010, .sw .x0 .x2 16, 2), (0x012, .sw .x0 .x2 20, 2),
   (0x014, .sw .x0 .x2 24, 2), (0x016, .sw .x0 .x2 28, 2),
   (0x018, .bin .add .x10 .x0 .x11, 2), (0x01a, .bin .add .x11 .x0 .x2, 2)]

noncomputable def mulLoadMemRel : List (Nat × MiniOp × Nat) :=
  [(0x020, .lw .x8 .x10 0, 2), (0x022, .lw .x9 .x10 4, 2),
   (0x024, .lw .x3 .x10 8, 4), (0x028, .lw .x4 .x10 12, 4)]

noncomputable def mulLoadFifoOps (b : Nat) (fid : FifoId) : List (Nat × MiniOp × Nat) :=
  [(b + 0x322, .fifoPop .x8 fid, 2), (b + 0x324, .fifoPop .x9 fid, 2),
   (b + 0x326, .fifoPop .x3 fid, 2), (b + 0x328, .fifoPop .x4 fid, 2)]

noncomputable def mulPeelA : List (Nat × MiniOp × Nat) :=
  [(0x02c, .lw .x27 .x12 0, 4), (0x030, .bin .mul .x13 .x8 .x27, 4),
   (0x034, .bin .mulhu .x1 .x8 .x27, 4), (0x038, .lw .x14 .x11 0, 2),
   (0x03a, .bin .add .x13 .x13 .x14, 2), (0x03c, .bin .sltu .x14 .x13 .x14, 4),
   (0x040, .sw .x13 .x11 0, 2), (0x042, .bin .add .x1 .x1 .x14, 2)]

noncomputable def mulPeelB1 : List (Nat × MiniOp × Nat) :=
  [(0x044, .bin .mul .x6 .x9 .x27, 4), (0x048, .bin .mulhu .x14 .x9 .x27, 4),
   (0x04c, .bin .add .x6 .x6 .x1, 2), (0x04e, .imm .addi .x10 .x0 2, 2),
   (0x050, .bin .sltu .x15 .x6 .x1, 4)]

noncomputable def mulPeelB2 : List (Nat × MiniOp × Nat) :=
  [(0x054, .bin .mul .x7 .x3 .x27, 4), (0x058, .bin .mulhu .x1 .x3 .x27, 4),
   (0x05c, .bin .add .x14 .x14 .x15, 2), (0x05e, .bin .add .x7 .x7 .x14, 2),
   (0x060, .bin .sltu .x15 .x7 .x14, 4)]

noncomputable def mulPeelB3 : List (Nat × MiniOp × Nat) :=
  [(0x064, .bin .mul .x26 .x4 .x27, 4), (0x068, .bin .mulhu .x5 .x4 .x27, 4),
   (0x06c, .bin .add .x1 .x1 .x15, 2), (0x06e, .bin .add .x26 .x26 .x1, 2),
   (0x070, .bin .sltu .x15 .x26 .x1, 4), (0x074, .bin .add .x5 .x5 .x15, 2)]

noncomputable def mulPeelB : List (Nat × MiniOp × Nat) :=
  mulPeelB1 ++ mulPeelB2 ++ mulPeelB3

noncomputable def p2StepRegs :
    Fin 4 → Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg
  | ⟨0, _⟩ => (.x5, .x6, .x7, .x26)
  | ⟨1, _⟩ => (.x6, .x7, .x26, .x5)
  | ⟨2, _⟩ => (.x7, .x26, .x5, .x6)
  | ⟨3, _⟩ => (.x26, .x5, .x6, .x7)

noncomputable def p2HeadARel (o ofs : Nat) : List (Nat × MiniOp × Nat) :=
  [(o, .lw .x27 .x12 (Int64.ofNat ofs), 4), (o + 4, .bin .mul .x13 .x8 .x27, 4),
   (o + 8, .bin .mulhu .x1 .x8 .x27, 4), (o + 12, .lw .x14 .x11 (Int64.ofNat ofs), 2),
   (o + 14, .bin .add .x13 .x13 .x14, 2), (o + 16, .bin .sltu .x15 .x13 .x14, 4)]

noncomputable def p2HeadBRel (o ofs : Nat) (w0 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
  [(o + 20, .bin .add .x13 .x13 w0, 2), (o + 22, .sw .x13 .x11 (Int64.ofNat ofs), 2),
   (o + 24, .bin .sltu .x14 .x13 w0, 4), (o + 28, .bin .add .x1 .x1 .x15, 2),
   (o + 30, .bin .add .x1 .x1 .x14, 2)]

noncomputable def p2HeadRel (j : Fin 4) : List (Nat × MiniOp × Nat) :=
  p2HeadARel (p2StepOff j) (4 * j.val) ++ p2HeadBRel (p2StepOff j) (4 * j.val) (p2StepRegs j).1

noncomputable def wmacPpRel (o : Nat) (ai wdst cin cout : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
  [(o, .bin .mul .x13 ai .x27, 4), (o + 4, .bin .mulhu cout ai .x27, 4),
   (o + 8, .bin .add .x13 .x13 cin, 2), (o + 10, .bin .add wdst wdst .x13, 2),
   (o + 12, .bin .sltu .x15 .x13 cin, 4), (o + 16, .bin .sltu .x13 wdst .x13, 4),
   (o + 20, .bin .add cout cout .x15, 2), (o + 22, .bin .add cout cout .x13, 2)]

noncomputable def mulLoopIncRel : List (Nat × MiniOp × Nat) :=
  [(0x218, .imm .addi .x12 .x12 16, 2), (0x21a, .imm .addi .x11 .x11 16, 2),
   (0x21c, .imm .addi .x10 .x10 (-1), 4)]

noncomputable def mulPassChkRel : List (Nat × MiniOp × Nat) :=
  [(0x224, .bin .sub .x13 .x11 .x2, 4), (0x228, .imm .addi .x13 .x13 (-32), 2)]

noncomputable def mulPass1SaveRel : List (Nat × MiniOp × Nat) :=
  [(0x22c, .sw .x5 .x2 32, 2), (0x22e, .sw .x6 .x2 36, 2),
   (0x230, .sw .x7 .x2 40, 2), (0x232, .sw .x26 .x2 44, 2), (0x234, .lw .x10 .x2 56, 2)]

noncomputable def mulPass1RstRel : List (Nat × MiniOp × Nat) :=
  [(0x23a, .imm .addi .x12 .x12 (-32), 2), (0x23c, .imm .addi .x11 .x2 16, 2)]

noncomputable def mulRedTopRel : List (Nat × MiniOp × Nat) :=
  [(0x240, .bin .add .x3 .x0 .x5, 2), (0x242, .lw .x10 .x2 52, 2),
   (0x244, .imm .addi .x8 .x0 38, 4), (0x248, .bin .mul .x15 .x26 .x8, 4),
   (0x24c, .bin .mulhu .x5 .x26 .x8, 4), (0x250, .lw .x1 .x2 48, 2),
   (0x252, .lw .x14 .x2 28, 2), (0x254, .bin .add .x14 .x14 .x15, 4),
   (0x258, .bin .sltu .x13 .x14 .x15, 4), (0x25c, .bin .add .x5 .x5 .x13, 2),
   (0x25e, .imm .slli .x5 .x5 (Int64.ofNat 1), 2),
   (0x260, .imm .srli .x13 .x14 (Int64.ofNat 31), 4),
   (0x264, .bin .or .x5 .x5 .x13, 4), (0x268, .imm .slli .x14 .x14 (Int64.ofNat 1), 2),
   (0x26a, .imm .addi .x15 .x0 19, 2), (0x26c, .bin .mul .x5 .x5 .x15, 4),
   (0x270, .imm .srli .x12 .x14 (Int64.ofNat 1), 4), (0x274, .bin .add .x11 .x0 .x2, 2),
   (0x276, .imm .addi .x4 .x0 2, 2)]

noncomputable def mulRedLoARel : List (Nat × MiniOp × Nat) :=
  [(0x278, .lw .x13 .x11 32, 2), (0x27a, .lw .x14 .x11 0, 2),
   (0x27c, .bin .mul .x15 .x13 .x8, 4), (0x280, .bin .mulhu .x9 .x13 .x8, 4),
   (0x284, .bin .add .x15 .x15 .x5, 2), (0x286, .bin .add .x14 .x14 .x15, 2),
   (0x288, .bin .sltu .x5 .x15 .x5, 4), (0x28c, .bin .sltu .x15 .x14 .x15, 4),
   (0x290, .bin .add .x5 .x5 .x9, 2), (0x292, .bin .add .x5 .x5 .x15, 2),
   (0x294, .sw .x14 .x10 0, 2)]

noncomputable def mulRedLoBRel : List (Nat × MiniOp × Nat) :=
  [(0x296, .lw .x13 .x11 36, 2), (0x298, .bin .mul .x15 .x13 .x8, 4),
   (0x29c, .bin .mulhu .x9 .x13 .x8, 4), (0x2a0, .lw .x14 .x11 4, 2),
   (0x2a2, .bin .add .x15 .x15 .x5, 2), (0x2a4, .bin .sltu .x5 .x15 .x5, 4),
   (0x2a8, .bin .add .x14 .x14 .x15, 2), (0x2aa, .sw .x14 .x10 4, 2),
   (0x2ac, .bin .sltu .x15 .x14 .x15, 4), (0x2b0, .bin .add .x5 .x5 .x9, 2),
   (0x2b2, .bin .add .x5 .x5 .x15, 2), (0x2b4, .imm .addi .x11 .x11 8, 2),
   (0x2b6, .imm .addi .x10 .x10 8, 2), (0x2b8, .imm .addi .x4 .x4 (-1), 4)]

noncomputable def redRegRel (o : Nat) (ofs : Int64) (r : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
  [(o, .lw .x14 .x2 ofs, 2), (o + 2, .bin .mul .x15 r .x8, 4),
   (o + 6, .bin .mulhu .x9 r .x8, 4), (o + 10, .bin .add .x15 .x15 .x5, 2),
   (o + 12, .bin .add .x14 .x14 .x15, 2), (o + 14, .bin .sltu .x5 .x15 .x5, 4),
   (o + 18, .bin .sltu .x15 .x14 .x15, 4), (o + 22, .bin .add .x5 .x5 .x9, 2),
   (o + 24, .bin .add .x5 .x5 .x15, 2), (o + 26, .sw .x14 .x10 ofs, 2)]

noncomputable def mulRedEpiRel : List (Nat × MiniOp × Nat) :=
  [(0x316, .bin .add .x12 .x12 .x5, 2), (0x318, .sw .x12 .x10 28, 2),
   (0x31a, .imm .addi .x2 .x2 64, 2)]

/-! ### 3.1 Single-Core-0 Decode Certificates (Transferred to ALL 3 Cores in O(1)!) -/

theorem dec_mulPrologue (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x000) 14 = some (shiftOps (mulBase c) mulPrologueRel) :=
  decodeSLBlock_mul_transfer c 0x000 14 mulPrologueRel rfl (by decide) (by decide +kernel)

theorem dec_mulLoadMem (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x020) 4 = some (shiftOps (mulBase c) mulLoadMemRel) :=
  decodeSLBlock_mul_transfer c 0x020 4 mulLoadMemRel rfl (by decide) (by decide +kernel)

theorem dec_mulLoadFifo (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x322) 4 = some (mulLoadFifoOps (mulBase c) (mulFifoId c)) := by
  rcases fin3_eq c with rfl | rfl | rfl <;> decide +kernel

theorem dec_mulPeelA (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x02c) 8 = some (shiftOps (mulBase c) mulPeelA) :=
  decodeSLBlock_mul_transfer c 0x02c 8 mulPeelA rfl (by decide) (by decide +kernel)

theorem dec_mulPeelB1 (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x044) 5 = some (shiftOps (mulBase c) mulPeelB1) :=
  decodeSLBlock_mul_transfer c 0x044 5 mulPeelB1 rfl (by decide) (by decide +kernel)

theorem dec_mulPeelB2 (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x054) 5 = some (shiftOps (mulBase c) mulPeelB2) :=
  decodeSLBlock_mul_transfer c 0x054 5 mulPeelB2 rfl (by decide) (by decide +kernel)

theorem dec_mulPeelB3 (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x064) 6 = some (shiftOps (mulBase c) mulPeelB3) :=
  decodeSLBlock_mul_transfer c 0x064 6 mulPeelB3 rfl (by decide) (by decide +kernel)

theorem dec_p2HeadA (c : Fin 3) (j : Fin 4) :
    decodeSLBlock c (mulBase c + p2StepOff j) 6 =
      some (shiftOps (mulBase c) (p2HeadARel (p2StepOff j) (4 * j.val))) := by
  rcases fin4_eq j with rfl | rfl | rfl | rfl
  all_goals exact decodeSLBlock_mul_transfer c _ 6 _ rfl (by decide) (by decide +kernel)

theorem dec_p2HeadB (c : Fin 3) (j : Fin 4) :
    decodeSLBlock c (mulBase c + (p2StepOff j + 20)) 5 =
      some (shiftOps (mulBase c) (p2HeadBRel (p2StepOff j) (4 * j.val) (p2StepRegs j).1)) := by
  rcases fin4_eq j with rfl | rfl | rfl | rfl
  all_goals exact decodeSLBlock_mul_transfer c _ 5 _ rfl (by decide) (by decide +kernel)

theorem dec_p2Wmac1 (c : Fin 3) (j : Fin 4) :
    decodeSLBlock c (mulBase c + (p2StepOff j + 32)) 8 =
      some (shiftOps (mulBase c)
        (wmacPpRel (p2StepOff j + 32) .x9 (p2StepRegs j).2.1 .x1 .x14)) := by
  rcases fin4_eq j with rfl | rfl | rfl | rfl
  all_goals exact decodeSLBlock_mul_transfer c _ 8 _ rfl (by decide) (by decide +kernel)

theorem dec_p2Wmac2 (c : Fin 3) (j : Fin 4) :
    decodeSLBlock c (mulBase c + (p2StepOff j + 56)) 8 =
      some (shiftOps (mulBase c)
        (wmacPpRel (p2StepOff j + 56) .x3 (p2StepRegs j).2.2.1 .x14 .x1)) := by
  rcases fin4_eq j with rfl | rfl | rfl | rfl
  all_goals exact decodeSLBlock_mul_transfer c _ 8 _ rfl (by decide) (by decide +kernel)

theorem dec_p2Wmac3 (c : Fin 3) (j : Fin 4) :
    decodeSLBlock c (mulBase c + (p2StepOff j + 80)) 8 =
      some (shiftOps (mulBase c)
        (wmacPpRel (p2StepOff j + 80) .x4 (p2StepRegs j).2.2.2 .x1 (p2StepRegs j).1)) := by
  rcases fin4_eq j with rfl | rfl | rfl | rfl
  all_goals exact decodeSLBlock_mul_transfer c _ 8 _ rfl (by decide) (by decide +kernel)

theorem dec_mulLoopInc (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x218) 3 = some (shiftOps (mulBase c) mulLoopIncRel) :=
  decodeSLBlock_mul_transfer c 0x218 3 mulLoopIncRel rfl (by decide) (by decide +kernel)

theorem dec_mulPassChk (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x224) 2 = some (shiftOps (mulBase c) mulPassChkRel) :=
  decodeSLBlock_mul_transfer c 0x224 2 mulPassChkRel rfl (by decide) (by decide +kernel)

theorem dec_mulPass1Save (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x22c) 5 = some (shiftOps (mulBase c) mulPass1SaveRel) :=
  decodeSLBlock_mul_transfer c 0x22c 5 mulPass1SaveRel rfl (by decide) (by decide +kernel)

theorem dec_mulPass1A0 (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x238) 1 =
      some (shiftOps (mulBase c) [(0x238, .imm .addi .x10 .x10 16, 2)]) :=
  decodeSLBlock_mul_transfer c 0x238 1 _ rfl (by decide) (by decide +kernel)

theorem dec_mulPass1Rst (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x23a) 2 = some (shiftOps (mulBase c) mulPass1RstRel) :=
  decodeSLBlock_mul_transfer c 0x23a 2 mulPass1RstRel rfl (by decide) (by decide +kernel)

theorem dec_mulRedTop (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x240) 19 = some (shiftOps (mulBase c) mulRedTopRel) :=
  decodeSLBlock_mul_transfer c 0x240 19 mulRedTopRel rfl (by decide) (by decide +kernel)

theorem dec_mulRedLoA (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x278) 11 = some (shiftOps (mulBase c) mulRedLoARel) :=
  decodeSLBlock_mul_transfer c 0x278 11 mulRedLoARel rfl (by decide) (by decide +kernel)

theorem dec_mulRedLoB (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x296) 14 = some (shiftOps (mulBase c) mulRedLoBRel) :=
  decodeSLBlock_mul_transfer c 0x296 14 mulRedLoBRel rfl (by decide) (by decide +kernel)

theorem dec_mulRedSub16 (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x2c0) 1 =
      some (shiftOps (mulBase c) [(0x2c0, .imm .addi .x10 .x10 (-16), 2)]) :=
  decodeSLBlock_mul_transfer c 0x2c0 1 _ rfl (by decide) (by decide +kernel)

theorem dec_mulRedReg4 (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x2c2) 10 =
      some (shiftOps (mulBase c) (redRegRel 0x2c2 16 .x3)) :=
  decodeSLBlock_mul_transfer c 0x2c2 10 _ rfl (by decide) (by decide +kernel)

theorem dec_mulRedReg5 (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x2de) 10 =
      some (shiftOps (mulBase c) (redRegRel 0x2de 20 .x6)) :=
  decodeSLBlock_mul_transfer c 0x2de 10 _ rfl (by decide) (by decide +kernel)

theorem dec_mulRedReg6 (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x2fa) 10 =
      some (shiftOps (mulBase c) (redRegRel 0x2fa 24 .x7)) := by
  rcases fin3_eq c with rfl | rfl | rfl <;> decide +kernel

theorem dec_mulRedEpi (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x316) 3 = some (shiftOps (mulBase c) mulRedEpiRel) := by
  rcases fin3_eq c with rfl | rfl | rfl <;> decide +kernel

theorem dec_feSqr (c : Fin 3) :
    decodeSLBlock c (sqrBase c) 1 = some [(sqrBase c, .bin .add .x12 .x0 .x11, 2)] := by
  rcases fin3_eq c with rfl | rfl | rfl <;> decide +kernel

theorem dec_feMulFifoLi (c : Fin 3) :
    decodeSLBlock c (mulBase c + 0x31e) 1 =
      some (shiftOps (mulBase c) [(0x31e, .imm .addi .x11 .x0 0, 2)]) := by
  rcases fin3_eq c with rfl | rfl | rfl <;> decide +kernel

theorem chk_mulBeqzA0 (c : Fin 3) :
    checkBranchAt c (mulBase c + 0x01c) 0 .x10 .x0 774 4 = true := by
  rw [checkBranchAt_mul_eq c rfl (by decide)]; decide +kernel

theorem chk_mulJPeel (c : Fin 3) :
    checkJalAt c (mulBase c + 0x076) .x0 106 2 = true := by
  rw [checkJalAt_mul_eq c rfl (by decide)]; decide +kernel

theorem chk_mulBnezLoop (c : Fin 3) :
    checkBranchAt c (mulBase c + 0x220) 1 .x10 .x0 (-424) 4 = true := by
  rw [checkBranchAt_mul_eq c rfl (by decide)]; decide +kernel

theorem chk_mulBnezPass (c : Fin 3) :
    checkBranchAt c (mulBase c + 0x22a) 1 .x13 .x0 22 2 = true := by
  rw [checkBranchAt_mul_eq c rfl (by decide)]; decide +kernel

theorem chk_mulBeqzA0p1 (c : Fin 3) :
    checkBranchAt c (mulBase c + 0x236) 0 .x10 .x0 4 2 = true := by
  rw [checkBranchAt_mul_eq c rfl (by decide)]; decide +kernel

theorem chk_mulJPass2 (c : Fin 3) :
    checkJalAt c (mulBase c + 0x23e) .x0 (-546) 2 = true := by
  rw [checkJalAt_mul_eq c rfl (by decide)]; decide +kernel

theorem chk_mulBnezRed (c : Fin 3) :
    checkBranchAt c (mulBase c + 0x2bc) 1 .x4 .x0 (-68) 4 = true := by
  rw [checkBranchAt_mul_eq c rfl (by decide)]; decide +kernel

theorem chk_mulRet (c : Fin 3) :
    checkRetAt c (mulBase c + 0x31c) = true := by
  rw [checkRetAt_mul_eq c rfl (by decide)]; decide +kernel

theorem chk_mulJFifoEntry (c : Fin 3) :
    checkJalAt c (mulBase c + 0x320) .x0 (-800) 2 = true := by
  rcases fin3_eq c with rfl | rfl | rfl <;> decide +kernel

theorem chk_mulJFifoGo (c : Fin 3) :
    checkJalAt c (mulBase c + 0x32a) .x0 (-766) 2 = true := by
  rcases fin3_eq c with rfl | rfl | rfl <;> decide +kernel

/-! ## 4. Exact Public Traces & Parametric `CoreIoExec` Execution Proofs -/

noncomputable def pureRelTrace (b : Nat) (rel : List (Nat × MiniOp × Nat)) :
    List (BitVec 32 × BioIoOp) :=
  rel.map fun x => (BitVec.ofNat 32 (b + x.1), .pure)

def isPureMini : MiniOp → Bool
  | .nop | .bin _ _ _ _ | .imm _ _ _ _ | .lw _ _ _ | .sw _ _ _ => true
  | _ => false

theorem execMini_pure_io (op : MiniOp) (sz : Nat) (st : BioCoreState) (im : Imem)
    (popVals : List (BitVec 32)) (h : isPureMini op = true) :
    (execMini op sz st im popVals).2.2.2 = .pure := by
  cases op <;> simp [isPureMini, execMini] at h ⊢

theorem evalSLBlock_trace_pure (ops : List (Nat × MiniOp × Nat)) (st : BioCoreState)
    (im : Imem) (popVals : List (BitVec 32))
    (hp : ops.all (fun x => isPureMini x.2.1) = true) :
    (evalSLBlock ops st im popVals).2.2.2 = ops.map fun x => (BitVec.ofNat 32 x.1, .pure) := by
  induction ops generalizing st im popVals with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨pc, op, sz⟩
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [evalSLBlock, List.map_cons]
    rw [execMini_pure_io op sz st im popVals hp.1, ih _ _ _ hp.2]

theorem evalSLBlock_trace_pureRel (b : Nat) (rel : List (Nat × MiniOp × Nat))
    (st : BioCoreState) (im : Imem) (hp : rel.all (fun x => isPureMini x.2.1) = true) :
    (evalSLBlock (shiftOps b rel) st im []).2.2.2 = pureRelTrace b rel := by
  rw [evalSLBlock_trace_pure (shiftOps b rel) st im [] (by simpa [shiftOps, List.all_map] using hp)]
  simp [shiftOps, pureRelTrace, List.map_map, Function.comp_def]


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
