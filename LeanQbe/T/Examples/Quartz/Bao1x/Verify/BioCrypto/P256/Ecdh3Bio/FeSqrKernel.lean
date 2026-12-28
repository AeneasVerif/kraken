/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MontKernels
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.EcdhMath

/-!
# Shared Relocatable `FE_SQR_COMPACT` Kernel (`P256.Ecdh3Bio.FeSqrKernel`)

Verifies the 712-byte outlined-Comba `FE_SQR_COMPACT` squaring kernel ONCE over
`Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`), with 1-line `SubImageAt` certificates into
ALL THREE 3-core P-256 ECDH binaries (`p256_ecdh_3core_c0@0x474`, `p256_ecdh_3core_c1@0x724`,
`p256_ecdh_3core_c2@0x670`):
1. Reusable `wordsAt` slot load/store & `MontRed8FrameReadable` separation lemmas plus
   `u32_mul_exact`, `u32_sq_lo_le`, `u32_mul_le`, and `u32_mul_hi_le`.
2. Outlined Comba helpers (`.Lsqc_cmac`, `.Lsqc_cmac_odd`, `.Lsqc_fin_odd`, `.Lsqc_fin_even`).
3. Data-driven 14-column `SqrCmd` interpreter with exact `(nLimbs, maxS)` invariants proving
   exact 512-bit squaring `T.val = x.val * x.val`.
4. Full composition with `P256.Subr.MontKernels.montRed8Lazy_spec` yielding
   `out.val < 2^256 ∧ out.val % p256 = montSqr x.val` with secret-independent `LeakTrace`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Reusable `u32` Multiplication & `wordsAt` Slot Separation Helpers -/

theorem u32_mul_exact (a b : BitVec 32) :
    a.toNat * b.toNat = (a * b).toNat + 2 ^ 32 * (rvMulhu a b).toNat := by
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 := by simp [BitVec.toNat_mul]
  have hhi : (rvMulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
    unfold rvMulhu
    have ha := a.isLt; have hb := b.isLt
    have hza : (a.zeroExtend 64).toNat = a.toNat := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide))
    have hzb : (b.zeroExtend 64).toNat = b.toNat := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide))
    have hlt64 : a.toNat * b.toNat < 2 ^ 64 := by
      have : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_mul, hza, hzb,
      Nat.mod_eq_of_lt hlt64, Nat.shiftRight_eq_div_pow]
    have hdiv : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32 := by omega
    exact Nat.mod_eq_of_lt hdiv
  rw [hlo, hhi]
  omega

theorem u32_sq_lo_le (a : BitVec 32) : (a * a).toNat ≤ 2 ^ 32 - 7 := by
  have hlo : (a * a).toNat = (a.toNat * a.toNat) % 2 ^ 32 := by simp [BitVec.toNat_mul]
  have hm : ((a * a).toNat) % 16 = ((a.toNat % 16) * (a.toNat % 16)) % 16 := by
    rw [hlo, show (2 ^ 32 : Nat) = 16 * 2 ^ 28 by decide, Nat.mod_mul_right_mod, Nat.mul_mod]
  have h16 : a.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hle9 : ((a.toNat % 16) * (a.toNat % 16)) % 16 ≤ 9 := by
    have : ∀ r : Nat, r < 16 → (r * r) % 16 ≤ 9 := by decide
    exact this _ h16
  have hlt := (a * a).isLt
  omega

theorem u32_mul_le (a b : BitVec 32) : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
  Nat.mul_le_mul (by have := a.isLt; omega) (by have := b.isLt; omega)

theorem u32_mul_hi_le (a b : BitVec 32) : (rvMulhu a b).toNat ≤ 2 ^ 32 - 2 := by
  have heq := u32_mul_exact a b
  have hle := u32_mul_le a b
  omega

theorem u32_add_cond_spec (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (cond ((a + b).ult b) 1#32 0#32).toNat = a.toNat + b.toNat ∧
    (cond ((a + b).ult b) 1#32 0#32).toNat ≤ 1 := by
  have ha := a.isLt; have hb := b.isLt
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := BitVec.toNat_add a b
  cases hc : (a + b).ult b
  · have hge : b.toNat ≤ (a + b).toNat := by
      rw [BitVec.ult, decide_eq_false_iff_not] at hc; omega
    simp only [Bool.cond_false, BitVec.toNat_ofNat]
    omega
  · have hlt : (a + b).toNat < b.toNat := by
      rw [BitVec.ult, decide_eq_true_eq] at hc; exact hc
    simp only [Bool.cond_true, BitVec.toNat_ofNat]
    omega

theorem wordsAt_split (base : BitVec 32) (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    ∀ (dm : Mem 32) (R : Mem 32 → Prop), (dm =⋆ wordsAt base ws ⋆ R) →
      ∃ F, (dm =⋆ Eq ((UInt32.ofBitVec (ws[i]'hi)).At (base + BitVec.ofNat 32 (4 * i))) ⋆ F) ∧
        ∀ w' dm',
          (dm' =⋆ Eq ((UInt32.ofBitVec w').At (base + BitVec.ofNat 32 (4 * i))) ⋆ F) →
          (dm' =⋆ wordsAt base (ws.set i w') ⋆ R) := by
  induction ws generalizing base i with
  | nil => cases hi
  | cons hd tl ih =>
    intro dm R hmem
    cases i with
    | zero =>
      refine ⟨wordsAt (base + 4#32) tl ⋆ R, ?_, fun w' dm' h' => ?_⟩
      · simp only [wordsAt, Nat.mul_zero, BitVec.add_zero,
          List.getElem_cons_zero] at hmem ⊢
        ecancel
      · simp only [List.set_cons_zero, wordsAt, Nat.mul_zero,
          BitVec.add_zero] at h' ⊢
        ecancel
    | succ k =>
      have hk : k < tl.length := Nat.lt_of_succ_lt_succ hi
      have hmem' : dm =⋆ wordsAt (base + 4#32) tl ⋆ (Eq ((UInt32.ofBitVec hd).At base) ⋆ R) := by
        simp only [wordsAt] at hmem; ecancel
      obtain ⟨F, hF, hRest⟩ := ih (base + 4#32) k hk dm _ hmem'
      have haddr : base + 4#32 + BitVec.ofNat 32 (4 * k) = base + BitVec.ofNat 32 (4 * (k + 1)) :=
        by
        rw [BitVec.add_assoc, show 4#32 + BitVec.ofNat 32 (4 * k) = BitVec.ofNat 32 (4 * (k + 1))
          by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
      rw [haddr] at hF
      refine ⟨F, ?_, fun w' dm' h' => ?_⟩
      · simpa only [List.getElem_cons_succ] using hF
      · rw [← haddr] at h'
        have h1 := hRest w' dm' h'
        have h2 : dm' =⋆ Eq ((UInt32.ofBitVec hd).At base) ⋆
            wordsAt (base + 4#32) (tl.set k w') ⋆ R := by ecancel
        simpa only [List.set_cons_succ, wordsAt] using h2

theorem wordsAt_read_cell {dm : Mem 32} {base : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} (hmem : dm =⋆ wordsAt base ws ⋆ R) (i : Nat) (hi : i < ws.length) :
    ∃ F, dm =⋆ Eq ((UInt32.ofBitVec (ws[i]'hi)).At (base + BitVec.ofNat 32 (4 * i))) ⋆ F :=
  let ⟨F, hF, _⟩ := wordsAt_split base ws i hi dm R hmem
  ⟨F, hF⟩

theorem montRed8FrameReadable_of_wordsAt {dm : Mem 32} {sp : BitVec 32} {frame : List (BitVec 32)}
    {R : Mem 32 → Prop} {t15 : BitVec 32}
    (hlen : frame.length = 20) (hmem : dm =⋆ wordsAt sp frame ⋆ R) :
    let T : Fe16 :=
      ⟨⟨frame[0]'(by omega), frame[1]'(by omega), frame[2]'(by omega), frame[3]'(by omega),
        frame[4]'(by omega), frame[5]'(by omega), frame[6]'(by omega), frame[7]'(by omega)⟩,
       ⟨frame[8]'(by omega), frame[9]'(by omega), frame[10]'(by omega), frame[11]'(by omega),
        frame[12]'(by omega), frame[13]'(by omega), frame[14]'(by omega), t15⟩⟩
    MontRed8FrameReadable dm sp T (frame[16]'(by omega)) (frame[17]'(by omega)) := by
  have rc := fun i (hi : i < frame.length) => wordsAt_read_cell hmem i hi
  refine ⟨⟨?_, rc 1 (by omega), rc 2 (by omega), rc 3 (by omega),
      rc 4 (by omega), rc 5 (by omega), rc 6 (by omega), rc 7 (by omega)⟩,
    rc 8 (by omega), rc 9 (by omega), rc 10 (by omega), rc 11 (by omega),
    rc 12 (by omega), rc 13 (by omega), rc 14 (by omega),
    rc 16 (by omega), rc 17 (by omega)⟩
  simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using rc 0 (by omega)

theorem fe16_val_of_take15 {frame : List (BitVec 32)} {t15 : BitVec 32} (hlen : frame.length = 20) :
    let T : Fe16 :=
      ⟨⟨frame[0]'(by omega), frame[1]'(by omega), frame[2]'(by omega), frame[3]'(by omega),
        frame[4]'(by omega), frame[5]'(by omega), frame[6]'(by omega), frame[7]'(by omega)⟩,
       ⟨frame[8]'(by omega), frame[9]'(by omega), frame[10]'(by omega), frame[11]'(by omega),
        frame[12]'(by omega), frame[13]'(by omega), frame[14]'(by omega), t15⟩⟩
    T.val = evalWords32 (frame.take 15) + 2 ^ 480 * t15.toNat := by
  match frame, hlen with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, _, _, _, _, _], _ =>
    simp only [Fe16.val, Fe8.val, List.take, evalWords32, LimbGrind.evalRadix, List.map_cons,
      List.map_nil, List.getElem_cons_zero, List.getElem_cons_succ]
    have hZ : ∀ (B a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Int),
        a0 + B * a1 + B^2 * a2 + B^3 * a3 + B^4 * a4 + B^5 * a5 + B^6 * a6 + B^7 * a7 +
        B^8 * (a8 + B * a9 + B^2 * a10 + B^3 * a11 + B^4 * a12 + B^5 * a13 + B^6 * a14 +
          B^7 * a15) =
        (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 +
          B * (a8 + B * (a9 + B * (a10 + B * (a11 + B * (a12 + B * (a13 + B * (a14 +
            B * 0))))))))))))))) +
        B^15 * a15 := by intros; grobner
    have hinst :=
      hZ (2 ^ 32) w0.toNat w1.toNat w2.toNat w3.toNat w4.toNat w5.toNat w6.toNat w7.toNat
      w8.toNat w9.toNat w10.toNat w11.toNat w12.toNat w13.toNat w14.toNat t15.toNat
    have hp : ∀ k : Nat, ((2 ^ 32 : Int) ^ k) = ((2 ^ (32 * k) : Nat) : Int) := fun k => by
      change (((2 ^ 32 : Nat) : Int) ^ k) = ((2 ^ (32 * k) : Nat) : Int)
      rw [← Int.natCast_pow, ← Nat.pow_mul]
    simp only [hp] at hinst
    exact Int.ofNat.inj (by simpa [Int.natCast_add, Int.natCast_mul] using hinst)

theorem isAligned_sub80 {sp0 : BitVec 32} (h : isAligned .W32 sp0 = true) :
    isAligned .W32 (sp0 + (-80 : Int64).toBitVec.setWidth 32) = true := by
  have hlt := sp0.isLt
  simp only [isAligned_iff_mod, MemWidth.bytes] at h ⊢
  have h80 : ((-80 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 80 := by decide
  rw [BitVec.toNat_add, h80]
  omega

theorem isAligned_add_mul4 {base : BitVec 32} (h : isAligned .W32 base = true) (k : Nat) :
    isAligned .W32 (base + BitVec.ofNat 32 (4 * k)) = true := by
  have hlt := base.isLt
  simp only [isAligned_iff_mod, MemWidth.bytes] at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem sw_wordsAt_step {img : ByteArray} {baseAddr sp : BitVec 32} {off sz idx : Nat}
    {rs2 : Reg} {d : MachineData 32} {ws : List (BitVec 32)} {R : Mem 32 → Prop}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : baseAddr.toNat % 2 = 0) (hfit : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hoff : off < img.size) (hidx : idx < ws.length) (hspAl : isAligned .W32 sp = true)
    (hsp : d.regs.get .sp = sp)
    (hdec : decodeAt img off = some (sz, ⟨.SW rs2 ⟨.sp, .int64 (Int64.ofNat (4 * idx))⟩⟩))
    (hmem : d.dmem =⋆ wordsAt sp ws ⋆ R)
    (hcont : ∀ dm',
      (dm' =⋆ wordsAt sp (ws.set idx (d.regs.get rs2)) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr) post
        ⟨⟨{ d with dmem := dm' }, pcAt baseAddr (off + sz)⟩,
          tr ++ [.fetch (baseAddr + BitVec.ofNat 32 off) sz,
                 .store (sp + BitVec.ofNat 32 (4 * idx)) .W32]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr) post
      ⟨⟨d, pcAt baseAddr off⟩, tr⟩ := by
  obtain ⟨F, hF, hRest⟩ := wordsAt_split sp ws idx hidx d.dmem R hmem
  have h1 := i64_setWidth32_ofNat (4 * idx)
  refine reloc_sw_step (off := off) (sz := sz) (rs1 := .sp) (rs2 := rs2)
    (imm := Int64.ofNat (4 * idx)) (old := ws[idx]'hidx) (R := F)
    hal hfit hoff hdec ?_ ?_ (fun dm' hdm' => ?_)
  · rw [hsp, h1]; exact hF
  · rw [hsp, h1]; exact isAligned_add_mul4 hspAl idx
  · rw [hsp, h1] at hdm' ⊢
    exact hcont dm' (hRest (d.regs.get rs2) dm' hdm')

theorem pcAt_and_not1 {base : BitVec 32} {off : Nat}
    (hal : base.toNat % 2 = 0) (hoff : off % 2 = 0) :
    (base + BitVec.ofNat 32 off) &&& ~~~1#32 = base + BitVec.ofNat 32 off := by
  have h2 : (base + BitVec.ofNat 32 off).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_one]
  cases i with
  | zero =>
    simp only [decide_true, Bool.not_true, Bool.and_false]
    have htb : (base + BitVec.ofNat 32 off).toNat.testBit 0 = false := by
      rw [Nat.testBit_zero, h2]; decide
    rw [BitVec.getElem_eq_testBit_toNat, htb]
  | succ j =>
    simp

theorem pcAt_of_ret {base : BitVec 32} {off : Nat}
    (hal : base.toNat % 2 = 0) (hoff : off % 2 = 0) :
    Int64.ofBitVec (((base + BitVec.ofNat 32 off) &&& ~~~1#32).zeroExtend 64) =
      pcAt base off := by
  rw [pcAt_and_not1 hal hoff]; rfl

theorem jal_i64_delta (a b : Nat) (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) :
    (Int64.ofNat b - Int64.ofNat a).toInt = (b : Int) - (a : Int) := by
  change (BitVec.ofNat 64 b - BitVec.ofNat 64 a).toInt = (b : Int) - (a : Int)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  have h2 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  split <;> omega

/-! ## 2. Shared 712-Byte `FE_SQR_COMPACT` Image (`c0@0x474`, `c1@0x724`, `c2@0x670`) -/

noncomputable def feSqrCompactHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x474 0x73c

noncomputable def feSqrCompactSubr : ByteArray :=
  bioHalfwordsToBytes feSqrCompactHws

theorem feSqrCompactSubr_size : feSqrCompactSubr.size = 712 := by
  rw [feSqrCompactSubr, size_bioHalfwordsToBytes]; decide

theorem feSqrCompact_subimage_ecdh_3core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) feSqrCompactSubr 0#32 0x474#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

theorem feSqrCompact_subimage_ecdh_3core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) feSqrCompactSubr 0#32 0x724#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

theorem feSqrCompact_subimage_ecdh_3core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) feSqrCompactSubr 0#32 0x670#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 3. Outlined Comba Helpers & Arithmetic Lemmas -/

noncomputable def sqcCmacOps : List (Nat × Operation) :=
  [(4, .ADD .t0 .t0 .a3), (4, .SLTU .a3 .t0 .a3),
   (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4),
   (4, .SLTU .a4 .t1 .a4), (2, .ADD .t2 .t2 .a4)]

noncomputable def sqcCmacOddOps : List (Nat × Operation) :=
  [(4, .ADD .t0 .t0 .a3), (4, .SLTU .a3 .t0 .a3),
   (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4),
   (4, .SLTU .a4 .t1 .a4), (4, .ADD .t2 .t2 .a4)]

noncomputable def sqcFinOddOps : List (Nat × Operation) :=
  [(4, .SRLI .a4 .t0 31), (2, .SLLI .t0 .t0 1),
   (2, .ADD .t0 .t0 .a5), (2, .ADD .t0 .t0 .a0),
   (2, .ADD .a3 .x0 .t0), (4, .SLTU .a0 .a3 .a0),
   (2, .ADD .a0 .a0 .a4), (2, .ADD .t0 .x0 .t1),
   (2, .ADD .t1 .x0 .t2)]

noncomputable def sqcFinEvenOps : List (Nat × Operation) :=
  [(4, .SRLI .a5 .t0 31), (2, .SLLI .t0 .t0 1),
   (2, .ADD .a3 .a3 .a0), (2, .ADD .a3 .a3 .t0),
   (2, .ADD .a0 .x0 .a4), (4, .SLTU .t0 .a3 .t0),
   (2, .ADD .a0 .a0 .t0), (2, .ADD .t0 .x0 .t1),
   (2, .ADD .t1 .x0 .t2)]

private theorem cmac_arith (t0 t1 t2 lo hi : BitVec 32)
    (hhi : hi.toNat ≤ 2 ^ 32 - 2) (ht2 : t2.toNat ≤ 4) :
    let t0' := t0 + lo
    let c0 := cond (t0'.ult lo) 1#32 0#32
    let hi' := hi + c0
    let t1' := t1 + hi'
    let c1 := cond (t1'.ult hi') 1#32 0#32
    let t2' := t2 + c1
    t0'.toNat + 2 ^ 32 * t1'.toNat + 2 ^ 64 * t2'.toNat =
      t0.toNat + 2 ^ 32 * t1.toNat + 2 ^ 64 * t2.toNat + lo.toNat + 2 ^ 32 * hi.toNat := by
  dsimp only
  obtain ⟨h1, hc0⟩ := u32_add_cond_spec t0 lo
  let hi' := hi + cond ((t0 + lo).ult lo) 1#32 0#32
  have hhi' : hi'.toNat = hi.toNat + (cond ((t0 + lo).ult lo) 1#32 0#32).toNat := by
    dsimp only [hi']; rw [BitVec.toNat_add]; omega
  obtain ⟨h2, hc1⟩ := u32_add_cond_spec t1 hi'
  have ht2' : (t2 + cond ((t1 + hi').ult hi') 1#32 0#32).toNat =
      t2.toNat + (cond ((t1 + hi').ult hi') 1#32 0#32).toNat := by
    rw [BitVec.toNat_add]; omega
  change (t0 + lo).toNat + 2 ^ 32 * (t1 + hi').toNat +
      2 ^ 64 * (t2 + cond ((t1 + hi').ult hi') 1#32 0#32).toNat = _
  rw [ht2']
  omega

private theorem finOdd_arith (t0 a0 a5 : BitVec 32) (ha5 : a5.toNat ≤ 1) :
    let hi := t0.ushiftRight 31
    let d := (t0 <<< 1) + a5
    let out := d + a0
    let c := cond (out.ult a0) 1#32 0#32
    let a0' := c + hi
    out.toNat + 2 ^ 32 * a0'.toNat = 2 * t0.toNat + a5.toNat + a0.toNat ∧
    a0'.toNat ≤ 2 := by
  dsimp only
  have hsh : (t0 <<< 1).toNat + 2 ^ 32 * (t0.ushiftRight 31).toNat = 2 * t0.toNat ∧
      (t0 <<< 1).toNat % 2 = 0 ∧ (t0.ushiftRight 31).toNat ≤ 1 := by
    have ht := t0.isLt
    have hlo : (t0 <<< 1).toNat = (t0.toNat * 2) % 2 ^ 32 := by
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hhi : (t0.ushiftRight 31).toNat = t0.toNat / 2 ^ 31 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hlo, hhi]
    omega
  have hd : ((t0 <<< 1) + a5).toNat = (t0 <<< 1).toNat + a5.toNat := by
    have hlt := (t0 <<< 1).isLt; rw [BitVec.toNat_add]; omega
  obtain ⟨hadd, hc⟩ := u32_add_cond_spec ((t0 <<< 1) + a5) a0
  have ha0' : (cond (((t0 <<< 1) + a5 + a0).ult a0) 1#32 0#32 + t0.ushiftRight 31).toNat =
      (cond (((t0 <<< 1) + a5 + a0).ult a0) 1#32 0#32).toNat + (t0.ushiftRight 31).toNat := by
    rw [BitVec.toNat_add]; omega
  rw [ha0']
  constructor <;> omega

private theorem finEven_arith (t0 a0 sqLo sqHi : BitVec 32)
    (ha0 : a0.toNat ≤ 2) (hlo : sqLo.toNat ≤ 2 ^ 32 - 7) (hhi : sqHi.toNat ≤ 2 ^ 32 - 2) :
    let a5' := t0.ushiftRight 31
    let d := t0 <<< 1
    let out := (sqLo + a0) + d
    let c := cond (out.ult d) 1#32 0#32
    let a0' := sqHi + c
    out.toNat + 2 ^ 32 * (a0'.toNat + a5'.toNat) =
      2 * t0.toNat + sqLo.toNat + 2 ^ 32 * sqHi.toNat + a0.toNat ∧
    a5'.toNat ≤ 1 := by
  dsimp only
  have hsh : (t0 <<< 1).toNat + 2 ^ 32 * (t0.ushiftRight 31).toNat = 2 * t0.toNat ∧
      (t0.ushiftRight 31).toNat ≤ 1 := by
    have ht := t0.isLt
    have hlo : (t0 <<< 1).toNat = (t0.toNat * 2) % 2 ^ 32 := by
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hhi : (t0.ushiftRight 31).toNat = t0.toNat / 2 ^ 31 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hlo, hhi]
    omega
  have hsa : (sqLo + a0).toNat = sqLo.toNat + a0.toNat := by rw [BitVec.toNat_add]; omega
  obtain ⟨hadd, hc⟩ := u32_add_cond_spec (sqLo + a0) (t0 <<< 1)
  have ha0' : (sqHi + cond ((sqLo + a0 + (t0 <<< 1)).ult (t0 <<< 1)) 1#32 0#32).toNat =
      sqHi.toNat + (cond ((sqLo + a0 + (t0 <<< 1)).ult (t0 <<< 1)) 1#32 0#32).toNat := by
    rw [BitVec.toNat_add]; omega
  rw [ha0']
  exact ⟨by omega, hsh.2⟩

def SqrOperandsOk (rf : RegFile 32) (x : Fe8) : Prop :=
  rf.get .a1 = x.l0 ∧ rf.get .a2 = x.l1 ∧ rf.get .s0 = x.l2 ∧ rf.get .s1 = x.l3 ∧
  rf.get .gp = x.l4 ∧ rf.get .tp = x.l5 ∧ rf.get .x26 = x.l6 ∧ rf.get .x27 = x.l7

def fe8RegVal (x : Fe8) : Reg → BitVec 32
  | .a1 => x.l0 | .a2 => x.l1 | .s0 => x.l2 | .s1 => x.l3
  | .gp => x.l4 | .tp => x.l5 | .x26 => x.l6 | .x27 => x.l7
  | _ => 0#32

def isFe8OpReg : Reg → Bool
  | .a1 | .a2 | .s0 | .s1 | .gp | .tp | .x26 | .x27 => true
  | _ => false

theorem fe8RegVal_eq {rf : RegFile 32} {x : Fe8} (h : SqrOperandsOk rf x) {r : Reg}
    (hr : isFe8OpReg r = true) : rf.get r = fe8RegVal x r := by
  cases r <;> simp [isFe8OpReg] at hr
  all_goals simp [fe8RegVal, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]

private theorem evalAluOps_sqcCmac (rf : RegFile 32) :
    let rf' := evalAluOps rf sqcCmacOps
    let t0' := rf.get .t0 + rf.get .a3
    let c0 := cond (t0'.ult (rf.get .a3)) 1#32 0#32
    let hi' := rf.get .a4 + c0
    let t1' := rf.get .t1 + hi'
    let c1 := cond (t1'.ult hi') 1#32 0#32
    let t2' := rf.get .t2 + c1
    rf'.get .t0 = t0' ∧ rf'.get .t1 = t1' ∧ rf'.get .t2 = t2' ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a5 = rf.get .a5 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    (∀ x, SqrOperandsOk rf x → SqrOperandsOk rf' x) := by
  cases rf
  dsimp only [evalAluOps, evalAluOp32, sqcCmacOps, RegFile.get, RegFile.set, SqrOperandsOk]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

private theorem evalAluOps_sqcCmacOdd (rf : RegFile 32) :
    evalAluOps rf sqcCmacOddOps = evalAluOps rf sqcCmacOps := by
  cases rf
  dsimp only [evalAluOps, evalAluOp32, sqcCmacOddOps, sqcCmacOps, RegFile.get, RegFile.set]

private theorem evalAluOps_sqcFinOdd (rf : RegFile 32) :
    let rf' := evalAluOps rf sqcFinOddOps
    let hi := (rf.get .t0).ushiftRight 31
    let out := ((rf.get .t0 <<< 1) + rf.get .a5) + rf.get .a0
    let c := cond (out.ult (rf.get .a0)) 1#32 0#32
    rf'.get .a3 = out ∧ rf'.get .a0 = c + hi ∧
    rf'.get .t0 = rf.get .t1 ∧ rf'.get .t1 = rf.get .t2 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .a5 = rf.get .a5 ∧ rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    (∀ x, SqrOperandsOk rf x → SqrOperandsOk rf' x) := by
  cases rf
  dsimp only [evalAluOps, evalAluOp32, sqcFinOddOps, RegFile.get, RegFile.set, SqrOperandsOk]
  rw [BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

private theorem evalAluOps_sqcFinEven (rf : RegFile 32) :
    let rf' := evalAluOps rf sqcFinEvenOps
    let a5' := (rf.get .t0).ushiftRight 31
    let dd := rf.get .t0 <<< 1
    let out := (rf.get .a3 + rf.get .a0) + dd
    let c := cond (out.ult dd) 1#32 0#32
    rf'.get .a3 = out ∧ rf'.get .a0 = rf.get .a4 + c ∧ rf'.get .a5 = a5' ∧
    rf'.get .t0 = rf.get .t1 ∧ rf'.get .t1 = rf.get .t2 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    (∀ x, SqrOperandsOk rf x → SqrOperandsOk rf' x) := by
  cases rf
  dsimp only [evalAluOps, evalAluOp32, sqcFinEvenOps, RegFile.get, RegFile.set, SqrOperandsOk]
  rw [BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

private theorem sqc_cmac_helper_spec {subrBase retPc : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hra : d.regs.get .ra = retPc) :
    let t0' := d.regs.get .t0 + d.regs.get .a3
    let c0 := cond (t0'.ult (d.regs.get .a3)) 1#32 0#32
    let hi' := d.regs.get .a4 + c0
    let t1' := d.regs.get .t1 + hi'
    let c1 := cond (t1'.ult hi') 1#32 0#32
    let t2' := d.regs.get .t2 + c1
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec ((retPc &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .t0 = t0' ∧ st.ms.data.regs.get .t1 = t1' ∧
        st.ms.data.regs.get .t2 = t2' ∧ st.ms.data.regs.get .a0 = d.regs.get .a0 ∧
        st.ms.data.regs.get .a5 = d.regs.get .a5 ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
        (∀ x, SqrOperandsOk d.regs x → SqrOperandsOk st.ms.data.regs x) ∧
        st.leak = tr ++ aluBlockLeak subrBase 0 sqcCmacOps ++
          [.fetch (subrBase + 18#32) 2, .jalr (retPc &&& ~~~1#32)])
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz := feSqrCompactSubr_size
  refine reloc_aluBlock_step sqcCmacOps hal hfit
    (decodeAluBlock_of_hws (hws := feSqrCompactHws) (off := 0) (ops := sqcCmacOps)
      (by decide) (by decide)) ?_
  have h18 : 0 + blockByteSize sqcCmacOps = 18 := rfl
  rw [h18]
  refine reloc_ret_step (off := 18) (sz := 2) hal hfit (by omega)
    (decodeAt_of_hws (hws := feSqrCompactHws) (off := 18) (by decide) (by decide)) ?_
  have he := evalAluOps_sqcCmac d.regs; dsimp only at he
  refine .done _ ⟨by rw [he.2.2.2.2.2.2.1, hra], rfl, he.1, he.2.1, he.2.2.1,
    he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.2, ?_⟩
  rw [he.2.2.2.2.2.2.1, hra]

private theorem sqc_finOdd_helper_spec {subrBase retPc : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hra : d.regs.get .ra = retPc) :
    let hi := (d.regs.get .t0).ushiftRight 31
    let out := ((d.regs.get .t0 <<< 1) + d.regs.get .a5) + d.regs.get .a0
    let c := cond (out.ult (d.regs.get .a0)) 1#32 0#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec ((retPc &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a3 = out ∧ st.ms.data.regs.get .a0 = c + hi ∧
        st.ms.data.regs.get .t0 = d.regs.get .t1 ∧ st.ms.data.regs.get .t1 = d.regs.get .t2 ∧
        st.ms.data.regs.get .t2 = d.regs.get .t2 ∧ st.ms.data.regs.get .a5 = d.regs.get .a5 ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        (∀ x, SqrOperandsOk d.regs x → SqrOperandsOk st.ms.data.regs x) ∧
        st.leak = tr ++ aluBlockLeak subrBase 40 sqcFinOddOps ++
          [.fetch (subrBase + 62#32) 2, .jalr (retPc &&& ~~~1#32)])
      ⟨⟨d, pcAt subrBase 40⟩, tr⟩ := by
  have hsz := feSqrCompactSubr_size
  refine reloc_aluBlock_step sqcFinOddOps hal hfit
    (decodeAluBlock_of_hws (hws := feSqrCompactHws) (off := 40) (ops := sqcFinOddOps)
      (by decide) (by decide)) ?_
  have h62 : 40 + blockByteSize sqcFinOddOps = 62 := rfl
  rw [h62]
  refine reloc_ret_step (off := 62) (sz := 2) hal hfit (by omega)
    (decodeAt_of_hws (hws := feSqrCompactHws) (off := 62) (by decide) (by decide)) ?_
  have he := evalAluOps_sqcFinOdd d.regs; dsimp only at he
  refine .done _ ⟨by rw [he.2.2.2.2.2.2.2.1, hra], rfl, he.1, he.2.1, he.2.2.1, he.2.2.2.1,
    he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2, ?_⟩
  rw [he.2.2.2.2.2.2.2.1, hra]

private theorem sqc_finEven_helper_spec {subrBase retPc : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hra : d.regs.get .ra = retPc) :
    let a5' := (d.regs.get .t0).ushiftRight 31
    let dd := d.regs.get .t0 <<< 1
    let out := (d.regs.get .a3 + d.regs.get .a0) + dd
    let c := cond (out.ult dd) 1#32 0#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec ((retPc &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a3 = out ∧ st.ms.data.regs.get .a0 = d.regs.get .a4 + c ∧
        st.ms.data.regs.get .a5 = a5' ∧
        st.ms.data.regs.get .t0 = d.regs.get .t1 ∧ st.ms.data.regs.get .t1 = d.regs.get .t2 ∧
        st.ms.data.regs.get .t2 = d.regs.get .t2 ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
        (∀ x, SqrOperandsOk d.regs x → SqrOperandsOk st.ms.data.regs x) ∧
        st.leak = tr ++ aluBlockLeak subrBase 64 sqcFinEvenOps ++
          [.fetch (subrBase + 86#32) 2, .jalr (retPc &&& ~~~1#32)])
      ⟨⟨d, pcAt subrBase 64⟩, tr⟩ := by
  have hsz := feSqrCompactSubr_size
  refine reloc_aluBlock_step sqcFinEvenOps hal hfit
    (decodeAluBlock_of_hws (hws := feSqrCompactHws) (off := 64) (ops := sqcFinEvenOps)
      (by decide) (by decide)) ?_
  have h86 : 64 + blockByteSize sqcFinEvenOps = 86 := rfl
  rw [h86]
  refine reloc_ret_step (off := 86) (sz := 2) hal hfit (by omega)
    (decodeAt_of_hws (hws := feSqrCompactHws) (off := 86) (by decide) (by decide)) ?_
  have he := evalAluOps_sqcFinEven d.regs; dsimp only at he
  refine .done _ ⟨by rw [he.2.2.2.2.2.2.2.1, hra], rfl, he.1, he.2.1, he.2.2.1, he.2.2.2.1,
    he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2, ?_⟩
  rw [he.2.2.2.2.2.2.2.1, hra]

/-! ## 4. Data-Driven 14-Column `SqrCmd` Script (`nLimbs ∈ {0, 1, 2, 3}`) -/

inductive SqrCmd where
  | cm1 (rx ry : Reg) (off : Nat)
  | oc (rx ry : Reg) (off : Nat)
  | noc2 (rx ry : Reg) (off : Nat)
  | c1z (rx ry : Reg) (off : Nat)
  | ofo (k : Nat) (off : Nat)
  | ocOdd (k : Nat) (rx ry : Reg) (off : Nat)
  | ofe (k : Nat) (r : Reg) (off : Nat)
  deriving DecidableEq

def SqrCmd.size : SqrCmd → Nat
  | .cm1 _ _ _ => 24
  | .oc _ _ _ => 12
  | .noc2 _ _ _ => 20
  | .c1z _ _ _ => 20
  | .ofo _ _ => 4
  | .ocOdd _ _ _ _ => 12
  | .ofe _ _ _ => 12

noncomputable def sqrCmdLeak (base sp : BitVec 32) : SqrCmd → LeakTrace 32
  | .cm1 rx ry off =>
    aluBlockLeak base off
      [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry), (4, .ADD .t0 .t0 .a3),
       (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4),
       (4, .SLTU .t2 .t1 .a4)]
  | .oc rx ry off =>
    aluBlockLeak base off [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)] ++
    [.fetch (base + BitVec.ofNat 32 (off + 8)) 4, .jump] ++
    aluBlockLeak base 0 sqcCmacOps ++
    [.fetch (base + 18#32) 2, .jalr (base + BitVec.ofNat 32 (off + 12))]
  | .noc2 rx ry off =>
    aluBlockLeak base off
      [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry), (4, .ADD .t0 .t0 .a3),
       (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4)]
  | .c1z rx ry off =>
    aluBlockLeak base off
      [(4, .MUL .a3 rx ry), (4, .MULHU .t1 rx ry), (4, .ADD .t0 .t0 .a3),
       (4, .SLTU .a3 .t0 .a3), (4, .ADD .t1 .t1 .a3)]
  | .ofo k off =>
    [.fetch (base + BitVec.ofNat 32 off) 2, .jump] ++
    aluBlockLeak base 40 sqcFinOddOps ++
    [.fetch (base + 62#32) 2, .jalr (base + BitVec.ofNat 32 (off + 2)),
     .fetch (base + BitVec.ofNat 32 (off + 2)) 2, .store (sp + BitVec.ofNat 32 (4 * k)) .W32]
  | .ocOdd k rx ry off =>
    aluBlockLeak base off [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)] ++
    [.fetch (base + BitVec.ofNat 32 (off + 8)) 2, .jump] ++
    aluBlockLeak base 20 sqcCmacOddOps ++
    aluBlockLeak base 40 sqcFinOddOps ++
    [.fetch (base + 62#32) 2, .jalr (base + BitVec.ofNat 32 (off + 10)),
     .fetch (base + BitVec.ofNat 32 (off + 10)) 2, .store (sp + BitVec.ofNat 32 (4 * k)) .W32]
  | .ofe k r off =>
    aluBlockLeak base off [(4, .MUL .a3 r r), (4, .MULHU .a4 r r)] ++
    [.fetch (base + BitVec.ofNat 32 (off + 8)) 2, .jump] ++
    aluBlockLeak base 64 sqcFinEvenOps ++
    [.fetch (base + 86#32) 2, .jalr (base + BitVec.ofNat 32 (off + 10)),
     .fetch (base + BitVec.ofNat 32 (off + 10)) 2, .store (sp + BitVec.ofNat 32 (4 * k)) .W32]

noncomputable def sqrCmdsLeak (base sp : BitVec 32) : List SqrCmd → LeakTrace 32
  | [] => []
  | c :: rest => sqrCmdLeak base sp c ++ sqrCmdsLeak base sp rest

def sqrAccVal (rf : RegFile 32) : Nat → Nat
  | 0 => 0
  | 1 => (rf.get .t0).toNat
  | 2 => (rf.get .t0).toNat + 2 ^ 32 * (rf.get .t1).toNat
  | _ => (rf.get .t0).toNat + 2 ^ 32 * (rf.get .t1).toNat + 2 ^ 64 * (rf.get .t2).toNat

def sqrCmdTerm (x : Fe8) (col : Nat) : SqrCmd → Nat
  | .cm1 rx ry _ | .oc rx ry _ | .noc2 rx ry _ | .c1z rx ry _ =>
    2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) * 2 ^ (32 * col)
  | .ofo _ _ => 0
  | .ocOdd _ rx ry _ => 2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) * 2 ^ (32 * col)
  | .ofe _ r _ => ((fe8RegVal x r).toNat * (fe8RegVal x r).toNat) * 2 ^ (32 * col)

def sqrCmdNextCol (col : Nat) : SqrCmd → Nat
  | .ofo _ _ | .ocOdd _ _ _ _ | .ofe _ _ _ => col + 1
  | _ => col

def maxProd32 : Nat := (2 ^ 32 - 1) * (2 ^ 32 - 1)

def sqrCmdNextMaxS (maxS : Nat) : SqrCmd → Nat
  | .cm1 _ _ _ | .oc _ _ _ | .noc2 _ _ _ | .c1z _ _ _ => maxS + maxProd32
  | .ofo _ _ | .ofe _ _ _ => maxS / 2 ^ 32
  | .ocOdd _ _ _ _ => (maxS + maxProd32) / 2 ^ 32

def sqrCmdNextLimbs (nLimbs : Nat) : SqrCmd → Nat
  | .cm1 _ _ _ | .oc _ _ _ => 3
  | .noc2 _ _ _ | .c1z _ _ _ => 2
  | .ofo _ _ | .ofe _ _ _ => nLimbs - 1
  | .ocOdd _ _ _ _ => 2

structure SqrInv (x : Fe8) (sp : BitVec 32) (col nLimbs maxS acc : Nat)
    (rf : RegFile 32) (frame : List (BitVec 32)) : Prop where
  ops : SqrOperandsOk rf x
  hsp : rf.get .sp = sp
  hlen : frame.length = 20
  hcol : col ≤ 15
  ha5 : if col % 2 = 1 then (rf.get .a5).toNat ≤ 1 else True
  ha0 : if col % 2 = 0 then (rf.get .a0).toNat ≤ 2 else True
  hmax : sqrAccVal rf nLimbs ≤ maxS
  hmaxB : maxS < 5 * 2 ^ 64
  hsum :
    evalWords32 (frame.take col) +
      2 ^ (32 * col) *
        ((rf.get .a0).toNat + (if col % 2 = 1 then (rf.get .a5).toNat else 0) +
          2 * sqrAccVal rf nLimbs) =
      acc

noncomputable def checkSqrCmd (col off nLimbs maxS : Nat) (c : SqrCmd) : Bool :=
  (off % 2 == 0) && (off + c.size ≤ 708) && (sqrCmdNextMaxS maxS c < 5 * 2 ^ 64) &&
  match c with
  | .cm1 rx ry o =>
    o == off && isFe8OpReg rx && isFe8OpReg ry && nLimbs == 2 &&
    decide (decodeHwsAluBlock feSqrCompactHws (o / 2) 7 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry), (4, .ADD .t0 .t0 .a3),
            (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4),
            (4, .SLTU .t2 .t1 .a4)])
  | .oc rx ry o =>
    o == off && isFe8OpReg rx && isFe8OpReg ry && nLimbs == 3 &&
    decide (decodeHwsAluBlock feSqrCompactHws (o / 2) 2 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)]) &&
    decide (decodeHwsAt feSqrCompactHws ((o + 8) / 2) =
      some (4, (⟨.JAL .ra (.int64 (-(Int64.ofNat (o + 8))))⟩ : Instr)))
  | .noc2 rx ry o =>
    o == off && isFe8OpReg rx && isFe8OpReg ry && nLimbs == 2 && (maxS + maxProd32 < 2 ^ 64) &&
    decide (decodeHwsAluBlock feSqrCompactHws (o / 2) 6 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry), (4, .ADD .t0 .t0 .a3),
            (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4)])
  | .c1z rx ry o =>
    o == off && isFe8OpReg rx && isFe8OpReg ry && nLimbs == 1 &&
    decide (decodeHwsAluBlock feSqrCompactHws (o / 2) 5 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .t1 rx ry), (4, .ADD .t0 .t0 .a3),
            (4, .SLTU .a3 .t0 .a3), (4, .ADD .t1 .t1 .a3)])
  | .ofo k o =>
    o == off && k == col && col % 2 == 1 && col < 15 && (1 ≤ nLimbs) && (nLimbs ≤ 3) &&
    decide (decodeHwsAt feSqrCompactHws (o / 2) =
      some (2, (⟨.JAL .ra (.int64 (Int64.ofNat 40 - Int64.ofNat o))⟩ : Instr))) &&
    decide (decodeHwsAt feSqrCompactHws ((o + 2) / 2) =
      some (2, (⟨.SW .a3 ⟨.sp, .int64 (Int64.ofNat (4 * k))⟩⟩ : Instr)))
  | .ocOdd k rx ry o =>
    o == off && k == col && col % 2 == 1 && col < 15 && nLimbs == 3 &&
    isFe8OpReg rx && isFe8OpReg ry &&
    decide (decodeHwsAluBlock feSqrCompactHws (o / 2) 2 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)]) &&
    decide (decodeHwsAt feSqrCompactHws ((o + 8) / 2) =
      some (2, (⟨.JAL .ra (.int64 (Int64.ofNat 20 - Int64.ofNat (o + 8)))⟩ : Instr))) &&
    decide (decodeHwsAt feSqrCompactHws ((o + 10) / 2) =
      some (2, (⟨.SW .a3 ⟨.sp, .int64 (Int64.ofNat (4 * k))⟩⟩ : Instr)))
  | .ofe k r o =>
    o == off && k == col && col % 2 == 0 && col < 15 && isFe8OpReg r &&
    (1 ≤ nLimbs) && (nLimbs ≤ 3) &&
    decide (decodeHwsAluBlock feSqrCompactHws (o / 2) 2 =
      some [(4, .MUL .a3 r r), (4, .MULHU .a4 r r)]) &&
    decide (decodeHwsAt feSqrCompactHws ((o + 8) / 2) =
      some (2, (⟨.JAL .ra (.int64 (Int64.ofNat 64 - Int64.ofNat (o + 8)))⟩ : Instr))) &&
    decide (decodeHwsAt feSqrCompactHws ((o + 10) / 2) =
      some (2, (⟨.SW .a3 ⟨.sp, .int64 (Int64.ofNat (4 * k))⟩⟩ : Instr)))

private theorem evalWords32_set_take (frame : List (BitVec 32)) (k : Nat) (w : BitVec 32)
    (hk : k < frame.length) :
    evalWords32 ((frame.set k w).take (k + 1)) =
      evalWords32 (frame.take k) + 2 ^ (32 * k) * w.toNat := by
  have h1 : (frame.set k w).take (k + 1) = frame.take k ++ [w] := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 _
      rw [List.getElem_take, List.getElem_set]
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte]
        have hlen : (frame.take i).length = i := by
          rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
        rw [List.getElem_append_right (by omega)]
        simp [hlen]
      · simp only [Ne.symm hik, ↓reduceIte]
        have hi2 : i < (frame.take k).length := by
          simp only [List.length_take, List.length_set] at hi1 ⊢; omega
        rw [List.getElem_append_left hi2, List.getElem_take]
  rw [h1, evalWords32_append]
  have hlen : (frame.take k).length = k := by simp; omega
  rw [hlen]
  simp only [evalWords32, LimbGrind.evalRadix, List.map_cons, List.map_nil, Nat.mul_zero,
    Nat.add_zero]

private theorem drop15_set_lt (frame : List (BitVec 32)) (k : Nat) (w : BitVec 32) (hk : k < 15) :
    (frame.set k w).drop 15 = frame.drop 15 := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    rw [List.getElem_drop, List.getElem_drop, List.getElem_set]
    have hne : k ≠ 15 + i := by omega
    simp [hne]

private theorem sqrAccVal_shift (rf rf' : RegFile 32) (nLimbs : Nat)
    (h1 : 1 ≤ nLimbs) (h3 : nLimbs ≤ 3)
    (ht0 : rf'.get .t0 = rf.get .t1) (ht1 : rf'.get .t1 = rf.get .t2) :
    sqrAccVal rf nLimbs = (rf.get .t0).toNat + 2 ^ 32 * sqrAccVal rf' (nLimbs - 1) := by
  match nLimbs, h1, h3 with
  | 1, _, _ => simp [sqrAccVal]
  | 2, _, _ => simp [sqrAccVal, ht0]
  | 3, _, _ => simp [sqrAccVal, ht0, ht1]; omega

private theorem evalAluOps_append (rf : RegFile 32) (a b : List (Nat × Operation)) :
    evalAluOps rf (a ++ b) = evalAluOps (evalAluOps rf a) b := by
  induction a generalizing rf with
  | nil => rfl
  | cons hd tl ih => exact ih (evalAluOp32 hd.2 rf)

private theorem isFe8OpReg_ne_scratch {r rd : Reg} (hr : isFe8OpReg r = true)
    (hs : rd = .a3 ∨ rd = .a4 ∨ rd = .t0 ∨ rd = .t1 ∨ rd = .t2 ∨ rd = .a0 ∨ rd = .a5 ∨
          rd = .sp ∨ rd = .ra) : r ≠ rd := by
  cases r <;> simp [isFe8OpReg] at hr
  all_goals rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem sqrOperands_set_scratch {rf : RegFile 32} {x : Fe8} {rd : Reg} {v : BitVec 32}
    (h : SqrOperandsOk rf x)
    (hs : rd = .a3 ∨ rd = .a4 ∨ rd = .t0 ∨ rd = .t1 ∨ rd = .t2 ∨ rd = .a0 ∨ rd = .a5 ∨
          rd = .sp ∨ rd = .ra) :
    SqrOperandsOk (rf.set rd v) x :=
  ⟨(RegFile.get_set_of_ne rf (isFe8OpReg_ne_scratch (r := .a1) rfl hs).symm v).trans h.1,
   (RegFile.get_set_of_ne rf (isFe8OpReg_ne_scratch (r := .a2) rfl hs).symm v).trans h.2.1,
   (RegFile.get_set_of_ne rf (isFe8OpReg_ne_scratch (r := .s0) rfl hs).symm v).trans h.2.2.1,
   (RegFile.get_set_of_ne rf (isFe8OpReg_ne_scratch (r := .s1) rfl hs).symm v).trans h.2.2.2.1,
   (RegFile.get_set_of_ne rf (isFe8OpReg_ne_scratch (r := .gp) rfl hs).symm v).trans h.2.2.2.2.1,
   (RegFile.get_set_of_ne rf (isFe8OpReg_ne_scratch (r := .tp) rfl hs).symm v).trans h.2.2.2.2.2.1,
   (RegFile.get_set_of_ne rf (isFe8OpReg_ne_scratch (r := .x26) rfl hs).symm v).trans
     h.2.2.2.2.2.2.1,
   (RegFile.get_set_of_ne rf (isFe8OpReg_ne_scratch (r := .x27) rfl hs).symm v).trans
     h.2.2.2.2.2.2.2⟩

private theorem eval_mulPair {rf : RegFile 32} {x : Fe8} {rx ry : Reg}
    (h : SqrOperandsOk rf x) (hrx : isFe8OpReg rx = true) (hry : isFe8OpReg ry = true) :
    let rf' := evalAluOps rf [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)]
    rf'.get .a3 = fe8RegVal x rx * fe8RegVal x ry ∧
    rf'.get .a4 = rvMulhu (fe8RegVal x rx) (fe8RegVal x ry) ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a5 = rf.get .a5 ∧
    rf'.get .sp = rf.get .sp ∧ SqrOperandsOk rf' x := by
  have hrxE := fe8RegVal_eq h hrx
  have hryE := fe8RegVal_eq h hry
  have hrxA3 : Reg.a3 ≠ rx := (isFe8OpReg_ne_scratch hrx (Or.inl rfl)).symm
  have hryA3 : Reg.a3 ≠ ry := (isFe8OpReg_ne_scratch hry (Or.inl rfl)).symm
  have h1 : SqrOperandsOk (rf.set .a3 (rf.get rx * rf.get ry)) x :=
    sqrOperands_set_scratch h (Or.inl rfl)
  dsimp only [evalAluOps, evalAluOp32]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sqrOperands_set_scratch h1 (Or.inr (Or.inl rfl))⟩
  · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hrxE, hryE]
  · rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ hrxA3,
      RegFile.get_set_of_ne _ hryA3, hrxE, hryE]
  · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
  · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
  · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
  · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
  · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
  · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]

private theorem set_ra_operands {rf : RegFile 32} {x : Fe8} {v : BitVec 32}
    (h : SqrOperandsOk rf x) : SqrOperandsOk (rf.set .ra v) x :=
  ⟨(RegFile.get_set_of_ne rf (by decide) v).trans h.1,
   (RegFile.get_set_of_ne rf (by decide) v).trans h.2.1,
   (RegFile.get_set_of_ne rf (by decide) v).trans h.2.2.1,
   (RegFile.get_set_of_ne rf (by decide) v).trans h.2.2.2.1,
   (RegFile.get_set_of_ne rf (by decide) v).trans h.2.2.2.2.1,
   (RegFile.get_set_of_ne rf (by decide) v).trans h.2.2.2.2.2.1,
   (RegFile.get_set_of_ne rf (by decide) v).trans h.2.2.2.2.2.2.1,
   (RegFile.get_set_of_ne rf (by decide) v).trans h.2.2.2.2.2.2.2⟩

private theorem sqrCmd_cm1 {subrBase sp : BitVec 32} {x : Fe8} {col off maxS acc : Nat}
    {rx ry : Reg} {d : MachineData 32} {frame : List (BitVec 32)}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hoffEv : off % 2 = 0) (hmaxNext : maxS + maxProd32 < 5 * 2 ^ 64)
    (hrx : isFe8OpReg rx = true) (hry : isFe8OpReg ry = true)
    (halu : decodeHwsAluBlock feSqrCompactHws (off / 2) 7 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry), (4, .ADD .t0 .t0 .a3),
            (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4),
            (4, .SLTU .t2 .t1 .a4)])
    (hinv : SqrInv x sp col 2 maxS acc d.regs frame)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (off + 24) ∧
        (∃ frame', frame'.length = 20 ∧ frame'.drop 15 = frame.drop 15 ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          SqrInv x sp col 3 (maxS + maxProd32) (acc + sqrCmdTerm x col (.cm1 rx ry off))
            st.ms.data.regs frame') ∧
        st.leak = tr ++ sqrCmdLeak subrBase sp (.cm1 rx ry off))
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  let ops : List (Nat × Operation) :=
    [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry), (4, .ADD .t0 .t0 .a3),
     (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4),
     (4, .SLTU .t2 .t1 .a4)]
  refine reloc_aluBlock_step ops hal hfit (decodeAluBlock_of_hws hoffEv halu) ?_
  have h24 : off + blockByteSize ops = off + 24 := rfl
  rw [h24]
  have hmul := u32_mul_exact (fe8RegVal x rx) (fe8RegVal x ry)
  have hhiLe := u32_mul_hi_le (fe8RegVal x rx) (fe8RegVal x ry)
  have hleP := u32_mul_le (fe8RegVal x rx) (fe8RegVal x ry)
  have hcm := cmac_arith (d.regs.get .t0) (d.regs.get .t1) 0#32
    (fe8RegVal x rx * fe8RegVal x ry) (rvMulhu (fe8RegVal x rx) (fe8RegVal x ry)) hhiLe (by decide)
  let lo := fe8RegVal x rx * fe8RegVal x ry
  let hi := rvMulhu (fe8RegVal x rx) (fe8RegVal x ry)
  let t0' := d.regs.get .t0 + lo
  let hi' := hi + cond (t0'.ult lo) 1#32 0#32
  let t1' := d.regs.get .t1 + hi'
  let t2' := cond (t1'.ult hi') 1#32 0#32
  have hmp := eval_mulPair hinv.ops hrx hry
  have hsplit : ops = [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)] ++
      [(4, .ADD .t0 .t0 .a3), (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3),
       (2, .ADD .t1 .t1 .a4), (4, .SLTU .t2 .t1 .a4)] := rfl
  have htail : ∀ rf1 : RegFile 32,
      let rf2 := evalAluOps rf1
        [(4, .ADD .t0 .t0 .a3), (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3),
         (2, .ADD .t1 .t1 .a4), (4, .SLTU .t2 .t1 .a4)]
      let s0 := rf1.get .t0 + rf1.get .a3
      let sh := rf1.get .a4 + cond (s0.ult (rf1.get .a3)) 1#32 0#32
      let s1 := rf1.get .t1 + sh
      rf2.get .t0 = s0 ∧ rf2.get .t1 = s1 ∧ rf2.get .t2 = cond (s1.ult sh) 1#32 0#32 ∧
      rf2.get .a0 = rf1.get .a0 ∧ rf2.get .a5 = rf1.get .a5 ∧
      rf2.get .sp = rf1.get .sp ∧ (∀ y, SqrOperandsOk rf1 y → SqrOperandsOk rf2 y) := by
    intro rf1; cases rf1
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, SqrOperandsOk]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
  have hrf := htail (evalAluOps d.regs [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)])
  rw [← evalAluOps_append, ← hsplit] at hrf
  rw [hmp.1, hmp.2.1, hmp.2.2.1, hmp.2.2.2.1, hmp.2.2.2.2.2.1, hmp.2.2.2.2.2.2.1,
    hmp.2.2.2.2.2.2.2.1] at hrf
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  change t0'.toNat + 2 ^ 32 * t1'.toNat + 2 ^ 64 * (0#32 + t2').toNat = _ at hcm
  rw [BitVec.zero_add, h0, Nat.mul_zero, Nat.add_zero] at hcm
  have hm : (d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat ≤ maxS := hinv.hmax
  have hcmP : t0'.toNat + 2 ^ 32 * t1'.toNat + 2 ^ 64 * t2'.toNat =
      (d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
        (fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat := by
    omega
  refine .done _ ⟨rfl, ⟨frame, hinv.hlen, rfl, hmem, ?_⟩, rfl⟩
  refine ⟨hrf.2.2.2.2.2.2 x hmp.2.2.2.2.2.2.2.2, hrf.2.2.2.2.2.1.trans hinv.hsp, hinv.hlen,
    hinv.hcol, by rw [hrf.2.2.2.2.1]; exact hinv.ha5, by rw [hrf.2.2.2.1]; exact hinv.ha0,
    ?_, hmaxNext, ?_⟩
  · simp only [sqrAccVal, maxProd32]
    rw [hrf.1, hrf.2.1, hrf.2.2.1, hcmP]; omega
  · simp only [sqrAccVal, sqrCmdTerm]
    rw [hrf.1, hrf.2.1, hrf.2.2.1, hrf.2.2.2.1, hrf.2.2.2.2.1, hcmP]
    have hsum : evalWords32 (frame.take col) +
        2 ^ (32 * col) * ((d.regs.get .a0).toNat +
          (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
          2 * ((d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat)) = acc := hinv.hsum
    have hreg : (d.regs.get .a0).toNat + (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
        2 * ((d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
          (fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) =
        ((d.regs.get .a0).toNat + (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
          2 * ((d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat)) +
        2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) := by omega
    have hpow : 2 ^ (32 * col) * (2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat)) =
        2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) * 2 ^ (32 * col) :=
      Nat.mul_comm _ _
    rw [hreg, Nat.mul_add, ← Nat.add_assoc, hsum, hpow]

private theorem sqrCmd_noc2 {subrBase sp : BitVec 32} {x : Fe8} {col off maxS acc : Nat}
    {rx ry : Reg} {d : MachineData 32} {frame : List (BitVec 32)}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hoffEv : off % 2 = 0) (hmaxNext : maxS + maxProd32 < 5 * 2 ^ 64)
    (hlt64 : maxS + maxProd32 < 2 ^ 64)
    (hrx : isFe8OpReg rx = true) (hry : isFe8OpReg ry = true)
    (halu : decodeHwsAluBlock feSqrCompactHws (off / 2) 6 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry), (4, .ADD .t0 .t0 .a3),
            (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4)])
    (hinv : SqrInv x sp col 2 maxS acc d.regs frame)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (off + 20) ∧
        (∃ frame', frame'.length = 20 ∧ frame'.drop 15 = frame.drop 15 ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          SqrInv x sp col 2 (maxS + maxProd32) (acc + sqrCmdTerm x col (.noc2 rx ry off))
            st.ms.data.regs frame') ∧
        st.leak = tr ++ sqrCmdLeak subrBase sp (.noc2 rx ry off))
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  let ops : List (Nat × Operation) :=
    [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry), (4, .ADD .t0 .t0 .a3),
     (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4)]
  refine reloc_aluBlock_step ops hal hfit (decodeAluBlock_of_hws hoffEv halu) ?_
  have h20 : off + blockByteSize ops = off + 20 := rfl
  rw [h20]
  have hmul := u32_mul_exact (fe8RegVal x rx) (fe8RegVal x ry)
  have hhiLe := u32_mul_hi_le (fe8RegVal x rx) (fe8RegVal x ry)
  have hleP := u32_mul_le (fe8RegVal x rx) (fe8RegVal x ry)
  let lo := fe8RegVal x rx * fe8RegVal x ry
  let hi := rvMulhu (fe8RegVal x rx) (fe8RegVal x ry)
  let t0' := d.regs.get .t0 + lo
  let hi' := hi + cond (t0'.ult lo) 1#32 0#32
  let t1' := d.regs.get .t1 + hi'
  let t2' := cond (t1'.ult hi') 1#32 0#32
  have hcm := cmac_arith (d.regs.get .t0) (d.regs.get .t1) 0#32 lo hi hhiLe (by decide)
  have hmp := eval_mulPair hinv.ops hrx hry
  have hsplit : ops = [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)] ++
      [(4, .ADD .t0 .t0 .a3), (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3),
       (2, .ADD .t1 .t1 .a4)] := rfl
  have htail : ∀ rf1 : RegFile 32,
      let rf2 := evalAluOps rf1
        [(4, .ADD .t0 .t0 .a3), (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3),
         (2, .ADD .t1 .t1 .a4)]
      let s0 := rf1.get .t0 + rf1.get .a3
      let sh := rf1.get .a4 + cond (s0.ult (rf1.get .a3)) 1#32 0#32
      rf2.get .t0 = s0 ∧ rf2.get .t1 = rf1.get .t1 + sh ∧
      rf2.get .a0 = rf1.get .a0 ∧ rf2.get .a5 = rf1.get .a5 ∧
      rf2.get .sp = rf1.get .sp ∧ (∀ y, SqrOperandsOk rf1 y → SqrOperandsOk rf2 y) := by
    intro rf1; cases rf1
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, SqrOperandsOk]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
  have hrf := htail (evalAluOps d.regs [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)])
  rw [← evalAluOps_append, ← hsplit] at hrf
  rw [hmp.1, hmp.2.1, hmp.2.2.1, hmp.2.2.2.1, hmp.2.2.2.2.2.1, hmp.2.2.2.2.2.2.1,
    hmp.2.2.2.2.2.2.2.1] at hrf
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  change t0'.toNat + 2 ^ 32 * t1'.toNat + 2 ^ 64 * (0#32 + t2').toNat = _ at hcm
  rw [BitVec.zero_add, h0, Nat.mul_zero, Nat.add_zero] at hcm
  have hm : (d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat ≤ maxS := hinv.hmax
  have hcmP : t0'.toNat + 2 ^ 32 * t1'.toNat + 2 ^ 64 * t2'.toNat =
      (d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
        (fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat := by
    dsimp only [lo, hi] at hcm; omega
  have hcm' : t0'.toNat + 2 ^ 32 * t1'.toNat =
      (d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
        (fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat := by
    have ht2z : t2'.toNat = 0 := by dsimp only [maxProd32] at hlt64; omega
    omega
  refine .done _ ⟨rfl, ⟨frame, hinv.hlen, rfl, hmem, ?_⟩, rfl⟩
  refine ⟨hrf.2.2.2.2.2 x hmp.2.2.2.2.2.2.2.2, hrf.2.2.2.2.1.trans hinv.hsp, hinv.hlen, hinv.hcol,
    by rw [hrf.2.2.2.1]; exact hinv.ha5, by rw [hrf.2.2.1]; exact hinv.ha0, ?_, hmaxNext, ?_⟩
  · simp only [sqrAccVal, maxProd32]
    rw [hrf.1, hrf.2.1, hcm']; omega
  · simp only [sqrAccVal, sqrCmdTerm]
    rw [hrf.1, hrf.2.1, hrf.2.2.1, hrf.2.2.2.1, hcm']
    have hsum : evalWords32 (frame.take col) +
        2 ^ (32 * col) * ((d.regs.get .a0).toNat +
          (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
          2 * ((d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat)) = acc := hinv.hsum
    have hreg : (d.regs.get .a0).toNat + (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
        2 * ((d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
          (fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) =
        ((d.regs.get .a0).toNat + (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
          2 * ((d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat)) +
        2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) := by omega
    have hpow : 2 ^ (32 * col) * (2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat)) =
        2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) * 2 ^ (32 * col) :=
      Nat.mul_comm _ _
    rw [hreg, Nat.mul_add, ← Nat.add_assoc, hsum, hpow]

private theorem sqrCmd_c1z {subrBase sp : BitVec 32} {x : Fe8} {col off maxS acc : Nat}
    {rx ry : Reg} {d : MachineData 32} {frame : List (BitVec 32)}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hoffEv : off % 2 = 0) (hmaxNext : maxS + maxProd32 < 5 * 2 ^ 64)
    (hrx : isFe8OpReg rx = true) (hry : isFe8OpReg ry = true)
    (halu : decodeHwsAluBlock feSqrCompactHws (off / 2) 5 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .t1 rx ry), (4, .ADD .t0 .t0 .a3),
            (4, .SLTU .a3 .t0 .a3), (4, .ADD .t1 .t1 .a3)])
    (hinv : SqrInv x sp col 1 maxS acc d.regs frame)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (off + 20) ∧
        (∃ frame', frame'.length = 20 ∧ frame'.drop 15 = frame.drop 15 ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          SqrInv x sp col 2 (maxS + maxProd32) (acc + sqrCmdTerm x col (.c1z rx ry off))
            st.ms.data.regs frame') ∧
        st.leak = tr ++ sqrCmdLeak subrBase sp (.c1z rx ry off))
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  let ops : List (Nat × Operation) :=
    [(4, .MUL .a3 rx ry), (4, .MULHU .t1 rx ry), (4, .ADD .t0 .t0 .a3),
     (4, .SLTU .a3 .t0 .a3), (4, .ADD .t1 .t1 .a3)]
  refine reloc_aluBlock_step ops hal hfit (decodeAluBlock_of_hws hoffEv halu) ?_
  have h20 : off + blockByteSize ops = off + 20 := rfl
  rw [h20]
  have hmul := u32_mul_exact (fe8RegVal x rx) (fe8RegVal x ry)
  have hhiLe := u32_mul_hi_le (fe8RegVal x rx) (fe8RegVal x ry)
  have hleP := u32_mul_le (fe8RegVal x rx) (fe8RegVal x ry)
  let lo := fe8RegVal x rx * fe8RegVal x ry
  let hi := rvMulhu (fe8RegVal x rx) (fe8RegVal x ry)
  let t0' := d.regs.get .t0 + lo
  let t1' := hi + cond (t0'.ult lo) 1#32 0#32
  have hrxE := fe8RegVal_eq hinv.ops hrx
  have hryE := fe8RegVal_eq hinv.ops hry
  have hrxA3 : Reg.a3 ≠ rx := (isFe8OpReg_ne_scratch hrx (Or.inl rfl)).symm
  have hryA3 : Reg.a3 ≠ ry := (isFe8OpReg_ne_scratch hry (Or.inl rfl)).symm
  have hmp1 :
      let rf1 := evalAluOps d.regs [(4, .MUL .a3 rx ry), (4, .MULHU .t1 rx ry)]
      rf1.get .a3 = lo ∧ rf1.get .t1 = hi ∧ rf1.get .t0 = d.regs.get .t0 ∧
      rf1.get .a0 = d.regs.get .a0 ∧ rf1.get .a5 = d.regs.get .a5 ∧
      rf1.get .sp = d.regs.get .sp ∧ SqrOperandsOk rf1 x := by
    have h1 := sqrOperands_set_scratch hinv.ops (rd := .a3) (v := d.regs.get rx * d.regs.get ry)
      (Or.inl rfl)
    dsimp only [evalAluOps, evalAluOp32, lo, hi]
    exact ⟨by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hrxE,
      hryE],
      by rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ hrxA3,
          RegFile.get_set_of_ne _ hryA3, hrxE, hryE],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
      sqrOperands_set_scratch h1 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  have hsplit : ops = [(4, .MUL .a3 rx ry), (4, .MULHU .t1 rx ry)] ++
      [(4, .ADD .t0 .t0 .a3), (4, .SLTU .a3 .t0 .a3), (4, .ADD .t1 .t1 .a3)] := rfl
  have htail : ∀ rf1 : RegFile 32,
      let rf2 := evalAluOps rf1
        [(4, .ADD .t0 .t0 .a3), (4, .SLTU .a3 .t0 .a3), (4, .ADD .t1 .t1 .a3)]
      let s0 := rf1.get .t0 + rf1.get .a3
      rf2.get .t0 = s0 ∧ rf2.get .t1 = rf1.get .t1 + cond (s0.ult (rf1.get .a3)) 1#32 0#32 ∧
      rf2.get .a0 = rf1.get .a0 ∧ rf2.get .a5 = rf1.get .a5 ∧
      rf2.get .sp = rf1.get .sp ∧ (∀ y, SqrOperandsOk rf1 y → SqrOperandsOk rf2 y) := by
    intro rf1; cases rf1
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, SqrOperandsOk]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
  have hrf := htail (evalAluOps d.regs [(4, .MUL .a3 rx ry), (4, .MULHU .t1 rx ry)])
  rw [← evalAluOps_append, ← hsplit] at hrf
  rw [hmp1.1, hmp1.2.1, hmp1.2.2.1, hmp1.2.2.2.1, hmp1.2.2.2.2.1, hmp1.2.2.2.2.2.1] at hrf
  obtain ⟨hadd, hc0⟩ := u32_add_cond_spec (d.regs.get .t0) lo
  have ht1' : t1'.toNat = hi.toNat + (cond ((d.regs.get .t0 + lo).ult lo) 1#32 0#32).toNat := by
    dsimp only [t1', t0', hi]; rw [BitVec.toNat_add]; omega
  have hcm' : t0'.toNat + 2 ^ 32 * t1'.toNat =
      (d.regs.get .t0).toNat + (fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat := by
    have hlo : (fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat = lo.toNat + 2 ^ 32 * hi.toNat :=
      hmul
    change (d.regs.get .t0 + lo).toNat + 2 ^ 32 * t1'.toNat = _
    omega
  refine .done _ ⟨rfl, ⟨frame, hinv.hlen, rfl, hmem, ?_⟩, rfl⟩
  refine ⟨hrf.2.2.2.2.2 x hmp1.2.2.2.2.2.2, hrf.2.2.2.2.1.trans hinv.hsp, hinv.hlen, hinv.hcol,
    by rw [hrf.2.2.2.1]; exact hinv.ha5, by rw [hrf.2.2.1]; exact hinv.ha0, ?_, hmaxNext, ?_⟩
  · simp only [sqrAccVal, maxProd32]
    rw [hrf.1, hrf.2.1, hcm']
    have hm : (d.regs.get .t0).toNat ≤ maxS := hinv.hmax; omega
  · simp only [sqrAccVal, sqrCmdTerm]
    rw [hrf.1, hrf.2.1, hrf.2.2.1, hrf.2.2.2.1, hcm']
    have hsum : evalWords32 (frame.take col) +
        2 ^ (32 * col) * ((d.regs.get .a0).toNat +
          (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
          2 * (d.regs.get .t0).toNat) = acc := hinv.hsum
    have hreg : (d.regs.get .a0).toNat + (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
        2 * ((d.regs.get .t0).toNat + (fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) =
        ((d.regs.get .a0).toNat + (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
          2 * (d.regs.get .t0).toNat) +
        2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) := by omega
    have hpow : 2 ^ (32 * col) * (2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat)) =
        2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) * 2 ^ (32 * col) :=
      Nat.mul_comm _ _
    rw [hreg, Nat.mul_add, ← Nat.add_assoc, hsum, hpow]

private theorem sqrCmd_oc {subrBase sp : BitVec 32} {x : Fe8} {col off maxS acc : Nat}
    {rx ry : Reg} {d : MachineData 32} {frame : List (BitVec 32)}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hoffEv : off % 2 = 0) (hbound : off + 12 ≤ 708) (hmaxNext : maxS + maxProd32 < 5 * 2 ^ 64)
    (hrx : isFe8OpReg rx = true) (hry : isFe8OpReg ry = true)
    (halu : decodeHwsAluBlock feSqrCompactHws (off / 2) 2 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)])
    (hjal : decodeHwsAt feSqrCompactHws ((off + 8) / 2) =
      some (4, (⟨.JAL .ra (.int64 (-(Int64.ofNat (off + 8))))⟩ : Instr)))
    (hinv : SqrInv x sp col 3 maxS acc d.regs frame)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (off + 12) ∧
        (∃ frame', frame'.length = 20 ∧ frame'.drop 15 = frame.drop 15 ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          SqrInv x sp col 3 (maxS + maxProd32) (acc + sqrCmdTerm x col (.oc rx ry off))
            st.ms.data.regs frame') ∧
        st.leak = tr ++ sqrCmdLeak subrBase sp (.oc rx ry off))
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  have hsz := feSqrCompactSubr_size
  let ops : List (Nat × Operation) := [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)]
  refine reloc_aluBlock_step ops hal hfit (decodeAluBlock_of_hws hoffEv halu) ?_
  have h8 : off + blockByteSize ops = off + 8 := rfl
  rw [h8]
  have hmp := eval_mulPair hinv.ops hrx hry
  have hd : (-(Int64.ofNat (off + 8))).toInt = -((off + 8 : Nat) : Int) := by
    have := jal_i64_delta (off + 8) 0 (by omega) (by decide)
    simpa using this
  refine reloc_jal_step (off := off + 8) (sz := 4) (rd := .ra) (delta := -(Int64.ofNat (off + 8)))
    hal hfit (by omega) (decodeAt_of_hws (by omega) hjal) (by rw [hd]; omega)
    (by rw [hd]; omega) (by rw [hd]; omega) ?_
  have h0pc : (((off + 8 : Nat) : Int) + (-(Int64.ofNat (off + 8))).toInt).toNat = 0 := by
    rw [hd]; omega
  rw [h0pc, show off + 8 + 4 = off + 12 by omega]
  have hra : ((evalAluOps d.regs ops).set .ra (subrBase + BitVec.ofNat 32 (off + 12))).get .ra =
      subrBase + BitVec.ofNat 32 (off + 12) := RegFile.get_set_same _ (by decide) _
  refine eventually_trans _ _ _ _ (sqc_cmac_helper_spec hal hfit hra) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, ht01, ht11, ht21, ha01, ha51, hsp1, hops1, hlk1⟩
  dsimp only at hpc1 hdm1 ht01 ht11 ht21 ha01 ha51 hsp1 hops1 hlk1
  have hpc1' : pc1 = pcAt subrBase (off + 12) := hpc1.trans (pcAt_of_ret hal (by omega))
  have hmul := u32_mul_exact (fe8RegVal x rx) (fe8RegVal x ry)
  have hhiLe := u32_mul_hi_le (fe8RegVal x rx) (fe8RegVal x ry)
  have hleP := u32_mul_le (fe8RegVal x rx) (fe8RegVal x ry)
  have ht2Le : (d.regs.get .t2).toNat ≤ 4 := by
    have hm : (d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
        2 ^ 64 * (d.regs.get .t2).toNat ≤ maxS := hinv.hmax
    have hb := hinv.hmaxB; omega
  have hcm := cmac_arith (d.regs.get .t0) (d.regs.get .t1) (d.regs.get .t2)
    (fe8RegVal x rx * fe8RegVal x ry) (rvMulhu (fe8RegVal x rx) (fe8RegVal x ry)) hhiLe ht2Le
  have hget : ∀ r, r ≠ .ra →
      ((evalAluOps d.regs ops).set .ra (subrBase + BitVec.ofNat 32 (off + 12))).get r =
        (evalAluOps d.regs ops).get r := fun r hr => RegFile.get_set_of_ne _ hr.symm _
  simp only [hget .t0 (by decide), hget .a3 (by decide), hget .a4 (by decide),
    hget .t1 (by decide), hget .t2 (by decide), hget .a0 (by decide), hget .a5 (by decide),
    hget .sp (by decide), ops, hmp.1, hmp.2.1, hmp.2.2.1, hmp.2.2.2.1, hmp.2.2.2.2.1,
    hmp.2.2.2.2.2.1, hmp.2.2.2.2.2.2.1, hmp.2.2.2.2.2.2.2.1] at ht01 ht11 ht21 ha01 ha51 hsp1
  have hcmEq : (d1.regs.get .t0).toNat + 2 ^ 32 * (d1.regs.get .t1).toNat +
      2 ^ 64 * (d1.regs.get .t2).toNat =
      (d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
        2 ^ 64 * (d.regs.get .t2).toNat + (fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat := by
    rw [ht01, ht11, ht21]; dsimp only at hcm; omega
  refine .done _ ⟨hpc1', ⟨frame, hinv.hlen, rfl, hdm1 ▸ hmem, ?_⟩, ?_⟩
  · refine ⟨hops1 x (set_ra_operands hmp.2.2.2.2.2.2.2.2), hsp1.trans hinv.hsp, hinv.hlen,
      hinv.hcol, by rw [ha51]; exact hinv.ha5, by rw [ha01]; exact hinv.ha0, ?_, hmaxNext, ?_⟩
    · simp only [sqrAccVal, maxProd32]
      have hm : (d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
          2 ^ 64 * (d.regs.get .t2).toNat ≤ maxS := hinv.hmax
      omega
    · simp only [sqrAccVal, sqrCmdTerm]
      rw [hcmEq, ha01, ha51]
      have hsum : evalWords32 (frame.take col) +
          2 ^ (32 * col) * ((d.regs.get .a0).toNat +
            (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
            2 * ((d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
              2 ^ 64 * (d.regs.get .t2).toNat)) = acc := hinv.hsum
      have hreg : (d.regs.get .a0).toNat + (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
          2 * ((d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
            2 ^ 64 * (d.regs.get .t2).toNat + (fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) =
          ((d.regs.get .a0).toNat + (if col % 2 = 1 then (d.regs.get .a5).toNat else 0) +
            2 * ((d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
              2 ^ 64 * (d.regs.get .t2).toNat)) +
          2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) := by omega
      have hpow : 2 ^ (32 * col) * (2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat)) =
          2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) * 2 ^ (32 * col) :=
        Nat.mul_comm _ _
      rw [hreg, Nat.mul_add, ← Nat.add_assoc, hsum, hpow]
  · rw [hlk1, pcAt_and_not1 hal (by omega)]
    simp only [sqrCmdLeak, ops, List.append_assoc, List.cons_append, List.nil_append]

private theorem sqrCmd_ofo {subrBase sp : BitVec 32} {x : Fe8} {col off nLimbs maxS acc : Nat}
    {d : MachineData 32} {frame : List (BitVec 32)} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp = true) (hoffEv : off % 2 = 0) (hbound : off + 4 ≤ 708)
    (hmaxNext : maxS / 2 ^ 32 < 5 * 2 ^ 64)
    (hodd : col % 2 = 1) (hcol15 : col < 15) (hn1 : 1 ≤ nLimbs) (hn3 : nLimbs ≤ 3)
    (hjal : decodeHwsAt feSqrCompactHws (off / 2) =
      some (2, (⟨.JAL .ra (.int64 (Int64.ofNat 40 - Int64.ofNat off))⟩ : Instr)))
    (hsw : decodeHwsAt feSqrCompactHws ((off + 2) / 2) =
      some (2, (⟨.SW .a3 ⟨.sp, .int64 (Int64.ofNat (4 * col))⟩⟩ : Instr)))
    (hinv : SqrInv x sp col nLimbs maxS acc d.regs frame)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (off + 4) ∧
        (∃ frame', frame'.length = 20 ∧ frame'.drop 15 = frame.drop 15 ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          SqrInv x sp (col + 1) (nLimbs - 1) (maxS / 2 ^ 32) (acc + 0)
            st.ms.data.regs frame') ∧
        st.leak = tr ++ sqrCmdLeak subrBase sp (.ofo col off))
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  have hsz := feSqrCompactSubr_size
  have hd := jal_i64_delta off 40 (by omega) (by decide)
  refine reloc_jal_step (off := off) (sz := 2) (rd := .ra)
    (delta := Int64.ofNat 40 - Int64.ofNat off)
    hal hfit (by omega) (decodeAt_of_hws hoffEv hjal) (by rw [hd]; omega)
    (by rw [hd]; omega) (by rw [hd]; omega) ?_
  have h40 : ((off : Int) + (Int64.ofNat 40 - Int64.ofNat off).toInt).toNat = 40 := by
    rw [hd]; omega
  rw [h40]
  have hra : (d.regs.set .ra (subrBase + BitVec.ofNat 32 (off + 2))).get .ra =
      subrBase + BitVec.ofNat 32 (off + 2) := RegFile.get_set_same _ (by decide) _
  refine eventually_trans _ _ _ _ (sqc_finOdd_helper_spec hal hfit hra) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, ha31, ha01, ht01, ht11, ht21, ha51, hsp1, hops1, hlk1⟩
  dsimp only at hpc1 hdm1 ha31 ha01 ht01 ht11 ht21 ha51 hsp1 hops1 hlk1
  have hpc1' : pc1 = pcAt subrBase (off + 2) := hpc1.trans (pcAt_of_ret hal (by omega))
  subst hpc1'
  have hget : ∀ r, r ≠ .ra →
      (d.regs.set .ra (subrBase + BitVec.ofNat 32 (off + 2))).get r = d.regs.get r :=
    fun r hr => RegFile.get_set_of_ne _ hr.symm _
  simp only [hget .t0 (by decide), hget .t1 (by decide), hget .t2 (by decide),
    hget .a0 (by decide), hget .a5 (by decide),
      hget .sp (by decide)] at ha31 ha01 ht01 ht11 ht21 ha51 hsp1
  refine sw_wordsAt_step (off := off + 2) (sz := 2) (idx := col) (rs2 := .a3)
    hal hfit (by omega) (by rw [hinv.hlen]; omega) hspAl (hsp1.trans hinv.hsp)
    (decodeAt_of_hws (by omega) hsw) (hdm1 ▸ hmem) fun dm' hdm' => ?_
  have h4 : off + 2 + 2 = off + 4 := by omega
  rw [h4]
  have ha5Le : (d.regs.get .a5).toNat ≤ 1 := by have := hinv.ha5; simp [hodd] at this; exact this
  obtain ⟨hfo, ha0Le⟩ := finOdd_arith (d.regs.get .t0) (d.regs.get .a0) (d.regs.get .a5) ha5Le
  have hsh := sqrAccVal_shift d.regs d1.regs nLimbs hn1 hn3 ht01 ht11
  refine .done _ ⟨rfl, ⟨frame.set col (d1.regs.get .a3), by simp [hinv.hlen],
    drop15_set_lt frame col _ hcol15, hdm', ?_⟩, ?_⟩
  · have heven : (col + 1) % 2 = 0 := by omega
    have hne1 : (col + 1) % 2 ≠ 1 := by omega
    refine ⟨hops1 x (set_ra_operands hinv.ops), hsp1.trans hinv.hsp, by simp [hinv.hlen],
      by omega, by simp [hne1], by simp only [heven, ↓reduceIte, ha01]; exact ha0Le,
      ?_, hmaxNext, ?_⟩
    · dsimp only; have hm := hinv.hmax; omega
    · rw [evalWords32_set_take frame col (d1.regs.get .a3) (by rw [hinv.hlen]; omega)]
      simp only [hne1, ↓reduceIte, Nat.add_zero]
      have hsum := hinv.hsum; simp only [hodd, ↓reduceIte] at hsum
      rw [ha31, ha01, show 32 * (col + 1) = 32 * col + 32 by omega, Nat.pow_add]
      rw [hsh] at hsum
      have h1 : 2 ^ (32 * col) * 2 ^ 32 * (cond (((d.regs.get .t0 <<< 1) + d.regs.get .a5 +
          d.regs.get .a0).ult (d.regs.get .a0)) 1#32 0#32 +
          (d.regs.get .t0).ushiftRight 31).toNat =
          2 ^ (32 * col) * (2 ^ 32 * (cond (((d.regs.get .t0 <<< 1) + d.regs.get .a5 +
          d.regs.get .a0).ult (d.regs.get .a0)) 1#32 0#32 +
          (d.regs.get .t0).ushiftRight 31).toNat) := Nat.mul_assoc _ _ _
      have h2 : 2 ^ (32 * col) * 2 ^ 32 * (2 * sqrAccVal d1.regs (nLimbs - 1)) =
          2 ^ (32 * col) * (2 * (2 ^ 32 * sqrAccVal d1.regs (nLimbs - 1))) := by
        rw [Nat.mul_assoc]; congr 1; omega
      rw [Nat.mul_add, h1, h2, Nat.add_assoc, ← Nat.mul_add, ← Nat.mul_add, ← Nat.add_assoc, hfo]
      have h3 : 2 * (d.regs.get .t0).toNat + (d.regs.get .a5).toNat + (d.regs.get .a0).toNat +
          2 * (2 ^ 32 * sqrAccVal d1.regs (nLimbs - 1)) =
          (d.regs.get .a0).toNat + (d.regs.get .a5).toNat +
            2 * ((d.regs.get .t0).toNat + 2 ^ 32 * sqrAccVal d1.regs (nLimbs - 1)) := by omega
      rw [h3]; exact hsum
  · rw [hlk1, pcAt_and_not1 hal (by omega)]
    simp only [sqrCmdLeak, List.append_assoc, List.cons_append, List.nil_append]

private theorem sqrCmd_ocOdd {subrBase sp : BitVec 32} {x : Fe8} {col off maxS acc : Nat}
    {rx ry : Reg} {d : MachineData 32} {frame : List (BitVec 32)}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp = true) (hoffEv : off % 2 = 0) (hbound : off + 12 ≤ 708)
    (hmaxNext : (maxS + maxProd32) / 2 ^ 32 < 5 * 2 ^ 64)
    (hodd : col % 2 = 1) (hcol15 : col < 15)
    (hrx : isFe8OpReg rx = true) (hry : isFe8OpReg ry = true)
    (halu : decodeHwsAluBlock feSqrCompactHws (off / 2) 2 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)])
    (hjal : decodeHwsAt feSqrCompactHws ((off + 8) / 2) =
      some (2, (⟨.JAL .ra (.int64 (Int64.ofNat 20 - Int64.ofNat (off + 8)))⟩ : Instr)))
    (hsw : decodeHwsAt feSqrCompactHws ((off + 10) / 2) =
      some (2, (⟨.SW .a3 ⟨.sp, .int64 (Int64.ofNat (4 * col))⟩⟩ : Instr)))
    (hinv : SqrInv x sp col 3 maxS acc d.regs frame)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (off + 12) ∧
        (∃ frame', frame'.length = 20 ∧ frame'.drop 15 = frame.drop 15 ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          SqrInv x sp (col + 1) 2 ((maxS + maxProd32) / 2 ^ 32)
            (acc + sqrCmdTerm x col (.ocOdd col rx ry off)) st.ms.data.regs frame') ∧
        st.leak = tr ++ sqrCmdLeak subrBase sp (.ocOdd col rx ry off))
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  have hsz := feSqrCompactSubr_size
  let ops : List (Nat × Operation) := [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)]
  refine reloc_aluBlock_step ops hal hfit (decodeAluBlock_of_hws hoffEv halu) ?_
  have h8 : off + blockByteSize ops = off + 8 := rfl
  rw [h8]
  have hmp := eval_mulPair hinv.ops hrx hry
  have hd := jal_i64_delta (off + 8) 20 (by omega) (by decide)
  refine reloc_jal_step (off := off + 8) (sz := 2) (rd := .ra)
    (delta := Int64.ofNat 20 - Int64.ofNat (off + 8))
    hal hfit (by omega) (decodeAt_of_hws (by omega) hjal) (by rw [hd]; omega)
    (by rw [hd]; omega) (by rw [hd]; omega) ?_
  have h20 : (((off + 8 : Nat) : Int) + (Int64.ofNat 20 - Int64.ofNat (off + 8)).toInt).toNat =
      20 := by rw [hd]; omega
  rw [h20, show off + 8 + 2 = off + 10 by omega]
  refine reloc_aluBlock_step sqcCmacOddOps hal hfit
    (decodeAluBlock_of_hws (hws := feSqrCompactHws) (off := 20) (ops := sqcCmacOddOps)
      (by decide) (by decide)) ?_
  have h40 : 20 + blockByteSize sqcCmacOddOps = 40 := rfl
  rw [h40]
  obtain ⟨rfMid, hrfMid⟩ : ∃ r,
      evalAluOps ((evalAluOps d.regs ops).set .ra (subrBase + BitVec.ofNat 32 (off + 10)))
        sqcCmacOddOps = r := ⟨_, rfl⟩
  have hcmE := evalAluOps_sqcCmac
    ((evalAluOps d.regs ops).set .ra (subrBase + BitVec.ofNat 32 (off + 10)))
  rw [← evalAluOps_sqcCmacOdd, hrfMid] at hcmE
  rw [hrfMid]
  have hget : ∀ r, r ≠ .ra →
      ((evalAluOps d.regs ops).set .ra (subrBase + BitVec.ofNat 32 (off + 10))).get r =
        (evalAluOps d.regs ops).get r := fun r hr => RegFile.get_set_of_ne _ hr.symm _
  have hra : rfMid.get .ra = subrBase + BitVec.ofNat 32 (off + 10) :=
    hcmE.2.2.2.2.2.2.1.trans (RegFile.get_set_same _ (by decide) _)
  refine eventually_trans _ _ _ _ (sqc_finOdd_helper_spec hal hfit hra) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, ha31, ha01, ht01, ht11, ht21, ha51, hsp1, hops1, hlk1⟩
  dsimp only at hpc1 hdm1 ha31 ha01 ht01 ht11 ht21 ha51 hsp1 hops1 hlk1
  have hpc1' : pc1 = pcAt subrBase (off + 10) := hpc1.trans (pcAt_of_ret hal (by omega))
  subst hpc1'
  have hspM : rfMid.get .sp = sp :=
    hcmE.2.2.2.2.2.1.trans ((hget .sp (by decide)).trans (hmp.2.2.2.2.2.2.2.1.trans hinv.hsp))
  refine sw_wordsAt_step (off := off + 10) (sz := 2) (idx := col) (rs2 := .a3)
    hal hfit (by omega) (by rw [hinv.hlen]; omega) hspAl (hsp1.trans hspM)
    (decodeAt_of_hws (by omega) hsw) (hdm1 ▸ hmem) fun dm' hdm' => ?_
  have h12 : off + 10 + 2 = off + 12 := by omega
  rw [h12]
  have ha0M : rfMid.get .a0 = d.regs.get .a0 :=
    hcmE.2.2.2.1.trans ((hget .a0 (by decide)).trans hmp.2.2.2.2.2.1)
  have ha5M : rfMid.get .a5 = d.regs.get .a5 :=
    hcmE.2.2.2.2.1.trans ((hget .a5 (by decide)).trans hmp.2.2.2.2.2.2.1)
  have ha5Le : (rfMid.get .a5).toNat ≤ 1 := by
    rw [ha5M]; have := hinv.ha5; simp [hodd] at this; exact this
  obtain ⟨hfo, ha0Le⟩ := finOdd_arith (rfMid.get .t0) (rfMid.get .a0) (rfMid.get .a5) ha5Le
  have hmul := u32_mul_exact (fe8RegVal x rx) (fe8RegVal x ry)
  have hhiLe := u32_mul_hi_le (fe8RegVal x rx) (fe8RegVal x ry)
  have hleP := u32_mul_le (fe8RegVal x rx) (fe8RegVal x ry)
  have ht2Le : (d.regs.get .t2).toNat ≤ 4 := by
    have hm : (d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
        2 ^ 64 * (d.regs.get .t2).toNat ≤ maxS := hinv.hmax
    have hb := hinv.hmaxB; omega
  have hcm := cmac_arith (d.regs.get .t0) (d.regs.get .t1) (d.regs.get .t2)
    (fe8RegVal x rx * fe8RegVal x ry) (rvMulhu (fe8RegVal x rx) (fe8RegVal x ry)) hhiLe ht2Le
  have hMidVal : (rfMid.get .t0).toNat + 2 ^ 32 * ((rfMid.get .t1).toNat +
      2 ^ 32 * (rfMid.get .t2).toNat) =
      sqrAccVal d.regs 3 + (fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat := by
    have ht0M := hcmE.1; have ht1M := hcmE.2.1; have ht2M := hcmE.2.2.1
    simp only [hget .t0 (by decide), hget .a3 (by decide), hget .a4 (by decide),
      hget .t1 (by decide), hget .t2 (by decide), ops, hmp.1, hmp.2.1, hmp.2.2.1, hmp.2.2.2.1,
      hmp.2.2.2.2.1] at ht0M ht1M ht2M
    simp only [sqrAccVal]
    dsimp only at hcm
    rw [ht0M, ht1M, ht2M]; omega
  refine .done _ ⟨rfl, ⟨frame.set col (d1.regs.get .a3), by simp [hinv.hlen],
    drop15_set_lt frame col _ hcol15, hdm', ?_⟩, ?_⟩
  · have heven : (col + 1) % 2 = 0 := by omega
    have hne1 : (col + 1) % 2 ≠ 1 := by omega
    refine ⟨hops1 x (hcmE.2.2.2.2.2.2.2 x (set_ra_operands hmp.2.2.2.2.2.2.2.2)),
      hsp1.trans hspM, by simp [hinv.hlen], by omega, by simp [hne1],
      by simp only [heven, ↓reduceIte, ha01]; exact ha0Le, ?_, hmaxNext, ?_⟩
    · simp only [sqrAccVal, maxProd32]
      rw [ht01, ht11]; have hm := hinv.hmax; omega
    · simp only [sqrAccVal, sqrCmdTerm]
      rw [evalWords32_set_take frame col (d1.regs.get .a3) (by rw [hinv.hlen]; omega)]
      simp only [hne1, ↓reduceIte, Nat.add_zero]
      have hsum := hinv.hsum; simp only [hodd, ↓reduceIte] at hsum
      rw [ha31, ha01, ht01, ht11, show 32 * (col + 1) = 32 * col + 32 by omega, Nat.pow_add]
      have h1 : 2 ^ (32 * col) * 2 ^ 32 * (cond (((rfMid.get .t0 <<< 1) + rfMid.get .a5 +
          rfMid.get .a0).ult (rfMid.get .a0)) 1#32 0#32 +
          (rfMid.get .t0).ushiftRight 31).toNat =
          2 ^ (32 * col) * (2 ^ 32 * (cond (((rfMid.get .t0 <<< 1) + rfMid.get .a5 +
          rfMid.get .a0).ult (rfMid.get .a0)) 1#32 0#32 +
          (rfMid.get .t0).ushiftRight 31).toNat) := Nat.mul_assoc _ _ _
      have h2 : 2 ^ (32 * col) * 2 ^ 32 * (2 * ((rfMid.get .t1).toNat +
          2 ^ 32 * (rfMid.get .t2).toNat)) =
          2 ^ (32 * col) * (2 * (2 ^ 32 * ((rfMid.get .t1).toNat +
            2 ^ 32 * (rfMid.get .t2).toNat))) := by
        rw [Nat.mul_assoc]; congr 1; omega
      rw [Nat.mul_add, h1, h2, Nat.add_assoc, ← Nat.mul_add, ← Nat.mul_add,
        ← Nat.add_assoc, hfo, ha0M, ha5M]
      have h3 : 2 * (rfMid.get .t0).toNat + (d.regs.get .a5).toNat + (d.regs.get .a0).toNat +
          2 * (2 ^ 32 * ((rfMid.get .t1).toNat + 2 ^ 32 * (rfMid.get .t2).toNat)) =
          ((d.regs.get .a0).toNat + (d.regs.get .a5).toNat + 2 * sqrAccVal d.regs 3) +
            2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) := by omega
      have hpow : 2 ^ (32 * col) * (2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat)) =
          2 * ((fe8RegVal x rx).toNat * (fe8RegVal x ry).toNat) * 2 ^ (32 * col) :=
        Nat.mul_comm _ _
      rw [h3, Nat.mul_add, ← Nat.add_assoc, hsum, hpow]
  · rw [hlk1, pcAt_and_not1 hal (by omega)]
    simp only [sqrCmdLeak, ops, List.append_assoc, List.cons_append, List.nil_append]

private theorem sqrCmd_ofe {subrBase sp : BitVec 32} {x : Fe8} {col off nLimbs maxS acc : Nat}
    {r : Reg} {d : MachineData 32} {frame : List (BitVec 32)}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp = true) (hoffEv : off % 2 = 0) (hbound : off + 12 ≤ 708)
    (hmaxNext : maxS / 2 ^ 32 < 5 * 2 ^ 64)
    (heven : col % 2 = 0) (hcol15 : col < 15) (hr : isFe8OpReg r = true)
    (hn1 : 1 ≤ nLimbs) (hn3 : nLimbs ≤ 3)
    (halu : decodeHwsAluBlock feSqrCompactHws (off / 2) 2 =
      some [(4, .MUL .a3 r r), (4, .MULHU .a4 r r)])
    (hjal : decodeHwsAt feSqrCompactHws ((off + 8) / 2) =
      some (2, (⟨.JAL .ra (.int64 (Int64.ofNat 64 - Int64.ofNat (off + 8)))⟩ : Instr)))
    (hsw : decodeHwsAt feSqrCompactHws ((off + 10) / 2) =
      some (2, (⟨.SW .a3 ⟨.sp, .int64 (Int64.ofNat (4 * col))⟩⟩ : Instr)))
    (hinv : SqrInv x sp col nLimbs maxS acc d.regs frame)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (off + 12) ∧
        (∃ frame', frame'.length = 20 ∧ frame'.drop 15 = frame.drop 15 ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          SqrInv x sp (col + 1) (nLimbs - 1) (maxS / 2 ^ 32)
            (acc + sqrCmdTerm x col (.ofe col r off)) st.ms.data.regs frame') ∧
        st.leak = tr ++ sqrCmdLeak subrBase sp (.ofe col r off))
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  have hsz := feSqrCompactSubr_size
  let ops : List (Nat × Operation) := [(4, .MUL .a3 r r), (4, .MULHU .a4 r r)]
  refine reloc_aluBlock_step ops hal hfit (decodeAluBlock_of_hws hoffEv halu) ?_
  have h8 : off + blockByteSize ops = off + 8 := rfl
  rw [h8]
  have hmp := eval_mulPair hinv.ops hr hr
  have hd := jal_i64_delta (off + 8) 64 (by omega) (by decide)
  refine reloc_jal_step (off := off + 8) (sz := 2) (rd := .ra)
    (delta := Int64.ofNat 64 - Int64.ofNat (off + 8))
    hal hfit (by omega) (decodeAt_of_hws (by omega) hjal) (by rw [hd]; omega)
    (by rw [hd]; omega) (by rw [hd]; omega) ?_
  have h64 : (((off + 8 : Nat) : Int) + (Int64.ofNat 64 - Int64.ofNat (off + 8)).toInt).toNat =
      64 := by rw [hd]; omega
  rw [h64, show off + 8 + 2 = off + 10 by omega]
  have hra : ((evalAluOps d.regs ops).set .ra (subrBase + BitVec.ofNat 32 (off + 10))).get .ra =
      subrBase + BitVec.ofNat 32 (off + 10) := RegFile.get_set_same _ (by decide) _
  refine eventually_trans _ _ _ _ (sqc_finEven_helper_spec hal hfit hra) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, ha31, ha01, ha51, ht01, ht11, ht21, hsp1, hops1, hlk1⟩
  dsimp only at hpc1 hdm1 ha31 ha01 ha51 ht01 ht11 ht21 hsp1 hops1 hlk1
  have hpc1' : pc1 = pcAt subrBase (off + 10) := hpc1.trans (pcAt_of_ret hal (by omega))
  subst hpc1'
  have hget : ∀ r', r' ≠ .ra →
      ((evalAluOps d.regs ops).set .ra (subrBase + BitVec.ofNat 32 (off + 10))).get r' =
        (evalAluOps d.regs ops).get r' := fun r' hr' => RegFile.get_set_of_ne _ hr'.symm _
  simp only [hget .t0 (by decide), hget .t1 (by decide), hget .t2 (by decide),
    hget .a0 (by decide), hget .a3 (by decide), hget .a4 (by decide), hget .sp (by decide),
    ops, hmp.1, hmp.2.1, hmp.2.2.1, hmp.2.2.2.1, hmp.2.2.2.2.1, hmp.2.2.2.2.2.1,
    hmp.2.2.2.2.2.2.2.1] at ha31 ha01 ha51 ht01 ht11 ht21 hsp1
  refine sw_wordsAt_step (off := off + 10) (sz := 2) (idx := col) (rs2 := .a3)
    hal hfit (by omega) (by rw [hinv.hlen]; omega) hspAl (hsp1.trans hinv.hsp)
    (decodeAt_of_hws (by omega) hsw) (hdm1 ▸ hmem) fun dm' hdm' => ?_
  have h12 : off + 10 + 2 = off + 12 := by omega
  rw [h12]
  have ha0Le : (d.regs.get .a0).toNat ≤ 2 := by have := hinv.ha0; simp [heven] at this; exact this
  have hmul := u32_mul_exact (fe8RegVal x r) (fe8RegVal x r)
  obtain ⟨hfe, ha5Le⟩ := finEven_arith (d.regs.get .t0) (d.regs.get .a0)
    (fe8RegVal x r * fe8RegVal x r) (rvMulhu (fe8RegVal x r) (fe8RegVal x r))
    ha0Le (u32_sq_lo_le _) (u32_mul_hi_le _ _)
  have hsh := sqrAccVal_shift d.regs d1.regs nLimbs hn1 hn3 ht01 ht11
  refine .done _ ⟨rfl, ⟨frame.set col (d1.regs.get .a3), by simp [hinv.hlen],
    drop15_set_lt frame col _ hcol15, hdm', ?_⟩, ?_⟩
  · have hodd : (col + 1) % 2 = 1 := by omega
    have hne0 : (col + 1) % 2 ≠ 0 := by omega
    refine ⟨hops1 x (set_ra_operands hmp.2.2.2.2.2.2.2.2), hsp1.trans hinv.hsp,
      by simp [hinv.hlen], by omega, by simp [hodd, ha51]; exact ha5Le, by simp [hne0],
      ?_, hmaxNext, ?_⟩
    · dsimp only; have hm := hinv.hmax; omega
    · simp only [sqrCmdTerm]
      rw [evalWords32_set_take frame col (d1.regs.get .a3) (by rw [hinv.hlen]; omega)]
      simp only [hodd, ↓reduceIte]
      have hsum := hinv.hsum
      have hne1 : col % 2 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, Nat.add_zero] at hsum
      rw [ha31, ha01, ha51, show 32 * (col + 1) = 32 * col + 32 by omega, Nat.pow_add]
      rw [hsh] at hsum
      have h1 : 2 ^ (32 * col) * 2 ^ 32 * ((rvMulhu (fe8RegVal x r) (fe8RegVal x r) +
          cond ((fe8RegVal x r * fe8RegVal x r + d.regs.get .a0 + (d.regs.get .t0 <<< 1)).ult
            (d.regs.get .t0 <<< 1)) 1#32 0#32).toNat + ((d.regs.get .t0).ushiftRight 31).toNat) =
          2 ^ (32 * col) * (2 ^ 32 * ((rvMulhu (fe8RegVal x r) (fe8RegVal x r) +
          cond ((fe8RegVal x r * fe8RegVal x r + d.regs.get .a0 + (d.regs.get .t0 <<< 1)).ult
            (d.regs.get .t0 <<< 1)) 1#32 0#32).toNat + ((d.regs.get .t0).ushiftRight 31).toNat)) :=
        Nat.mul_assoc _ _ _
      have h2 : 2 ^ (32 * col) * 2 ^ 32 * (2 * sqrAccVal d1.regs (nLimbs - 1)) =
          2 ^ (32 * col) * (2 * (2 ^ 32 * sqrAccVal d1.regs (nLimbs - 1))) := by
        rw [Nat.mul_assoc]; congr 1; omega
      rw [Nat.mul_add, h1, h2, Nat.add_assoc, ← Nat.mul_add, ← Nat.mul_add, ← Nat.add_assoc, hfe]
      have h3 : 2 * (d.regs.get .t0).toNat + (fe8RegVal x r * fe8RegVal x r).toNat +
          2 ^ 32 * (rvMulhu (fe8RegVal x r) (fe8RegVal x r)).toNat + (d.regs.get .a0).toNat +
          2 * (2 ^ 32 * sqrAccVal d1.regs (nLimbs - 1)) =
          ((d.regs.get .a0).toNat +
            2 * ((d.regs.get .t0).toNat + 2 ^ 32 * sqrAccVal d1.regs (nLimbs - 1))) +
            (fe8RegVal x r).toNat * (fe8RegVal x r).toNat := by omega
      have hpow : 2 ^ (32 * col) * ((fe8RegVal x r).toNat * (fe8RegVal x r).toNat) =
          (fe8RegVal x r).toNat * (fe8RegVal x r).toNat * 2 ^ (32 * col) :=
        Nat.mul_comm _ _
      rw [h3, Nat.mul_add, ← Nat.add_assoc, hsum, hpow]
  · rw [hlk1, pcAt_and_not1 hal (by omega)]
    simp only [sqrCmdLeak, ops, List.append_assoc, List.cons_append, List.nil_append]

private theorem sqrCmd_step {subrBase sp : BitVec 32} {x : Fe8} {col off nLimbs maxS acc : Nat}
    {c : SqrCmd} {d : MachineData 32} {frame : List (BitVec 32)}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp = true)
    (hchk : checkSqrCmd col off nLimbs maxS c = true)
    (hinv : SqrInv x sp col nLimbs maxS acc d.regs frame)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (off + c.size) ∧
        (∃ frame', frame'.length = 20 ∧ frame'.drop 15 = frame.drop 15 ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          SqrInv x sp (sqrCmdNextCol col c) (sqrCmdNextLimbs nLimbs c)
            (sqrCmdNextMaxS maxS c) (acc + sqrCmdTerm x col c) st.ms.data.regs frame') ∧
        st.leak = tr ++ sqrCmdLeak subrBase sp c)
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  simp only [checkSqrCmd, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hoffEv, hbound⟩, hmaxNext⟩, hbody⟩
  cases c with
  | cm1 rx ry o =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨ho, hrx⟩, hry⟩, rfl⟩, halu⟩; subst o
    exact sqrCmd_cm1 hal hfit hoffEv hmaxNext hrx hry halu hinv hmem
  | noc2 rx ry o =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨⟨ho, hrx⟩, hry⟩, rfl⟩, hlt64⟩, halu⟩; subst o
    exact sqrCmd_noc2 hal hfit hoffEv hmaxNext hlt64 hrx hry halu hinv hmem
  | c1z rx ry o =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨ho, hrx⟩, hry⟩, rfl⟩, halu⟩; subst o
    exact sqrCmd_c1z hal hfit hoffEv hmaxNext hrx hry halu hinv hmem
  | oc rx ry o =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨⟨ho, hrx⟩, hry⟩, rfl⟩, halu⟩, hjal⟩; subst o
    exact sqrCmd_oc hal hfit hoffEv hbound hmaxNext hrx hry halu hjal hinv hmem
  | ofo k o =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨⟨⟨⟨ho, hk⟩, hodd⟩, hcol15⟩, hn1⟩, hn3⟩, hjal⟩, hsw⟩; subst o; subst k
    exact sqrCmd_ofo hal hfit hspAl hoffEv hbound hmaxNext hodd hcol15 hn1 hn3 hjal hsw hinv hmem
  | ocOdd k rx ry o =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ho, hk⟩, hodd⟩, hcol15⟩, rfl⟩, hrx⟩, hry⟩, halu⟩, hjal⟩, hsw⟩
    subst o; subst k
    exact sqrCmd_ocOdd hal hfit hspAl hoffEv hbound hmaxNext hodd hcol15 hrx hry halu hjal hsw
      hinv hmem
  | ofe k r o =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ho, hk⟩, heven⟩, hcol15⟩, hr⟩, hn1⟩, hn3⟩, halu⟩, hjal⟩, hsw⟩
    subst o; subst k
    exact sqrCmd_ofe hal hfit hspAl hoffEv hbound hmaxNext heven hcol15 hr hn1 hn3 halu hjal hsw
      hinv hmem

noncomputable def checkSqrCmds : Nat → Nat → Nat → Nat → List SqrCmd → Bool
  | _, _, _, _, [] => true
  | col, off, nLimbs, maxS, c :: rest =>
    checkSqrCmd col off nLimbs maxS c &&
      checkSqrCmds (sqrCmdNextCol col c) (off + c.size) (sqrCmdNextLimbs nLimbs c)
        (sqrCmdNextMaxS maxS c) rest

def sqrCmdsFinal : Nat → Nat → Nat → Nat → List SqrCmd → Nat × Nat × Nat × Nat
  | col, off, nLimbs, maxS, [] => (col, off, nLimbs, maxS)
  | col, off, nLimbs, maxS, c :: rest =>
    sqrCmdsFinal (sqrCmdNextCol col c) (off + c.size) (sqrCmdNextLimbs nLimbs c)
      (sqrCmdNextMaxS maxS c) rest

def sqrCmdsAcc (x : Fe8) : Nat → Nat → List SqrCmd → Nat
  | _, acc, [] => acc
  | col, acc, c :: rest => sqrCmdsAcc x (sqrCmdNextCol col c) (acc + sqrCmdTerm x col c) rest

private theorem sqrCmds_run {subrBase sp : BitVec 32} {x : Fe8}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp = true) :
    ∀ (cmds : List SqrCmd) (col off nLimbs maxS acc : Nat)
      (d : MachineData 32) (frame : List (BitVec 32)) (R : Mem 32 → Prop) (tr : LeakTrace 32),
      checkSqrCmds col off nLimbs maxS cmds = true →
      SqrInv x sp col nLimbs maxS acc d.regs frame →
      (d.dmem =⋆ wordsAt sp frame ⋆ R) →
      let fin := sqrCmdsFinal col off nLimbs maxS cmds
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
        (fun st =>
          st.ms.pc = pcAt subrBase fin.2.1 ∧
          (∃ frame', frame'.length = 20 ∧ frame'.drop 15 = frame.drop 15 ∧
            (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
            SqrInv x sp fin.1 fin.2.2.1 fin.2.2.2 (sqrCmdsAcc x col acc cmds)
              st.ms.data.regs frame') ∧
          st.leak = tr ++ sqrCmdsLeak subrBase sp cmds)
        ⟨⟨d, pcAt subrBase off⟩, tr⟩
  | [], col, off, nLimbs, maxS, acc, d, frame, R, tr, _, hinv, hmem =>
    .done _ ⟨rfl, ⟨frame, hinv.hlen, rfl, hmem, hinv⟩, by simp [sqrCmdsLeak]⟩
  | c :: rest, col, off, nLimbs, maxS, acc, d, frame, R, tr, hchk, hinv, hmem => by
    simp only [checkSqrCmds, Bool.and_eq_true] at hchk
    refine eventually_trans _ _ _ _ (sqrCmd_step hal hfit hspAl hchk.1 hinv hmem) ?_
    rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, ⟨frame1, _, hdrop1, hmem1, hinv1⟩, hlk1⟩
    dsimp only at hpc1 hdrop1 hmem1 hinv1 hlk1
    subst hpc1 hlk1
    refine eventually_trans _ _ _ _
      (sqrCmds_run hal hfit hspAl rest _ _ _ _ _ d1 frame1 R _ hchk.2 hinv1 hmem1) ?_
    rintro st ⟨hpc2, ⟨frame2, hlen2, hdrop2, hmem2, hinv2⟩, hlk2⟩
    refine .done _ ⟨hpc2, ⟨frame2, hlen2, hdrop2.trans hdrop1, hmem2, hinv2⟩, ?_⟩
    rw [hlk2]; simp only [sqrCmdsLeak, List.append_assoc]

/-- O(1)-depth tail-walking command checker on `hws` starting at halfword `off / 2`. -/
noncomputable def checkSqrCmdRel (hws : List (BitVec 16)) (col off nLimbs maxS : Nat)
    (c : SqrCmd) : Bool :=
  (off % 2 == 0) && (off + c.size ≤ 708) && (sqrCmdNextMaxS maxS c < 5 * 2 ^ 64) &&
  match c with
  | .cm1 rx ry o =>
    o == off && isFe8OpReg rx && isFe8OpReg ry && nLimbs == 2 &&
    decide (decodeHwsAluBlock hws 0 7 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry), (4, .ADD .t0 .t0 .a3),
            (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4),
            (4, .SLTU .t2 .t1 .a4)])
  | .oc rx ry o =>
    o == off && isFe8OpReg rx && isFe8OpReg ry && nLimbs == 3 &&
    decide (decodeHwsAluBlock hws 0 2 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)]) &&
    decide (decodeHwsAt hws 4 =
      some (4, (⟨.JAL .ra (.int64 (-(Int64.ofNat (o + 8))))⟩ : Instr)))
  | .noc2 rx ry o =>
    o == off && isFe8OpReg rx && isFe8OpReg ry && nLimbs == 2 && (maxS + maxProd32 < 2 ^ 64) &&
    decide (decodeHwsAluBlock hws 0 6 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry), (4, .ADD .t0 .t0 .a3),
            (4, .SLTU .a3 .t0 .a3), (2, .ADD .a4 .a4 .a3), (2, .ADD .t1 .t1 .a4)])
  | .c1z rx ry o =>
    o == off && isFe8OpReg rx && isFe8OpReg ry && nLimbs == 1 &&
    decide (decodeHwsAluBlock hws 0 5 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .t1 rx ry), (4, .ADD .t0 .t0 .a3),
            (4, .SLTU .a3 .t0 .a3), (4, .ADD .t1 .t1 .a3)])
  | .ofo k o =>
    o == off && k == col && col % 2 == 1 && col < 15 && (1 ≤ nLimbs) && (nLimbs ≤ 3) &&
    decide (decodeHwsAt hws 0 =
      some (2, (⟨.JAL .ra (.int64 (Int64.ofNat 40 - Int64.ofNat o))⟩ : Instr))) &&
    decide (decodeHwsAt hws 1 =
      some (2, (⟨.SW .a3 ⟨.sp, .int64 (Int64.ofNat (4 * k))⟩⟩ : Instr)))
  | .ocOdd k rx ry o =>
    o == off && k == col && col % 2 == 1 && col < 15 && nLimbs == 3 &&
    isFe8OpReg rx && isFe8OpReg ry &&
    decide (decodeHwsAluBlock hws 0 2 =
      some [(4, .MUL .a3 rx ry), (4, .MULHU .a4 rx ry)]) &&
    decide (decodeHwsAt hws 4 =
      some (2, (⟨.JAL .ra (.int64 (Int64.ofNat 20 - Int64.ofNat (o + 8)))⟩ : Instr))) &&
    decide (decodeHwsAt hws 5 =
      some (2, (⟨.SW .a3 ⟨.sp, .int64 (Int64.ofNat (4 * k))⟩⟩ : Instr)))
  | .ofe k r o =>
    o == off && k == col && col % 2 == 0 && col < 15 && isFe8OpReg r &&
    (1 ≤ nLimbs) && (nLimbs ≤ 3) &&
    decide (decodeHwsAluBlock hws 0 2 =
      some [(4, .MUL .a3 r r), (4, .MULHU .a4 r r)]) &&
    decide (decodeHwsAt hws 4 =
      some (2, (⟨.JAL .ra (.int64 (Int64.ofNat 64 - Int64.ofNat (o + 8)))⟩ : Instr))) &&
    decide (decodeHwsAt hws 5 =
      some (2, (⟨.SW .a3 ⟨.sp, .int64 (Int64.ofNat (4 * k))⟩⟩ : Instr)))

noncomputable def checkSqrCmdsWalk :
    List (BitVec 16) → Nat → Nat → Nat → Nat → List SqrCmd → Bool
  | _, _, _, _, _, [] => true
  | hws, col, off, nLimbs, maxS, c :: rest =>
    checkSqrCmdRel hws col off nLimbs maxS c &&
      checkSqrCmdsWalk (hws.drop (c.size / 2)) (sqrCmdNextCol col c) (off + c.size)
        (sqrCmdNextLimbs nLimbs c) (sqrCmdNextMaxS maxS c) rest

private theorem decodeHwsAt_drop (hws : List (BitVec 16)) (k i : Nat) :
    decodeHwsAt (hws.drop k) i = decodeHwsAt hws (k + i) := by
  simp only [decodeHwsAt, List.getElem?_drop, Nat.add_assoc]

private theorem decodeHwsAluBlock_drop (hws : List (BitVec 16)) (k : Nat) :
    ∀ n i, decodeHwsAluBlock (hws.drop k) i n = decodeHwsAluBlock hws (k + i) n
  | 0, _ => rfl
  | n + 1, i => by
    simp only [decodeHwsAluBlock, decodeHwsAt_drop]
    cases decodeHwsAt hws (k + i) with
    | none => rfl
    | some p =>
      dsimp only
      split
      · rw [decodeHwsAluBlock_drop hws k n (i + p.1 / 2), Nat.add_assoc]
      · rfl

private theorem checkSqrCmdRel_eq (col off nLimbs maxS : Nat) (c : SqrCmd) (hev : off % 2 = 0) :
    checkSqrCmdRel (feSqrCompactHws.drop (off / 2)) col off nLimbs maxS c =
      checkSqrCmd col off nLimbs maxS c := by
  unfold checkSqrCmdRel checkSqrCmd
  cases c with
  | cm1 rx ry o | noc2 rx ry o | c1z rx ry o =>
    by_cases h : o = off
    · subst h; simp only [decodeHwsAluBlock_drop, Nat.add_zero]
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_and]
  | oc rx ry o =>
    by_cases h : o = off
    · subst h
      simp only [decodeHwsAluBlock_drop, decodeHwsAt_drop, Nat.add_zero,
        show o / 2 + 4 = (o + 8) / 2 by omega]
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_and]
  | ofo k o =>
    by_cases h : o = off
    · subst h
      simp only [decodeHwsAt_drop, Nat.add_zero, show o / 2 + 1 = (o + 2) / 2 by omega]
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_and]
  | ocOdd k rx ry o | ofe k r o =>
    by_cases h : o = off
    · subst h
      simp only [decodeHwsAluBlock_drop, decodeHwsAt_drop, Nat.add_zero,
        show o / 2 + 4 = (o + 8) / 2 by omega, show o / 2 + 5 = (o + 10) / 2 by omega]
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_and]

private theorem checkSqrCmds_of_walk :
    ∀ (cmds : List SqrCmd) (col off nLimbs maxS : Nat),
      checkSqrCmdsWalk (feSqrCompactHws.drop (off / 2)) col off nLimbs maxS cmds = true →
      checkSqrCmds col off nLimbs maxS cmds = true
  | [], _, _, _, _, _ => rfl
  | c :: rest, col, off, nLimbs, maxS, h => by
    simp only [checkSqrCmdsWalk, Bool.and_eq_true] at h
    have hev : off % 2 = 0 := by
      have h1 := h.1
      simp only [checkSqrCmdRel, Bool.and_eq_true, beq_iff_eq] at h1
      exact h1.1.1.1
    have hc : checkSqrCmd col off nLimbs maxS c = true :=
      (checkSqrCmdRel_eq col off nLimbs maxS c hev).symm.trans h.1
    have hdrop : (feSqrCompactHws.drop (off / 2)).drop (c.size / 2) =
        feSqrCompactHws.drop ((off + c.size) / 2) := by
      rw [List.drop_drop]
      congr 1
      cases c <;> simp [SqrCmd.size] <;> omega
    have hr := h.2
    rw [hdrop] at hr
    simp only [checkSqrCmds, Bool.and_eq_true]
    exact ⟨hc, checkSqrCmds_of_walk rest _ _ _ _ hr⟩

private theorem checkSqrCmds_append (a b : List SqrCmd) :
    ∀ col off nLimbs maxS,
      checkSqrCmds col off nLimbs maxS a = true →
      checkSqrCmds (sqrCmdsFinal col off nLimbs maxS a).1
        (sqrCmdsFinal col off nLimbs maxS a).2.1
        (sqrCmdsFinal col off nLimbs maxS a).2.2.1
        (sqrCmdsFinal col off nLimbs maxS a).2.2.2 b = true →
      checkSqrCmds col off nLimbs maxS (a ++ b) = true := by
  induction a with
  | nil => intro _ _ _ _ _ hb; exact hb
  | cons c rest ih =>
    intro col off nLimbs maxS ha hb
    simp only [List.cons_append, checkSqrCmds, sqrCmdsFinal, Bool.and_eq_true] at ha hb ⊢
    exact ⟨ha.1, ih _ _ _ _ ha.2 hb⟩

def feSqrS1 : List SqrCmd :=
  [ .ofo 1 0x090, .noc2 .a1 .s0 0x094, .ofe 2 .a2 0x0a8
  , .c1z .a1 .s1 0x0b4, .cm1 .a2 .s0 0x0c8, .ofo 3 0x0e0 ]

def feSqrS2 : List SqrCmd :=
  [ .cm1 .a1 .gp 0x0e4, .oc .a2 .s1 0x0fc, .ofe 4 .s0 0x108
  , .cm1 .a1 .tp 0x114, .oc .a2 .gp 0x12c, .ocOdd 5 .s0 .s1 0x138 ]

def feSqrS3 : List SqrCmd :=
  [ .cm1 .a1 .x26 0x144, .oc .a2 .tp 0x15c, .oc .s0 .gp 0x168, .ofe 6 .s1 0x174
  , .cm1 .a1 .x27 0x180, .oc .a2 .x26 0x198 ]

def feSqrS4 : List SqrCmd :=
  [ .oc .s0 .tp 0x1a4, .ocOdd 7 .s1 .gp 0x1b0
  , .cm1 .a2 .x27 0x1bc, .oc .s0 .x26 0x1d4, .oc .s1 .tp 0x1e0, .ofe 8 .gp 0x1ec ]

def feSqrS5 : List SqrCmd :=
  [ .cm1 .s0 .x27 0x1f8, .oc .s1 .x26 0x210, .ocOdd 9 .gp .tp 0x21c
  , .cm1 .s1 .x27 0x228, .oc .gp .x26 0x240, .ofe 10 .tp 0x24c ]

def feSqrS6 : List SqrCmd :=
  [ .cm1 .gp .x27 0x258, .ocOdd 11 .tp .x26 0x270
  , .noc2 .tp .x27 0x27c, .ofe 12 .x26 0x290
  , .c1z .x26 .x27 0x29c, .ofo 13 0x2b0, .ofe 14 .x27 0x2b4 ]

def feSqrScript : List SqrCmd :=
  feSqrS1 ++ feSqrS2 ++ feSqrS3 ++ feSqrS4 ++ feSqrS5 ++ feSqrS6

private theorem feSqrS1_fin :
    sqrCmdsFinal 1 0x090 3 maxProd32 feSqrS1 = (4, 0x0e4, 2, 0x1fffffffd) := by decide
private theorem feSqrS2_fin :
    sqrCmdsFinal 4 0x0e4 2 0x1fffffffd feSqrS2 = (6, 0x144, 2, 0x2fffffffc) := by decide
private theorem feSqrS3_fin :
    sqrCmdsFinal 6 0x144 2 0x2fffffffc feSqrS3 = (7, 0x1a4, 3, 0x1fffffffefffffffe) := by decide
private theorem feSqrS4_fin :
    sqrCmdsFinal 7 0x1a4 3 0x1fffffffefffffffe feSqrS4 = (9, 0x1f8, 2, 0x2fffffffd) := by decide
private theorem feSqrS5_fin :
    sqrCmdsFinal 9 0x1f8 2 0x2fffffffd feSqrS5 = (11, 0x258, 2, 0x1fffffffe) := by decide
private theorem feSqrS6_fin :
    sqrCmdsFinal 11 0x258 2 0x1fffffffe feSqrS6 = (15, 0x2c0, 0, 0) := by decide

private theorem feSqrS1_ok :
    checkSqrCmdsWalk (feSqrCompactHws.drop (0x090 / 2)) 1 0x090 3 maxProd32 feSqrS1 = true := by
  decide
private theorem feSqrS2_ok :
    checkSqrCmdsWalk (feSqrCompactHws.drop (0x0e4 / 2)) 4 0x0e4 2 0x1fffffffd feSqrS2 = true := by
  decide
private theorem feSqrS3_ok :
    checkSqrCmdsWalk (feSqrCompactHws.drop (0x144 / 2)) 6 0x144 2 0x2fffffffc feSqrS3 = true := by
  decide
private theorem feSqrS4_ok :
    checkSqrCmdsWalk (feSqrCompactHws.drop (0x1a4 / 2)) 7 0x1a4 3 0x1fffffffefffffffe
      feSqrS4 = true := by decide
private theorem feSqrS5_ok :
    checkSqrCmdsWalk (feSqrCompactHws.drop (0x1f8 / 2)) 9 0x1f8 2 0x2fffffffd feSqrS5 = true := by
  decide
private theorem feSqrS6_ok :
    checkSqrCmdsWalk (feSqrCompactHws.drop (0x258 / 2)) 11 0x258 2 0x1fffffffe feSqrS6 = true := by
  decide

private theorem sqrCmdsFinal_append (a b : List SqrCmd) :
    ∀ col off nLimbs maxS,
      sqrCmdsFinal col off nLimbs maxS (a ++ b) =
        let fin := sqrCmdsFinal col off nLimbs maxS a
        sqrCmdsFinal fin.1 fin.2.1 fin.2.2.1 fin.2.2.2 b := by
  induction a with
  | nil => intro _ _ _ _; rfl
  | cons c rest ih => intro col off nLimbs maxS; exact ih _ _ _ _

theorem feSqrScript_check :
    checkSqrCmds 1 0x090 3 maxProd32 feSqrScript = true := by
  have h1 := checkSqrCmds_of_walk feSqrS1 1 0x090 3 maxProd32 feSqrS1_ok
  have h2 := checkSqrCmds_of_walk feSqrS2 4 0x0e4 2 0x1fffffffd feSqrS2_ok
  have h3 := checkSqrCmds_of_walk feSqrS3 6 0x144 2 0x2fffffffc feSqrS3_ok
  have h4 := checkSqrCmds_of_walk feSqrS4 7 0x1a4 3 0x1fffffffefffffffe feSqrS4_ok
  have h5 := checkSqrCmds_of_walk feSqrS5 9 0x1f8 2 0x2fffffffd feSqrS5_ok
  have h6 := checkSqrCmds_of_walk feSqrS6 11 0x258 2 0x1fffffffe feSqrS6_ok
  have h12 :=
    checkSqrCmds_append feSqrS1 feSqrS2 1 0x090 3 maxProd32 h1 (by rw [feSqrS1_fin]; exact h2)
  have hf12 : sqrCmdsFinal 1 0x090 3 maxProd32 (feSqrS1 ++ feSqrS2) = (6, 0x144, 2, 0x2fffffffc) :=
    by
    rw [sqrCmdsFinal_append, feSqrS1_fin]; exact feSqrS2_fin
  have h123 := checkSqrCmds_append (feSqrS1 ++ feSqrS2) feSqrS3 1 0x090 3 maxProd32 h12
    (by rw [hf12]; exact h3)
  have hf123 : sqrCmdsFinal 1 0x090 3 maxProd32 (feSqrS1 ++ feSqrS2 ++ feSqrS3) =
      (7, 0x1a4, 3, 0x1fffffffefffffffe) := by
    rw [sqrCmdsFinal_append, hf12]; exact feSqrS3_fin
  have h1234 := checkSqrCmds_append (feSqrS1 ++ feSqrS2 ++ feSqrS3) feSqrS4 1 0x090 3 maxProd32 h123
    (by rw [hf123]; exact h4)
  have hf1234 : sqrCmdsFinal 1 0x090 3 maxProd32 (feSqrS1 ++ feSqrS2 ++ feSqrS3 ++ feSqrS4) =
      (9, 0x1f8, 2, 0x2fffffffd) := by
    rw [sqrCmdsFinal_append, hf123]; exact feSqrS4_fin
  have h12345 := checkSqrCmds_append (feSqrS1 ++ feSqrS2 ++ feSqrS3 ++ feSqrS4) feSqrS5
    1 0x090 3 maxProd32 h1234 (by rw [hf1234]; exact h5)
  have hf12345 :
      sqrCmdsFinal 1 0x090 3 maxProd32 (feSqrS1 ++ feSqrS2 ++ feSqrS3 ++ feSqrS4 ++ feSqrS5) =
      (11, 0x258, 2, 0x1fffffffe) := by
    rw [sqrCmdsFinal_append, hf1234]; exact feSqrS5_fin
  exact checkSqrCmds_append (feSqrS1 ++ feSqrS2 ++ feSqrS3 ++ feSqrS4 ++ feSqrS5) feSqrS6
    1 0x090 3 maxProd32 h12345 (by rw [hf12345]; exact h6)

theorem feSqrScript_final :
    sqrCmdsFinal 1 0x090 3 maxProd32 feSqrScript = (15, 0x2c0, 0, 0) := by
  unfold feSqrScript
  rw [sqrCmdsFinal_append, sqrCmdsFinal_append, sqrCmdsFinal_append, sqrCmdsFinal_append,
    sqrCmdsFinal_append, feSqrS1_fin, feSqrS2_fin, feSqrS3_fin, feSqrS4_fin, feSqrS5_fin]
  exact feSqrS6_fin

private theorem sqr4_expand (a b c d : Nat) :
    (a + 2 ^ 32 * b + 2 ^ 64 * c + 2 ^ 96 * d) * (a + 2 ^ 32 * b + 2 ^ 64 * c + 2 ^ 96 * d) =
    a * a + 2 * (a * b) * 2 ^ 32 + (2 * (a * c) + b * b) * 2 ^ 64 +
    (2 * (a * d) + 2 * (b * c)) * 2 ^ 96 + (2 * (b * d) + c * c) * 2 ^ 128 +
    2 * (c * d) * 2 ^ 160 + d * d * 2 ^ 192 := by
  have h : ∀ (x y z w : Int),
      (x + 2 ^ 32 * y + 2 ^ 64 * z + 2 ^ 96 * w) * (x + 2 ^ 32 * y + 2 ^ 64 * z + 2 ^ 96 * w) =
      x * x + 2 * (x * y) * 2 ^ 32 + (2 * (x * z) + y * y) * 2 ^ 64 +
      (2 * (x * w) + 2 * (y * z)) * 2 ^ 96 + (2 * (y * w) + z * z) * 2 ^ 128 +
      2 * (z * w) * 2 ^ 160 + w * w * 2 ^ 192 := by intros; grobner
  exact Int.ofNat.inj (by simpa [Int.natCast_add, Int.natCast_mul] using h a b c d)

private theorem cross4_expand (a b c d e f g h : Nat) :
    2 * ((a + 2 ^ 32 * b + 2 ^ 64 * c + 2 ^ 96 * d) *
      (e + 2 ^ 32 * f + 2 ^ 64 * g + 2 ^ 96 * h)) =
    2 * (a * e) + (2 * (a * f) + 2 * (b * e)) * 2 ^ 32 +
    (2 * (a * g) + 2 * (b * f) + 2 * (c * e)) * 2 ^ 64 +
    (2 * (a * h) + 2 * (b * g) + 2 * (c * f) + 2 * (d * e)) * 2 ^ 96 +
    (2 * (b * h) + 2 * (c * g) + 2 * (d * f)) * 2 ^ 128 +
    (2 * (c * h) + 2 * (d * g)) * 2 ^ 160 + 2 * (d * h) * 2 ^ 192 := by
  have hz : ∀ (a b c d e f g h : Int),
      2 * ((a + 2 ^ 32 * b + 2 ^ 64 * c + 2 ^ 96 * d) *
        (e + 2 ^ 32 * f + 2 ^ 64 * g + 2 ^ 96 * h)) =
      2 * (a * e) + (2 * (a * f) + 2 * (b * e)) * 2 ^ 32 +
      (2 * (a * g) + 2 * (b * f) + 2 * (c * e)) * 2 ^ 64 +
      (2 * (a * h) + 2 * (b * g) + 2 * (c * f) + 2 * (d * e)) * 2 ^ 96 +
      (2 * (b * h) + 2 * (c * g) + 2 * (d * f)) * 2 ^ 128 +
      (2 * (c * h) + 2 * (d * g)) * 2 ^ 160 + 2 * (d * h) * 2 ^ 192 := by intros; grobner
  exact Int.ofNat.inj (by simpa [Int.natCast_add, Int.natCast_mul] using hz a b c d e f g h)

theorem feSqrScript_acc_eq (x : Fe8) :
    sqrCmdsAcc x 1
      (x.l0.toNat * x.l0.toNat + 2 * (x.l0.toNat * x.l1.toNat) * 2 ^ 32) feSqrScript =
      x.val * x.val := by
  dsimp only [feSqrScript, feSqrS1, feSqrS2, feSqrS3, feSqrS4, feSqrS5, feSqrS6,
    List.append_assoc, List.cons_append, List.nil_append, sqrCmdsAcc, sqrCmdTerm,
    sqrCmdNextCol, fe8RegVal, Fe8.val]
  let A := x.l0.toNat + 2 ^ 32 * x.l1.toNat + 2 ^ 64 * x.l2.toNat + 2 ^ 96 * x.l3.toNat
  let C := x.l4.toNat + 2 ^ 32 * x.l5.toNat + 2 ^ 64 * x.l6.toNat + 2 ^ 96 * x.l7.toNat
  have hsplit : x.l0.toNat + 2 ^ 32 * x.l1.toNat + 2 ^ 64 * x.l2.toNat + 2 ^ 96 * x.l3.toNat +
      2 ^ 128 * x.l4.toNat + 2 ^ 160 * x.l5.toNat + 2 ^ 192 * x.l6.toNat +
      2 ^ 224 * x.l7.toNat = A + 2 ^ 128 * C := by dsimp only [A, C]; omega
  have hsq : (A + 2 ^ 128 * C) * (A + 2 ^ 128 * C) =
      A * A + 2 ^ 128 * (2 * (A * C)) + 2 ^ 256 * (C * C) := by
    have hz : ∀ (u v : Int), (u + 2 ^ 128 * v) * (u + 2 ^ 128 * v) =
        u * u + 2 ^ 128 * (2 * (u * v)) + 2 ^ 256 * (v * v) := by intros; grobner
    exact Int.ofNat.inj (by simpa [Int.natCast_add, Int.natCast_mul] using hz A C)
  have hAA := sqr4_expand x.l0.toNat x.l1.toNat x.l2.toNat x.l3.toNat
  have hCC := sqr4_expand x.l4.toNat x.l5.toNat x.l6.toNat x.l7.toNat
  have hAC := cross4_expand x.l0.toNat x.l1.toNat x.l2.toNat x.l3.toNat
    x.l4.toNat x.l5.toNat x.l6.toNat x.l7.toNat
  rw [hsplit, hsq]
  change _ = A * A + 2 ^ 128 * (2 * (A * C)) + 2 ^ 256 * (C * C)
  rw [show A * A = _ from hAA, show C * C = _ from hCC, show 2 * (A * C) = _ from hAC]
  omega

/-! ## 5. Factored Prologue + `feSqrBody_spec` + `feSqrCompact_spec` -/

noncomputable def feSqrLoadLeak (base xPtr : BitVec 32) : LeakTrace 32 :=
  [.fetch (base + 0x58#32) 2, .load (xPtr + 4#32) .W32,
   .fetch (base + 0x5a#32) 2, .load (xPtr + 8#32) .W32,
   .fetch (base + 0x5c#32) 2, .load (xPtr + 12#32) .W32,
   .fetch (base + 0x5e#32) 2, .load (xPtr + 20#32) .W32,
   .fetch (base + 0x60#32) 4, .load (xPtr + 16#32) .W32,
   .fetch (base + 0x64#32) 4, .load (xPtr + 24#32) .W32,
   .fetch (base + 0x68#32) 4, .load (xPtr + 28#32) .W32,
   .fetch (base + 0x6c#32) 2,
   .fetch (base + 0x6e#32) 2, .load xPtr .W32]

noncomputable def feSqrBodyLeak (base xPtr sp : BitVec 32) : LeakTrace 32 :=
  feSqrLoadLeak base xPtr ++
  [.fetch (base + 0x70#32) 2,
   .fetch (base + 0x72#32) 2, .store (sp + 64#32) .W32,
   .fetch (base + 0x74#32) 2, .store (sp + 68#32) .W32,
   .fetch (base + 0x76#32) 2, .fetch (base + 0x78#32) 2, .fetch (base + 0x7a#32) 2,
   .fetch (base + 0x7c#32) 4, .fetch (base + 0x80#32) 4,
   .fetch (base + 0x84#32) 4, .store sp .W32,
   .fetch (base + 0x88#32) 4, .fetch (base + 0x8c#32) 4] ++
  sqrCmdsLeak base sp feSqrScript ++
  [.fetch (base + 0x2c0#32) 4]

/-- Factored 8-limb load prologue (`+0x58..+0x70`) to prevent chained `RegFile.set` blowup. -/
private theorem feSqrLoad_spec {subrBase sp0 outPtr xPtr : BitVec 32} {x : Fe8}
    {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hxAl : isAligned .W32 xPtr = true)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr)
    (hread : Fe8Readable d.dmem xPtr x) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x70 ∧ st.ms.data.dmem = d.dmem ∧
        SqrOperandsOk st.ms.data.regs x ∧
        st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.leak = tr ++ feSqrLoadLeak subrBase xPtr)
      ⟨⟨d, pcAt subrBase 0x58⟩, tr⟩ := by
  have hsz := feSqrCompactSubr_size
  rcases hread with ⟨⟨F0, hr0⟩, ⟨F1, hr1⟩, ⟨F2, hr2⟩, ⟨F3, hr3⟩,
    ⟨F4, hr4⟩, ⟨F5, hr5⟩, ⟨F6, hr6⟩, ⟨F7, hr7⟩⟩
  have hlo : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x60 ∧ st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a1 = xPtr ∧ st.ms.data.regs.get .a2 = x.l1 ∧
        st.ms.data.regs.get .s0 = x.l2 ∧ st.ms.data.regs.get .s1 = x.l3 ∧
        st.ms.data.regs.get .a3 = x.l5 ∧ st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.leak = tr ++
          [.fetch (subrBase + 0x58#32) 2, .load (xPtr + 4#32) .W32,
           .fetch (subrBase + 0x5a#32) 2, .load (xPtr + 8#32) .W32,
           .fetch (subrBase + 0x5c#32) 2, .load (xPtr + 12#32) .W32,
           .fetch (subrBase + 0x5e#32) 2, .load (xPtr + 20#32) .W32])
      ⟨⟨d, pcAt subrBase 0x58⟩, tr⟩ := by
    have ha1_1 : (d.regs.set .a2 x.l1).get .a1 = xPtr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha1]
    have ha1_2 : ((d.regs.set .a2 x.l1).set .s0 x.l2).get .a1 = xPtr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha1_1]
    have ha1_3 : (((d.regs.set .a2 x.l1).set .s0 x.l2).set .s1 x.l3).get .a1 = xPtr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha1_2]
    refine reloc_lw_step (off := 0x58) (sz := 2) (rd := .a2) (rs1 := .a1) (imm := 4)
      (v := x.l1) (R := F1) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
      (by rw [ha1]; exact hr1) (by rw [ha1]; exact isAligned_add_mul4 hxAl 1) ?_
    refine reloc_lw_step (off := 0x5a) (sz := 2) (rd := .s0) (rs1 := .a1) (imm := 8)
      (v := x.l2) (R := F2) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
      (by rw [ha1_1]; exact hr2) (by rw [ha1_1]; exact isAligned_add_mul4 hxAl 2) ?_
    refine reloc_lw_step (off := 0x5c) (sz := 2) (rd := .s1) (rs1 := .a1) (imm := 12)
      (v := x.l3) (R := F3) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
      (by rw [ha1_2]; exact hr3) (by rw [ha1_2]; exact isAligned_add_mul4 hxAl 3) ?_
    refine reloc_lw_step (off := 0x5e) (sz := 2) (rd := .a3) (rs1 := .a1) (imm := 20)
      (v := x.l5) (R := F5) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
      (by rw [ha1_3]; exact hr5) (by rw [ha1_3]; exact isAligned_add_mul4 hxAl 5) ?_
    refine .done _ ⟨rfl, rfl,
      by rw [RegFile.get_set_of_ne _ (by decide), ha1_3],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      by rw [RegFile.get_set_same _ (by decide)],
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hsp,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact ha0,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]),
      by rw [ha1, ha1_1, ha1_2, ha1_3]
         simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
  refine eventually_trans _ _ _ _ hlo ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, ha11, ha21, hs01, hs11, ha31, hsp1, ha01, hra1, hlk1⟩
  dsimp only at hpc1 hdm1 ha11 ha21 hs01 hs11 ha31 hsp1 ha01 hra1 hlk1
  subst hpc1 hlk1
  have h1 : (d1.regs.set .gp x.l4).get .a1 = xPtr := by
    rw [RegFile.get_set_of_ne _ (by decide), ha11]
  have h2 : ((d1.regs.set .gp x.l4).set .x26 x.l6).get .a1 = xPtr := by
    rw [RegFile.get_set_of_ne _ (by decide), h1]
  refine reloc_lw_step (off := 0x60) (sz := 4) (rd := .gp) (rs1 := .a1) (imm := 16)
    (v := x.l4) (R := F4) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by rw [ha11, hdm1]; exact hr4) (by rw [ha11]; exact isAligned_add_mul4 hxAl 4) ?_
  refine reloc_lw_step (off := 0x64) (sz := 4) (rd := .x26) (rs1 := .a1) (imm := 24)
    (v := x.l6) (R := F6) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by rw [h1, hdm1]; exact hr6) (by rw [h1]; exact isAligned_add_mul4 hxAl 6) ?_
  refine reloc_lw_step (off := 0x68) (sz := 4) (rd := .x27) (rs1 := .a1) (imm := 28)
    (v := x.l7) (R := F7) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by rw [h2, hdm1]; exact hr7) (by rw [h2]; exact isAligned_add_mul4 hxAl 7) ?_
  refine reloc_aluBlock_step [(2, .ADD .tp .x0 .a3)] hal hfit
    (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h6e : 0x6c + blockByteSize [(2, .ADD .tp .x0 .a3)] = 0x6e := rfl
  rw [h6e]
  have h3 : (evalAluOps (((d1.regs.set .gp x.l4).set .x26 x.l6).set .x27 x.l7)
      [(2, .ADD .tp .x0 .a3)]).get .a1 = xPtr := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h2]
  have htp3 : (evalAluOps (((d1.regs.set .gp x.l4).set .x26 x.l6).set .x27 x.l7)
      [(2, .ADD .tp .x0 .a3)]).get .tp = x.l5 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), show RegFile.get _ .x0 = 0#32 from rfl, BitVec.zero_add,
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), ha31]
  refine reloc_lw_step (off := 0x6e) (sz := 2) (rd := .a1) (rs1 := .a1) (imm := 0)
    (v := x.l0) (R := F0) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by rw [h3, hdm1]; simpa using hr0) (by rw [h3]; simpa using hxAl) ?_
  refine .done _ ⟨rfl, hdm1, ⟨by rw [RegFile.get_set_same _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide)]; dsimp only [evalAluOps, evalAluOp32]
         repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact ha21,
      by rw [RegFile.get_set_of_ne _ (by decide)]; dsimp only [evalAluOps, evalAluOp32]
         repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hs01,
      by rw [RegFile.get_set_of_ne _ (by decide)]; dsimp only [evalAluOps, evalAluOp32]
         repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hs11,
      by rw [RegFile.get_set_of_ne _ (by decide)]; dsimp only [evalAluOps, evalAluOp32]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide)]; exact htp3,
      by rw [RegFile.get_set_of_ne _ (by decide)]; dsimp only [evalAluOps, evalAluOp32]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_same _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide)]; dsimp only [evalAluOps, evalAluOp32]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩,
    by rw [RegFile.get_set_of_ne _ (by decide)]; dsimp only [evalAluOps, evalAluOp32]
       repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hsp1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; dsimp only [evalAluOps, evalAluOp32]
       repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact ha01,
    by rw [RegFile.get_set_of_ne _ (by decide)]; dsimp only [evalAluOps, evalAluOp32]
       repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hra1,
    by rw [ha11, h1, h2, h3]
       have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
       simp only [feSqrLoadLeak, aluBlockLeak, hz0, List.append_assoc, List.cons_append,
         List.nil_append, BitVec.add_zero]; rfl⟩

theorem feSqrBody_spec {subrBase sp0 outPtr xPtr : BitVec 32} {x : Fe8}
    {scratch : List (BitVec 32)} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp0 = true) (hxAl : isAligned .W32 xPtr = true)
    (hlen : scratch.length = 20)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr)
    (hread : Fe8Readable d.dmem xPtr x)
    (hmem : d.dmem =⋆ wordsAt (sp0 - 80#32) scratch ⋆ R) :
    let sp := sp0 - 80#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSqrCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x2c4 ∧
        st.ms.data.regs.get .sp = sp ∧
        (∃ (T : Fe16) (frame' : List (BitVec 32)),
          T.val = x.val * x.val ∧
          T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) ∧
          st.ms.data.regs.get .t2 = T.hi.l7 ∧
          frame'.length = 20 ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          MontRed8FrameReadable st.ms.data.dmem sp T (d.regs.get .ra) outPtr) ∧
        st.leak = tr ++ feSqrBodyLeak subrBase xPtr sp)
      ⟨⟨d, pcAt subrBase 0x58⟩, tr⟩ := by
  have hsz := feSqrCompactSubr_size
  let sp := sp0 - 80#32
  have hspEq : sp0 + (-80 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp]
    have h80 : (-80 : Int64).toBitVec.setWidth 32 = -80#32 := by decide
    rw [h80, ← BitVec.sub_eq_add_neg sp0 80#32]
  have hspAl' : isAligned .W32 sp = true := hspEq ▸ isAligned_sub80 hspAl
  refine eventually_trans _ _ _ _ (feSqrLoad_spec hal hfit hxAl hsp ha0 ha1 hread) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, hops1, hsp1, ha01, hra1, hlk1⟩
  dsimp only at hpc1 hdm1 hops1 hsp1 ha01 hra1 hlk1
  subst hpc1 hlk1
  refine reloc_aluBlock_step [(2, .ADDI .sp .sp (.int64 (-80)))] hal hfit
    (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h72 : 0x70 + blockByteSize [(2, .ADDI .sp .sp (.int64 (-80)))] = 0x72 := rfl
  rw [h72]
  let rfSp := evalAluOps d1.regs [(2, .ADDI .sp .sp (.int64 (-80)))]
  have hsp2 : rfSp.get .sp = sp := by
    dsimp only [rfSp, evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp1, hspEq]
  refine sw_wordsAt_step (off := 0x72) (sz := 2) (idx := 16) (rs2 := .ra)
    hal hfit (by omega) (by omega) hspAl' hsp2 (decodeAt_of_hws (by decide) (by decide))
    (hdm1 ▸ hmem) fun dm1 hdm1' => ?_
  refine sw_wordsAt_step (off := 0x74) (sz := 2) (idx := 17) (rs2 := .a0)
    hal hfit (by omega) (by simp [hlen]) hspAl' hsp2 (decodeAt_of_hws (by decide) (by decide))
    hdm1' fun dm2 hdm2 => ?_
  let initOps : List (Nat × Operation) :=
    [(2, .ADDI .t2 .x0 (.int64 0)), (2, .ADDI .a5 .x0 (.int64 0)), (2, .ADDI .t0 .x0 (.int64 0)),
     (4, .MUL .a3 .a1 .a1), (4, .MULHU .a0 .a1 .a1)]
  refine reloc_aluBlock_step initOps hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h84 : 0x76 + blockByteSize initOps = 0x84 := rfl
  rw [h84]
  let rfInit := evalAluOps rfSp initOps
  have hsp3 : rfInit.get .sp = sp := by
    dsimp only [rfInit, initOps, evalAluOps, evalAluOp32]
    repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    exact hsp2
  refine sw_wordsAt_step (off := 0x84) (sz := 4) (idx := 0) (rs2 := .a3)
    hal hfit (by omega) (by simp [hlen]) hspAl' hsp3 (decodeAt_of_hws (by decide) (by decide))
    hdm2 fun dm3 hdm3 => ?_
  let c1Ops : List (Nat × Operation) := [(4, .MUL .t0 .a1 .a2), (4, .MULHU .t1 .a1 .a2)]
  refine reloc_aluBlock_step c1Ops hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h90 : 0x88 + blockByteSize c1Ops = 0x90 := rfl
  rw [h90]
  let rf0 := evalAluOps rfInit c1Ops
  have hrf0 : SqrOperandsOk rf0 x ∧ rf0.get .sp = sp ∧
      rf0.get .a0 = rvMulhu x.l0 x.l0 ∧ rf0.get .a5 = 0#32 ∧
      rf0.get .t0 = x.l0 * x.l1 ∧ rf0.get .t1 = rvMulhu x.l0 x.l1 ∧ rf0.get .t2 = 0#32 := by
    rcases d1 with ⟨rf1, _, _⟩
    cases rf1
    dsimp only [rf0, rfInit, rfSp, c1Ops, initOps, evalAluOps, evalAluOp32, RegFile.get,
      RegFile.set, SqrOperandsOk] at hops1 hsp1 hspEq ⊢
    rw [hops1.1, hops1.2.1, hsp1, hspEq]
    exact ⟨⟨rfl, rfl, hops1.2.2⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let fr0 := ((scratch.set 16 (rfSp.get .ra)).set 17 (rfSp.get .a0)).set 0 (rfInit.get .a3)
  have hlen0 : fr0.length = 20 := by simp [fr0, hlen]
  have hws0 :
      fr0[0]'(by omega) = x.l0 * x.l0 ∧
      fr0[16]'(by omega) = d.regs.get .ra ∧
      fr0[17]'(by omega) = outPtr := by
    rcases d1 with ⟨rf1, _, _⟩
    cases rf1
    dsimp only [fr0, rfInit, rfSp, initOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set,
      SqrOperandsOk] at hops1 ha01 hra1 ⊢
    simp [hops1.1, ha01, hra1]
  have hInv0 : SqrInv x sp 1 3 maxProd32
      (x.l0.toNat * x.l0.toNat + 2 * (x.l0.toNat * x.l1.toNat) * 2 ^ 32) rf0 fr0 := by
    refine ⟨hrf0.1, hrf0.2.1, hlen0, by decide,
      by simp [hrf0.2.2.2.1], by simp, ?_, by decide, ?_⟩
    · simp only [sqrAccVal, maxProd32]
      rw [hrf0.2.2.2.2.1, hrf0.2.2.2.2.2.1, hrf0.2.2.2.2.2.2]
      have hm := u32_mul_exact x.l0 x.l1; have hle := u32_mul_le x.l0 x.l1
      have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
      omega
    · simp only [sqrAccVal]
      rw [hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1, hrf0.2.2.2.2.2.1, hrf0.2.2.2.2.2.2]
      have htk : fr0.take 1 = [x.l0 * x.l0] := by
        apply List.ext_getElem
        · simp [hlen0]
        · intro i hi1 _
          have hi0 : i = 0 := by simp [hlen0] at hi1; omega
          subst hi0; simp only [List.getElem_take]; exact hws0.1
      rw [htk]
      simp only [evalWords32, LimbGrind.evalRadix, List.map, show 32 * 1 = 32 by decide, ↓reduceIte]
      have hm0 := u32_mul_exact x.l0 x.l0
      have hm1 := u32_mul_exact x.l0 x.l1
      have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
      omega
  refine eventually_trans _ _ _ _
    (sqrCmds_run hal hfit hspAl' feSqrScript 1 0x90 3 maxProd32 _ _ _ R _
      feSqrScript_check hInv0 hdm3) ?_
  rw [feSqrScript_final, feSqrScript_acc_eq]
  rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨hpcF, ⟨frameF, hlenF, hdropF, hmemF, hinvF⟩, hlkF⟩
  dsimp only at hpcF hdropF hmemF hinvF hlkF
  subst hpcF hlkF
  refine reloc_aluBlock_step [(4, .ADD .t2 .a0 .a5)] hal hfit
    (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h2c4 : 0x2c0 + blockByteSize [(4, .ADD .t2 .a0 .a5)] = 0x2c4 := rfl
  rw [h2c4]
  have hsumF := hinvF.hsum
  simp only [sqrAccVal, Nat.mul_zero, Nat.add_zero, show 15 % 2 = 1 by decide, ↓reduceIte,
    show 32 * 15 = 480 by decide] at hsumF
  have hxLt : x.val * x.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
    Nat.mul_le_mul (by have := x.val_lt; omega) (by have := x.val_lt; omega)
  have ht15NoOv : (dF.regs.get .a0).toNat + (dF.regs.get .a5).toNat < 2 ^ 32 := by omega
  have ht15Eq : (dF.regs.get .a0 + dF.regs.get .a5).toNat =
      (dF.regs.get .a0).toNat + (dF.regs.get .a5).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt ht15NoOv
  let t15 := dF.regs.get .a0 + dF.regs.get .a5
  let T : Fe16 :=
    ⟨⟨frameF[0]'(by omega), frameF[1]'(by omega), frameF[2]'(by omega), frameF[3]'(by omega),
      frameF[4]'(by omega), frameF[5]'(by omega), frameF[6]'(by omega), frameF[7]'(by omega)⟩,
     ⟨frameF[8]'(by omega), frameF[9]'(by omega), frameF[10]'(by omega), frameF[11]'(by omega),
      frameF[12]'(by omega), frameF[13]'(by omega), frameF[14]'(by omega), t15⟩⟩
  have hTval : T.val = x.val * x.val := by
    rw [fe16_val_of_take15 hlenF]; dsimp only [t15]; rw [ht15Eq]; exact hsumF
  have hfr16 : frameF[16]'(by omega) = d.regs.get .ra := by
    have h := congrArg (fun l => l[1]?) hdropF
    rw [List.getElem?_drop, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : 15 + 1 < frameF.length),
      List.getElem?_eq_getElem (by omega : 15 + 1 < fr0.length)] at h
    exact (Option.some.inj h).trans hws0.2.1
  have hfr17 : frameF[17]'(by omega) = outPtr := by
    have h := congrArg (fun l => l[2]?) hdropF
    rw [List.getElem?_drop, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : 15 + 2 < frameF.length),
      List.getElem?_eq_getElem (by omega : 15 + 2 < fr0.length)] at h
    exact (Option.some.inj h).trans hws0.2.2
  have hMfr : MontRed8FrameReadable dF.dmem sp T (d.regs.get .ra) outPtr := by
    rw [← hfr16, ← hfr17]
    exact montRed8FrameReadable_of_wordsAt hlenF hmemF
  refine .done _ ⟨rfl, ?_, ⟨T, frameF, hTval, hTval ▸ hxLt, ?_, hlenF, hmemF, hMfr⟩, ?_⟩
  · dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), hinvF.hsp]
  · dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide)]
  · dsimp only [sp]
    simp only [feSqrBodyLeak, aluBlockLeak, c1Ops, initOps, List.append_assoc, List.cons_append,
      List.nil_append]
    have h0 : (sp0 - 80#32) + BitVec.ofNat 32 (4 * 0) = sp0 - 80#32 := by simp
    rw [h0]

theorem feSqrCompact_spec {img : ByteArray}
    {baseAddr sqrBase redBase foldBase sp0 outPtr xPtr : BitVec 32}
    {x old : Fe8} {scratch : List (BitVec 32)} {d : MachineData 32} {R : Mem 32 → Prop}
    {tr : LeakTrace 32} {deltaRed deltaFold : Int64}
    (halImg : baseAddr.toNat % 2 = 0) (hfitImg : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hsubSqr : SubImageAt img feSqrCompactSubr baseAddr sqrBase)
    (hsubRed : SubImageAt img montRed8BodySubr baseAddr redBase)
    (hsubFold : SubImageAt img lazyFoldAddSubr baseAddr foldBase)
    (halSqr : sqrBase.toNat % 2 = 0) (halRed : redBase.toNat % 2 = 0)
    (halFold : foldBase.toNat % 2 = 0)
    (hjSqrDec : decodeAt img (sqrBase.toNat - baseAddr.toNat + 0x2c4) =
      some (4, ⟨.JAL .x0 (.int64 deltaRed)⟩))
    (hjSqrTgt : ((sqrBase.toNat - baseAddr.toNat + 0x2c4 : Nat) : Int) + deltaRed.toInt =
      ((redBase.toNat - baseAddr.toNat : Nat) : Int))
    (hjRedOff : redBase.toNat - baseAddr.toNat + 468 < img.size)
    (hjRedDec : decodeAt img (redBase.toNat - baseAddr.toNat + 468) =
      some (4, ⟨.JAL .x0 (.int64 deltaFold)⟩))
    (hjRedTgt : ((redBase.toNat - baseAddr.toNat + 468 : Nat) : Int) + deltaFold.toInt =
      ((foldBase.toNat - baseAddr.toNat : Nat) : Int))
    (hspAl : isAligned .W32 sp0 = true) (houtAl : isAligned .W32 outPtr = true)
    (hxAl : isAligned .W32 xPtr = true) (hlen : scratch.length = 20)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr)
    (hread : Fe8Readable d.dmem xPtr x)
    (hmem : d.dmem =⋆ wordsAt (sp0 - 80#32) scratch ⋆ (fe8At outPtr old ⋆ R)) :
    let sp := sp0 - 80#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .sp = sp0 ∧
        (∃ (out : Fe8) (frame' : List (BitVec 32)),
          out.val < 2 ^ 256 ∧
          out.val % p256 = montSqr x.val ∧
          frame'.length = 20 ∧
          st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ (fe8At outPtr out ⋆ R)) ∧
        st.leak = tr ++ feSqrBodyLeak sqrBase xPtr sp ++
          [.fetch (sqrBase + 0x2c4#32) 4, .jump] ++
          montRed8BodyLeak redBase sp ++
          [.fetch (redBase + 468#32) 4, .jump] ++
          lazyFoldAddLeak foldBase outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt sqrBase 0x58⟩, tr⟩ := by
  have hfitS : sqrBase.toNat + feSqrCompactSubr.size ≤ 2 ^ 32 := by
    have := hsubSqr.1; have := hsubSqr.2.2.1; omega
  have hev1 := eventually_byteStepCT_subimage hsubSqr
    (feSqrBody_spec (tr := tr) halSqr hfitS hspAl hxAl hlen hsp ha0 ha1 hread hmem)
  refine eventually_trans _ _ _ _ hev1 ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hsp1, ⟨T, frame', hTval, hTle, ht21, hlen', hmem1, hMfr⟩, hlk1⟩
  dsimp only at hpc1 hsp1 hTval hTle ht21 hlen' hmem1 hMfr hlk1
  have hpc1Eq : pc1 = pcAt baseAddr (sqrBase.toNat - baseAddr.toNat + 0x2c4) := by
    rw [hpc1]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    have := hsubSqr.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  subst hpc1Eq hlk1
  have hjOff : sqrBase.toNat - baseAddr.toNat + 0x2c4 < img.size := by
    have := hsubSqr.2.1; have := hsubSqr.2.2.1; have := feSqrCompactSubr_size; omega
  have hloJ : 0 ≤ ((sqrBase.toNat - baseAddr.toNat + 0x2c4 : Nat) : Int) + deltaRed.toInt := by
    omega
  have htoNatJ : (((sqrBase.toNat - baseAddr.toNat + 0x2c4 : Nat) : Int) + deltaRed.toInt).toNat =
      redBase.toNat - baseAddr.toNat := by omega
  refine reloc_jal_step (sz := 4) (rd := .x0) (delta := deltaRed) halImg hfitImg hjOff hjSqrDec
    hloJ (by have := hsubRed.2.2.1; have := hsubRed.1; omega) (by rw [htoNatJ]; omega) ?_
  have hx0 : d1.regs.set .x0
      (baseAddr + BitVec.ofNat 32 (sqrBase.toNat - baseAddr.toNat + 0x2c4 + 4)) = d1.regs := by
    simp [RegFile.set]
  have hpcRed : pcAt baseAddr
      (((sqrBase.toNat - baseAddr.toNat + 0x2c4 : Nat) : Int) + deltaRed.toInt).toNat =
      pcAt redBase 0 := by
    rw [htoNatJ]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    have := hsubRed.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hx0, hpcRed]
  have hspAl' : isAligned .W32 (sp0 - 80#32) = true := by
    have h80 : sp0 + (-80 : Int64).toBitVec.setWidth 32 = sp0 - 80#32 := by
      apply BitVec.eq_of_toNat_eq
      have h : ((-80 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 80 := by decide
      rw [BitVec.toNat_add, BitVec.toNat_sub, h]; simp; omega
    exact h80 ▸ isAligned_sub80 hspAl
  have hmem1' : d1.dmem =⋆ fe8At outPtr old ⋆ (wordsAt (sp0 - 80#32) frame' ⋆ R) := by ecancel
  refine eventually_trans _ _ _ _
    (montRed8Lazy_spec halImg hfitImg hsubRed hsubFold halRed halFold hjRedOff hjRedDec hjRedTgt
      hspAl' houtAl hsp1 ht21 hTle hMfr hmem1') ?_
  rintro st ⟨hpc2, ha02, hra2, hsp2, ⟨out, houtLt, _, houtMul, hmem2⟩, hlk2⟩
  have hspRest : sp0 - 80#32 + 80#32 = sp0 := BitVec.sub_add_cancel sp0 80#32
  have hpcSqrEq : baseAddr + BitVec.ofNat 32 (sqrBase.toNat - baseAddr.toNat + 0x2c4) =
      sqrBase + 0x2c4#32 := by
    apply BitVec.eq_of_toNat_eq; have := hsubSqr.2.1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine .done _ ⟨hpc2, ha02, hra2, hsp2.trans hspRest,
    ⟨out, frame', houtLt, houtMul x.val x.val hTval, hlen', by ecancel⟩, ?_⟩
  rw [hlk2, hpcSqrEq]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
