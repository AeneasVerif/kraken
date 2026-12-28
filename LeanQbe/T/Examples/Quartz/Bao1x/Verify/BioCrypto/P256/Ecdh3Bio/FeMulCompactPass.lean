/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.FeMulCompactStep

/-!
# Shared Relocatable `FE_MUL_COMPACT` Kernel (`P256.Ecdh3Bio.FeMulCompactKernel`)

Verifies the 620-byte shared-loop 4-limb-window `FE_MUL_COMPACT` Montgomery multiplication kernel
ONCE over `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`), with 1-line `SubImageAt` certificates
into BOTH `p256_ecdh_3core_c1@0x2e0` and `p256_ecdh_3core_c2@0x22c`, falling straight into
`.Lmont_red8_lazy`:
1. Pure `u32` `L_WMAC_PP`, `.Llmul_j0_tail`, and `L_P2_STEP` carry-chain arithmetic lemmas.
2. Generic `eval_wmac` and `lP2Step_spec` (reused for all 4 rotations in `.Llmul_4b`).
3. Single 4×8-limb pass lemma `lmulPass_spec` applied twice (`x.lo * y` then `x.hi * y`).
4. Full composition with `P256.Subr.MontKernels.montRed8Lazy_spec` yielding
   `out.val < 2^256 ∧ out.val % p256 = montMul x.val y.val` with secret-independent `LeakTrace`.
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

/-! ## 4. Single 4×8-Limb Pass (`.Llmul_pass`) & Full `FE_MUL_COMPACT` Spec -/

private theorem checkLP2Step_j1 : checkLP2Step 0x80 4 4 .t1 .t2 .x26 .t0 = true := by decide
private theorem checkLP2Step_j2 : checkLP2Step 0xec 8 8 .t2 .x26 .t0 .t1 = true := by decide
private theorem checkLP2Step_j3 : checkLP2Step 0x158 12 12 .x26 .t0 .t1 .t2 = true := by decide
private theorem checkLP2Step_j4 : checkLP2Step 0x1cc 16 16 .t0 .t1 .t2 .x26 = true := by decide

noncomputable def lmulPassLeak (base x4Ptr a1Base yPtr : BitVec 32) : LeakTrace 32 :=
  [LeakEvent.fetch (base + 0x54#32) 2, .load x4Ptr .W32,
   .fetch (base + 0x56#32) 2, .load (x4Ptr + 4#32) .W32,
   .fetch (base + 0x58#32) 4, .load (x4Ptr + 8#32) .W32,
   .fetch (base + 0x5c#32) 4, .load (x4Ptr + 12#32) .W32,
   .fetch (base + 0x60#32) 4, .load yPtr .W32,
   .fetch (base + 0x64#32) 4, .fetch (base + 0x68#32) 4,
   .fetch (base + 0x6c#32) 4, .load a1Base .W32,
   .fetch (base + 0x70#32) 4, .fetch (base + 0x74#32) 4,
   .fetch (base + 0x78#32) 2, .store a1Base .W32,
   .fetch (base + 0x7a#32) 2,
   .fetch (base + 0x7c#32) 4, .jump] ++
  lmulJ0TailLeak base (base + 0x80#32) ++
  -- iter 1 (j = 1, 2, 3, not taken, j = 4, advance +16, jump back)
  lP2StepLeak base yPtr a1Base 0x80 4 4 .t1 .t2 .x26 .t0 ++
  lP2StepLeak base yPtr a1Base 0xec 8 8 .t2 .x26 .t0 .t1 ++
  lP2StepLeak base yPtr a1Base 0x158 12 12 .x26 .t0 .t1 .t2 ++
  [LeakEvent.fetch (base + 0x1c4#32) 4, .fetch (base + 0x1c8#32) 4, .branch false] ++
  lP2StepLeak base yPtr a1Base 0x1cc 16 16 .t0 .t1 .t2 .x26 ++
  [LeakEvent.fetch (base + 0x238#32) 2, .fetch (base + 0x23a#32) 2,
   .fetch (base + 0x23c#32) 4, .jump] ++
  -- iter 2 (j = 5, 6, 7, taken -> .Llmul_pdone)
  lP2StepLeak base (yPtr + 16#32) (a1Base + 16#32) 0x80 4 4 .t1 .t2 .x26 .t0 ++
  lP2StepLeak base (yPtr + 16#32) (a1Base + 16#32) 0xec 8 8 .t2 .x26 .t0 .t1 ++
  lP2StepLeak base (yPtr + 16#32) (a1Base + 16#32) 0x158 12 12 .x26 .t0 .t1 .t2 ++
  [LeakEvent.fetch (base + 0x1c4#32) 4, .fetch (base + 0x1c8#32) 4, .branch true]

/-- 4-limb readability predicate (`0..12(ptr)`). -/
noncomputable def Fe4Readable (dm : Mem 32) (ptr : BitVec 32) (x : Fe4) : Prop :=
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l0).At ptr) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l1).At (ptr + 4#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l2).At (ptr + 8#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l3).At (ptr + 12#32)) ⋆ R)

theorem fe4Readable_lo {dm : Mem 32} {ptr : BitVec 32} {x : Fe8} (h : Fe8Readable dm ptr x) :
    Fe4Readable dm ptr (fe8Lo4 x) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem fe4Readable_hi {dm : Mem 32} {ptr : BitVec 32} {x : Fe8} (h : Fe8Readable dm ptr x) :
    Fe4Readable dm (ptr + 16#32) (fe8Hi4 x) := by
  rcases h with ⟨_, _, _, _, h4, h5, h6, h7⟩
  refine ⟨h4, ?_, ?_, ?_⟩
  · simpa [fe8Hi4, BitVec.add_assoc] using h5
  · simpa [fe8Hi4, BitVec.add_assoc] using h6
  · simpa [fe8Hi4, BitVec.add_assoc] using h7

private theorem mul4x8_combine_arith
    (o0 o1 o2 o3 o4 o5 o6 o7 n0 n1 n2 n3 n4 n5 n6 n7 : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 c0 c1 c2 c3 : Nat)
    (h0 : n0 + 2 ^ 32 * c0 = o0 + p0)
    (h1 : n1 + 2 ^ 32 * n2 + 2 ^ 64 * n3 + 2 ^ 96 * c1 =
      o1 + 2 ^ 32 * o2 + 2 ^ 64 * o3 + c0 + p1 + 2 ^ 32 * p2 + 2 ^ 64 * p3)
    (h2 : n4 + 2 ^ 32 * c2 = o4 + c1 + p4)
    (h3 : n5 + 2 ^ 32 * n6 + 2 ^ 64 * n7 + 2 ^ 96 * c3 =
      o5 + 2 ^ 32 * o6 + 2 ^ 64 * o7 + c2 + p5 + 2 ^ 32 * p6 + 2 ^ 64 * p7) :
    (n0 + 2 ^ 32 * (n1 + 2 ^ 32 * (n2 + 2 ^ 32 * (n3 + 2 ^ 32 * (n4 + 2 ^ 32 *
      (n5 + 2 ^ 32 * (n6 + 2 ^ 32 * (n7 + 2 ^ 32 * 0)))))))) + 2 ^ 256 * c3 =
    (o0 + 2 ^ 32 * (o1 + 2 ^ 32 * (o2 + 2 ^ 32 * (o3 + 2 ^ 32 * (o4 + 2 ^ 32 *
      (o5 + 2 ^ 32 * (o6 + 2 ^ 32 * (o7 + 2 ^ 32 * 0)))))))) +
    (p0 + 2 ^ 32 * p1 + 2 ^ 64 * p2 + 2 ^ 96 * p3 + 2 ^ 128 * p4 + 2 ^ 160 * p5 +
      2 ^ 192 * p6 + 2 ^ 224 * p7) := by
  omega

theorem mul8x8_combine_arith
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat)
    (b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 pLo pHi : Nat)
    (h1 : a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 + 2 ^ 96 * a3 +
      2 ^ 128 * a4 + 2 ^ 160 * a5 + 2 ^ 192 * a6 + 2 ^ 224 * a7 +
      2 ^ 256 * (a8 + 2 ^ 32 * a9 + 2 ^ 64 * a10 + 2 ^ 96 * a11) = pLo)
    (h2 : b4 + 2 ^ 32 * b5 + 2 ^ 64 * b6 + 2 ^ 96 * b7 +
      2 ^ 128 * b8 + 2 ^ 160 * b9 + 2 ^ 192 * b10 + 2 ^ 224 * b11 +
      2 ^ 256 * (b12 + 2 ^ 32 * b13 + 2 ^ 64 * b14 + 2 ^ 96 * b15) =
      (a4 + 2 ^ 32 * a5 + 2 ^ 64 * a6 + 2 ^ 96 * a7 +
        2 ^ 128 * a8 + 2 ^ 160 * a9 + 2 ^ 192 * a10 + 2 ^ 224 * a11) + pHi) :
    (a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 + 2 ^ 96 * a3 +
      2 ^ 128 * b4 + 2 ^ 160 * b5 + 2 ^ 192 * b6 + 2 ^ 224 * b7) +
      2 ^ 256 * (b8 + 2 ^ 32 * b9 + 2 ^ 64 * b10 + 2 ^ 96 * b11 +
        2 ^ 128 * b12 + 2 ^ 160 * b13 + 2 ^ 192 * b14 + 2 ^ 224 * b15) =
      pLo + 2 ^ 128 * pHi := by
  omega

theorem list_set4_8_11 {α : Type} (xs : List α) (v8 v9 v10 v11 : α) (hlen : xs.length = 20) :
    let ys := (((xs.set 8 v8).set 9 v9).set 10 v10).set 11 v11
    ys.length = 20 ∧
    (∀ (i : Nat) (hi : i < 8), ys[i]'(by simp [ys, hlen]; omega) = xs[i]'(by omega)) ∧
    ys[8]'(by simp [ys, hlen]) = v8 ∧ ys[9]'(by simp [ys, hlen]) = v9 ∧
    ys[10]'(by simp [ys, hlen]) = v10 ∧ ys[11]'(by simp [ys, hlen]) = v11 ∧
    (∀ (i : Nat) (hi1 : 12 ≤ i) (hi2 : i < 20),
      ys[i]'(by simp [ys, hlen]; omega) = xs[i]'(by omega)) := by
  refine ⟨by simp [hlen],
    fun i hi => by repeat (rw [List.getElem_set_ne (by omega)]),
    by rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega), List.getElem_set_self],
    by rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self],
    by rw [List.getElem_set_ne (by omega), List.getElem_set_self],
    by rw [List.getElem_set_self],
    fun i hi1 hi2 => by repeat (rw [List.getElem_set_ne (by omega)])⟩

theorem list_set3_12_14 {α : Type} (xs : List α) (v12 v13 v14 : α) (hlen : xs.length = 20) :
    let ys := ((xs.set 12 v12).set 13 v13).set 14 v14
    ys.length = 20 ∧
    (∀ (i : Nat) (hi : i < 12), ys[i]'(by simp [ys, hlen]; omega) = xs[i]'(by omega)) ∧
    ys[12]'(by simp [ys, hlen]) = v12 ∧ ys[13]'(by simp [ys, hlen]) = v13 ∧
    ys[14]'(by simp [ys, hlen]) = v14 ∧
    (∀ (i : Nat) (hi1 : 15 ≤ i) (hi2 : i < 20),
      ys[i]'(by simp [ys, hlen]; omega) = xs[i]'(by omega)) := by
  refine ⟨by simp [hlen],
    fun i hi => by repeat (rw [List.getElem_set_ne (by omega)]),
    by rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self],
    by rw [List.getElem_set_ne (by omega), List.getElem_set_self],
    by rw [List.getElem_set_self],
    fun i hi1 hi2 => by repeat (rw [List.getElem_set_ne (by omega)])⟩

theorem evalWords32_drop_take8 (xs : List (BitVec 32)) (b : Nat)
    (hxl : xs.length = 20) (hb : b + 8 ≤ 20) :
    evalWords32 ((xs.drop b).take 8) =
      (xs[b]'(by omega)).toNat + 2 ^ 32 * (xs[b + 1]'(by omega)).toNat +
      2 ^ 64 * (xs[b + 2]'(by omega)).toNat + 2 ^ 96 * (xs[b + 3]'(by omega)).toNat +
      2 ^ 128 * (xs[b + 4]'(by omega)).toNat + 2 ^ 160 * (xs[b + 5]'(by omega)).toNat +
      2 ^ 192 * (xs[b + 6]'(by omega)).toNat + 2 ^ 224 * (xs[b + 7]'(by omega)).toNat := by
  have heq : (xs.drop b).take 8 =
      [xs[b]'(by omega), xs[b + 1]'(by omega), xs[b + 2]'(by omega), xs[b + 3]'(by omega),
       xs[b + 4]'(by omega), xs[b + 5]'(by omega), xs[b + 6]'(by omega), xs[b + 7]'(by omega)] := by
    apply List.ext_getElem
    · simp [hxl]; omega
    · intro k hk _; simp only [List.getElem_take, List.getElem_drop]
      have hk8 : k < 8 := by simp [hxl] at hk; omega
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals first | rfl | omega
  rw [heq]; simp only [evalWords32, LimbGrind.evalRadix, List.map]; omega

/-- Factored head of `lmulPass_spec`: loads `x4[0..3]`, `y[0]`, runs `j = 0`, calls `j0_tail`. -/
private theorem lmulPass_head {subrBase sp x4Ptr yPtr : BitVec 32}
    {baseIdx : Nat} {x4 : Fe4} {y : Fe8} {frame : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulCompactSubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp = true) (hxAl : isAligned .W32 x4Ptr = true)
    (hyAl : isAligned .W32 yPtr = true)
    (hlen : frame.length = 20) (hbase : baseIdx = 0 ∨ baseIdx = 4)
    (hsp : d.regs.get .sp = sp) (ha0 : d.regs.get .a0 = x4Ptr)
    (ha1 : d.regs.get .a1 = sp + BitVec.ofNat 32 (4 * baseIdx))
    (ha2 : d.regs.get .a2 = yPtr)
    (hxRead : Fe4Readable d.dmem x4Ptr x4)
    (hyRead : Fe8Readable d.dmem yPtr y)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    let a1Base := sp + BitVec.ofNat 32 (4 * baseIdx)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x80 ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .a0 = 2#32 ∧
        st.ms.data.regs.get .a1 = a1Base ∧ st.ms.data.regs.get .a2 = yPtr ∧
        st.ms.data.regs.get .s0 = x4.l0 ∧ st.ms.data.regs.get .s1 = x4.l1 ∧
        st.ms.data.regs.get .gp = x4.l2 ∧ st.ms.data.regs.get .tp = x4.l3 ∧
        (∃ w0New : BitVec 32,
          (st.ms.data.dmem =⋆ wordsAt sp (frame.set baseIdx w0New) ⋆ R) ∧
          w0New.toNat + 2 ^ 32 * ((st.ms.data.regs.get .t1).toNat +
            2 ^ 32 * (st.ms.data.regs.get .t2).toNat + 2 ^ 64 * (st.ms.data.regs.get .x26).toNat +
            2 ^ 96 * (st.ms.data.regs.get .t0).toNat) =
            (frame[baseIdx]'(by omega)).toNat + x4.val * y.l0.toNat) ∧
        st.leak = tr ++
          [LeakEvent.fetch (subrBase + 0x54#32) 2, .load x4Ptr .W32,
           .fetch (subrBase + 0x56#32) 2, .load (x4Ptr + 4#32) .W32,
           .fetch (subrBase + 0x58#32) 4, .load (x4Ptr + 8#32) .W32,
           .fetch (subrBase + 0x5c#32) 4, .load (x4Ptr + 12#32) .W32,
           .fetch (subrBase + 0x60#32) 4, .load yPtr .W32,
           .fetch (subrBase + 0x64#32) 4, .fetch (subrBase + 0x68#32) 4,
           .fetch (subrBase + 0x6c#32) 4, .load a1Base .W32,
           .fetch (subrBase + 0x70#32) 4, .fetch (subrBase + 0x74#32) 4,
           .fetch (subrBase + 0x78#32) 2, .store a1Base .W32,
           .fetch (subrBase + 0x7a#32) 2,
           .fetch (subrBase + 0x7c#32) 4, .jump] ++
          lmulJ0TailLeak subrBase (subrBase + 0x80#32))
      ⟨⟨d, pcAt subrBase 0x54⟩, tr⟩ := by
  dsimp only
  have hsz := feMulCompactSubr_size
  let a1Base := sp + BitVec.ofNat 32 (4 * baseIdx)
  have ha1Al : isAligned .W32 a1Base = true := isAligned_add_mul4 hspAl baseIdx
  rcases hxRead with ⟨⟨Fx0, hx0⟩, ⟨Fx1, hx1⟩, ⟨Fx2, hx2⟩, ⟨Fx3, hx3⟩⟩
  obtain ⟨Fy0, hy0⟩ := hyRead.1
  obtain ⟨Fm0, hFm0, hFm0Set⟩ := wordsAt_split sp frame baseIdx (by omega) d.dmem R hmem
  have hLoad4 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x64 ∧ st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .a1 = a1Base ∧
        st.ms.data.regs.get .a2 = yPtr ∧ st.ms.data.regs.get .s0 = x4.l0 ∧
        st.ms.data.regs.get .s1 = x4.l1 ∧ st.ms.data.regs.get .gp = x4.l2 ∧
        st.ms.data.regs.get .tp = x4.l3 ∧ st.ms.data.regs.get .x27 = y.l0 ∧
        st.leak = tr ++
          [LeakEvent.fetch (subrBase + 0x54#32) 2, .load x4Ptr .W32,
           .fetch (subrBase + 0x56#32) 2, .load (x4Ptr + 4#32) .W32,
           .fetch (subrBase + 0x58#32) 4, .load (x4Ptr + 8#32) .W32,
           .fetch (subrBase + 0x5c#32) 4, .load (x4Ptr + 12#32) .W32,
           .fetch (subrBase + 0x60#32) 4, .load yPtr .W32])
      ⟨⟨d, pcAt subrBase 0x54⟩, tr⟩ := by
    have ha0_1 : (d.regs.set .s0 x4.l0).get .a0 = x4Ptr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha0]
    have ha0_2 : ((d.regs.set .s0 x4.l0).set .s1 x4.l1).get .a0 = x4Ptr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha0_1]
    have ha0_3 : (((d.regs.set .s0 x4.l0).set .s1 x4.l1).set .gp x4.l2).get .a0 = x4Ptr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha0_2]
    have ha2_4 : ((((d.regs.set .s0 x4.l0).set .s1 x4.l1).set .gp x4.l2).set .tp x4.l3).get .a2 =
        yPtr := by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact ha2
    refine reloc_lw_step (off := 0x54) (sz := 2) (rd := .s0) (rs1 := .a0) (imm := 0)
      (v := x4.l0) (R := Fx0) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
      (by rw [ha0]; simpa using hx0) (by rw [ha0]; simpa using hxAl) ?_
    refine reloc_lw_step (off := 0x56) (sz := 2) (rd := .s1) (rs1 := .a0) (imm := 4)
      (v := x4.l1) (R := Fx1) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
      (by rw [ha0_1]; exact hx1) (by rw [ha0_1]; exact isAligned_add_mul4 hxAl 1) ?_
    refine reloc_lw_step (off := 0x58) (sz := 4) (rd := .gp) (rs1 := .a0) (imm := 8)
      (v := x4.l2) (R := Fx2) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
      (by rw [ha0_2]; exact hx2) (by rw [ha0_2]; exact isAligned_add_mul4 hxAl 2) ?_
    refine reloc_lw_step (off := 0x5c) (sz := 4) (rd := .tp) (rs1 := .a0) (imm := 12)
      (v := x4.l3) (R := Fx3) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
      (by rw [ha0_3]; exact hx3) (by rw [ha0_3]; exact isAligned_add_mul4 hxAl 3) ?_
    refine reloc_lw_step (off := 0x60) (sz := 4) (rd := .x27) (rs1 := .a2) (imm := 0)
      (v := y.l0) (R := Fy0) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
      (by rw [ha2_4]; simpa using hy0) (by rw [ha2_4]; simpa using hyAl) ?_
    refine .done _ ⟨rfl, rfl,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hsp,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact ha1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact ha2,
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      by rw [RegFile.get_set_same _ (by decide)],
      by rw [ha0, ha0_1, ha0_2, ha0_3, ha2_4]
         have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
         simp only [hz0, BitVec.add_zero, List.append_assoc, List.cons_append, List.nil_append]
         rfl⟩
  refine eventually_trans _ _ _ _ hLoad4 ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, hsp1, ha11, ha21, hs01, hs11, hgp1, htp1, hx271, hlk1⟩
  dsimp only at hpc1 hdm1 hsp1 ha11 ha21 hs01 hs11 hgp1 htp1 hx271 hlk1
  subst hpc1 hlk1
  let opsA : List (Nat × Operation) := [(4, .MUL .a3 .s0 .x27), (4, .MULHU .ra .s0 .x27)]
  refine reloc_aluBlock_step opsA hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h6c : 0x64 + blockByteSize opsA = 0x6c := rfl
  rw [h6c]
  obtain ⟨rfA, hrfA⟩ : ∃ r, evalAluOps d1.regs opsA = r := ⟨_, rfl⟩
  have hrfAE : rfA.get .a3 = x4.l0 * y.l0 ∧ rfA.get .ra = rvMulhu x4.l0 y.l0 ∧
      rfA.get .sp = sp ∧ rfA.get .a1 = a1Base ∧ rfA.get .a2 = yPtr ∧
      rfA.get .s0 = x4.l0 ∧ rfA.get .s1 = x4.l1 ∧ rfA.get .gp = x4.l2 ∧
      rfA.get .tp = x4.l3 ∧ rfA.get .x27 = y.l0 := by
    rw [← hrfA]; dsimp only [opsA, evalAluOps, evalAluOp32]
    refine ⟨by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hs01,
      hx271],
      by rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hs01, hx271],
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hsp1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact ha11,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact ha21,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hs01,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hs11,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hgp1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact htp1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hx271⟩
  rw [hrfA]
  refine reloc_lw_step (off := 0x6c) (sz := 4) (rd := .a4) (rs1 := .a1) (imm := 0)
    (v := frame[baseIdx]'(by omega)) (R := Fm0) hal hfit (by omega)
    (decodeAt_of_hws (by decide) (by decide))
    (by rw [hrfAE.2.2.2.1, hdm1]; simpa [a1Base] using hFm0)
    (by rw [hrfAE.2.2.2.1]; simpa using ha1Al) ?_
  let opsB : List (Nat × Operation) := [(4, .ADD .a3 .a3 .a4), (4, .SLTU .a5 .a3 .a4)]
  refine reloc_aluBlock_step opsB hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h78 : 0x6c + 4 + blockByteSize opsB = 0x78 := rfl
  rw [h78]
  obtain ⟨rfB, hrfB⟩ : ∃ r, evalAluOps (rfA.set .a4 (frame[baseIdx]'(by omega))) opsB = r :=
    ⟨_, rfl⟩
  let w0New := x4.l0 * y.l0 + frame[baseIdx]'(by omega)
  let c0 := cond (w0New.ult (frame[baseIdx]'(by omega))) 1#32 0#32
  have hrfBE : rfB.get .a3 = w0New ∧ rfB.get .a5 = c0 ∧ rfB.get .ra = rvMulhu x4.l0 y.l0 ∧
      rfB.get .sp = sp ∧ rfB.get .a1 = a1Base ∧ rfB.get .a2 = yPtr ∧
      rfB.get .s0 = x4.l0 ∧ rfB.get .s1 = x4.l1 ∧ rfB.get .gp = x4.l2 ∧
      rfB.get .tp = x4.l3 ∧ rfB.get .x27 = y.l0 := by
    rw [← hrfB]; dsimp only [opsB, evalAluOps, evalAluOp32, w0New, c0]
    have ha4 : (rfA.set .a4 (frame[baseIdx]'(by omega))).get .a4 = frame[baseIdx]'(by omega) :=
      RegFile.get_set_same _ (by decide) _
    have ha3 : (rfA.set .a4 (frame[baseIdx]'(by omega))).get .a3 = x4.l0 * y.l0 := by
      rw [RegFile.get_set_of_ne _ (by decide), hrfAE.1]
    have ha3' : ((rfA.set .a4 (frame[baseIdx]'(by omega))).set .a3
        ((rfA.set .a4 (frame[baseIdx]'(by omega))).get .a3 +
          (rfA.set .a4 (frame[baseIdx]'(by omega))).get .a4)).get .a3 =
        x4.l0 * y.l0 + frame[baseIdx]'(by omega) := by
      rw [RegFile.get_set_same _ (by decide), ha3, ha4]
    refine ⟨by rw [RegFile.get_set_of_ne _ (by decide), ha3'],
      by rw [RegFile.get_set_same _ (by decide), ha3', RegFile.get_set_of_ne _ (by decide), ha4],
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrfAE.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrfAE.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrfAE.2.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrfAE.2.2.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrfAE.2.2.2.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrfAE.2.2.2.2.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrfAE.2.2.2.2.2.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrfAE.2.2.2.2.2.2.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrfAE.2.2.2.2.2.2.2.2.2⟩
  rw [hrfB]
  refine reloc_sw_step (off := 0x78) (sz := 2) (rs1 := .a1) (rs2 := .a3) (imm := 0)
    (old := frame[baseIdx]'(by omega)) (R := Fm0) hal hfit (by omega)
    (decodeAt_of_hws (by decide) (by decide))
    (by rw [hrfBE.2.2.2.2.1, hdm1]; simpa [a1Base] using hFm0)
    (by rw [hrfBE.2.2.2.2.1]; simpa using ha1Al) fun dm2 hdm2 => ?_
  have hdm2Set : dm2 =⋆ wordsAt sp (frame.set baseIdx w0New) ⋆ R := by
    apply hFm0Set; rw [hrfBE.2.2.2.2.1, hrfBE.1] at hdm2; simpa [a1Base] using hdm2
  refine reloc_aluBlock_step [(2, .ADD .ra .ra .a5)] hal hfit
    (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h7c : 0x78 + 2 + blockByteSize [(2, .ADD .ra .ra .a5)] = 0x7c := rfl
  rw [h7c]
  refine reloc_jal_step (off := 0x7c) (sz := 4) (rd := .a3) (delta := -124)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by rw [show (-124 : Int64).toInt = -124 from rfl]; decide)
    (by rw [show (-124 : Int64).toInt = -124 from rfl]; omega)
    (by rw [show (-124 : Int64).toInt = -124 from rfl]; decide) ?_
  have h0pc : (((0x7c : Nat) : Int) + (-124 : Int64).toInt).toNat = 0 := by
    rw [show (-124 : Int64).toInt = -124 from rfl]; decide
  rw [h0pc]
  have ha3Ret : ((evalAluOps rfB [(2, .ADD .ra .ra .a5)]).set .a3
      (subrBase + BitVec.ofNat 32 (0x7c + 4))).get .a3 = subrBase + 0x80#32 :=
    RegFile.get_set_same _ (by decide) _
  refine eventually_trans _ _ _ _ (lmulJ0Tail_spec hal hfit ha3Ret) ?_
  rintro ⟨⟨dT, pcT⟩, trT⟩ ⟨hpcT, hdmT, ha0T, ha1T, ha2T, hspT, hs0T, hs1T, hgpT, htpT, hvalT,
    hlkT⟩
  dsimp only at hpcT hdmT ha0T ha1T ha2T hspT hs0T hs1T hgpT htpT hvalT hlkT
  have hpcT' : pcT = pcAt subrBase 0x80 := hpcT.trans (pcAt_of_ret hal (by decide))
  have gT : ∀ r, r ≠ .a3 → r ≠ .ra →
      ((evalAluOps rfB [(2, .ADD .ra .ra .a5)]).set .a3 (subrBase + 0x80#32)).get r = rfB.get r :=
        by
    intro r h1 h2; dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h2.symm]
  have hraT : ((evalAluOps rfB [(2, .ADD .ra .ra .a5)]).set .a3 (subrBase + 0x80#32)).get .ra =
      rvMulhu x4.l0 y.l0 + c0 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
      hrfBE.2.2.1, hrfBE.2.1]
  simp only [gT .a1 (by decide) (by decide), gT .a2 (by decide) (by decide),
    gT .sp (by decide) (by decide), gT .s0 (by decide) (by decide),
    gT .s1 (by decide) (by decide), gT .gp (by decide) (by decide),
    gT .tp (by decide) (by decide), gT .x27 (by decide) (by decide), hraT,
    hrfBE.2.2.2.1, hrfBE.2.2.2.2.1, hrfBE.2.2.2.2.2.1, hrfBE.2.2.2.2.2.2.1,
    hrfBE.2.2.2.2.2.2.2.1, hrfBE.2.2.2.2.2.2.2.2.1, hrfBE.2.2.2.2.2.2.2.2.2.1,
    hrfBE.2.2.2.2.2.2.2.2.2.2] at ha1T ha2T hspT hs0T hs1T hgpT htpT hvalT
  have hm0 := u32_mul_exact x4.l0 y.l0
  have hhi0 := u32_mul_hi_le x4.l0 y.l0
  obtain ⟨hadd0, hc0⟩ := u32_add_cond_spec (x4.l0 * y.l0) (frame[baseIdx]'(by omega))
  have hraVal : (rvMulhu x4.l0 y.l0 + c0).toNat = (rvMulhu x4.l0 y.l0).toNat + c0.toNat := by
    dsimp only [c0, w0New]; rw [BitVec.toNat_add]; omega
  have hx4 : x4.val * y.l0.toNat =
      x4.l0.toNat * y.l0.toNat + 2 ^ 32 * (x4.l1.toNat * y.l0.toNat) +
      2 ^ 64 * (x4.l2.toNat * y.l0.toNat) + 2 ^ 96 * (x4.l3.toNat * y.l0.toNat) := by
    simp only [Fe4.val, Nat.add_mul, Nat.mul_assoc]
  refine .done _ ⟨hpcT', hspT, ha0T, ha1T, ha2T, hs0T, hs1T, hgpT, htpT,
    ⟨w0New, hdmT ▸ hdm2Set, by dsimp only [w0New, c0] at hraVal hvalT ⊢; omega⟩, ?_⟩
  rw [hlkT, pcAt_and_not1 hal (by decide), hrfAE.2.2.2.1, hrfBE.2.2.2.2.1]
  have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  simp only [opsA, opsB, aluBlockLeak, hz0, BitVec.add_zero, List.append_assoc,
    List.cons_append, List.nil_append, a1Base]

/-- Helper: one 8-word window update on `frame` starting at `baseIdx` (`baseIdx + 8 ≤ 20`). -/
theorem lmulPass_spec {subrBase sp x4Ptr yPtr : BitVec 32}
    {baseIdx : Nat} {x4 : Fe4} {y : Fe8} {frame : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulCompactSubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp = true) (hxAl : isAligned .W32 x4Ptr = true)
    (hyAl : isAligned .W32 yPtr = true)
    (hlen : frame.length = 20) (hbase : baseIdx = 0 ∨ baseIdx = 4)
    (hsp : d.regs.get .sp = sp) (ha0 : d.regs.get .a0 = x4Ptr)
    (ha1 : d.regs.get .a1 = sp + BitVec.ofNat 32 (4 * baseIdx))
    (ha2 : d.regs.get .a2 = yPtr)
    (hxRead : Fe4Readable d.dmem x4Ptr x4)
    (hyRead : Fe8Readable d.dmem yPtr y)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R)
    -- `x4` and `y` lie outside the modified stack frame `wordsAt sp frame`:
    (hxyDisj : ∀ frame' : List (BitVec 32), frame'.length = 20 →
      ∀ dm', (dm' =⋆ wordsAt sp frame' ⋆ R) → Fe8Readable dm' yPtr y) :
    let a1Base := sp + BitVec.ofNat 32 (4 * baseIdx)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x240 ∧
        st.ms.data.regs.get .sp = sp ∧
        st.ms.data.regs.get .a1 = a1Base + 16#32 ∧
        st.ms.data.regs.get .a2 = yPtr + 16#32 ∧
        (∃ (frame' : List (BitVec 32)) (hlen' : frame'.length = 20),
          (∀ (i : Nat) (hi : i < baseIdx), frame'[i]'(by omega) = frame[i]'(by omega)) ∧
          (∀ (i : Nat) (_ : baseIdx + 8 ≤ i) (_ : i < 20),
            frame'[i]'(by omega) = frame[i]'(by omega)) ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          evalWords32 ((frame'.drop baseIdx).take 8) +
            2 ^ 256 * ((st.ms.data.regs.get .t0).toNat +
              2 ^ 32 * (st.ms.data.regs.get .t1).toNat +
              2 ^ 64 * (st.ms.data.regs.get .t2).toNat +
              2 ^ 96 * (st.ms.data.regs.get .x26).toNat) =
            evalWords32 ((frame.drop baseIdx).take 8) + x4.val * y.val) ∧
        st.leak = tr ++ lmulPassLeak subrBase x4Ptr a1Base yPtr)
      ⟨⟨d, pcAt subrBase 0x54⟩, tr⟩ := by
  dsimp only
  have hsz := feMulCompactSubr_size
  let a1Base := sp + BitVec.ofNat 32 (4 * baseIdx)
  have ha1Al : isAligned .W32 a1Base = true := isAligned_add_mul4 hspAl baseIdx
  have ha1Al16 : isAligned .W32 (a1Base + 16#32) = true := isAligned_add_mul4 ha1Al 4
  have hyAl16 : isAligned .W32 (yPtr + 16#32) = true := isAligned_add_mul4 hyAl 4
  -- Step A: delegate to `lmulPass_head`
  have hHead := lmulPass_head (tr := tr) hal hfit hspAl hxAl hyAl hlen hbase hsp ha0 ha1 ha2
    hxRead hyRead hmem
  -- Step B: run iter 1 (j=1,2,3,4) and iter 2 (j=5,6,7) via lP2Step_spec!
  refine eventually_trans _ _ _ _ hHead ?_
  rintro ⟨⟨d0, pc0⟩, tr0⟩ ⟨hpc0, hsp0, ha00, ha10, ha20, hs00, hs10, hgp0, htp0, ⟨w0N, hdm0, hv0⟩,
    hlk0⟩
  dsimp only at hpc0 hsp0 ha00 ha10 ha20 hs00 hs10 hgp0 htp0 hdm0 hv0 hlk0
  subst hpc0 hlk0
  let f0 := frame.set baseIdx w0N
  have hf0Len : f0.length = 20 := by simp [f0, hlen]
  have haddrI : ∀ k : Nat, sp + BitVec.ofNat 32 (4 * (baseIdx + k)) =
      a1Base + BitVec.ofNat 32 (4 * k) := fun k => by
    dsimp only [a1Base]; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have haddrI16 : ∀ k : Nat, sp + BitVec.ofNat 32 (4 * (baseIdx + 4 + k)) =
      (a1Base + 16#32) + BitVec.ofNat 32 (4 * k) := fun k => by
    dsimp only [a1Base]; rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- Helper: run 3 steps (j+1, j+2, j+3) starting at offset 0x80 for block b0 ∈ {0, 4}
  have hRun3 : ∀ (b0 : Nat) (hb0 : b0 = 0 ∨ b0 = 4) (yA yB yC : BitVec 32)
      (fr : List (BitVec 32)) (hfrLen : fr.length = 20)
      (dx : MachineData 32) (trx : LeakTrace 32),
      dx.regs.get .sp = sp →
      dx.regs.get .a1 = a1Base + BitVec.ofNat 32 (4 * b0) →
      dx.regs.get .a2 = yPtr + BitVec.ofNat 32 (4 * b0) →
      dx.regs.get .s0 = x4.l0 → dx.regs.get .s1 = x4.l1 →
      dx.regs.get .gp = x4.l2 → dx.regs.get .tp = x4.l3 →
      (dx.dmem =⋆ wordsAt sp fr ⋆ R) →
      (∀ fr' : List (BitVec 32), fr'.length = 20 → ∀ dm', (dm' =⋆ wordsAt sp fr' ⋆ R) →
        (∃ F, dm' =⋆ Eq ((UInt32.ofBitVec yA).At (yPtr + BitVec.ofNat 32 (4 * b0) + 4#32)) ⋆ F) ∧
        (∃ F, dm' =⋆ Eq ((UInt32.ofBitVec yB).At (yPtr + BitVec.ofNat 32 (4 * b0) + 8#32)) ⋆ F) ∧
        (∃ F, dm' =⋆ Eq ((UInt32.ofBitVec yC).At (yPtr + BitVec.ofNat 32 (4 * b0) + 12#32)) ⋆ F)) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulCompactSubr subrBase)
        (fun st =>
          st.ms.pc = pcAt subrBase 0x1c4 ∧
          st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .a0 = dx.regs.get .a0 ∧
          st.ms.data.regs.get .a1 = a1Base + BitVec.ofNat 32 (4 * b0) ∧
          st.ms.data.regs.get .a2 = yPtr + BitVec.ofNat 32 (4 * b0) ∧
          st.ms.data.regs.get .s0 = x4.l0 ∧ st.ms.data.regs.get .s1 = x4.l1 ∧
          st.ms.data.regs.get .gp = x4.l2 ∧ st.ms.data.regs.get .tp = x4.l3 ∧
          (∃ wA wB wC : BitVec 32,
            let fr' :=
              ((fr.set (baseIdx + b0 + 1) wA).set (baseIdx + b0 + 2) wB).set (baseIdx + b0 + 3) wC
            (st.ms.data.dmem =⋆ wordsAt sp fr' ⋆ R) ∧
            wA.toNat + 2 ^ 32 * wB.toNat + 2 ^ 64 * wC.toNat +
              2 ^ 96 * ((st.ms.data.regs.get .t0).toNat + 2 ^ 32 * (st.ms.data.regs.get .t1).toNat +
                2 ^ 64 * (st.ms.data.regs.get .t2).toNat +
                  2 ^ 96 * (st.ms.data.regs.get .x26).toNat) =
              (fr[baseIdx + b0 + 1]'(by omega)).toNat +
              2 ^ 32 * (fr[baseIdx + b0 + 2]'(by omega)).toNat +
              2 ^ 64 * (fr[baseIdx + b0 + 3]'(by omega)).toNat +
              ((dx.regs.get .t1).toNat + 2 ^ 32 * (dx.regs.get .t2).toNat +
                2 ^ 64 * (dx.regs.get .x26).toNat + 2 ^ 96 * (dx.regs.get .t0).toNat) +
              x4.val * yA.toNat + 2 ^ 32 * (x4.val * yB.toNat) + 2 ^ 64 * (x4.val * yC.toNat)) ∧
          st.leak = trx ++
            lP2StepLeak subrBase (yPtr + BitVec.ofNat 32 (4 * b0)) (a1Base +
              BitVec.ofNat 32 (4 * b0)) 0x80 4 4 .t1 .t2 .x26 .t0 ++
            lP2StepLeak subrBase (yPtr + BitVec.ofNat 32 (4 * b0)) (a1Base +
              BitVec.ofNat 32 (4 * b0)) 0xec 8 8 .t2 .x26 .t0 .t1 ++
            lP2StepLeak subrBase (yPtr + BitVec.ofNat 32 (4 * b0)) (a1Base +
              BitVec.ofNat 32 (4 * b0)) 0x158 12 12 .x26 .t0 .t1 .t2)
        ⟨⟨dx, pcAt subrBase 0x80⟩, trx⟩ := by
    intro b0 hb0 yA yB yC fr hfrLen dx trx hspX ha1X ha2X hs0X hs1X hgpX htpX hdmX hyABC
    have ha1XAl : isAligned .W32 (a1Base + BitVec.ofNat 32 (4 * b0)) = true :=
      isAligned_add_mul4 ha1Al b0
    have ha2XAl : isAligned .W32 (yPtr + BitVec.ofNat 32 (4 * b0)) = true :=
      isAligned_add_mul4 hyAl b0
    have haddK : ∀ k : Nat, sp + BitVec.ofNat 32 (4 * (baseIdx + b0 + k)) =
        (a1Base + BitVec.ofNat 32 (4 * b0)) + BitVec.ofNat 32 (4 * k) := fun k => by
      dsimp only [a1Base]; rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine eventually_trans _ _ _ _
      (lP2Step_spec (idx := baseIdx + b0 + 1) (bOff := 4) (spOff := 4) hal hfit ha1XAl ha2XAl
        (by decide) (by decide) (by omega) (haddK 1) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) checkLP2Step_j1
        hspX ha1X ha2X hs0X hs1X hgpX htpX (hyABC fr hfrLen dx.dmem hdmX).1 hdmX) ?_
    rintro ⟨⟨dA, pcA⟩, trA⟩ ⟨hpcA, hspA, ha0A, ha1A, ha2A, hs0A, hs1A, hgpA, htpA, ⟨wA, hdmA, hvA⟩,
      hlkA⟩
    dsimp only at hpcA hspA ha0A ha1A ha2A hs0A hs1A hgpA htpA hdmA hvA hlkA
    subst hpcA hlkA
    have hlenA : (fr.set (baseIdx + b0 + 1) wA).length = 20 := by simp [hfrLen]
    refine eventually_trans _ _ _ _
      (lP2Step_spec (idx := baseIdx + b0 + 2) (bOff := 8) (spOff := 8) hal hfit ha1XAl ha2XAl
        (by decide) (by decide) (by omega) (haddK 2) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
        checkLP2Step_j2 hspA ha1A ha2A hs0A hs1A hgpA htpA (hyABC _ hlenA dA.dmem hdmA).2.1 hdmA) ?_
    rintro ⟨⟨dB, pcB⟩, trB⟩ ⟨hpcB, hspB, ha0B, ha1B, ha2B, hs0B, hs1B, hgpB, htpB, ⟨wB, hdmB, hvB⟩,
      hlkB⟩
    dsimp only at hpcB hspB ha0B ha1B ha2B hs0B hs1B hgpB htpB hdmB hvB hlkB
    subst hpcB hlkB
    have hlenB : ((fr.set (baseIdx + b0 + 1) wA).set (baseIdx + b0 + 2) wB).length = 20 := by
      simp [hfrLen]
    refine eventually_trans _ _ _ _
      (lP2Step_spec (idx := baseIdx + b0 + 3) (bOff := 12) (spOff := 12) hal hfit ha1XAl ha2XAl
        (by decide) (by decide) (by omega) (haddK 3)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) checkLP2Step_j3
        hspB ha1B ha2B hs0B hs1B hgpB htpB (hyABC _ hlenB dB.dmem hdmB).2.2 hdmB) ?_
    rintro ⟨⟨dC, pcC⟩, trC⟩ ⟨hpcC, hspC, ha0C, ha1C, ha2C, hs0C, hs1C, hgpC, htpC, ⟨wC, hdmC, hvC⟩,
      hlkC⟩
    dsimp only at hpcC hspC ha0C ha1C ha2C hs0C hs1C hgpC htpC hdmC hvC hlkC
    have hgB : (fr.set (baseIdx + b0 + 1) wA)[baseIdx + b0 + 2]'(by omega) =
        fr[baseIdx + b0 + 2]'(by omega) := List.getElem_set_ne (by omega) _
    have hgC : ((fr.set (baseIdx + b0 + 1) wA).set (baseIdx + b0 + 2) wB)[baseIdx + b0 +
      3]'(by omega) =
        fr[baseIdx + b0 + 3]'(by omega) := by
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    rw [hgB] at hvB; rw [hgC] at hvC
    refine .done _ ⟨hpcC, hspC, ha0C.trans (ha0B.trans ha0A), ha1C, ha2C, hs0C, hs1C, hgpC, htpC,
      ⟨wA, wB, wC, hdmC, by dsimp only; omega⟩, by rw [hlkC]⟩
  -- Iter 1: b0 = 0 (j = 1, 2, 3)
  have hy123 : ∀ fr' : List (BitVec 32), fr'.length = 20 → ∀ dm', (dm' =⋆ wordsAt sp fr' ⋆ R) →
      (∃ F, dm' =⋆ Eq ((UInt32.ofBitVec y.l1).At (yPtr + BitVec.ofNat 32 (4 * 0) + 4#32)) ⋆ F) ∧
      (∃ F, dm' =⋆ Eq ((UInt32.ofBitVec y.l2).At (yPtr + BitVec.ofNat 32 (4 * 0) + 8#32)) ⋆ F) ∧
      (∃ F, dm' =⋆ Eq ((UInt32.ofBitVec y.l3).At (yPtr + BitVec.ofNat 32 (4 * 0) + 12#32)) ⋆ F) :=
        by
    intro fr' hlen' dm' hdm'
    have hyR := hxyDisj fr' hlen' dm' hdm'
    simpa [BitVec.add_zero] using ⟨hyR.2.1, hyR.2.2.1, hyR.2.2.2.1⟩
  refine eventually_trans _ _ _ _
    (hRun3 0 (Or.inl rfl) y.l1 y.l2 y.l3 f0 hf0Len d0 _ hsp0
      (by simpa using ha10) (by simpa using ha20) hs00 hs10 hgp0 htp0 hdm0 hy123) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hsp1, ha01, ha11, ha21, hs01, hs11, hgp1, htp1, ⟨w1N, w2N, w3N,
    hdm1, hv1⟩, hlk1⟩
  dsimp only at hpc1 hsp1 ha01 ha11 ha21 hs01 hs11 hgp1 htp1 hdm1 hv1 hlk1
  subst hpc1 hlk1
  simp only [Nat.mul_zero, BitVec.add_zero] at ha11 ha21
  -- addi a0, a0, -1 (2 -> 1); beqz a0, +120 (not taken!)
  refine reloc_aluBlock_step [(4, .ADDI .a0 .a0 (.int64 (-1)))] hal hfit
    (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h1c8 : 0x1c4 + blockByteSize [(4, .ADDI .a0 .a0 (.int64 (-1)))] = 0x1c8 := rfl
  rw [h1c8]
  obtain ⟨rf1d, hrf1d⟩ : ∃ r, evalAluOps d1.regs [(4, .ADDI .a0 .a0 (.int64 (-1)))] = r := ⟨_, rfl⟩
  have hrf1dE : rf1d.get .a0 = 1#32 ∧ ∀ r, r ≠ .a0 → rf1d.get r = d1.regs.get r := by
    rw [← hrf1d]; dsimp only [evalAluOps, evalAluOp32]
    refine ⟨by rw [RegFile.get_set_same _ (by decide), ha01, ha00]; decide,
      fun r hr => RegFile.get_set_of_ne _ hr.symm _⟩
  rw [hrf1d]
  refine reloc_beq_step (off := 0x1c8) (sz := 4) (rs1 := .a0) (rs2 := .x0) (delta := 120)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (fun _ => by rw [show (120 : Int64).toInt =
      120 from rfl]; decide) (fun _ => by rw [show (120 : Int64).toInt = 120 from rfl]; omega)
    (fun _ => by rw [show (120 : Int64).toInt = 120 from rfl]; decide) ?_
  have hne0 : (rf1d.get .a0 == rf1d.get .x0) = false := by
    rw [hrf1dE.1, show rf1d.get .x0 = 0#32 from rfl]; decide
  rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- j = 4 step
  let f3 := ((f0.set (baseIdx + 0 + 1) w1N).set (baseIdx + 0 + 2) w2N).set (baseIdx + 0 + 3) w3N
  have hf3Len : f3.length = 20 := by simp [f3, hf0Len]
  have hy4 : ∃ Fb, d1.dmem =⋆ Eq ((UInt32.ofBitVec y.l4).At (yPtr + BitVec.ofNat 32 16)) ⋆ Fb :=
    (hxyDisj f3 hf3Len d1.dmem hdm1).2.2.2.2.1
  refine eventually_trans _ _ _ _
    (lP2Step_spec (idx := baseIdx + 4) (bOff := 16) (spOff := 16) hal hfit ha1Al hyAl
      (by decide) (by decide) (by rw [hf3Len]; omega) (haddrI 4)
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) checkLP2Step_j4
      ((hrf1dE.2 .sp (by decide)).trans hsp1) ((hrf1dE.2 .a1 (by decide)).trans ha11)
      ((hrf1dE.2 .a2 (by decide)).trans ha21) ((hrf1dE.2 .s0 (by decide)).trans hs01)
      ((hrf1dE.2 .s1 (by decide)).trans hs11) ((hrf1dE.2 .gp (by decide)).trans hgp1)
      ((hrf1dE.2 .tp (by decide)).trans htp1) hy4 hdm1) ?_
  rintro ⟨⟨d4, pc4⟩, tr4⟩ ⟨hpc4, hsp4, ha04, ha14, ha24, hs04, hs14, hgp4, htp4, ⟨w4N, hdm4, hv4⟩,
    hlk4⟩
  dsimp only at hpc4 hsp4 ha04 ha14 ha24 hs04 hs14 hgp4 htp4 hdm4 hv4 hlk4
  subst hpc4 hlk4
  -- addi a2, a2, 16; addi a1, a1, 16; j .Llmul_4b (0x80)
  let advOps : List (Nat × Operation) :=
    [(2, .ADDI .a2 .a2 (.int64 16)), (2, .ADDI .a1 .a1 (.int64 16))]
  refine reloc_aluBlock_step advOps hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h23c : 0x238 + blockByteSize advOps = 0x23c := rfl
  rw [h23c]
  obtain ⟨rfAdv, hrfAdv⟩ : ∃ r, evalAluOps d4.regs advOps = r := ⟨_, rfl⟩
  have hrfAdvE : rfAdv.get .a2 = yPtr + 16#32 ∧ rfAdv.get .a1 = a1Base + 16#32 ∧
      ∀ r, r ≠ .a1 → r ≠ .a2 → rfAdv.get r = d4.regs.get r := by
    rw [← hrfAdv]; dsimp only [advOps, evalAluOps, evalAluOp32]
    refine ⟨by
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), ha24]
        rfl,
      by rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), ha14]; rfl,
      fun r h1 h2 => by rw [RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h2.symm]⟩
  rw [hrfAdv]
  refine reloc_jal_step (off := 0x23c) (sz := 4) (rd := .x0) (delta := -444)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by rw [show (-444 : Int64).toInt = -444 from rfl]; decide)
    (by rw [show (-444 : Int64).toInt = -444 from rfl]; omega)
    (by rw [show (-444 : Int64).toInt = -444 from rfl]; decide) ?_
  have hx0_adv : rfAdv.set .x0 (subrBase + BitVec.ofNat 32 (0x23c + 4)) = rfAdv := by
    simp [RegFile.set]
  rw [hx0_adv]
  -- Iter 2: b0 = 4 (j = 5, 6, 7)
  let f4 := f3.set (baseIdx + 4) w4N
  have hf4Len : f4.length = 20 := by simp [f4, hf3Len]
  have hy567 : ∀ fr' : List (BitVec 32), fr'.length = 20 → ∀ dm', (dm' =⋆ wordsAt sp fr' ⋆ R) →
      (∃ F, dm' =⋆ Eq ((UInt32.ofBitVec y.l5).At (yPtr + BitVec.ofNat 32 (4 * 4) + 4#32)) ⋆ F) ∧
      (∃ F, dm' =⋆ Eq ((UInt32.ofBitVec y.l6).At (yPtr + BitVec.ofNat 32 (4 * 4) + 8#32)) ⋆ F) ∧
      (∃ F, dm' =⋆ Eq ((UInt32.ofBitVec y.l7).At (yPtr + BitVec.ofNat 32 (4 * 4) + 12#32)) ⋆ F) :=
        by
    intro fr' hlen' dm' hdm'
    have hyR := hxyDisj fr' hlen' dm' hdm'
    refine ⟨by simpa [BitVec.add_assoc] using hyR.2.2.2.2.2.1,
      by simpa [BitVec.add_assoc] using hyR.2.2.2.2.2.2.1,
      by simpa [BitVec.add_assoc] using hyR.2.2.2.2.2.2.2⟩
  refine eventually_trans _ _ _ _
    (hRun3 4 (Or.inr rfl) y.l5 y.l6 y.l7 f4 hf4Len { regs := rfAdv, dmem := d4.dmem, csrs :=
      d4.csrs }
      _ ((hrfAdvE.2.2 .sp (by decide) (by decide)).trans hsp4) hrfAdvE.2.1 hrfAdvE.1
      ((hrfAdvE.2.2 .s0 (by decide) (by decide)).trans hs04)
      ((hrfAdvE.2.2 .s1 (by decide) (by decide)).trans hs14)
      ((hrfAdvE.2.2 .gp (by decide) (by decide)).trans hgp4)
      ((hrfAdvE.2.2 .tp (by decide) (by decide)).trans htp4) hdm4 hy567) ?_
  rintro ⟨⟨d2, pc2⟩, tr2⟩ ⟨hpc2, hsp2, ha02, ha12, ha22, hs02, hs12, hgp2, htp2, ⟨w5N, w6N, w7N,
    hdm2, hv2⟩, hlk2⟩
  dsimp only at hpc2 hsp2 ha02 ha12 ha22 hs02 hs12 hgp2 htp2 hdm2 hv2 hlk2
  subst hpc2 hlk2
  -- addi a0, a0, -1 (1 -> 0); beqz a0, +120 (TAKEN -> 0x240!)
  refine reloc_aluBlock_step [(4, .ADDI .a0 .a0 (.int64 (-1)))] hal hfit
    (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  rw [h1c8]
  obtain ⟨rf2d, hrf2d⟩ : ∃ r, evalAluOps d2.regs [(4, .ADDI .a0 .a0 (.int64 (-1)))] = r := ⟨_, rfl⟩
  have hrf2dE : rf2d.get .a0 = 0#32 ∧ ∀ r, r ≠ .a0 → rf2d.get r = d2.regs.get r := by
    rw [← hrf2d]; dsimp only [evalAluOps, evalAluOp32]
    refine ⟨by rw [RegFile.get_set_same _ (by decide), ha02,
        (hrfAdvE.2.2 .a0 (by decide) (by decide)), ha04, hrf1dE.1]; decide,
      fun r hr => RegFile.get_set_of_ne _ hr.symm _⟩
  rw [hrf2d]
  refine reloc_beq_step (off := 0x1c8) (sz := 4) (rs1 := .a0) (rs2 := .x0) (delta := 120)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (fun _ => by rw [show (120 : Int64).toInt =
      120 from rfl]; decide) (fun _ => by rw [show (120 : Int64).toInt = 120 from rfl]; omega)
    (fun _ => by rw [show (120 : Int64).toInt = 120 from rfl]; decide) ?_
  have heq0 : (rf2d.get .a0 == rf2d.get .x0) = true := by
    rw [hrf2dE.1, show rf2d.get .x0 = 0#32 from rfl]; decide
  rw [heq0]; simp only [↓reduceIte]
  let fF := ((f4.set (baseIdx + 4 + 1) w5N).set (baseIdx + 4 + 2) w6N).set (baseIdx + 4 + 3) w7N
  have hfFLen : fF.length = 20 := by simp [fF, hf4Len]
  -- Combine hv0, hv1, hv4, hv2 into full 8-limb pass sum!
  have hPresLo : ∀ (i : Nat) (hi : i < baseIdx), fF[i]'(by omega) = frame[i]'(by omega) :=
    fun i hi => by
    simp only [fF, f4, f3, f0]; repeat (rw [List.getElem_set_ne (by omega)])
  have hPresHi : ∀ (i : Nat) (hi1 : baseIdx + 8 ≤ i) (hi2 : i < 20),
      fF[i]'(by omega) = frame[i]'(by omega) :=
    fun i hi1 hi2 => by
      simp only [fF, f4, f3, f0]; repeat (rw [List.getElem_set_ne (by omega)])
  have hDrop8 : ∀ (xs : List (BitVec 32)) (hxl : xs.length = 20),
      (xs.drop baseIdx).take 8 =
        [xs[baseIdx]'(by omega), xs[baseIdx + 1]'(by omega), xs[baseIdx + 2]'(by omega),
         xs[baseIdx + 3]'(by omega), xs[baseIdx + 4]'(by omega), xs[baseIdx + 5]'(by omega),
         xs[baseIdx + 6]'(by omega), xs[baseIdx + 7]'(by omega)] := by
    intro xs hxl
    apply List.ext_getElem
    · simp [hxl]; omega
    · intro k hk1 _
      have hk8 : k < 8 := by simp [hxl] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop]
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals first | rfl | omega
  have hfF_el :
      fF[baseIdx]'(by omega) = w0N ∧ fF[baseIdx + 1]'(by omega) = w1N ∧
      fF[baseIdx + 2]'(by omega) = w2N ∧ fF[baseIdx + 3]'(by omega) = w3N ∧
      fF[baseIdx + 4]'(by omega) = w4N ∧ fF[baseIdx + 5]'(by omega) = w5N ∧
      fF[baseIdx + 6]'(by omega) = w6N ∧ fF[baseIdx + 7]'(by omega) = w7N := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [fF, f4, f3, f0]
      repeat first | (rw [List.getElem_set_self]) | (rw [List.getElem_set_ne (by omega)])
  have hOld_el :
      f0[baseIdx + 0 + 1]'(by omega) = frame[baseIdx + 1]'(by omega) ∧
      f0[baseIdx + 0 + 2]'(by omega) = frame[baseIdx + 2]'(by omega) ∧
      f0[baseIdx + 0 + 3]'(by omega) = frame[baseIdx + 3]'(by omega) ∧
      f3[baseIdx + 4]'(by omega) = frame[baseIdx + 4]'(by omega) ∧
      f4[baseIdx + 4 + 1]'(by omega) = frame[baseIdx + 5]'(by omega) ∧
      f4[baseIdx + 4 + 2]'(by omega) = frame[baseIdx + 6]'(by omega) ∧
      f4[baseIdx + 4 + 3]'(by omega) = frame[baseIdx + 7]'(by omega) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [f4, f3, f0]
      repeat (rw [List.getElem_set_ne (by omega)])
  rw [hOld_el.1, hOld_el.2.1, hOld_el.2.2.1] at hv1
  rw [hOld_el.2.2.2.1] at hv4
  rw [hOld_el.2.2.2.2.1, hOld_el.2.2.2.2.2.1, hOld_el.2.2.2.2.2.2] at hv2
  simp only [hrf1dE.2 .t0 (by decide), hrf1dE.2 .t1 (by decide), hrf1dE.2 .t2 (by decide),
    hrf1dE.2 .x26 (by decide)] at hv4
  simp only [hrfAdvE.2.2 .t0 (by decide) (by decide), hrfAdvE.2.2 .t1 (by decide) (by decide),
    hrfAdvE.2.2 .t2 (by decide) (by decide), hrfAdvE.2.2 .x26 (by decide) (by decide)] at hv2
  have hSum : evalWords32 ((fF.drop baseIdx).take 8) +
      2 ^ 256 * ((rf2d.get .t0).toNat + 2 ^ 32 * (rf2d.get .t1).toNat +
        2 ^ 64 * (rf2d.get .t2).toNat + 2 ^ 96 * (rf2d.get .x26).toNat) =
      evalWords32 ((frame.drop baseIdx).take 8) + x4.val * y.val := by
    rw [hDrop8 fF hfFLen, hDrop8 frame hlen, hfF_el.1, hfF_el.2.1, hfF_el.2.2.1, hfF_el.2.2.2.1,
      hfF_el.2.2.2.2.1, hfF_el.2.2.2.2.2.1, hfF_el.2.2.2.2.2.2.1, hfF_el.2.2.2.2.2.2.2,
      hrf2dE.2 .t0 (by decide), hrf2dE.2 .t1 (by decide), hrf2dE.2 .t2 (by decide),
      hrf2dE.2 .x26 (by decide)]
    have hyExp : x4.val * y.val =
        x4.val * y.l0.toNat + 2 ^ 32 * (x4.val * y.l1.toNat) + 2 ^ 64 * (x4.val * y.l2.toNat) +
        2 ^ 96 * (x4.val * y.l3.toNat) + 2 ^ 128 * (x4.val * y.l4.toNat) +
        2 ^ 160 * (x4.val * y.l5.toNat) + 2 ^ 192 * (x4.val * y.l6.toNat) +
        2 ^ 224 * (x4.val * y.l7.toNat) := by
      simp only [Fe8.val, Nat.mul_add, Nat.mul_left_comm]
    rw [hyExp]; simp only [evalWords32, LimbGrind.evalRadix, List.map]
    exact mul4x8_combine_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv0 hv1 hv4
      hv2
  refine .done _ ⟨rfl, (hrf2dE.2 .sp (by decide)).trans hsp2,
    (hrf2dE.2 .a1 (by decide)).trans ha12, (hrf2dE.2 .a2 (by decide)).trans ha22,
    ⟨fF, hfFLen, hPresLo, hPresHi, hdm2, hSum⟩, ?_⟩
  simp only [lmulPassLeak, advOps, aluBlockLeak, Nat.mul_zero, BitVec.add_zero,
    List.append_assoc, List.cons_append, List.nil_append]; rfl


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
