/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.FeSqrKernel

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

/-! ## 1. Subimage Slice & Certificates (`c1@0x2e0`, `c2@0x22c`) -/

/-- Exact 620-byte `FE_MUL_COMPACT` halfwords (`.Llmul_j0_tail` + `fe_mul`), identical in C1 & C2.
-/
noncomputable def feMulCompactHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c1 0x2e0 0x54c

/-- Standalone 620-byte `FE_MUL_COMPACT` machine-code image (`fe_mul` entry at `+0x38`). -/
noncomputable def feMulCompactSubr : ByteArray :=
  bioHalfwordsToBytes feMulCompactHws

theorem feMulCompactSubr_size : feMulCompactSubr.size = 620 := by
  rw [feMulCompactSubr, size_bioHalfwordsToBytes]; decide

theorem feMulCompact_subimage_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) feMulCompactSubr 0#32 0x2e0#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

theorem feMulCompact_subimage_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) feMulCompactSubr 0#32 0x22c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 2. Pure `u32` Windowed Multiply-Accumulate Arithmetic -/

/-- 4-limb word slice representing either `x.lo` (`x[0..3]`) or `x.hi` (`x[4..7]`). -/
structure Fe4 where
  l0 : BitVec 32
  l1 : BitVec 32
  l2 : BitVec 32
  l3 : BitVec 32
  deriving DecidableEq, Repr

def Fe4.val (x : Fe4) : Nat :=
  x.l0.toNat + 2 ^ 32 * x.l1.toNat + 2 ^ 64 * x.l2.toNat + 2 ^ 96 * x.l3.toNat

def fe8Lo4 (x : Fe8) : Fe4 := ⟨x.l0, x.l1, x.l2, x.l3⟩
def fe8Hi4 (x : Fe8) : Fe4 := ⟨x.l4, x.l5, x.l6, x.l7⟩

theorem fe8_val_split4 (x : Fe8) : x.val = (fe8Lo4 x).val + 2 ^ 128 * (fe8Hi4 x).val := by
  simp only [Fe8.val, fe8Lo4, fe8Hi4, Fe4.val]; omega

/-- Single `L_WMAC_PP` exact carry identity:
`w_dst' + 2^32 * c_out' = ai * b + w_dst + c_in`. -/
theorem wmac_pp_arith (ai b wdst cin : BitVec 32) :
    let lo := ai * b
    let hi := rvMulhu ai b
    let s1 := lo + cin
    let w' := wdst + s1
    let c1 := cond (s1.ult cin) 1#32 0#32
    let c2 := cond (w'.ult s1) 1#32 0#32
    let cout := hi + c1 + c2
    w'.toNat + 2 ^ 32 * cout.toNat = ai.toNat * b.toNat + wdst.toNat + cin.toNat := by
  dsimp only
  have hm := u32_mul_exact ai b
  have hle := u32_mul_le ai b
  have hhi := u32_mul_hi_le ai b
  obtain ⟨h1, hc1⟩ := u32_add_cond_spec (ai * b) cin
  obtain ⟨h2, hc2⟩ := u32_add_cond_spec wdst (ai * b + cin)
  have hadd1 : (rvMulhu ai b + cond ((ai * b + cin).ult cin) 1#32 0#32).toNat =
      (rvMulhu ai b).toNat + (cond ((ai * b + cin).ult cin) 1#32 0#32).toNat := by
    rw [BitVec.toNat_add]; omega
  have hadd2 : (rvMulhu ai b + cond ((ai * b + cin).ult cin) 1#32 0#32 +
      cond ((wdst + (ai * b + cin)).ult (ai * b + cin)) 1#32 0#32).toNat =
      (rvMulhu ai b).toNat + (cond ((ai * b + cin).ult cin) 1#32 0#32).toNat +
      (cond ((wdst + (ai * b + cin)).ult (ai * b + cin)) 1#32 0#32).toNat := by
    rw [BitVec.toNat_add, hadd1]; omega
  omega

/-- Head of `L_P2_STEP`: `s0 * b + memOld + w0 = memNew + 2^32 * ra'`. -/
theorem p2_head_arith (s0 b memOld w0 : BitVec 32) :
    let lo := s0 * b
    let hi := rvMulhu s0 b
    let s1 := lo + memOld
    let c1 := cond (s1.ult memOld) 1#32 0#32
    let s2 := s1 + w0
    let c2 := cond (s2.ult w0) 1#32 0#32
    let ra' := hi + c1 + c2
    s2.toNat + 2 ^ 32 * ra'.toNat = s0.toNat * b.toNat + memOld.toNat + w0.toNat := by
  dsimp only
  have hm := u32_mul_exact s0 b
  have hle := u32_mul_le s0 b
  have hhi := u32_mul_hi_le s0 b
  obtain ⟨h1, hc1⟩ := u32_add_cond_spec (s0 * b) memOld
  obtain ⟨h2, hc2⟩ := u32_add_cond_spec (s0 * b + memOld) w0
  have hadd1 : (rvMulhu s0 b + cond ((s0 * b + memOld).ult memOld) 1#32 0#32).toNat =
      (rvMulhu s0 b).toNat + (cond ((s0 * b + memOld).ult memOld) 1#32 0#32).toNat := by
    rw [BitVec.toNat_add]; omega
  have hadd2 : (rvMulhu s0 b + cond ((s0 * b + memOld).ult memOld) 1#32 0#32 +
      cond ((s0 * b + memOld + w0).ult w0) 1#32 0#32).toNat =
      (rvMulhu s0 b).toNat + (cond ((s0 * b + memOld).ult memOld) 1#32 0#32).toNat +
      (cond ((s0 * b + memOld + w0).ult w0) 1#32 0#32).toNat := by
    rw [BitVec.toNat_add, hadd1]; omega
  omega

/-- Single `j=0` tail arithmetic (`(s1, gp, tp) * b + ra = t1 + 2^32*t2 + 2^64*x26 + 2^96*t0`). -/
private theorem j0_tail_arith (s1 gp tp b ra0 : BitVec 32) :
    let t1 := s1 * b + ra0
    let a4 := rvMulhu s1 b + cond (t1.ult ra0) 1#32 0#32
    let t2 := gp * b + a4
    let ra1 := rvMulhu gp b + cond (t2.ult a4) 1#32 0#32
    let x26 := tp * b + ra1
    let t0 := rvMulhu tp b + cond (x26.ult ra1) 1#32 0#32
    t1.toNat + 2 ^ 32 * t2.toNat + 2 ^ 64 * x26.toNat + 2 ^ 96 * t0.toNat =
      ra0.toNat + s1.toNat * b.toNat + 2 ^ 32 * (gp.toNat * b.toNat) +
        2 ^ 64 * (tp.toNat * b.toNat) := by
  dsimp only
  have hm1 := u32_mul_exact s1 b; have hh1 := u32_mul_hi_le s1 b
  have hm2 := u32_mul_exact gp b; have hh2 := u32_mul_hi_le gp b
  have hm3 := u32_mul_exact tp b; have hh3 := u32_mul_hi_le tp b
  obtain ⟨ha1, hc1⟩ := u32_add_cond_spec (s1 * b) ra0
  obtain ⟨ha2, hc2⟩ :=
    u32_add_cond_spec (gp * b) (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)
  obtain ⟨ha3, hc3⟩ := u32_add_cond_spec (tp * b)
    (rvMulhu gp b + cond ((gp * b + (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)).ult
      (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)) 1#32 0#32)
  have hb1 : (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32).toNat =
      (rvMulhu s1 b).toNat + (cond ((s1 * b + ra0).ult ra0) 1#32 0#32).toNat := by
    rw [BitVec.toNat_add]; omega
  have hb2 : (rvMulhu gp b + cond ((gp * b + (rvMulhu s1 b + cond ((s1 * b +
    ra0).ult ra0) 1#32 0#32)).ult
      (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)) 1#32 0#32).toNat =
      (rvMulhu gp b).toNat + (cond ((gp * b + (rvMulhu s1 b + cond ((s1 * b +
        ra0).ult ra0) 1#32 0#32)).ult
        (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)) 1#32 0#32).toNat := by
    rw [BitVec.toNat_add]; omega
  have hb3 : (rvMulhu tp b + cond ((tp * b + (rvMulhu gp b +
      cond ((gp * b + (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)).ult
        (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)) 1#32 0#32)).ult
      (rvMulhu gp b + cond ((gp * b + (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)).ult
        (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)) 1#32 0#32)) 1#32 0#32).toNat =
      (rvMulhu tp b).toNat + (cond ((tp * b + (rvMulhu gp b +
        cond ((gp * b + (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)).ult
          (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)) 1#32 0#32)).ult
        (rvMulhu gp b + cond ((gp * b + (rvMulhu s1 b + cond ((s1 * b +
          ra0).ult ra0) 1#32 0#32)).ult
          (rvMulhu s1 b + cond ((s1 * b + ra0).ult ra0) 1#32 0#32)) 1#32 0#32)) 1#32 0#32).toNat :=
            by
    rw [BitVec.toNat_add]; omega
  omega

theorem evalAluOps_append (rf : RegFile 32) (a b : List (Nat × Operation)) :
    evalAluOps rf (a ++ b) = evalAluOps (evalAluOps rf a) b := by
  induction a generalizing rf with
  | nil => rfl
  | cons hd tl ih => exact ih _

/-- Generic `L_WMAC_PP` register-file evaluation (8 ALU ops, zero `cases rf` blowup). -/
def wmacOps (ai wdst cin cout : Reg) : List (Nat × Operation) :=
  [(4, .MUL .a3 ai .x27), (4, .MULHU cout ai .x27), (2, .ADD .a3 .a3 cin),
   (2, .ADD wdst wdst .a3), (4, .SLTU .a5 .a3 cin), (4, .SLTU .a3 wdst .a3),
   (2, .ADD cout cout .a5), (2, .ADD cout cout .a3)]

theorem evalAluOps_wmac {rf : RegFile 32} {ai wdst cin cout : Reg}
    (hai : ai ≠ .a3 ∧ ai ≠ .a5 ∧ ai ≠ wdst ∧ ai ≠ cout)
    (hx27 : Reg.x27 ≠ .a3 ∧ Reg.x27 ≠ .a5 ∧ Reg.x27 ≠ wdst ∧ Reg.x27 ≠ cout)
    (hwdst : wdst ≠ .x0 ∧ wdst ≠ .a3 ∧ wdst ≠ .a5 ∧ wdst ≠ cout)
    (hcin : cin ≠ .a3 ∧ cin ≠ .a5 ∧ cin ≠ wdst ∧ cin ≠ cout)
    (hcout : cout ≠ .x0 ∧ cout ≠ .a3 ∧ cout ≠ .a5) :
    let rf' := evalAluOps rf (wmacOps ai wdst cin cout)
    let lo := rf.get ai * rf.get .x27
    let hi := rvMulhu (rf.get ai) (rf.get .x27)
    let s1 := lo + rf.get cin
    let w' := rf.get wdst + s1
    let c1 := cond (s1.ult (rf.get cin)) 1#32 0#32
    let c2 := cond (w'.ult s1) 1#32 0#32
    rf'.get wdst = w' ∧
    rf'.get cout = hi + c1 + c2 ∧
    ∀ r, r ≠ .a3 → r ≠ .a5 → r ≠ wdst → r ≠ cout → rf'.get r = rf.get r := by
  dsimp only [wmacOps, evalAluOps, evalAluOp32]
  have g1 : ∀ r, r ≠ .a3 → (rf.set .a3 (rf.get ai * rf.get .x27)).get r = rf.get r :=
    fun r hr => RegFile.get_set_of_ne _ hr.symm _
  have hr1 : (rf.set .a3 (rf.get ai * rf.get .x27)).get ai = rf.get ai := g1 ai hai.1
  have hr2 : (rf.set .a3 (rf.get ai * rf.get .x27)).get .x27 = rf.get .x27 := g1 .x27 hx27.1
  rw [hr1, hr2]
  obtain ⟨rf1, hrf1⟩ : ∃ r, (rf.set .a3 (rf.get ai * rf.get .x27)).set cout
      (rvMulhu (rf.get ai) (rf.get .x27)) = r := ⟨_, rfl⟩
  have h1a3 : rf1.get .a3 = rf.get ai * rf.get .x27 := by
    rw [← hrf1, RegFile.get_set_of_ne _ hcout.2.1, RegFile.get_set_same _ (by decide)]
  have h1cin : rf1.get cin = rf.get cin := by
    rw [← hrf1, RegFile.get_set_of_ne _ hcin.2.2.2.symm, g1 cin hcin.1]
  have h1w : rf1.get wdst = rf.get wdst := by
    rw [← hrf1, RegFile.get_set_of_ne _ hwdst.2.2.2.symm, g1 wdst hwdst.2.1]
  have h1co : rf1.get cout = rvMulhu (rf.get ai) (rf.get .x27) := by
    rw [← hrf1]; exact RegFile.get_set_same _ hcout.1 _
  have h1other : ∀ r, r ≠ .a3 → r ≠ cout → rf1.get r = rf.get r := fun r h1 h2 => by
    rw [← hrf1, RegFile.get_set_of_ne _ h2.symm, g1 r h1]
  rw [hrf1, h1a3, h1cin]
  let s1 := rf.get ai * rf.get .x27 + rf.get cin
  obtain ⟨rf2, hrf2⟩ : ∃ r, rf1.set .a3 s1 = r := ⟨_, rfl⟩
  have h2w : rf2.get wdst = rf.get wdst := by
    rw [← hrf2, RegFile.get_set_of_ne _ hwdst.2.1.symm, h1w]
  have h2a3 : rf2.get .a3 = s1 := by rw [← hrf2]; exact RegFile.get_set_same _ (by decide) _
  have h2cin : rf2.get cin = rf.get cin := by
    rw [← hrf2, RegFile.get_set_of_ne _ hcin.1.symm, h1cin]
  have h2co : rf2.get cout = rvMulhu (rf.get ai) (rf.get .x27) := by
    rw [← hrf2, RegFile.get_set_of_ne _ hcout.2.1.symm, h1co]
  rw [hrf2, h2w, h2a3]
  let w' := rf.get wdst + s1
  obtain ⟨rf3, hrf3⟩ : ∃ r, rf2.set wdst w' = r := ⟨_, rfl⟩
  have h3a3 : rf3.get .a3 = s1 := by rw [← hrf3, RegFile.get_set_of_ne _ hwdst.2.1, h2a3]
  have h3cin : rf3.get cin = rf.get cin := by
    rw [← hrf3, RegFile.get_set_of_ne _ hcin.2.2.1.symm, h2cin]
  have h3w : rf3.get wdst = w' := by rw [← hrf3]; exact RegFile.get_set_same _ hwdst.1 _
  have h3co : rf3.get cout = rvMulhu (rf.get ai) (rf.get .x27) := by
    rw [← hrf3, RegFile.get_set_of_ne _ hwdst.2.2.2, h2co]
  rw [hrf3, h3a3, h3cin]
  let c1 := cond (s1.ult (rf.get cin)) 1#32 0#32
  obtain ⟨rf4, hrf4⟩ : ∃ r, rf3.set .a5 c1 = r := ⟨_, rfl⟩
  have h4w : rf4.get wdst = w' := by rw [← hrf4, RegFile.get_set_of_ne _ hwdst.2.2.1.symm, h3w]
  have h4a3 : rf4.get .a3 = s1 := by rw [← hrf4, RegFile.get_set_of_ne _ (by decide), h3a3]
  have h4a5 : rf4.get .a5 = c1 := by rw [← hrf4]; exact RegFile.get_set_same _ (by decide) _
  have h4co : rf4.get cout = rvMulhu (rf.get ai) (rf.get .x27) := by
    rw [← hrf4, RegFile.get_set_of_ne _ hcout.2.2.symm, h3co]
  rw [hrf4, h4w, h4a3]
  let c2 := cond (w'.ult s1) 1#32 0#32
  obtain ⟨rf5, hrf5⟩ : ∃ r, rf4.set .a3 c2 = r := ⟨_, rfl⟩
  have h5co : rf5.get cout = rvMulhu (rf.get ai) (rf.get .x27) := by
    rw [← hrf5, RegFile.get_set_of_ne _ hcout.2.1.symm, h4co]
  have h5a5 : rf5.get .a5 = c1 := by rw [← hrf5, RegFile.get_set_of_ne _ (by decide), h4a5]
  have h5a3 : rf5.get .a3 = c2 := by rw [← hrf5]; exact RegFile.get_set_same _ (by decide) _
  have h5w : rf5.get wdst = w' := by rw [← hrf5, RegFile.get_set_of_ne _ hwdst.2.1.symm, h4w]
  rw [hrf5, h5co, h5a5]
  obtain ⟨rf6, hrf6⟩ : ∃ r, rf5.set cout (rvMulhu (rf.get ai) (rf.get .x27) + c1) = r := ⟨_, rfl⟩
  have h6co : rf6.get cout = rvMulhu (rf.get ai) (rf.get .x27) + c1 := by
    rw [← hrf6]; exact RegFile.get_set_same _ hcout.1 _
  have h6a3 : rf6.get .a3 = c2 := by rw [← hrf6, RegFile.get_set_of_ne _ hcout.2.1, h5a3]
  have h6w : rf6.get wdst = w' := by rw [← hrf6, RegFile.get_set_of_ne _ hwdst.2.2.2.symm, h5w]
  rw [hrf6, h6co, h6a3]
  refine ⟨by rw [RegFile.get_set_of_ne _ hwdst.2.2.2.symm, h6w],
    RegFile.get_set_same _ hcout.1 _, fun r hr1 hr2 hr3 hr4 => ?_⟩
  rw [RegFile.get_set_of_ne _ hr4.symm, ← hrf6, RegFile.get_set_of_ne _ hr4.symm,
    ← hrf5, RegFile.get_set_of_ne _ hr1.symm, ← hrf4, RegFile.get_set_of_ne _ hr2.symm,
    ← hrf3, RegFile.get_set_of_ne _ hr3.symm, ← hrf2, RegFile.get_set_of_ne _ hr1.symm,
    h1other r hr1 hr4]

/-! ## 3. `.Llmul_j0_tail` & Generic `L_P2_STEP` Specs -/

def lmulJ0TailOps : List (Nat × Operation) :=
  [(4, .MUL .t1 .s1 .x27), (4, .MULHU .a4 .s1 .x27), (4, .ADD .t1 .t1 .ra),
   (4, .SLTU .a5 .t1 .ra), (4, .MUL .t2 .gp .x27), (4, .MULHU .ra .gp .x27),
   (2, .ADD .a4 .a4 .a5), (2, .ADD .t2 .t2 .a4), (4, .SLTU .a5 .t2 .a4),
   (4, .MUL .x26 .tp .x27), (4, .MULHU .t0 .tp .x27), (2, .ADD .ra .ra .a5),
   (2, .ADD .x26 .x26 .ra), (4, .SLTU .a5 .x26 .ra), (4, .ADD .t0 .t0 .a5),
   (2, .ADDI .a0 .x0 (.int64 2))]

noncomputable def lmulJ0TailLeak (base retAddr : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak base 0 lmulJ0TailOps ++ [LeakEvent.fetch (base + 0x36#32) 2, .jalr retAddr]

theorem lmulJ0Tail_spec {subrBase retAddr : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulCompactSubr.size ≤ 2 ^ 32)
    (ha3 : d.regs.get .a3 = retAddr) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulCompactSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec ((retAddr &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = 2#32 ∧
        st.ms.data.regs.get .a1 = d.regs.get .a1 ∧
        st.ms.data.regs.get .a2 = d.regs.get .a2 ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .s0 = d.regs.get .s0 ∧
        st.ms.data.regs.get .s1 = d.regs.get .s1 ∧
        st.ms.data.regs.get .gp = d.regs.get .gp ∧
        st.ms.data.regs.get .tp = d.regs.get .tp ∧
        (st.ms.data.regs.get .t1).toNat + 2 ^ 32 * (st.ms.data.regs.get .t2).toNat +
          2 ^ 64 * (st.ms.data.regs.get .x26).toNat + 2 ^ 96 * (st.ms.data.regs.get .t0).toNat =
          (d.regs.get .ra).toNat + (d.regs.get .s1).toNat * (d.regs.get .x27).toNat +
          2 ^ 32 * ((d.regs.get .gp).toNat * (d.regs.get .x27).toNat) +
          2 ^ 64 * ((d.regs.get .tp).toNat * (d.regs.get .x27).toNat) ∧
        st.leak = tr ++ lmulJ0TailLeak subrBase (retAddr &&& ~~~1#32))
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz := feMulCompactSubr_size
  refine reloc_aluBlock_step lmulJ0TailOps hal hfit
    (decodeAluBlock_of_hws (hws := feMulCompactHws) (off := 0) (by decide) (by decide)) ?_
  have h36 : 0 + blockByteSize lmulJ0TailOps = 0x36 := rfl
  rw [h36]
  obtain ⟨rf1, hrf1⟩ : ∃ r, evalAluOps d.regs lmulJ0TailOps = r := ⟨_, rfl⟩
  have hrf :
      let s1 := d.regs.get .s1; let gp := d.regs.get .gp
      let tp := d.regs.get .tp; let b := d.regs.get .x27; let ra0 := d.regs.get .ra
      let t1 := s1 * b + ra0
      let a4 := rvMulhu s1 b + cond (t1.ult ra0) 1#32 0#32
      let t2 := gp * b + a4
      let ra1 := rvMulhu gp b + cond (t2.ult a4) 1#32 0#32
      let x26 := tp * b + ra1
      let t0 := rvMulhu tp b + cond (x26.ult ra1) 1#32 0#32
      rf1.get .t1 = t1 ∧ rf1.get .t2 = t2 ∧ rf1.get .x26 = x26 ∧ rf1.get .t0 = t0 ∧
      rf1.get .a0 = 2#32 ∧ rf1.get .a3 = d.regs.get .a3 ∧
      rf1.get .a1 = d.regs.get .a1 ∧ rf1.get .a2 = d.regs.get .a2 ∧
      rf1.get .sp = d.regs.get .sp ∧ rf1.get .s0 = d.regs.get .s0 ∧
      rf1.get .s1 = d.regs.get .s1 ∧ rf1.get .gp = d.regs.get .gp ∧
      rf1.get .tp = d.regs.get .tp := by
    rw [← hrf1]; rcases d with ⟨rf, _, _⟩; cases rf
    dsimp only [lmulJ0TailOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hrf1]
  have hdec : decodeAt feMulCompactSubr 0x36 = some (2, ⟨.JALR .x0 .a3 (.int64 0)⟩) :=
    decodeAt_of_hws (hws := feMulCompactHws) (off := 0x36) (by decide) (by decide)
  refine reloc_jr_step (off := 0x36) (sz := 2) (rs1 := .a3) hal hfit (by omega) hdec ?_
  simp only [hrf.2.2.2.2.2.1, ha3]
  refine .done _ ⟨rfl, rfl, hrf.2.2.2.2.1, hrf.2.2.2.2.2.2.1, hrf.2.2.2.2.2.2.2.1,
    hrf.2.2.2.2.2.2.2.2.1, hrf.2.2.2.2.2.2.2.2.2.1, hrf.2.2.2.2.2.2.2.2.2.2.1,
    hrf.2.2.2.2.2.2.2.2.2.2.2.1, hrf.2.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
  · rw [hrf.1, hrf.2.1, hrf.2.2.1, hrf.2.2.2.1]
    exact j0_tail_arith (d.regs.get .s1) (d.regs.get .gp) (d.regs.get .tp)
      (d.regs.get .x27) (d.regs.get .ra)
  · simp only [lmulJ0TailLeak, List.append_assoc]

/-- Generic `L_P2_STEP` leakage (108 bytes = 2 `lw` + 1 `sw` + 32 ALU ops). -/
noncomputable def lP2StepLeak (base a2Ptr a1Ptr : BitVec 32)
    (off bOff spOff : Nat) (w0 w1 w2 w3 : Reg) : LeakTrace 32 :=
  [LeakEvent.fetch (base + BitVec.ofNat 32 off) 4, .load (a2Ptr + BitVec.ofNat 32 bOff) .W32] ++
  aluBlockLeak base (off + 4) [(4, .MUL .a3 .s0 .x27), (4, .MULHU .ra .s0 .x27)] ++
  [LeakEvent.fetch (base + BitVec.ofNat 32 (off + 12)) 4,
    .load (a1Ptr + BitVec.ofNat 32 spOff) .W32] ++
  aluBlockLeak base (off + 16)
    [(4, .ADD .a3 .a3 .a4), (4, .SLTU .a5 .a3 .a4), (2, .ADD .a3 .a3 w0)] ++
  [LeakEvent.fetch (base + BitVec.ofNat 32 (off + 26)) 2,
    .store (a1Ptr + BitVec.ofNat 32 spOff) .W32] ++
  aluBlockLeak base (off + 28)
    ([(4, .SLTU .a4 .a3 w0), (2, .ADD .ra .ra .a5), (2, .ADD .ra .ra .a4)] ++
     wmacOps .s1 w1 .ra .a4 ++ wmacOps .gp w2 .a4 .ra ++ wmacOps .tp w3 .ra w0)

/-- Checking the 108-byte `L_P2_STEP` machine-code sequence at `off` in `feMulCompactHws`. -/
noncomputable def checkLP2Step (off bOff spOff : Nat) (w0 w1 w2 w3 : Reg) : Bool :=
  (off % 2 == 0) && (off + 108 ≤ 620) &&
  decide (decodeHwsAt feMulCompactHws (off / 2) =
    some (4, (⟨.LW .x27 ⟨.a2, .int64 (Int64.ofNat bOff)⟩⟩ : Instr))) &&
  decide (decodeHwsAluBlock feMulCompactHws ((off + 4) / 2) 2 =
    some [(4, .MUL .a3 .s0 .x27), (4, .MULHU .ra .s0 .x27)]) &&
  decide (decodeHwsAt feMulCompactHws ((off + 12) / 2) =
    some (4, (⟨.LW .a4 ⟨.a1, .int64 (Int64.ofNat spOff)⟩⟩ : Instr))) &&
  decide (decodeHwsAluBlock feMulCompactHws ((off + 16) / 2) 3 =
    some [(4, .ADD .a3 .a3 .a4), (4, .SLTU .a5 .a3 .a4), (2, .ADD .a3 .a3 w0)]) &&
  decide (decodeHwsAt feMulCompactHws ((off + 26) / 2) =
    some (2, (⟨.SW .a3 ⟨.a1, .int64 (Int64.ofNat spOff)⟩⟩ : Instr))) &&
  decide (decodeHwsAluBlock feMulCompactHws ((off + 28) / 2) 27 =
    some ([(4, .SLTU .a4 .a3 w0), (2, .ADD .ra .ra .a5), (2, .ADD .ra .ra .a4)] ++
      wmacOps .s1 w1 .ra .a4 ++ wmacOps .gp w2 .a4 .ra ++ wmacOps .tp w3 .ra w0))

theorem lP2Step_spec {subrBase sp a1Ptr a2Ptr : BitVec 32}
    {x4 : Fe4} {bVal : BitVec 32} {frame : List (BitVec 32)}
    {off bOff spOff idx : Nat} {w0 w1 w2 w3 : Reg}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulCompactSubr.size ≤ 2 ^ 32)
    (ha1Al : isAligned .W32 a1Ptr = true) (ha2Al : isAligned .W32 a2Ptr = true)
    (hbOff4 : bOff % 4 = 0) (hspOff4 : spOff % 4 = 0)
    (hidx : idx < frame.length) (haddr : sp + BitVec.ofNat 32 (4 * idx) =
      a1Ptr + BitVec.ofNat 32 spOff)
    (hwPerm : (w0 = .t1 ∧ w1 = .t2 ∧ w2 = .x26 ∧ w3 = .t0) ∨
              (w0 = .t2 ∧ w1 = .x26 ∧ w2 = .t0 ∧ w3 = .t1) ∨
              (w0 = .x26 ∧ w1 = .t0 ∧ w2 = .t1 ∧ w3 = .t2) ∨
              (w0 = .t0 ∧ w1 = .t1 ∧ w2 = .t2 ∧ w3 = .x26))
    (hchk : checkLP2Step off bOff spOff w0 w1 w2 w3 = true)
    (hsp : d.regs.get .sp = sp) (ha1 : d.regs.get .a1 = a1Ptr) (ha2 : d.regs.get .a2 = a2Ptr)
    (hs0 : d.regs.get .s0 = x4.l0) (hs1 : d.regs.get .s1 = x4.l1)
    (hgp : d.regs.get .gp = x4.l2) (htp : d.regs.get .tp = x4.l3)
    (hbRead : ∃ Fb, d.dmem =⋆ Eq ((UInt32.ofBitVec bVal).At (a2Ptr + BitVec.ofNat 32 bOff)) ⋆ Fb)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulCompactSubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (off + 108) ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .a0 = d.regs.get .a0 ∧
        st.ms.data.regs.get .a1 = a1Ptr ∧ st.ms.data.regs.get .a2 = a2Ptr ∧
        st.ms.data.regs.get .s0 = x4.l0 ∧ st.ms.data.regs.get .s1 = x4.l1 ∧
        st.ms.data.regs.get .gp = x4.l2 ∧ st.ms.data.regs.get .tp = x4.l3 ∧
        (∃ wNew : BitVec 32,
          (st.ms.data.dmem =⋆ wordsAt sp (frame.set idx wNew) ⋆ R) ∧
          wNew.toNat + 2 ^ 32 * ((st.ms.data.regs.get w1).toNat +
            2 ^ 32 * (st.ms.data.regs.get w2).toNat + 2 ^ 64 * (st.ms.data.regs.get w3).toNat +
            2 ^ 96 * (st.ms.data.regs.get w0).toNat) =
            (frame[idx]'hidx).toNat +
            ((d.regs.get w0).toNat + 2 ^ 32 * (d.regs.get w1).toNat +
              2 ^ 64 * (d.regs.get w2).toNat + 2 ^ 96 * (d.regs.get w3).toNat) +
            x4.val * bVal.toNat) ∧
        st.leak = tr ++ lP2StepLeak subrBase a2Ptr a1Ptr off bOff spOff w0 w1 w2 w3)
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  have hsz := feMulCompactSubr_size
  simp only [checkLP2Step, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hoffEv, hbound⟩, hlwB⟩, hmul0⟩, hlwM⟩, hadd0⟩, hswM⟩, htail⟩
  rw [beq_iff_eq] at hoffEv
  rw [decide_eq_true_eq] at hbound hlwB hmul0 hlwM hadd0 hswM htail
  have hW : ∀ r : Reg, r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .x26 →
      w0 ≠ r ∧ w1 ≠ r ∧ w2 ≠ r ∧ w3 ≠ r := by
    intro r h0 h1 h2 h26
    rcases hwPerm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> exact ⟨by grind, by grind, by grind, by grind⟩
  have hPair : w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 := by
    rcases hwPerm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have hneW : ∀ r : Reg, r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .x26 →
      r ≠ w0 ∧ r ≠ w1 ∧ r ≠ w2 ∧ r ≠ w3 := fun r h0 h1 h2 h26 =>
    let ⟨a, b, c, d⟩ := hW r h0 h1 h2 h26; ⟨a.symm, b.symm, c.symm, d.symm⟩
  have hbAl : isAligned .W32 (a2Ptr + BitVec.ofNat 32 bOff) = true := by
    rw [show bOff = 4 * (bOff / 4) by omega]; exact isAligned_add_mul4 ha2Al (bOff / 4)
  have hspAl : isAligned .W32 (a1Ptr + BitVec.ofNat 32 spOff) = true := by
    rw [show spOff = 4 * (spOff / 4) by omega]; exact isAligned_add_mul4 ha1Al (spOff / 4)
  have hi64 : ∀ n : Nat, (Int64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := fun n => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd n (by decide)
  obtain ⟨Fb, hFb⟩ := hbRead
  obtain ⟨Fm, hFm, hFmSet⟩ := wordsAt_split sp frame idx hidx d.dmem R hmem
  rw [haddr] at hFm hFmSet
  -- 1. lw x27, bOff(a2)
  refine reloc_lw_step (off := off) (sz := 4) (rd := .x27) (rs1 := .a2) (imm := Int64.ofNat bOff)
    (v := bVal) (R := Fb) hal hfit (by omega) (decodeAt_of_hws hoffEv hlwB)
    (by rw [ha2, hi64]; exact hFb) (by rw [ha2, hi64]; exact hbAl) ?_
  -- 2. mul a3, s0, x27; mulhu ra, s0, x27
  let ops1 : List (Nat × Operation) := [(4, .MUL .a3 .s0 .x27), (4, .MULHU .ra .s0 .x27)]
  refine reloc_aluBlock_step ops1 hal hfit (decodeAluBlock_of_hws (by omega) hmul0) ?_
  have h12 : off + 4 + blockByteSize ops1 = off + 12 := by simp [ops1, blockByteSize]
  rw [h12]
  obtain ⟨rf1, hrf1⟩ : ∃ r, evalAluOps (d.regs.set .x27 bVal) ops1 = r := ⟨_, rfl⟩
  rw [hrf1]
  have hrf1E : rf1.get .a3 = x4.l0 * bVal ∧ rf1.get .ra = rvMulhu x4.l0 bVal ∧
      rf1.get .x27 = bVal ∧ rf1.get .a1 = a1Ptr ∧ rf1.get .a2 = a2Ptr ∧
      rf1.get .sp = sp ∧ rf1.get .a0 = d.regs.get .a0 ∧
      rf1.get .s0 = x4.l0 ∧ rf1.get .s1 = x4.l1 ∧ rf1.get .gp = x4.l2 ∧ rf1.get .tp = x4.l3 ∧
      rf1.get w0 = d.regs.get w0 ∧ rf1.get w1 = d.regs.get w1 ∧
      rf1.get w2 = d.regs.get w2 ∧ rf1.get w3 = d.regs.get w3 := by
    rw [← hrf1]; dsimp only [ops1, evalAluOps, evalAluOp32]
    have g0 : ∀ r v1 v2, r ≠ .a3 → r ≠ .ra → r ≠ .x27 →
        (((d.regs.set .x27 bVal).set .a3 v1).set .ra v2).get r = d.regs.get r :=
      fun r v1 v2 h1 h2 h3 => by
        rw [RegFile.get_set_of_ne _ h2.symm, RegFile.get_set_of_ne _ h1.symm,
          RegFile.get_set_of_ne _ h3.symm]
    have hx : (d.regs.set .x27 bVal).get .x27 = bVal := RegFile.get_set_same _ (by decide) _
    have hs : (d.regs.set .x27 bVal).get .s0 = x4.l0 := by
      rw [RegFile.get_set_of_ne _ (by decide), hs0]
    have hsA : ∀ v, ((d.regs.set .x27 bVal).set .a3 v).get .s0 = x4.l0 := fun v => by
      rw [RegFile.get_set_of_ne _ (by decide), hs]
    have hxA : ∀ v, ((d.regs.set .x27 bVal).set .a3 v).get .x27 = bVal := fun v => by
      rw [RegFile.get_set_of_ne _ (by decide), hx]
    refine ⟨by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hs, hx],
      by rw [RegFile.get_set_same _ (by decide), hsA, hxA],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx],
      (g0 .a1 _ _ (by decide) (by decide) (by decide)).trans ha1,
      (g0 .a2 _ _ (by decide) (by decide) (by decide)).trans ha2,
      (g0 .sp _ _ (by decide) (by decide) (by decide)).trans hsp,
      g0 .a0 _ _ (by decide) (by decide) (by decide),
      (g0 .s0 _ _ (by decide) (by decide) (by decide)).trans hs0,
      (g0 .s1 _ _ (by decide) (by decide) (by decide)).trans hs1,
      (g0 .gp _ _ (by decide) (by decide) (by decide)).trans hgp,
      (g0 .tp _ _ (by decide) (by decide) (by decide)).trans htp,
      g0 w0 _ _ (hW .a3 (by decide) (by decide) (by decide) (by decide)).1
        (hW .ra (by decide) (by decide) (by decide) (by decide)).1
        (hW .x27 (by decide) (by decide) (by decide) (by decide)).1,
      g0 w1 _ _ (hW .a3 (by decide) (by decide) (by decide) (by decide)).2.1
        (hW .ra (by decide) (by decide) (by decide) (by decide)).2.1
        (hW .x27 (by decide) (by decide) (by decide) (by decide)).2.1,
      g0 w2 _ _ (hW .a3 (by decide) (by decide) (by decide) (by decide)).2.2.1
        (hW .ra (by decide) (by decide) (by decide) (by decide)).2.2.1
        (hW .x27 (by decide) (by decide) (by decide) (by decide)).2.2.1,
      g0 w3 _ _ (hW .a3 (by decide) (by decide) (by decide) (by decide)).2.2.2
        (hW .ra (by decide) (by decide) (by decide) (by decide)).2.2.2
        (hW .x27 (by decide) (by decide) (by decide) (by decide)).2.2.2⟩
  -- 3. lw a4, spOff(a1)
  refine reloc_lw_step (off := off + 12) (sz := 4) (rd := .a4) (rs1 := .a1) (imm :=
    Int64.ofNat spOff)
    (v := frame[idx]'hidx) (R := Fm) hal hfit (by omega) (decodeAt_of_hws (by omega) hlwM)
    (by rw [hrf1E.2.2.2.1, hi64]; exact hFm) (by rw [hrf1E.2.2.2.1, hi64]; exact hspAl) ?_
  -- 4. add a3, a3, a4; sltu a5, a3, a4; add a3, a3, w0
  let ops2 : List (Nat × Operation) :=
    [(4, .ADD .a3 .a3 .a4), (4, .SLTU .a5 .a3 .a4), (2, .ADD .a3 .a3 w0)]
  refine reloc_aluBlock_step ops2 hal hfit (decodeAluBlock_of_hws (by omega) hadd0) ?_
  have h26 : off + 12 + 4 + blockByteSize ops2 = off + 26 := by simp [ops2, blockByteSize]
  rw [h26]
  obtain ⟨rf2, hrf2⟩ : ∃ r, evalAluOps (rf1.set .a4 (frame[idx]'hidx)) ops2 = r := ⟨_, rfl⟩
  rw [hrf2]
  let mOld := frame[idx]'hidx
  let s1 := x4.l0 * bVal + mOld
  let c1 := cond (s1.ult mOld) 1#32 0#32
  let wNew := s1 + d.regs.get w0
  have hrf2E : rf2.get .a3 = wNew ∧ rf2.get .a5 = c1 ∧ rf2.get .ra = rvMulhu x4.l0 bVal ∧
      rf2.get .x27 = bVal ∧ rf2.get .a1 = a1Ptr ∧ rf2.get .a2 = a2Ptr ∧
      rf2.get .sp = sp ∧ rf2.get .a0 = d.regs.get .a0 ∧
      rf2.get .s0 = x4.l0 ∧ rf2.get .s1 = x4.l1 ∧ rf2.get .gp = x4.l2 ∧ rf2.get .tp = x4.l3 ∧
      rf2.get w0 = d.regs.get w0 ∧ rf2.get w1 = d.regs.get w1 ∧
      rf2.get w2 = d.regs.get w2 ∧ rf2.get w3 = d.regs.get w3 := by
    rw [← hrf2]; dsimp only [ops2, evalAluOps, evalAluOp32, mOld, s1, c1, wNew]
    have ha4 : (rf1.set .a4 (frame[idx]'hidx)).get .a4 = frame[idx]'hidx :=
      RegFile.get_set_same _ (by decide) _
    have ha3 : (rf1.set .a4 (frame[idx]'hidx)).get .a3 = x4.l0 * bVal := by
      rw [RegFile.get_set_of_ne _ (by decide), hrf1E.1]
    have g1 : ∀ r v1 v2 v3 v4, r ≠ .a3 → r ≠ .a5 → r ≠ .a4 →
        ((((rf1.set .a4 v1).set .a3 v2).set .a5 v3).set .a3 v4).get r = rf1.get r :=
      fun r v1 v2 v3 v4 h1 h2 h3 => by
        rw [RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h2.symm,
          RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h3.symm]
    have hw0_2 : ∀ v2 v3, (((rf1.set .a4 (frame[idx]'hidx)).set .a3 v2).set .a5 v3).get w0 =
        d.regs.get w0 := fun v2 v3 => by
      rw [RegFile.get_set_of_ne _ (hneW .a5 (by decide) (by decide) (by decide) (by decide)).1,
        RegFile.get_set_of_ne _ (hneW .a3 (by decide) (by decide) (by decide) (by decide)).1,
        RegFile.get_set_of_ne _ (hneW .a4 (by decide) (by decide) (by decide) (by decide)).1,
        hrf1E.2.2.2.2.2.2.2.2.2.2.2.1]
    have ha3_1 : ((rf1.set .a4 (frame[idx]'hidx)).set .a3
        ((rf1.set .a4 (frame[idx]'hidx)).get .a3 +
          (rf1.set .a4 (frame[idx]'hidx)).get .a4)).get .a3 =
        x4.l0 * bVal + frame[idx]'hidx := by
      rw [RegFile.get_set_same _ (by decide), ha3, ha4]
    have ha3_2 : ∀ v3, (((rf1.set .a4 (frame[idx]'hidx)).set .a3
        ((rf1.set .a4 (frame[idx]'hidx)).get .a3 +
          (rf1.set .a4 (frame[idx]'hidx)).get .a4)).set .a5 v3).get .a3 =
        x4.l0 * bVal + frame[idx]'hidx := fun v3 => by
      rw [RegFile.get_set_of_ne _ (by decide), ha3_1]
    have ha3W := hW .a3 (by decide) (by decide) (by decide) (by decide)
    have ha4W := hW .a4 (by decide) (by decide) (by decide) (by decide)
    have ha5W := hW .a5 (by decide) (by decide) (by decide) (by decide)
    refine ⟨by rw [RegFile.get_set_same _ (by decide), ha3_2, hw0_2],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), ha3_1,
        RegFile.get_set_of_ne _ (by decide), ha4],
      (g1 .ra _ _ _ _ (by decide) (by decide) (by decide)).trans hrf1E.2.1,
      (g1 .x27 _ _ _ _ (by decide) (by decide) (by decide)).trans hrf1E.2.2.1,
      (g1 .a1 _ _ _ _ (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.1,
      (g1 .a2 _ _ _ _ (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.2.1,
      (g1 .sp _ _ _ _ (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.2.2.1,
      (g1 .a0 _ _ _ _ (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.2.2.2.1,
      (g1 .s0 _ _ _ _ (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.2.2.2.2.1,
      (g1 .s1 _ _ _ _ (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.2.2.2.2.2.1,
      (g1 .gp _ _ _ _ (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.2.2.2.2.2.2.1,
      (g1 .tp _ _ _ _ (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.2.2.2.2.2.2.2.1,
      (g1 w0 _ _ _ _ ha3W.1 ha5W.1 ha4W.1).trans hrf1E.2.2.2.2.2.2.2.2.2.2.2.1,
      (g1 w1 _ _ _ _ ha3W.2.1 ha5W.2.1 ha4W.2.1).trans hrf1E.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (g1 w2 _ _ _ _ ha3W.2.2.1 ha5W.2.2.1 ha4W.2.2.1).trans hrf1E.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (g1 w3 _ _ _ _ ha3W.2.2.2 ha5W.2.2.2 ha4W.2.2.2).trans hrf1E.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  -- 5. sw a3, spOff(a1)
  refine reloc_sw_step (off := off + 26) (sz := 2) (rs1 := .a1) (rs2 := .a3)
    (imm := Int64.ofNat spOff) (old := frame[idx]'hidx) (R := Fm) hal hfit (by omega)
    (decodeAt_of_hws (by omega) hswM) (by rw [hrf2E.2.2.2.2.1, hi64]; exact hFm)
    (by rw [hrf2E.2.2.2.2.1, hi64]; exact hspAl) fun dm' hdm' => ?_
  have hdmSet : dm' =⋆ wordsAt sp (frame.set idx wNew) ⋆ R := by
    apply hFmSet; rw [hrf2E.2.2.2.2.1, hrf2E.1, hi64] at hdm'; exact hdm'
  -- 6. 27 ALU ops: carry update + 3 × L_WMAC_PP
  let opsTail : List (Nat × Operation) :=
    [(4, .SLTU .a4 .a3 w0), (2, .ADD .ra .ra .a5), (2, .ADD .ra .ra .a4)] ++
    wmacOps .s1 w1 .ra .a4 ++ wmacOps .gp w2 .a4 .ra ++ wmacOps .tp w3 .ra w0
  refine reloc_aluBlock_step opsTail hal hfit (decodeAluBlock_of_hws (by omega) htail) ?_
  have h108 : off + 26 + 2 + blockByteSize opsTail = off + 108 := by
    simp [opsTail, wmacOps, blockByteSize]
  rw [h108]
  -- Evaluate opsTail in 4 clean chunks via evalAluOps_append + evalAluOps_wmac!
  let opsC : List (Nat × Operation) :=
    [(4, .SLTU .a4 .a3 w0), (2, .ADD .ra .ra .a5), (2, .ADD .ra .ra .a4)]
  obtain ⟨rfC, hrfC⟩ : ∃ r, evalAluOps rf2 opsC = r := ⟨_, rfl⟩
  let ra1 := rvMulhu x4.l0 bVal + c1 + cond (wNew.ult (d.regs.get w0)) 1#32 0#32
  have ha4W := hW .a4 (by decide) (by decide) (by decide) (by decide)
  have hraW := hW .ra (by decide) (by decide) (by decide) (by decide)
  have ha3W := hW .a3 (by decide) (by decide) (by decide) (by decide)
  have ha5W := hW .a5 (by decide) (by decide) (by decide) (by decide)
  have hx0W := hW .x0 (by decide) (by decide) (by decide) (by decide)
  have hrfCE : rfC.get .ra = ra1 ∧ rfC.get .x27 = bVal ∧
      rfC.get .sp = sp ∧ rfC.get .a0 = d.regs.get .a0 ∧
      rfC.get .a1 = a1Ptr ∧ rfC.get .a2 = a2Ptr ∧
      rfC.get .s0 = x4.l0 ∧ rfC.get .s1 = x4.l1 ∧ rfC.get .gp = x4.l2 ∧ rfC.get .tp = x4.l3 ∧
      rfC.get w0 = d.regs.get w0 ∧ rfC.get w1 = d.regs.get w1 ∧
      rfC.get w2 = d.regs.get w2 ∧ rfC.get w3 = d.regs.get w3 := by
    rw [← hrfC]; dsimp only [opsC, evalAluOps, evalAluOp32, ra1]
    have g2 : ∀ r v1 v2 v3, r ≠ .a4 → r ≠ .ra →
        (((rf2.set .a4 v1).set .ra v2).set .ra v3).get r = rf2.get r := fun r v1 v2 v3 h1 h2 => by
      rw [RegFile.get_set_of_ne _ h2.symm, RegFile.get_set_of_ne _ h2.symm,
        RegFile.get_set_of_ne _ h1.symm]
    have hc2 : (rf2.set .a4 (cond ((rf2.get .a3).ult (rf2.get w0)) 1#32 0#32)).get .a4 =
        cond (wNew.ult (d.regs.get w0)) 1#32 0#32 := by
      rw [RegFile.get_set_same _ (by decide), hrf2E.1, hrf2E.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have ha5_1 : ∀ v, (rf2.set .a4 v).get .a5 = c1 := fun v => by
      rw [RegFile.get_set_of_ne _ (by decide), hrf2E.2.1]
    have hra_1 : ∀ v, (rf2.set .a4 v).get .ra = rvMulhu x4.l0 bVal := fun v => by
      rw [RegFile.get_set_of_ne _ (by decide), hrf2E.2.2.1]
    have ha4_2 : ∀ v,
      ((rf2.set .a4 (cond ((rf2.get .a3).ult (rf2.get w0)) 1#32 0#32)).set .ra v).get .a4 =
        cond (wNew.ult (d.regs.get w0)) 1#32 0#32 := fun v => by
      rw [RegFile.get_set_of_ne _ (by decide), hc2]
    refine ⟨by rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide),
        hra_1, ha5_1, ha4_2],
      (g2 .x27 _ _ _ (by decide) (by decide)).trans hrf2E.2.2.2.1,
      (g2 .sp _ _ _ (by decide) (by decide)).trans hrf2E.2.2.2.2.2.2.1,
      (g2 .a0 _ _ _ (by decide) (by decide)).trans hrf2E.2.2.2.2.2.2.2.1,
      (g2 .a1 _ _ _ (by decide) (by decide)).trans hrf2E.2.2.2.2.1,
      (g2 .a2 _ _ _ (by decide) (by decide)).trans hrf2E.2.2.2.2.2.1,
      (g2 .s0 _ _ _ (by decide) (by decide)).trans hrf2E.2.2.2.2.2.2.2.2.1,
      (g2 .s1 _ _ _ (by decide) (by decide)).trans hrf2E.2.2.2.2.2.2.2.2.2.1,
      (g2 .gp _ _ _ (by decide) (by decide)).trans hrf2E.2.2.2.2.2.2.2.2.2.2.1,
      (g2 .tp _ _ _ (by decide) (by decide)).trans hrf2E.2.2.2.2.2.2.2.2.2.2.2.1,
      (g2 w0 _ _ _ ha4W.1 hraW.1).trans hrf2E.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (g2 w1 _ _ _ ha4W.2.1 hraW.2.1).trans hrf2E.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (g2 w2 _ _ _ ha4W.2.2.1 hraW.2.2.1).trans hrf2E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (g2 w3 _ _ _ ha4W.2.2.2 hraW.2.2.2).trans hrf2E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨rfM1, hrfM1⟩ : ∃ r, evalAluOps rfC (wmacOps .s1 w1 .ra .a4) = r := ⟨_, rfl⟩
  obtain ⟨rfM2, hrfM2⟩ : ∃ r, evalAluOps rfM1 (wmacOps .gp w2 .a4 .ra) = r := ⟨_, rfl⟩
  obtain ⟨rfM3, hrfM3⟩ : ∃ r, evalAluOps rfM2 (wmacOps .tp w3 .ra w0) = r := ⟨_, rfl⟩
  have hM1 := evalAluOps_wmac (rf := rfC) (ai := .s1) (wdst := w1) (cin := .ra) (cout := .a4)
    ⟨by decide, by decide, (hneW .s1 (by decide) (by decide) (by decide) (by decide)).2.1,
      by decide⟩
    ⟨by decide, by decide, (hneW .x27 (by decide) (by decide) (by decide) (by decide)).2.1,
      by decide⟩
    ⟨hx0W.2.1, ha3W.2.1, ha5W.2.1, ha4W.2.1⟩
    ⟨by decide, by decide, (hneW .ra (by decide) (by decide) (by decide) (by decide)).2.1,
      by decide⟩
    (by decide)
  have hM2 := evalAluOps_wmac (rf := rfM1) (ai := .gp) (wdst := w2) (cin := .a4) (cout := .ra)
    ⟨by decide, by decide, (hneW .gp (by decide) (by decide) (by decide) (by decide)).2.2.1,
      by decide⟩
    ⟨by decide, by decide, (hneW .x27 (by decide) (by decide) (by decide) (by decide)).2.2.1,
      by decide⟩
    ⟨hx0W.2.2.1, ha3W.2.2.1, ha5W.2.2.1, hraW.2.2.1⟩
    ⟨by decide, by decide, (hneW .a4 (by decide) (by decide) (by decide) (by decide)).2.2.1,
      by decide⟩
    (by decide)
  have hM3 := evalAluOps_wmac (rf := rfM2) (ai := .tp) (wdst := w3) (cin := .ra) (cout := w0)
    ⟨by decide, by decide, (hneW .tp (by decide) (by decide) (by decide) (by decide)).2.2.2,
      (hneW .tp (by decide) (by decide) (by decide) (by decide)).1⟩
    ⟨by decide, by decide, (hneW .x27 (by decide) (by decide) (by decide) (by decide)).2.2.2,
      (hneW .x27 (by decide) (by decide) (by decide) (by decide)).1⟩
    ⟨hx0W.2.2.2, ha3W.2.2.2, ha5W.2.2.2, hPair.2.2.1.symm⟩
    ⟨by decide, by decide, (hneW .ra (by decide) (by decide) (by decide) (by decide)).2.2.2,
      (hneW .ra (by decide) (by decide) (by decide) (by decide)).1⟩
    ⟨hx0W.1, ha3W.1, ha5W.1⟩
  rw [hrfM1] at hM1; rw [hrfM2] at hM2; rw [hrfM3] at hM3
  have hAll : evalAluOps rf2 opsTail = rfM3 := by
    dsimp only [opsTail]
    rw [evalAluOps_append, evalAluOps_append, evalAluOps_append, hrfC, hrfM1, hrfM2, hrfM3]
  rw [hAll]
  have hPres : ∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra →
      r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .x26 → rfM3.get r = rfC.get r :=
        fun r h1 h2 h3 h4 ht0 ht1 ht2 h26 =>
    let ⟨hw0, hw1, hw2, hw3⟩ := hneW r ht0 ht1 ht2 h26
    (hM3.2.2 r h1 h3 hw3 hw0).trans ((hM2.2.2 r h1 h3 hw2 h4).trans (hM1.2.2 r h1 h3 hw1 h2))
  have hm1_w1 : rfM3.get w1 = rfM1.get w1 :=
    (hM3.2.2 w1 ha3W.2.1 ha5W.2.1 hPair.2.2.2.2.1 hPair.1.symm).trans
      (hM2.2.2 w1 ha3W.2.1 ha5W.2.1 hPair.2.2.2.1 hraW.2.1)
  have hm2_w2 : rfM3.get w2 = rfM2.get w2 :=
    hM3.2.2 w2 ha3W.2.2.1 ha5W.2.2.1 hPair.2.2.2.2.2 hPair.2.1.symm
  have ha0 := p2_head_arith x4.l0 bVal (frame[idx]'hidx) (d.regs.get w0)
  have ha1w := wmac_pp_arith (rfC.get .s1) (rfC.get .x27) (rfC.get w1) (rfC.get .ra)
  have ha2w := wmac_pp_arith (rfM1.get .gp) (rfM1.get .x27) (rfM1.get w2) (rfM1.get .a4)
  have ha3w := wmac_pp_arith (rfM2.get .tp) (rfM2.get .x27) (rfM2.get w3) (rfM2.get .ra)
  have hgp1 : rfM1.get .gp = x4.l2 :=
    (hM1.2.2 .gp (by decide) (by decide) (hneW .gp (by decide) (by decide) (by decide)
      (by decide)).2.1 (by decide)).trans
      hrfCE.2.2.2.2.2.2.2.2.1
  have hx27_1 : rfM1.get .x27 = bVal :=
    (hM1.2.2 .x27 (by decide) (by decide) (hneW .x27 (by decide) (by decide) (by decide)
      (by decide)).2.1 (by decide)).trans
      hrfCE.2.1
  have hw2_1 : rfM1.get w2 = d.regs.get w2 :=
    (hM1.2.2 w2 ha3W.2.2.1 ha5W.2.2.1 hPair.2.2.2.1.symm ha4W.2.2.1).trans
      hrfCE.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htp2 : rfM2.get .tp = x4.l3 :=
    (hM2.2.2 .tp (by decide) (by decide) (hneW .tp (by decide) (by decide) (by decide)
      (by decide)).2.2.1 (by decide)).trans
      ((hM1.2.2 .tp (by decide) (by decide) (hneW .tp (by decide) (by decide) (by decide)
        (by decide)).2.1 (by decide)).trans
        hrfCE.2.2.2.2.2.2.2.2.2.1)
  have hx27_2 : rfM2.get .x27 = bVal :=
    (hM2.2.2 .x27 (by decide) (by decide) (hneW .x27 (by decide) (by decide) (by decide)
      (by decide)).2.2.1 (by decide)).trans
      hx27_1
  have hw3_2 : rfM2.get w3 = d.regs.get w3 :=
    (hM2.2.2 w3 ha3W.2.2.2 ha5W.2.2.2 hPair.2.2.2.2.2.symm hraW.2.2.2).trans
      ((hM1.2.2 w3 ha3W.2.2.2 ha5W.2.2.2 hPair.2.2.2.2.1.symm ha4W.2.2.2).trans
        hrfCE.2.2.2.2.2.2.2.2.2.2.2.2.2)
  refine .done _ ⟨rfl,
    (hPres .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hrfCE.2.2.1,
    (hPres .a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hrfCE.2.2.2.1,
    (hPres .a1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hrfCE.2.2.2.2.1,
    (hPres .a2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hrfCE.2.2.2.2.2.1,
    (hPres .s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hrfCE.2.2.2.2.2.2.1,
    (hPres .s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hrfCE.2.2.2.2.2.2.2.1,
    (hPres .gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hrfCE.2.2.2.2.2.2.2.2.1,
    (hPres .tp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hrfCE.2.2.2.2.2.2.2.2.2.1,
    ⟨wNew, hdmSet, ?_⟩, ?_⟩
  · rw [hm1_w1, hm2_w2]
    dsimp only at ha0 ha1w ha2w ha3w hM1 hM2 hM3
    rw [← hM1.2.1, ← hM1.1] at ha1w
    rw [← hM2.2.1, ← hM2.1] at ha2w
    rw [← hM3.2.1, ← hM3.1] at ha3w
    rw [hrfCE.2.2.2.2.2.2.2.1, hrfCE.2.1, hrfCE.2.2.2.2.2.2.2.2.2.2.2.1, hrfCE.1] at ha1w
    rw [hgp1, hx27_1, hw2_1] at ha2w
    rw [htp2, hx27_2, hw3_2] at ha3w
    have hx4 : x4.val * bVal.toNat =
        x4.l0.toNat * bVal.toNat + 2 ^ 32 * (x4.l1.toNat * bVal.toNat) +
        2 ^ 64 * (x4.l2.toNat * bVal.toNat) + 2 ^ 96 * (x4.l3.toNat * bVal.toNat) := by
      simp only [Fe4.val, Nat.add_mul, Nat.mul_assoc]
    dsimp only [mOld, s1, c1, wNew, ra1] at ha0 ha1w ⊢
    omega
  · rw [ha2, hrf1E.2.2.2.1, hrf2E.2.2.2.2.1]
    have h16 : off + 12 + 4 = off + 16 := by omega
    have h28 : off + 26 + 2 = off + 28 := by omega
    simp only [lP2StepLeak, ops1, ops2, opsTail, hi64, h16, h28, List.append_assoc,
      List.cons_append, List.nil_append]


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
