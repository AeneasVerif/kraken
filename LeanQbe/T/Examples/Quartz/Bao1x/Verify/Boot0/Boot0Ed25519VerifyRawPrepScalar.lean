/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressHelpers

/-!
# `VerifyingKey::verify_raw` Segments B & C: Wide Scalar Reduction, Negate `A`, NAF-5, & Tables
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepScalar`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proof of `VerifyingKey::verify_raw`
(`0x6001_311a..0x6001_3490`, 253 insns) directly over `Boot0Steps` on `bao1x-boot0.img`:

1. **Segment B (`0x6001_311a..0x6001_3398`, `Scalar::from_bytes_mod_order_wide`):**
   - `memset(sp+1136, 0, 64)` + 16×4 byte-to-u32 unpack loop (`sp+3976 → sp+1136`),
   - 100-insn 16-word → two 9-limb `Scalar29` unpack (`lo` at `sp+464`, `hi` at `sp+3816`),
   - `Scalar29::montgomery_mul` with certified `.rodata R` (`0x6001_67e8`) and `RR` (`0x6001_680c`),
   - 9-limb carry-propagating addition (`lo_m + hi_m`), `Scalar29::sub_l`, and **zero-assumption**
     `Scalar29::to_bytes` (`sp+432`), proving `leBytesToNat h_canon = leBytesToNat h_bytes % edL`
     and `leBytesToNat h_canon < edL`.
2. **Segment C (`0x6001_3398..0x6001_3490`, Negate `A` + `2× naf5` + Scan + `2× NafTable5`):**
   - Negates `A` via `6×` **zero-assumption** `memcpy(40)` + `2×` **zero-assumption**
     `fe2625_neg_v2` into `ExtPointRegion (sp+464)` representing `edPointNeg A`,
   - Executes `2×` **zero-assumption** `Scalar::non_adjacent_form(5)` (`aNaf` at `sp+624` for
     `h_canon`, `bNaf` at `sp+880` for `S`),
   - Executes the 10-insn leading-zero scan loop finding `i0 < 256` in `s0` with
     `∀ j, i0 < j → j < 256 → aNaf j = 0 ∧ bNaf j = 0`,
   - Executes `2×` **zero-assumption** `NafLookupTable5::from` (`tblA` at `sp+1136` for
     `edPointNeg A`, `tblB` at `sp+2416` for certified `.rodata edPointBase`), arriving at
     `PC_VERIFY_RAW_INIT = 0x6001_3490#32` ready for
     `bao1xBoot0_verify_raw_straus_compress_correct`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 550

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Callee Contracts (`Scalar29::{montgomery_mul, sub_l}` + `CurveBase` / `AsExt`) -/

/-- Exact 1:1 callee contract bundle for `VerifyingKey::verify_raw` Segments B & C.
Every field matches an already-proved zero-assumption theorem in sibling modules
(`Boot0Ed25519ScalarProof.bao1xBoot0_scalar29_montgomery_mul_mod_L`,
`Boot0Ed25519ScalarSubL.bao1xBoot0_scalar29_sub_l_correct`,
`CurveBaseContracts`, `CompletedAsExtWideContract`). -/
structure VerifyRawScalarContracts (env : MmioEnv 32) where
  cb : CurveBaseContracts env
  asExt : CompletedAsExtWideContract env
  montMul :
    ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32),
      st.mach.pc = pc64 0x6000_e164#32 →
      st.mach.data.regs.get .sp = spBase + 576#32 →
      st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pA →
      st.mach.data.regs.get .a2 = pB →
      st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      (CryptoRegionV2.word spBase 144 stackW).Valid →
      (CryptoRegionV2.word pOut 9 outInit).Valid → pOut.toNat + 36 < 2 ^ 32 →
      (CryptoRegionV2.word pA 9 aW).Valid → (CryptoRegionV2.word pB 9 bW).Valid →
      (∀ i < 9, (aW i).toNat < 2 ^ 29) → (∀ i < 9, (bW i).toNat < 2 ^ 29) →
      scalar29Val (fun i => aW i.val) * scalar29Val (fun i => bW i.val) < edL * 2 ^ 261 →
      (st.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 144 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
        (CryptoRegionV2.word pA 9 aW).asSep ⋆
        (CryptoRegionV2.word pB 9 bW).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) →
      ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
        Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = spBase + 576#32 ∧
        (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
          st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 144 stackW').asSep ⋆
          (CryptoRegionV2.word pOut 9 outW).asSep ⋆
          (CryptoRegionV2.word pA 9 aW).asSep ⋆
          (CryptoRegionV2.word pB 9 bW).asSep ⋆
          (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) ∧
        (∀ i < 9, (outW i).toNat < 2 ^ 29) ∧
        scalar29Val (fun i => outW i.val) < edL ∧
        (2 ^ 261 * scalar29Val (fun i => outW i.val)) % edL =
          (scalar29Val (fun i => aW i.val) * scalar29Val (fun i => bW i.val)) % edL
  subL :
    ∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase pOut pIn ra : BitVec 32)
      (stackW outInit inW : Nat → BitVec 32),
      st.mach.pc = pc64 0x6000_df36#32 →
      st.mach.data.regs.get .sp = spBase + 96#32 →
      st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pIn →
      st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      (CryptoRegionV2.word spBase 24 stackW).Valid →
      (CryptoRegionV2.word pOut 9 outInit).Valid → pOut.toNat + 36 < 2 ^ 32 →
      (CryptoRegionV2.word pIn 9 inW).Valid →
      (∀ i < 9, (inW i).toNat < 2 ^ 29) →
      (st.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 24 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
        (CryptoRegionV2.word pIn 9 inW).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) →
      ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
        Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = spBase + 96#32 ∧
        (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
          st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 24 stackW').asSep ⋆
          (CryptoRegionV2.word pOut 9 outW).asSep ⋆
          (CryptoRegionV2.word pIn 9 inW).asSep ⋆
          (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) ∧
        (∀ i < 9, (outW i).toNat < 2 ^ 29) ∧
        scalar29Val (fun i => outW i.val) =
          if scalar29Val (fun i => inW i.val) < edL then scalar29Val (fun i => inW i.val)
          else scalar29Val (fun i => inW i.val) - edL


/-! ## 2. Machine-Code Traces & Branch Decodes (`0x6001_311a..0x6001_3490`) -/

abbrev VrTrace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_b_ms64 : VrTrace := [
  (0x6001311a#32, 4, .ADDI .a0 .sp (.int64 1136)), (0x6001311e#32, 4, .ADDI .a2 .x0 (.int64 64)),
  (0x60013122#32, 4, .ADDI .s3 .sp (.int64 1136)), (0x60013126#32, 2, .ADDI .a1 .x0 (.int64 0)),
  (0x60013128#32, 4, .AUIPC .ra (.int64 1)), (0x6001312c#32, 4, .JALR .ra .ra (.int64 (-812)))]
private noncomputable def tr_b_lp_init : VrTrace := [
  (0x60013130#32, 2, .ADDI .a0 .x0 (.int64 0)), (0x60013132#32, 4, .ADDI .a1 .x0 (.int64 32)),
  (0x60013136#32, 2, .ADDI .a6 .x0 (.int64 16))]
private noncomputable def tr_b_lp_o1 : VrTrace := [
  (0x60013138#32, 2, .ADDI .a3 .x0 (.int64 0)), (0x6001313a#32, 4, .SLLI .a4 .a0 2),
  (0x6001313e#32, 2, .ADD .a4 .a4 .s3), (0x60013140#32, 2, .LW .a5 ⟨.a4, (.int64 0)⟩),
  (0x60013142#32, 2, .ADD .s0 .x0 .s1)]
private noncomputable def tr_b_lp_in : VrTrace := [
  (0x60013144#32, 4, .LBU .a2 ⟨.s0, (.int64 0)⟩), (0x60013148#32, 2, .ADDI .s0 .s0 (.int64 1)),
  (0x6001314a#32, 4, .SLL .a2 .a2 .a3), (0x6001314e#32, 2, .ADDI .a3 .a3 (.int64 8)),
  (0x60013150#32, 2, .OR .a5 .a5 .a2)]
private noncomputable def tr_b_lp_o2 : VrTrace := [
  (0x60013156#32, 2, .ADDI .a0 .a0 (.int64 1)), (0x60013158#32, 2, .SW .a5 ⟨.a4, (.int64 0)⟩),
  (0x6001315a#32, 2, .ADDI .s1 .s1 (.int64 4))]
private noncomputable def tr_b_unp1 : VrTrace := [
  (0x60013160#32, 4, .LW .a6 ⟨.sp, (.int64 1136)⟩),
  (0x60013164#32, 4, .LW .a7 ⟨.sp, (.int64 1140)⟩),
  (0x60013168#32, 4, .LW .t0 ⟨.sp, (.int64 1144)⟩),
  (0x6001316c#32, 4, .LW .t1 ⟨.sp, (.int64 1148)⟩),
  (0x60013170#32, 4, .LW .t2 ⟨.sp, (.int64 1152)⟩),
  (0x60013174#32, 4, .LW .t4 ⟨.sp, (.int64 1156)⟩),
  (0x60013178#32, 4, .LW .t5 ⟨.sp, (.int64 1160)⟩),
  (0x6001317c#32, 4, .LW .s3 ⟨.sp, (.int64 1164)⟩),
  (0x60013180#32, 4, .LW .s4 ⟨.sp, (.int64 1168)⟩),
  (0x60013184#32, 4, .LW .t6 ⟨.sp, (.int64 1172)⟩),
  (0x60013188#32, 4, .LW .s5 ⟨.sp, (.int64 1176)⟩),
  (0x6001318c#32, 4, .LW .s6 ⟨.sp, (.int64 1180)⟩),
  (0x60013190#32, 4, .LW .a0 ⟨.sp, (.int64 1184)⟩),
  (0x60013194#32, 4, .LW .s1 ⟨.sp, (.int64 1188)⟩),
  (0x60013198#32, 4, .LW .s0 ⟨.sp, (.int64 1192)⟩),
  (0x6001319c#32, 4, .LW .t3 ⟨.sp, (.int64 1196)⟩), (0x600131a0#32, 4, .SRLI .a1 .a6 29),
  (0x600131a4#32, 4, .SLLI .a2 .a7 3), (0x600131a8#32, 4, .SRLI .a3 .a7 26),
  (0x600131ac#32, 4, .SLLI .a4 .t0 6), (0x600131b0#32, 4, .SRLI .a5 .t0 23),
  (0x600131b4#32, 4, .OR .a7 .a2 .a1), (0x600131b8#32, 4, .SLLI .a2 .t1 9),
  (0x600131bc#32, 4, .SRLI .a1 .t1 20), (0x600131c0#32, 4, .OR .t0 .a4 .a3),
  (0x600131c4#32, 4, .SLLI .a4 .t2 12), (0x600131c8#32, 4, .SRLI .a3 .t2 17),
  (0x600131cc#32, 4, .OR .t1 .a2 .a5), (0x600131d0#32, 4, .SLLI .a5 .t4 15),
  (0x600131d4#32, 4, .SRLI .a2 .t4 14), (0x600131d8#32, 4, .OR .t2 .a4 .a1),
  (0x600131dc#32, 4, .SLLI .a4 .t5 18), (0x600131e0#32, 4, .SRLI .a1 .t5 11),
  (0x600131e4#32, 4, .OR .t4 .a5 .a3), (0x600131e8#32, 4, .SLLI .a5 .s3 21),
  (0x600131ec#32, 4, .SRLI .a3 .s3 8), (0x600131f0#32, 4, .OR .t5 .a4 .a2),
  (0x600131f4#32, 4, .SLLI .a4 .s4 24), (0x600131f8#32, 4, .SRLI .a2 .s4 5),
  (0x600131fc#32, 2, .OR .a1 .a1 .a5), (0x600131fe#32, 4, .SLLI .a5 .t6 27),
  (0x60013202#32, 4, .OR .s8 .a4 .a3), (0x60013206#32, 4, .SRLI .a4 .t6 31),
  (0x6001320a#32, 4, .OR .s4 .a5 .a2), (0x6001320e#32, 4, .SLLI .a5 .s5 1),
  (0x60013212#32, 4, .SRLI .a2 .s5 28), (0x60013216#32, 4, .OR .s9 .a5 .a4),
  (0x6001321a#32, 4, .SLLI .a5 .s6 4), (0x6001321e#32, 4, .SRLI .a3 .s6 25),
  (0x60013222#32, 2, .OR .a2 .a2 .a5), (0x60013224#32, 4, .SLLI .a5 .a0 7),
  (0x60013228#32, 2, .SRLI .a0 .a0 22), (0x6001322a#32, 4, .OR .s5 .a5 .a3),
  (0x6001322e#32, 4, .SLLI .a5 .s1 10), (0x60013232#32, 2, .SRLI .s1 .s1 19),
  (0x60013234#32, 4, .OR .s6 .a5 .a0), (0x60013238#32, 4, .SLLI .a5 .s0 13),
  (0x6001323c#32, 2, .SRLI .s0 .s0 16), (0x6001323e#32, 2, .OR .a5 .a5 .s1),
  (0x60013240#32, 4, .SLLI .s1 .t3 16), (0x60013244#32, 2, .OR .s0 .s0 .s1),
  (0x60013246#32, 4, .LUI .s3 (.int64 131072)), (0x6001324a#32, 2, .ADDI .s3 .s3 (.int64 (-1)))]
private noncomputable def tr_b_unp2 : VrTrace := [
  (0x6001324c#32, 4, .AND .s1 .a6 .s3), (0x60013250#32, 4, .AND .a3 .a7 .s3),
  (0x60013254#32, 4, .AND .a0 .t0 .s3), (0x60013258#32, 4, .AND .a4 .t1 .s3),
  (0x6001325c#32, 4, .SW .s1 ⟨.sp, (.int64 464)⟩), (0x60013260#32, 4, .SW .a3 ⟨.sp, (.int64 468)⟩),
  (0x60013264#32, 4, .SW .a0 ⟨.sp, (.int64 472)⟩), (0x60013268#32, 4, .SW .a4 ⟨.sp, (.int64 476)⟩),
  (0x6001326c#32, 4, .AND .a0 .t2 .s3), (0x60013270#32, 4, .AND .a3 .t4 .s3),
  (0x60013274#32, 4, .AND .a4 .t5 .s3), (0x60013278#32, 4, .AND .a1 .a1 .s3),
  (0x6001327c#32, 4, .SW .a0 ⟨.sp, (.int64 480)⟩), (0x60013280#32, 4, .SW .a3 ⟨.sp, (.int64 484)⟩),
  (0x60013284#32, 4, .SW .a4 ⟨.sp, (.int64 488)⟩), (0x60013288#32, 4, .SW .a1 ⟨.sp, (.int64 492)⟩),
  (0x6001328c#32, 4, .AND .a0 .s8 .s3), (0x60013290#32, 4, .SW .a0 ⟨.sp, (.int64 496)⟩),
  (0x60013294#32, 2, .SLLI .t6 .t6 1), (0x60013296#32, 4, .SRLI .a0 .t6 3),
  (0x6001329a#32, 4, .AND .a1 .s4 .s3), (0x6001329e#32, 4, .AND .a3 .s9 .s3),
  (0x600132a2#32, 4, .AND .a2 .a2 .s3), (0x600132a6#32, 4, .SW .a1 ⟨.s7, (.int64 1400)⟩),
  (0x600132aa#32, 4, .SW .a0 ⟨.s7, (.int64 1404)⟩),
  (0x600132ae#32, 4, .SW .a3 ⟨.s7, (.int64 1408)⟩),
  (0x600132b2#32, 4, .SW .a2 ⟨.s7, (.int64 1412)⟩), (0x600132b6#32, 4, .SRLI .a0 .t3 13),
  (0x600132ba#32, 4, .AND .a1 .s5 .s3), (0x600132be#32, 4, .AND .a2 .s6 .s3),
  (0x600132c2#32, 4, .AND .a3 .a5 .s3), (0x600132c6#32, 4, .AND .a4 .s0 .s3),
  (0x600132ca#32, 4, .SW .a1 ⟨.s7, (.int64 1416)⟩),
  (0x600132ce#32, 4, .SW .a2 ⟨.s7, (.int64 1420)⟩),
  (0x600132d2#32, 4, .SW .a3 ⟨.s7, (.int64 1424)⟩),
  (0x600132d6#32, 4, .SW .a4 ⟨.s7, (.int64 1428)⟩),
  (0x600132da#32, 4, .SW .a0 ⟨.s7, (.int64 1432)⟩)]
private noncomputable def tr_b_mm1 : VrTrace := [
  (0x600132de#32, 4, .LUI .a2 (.int64 393238)), (0x600132e2#32, 4, .ADDI .a2 .a2 (.int64 2024)),
  (0x600132e6#32, 2, .ADDI .a0 .sp (.int64 880)), (0x600132e8#32, 2, .ADDI .a1 .sp (.int64 464)),
  (0x600132ea#32, 4, .ADDI .s4 .sp (.int64 464)), (0x600132ee#32, 4, .AUIPC .ra (.int64 1048571)),
  (0x600132f2#32, 4, .JALR .ra .ra (.int64 (-394)))]
private noncomputable def tr_b_cp1 : VrTrace := [
  (0x600132f6#32, 2, .ADDI .a0 .sp (.int64 464)), (0x600132f8#32, 2, .ADDI .a1 .sp (.int64 880)),
  (0x600132fa#32, 4, .ADDI .a2 .x0 (.int64 36)), (0x600132fe#32, 4, .AUIPC .ra (.int64 1)),
  (0x60013302#32, 4, .JALR .ra .ra (.int64 (-1290)))]
private noncomputable def tr_b_mm2 : VrTrace := [
  (0x60013306#32, 4, .LUI .a2 (.int64 393239)), (0x6001330a#32, 4, .ADDI .a2 .a2 (.int64 (-2036))),
  (0x6001330e#32, 2, .ADDI .s0 .sp (.int64 880)), (0x60013310#32, 2, .ADDI .a0 .sp (.int64 880)),
  (0x60013312#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x60013316#32, 4, .ADDI .a1 .a1 (.int64 1769)),
  (0x6001331a#32, 4, .ADDI .s1 .sp (.int64 2047)), (0x6001331e#32, 4, .ADDI .s1 .s1 (.int64 1769)),
  (0x60013322#32, 4, .AUIPC .ra (.int64 1048571)),
  (0x60013326#32, 4, .JALR .ra .ra (.int64 (-446)))]
private noncomputable def tr_b_cp2 : VrTrace := [
  (0x6001332a#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x6001332e#32, 4, .ADDI .a0 .a0 (.int64 1769)),
  (0x60013332#32, 2, .ADDI .a1 .sp (.int64 880)), (0x60013334#32, 4, .ADDI .a2 .x0 (.int64 36)),
  (0x60013338#32, 4, .AUIPC .ra (.int64 1)), (0x6001333c#32, 4, .JALR .ra .ra (.int64 (-1348)))]
private noncomputable def tr_b_ms36 : VrTrace := [
  (0x60013340#32, 2, .ADDI .a0 .sp (.int64 880)), (0x60013342#32, 4, .ADDI .a2 .x0 (.int64 36)),
  (0x60013346#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x60013348#32, 4, .AUIPC .ra (.int64 1)),
  (0x6001334c#32, 4, .JALR .ra .ra (.int64 (-1356)))]
private noncomputable def tr_b_add_init : VrTrace := [
  (0x60013350#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x60013352#32, 2, .ADDI .a0 .sp (.int64 916))]
private noncomputable def tr_b_add_body : VrTrace := [
  (0x60013354#32, 2, .LW .a2 ⟨.s1, (.int64 0)⟩), (0x60013356#32, 4, .LW .a3 ⟨.s4, (.int64 0)⟩),
  (0x6001335a#32, 2, .SRLI .a1 .a1 29), (0x6001335c#32, 2, .ADD .a1 .a1 .a2),
  (0x6001335e#32, 2, .ADD .a1 .a1 .a3), (0x60013360#32, 4, .AND .a2 .a1 .s3),
  (0x60013364#32, 2, .SW .a2 ⟨.s0, (.int64 0)⟩), (0x60013366#32, 2, .ADDI .s0 .s0 (.int64 4)),
  (0x60013368#32, 2, .ADDI .s4 .s4 (.int64 4)), (0x6001336a#32, 2, .ADDI .s1 .s1 (.int64 4))]
private noncomputable def tr_b_subl : VrTrace := [
  (0x60013370#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x60013374#32, 4, .ADDI .a0 .a0 (.int64 1649)),
  (0x60013378#32, 2, .ADDI .a1 .sp (.int64 880)), (0x6001337a#32, 4, .ADDI .s3 .sp (.int64 880)),
  (0x6001337e#32, 4, .AUIPC .ra (.int64 1048571)),
  (0x60013382#32, 4, .JALR .ra .ra (.int64 (-1096)))]
private noncomputable def tr_b_tob : VrTrace := [
  (0x60013386#32, 2, .ADDI .a0 .sp (.int64 432)), (0x60013388#32, 4, .ADDI .a1 .sp (.int64 2047)),
  (0x6001338c#32, 4, .ADDI .a1 .a1 (.int64 1649)), (0x60013390#32, 4, .AUIPC .ra (.int64 1048571)),
  (0x60013394#32, 4, .JALR .ra .ra (.int64 (-928)))]
private theorem chk_bc_b1 :
    boot0CheckTrace tr_b_ms64 ∧ boot0CheckTrace tr_b_lp_init ∧ boot0CheckTrace tr_b_lp_o1 ∧
    boot0CheckTrace tr_b_lp_in ∧ boot0CheckTrace tr_b_lp_o2 ∧ boot0CheckTrace tr_b_unp1 ∧
    boot0CheckTrace tr_b_unp2 := by decide

private theorem chk_bc_b2 :
    boot0CheckTrace tr_b_mm1 ∧ boot0CheckTrace tr_b_cp1 ∧ boot0CheckTrace tr_b_mm2 ∧
    boot0CheckTrace tr_b_cp2 ∧ boot0CheckTrace tr_b_ms36 ∧ boot0CheckTrace tr_b_add_init ∧
    boot0CheckTrace tr_b_add_body ∧ boot0CheckTrace tr_b_subl ∧ boot0CheckTrace tr_b_tob := by
  decide

private theorem chk_bc_br :
    boot0FetchDecode 0x60013152#32 = some (4, ⟨.BNE .a3 .a1 (.int64 (-14))⟩) ∧
    boot0FetchDecode 0x6001315c#32 = some (4, ⟨.BNE .a0 .a6 (.int64 (-36))⟩) ∧
    boot0FetchDecode 0x6001336c#32 = some (4, ⟨.BNE .s0 .a0 (.int64 (-24))⟩) ∧
    boot0FetchDecode 0x6001344c#32 = some (2, ⟨.BNE .a0 .x0 (.int64 18)⟩) ∧
    boot0FetchDecode 0x6001344e#32 = some (2, ⟨.BEQ .s0 .x0 (.int64 16)⟩) ∧
    boot0FetchDecode 0x6001345c#32 = some (2, ⟨.BEQ .a1 .x0 (.int64 (-24))⟩) := by decide


/-! ## 3. Generic Stack-Peel & Framed `CurveAt` Call Combinators -/

theorem sep_eq_vr {m : Mem 32} {P Q : Mem 32 → Prop} (h : P = Q) (hm : m =⋆ P) :
    m =⋆ Q := h ▸ hm

theorem cal12_of_list12 {rf1 rf2 : RegFile 32}
    (h : ∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
      rf1.get r = rf2.get r) :
    cal12OfRf rf1 = cal12OfRf rf2 := by
  exact CurveCal12.ext
    (h .s0 (by simp)) (h .s1 (by simp)) (h .s2 (by simp)) (h .s3 (by simp))
    (h .s4 (by simp)) (h .s5 (by simp)) (h .s6 (by simp)) (h .s7 (by simp))
    (h .s8 (by simp)) (h .s9 (by simp)) (h .s10 (by simp)) (h .s11 (by simp))

theorem cal12_of_rvCallee {rf1 rf2 : RegFile 32}
    (h : ∀ r ∈ rvCalleeSaved, rf1.get r = rf2.get r) :
    cal12OfRf rf1 = cal12OfRf rf2 :=
  cal12_of_list12 (fun r hr => h r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rvCalleeSaved]))

theorem cal12_of_curveCallee {rf1 rf2 : RegFile 32}
    (h : ∀ r ∈ curveCalleeRegs, rf1.get r = rf2.get r) :
    cal12OfRf rf1 = cal12OfRf rf2 :=
  cal12_of_list12 (fun r hr => h r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [curveCalleeRegs]))

theorem vr_slot_valid {spF : BitVec 32}
    (hAl : spF.toNat % 4 = 0) (hNW : spF.toNat + 4192 < 2 ^ 32)
    (off nW : Nat) (w : Nat → BitVec 32) (hO4 : off % 4 = 0) (hEnd : off + 4 * nW ≤ 4192) :
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 off) nW w).Valid ∧
    (spF + BitVec.ofNat 32 off).toNat % 4 = 0 ∧
    (spF + BitVec.ofNat 32 off).toNat + 4 * nW < 2 ^ 32 := by
  have hAdd : (spF + BitVec.ofNat 32 off).toNat = spF.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨by rw [hAdd]; omega, by rw [hAdd]; omega⟩, by rw [hAdd]; omega, by rw [hAdd]; omega⟩

theorem vr_cal_peel {spCal : BitVec 32} {calWords k : Nat} (hk : k ≤ calWords)
    (calW : Nat → BitVec 32)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32) :
    let spTop := spCal + BitVec.ofNat 32 (4 * (calWords - k))
    (CryptoRegionV2.word spCal calWords calW).asSep =
      (CryptoRegionV2.word spCal (calWords - k) calW).asSep ⋆
      (CryptoRegionV2.word spTop k (fun i => calW (calWords - k + i))).asSep ∧
    spTop + BitVec.ofNat 32 (4 * k) = spCal + BitVec.ofNat 32 (4 * calWords) ∧
    (CryptoRegionV2.word spTop k (fun i => calW (calWords - k + i))).Valid ∧
    spTop.toNat % 4 = 0 ∧ spTop.toNat + 4 * k < 2 ^ 32 := by
  intro spTop
  have hEq : calWords - k + k = calWords := by omega
  have hAdd : spTop.toNat = spCal.toNat + 4 * (calWords - k) := by
    dsimp only [spTop]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSp : spTop + BitVec.ofNat 32 (4 * k) = spCal + BitVec.ofNat 32 (4 * calWords) := by
    dsimp only [spTop]; rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 4 * (calWords - k) + 4 * k = 4 * calWords by omega]
  have hSp2 := wordRegionV2_split_at spCal (calWords - k) k calW (by omega)
  rw [hEq] at hSp2
  exact ⟨hSp2, hSp, ⟨by rw [hAdd]; have := hVCal.1; omega, by rw [hAdd]; omega⟩,
    by rw [hAdd]; have := hVCal.1; omega, by rw [hAdd]; omega⟩

theorem vr_cal_glue {spCal : BitVec 32} {calWords k : Nat} (hk : k ≤ calWords)
    (hCalLt : 4 * calWords < 2 ^ 32) (calW topW : Nat → BitVec 32) :
    ∃ calW' : Nat → BitVec 32,
      (CryptoRegionV2.word spCal (calWords - k) calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - k))) k topW).asSep =
        (CryptoRegionV2.word spCal calWords calW').asSep := by
  let calW' : Nat → BitVec 32 := fun i =>
    if i < calWords - k then calW i else topW (i - (calWords - k))
  refine ⟨calW', ?_⟩
  have hSp := wordRegionV2_split_at spCal (calWords - k) k calW' (by omega)
  rw [show calWords - k + k = calWords by omega] at hSp
  rw [hSp]
  rw [wordRegionV2_congr spCal (calWords - k) calW' calW
        (fun i hi => by dsimp only [calW']; simp [hi]),
      wordRegionV2_congr _ k (fun i => calW' (calWords - k + i)) topW (fun i _ => by
        dsimp only [calW']; simp [show ¬(calWords - k + i < calWords - k) by omega])]

theorem vr_memset {env : MmioEnv 32} {st0 s : MmioState 32}
    {spF pc0 retPc dst : BitVec 32} {nW : Nat} {c0 c1 : CurveCal12}
    {dInit : Nat → BitVec 32} {M0 : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : VrTrace) (hChk : boot0CheckTrace tr)
    (hNGe : 4 ≤ nW) (hDAl : dst.toNat % 4 = 0) (hDNW : dst.toNat + 4 * nW < 2 ^ 32)
    (hRetAl : retPc.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 spF c0 M0)
    (hEq : M0 = (CryptoRegionV2.word dst nW dInit).asSep ⋆ fr)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 spF c0
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, (r.get .ra).eval))
      PC_MEMSET spF c1 (dst, 0#32, BitVec.ofNat 32 (4 * nW), retPc)) :
    ∃ s', CurveAt env st0 s' retPc spF c1
      ((CryptoRegionV2.word dst nW (fun _ => 0#32)).asSep ⋆ fr) := by
  obtain ⟨s1, r1, hAt1, hR1, hO1⟩ :=
    aluStep_curveAt tr hChk _ PC_MEMSET spF c1 _ (hAt.reframe hEq) hRun
  have hA0 : s1.mach.data.regs.get .a0 = dst := (hR1 .a0).trans (congrArg Prod.fst hO1)
  have hA1 : s1.mach.data.regs.get .a1 = 0#32 :=
    (hR1 .a1).trans (congrArg (fun x => x.2.1) hO1)
  have hA2 : s1.mach.data.regs.get .a2 = BitVec.ofNat 32 (4 * nW) :=
    (hR1 .a2).trans (congrArg (fun x => x.2.2.1) hO1)
  have hRa : s1.mach.data.regs.get .ra = retPc :=
    (hR1 .ra).trans (congrArg (fun x => x.2.2.2) hO1)
  obtain ⟨k2, s2, hB2, hL2, hP2, _, hSp2, hCal2, hM2⟩ :=
    bao1xBoot0_memset_aligned_correct env s1 fr dst 0#32 retPc nW dInit
      hAt1.2.2.1 hA0 hA1 hA2 hRa hRetAl hNGe hDAl hDNW hAt1.2.2.2.2.2
  exact ⟨s2, ⟨_, hAt1.1.choose_spec.trans hB2⟩, hL2.trans hAt1.2.1, hP2,
    hSp2.trans hAt1.2.2.2.1, (cal12_of_rvCallee hCal2).trans hAt1.2.2.2.2.1, hM2⟩

theorem vr_memcpy {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal dst src pc0 retPc : BitVec 32} {calWords nW : Nat} {c0 c1 : CurveCal12}
    {calW dInit sW : Nat → BitVec 32} {M0 : Mem 32 → Prop} (fr : Mem 32 → Prop)
    (tr : VrTrace) (hChk : boot0CheckTrace tr) (hCal : 4 ≤ calWords)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hNGe : 4 ≤ nW) (hDAl : dst.toNat % 4 = 0) (hDNW : dst.toNat + 4 * nW < 2 ^ 32)
    (hSAl : src.toNat % 4 = 0) (hSNW : src.toNat + 4 * nW < 2 ^ 32)
    (hRetAl : retPc.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M0)
    (hEq : M0 = (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word dst nW dInit).asSep ⋆ (CryptoRegionV2.word src nW sW).asSep ⋆ fr)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, (r.get .ra).eval))
      PC_MEMCPY (spCal + BitVec.ofNat 32 (4 * calWords)) c1
      (dst, src, BitVec.ofNat 32 (4 * nW), retPc)) :
    ∃ s' calW', CurveAt env st0 s' retPc (spCal + BitVec.ofNat 32 (4 * calWords)) c1
      ((CryptoRegionV2.word spCal calWords calW').asSep ⋆
       (CryptoRegionV2.word dst nW sW).asSep ⋆ (CryptoRegionV2.word src nW sW).asSep ⋆ fr) := by
  let spF := spCal + BitVec.ofNat 32 (4 * calWords)
  obtain ⟨s1, r1, hAt1, hR1, hO1⟩ :=
    aluStep_curveAt tr hChk _ PC_MEMCPY spF c1 _ (hAt.reframe hEq) hRun
  obtain ⟨hPeel, hSpEq, _, hTopAl, hTopNW⟩ := vr_cal_peel hCal calW hVCal hCalNW
  let spTop := spCal + BitVec.ofNat 32 (4 * (calWords - 4))
  let pLo := (CryptoRegionV2.word spCal (calWords - 4) calW).asSep
  let pTop := (CryptoRegionV2.word spTop 4 (fun i => calW (calWords - 4 + i))).asSep
  let pDst := (CryptoRegionV2.word dst nW dInit).asSep
  let pSrc := (CryptoRegionV2.word src nW sW).asSep
  let frIn := pLo ⋆ fr
  have hM1 : s1.mach.data.dmem =⋆ pTop ⋆ pDst ⋆ pSrc ⋆ frIn := by
    have hm := hAt1.2.2.2.2.2; rw [hPeel] at hm
    change s1.mach.data.dmem =⋆ (pLo ⋆ pTop) ⋆ pDst ⋆ pSrc ⋆ fr at hm
    exact sep_eq_vr (by dsimp only [frIn]; ac_rfl) hm
  obtain ⟨k2, s2, topW', hB2, hL2, hP2, _, hSp2, hCal2, hM2⟩ :=
    bao1xBoot0_memcpy_aligned_correct env s1 frIn spTop dst src retPc nW
      (fun i => calW (calWords - 4 + i)) dInit sW hAt1.2.2.1
      (hAt1.2.2.2.1.trans hSpEq.symm)
      ((hR1 .a0).trans (congrArg Prod.fst hO1))
      ((hR1 .a1).trans (congrArg (fun x => x.2.1) hO1))
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.1) hO1))
      ((hR1 .ra).trans (congrArg (fun x => x.2.2.2) hO1))
      hRetAl hNGe hTopAl hTopNW hDAl hDNW hSAl hSNW hM1
  obtain ⟨calW', hGlue⟩ := vr_cal_glue hCal (by omega) calW topW'
  refine ⟨s2, calW', ⟨_, hAt1.1.choose_spec.trans hB2⟩, hL2.trans hAt1.2.1, hP2,
    hSp2.trans hSpEq, (cal12_of_rvCallee hCal2).trans hAt1.2.2.2.2.1, ?_⟩
  rw [← hGlue]
  let pTop' := (CryptoRegionV2.word spTop 4 topW').asSep
  let pDst' := (CryptoRegionV2.word dst nW sW).asSep
  change s2.mach.data.dmem =⋆ pTop' ⋆ pDst' ⋆ pSrc ⋆ frIn at hM2
  change s2.mach.data.dmem =⋆ (pLo ⋆ pTop') ⋆ pDst' ⋆ pSrc ⋆ fr
  exact sep_eq_vr (by dsimp only [frIn]; ac_rfl) hM2

private theorem vr_montMul {env : MmioEnv 32} (vc : VerifyRawScalarContracts env)
    {st0 s : MmioState 32} {spCal pOut pA pB pc0 retPc : BitVec 32} {calWords : Nat}
    {c0 c1 : CurveCal12} {calW outInit aW bW : Nat → BitVec 32} {M0 : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : VrTrace) (hChk : boot0CheckTrace tr) (hCal : 144 ≤ calWords)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hOutV : (CryptoRegionV2.word pOut 9 outInit).Valid) (hOutFit : pOut.toNat + 36 < 2 ^ 32)
    (hAV : (CryptoRegionV2.word pA 9 aW).Valid) (hBV : (CryptoRegionV2.word pB 9 bW).Valid)
    (hABnd : ∀ i < 9, (aW i).toNat < 2 ^ 29) (hBBnd : ∀ i < 9, (bW i).toNat < 2 ^ 29)
    (hProd : scalar29Val (fun i => aW i.val) * scalar29Val (fun i => bW i.val) < edL * 2 ^ 261)
    (hRetAl : retPc.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M0)
    (hEq : M0 = (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word pOut 9 outInit).asSep ⋆ (CryptoRegionV2.word pA 9 aW).asSep ⋆
      (CryptoRegionV2.word pB 9 bW).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ fr)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, (r.get .ra).eval))
      0x6000_e164#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (pOut, pA, pB, retPc)) :
    ∃ s' calW' outW, CurveAt env st0 s' retPc (spCal + BitVec.ofNat 32 (4 * calWords)) c1
      ((CryptoRegionV2.word spCal calWords calW').asSep ⋆
       (CryptoRegionV2.word pOut 9 outW).asSep ⋆ (CryptoRegionV2.word pA 9 aW).asSep ⋆
       (CryptoRegionV2.word pB 9 bW).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ fr) ∧
      (∀ i < 9, (outW i).toNat < 2 ^ 29) ∧ scalar29Val (fun i => outW i.val) < edL ∧
      (2 ^ 261 * scalar29Val (fun i => outW i.val)) % edL =
        (scalar29Val (fun i => aW i.val) * scalar29Val (fun i => bW i.val)) % edL := by
  let spF := spCal + BitVec.ofNat 32 (4 * calWords)
  obtain ⟨s1, r1, hAt1, hR1, hO1⟩ :=
    aluStep_curveAt tr hChk _ 0x6000_e164#32 spF c1 _ (hAt.reframe hEq) hRun
  obtain ⟨hPeel, hSpEq, hTopV, _, _⟩ := vr_cal_peel hCal calW hVCal hCalNW
  let spTop := spCal + BitVec.ofNat 32 (4 * (calWords - 144))
  let pLo := (CryptoRegionV2.word spCal (calWords - 144) calW).asSep
  let pTop := (CryptoRegionV2.word spTop 144 (fun i => calW (calWords - 144 + i))).asSep
  let pOutR := (CryptoRegionV2.word pOut 9 outInit).asSep
  let pAR := (CryptoRegionV2.word pA 9 aW).asSep
  let pBR := (CryptoRegionV2.word pB 9 bW).asSep
  let pL := (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep
  let frIn := pLo ⋆ fr
  have hM1 : s1.mach.data.dmem =⋆ pTop ⋆ pOutR ⋆ pAR ⋆ pBR ⋆ pL ⋆ frIn := by
    have hm := hAt1.2.2.2.2.2; rw [hPeel] at hm
    change s1.mach.data.dmem =⋆ (pLo ⋆ pTop) ⋆ pOutR ⋆ pAR ⋆ pBR ⋆ pL ⋆ fr at hm
    exact sep_eq_vr (by dsimp only [frIn]; ac_rfl) hm
  obtain ⟨k2, s2, topW', outW, hB2, hL2, hP2, hSp2, hCal2, hM2, hOB, hOLt, hOC⟩ :=
    vc.montMul s1 frIn spTop pOut pA pB (fun i => calW (calWords - 144 + i)) outInit aW bW retPc
      hAt1.2.2.1 (hAt1.2.2.2.1.trans hSpEq.symm)
      ((hR1 .a0).trans (congrArg Prod.fst hO1))
      ((hR1 .a1).trans (congrArg (fun x => x.2.1) hO1))
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.1) hO1))
      ((hR1 .ra).trans (congrArg (fun x => x.2.2.2) hO1))
      hRetAl hTopV hOutV hOutFit hAV hBV hABnd hBBnd hProd hM1
  obtain ⟨calW', hGlue⟩ := vr_cal_glue hCal (by omega) calW topW'
  refine ⟨s2, calW', outW, ⟨⟨_, hAt1.1.choose_spec.trans hB2⟩, hL2.trans hAt1.2.1, hP2,
    hSp2.trans hSpEq, (cal12_of_list12 hCal2).trans hAt1.2.2.2.2.1, ?_⟩, hOB, hOLt, hOC⟩
  rw [← hGlue]
  let pTop' := (CryptoRegionV2.word spTop 144 topW').asSep
  let pOut' := (CryptoRegionV2.word pOut 9 outW).asSep
  change s2.mach.data.dmem =⋆ pTop' ⋆ pOut' ⋆ pAR ⋆ pBR ⋆ pL ⋆ frIn at hM2
  change s2.mach.data.dmem =⋆ (pLo ⋆ pTop') ⋆ pOut' ⋆ pAR ⋆ pBR ⋆ pL ⋆ fr
  exact sep_eq_vr (by dsimp only [frIn]; ac_rfl) hM2

private theorem vr_subL {env : MmioEnv 32} (vc : VerifyRawScalarContracts env)
    {st0 s : MmioState 32} {spCal pOut pIn pc0 retPc : BitVec 32} {calWords : Nat}
    {c0 c1 : CurveCal12} {calW outInit inW : Nat → BitVec 32} {M0 : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : VrTrace) (hChk : boot0CheckTrace tr) (hCal : 24 ≤ calWords)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hOutV : (CryptoRegionV2.word pOut 9 outInit).Valid) (hOutFit : pOut.toNat + 36 < 2 ^ 32)
    (hInV : (CryptoRegionV2.word pIn 9 inW).Valid)
    (hInBnd : ∀ i < 9, (inW i).toNat < 2 ^ 29) (hRetAl : retPc.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M0)
    (hEq : M0 = (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word pOut 9 outInit).asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ fr)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .ra).eval))
      0x6000_df36#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (pOut, pIn, retPc)) :
    ∃ s' c2 calW' outW, CurveAt env st0 s' retPc (spCal + BitVec.ofNat 32 (4 * calWords)) c2
      ((CryptoRegionV2.word spCal calWords calW').asSep ⋆
       (CryptoRegionV2.word pOut 9 outW).asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ fr) ∧
      c2.s2 = c1.s2 ∧ c2.s3 = c1.s3 ∧
      (∀ i < 9, (outW i).toNat < 2 ^ 29) ∧
      scalar29Val (fun i => outW i.val) =
        if scalar29Val (fun i => inW i.val) < edL then scalar29Val (fun i => inW i.val)
        else scalar29Val (fun i => inW i.val) - edL := by
  let spF := spCal + BitVec.ofNat 32 (4 * calWords)
  obtain ⟨s1, r1, hAt1, hR1, hO1⟩ :=
    aluStep_curveAt tr hChk _ 0x6000_df36#32 spF c1 _ (hAt.reframe hEq) hRun
  obtain ⟨hPeel, hSpEq, hTopV, _, _⟩ := vr_cal_peel hCal calW hVCal hCalNW
  let spTop := spCal + BitVec.ofNat 32 (4 * (calWords - 24))
  let pLo := (CryptoRegionV2.word spCal (calWords - 24) calW).asSep
  let pTop := (CryptoRegionV2.word spTop 24 (fun i => calW (calWords - 24 + i))).asSep
  let pO := (CryptoRegionV2.word pOut 9 outInit).asSep
  let pI := (CryptoRegionV2.word pIn 9 inW).asSep
  let pL := (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep
  let frIn := pLo ⋆ fr
  have hM1 : s1.mach.data.dmem =⋆ pTop ⋆ pO ⋆ pI ⋆ pL ⋆ frIn := by
    have hm := hAt1.2.2.2.2.2; rw [hPeel] at hm
    change s1.mach.data.dmem =⋆ (pLo ⋆ pTop) ⋆ pO ⋆ pI ⋆ pL ⋆ fr at hm
    exact sep_eq_vr (by dsimp only [frIn]; ac_rfl) hm
  obtain ⟨k2, s2, topW', outW, hB2, hL2, hP2, hSp2, hCal2, hM2, hOB, hOSub⟩ :=
    vc.subL s1 frIn spTop pOut pIn retPc (fun i => calW (calWords - 24 + i)) outInit inW
      hAt1.2.2.1 (hAt1.2.2.2.1.trans hSpEq.symm)
      ((hR1 .a0).trans (congrArg Prod.fst hO1))
      ((hR1 .a1).trans (congrArg (fun x => x.2.1) hO1))
      ((hR1 .ra).trans (congrArg (fun x => x.2.2) hO1))
      hRetAl hTopV hOutV hOutFit hInV hInBnd hM1
  obtain ⟨calW', hGlue⟩ := vr_cal_glue hCal (by omega) calW topW'
  refine ⟨s2, cal12OfRf s2.mach.data.regs, calW', outW,
    ⟨⟨_, hAt1.1.choose_spec.trans hB2⟩, hL2.trans hAt1.2.1, hP2, hSp2.trans hSpEq, rfl, ?_⟩,
    (hCal2 .s2 (by simp)).trans (congrArg CurveCal12.s2 hAt1.2.2.2.2.1),
    (hCal2 .s3 (by simp)).trans (congrArg CurveCal12.s3 hAt1.2.2.2.2.1), hOB, hOSub⟩
  rw [← hGlue]
  let pTop' := (CryptoRegionV2.word spTop 24 topW').asSep
  let pO' := (CryptoRegionV2.word pOut 9 outW).asSep
  change s2.mach.data.dmem =⋆ pTop' ⋆ pO' ⋆ pI ⋆ pL ⋆ frIn at hM2
  change s2.mach.data.dmem =⋆ (pLo ⋆ pTop') ⋆ pO' ⋆ pI ⋆ pL ⋆ fr
  exact sep_eq_vr (by dsimp only [frIn]; ac_rfl) hM2

private theorem vr_toBytes {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pOut pIn pc0 retPc : BitVec 32} {calWords : Nat} {c0 c1 : CurveCal12}
    {calW inW : Nat → BitVec 32} {outInit : Nat → UInt8} {M0 : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : VrTrace) (hChk : boot0CheckTrace tr) (hCal : 8 ≤ calWords)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hOutNW : pOut.toNat + 32 ≤ 2 ^ 32) (hInV : (CryptoRegionV2.word pIn 9 inW).Valid)
    (hBnd : ∀ i < 8, (inW i).toNat < 2 ^ 29) (hBnd8 : (inW 8).toNat < 2 ^ 24)
    (hRetAl : retPc.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M0)
    (hEq : M0 = (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆ fr)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .ra).eval))
      PC_SCALAR29_TO_BYTES (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (pOut, pIn, retPc)) :
    ∃ s' c2 calW' outB, CurveAt env st0 s' retPc (spCal + BitVec.ofNat 32 (4 * calWords)) c2
      ((CryptoRegionV2.word spCal calWords calW').asSep ⋆
       (CryptoRegionV2.byte pOut 32 outB).asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆ fr) ∧
      c2.s2 = c1.s2 ∧ c2.s3 = c1.s3 ∧
      leBytesToNat ((List.range 32).map outB) = scalar29Val (fun i => inW i.val) := by
  let spF := spCal + BitVec.ofNat 32 (4 * calWords)
  obtain ⟨s1, r1, hAt1, hR1, hO1⟩ :=
    aluStep_curveAt tr hChk _ PC_SCALAR29_TO_BYTES spF c1 _ (hAt.reframe hEq) hRun
  obtain ⟨hPeel, hSpEq, hTopV, _, _⟩ := vr_cal_peel hCal calW hVCal hCalNW
  let spTop := spCal + BitVec.ofNat 32 (4 * (calWords - 8))
  let pLo := (CryptoRegionV2.word spCal (calWords - 8) calW).asSep
  let pTop := (CryptoRegionV2.word spTop 8 (fun i => calW (calWords - 8 + i))).asSep
  let pO := (CryptoRegionV2.byte pOut 32 outInit).asSep
  let pI := (CryptoRegionV2.word pIn 9 inW).asSep
  let frIn := pLo ⋆ fr
  have hM1 : (CryptoMem.mk (.word spTop 8 (fun i => calW (calWords - 8 + i)))
      (.byte pOut 32 outInit) (.word pIn 9 inW)).Matches frIn s1.mach.data.dmem := by
    refine ⟨hTopV, hOutNW, hInV, ?_⟩
    have hm := hAt1.2.2.2.2.2; rw [hPeel] at hm
    change s1.mach.data.dmem =⋆ (pLo ⋆ pTop) ⋆ pO ⋆ pI ⋆ fr at hm
    change s1.mach.data.dmem =⋆ pTop ⋆ pO ⋆ pI ⋆ frIn
    exact sep_eq_vr (by dsimp only [frIn]; ac_rfl) hm
  obtain ⟨s2, topW', outB, hB2, hL2, hP2, hSp2, hCal2, hM2, hVal⟩ :=
    bao1xBoot0_scalar29_to_bytes_correct env s1 frIn spTop pOut pIn
      (fun i => calW (calWords - 8 + i)) outInit inW retPc hAt1.2.2.1
      (hAt1.2.2.2.1.trans hSpEq.symm)
      ((hR1 .a0).trans (congrArg Prod.fst hO1))
      ((hR1 .a1).trans (congrArg (fun x => x.2.1) hO1))
      ((hR1 .ra).trans (congrArg (fun x => x.2.2) hO1))
      hRetAl hBnd hBnd8 hM1
  obtain ⟨calW', hGlue⟩ := vr_cal_glue hCal (by omega) calW topW'
  refine ⟨s2, cal12OfRf s2.mach.data.regs, calW', outB,
    ⟨⟨_, hAt1.1.choose_spec.trans hB2⟩, hL2.trans hAt1.2.1, hP2, hSp2.trans hSpEq, rfl, ?_⟩,
    (hCal2 .s2 (by simp)).trans (congrArg CurveCal12.s2 hAt1.2.2.2.2.1),
    (hCal2 .s3 (by simp)).trans (congrArg CurveCal12.s3 hAt1.2.2.2.2.1), hVal⟩
  rw [← hGlue]
  let pTop' := (CryptoRegionV2.word spTop 8 topW').asSep
  let pO' := (CryptoRegionV2.byte pOut 32 outB).asSep
  have hm2 : s2.mach.data.dmem =⋆ pTop' ⋆ pO' ⋆ pI ⋆ frIn := hM2.2.2.2
  change s2.mach.data.dmem =⋆ (pLo ⋆ pTop') ⋆ pO' ⋆ pI ⋆ fr
  exact sep_eq_vr (by dsimp only [frIn]; ac_rfl) hm2

theorem vr_feNeg {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pA pc0 retPc : BitVec 32} {calWords : Nat} {c0 c1 : CurveCal12}
    {calW aW : Nat → BitVec 32} {M0 : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : VrTrace) (hChk : boot0CheckTrace tr) (hCal : 40 ≤ calWords)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hVA : (CryptoRegionV2.word pA 10 aW).Valid) (hANW : pA.toNat + 40 < 2 ^ 32)
    (hABnd : ∀ i < 10, (aW i).toNat < 2 ^ 27) (hRetAl : retPc.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M0)
    (hEq : M0 = (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ fr)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .a0).eval, (r.get .ra).eval))
      PC_FE2625_NEG (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (pA, retPc)) :
    ∃ s' calW' outW, CurveAt env st0 s' retPc (spCal + BitVec.ofNat 32 (4 * calWords)) c1
      ((CryptoRegionV2.word spCal calWords calW').asSep ⋆
       (CryptoRegionV2.word pA 10 outW).asSep ⋆ fr) ∧
      feVal outW % p25519 = feNeg (feVal aW) ∧ Fe2625Bnd (2 ^ 26) outW := by
  let spF := spCal + BitVec.ofNat 32 (4 * calWords)
  obtain ⟨s1, r1, hAt1, hR1, hO1⟩ :=
    aluStep_curveAt tr hChk _ PC_FE2625_NEG spF c1 _ (hAt.reframe hEq) hRun
  obtain ⟨hPeel, hSpEq, hTopV, _, hTopNW⟩ := vr_cal_peel hCal calW hVCal hCalNW
  let spTop := spCal + BitVec.ofNat 32 (4 * (calWords - 40))
  let pLo := (CryptoRegionV2.word spCal (calWords - 40) calW).asSep
  let pTop := (CryptoRegionV2.word spTop 40 (fun i => calW (calWords - 40 + i))).asSep
  let pA0 := (CryptoRegionV2.word pA 10 aW).asSep
  let frIn := pLo ⋆ fr
  have hM1 : s1.mach.data.dmem =⋆ pTop ⋆ pA0 ⋆ frIn := by
    have hm := hAt1.2.2.2.2.2; rw [hPeel] at hm
    change s1.mach.data.dmem =⋆ (pLo ⋆ pTop) ⋆ pA0 ⋆ fr at hm
    exact sep_eq_vr (by dsimp only [frIn]; ac_rfl) hm
  obtain ⟨k2, s2, topW', outW, hB2, hL2, hP2, hSp2, hCal2, hM2, hMod, hTight⟩ :=
    fe2625_neg_v2 env s1 frIn spTop pA retPc (fun i => calW (calWords - 40 + i)) aW hAt1.2.2.1
      (hAt1.2.2.2.1.trans hSpEq.symm)
      ((hR1 .a0).trans (congrArg Prod.fst hO1))
      ((hR1 .ra).trans (congrArg Prod.snd hO1))
      hRetAl hTopV hVA hANW hTopNW hABnd hM1
  obtain ⟨calW', hGlue⟩ := vr_cal_glue hCal (by omega) calW topW'
  refine ⟨s2, calW', outW, ⟨⟨_, hAt1.1.choose_spec.trans hB2⟩, hL2.trans hAt1.2.1, hP2,
    hSp2.trans hSpEq, (cal12_of_rvCallee hCal2).trans hAt1.2.2.2.2.1, ?_⟩, hMod, fun i hi => by
      have ht := hTight ⟨i, hi⟩; dsimp only [Fe2625TightBound] at ht; split at ht <;> omega⟩
  rw [← hGlue]
  let pTop' := (CryptoRegionV2.word spTop 40 topW').asSep
  let pA' := (CryptoRegionV2.word pA 10 outW).asSep
  change s2.mach.data.dmem =⋆ pTop' ⋆ pA' ⋆ frIn at hM2
  change s2.mach.data.dmem =⋆ (pLo ⋆ pTop') ⋆ pA' ⋆ fr
  exact sep_eq_vr (by dsimp only [frIn]; ac_rfl) hM2

theorem vr_naf5 {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pOut pSc pc0 retPc : BitVec 32} {calWords : Nat} {c0 c1 : CurveCal12}
    {calW : Nat → BitVec 32} {outInit sB : Nat → UInt8} {M0 : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : VrTrace) (hChk : boot0CheckTrace tr) (hCal : 88 ≤ calWords)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hOutAl : pOut.toNat % 4 = 0) (hOutNW : pOut.toNat + 256 < 2 ^ 32)
    (hScAl : pSc.toNat % 4 = 0) (hScNW : pSc.toNat + 32 < 2 ^ 32)
    (hSBnd : leBytesToNat ((List.range 32).map sB) < 2 ^ 255)
    (hRetAl : retPc.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M0)
    (hEq : M0 = (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.byte pOut 256 outInit).asSep ⋆ (CryptoRegionV2.byte pSc 32 sB).asSep ⋆ fr)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .ra).eval))
      PC_SCALAR_NAF5 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (pOut, pSc, retPc)) :
    ∃ s' calW' nafOut, CurveAt env st0 s' retPc (spCal + BitVec.ofNat 32 (4 * calWords)) c1
      ((CryptoRegionV2.word spCal calWords calW').asSep ⋆
       (CryptoRegionV2.byte pOut 256 nafOut).asSep ⋆ (CryptoRegionV2.byte pSc 32 sB).asSep ⋆ fr) ∧
      (∀ j < 256, naf5ValidDigit (nafOut j)) ∧
      nafSum nafOut = (leBytesToNat ((List.range 32).map sB) : Int) := by
  let spF := spCal + BitVec.ofNat 32 (4 * calWords)
  obtain ⟨s1, r1, hAt1, hR1, hO1⟩ :=
    aluStep_curveAt tr hChk _ PC_SCALAR_NAF5 spF c1 _ (hAt.reframe hEq) hRun
  obtain ⟨hPeel, hSpEq, hTopV, _, _⟩ := vr_cal_peel (k := 84) (by omega) calW hVCal hCalNW
  let calLo := calWords - 84
  have hAddC : calLo + 84 = calWords := by omega
  have hVLo : (CryptoRegionV2.word spCal calLo calW).Valid :=
    ⟨hVCal.1, by have := hVCal.2; omega⟩
  have hLoNW : spCal.toNat + 4 * calLo < 2 ^ 32 := by dsimp only [calLo]; omega
  let pLo := (CryptoRegionV2.word spCal calLo calW).asSep
  let pTop := (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calLo)) 84
    (fun i => calW (calLo + i))).asSep
  let pO := (CryptoRegionV2.byte pOut 256 outInit).asSep
  let pS := (CryptoRegionV2.byte pSc 32 sB).asSep
  have hM1 : s1.mach.data.dmem =⋆ pLo ⋆ pTop ⋆ pO ⋆ pS ⋆ fr := by
    have hm := hAt1.2.2.2.2.2; rw [hPeel] at hm
    change s1.mach.data.dmem =⋆ (pLo ⋆ pTop) ⋆ pO ⋆ pS ⋆ fr at hm
    exact sep_eq_vr (by ac_rfl) hm
  obtain ⟨k2, s2, loW', topW', nafOut, hB2, hL2, hP2, hSp2, hCal2, hM2, hDig, hSum⟩ :=
    bao1xBoot0_scalar_naf5_correct env calLo (by omega) s1 fr spCal pOut pSc calW
      (fun i => calW (calLo + i)) outInit sB retPc hAt1.2.2.1
      (by rw [hAt1.2.2.2.1, hAddC])
      ((hR1 .a0).trans (congrArg Prod.fst hO1))
      ((hR1 .a1).trans (congrArg (fun x => x.2.1) hO1))
      ((hR1 .ra).trans (congrArg (fun x => x.2.2) hO1))
      hRetAl hVLo hLoNW hTopV hOutAl hOutNW hScAl hScNW hSBnd hM1
  obtain ⟨calW', hGlue⟩ :=
    vr_cal_glue (calWords := calWords) (k := 84) (by omega) (by omega) loW' topW'
  refine ⟨s2, calW', nafOut, ⟨⟨_, hAt1.1.choose_spec.trans hB2⟩, hL2.trans hAt1.2.1, hP2,
    by rw [hSp2, hAddC], (cal12_of_curveCallee hCal2).trans hAt1.2.2.2.2.1, ?_⟩, hDig, hSum⟩
  rw [← hGlue]
  let pLo' := (CryptoRegionV2.word spCal calLo loW').asSep
  let pTop' := (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calLo)) 84 topW').asSep
  let pO' := (CryptoRegionV2.byte pOut 256 nafOut).asSep
  change s2.mach.data.dmem =⋆ pLo' ⋆ pTop' ⋆ pO' ⋆ pS ⋆ fr at hM2
  change s2.mach.data.dmem =⋆ (pLo' ⋆ pTop') ⋆ pO' ⋆ pS ⋆ fr
  exact sep_eq_vr (by ac_rfl) hM2

theorem vr_nafTable {env : MmioEnv 32} (vc : VerifyRawScalarContracts env)
    {st0 s : MmioState 32} {spCal pOut pP pc0 retPc : BitVec 32} {calWords : Nat}
    {c0 c1 : CurveCal12} {calW outInit xW yW zW tW : Nat → BitVec 32} {M0 : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : VrTrace) (hChk : boot0CheckTrace tr)
    (hCal : vc.cb.memcpyStack + 584 ≤ calWords ∧ vc.cb.subStack + 584 ≤ calWords ∧
            808 ≤ calWords ∧ vc.asExt.stackWords + 488 ≤ calWords)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hOutAl : pOut.toNat % 4 = 0) (hOutNW : pOut.toNat + 1280 < 2 ^ 32)
    (hVP : ExtPointValid pP) (_hPNW : pP.toNat + 160 < 2 ^ 32)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW)
    (hBZ : Fe2625Bnd (2 ^ 26) zW) (hBT : Fe2625Bnd (2 ^ 26) tW)
    (hRetAl : retPc.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M0)
    (hEq : M0 = (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word pOut 320 outInit).asSep ⋆ ExtPointRegion pP xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .ra).eval))
      PC_NAF_TABLE5_FROM (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (pOut, pP, retPc)) :
    ∃ s' calW' outW, CurveAt env st0 s' retPc (spCal + BitVec.ofNat 32 (4 * calWords)) c1
      ((CryptoRegionV2.word spCal calWords calW').asSep ⋆
       (CryptoRegionV2.word pOut 320 outW).asSep ⋆ ExtPointRegion pP xW yW zW tW ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr) ∧
      (∀ j < 8, NafTable5EntryOk ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩ outW j) := by
  let spF := spCal + BitVec.ofNat 32 (4 * calWords)
  obtain ⟨s1, r1, hAt1, hR1, hO1⟩ :=
    aluStep_curveAt tr hChk _ PC_NAF_TABLE5_FROM spF c1 _ (hAt.reframe hEq) hRun
  obtain ⟨hPeel, _, _, hTopAl, hTopNW⟩ := vr_cal_peel (k := 488) (by omega) calW hVCal hCalNW
  let calLo := calWords - 488
  have hAddC : calLo + 488 = calWords := by omega
  have hVLo : (CryptoRegionV2.word spCal calLo calW).Valid :=
    ⟨hVCal.1, by have := hVCal.2; omega⟩
  have hLoNW : spCal.toNat + 4 * calLo < 2 ^ 32 := by dsimp only [calLo]; omega
  let pLo := (CryptoRegionV2.word spCal calLo calW).asSep
  let pTop := (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calLo)) 488
    (fun i => calW (calLo + i))).asSep
  let pO := (CryptoRegionV2.word pOut 320 outInit).asSep
  let pE := ExtPointRegion pP xW yW zW tW
  let pD2 := (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep
  have hM1 : s1.mach.data.dmem =⋆ pLo ⋆ pTop ⋆ pO ⋆ pE ⋆ pD2 ⋆ fr := by
    have hm := hAt1.2.2.2.2.2; rw [hPeel] at hm
    change s1.mach.data.dmem =⋆ (pLo ⋆ pTop) ⋆ pO ⋆ pE ⋆ pD2 ⋆ fr at hm
    exact sep_eq_vr (by ac_rfl) hm
  obtain ⟨k2, s2, loW', topW', outW, hB2, hL2, hP2, hSp2, hCal2, hM2, hTbl⟩ :=
    bao1xBoot0_naf_table5_from_correct env vc.cb vc.asExt calLo
      ⟨by omega, by omega, by omega, by omega⟩ s1 fr spCal pOut pP calW
      (fun i => calW (calLo + i)) outInit xW yW zW tW retPc hAt1.2.2.1
      (by rw [hAt1.2.2.2.1, hAddC])
      ((hR1 .a0).trans (congrArg Prod.fst hO1))
      ((hR1 .a1).trans (congrArg (fun x => x.2.1) hO1))
      ((hR1 .ra).trans (congrArg (fun x => x.2.2) hO1))
      hRetAl ⟨hVLo.1, hLoNW⟩ ⟨hTopAl, hTopNW⟩ ⟨hOutAl, hOutNW⟩ hVP hBX hBY hBZ hBT hM1
  obtain ⟨calW', hGlue⟩ :=
    vr_cal_glue (calWords := calWords) (k := 488) (by omega) (by omega) loW' topW'
  refine ⟨s2, calW', outW, ⟨⟨_, hAt1.1.choose_spec.trans hB2⟩, hL2.trans hAt1.2.1, hP2,
    by rw [hSp2, hAddC], (cal12_of_curveCallee hCal2).trans hAt1.2.2.2.2.1, ?_⟩, hTbl⟩
  rw [← hGlue]
  let pLo' := (CryptoRegionV2.word spCal calLo loW').asSep
  let pTop' := (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calLo)) 488 topW').asSep
  let pO' := (CryptoRegionV2.word pOut 320 outW).asSep
  change s2.mach.data.dmem =⋆ pLo' ⋆ pTop' ⋆ pO' ⋆ pE ⋆ pD2 ⋆ fr at hM2
  change s2.mach.data.dmem =⋆ (pLo' ⋆ pTop') ⋆ pO' ⋆ pE ⋆ pD2 ⋆ fr
  exact sep_eq_vr (by ac_rfl) hM2


/-! ## 4. Segment B1 (`0x6001_311a..0x6001_32de`): 64-Byte Unpack → `(lo, hi)` `Scalar29` -/

private theorem nat_or_add_shift_vr {a b s : Nat} (ha : a < 2 ^ s) :
    (b * 2 ^ s ||| a) = a + b * 2 ^ s := by
  have hAnd : (b * 2 ^ s) &&& a = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < s
    · rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬(s ≤ i) by omega]
    · have ha0 : a.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [ha0]
  have hOr : ∀ x y : Nat, x &&& y = 0 → (x ||| y) = x + y := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro y h0
      by_cases hx : x = 0
      · subst hx; simp
      · have hMod : x % 2 = 0 ∨ y % 2 = 0 := by
          have hb := congrArg (fun n => n.testBit 0) h0
          rw [Nat.testBit_and, Nat.zero_testBit] at hb; simp only [Nat.testBit_zero] at hb
          rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2
          · exact Or.inl hx2
          · rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2
            · exact Or.inr hy2
            · simp [hx2, hy2] at hb
        have hDiv2 : ∀ (n i : Nat), (n / 2).testBit i = n.testBit (i + 1) := fun n i => by
          rw [show n / 2 = n / 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow,
              Nat.testBit_shiftRight, Nat.add_comm]
        have hDiv : (x / 2) &&& (y / 2) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have hb := congrArg (fun n => n.testBit (i + 1)) h0
          rw [Nat.testBit_and, Nat.zero_testBit] at hb ⊢
          rw [hDiv2 x i, hDiv2 y i]; exact hb
        have hRec := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2) hDiv
        have hOrDiv : (x ||| y) / 2 = (x / 2) ||| (y / 2) := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [hDiv2 (x ||| y) i, Nat.testBit_or, Nat.testBit_or, hDiv2 x i, hDiv2 y i]
        have hOrMod : (x ||| y) % 2 = x % 2 + y % 2 := by
          have hb : (x ||| y).testBit 0 = (x.testBit 0 || y.testBit 0) := Nat.testBit_or x y 0
          simp only [Nat.testBit_zero] at hb
          rcases Nat.mod_two_eq_zero_or_one (x ||| y) with hxy | hxy <;>
            rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
            rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;> simp_all
        have hS1 := Nat.div_add_mod (x ||| y) 2
        have hS2 := Nat.div_add_mod x 2
        have hS3 := Nat.div_add_mod y 2
        omega
  rw [hOr _ _ hAnd, Nat.add_comm]

private theorem bv32_leBytesToWord_or (b : Nat → UInt8) (j : Nat) :
    (((0#32 ||| ((b (4 * j)).toBitVec.zeroExtend 32 <<< (0#32 : BitVec 32).toNat)) |||
      ((b (4 * j + 1)).toBitVec.zeroExtend 32 <<< (8#32 : BitVec 32).toNat)) |||
      ((b (4 * j + 2)).toBitVec.zeroExtend 32 <<< (16#32 : BitVec 32).toNat)) |||
      ((b (4 * j + 3)).toBitVec.zeroExtend 32 <<< (24#32 : BitVec 32).toNat) =
      leBytesToWord b j := by
  have hz : ∀ x : UInt8, (x.toBitVec.zeroExtend 32).toNat = x.toNat := fun x => by
    change (x.toBitVec.setWidth 32).toNat = x.toBitVec.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.toBitVec.isLt (by decide))]
  have hsh : ∀ (x : UInt8) (k : Nat), k ≤ 24 →
      (x.toBitVec.zeroExtend 32 <<< k).toNat = x.toNat * 2 ^ k := fun x k hk => by
    rw [BitVec.toNat_shiftLeft, hz, Nat.shiftLeft_eq]
    have hx := x.toNat_lt
    have hk2 : 2 ^ 8 * 2 ^ k ≤ 2 ^ 32 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)) hk2)
  have h0 := (b (4 * j)).toNat_lt; have h1 := (b (4 * j + 1)).toNat_lt
  have h2 := (b (4 * j + 2)).toNat_lt; have h3 := (b (4 * j + 3)).toNat_lt
  apply BitVec.eq_of_toNat_eq; unfold leBytesToWord
  rw [show (0#32 : BitVec 32).toNat = 0 from rfl, show (8#32 : BitVec 32).toNat = 8 from rfl,
      show (16#32 : BitVec 32).toNat = 16 from rfl, show (24#32 : BitVec 32).toNat = 24 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.zero_or, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or,
      hsh _ 0 (by decide), hsh _ 8 (by decide), hsh _ 16 (by decide), hsh _ 24 (by decide)]
  rw [Nat.or_comm _ ((b (4 * j + 1)).toNat * 2 ^ 8),
      nat_or_add_shift_vr (s := 8) (by omega),
      Nat.or_comm _ ((b (4 * j + 2)).toNat * 2 ^ 16),
      nat_or_add_shift_vr (s := 16) (by omega),
      Nat.or_comm _ ((b (4 * j + 3)).toNat * 2 ^ 24),
      nat_or_add_shift_vr (s := 24) (by omega)]
  omega

/-- Single inner iteration (`0x6001_3144..0x6001_3152` + `BNE`) of the 16×4 unpack loop. -/
private theorem vr_unpack_inner_step {env : MmioEnv 32} {spF s2V s7V acc : BitVec 32}
    {k t : Nat} {wK : Nat → BitVec 32} {hB : Nat → UInt8} (fr : Mem 32 → Prop)
    (hk : k < 16) (ht : t < 4) (stIn : MmioState 32)
    (hPi : stIn.mach.pc = pc64 0x60013144#32)
    (hSpi : stIn.mach.data.regs.get .sp = spF) (hS2i : stIn.mach.data.regs.get .s2 = s2V)
    (hS3i : stIn.mach.data.regs.get .s3 = spF + 1136#32)
    (hS7i : stIn.mach.data.regs.get .s7 = s7V)
    (hS1i : stIn.mach.data.regs.get .s1 = (spF + 3976#32) + BitVec.ofNat 32 (4 * k))
    (hA0i : stIn.mach.data.regs.get .a0 = BitVec.ofNat 32 k)
    (hA1i : stIn.mach.data.regs.get .a1 = 32#32)
    (hA6i : stIn.mach.data.regs.get .a6 = 16#32)
    (hA4i : stIn.mach.data.regs.get .a4 = (spF + 1136#32) + BitVec.ofNat 32 (4 * k))
    (hA3i : stIn.mach.data.regs.get .a3 = BitVec.ofNat 32 (8 * t))
    (hA5i : stIn.mach.data.regs.get .a5 = acc)
    (hS0i : stIn.mach.data.regs.get .s0 = (spF + 3976#32) + BitVec.ofNat 32 (4 * k + t))
    (hMi : (CryptoMemV2.mk (.word (spF + 1136#32) 16 wK) (.byte (spF + 3976#32) 64 hB)
      .empty .empty .empty .empty).Matches fr stIn.mach.data.dmem) :
    ∃ (n : Nat) (stIn' : MmioState 32), Boot0Steps env n stIn stIn' ∧
      stIn'.mmioLog = stIn.mmioLog ∧
      stIn'.mach.pc = pc64 (if t + 1 < 4 then 0x60013144#32 else 0x60013156#32) ∧
      stIn'.mach.data.regs.get .sp = spF ∧ stIn'.mach.data.regs.get .s2 = s2V ∧
      stIn'.mach.data.regs.get .s3 = spF + 1136#32 ∧ stIn'.mach.data.regs.get .s7 = s7V ∧
      stIn'.mach.data.regs.get .s1 = (spF + 3976#32) + BitVec.ofNat 32 (4 * k) ∧
      stIn'.mach.data.regs.get .a0 = BitVec.ofNat 32 k ∧
      stIn'.mach.data.regs.get .a1 = 32#32 ∧ stIn'.mach.data.regs.get .a6 = 16#32 ∧
      stIn'.mach.data.regs.get .a4 = (spF + 1136#32) + BitVec.ofNat 32 (4 * k) ∧
      stIn'.mach.data.regs.get .a3 = BitVec.ofNat 32 (8 * (t + 1)) ∧
      stIn'.mach.data.regs.get .a5 =
        (acc ||| ((hB (4 * k + t)).toBitVec.zeroExtend 32 <<<
          (BitVec.ofNat 32 (8 * t)).toNat)) ∧
      stIn'.mach.data.regs.get .s0 = (spF + 3976#32) + BitVec.ofNat 32 (4 * k + (t + 1)) ∧
      (CryptoMemV2.mk (.word (spF + 1136#32) 16 wK) (.byte (spF + 3976#32) 64 hB)
        .empty .empty .empty .empty).Matches fr stIn'.mach.data.dmem := by
  have hT := chk_bc_b1; have hB_br := chk_bc_br
  let mU : CryptoMemV2 :=
    ⟨.word (spF + 1136#32) 16 wK, .byte (spF + 3976#32) 64 hB, .empty, .empty, .empty, .empty⟩
  let rf := stIn.mach.data.regs
  let rI : CryptoRegsV2 :=
    ⟨⟨⟨.val 0#32, .val rf.X1, .val spF, .val rf.X3⟩,
      ⟨.val rf.X4, .val rf.X5, .val rf.X6, .val rf.X7⟩,
      ⟨.ptr 1 (spF + 3976#32) (BitVec.ofNat 32 (4 * k + t)),
       .val ((spF + 3976#32) + BitVec.ofNat 32 (4 * k)),
       .val (BitVec.ofNat 32 k), .val 32#32⟩,
      ⟨.val rf.X12, .val (BitVec.ofNat 32 (8 * t)),
       .val ((spF + 1136#32) + BitVec.ofNat 32 (4 * k)), .val acc⟩⟩,
     ⟨⟨.val 16#32, .val rf.X17, .val s2V, .val (spF + 1136#32)⟩,
      ⟨.val rf.X20, .val rf.X21, .val rf.X22, .val s7V⟩,
      ⟨.val rf.X24, .val rf.X25, .val rf.X26, .val rf.X27⟩,
      ⟨.val rf.X28, .val rf.X29, .val rf.X30, .val rf.X31⟩⟩⟩
  have hAgI : rI.agrees mU rf := by
    intro r; cases r <;> dsimp only [rI, CryptoRegsV2.get, RBank16.get, RQuad.get, RVal.eval,
      RVal.Valid, mU, CryptoMemV2.baseOf, CryptoRegionV2.base]
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hSpi, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hS0i, rfl⟩
    · exact ⟨hS1i, trivial⟩
    · exact ⟨hA0i, trivial⟩
    · exact ⟨hA1i, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hA3i, trivial⟩
    · exact ⟨hA4i, trivial⟩
    · exact ⟨hA5i, trivial⟩
    · exact ⟨hA6i, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hS2i, trivial⟩
    · exact ⟨hS3i, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hS7i, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
  have hKtNat : (BitVec.ofNat 32 (4 * k + t)).toNat = 4 * k + t := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hLbu := symV2_lbu0_byte 4 .a2 .s0 0x60013144#32 (spF + 3976#32) 1 64 hB
    (BitVec.ofNat 32 (4 * k + t)) rI mU rfl rfl (by rw [hKtNat]; omega)
  rw [hKtNat] at hLbu
  let bV := (hB (4 * k + t)).toBitVec.zeroExtend 32
  let rI1 := rI.set .a2 (.val bV)
  let rI2 := rI1.set .s0 (.ptr 1 (spF + 3976#32) (BitVec.ofNat 32 (4 * k + t) + 1#32))
  let rI3 := rI2.set .a2 (.val (bV <<< ((BitVec.ofNat 32 (8 * t)).toNat % 32)))
  let rI4 := rI3.set .a3 (.val (BitVec.ofNat 32 (8 * t) + 8#32))
  let rI5 := rI4.set .a5 (.val (acc ||| (bV <<< ((BitVec.ofNat 32 (8 * t)).toNat % 32))))
  have hRunI : cryptoSymTraceV2 tr_b_lp_in ⟨0x60013144#32, rI, mU⟩ =
      some ⟨0x60013152#32, rI5, mU⟩ :=
    symV2_cons rfl hLbu (symV2_cons rfl (symV2_addi_ptr 2 .s0 .s0 1 0x60013148#32
      (spF + 3976#32) (BitVec.ofNat 32 (4 * k + t)) 1 rI1 mU rfl)
      (symV2_cons rfl rfl (symV2_cons rfl rfl (symV2_cons rfl rfl rfl))))
  obtain ⟨w1, hBw1, hLw1, ⟨hPw1, hRw1, hMw1⟩⟩ :=
    cryptoSymTraceV2_sound env tr_b_lp_in hT.2.2.2.1 ⟨hPi, hAgI, hMi⟩ hRunI
  have hPw1' : w1.mach.pc = pc64 0x60013152#32 := hPw1
  obtain ⟨w2, hBr, hLw2, hPw2, hRw2, hDw2⟩ := boot0Step_bne env hPw1' hB_br.1 (by decide)
  have hShM : (BitVec.ofNat 32 (8 * t)).toNat % 32 = (BitVec.ofNat 32 (8 * t)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hA3e : BitVec.ofNat 32 (8 * t) + 8#32 = BitVec.ofNat 32 (8 * (t + 1)) := by
    rw [show (8#32 : BitVec 32) = BitVec.ofNat 32 8 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 32) (by omega)
  have hS0e : BitVec.ofNat 32 (4 * k + t) + 1#32 = BitVec.ofNat 32 (4 * k + (t + 1)) := by
    rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 32) (by omega)
  have hBrEq : (w1.mach.data.regs.get .a3 != w1.mach.data.regs.get .a1) =
      decide (t + 1 < 4) := by
    rw [(hRw1 .a3).1, (hRw1 .a1).1]; change (BitVec.ofNat 32 (8 * t) + 8#32 != 32#32) = _
    rw [hA3e]; simp only [bne]
    by_cases hlt : t + 1 < 4
    · have hne : BitVec.ofNat 32 (8 * (t + 1)) ≠ 32#32 := fun heq => by
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
      simp [hlt, hne]
    · have heq : BitVec.ofNat 32 (8 * (t + 1)) = 32#32 := by
        have ht3 : t = 3 := by omega
        subst ht3; rfl
      simp [hlt, heq]
  rw [hBrEq] at hPw2
  refine ⟨_, w2, hBw1.trans (boot0Steps_one hBr), hLw2.trans hLw1, ?_,
    hRw2 ▸ (hRw1 .sp).1, hRw2 ▸ (hRw1 .s2).1, hRw2 ▸ (hRw1 .s3).1, hRw2 ▸ (hRw1 .s7).1,
    hRw2 ▸ (hRw1 .s1).1, hRw2 ▸ (hRw1 .a0).1, hRw2 ▸ (hRw1 .a1).1, hRw2 ▸ (hRw1 .a6).1,
    hRw2 ▸ (hRw1 .a4).1, hRw2 ▸ (hRw1 .a3).1.trans hA3e,
    hRw2 ▸ (hRw1 .a5).1.trans (by
      change acc ||| (bV <<< ((BitVec.ofNat 32 (8 * t)).toNat % 32)) = _; rw [hShM]),
    hRw2 ▸ (hRw1 .s0).1.trans (by
      change (spF + 3976#32) + (BitVec.ofNat 32 (4 * k + t) + 1#32) = _; rw [hS0e]),
    hDw2 ▸ hMw1⟩
  by_cases hlt : t + 1 < 4 <;> simp [hlt] at hPw2 ⊢ <;> exact hPw2.trans (by decide)

/-- Executes the 16×4 byte-to-u32 unpack loop (`0x6001_3130..0x6001_3160`), copying 64 bytes at
`spF + 3976` into 16 little-endian words `leBytesToWord hB` at `spF + 1136`. -/
private theorem vr_unpack_bytes64_loop {env : MmioEnv 32} {st0 s : MmioState 32}
    {spF : BitVec 32} {c0 : CurveCal12} {hB : Nat → UInt8} (fr : Mem 32 → Prop)
    (hSpAl : spF.toNat % 4 = 0) (hSpNW : spF.toNat + 4192 < 2 ^ 32)
    (hS1 : c0.s1 = spF + 3976#32) (hS3 : c0.s3 = spF + 1136#32)
    (hAt : CurveAt env st0 s 0x60013130#32 spF c0
      ((CryptoRegionV2.word (spF + 1136#32) 16 (fun _ => 0#32)).asSep ⋆
       (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆ fr)) :
    ∃ s' c1, CurveAt env st0 s' 0x60013160#32 spF c1
      ((CryptoRegionV2.word (spF + 1136#32) 16 (leBytesToWord hB)).asSep ⋆
       (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆ fr) ∧
      c1.s2 = c0.s2 ∧ c1.s7 = c0.s7 := by
  have hT := chk_bc_b1; have hB_br := chk_bc_br
  have hVW := (vr_slot_valid hSpAl hSpNW 1136 16 (fun _ => 0#32) (by decide) (by decide)).1
  have hVB : (CryptoRegionV2.byte (spF + 3976#32) 64 hB).Valid := by
    have := (vr_slot_valid hSpAl hSpNW 3976 16 (fun _ => 0#32) (by decide) (by decide)).2.2
    dsimp only [CryptoRegionV2.Valid]; omega
  obtain ⟨s0, r0, hAt0, hR0, hO0⟩ :=
    aluStep_curveAt tr_b_lp_init hT.2.1
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a6).eval))
      0x60013138#32 spF c0 (0#32, 32#32, 16#32) hAt rfl
  let wAt : Nat → Nat → BitVec 32 := fun k i => if i < k then leBytesToWord hB i else 0#32
  let Inv : Nat → MmioState 32 → Prop := fun k u =>
    u.mach.pc = pc64 (if k < 16 then 0x60013138#32 else 0x60013160#32) ∧
    u.mach.data.regs.get .sp = spF ∧ u.mach.data.regs.get .s2 = c0.s2 ∧
    u.mach.data.regs.get .s3 = spF + 1136#32 ∧ u.mach.data.regs.get .s7 = c0.s7 ∧
    u.mach.data.regs.get .s1 = (spF + 3976#32) + BitVec.ofNat 32 (4 * k) ∧
    u.mach.data.regs.get .a0 = BitVec.ofNat 32 k ∧ u.mach.data.regs.get .a1 = 32#32 ∧
    u.mach.data.regs.get .a6 = 16#32 ∧
    (u.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + 1136#32) 16 (wAt k)).asSep ⋆
      (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆ fr)
  have hStep : ∀ k u, Inv k u → k < 16 →
      ∃ n u', Boot0Steps env n u u' ∧ u'.mmioLog = u.mmioLog ∧ Inv (k + 1) u' := by
    intro k u hI hk
    rcases hI with ⟨hPc, hSp, hS2u, hS3u, hS7u, hS1u, hA0u, hA1u, hA6u, hMu⟩
    simp only [hk, ↓reduceIte] at hPc
    let mU : CryptoMemV2 :=
      ⟨.word (spF + 1136#32) 16 (wAt k), .byte (spF + 3976#32) 64 hB,
       .empty, .empty, .empty, .empty⟩
    have hMU : mU.Matches fr u.mach.data.dmem :=
      ⟨hVW, hVB, trivial, trivial, trivial, trivial, by
        unfold CryptoMemV2.asSep CryptoRegionV2.asSep; dsimp only [mU]
        simp only [Std.ExtHashMap.sep_emp]; exact hMu⟩
    let rfu := u.mach.data.regs
    let rO1 : CryptoRegsV2 :=
      ⟨⟨⟨.val 0#32, .val rfu.X1, .val spF, .val rfu.X3⟩,
        ⟨.val rfu.X4, .val rfu.X5, .val rfu.X6, .val rfu.X7⟩,
        ⟨.val rfu.X8, .ptr 1 (spF + 3976#32) (BitVec.ofNat 32 (4 * k)),
         .val (BitVec.ofNat 32 k), .val 32#32⟩,
        ⟨.val rfu.X12, .val rfu.X13, .val rfu.X14, .val rfu.X15⟩⟩,
       ⟨⟨.val 16#32, .val rfu.X17, .val c0.s2, .ptr 0 (spF + 1136#32) 0#32⟩,
        ⟨.val rfu.X20, .val rfu.X21, .val rfu.X22, .val c0.s7⟩,
        ⟨.val rfu.X24, .val rfu.X25, .val rfu.X26, .val rfu.X27⟩,
        ⟨.val rfu.X28, .val rfu.X29, .val rfu.X30, .val rfu.X31⟩⟩⟩
    have hAgO1 : rO1.agrees mU rfu := by
      intro r; cases r <;> dsimp only [rO1, CryptoRegsV2.get, RBank16.get, RQuad.get, RVal.eval,
        RVal.Valid, mU, CryptoMemV2.baseOf, CryptoRegionV2.base]
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hSp, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hS1u, rfl⟩
      · exact ⟨hA0u, trivial⟩
      · exact ⟨hA1u, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hA6u, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hS2u, trivial⟩
      · exact ⟨hS3u.trans (BitVec.add_zero _).symm, rfl⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hS7u, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
    have hOffK : (0#32 + (BitVec.ofNat 32 k <<< 2)).toNat = 4 * k := by
      rw [BitVec.zero_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hShK : 0#32 + (BitVec.ofNat 32 k <<< 2) = BitVec.ofNat 32 (4 * k) := by
      apply BitVec.eq_of_toNat_eq; rw [hOffK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h4kNat : (BitVec.ofNat 32 (4 * k)).toNat = 4 * k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hW0 : wAt k k = 0#32 := by dsimp only [wAt]; simp
    let rO1_3 := (((rO1.set .a3 (.val (0#32 + 0#32))).set .a4
      (.val (BitVec.ofNat 32 k <<< 2))).set .a4
      (.ptr 0 (spF + 1136#32) (0#32 + (BitVec.ofNat 32 k <<< 2))))
    let rO1_4 := rO1_3.set .a5 (.val 0#32)
    let rO1e := rO1_4.set .s0 (.ptr 1 (spF + 3976#32) (BitVec.ofNat 32 (4 * k) + 0#32))
    have hRunO1 : cryptoSymTraceV2 tr_b_lp_o1 ⟨0x60013138#32, rO1, mU⟩ =
        some ⟨0x60013144#32, rO1e, mU⟩ := by
      have hLw := symV2_lw0_word 2 .a5 .a4 0x60013140#32 (spF + 1136#32) 0 16 (wAt k)
        (0#32 + (BitVec.ofNat 32 k <<< 2)) rO1_3 mU rfl rfl
        (by rw [hOffK]; omega) (by rw [hOffK]; omega)
      rw [hOffK, show 4 * k / 4 = k by omega, hW0] at hLw
      exact symV2_cons rfl rfl (symV2_cons rfl rfl (symV2_cons rfl rfl
        (symV2_cons rfl hLw (symV2_cons rfl rfl rfl))))
    obtain ⟨u1, hB1, hL1, ⟨hP1, hR1, hM1⟩⟩ :=
      cryptoSymTraceV2_sound env tr_b_lp_o1 hT.2.2.1 ⟨hPc, hAgO1, hMU⟩ hRunO1
    have hS0_1 : u1.mach.data.regs.get .s0 = (spF + 3976#32) + BitVec.ofNat 32 (4 * k + 0) :=
      (hR1 .s0).1.trans (by
        change (spF + 3976#32) + (BitVec.ofNat 32 (4 * k) + 0#32) = _
        rw [BitVec.add_zero, Nat.add_zero])
    have hA4_1 : u1.mach.data.regs.get .a4 = (spF + 1136#32) + BitVec.ofNat 32 (4 * k) :=
      (hR1 .a4).1.trans (by
        change (spF + 1136#32) + (0#32 + (BitVec.ofNat 32 k <<< 2)) = _; rw [hShK])
    have hA3_1 : u1.mach.data.regs.get .a3 = BitVec.ofNat 32 (8 * 0) :=
      (hR1 .a3).1.trans rfl
    obtain ⟨n0, i1, hBi0, hLi0, hPi0, hSp0, hS20, hS30, hS70, hS10, hA00, hA10, hA60, hA40,
      hA30, hA50, hS00, hMi0⟩ :=
      vr_unpack_inner_step fr hk (by decide) u1 hP1 (hR1 .sp).1 (hR1 .s2).1
        ((hR1 .s3).1.trans (BitVec.add_zero _)) (hR1 .s7).1 (hR1 .s1).1 (hR1 .a0).1 (hR1 .a1).1
        (hR1 .a6).1 hA4_1 hA3_1 (hR1 .a5).1 hS0_1 hM1
    obtain ⟨n1, i2, hBi1, hLi1, hPi1, hSp1, hS21, hS31, hS71, hS11, hA01, hA11, hA61, hA41,
      hA31, hA51, hS01, hMi1⟩ :=
      vr_unpack_inner_step fr hk (by decide) i1 hPi0 hSp0 hS20 hS30 hS70 hS10 hA00 hA10 hA60
        hA40 hA30 hA50 hS00 hMi0
    obtain ⟨n2, i3, hBi2, hLi2, hPi2, hSp2, hS22, hS32, hS72, hS12, hA02, hA12, hA62, hA42,
      hA32, hA52, hS02, hMi2⟩ :=
      vr_unpack_inner_step fr hk (by decide) i2 hPi1 hSp1 hS21 hS31 hS71 hS11 hA01 hA11 hA61
        hA41 hA31 hA51 hS01 hMi1
    obtain ⟨n3, i4, hBi3, hLi3, hPi3, hSp3, hS23, hS33, hS73, hS13, hA03, hA13, hA63, hA43,
      _, hA53, _, hMi3⟩ :=
      vr_unpack_inner_step fr hk (by decide) i3 hPi2 hSp2 hS22 hS32 hS72 hS12 hA02 hA12 hA62
        hA42 hA32 hA52 hS02 hMi2
    have hWordEq : i4.mach.data.regs.get .a5 = leBytesToWord hB k :=
      hA53.trans (by rw [Nat.add_zero]; exact bv32_leBytesToWord_or hB k)
    let rf4 := i4.mach.data.regs
    let rO2 : CryptoRegsV2 :=
      ⟨⟨⟨.val 0#32, .val rf4.X1, .val spF, .val rf4.X3⟩,
        ⟨.val rf4.X4, .val rf4.X5, .val rf4.X6, .val rf4.X7⟩,
        ⟨.val rf4.X8, .ptr 1 (spF + 3976#32) (BitVec.ofNat 32 (4 * k)),
         .val (BitVec.ofNat 32 k), .val 32#32⟩,
        ⟨.val rf4.X12, .val rf4.X13, .ptr 0 (spF + 1136#32) (BitVec.ofNat 32 (4 * k)),
         .val (leBytesToWord hB k)⟩⟩,
       ⟨⟨.val 16#32, .val rf4.X17, .val c0.s2, .val (spF + 1136#32)⟩,
        ⟨.val rf4.X20, .val rf4.X21, .val rf4.X22, .val c0.s7⟩,
        ⟨.val rf4.X24, .val rf4.X25, .val rf4.X26, .val rf4.X27⟩,
        ⟨.val rf4.X28, .val rf4.X29, .val rf4.X30, .val rf4.X31⟩⟩⟩
    have hAgO2 : rO2.agrees mU rf4 := by
      intro r; cases r <;> dsimp only [rO2, CryptoRegsV2.get, RBank16.get, RQuad.get, RVal.eval,
        RVal.Valid, mU, CryptoMemV2.baseOf, CryptoRegionV2.base]
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hSp3, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hS13, rfl⟩
      · exact ⟨hA03, trivial⟩
      · exact ⟨hA13, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hA43, rfl⟩
      · exact ⟨hWordEq, trivial⟩
      · exact ⟨hA63, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hS23, trivial⟩
      · exact ⟨hS33, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hS73, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
    let wNext := fun j => if j == k then leBytesToWord hB k else wAt k j
    let mU' := mU.set 0 (.word (spF + 1136#32) 16 wNext)
    have hSw := symV2_sw0_word 2 .a5 .a4 0x60013158#32 (spF + 1136#32) (leBytesToWord hB k)
      0 16 (wAt k) (BitVec.ofNat 32 (4 * k)) (rO2.set .a0 (.val (BitVec.ofNat 32 k + 1#32))) mU
      rfl rfl rfl (by rw [h4kNat]; omega) (by rw [h4kNat]; omega)
    rw [h4kNat, show 4 * k / 4 = k by omega] at hSw
    have hRunO2 : cryptoSymTraceV2 tr_b_lp_o2 ⟨0x60013156#32, rO2, mU⟩ =
        some ⟨0x6001315c#32,
          ((rO2.set .a0 (.val (BitVec.ofNat 32 k + 1#32))).set .s1
            (.ptr 1 (spF + 3976#32) (BitVec.ofNat 32 (4 * k) + 4#32))), mU'⟩ :=
      symV2_cons rfl rfl (symV2_cons rfl hSw (symV2_cons rfl
        (symV2_addi_ptr 2 .s1 .s1 4 0x6001315a#32 (spF + 3976#32) (BitVec.ofNat 32 (4 * k)) 1
          _ mU' rfl) rfl))
    obtain ⟨v1, hBv1, hLv1, ⟨hPv1, hRv1, hMv1⟩⟩ :=
      cryptoSymTraceV2_sound env tr_b_lp_o2 hT.2.2.2.2.1 ⟨hPi3, hAgO2, hMi3⟩ hRunO2
    have hPv1' : v1.mach.pc = pc64 0x6001315c#32 := hPv1
    obtain ⟨v2, hBrO, hLv2, hPv2, hRv2, hDv2⟩ :=
      boot0Step_bne env hPv1' hB_br.2.1 (by decide)
    have hK1 : BitVec.ofNat 32 k + 1#32 = BitVec.ofNat 32 (k + 1) := by
      rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
    have h4K1 : BitVec.ofNat 32 (4 * k) + 4#32 = BitVec.ofNat 32 (4 * (k + 1)) := by
      rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 32) (by omega)
    have hBrOEq : (v1.mach.data.regs.get .a0 != v1.mach.data.regs.get .a6) =
        decide (k + 1 < 16) := by
      rw [(hRv1 .a0).1, (hRv1 .a6).1]; change (BitVec.ofNat 32 k + 1#32 != 16#32) = _
      rw [hK1]; simp only [bne]
      by_cases hlt : k + 1 < 16
      · have hne : BitVec.ofNat 32 (k + 1) ≠ 16#32 := fun heq => by
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
        simp [hlt, hne]
      · have heq : BitVec.ofNat 32 (k + 1) = 16#32 := by
          have hk15 : k = 15 := by omega
          subst hk15; rfl
        simp [hlt, heq]
    rw [hBrOEq] at hPv2
    have hWNextEq : (CryptoRegionV2.word (spF + 1136#32) 16 wNext).asSep =
        (CryptoRegionV2.word (spF + 1136#32) 16 (wAt (k + 1))).asSep :=
      wordRegionV2_congr _ 16 wNext (wAt (k + 1)) fun j _ => by
        dsimp only [wNext, wAt]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [beq_eq_false_iff_ne.mpr hjk, show j < k + 1 ↔ j < k by omega]
    have hMemV2 : v2.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + 1136#32) 16 (wAt (k + 1))).asSep ⋆
        (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆ fr := by
      rw [hDv2, ← hWNextEq]
      have hm := hMv1.2.2.2.2.2.2
      unfold CryptoMemV2.asSep CryptoRegionV2.asSep at hm
      dsimp only [mU', mU, CryptoMemV2.set, CryptoMemV2.withSet, id] at hm
      simp only [Std.ExtHashMap.sep_emp] at hm; exact hm
    refine ⟨_, v2,
      ((((hB1.trans hBi0).trans hBi1).trans hBi2).trans hBi3).trans
        (hBv1.trans (boot0Steps_one hBrO)),
      by rw [hLv2, hLv1, hLi3, hLi2, hLi1, hLi0, hL1], ?_,
      hRv2 ▸ (hRv1 .sp).1, hRv2 ▸ (hRv1 .s2).1, hRv2 ▸ (hRv1 .s3).1, hRv2 ▸ (hRv1 .s7).1,
      hRv2 ▸ (hRv1 .s1).1.trans (by
        change (spF + 3976#32) + (BitVec.ofNat 32 (4 * k) + 4#32) = _; rw [h4K1]),
      hRv2 ▸ (hRv1 .a0).1.trans hK1, hRv2 ▸ (hRv1 .a1).1, hRv2 ▸ (hRv1 .a6).1, hMemV2⟩
    by_cases hlt : k + 1 < 16 <;> simp [hlt] at hPv2 ⊢ <;> exact hPv2.trans (by decide)
  have hInv0 : Inv 0 s0 :=
    ⟨hAt0.2.2.1, hAt0.2.2.2.1, congrArg CurveCal12.s2 hAt0.2.2.2.2.1,
      (congrArg CurveCal12.s3 hAt0.2.2.2.2.1).trans hS3, congrArg CurveCal12.s7 hAt0.2.2.2.2.1,
      (congrArg CurveCal12.s1 hAt0.2.2.2.2.1).trans (hS1.trans (BitVec.add_zero _).symm),
      (hR0 .a0).trans (congrArg Prod.fst hO0),
      (hR0 .a1).trans (congrArg (fun x => x.2.1) hO0),
      (hR0 .a6).trans (congrArg (fun x => x.2.2) hO0),
      by rw [wordRegionV2_congr _ 16 (wAt 0) (fun _ => 0#32)
           (fun _ _ => by dsimp only [wAt]; simp)]
         exact hAt0.2.2.2.2.2⟩
  obtain ⟨_, sEnd, hBLp, hLLp, hEnd⟩ :=
    boot0Steps_loop_bdd 16 Inv hStep 16 0 s0 (by decide) hInv0
  rcases hEnd with ⟨hPEnd, hSpEnd, hS2End, _, hS7End, _, _, _, _, hMEnd⟩
  simp only [show ¬(16 < 16) by decide, ↓reduceIte] at hPEnd
  rw [wordRegionV2_congr _ 16 (wAt 16) (leBytesToWord hB) (fun j hj => by
        dsimp only [wAt]; simp [hj])] at hMEnd
  exact ⟨sEnd, cal12OfRf sEnd.mach.data.regs,
    ⟨⟨_, hAt0.1.choose_spec.trans hBLp⟩, hLLp.trans hAt0.2.1, hPEnd, hSpEnd, rfl, hMEnd⟩,
    hS2End, hS7End⟩

private structure Unp1Ckpt where
  pc : BitVec 32
  sp : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  s7 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t0 : BitVec 32
  t1 : BitVec 32
  t2 : BitVec 32
  t4 : BitVec 32
  t5 : BitVec 32
  a1 : BitVec 32
  s8 : BitVec 32
  s4 : BitVec 32
  t6 : BitVec 32
  s9 : BitVec 32
  a2 : BitVec 32
  s5 : BitVec 32
  s6 : BitVec 32
  a5 : BitVec 32
  s0 : BitVec 32
  t3 : BitVec 32

private def unp1Proj (cs : CryptoSymStateV2) : Unp1Ckpt :=
  { pc := cs.pc, sp := (cs.regs.get .sp).eval, s2 := (cs.regs.get .s2).eval,
    s3 := (cs.regs.get .s3).eval, s7 := (cs.regs.get .s7).eval,
    a6 := (cs.regs.get .a6).eval, a7 := (cs.regs.get .a7).eval,
    t0 := (cs.regs.get .t0).eval, t1 := (cs.regs.get .t1).eval,
    t2 := (cs.regs.get .t2).eval, t4 := (cs.regs.get .t4).eval,
    t5 := (cs.regs.get .t5).eval, a1 := (cs.regs.get .a1).eval,
    s8 := (cs.regs.get .s8).eval, s4 := (cs.regs.get .s4).eval,
    t6 := (cs.regs.get .t6).eval, s9 := (cs.regs.get .s9).eval,
    a2 := (cs.regs.get .a2).eval, s5 := (cs.regs.get .s5).eval,
    s6 := (cs.regs.get .s6).eval, a5 := (cs.regs.get .a5).eval,
    s0 := (cs.regs.get .s0).eval, t3 := (cs.regs.get .t3).eval }

/-- Executes the 100-insn branchless 16-word → two 9-limb `Scalar29` unpack
(`0x6001_3160..0x6001_32de`), writing `scalarWideLoLimbs w` to `spF + 464` and
`scalarWideHiLimbs w` to `spF + 3816`, setting `s3 = 0x1fffffff#32` and preserving `s2, s7`. -/
private theorem vr_unpack_wide_16w {env : MmioEnv 32} {st0 s : MmioState 32}
    {spF : BitVec 32} {c0 : CurveCal12} {w loInit hiInit : Nat → BitVec 32}
    (fr : Mem 32 → Prop)
    (hSpAl : spF.toNat % 4 = 0) (hSpNW : spF.toNat + 4192 < 2 ^ 32)
    (hS7 : c0.s7 = spF + 2416#32)
    (hAt : CurveAt env st0 s 0x60013160#32 spF c0
      ((CryptoRegionV2.word (spF + 1136#32) 16 w).asSep ⋆
       (CryptoRegionV2.word (spF + 464#32) 9 loInit).asSep ⋆
       (CryptoRegionV2.word (spF + 3816#32) 9 hiInit).asSep ⋆ fr)) :
    ∃ s' c1, CurveAt env st0 s' 0x600132de#32 spF c1
      ((CryptoRegionV2.word (spF + 1136#32) 16 w).asSep ⋆
       (CryptoRegionV2.word (spF + 464#32) 9 (scalarWideLoLimbs w)).asSep ⋆
       (CryptoRegionV2.word (spF + 3816#32) 9 (scalarWideHiLimbs w)).asSep ⋆ fr) ∧
      c1.s2 = c0.s2 ∧ c1.s3 = 0x1fffffff#32 ∧ c1.s7 = spF + 2416#32 := by
  have hT := chk_bc_b1
  have hV1136 := (vr_slot_valid hSpAl hSpNW 1136 16 w (by decide) (by decide)).1
  have hV464 := (vr_slot_valid hSpAl hSpNW 464 9 loInit (by decide) (by decide)).1
  have hV3816 := (vr_slot_valid hSpAl hSpNW 3816 9 hiInit (by decide) (by decide)).1
  -- Stage 1 (`0x60013160..0x6001324c`): load 16 words, compute 18 unmasked limbs + `0x1fffffff`
  let m0 : CryptoMemV2 :=
    ⟨.word (spF + 1136#32) 16 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 s.mach.data.regs
    [(.sp, .ptr 0 (spF + 1136#32) (-1136#32)), (.s2, .val c0.s2), (.s7, .val (spF + 2416#32))]
  have hAg0 : r0.agrees m0 s.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [hAt.2.2.2.1, BitVec.add_assoc]; simp, rfl⟩
    · exact ⟨by simp, congrArg CurveCal12.s2 hAt.2.2.2.2.1, trivial⟩
    · exact ⟨by simp, (congrArg CurveCal12.s7 hAt.2.2.2.2.1).trans hS7, trivial⟩
  let pW16 := (CryptoRegionV2.word (spF + 1136#32) 16 w).asSep
  let pLo0 := (CryptoRegionV2.word (spF + 464#32) 9 loInit).asSep
  let pHi0 := (CryptoRegionV2.word (spF + 3816#32) 9 hiInit).asSep
  let fr1 := pLo0 ⋆ pHi0 ⋆ fr
  have hM0 : m0.Matches fr1 s.mach.data.dmem :=
    cryptoMemV2_mk1_matches hV1136 (sep_eq_vr (by
      change pW16 ⋆ pLo0 ⋆ pHi0 ⋆ fr = pW16 ⋆ fr1; dsimp only [fr1]; ac_rfl) hAt.2.2.2.2.2)
  let ck1 : Unp1Ckpt :=
    { pc := 0x6001324c#32, sp := (spF + 1136#32) + (-1136#32), s2 := c0.s2,
      s3 := 0x20000000#32 + (-1#32), s7 := spF + 2416#32,
      a6 := w 0, a7 := (w 1 <<< 3) ||| (w 0 >>> 29), t0 := (w 2 <<< 6) ||| (w 1 >>> 26),
      t1 := (w 3 <<< 9) ||| (w 2 >>> 23), t2 := (w 4 <<< 12) ||| (w 3 >>> 20),
      t4 := (w 5 <<< 15) ||| (w 4 >>> 17), t5 := (w 6 <<< 18) ||| (w 5 >>> 14),
      a1 := (w 6 >>> 11) ||| (w 7 <<< 21), s8 := (w 8 <<< 24) ||| (w 7 >>> 8),
      s4 := (w 9 <<< 27) ||| (w 8 >>> 5), t6 := w 9,
      s9 := (w 10 <<< 1) ||| (w 9 >>> 31), a2 := (w 10 >>> 28) ||| (w 11 <<< 4),
      s5 := (w 12 <<< 7) ||| (w 11 >>> 25), s6 := (w 13 <<< 10) ||| (w 12 >>> 22),
      a5 := (w 14 <<< 13) ||| (w 13 >>> 19), s0 := (w 14 >>> 16) ||| (w 15 <<< 16),
      t3 := w 15 }
  obtain ⟨⟨_, regs1, mem1⟩, s1, hB1, hL1, ⟨hP1, hR1, hM1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_b_unp1 hT.2.2.2.2.2.1 ⟨0x60013160#32, r0, m0⟩ fr1 s
      (fun cs => (cs.mem, unp1Proj cs)) (m0, ck1) ⟨hAt.2.2.1, hAg0, hM0⟩ rfl
  have hMem1Eq : mem1 = m0 := congrArg Prod.fst hCk1
  have hP1Eq : unp1Proj ⟨_, regs1, mem1⟩ = ck1 := congrArg Prod.snd hCk1
  have hSep1 : s1.mach.data.dmem =⋆ pW16 ⋆ fr1 := by
    rw [hMem1Eq] at hM1; exact (cryptoMemV2_mk1_unmatch hM1).2
  -- Stage 2 (`0x6001324c..0x600132de`): mask & store all 18 limbs via flat 2×4×4 `CryptoRegsV2`
  let m1 : CryptoMemV2 :=
    ⟨.word (spF + 464#32) 9 loInit, .word (spF + 3816#32) 9 hiInit,
     .empty, .empty, .empty, .empty⟩
  let fr2 := pW16 ⋆ fr
  have hM1b : m1.Matches fr2 s1.mach.data.dmem :=
    cryptoMemV2_mk2_matches hV464 hV3816
      (sep_eq_vr (by dsimp only [fr1, fr2]; ac_rfl) hSep1)
  let rf1 := s1.mach.data.regs
  let r1 : CryptoRegsV2 :=
    ⟨⟨⟨.val 0#32, .val rf1.X1, .ptr 0 (spF + 464#32) (-464#32), .val rf1.X3⟩,
      ⟨.val rf1.X4, .val ck1.t0, .val ck1.t1, .val ck1.t2⟩,
      ⟨.val ck1.s0, .val rf1.X9, .val rf1.X10, .val ck1.a1⟩,
      ⟨.val ck1.a2, .val rf1.X13, .val rf1.X14, .val ck1.a5⟩⟩,
     ⟨⟨.val ck1.a6, .val ck1.a7, .val c0.s2, .val 0x1fffffff#32⟩,
      ⟨.val ck1.s4, .val ck1.s5, .val ck1.s6, .ptr 1 (spF + 3816#32) (-1400#32)⟩,
      ⟨.val ck1.s8, .val ck1.s9, .val rf1.X26, .val rf1.X27⟩,
      ⟨.val ck1.t3, .val ck1.t4, .val ck1.t5, .val ck1.t6⟩⟩⟩
  have hAg1 : r1.agrees m1 rf1 := by
    have hr := fun r => (hR1 r).1
    have hSp1 : rf1.get .sp = (spF + 464#32) + (-464#32) := by
      rw [hr .sp, show (regs1.get .sp).eval = ck1.sp from congrArg Unp1Ckpt.sp hP1Eq]
      dsimp only [ck1]; rw [BitVec.add_assoc, BitVec.add_assoc]; simp
    have hS31 : rf1.get .s3 = 0x1fffffff#32 := by
      rw [hr .s3, show (regs1.get .s3).eval = ck1.s3 from congrArg Unp1Ckpt.s3 hP1Eq]
      dsimp only [ck1]; decide
    have hS71 : rf1.get .s7 = (spF + 3816#32) + (-1400#32) := by
      rw [hr .s7, show (regs1.get .s7).eval = ck1.s7 from congrArg Unp1Ckpt.s7 hP1Eq]
      dsimp only [ck1]; rw [BitVec.add_assoc]; rfl
    intro r; cases r <;> dsimp only [r1, CryptoRegsV2.get, RBank16.get, RQuad.get, RVal.eval,
      RVal.Valid, m1, CryptoMemV2.baseOf, CryptoRegionV2.base]
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨hSp1, rfl⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨(hr .t0).trans (congrArg Unp1Ckpt.t0 hP1Eq), trivial⟩
    · exact ⟨(hr .t1).trans (congrArg Unp1Ckpt.t1 hP1Eq), trivial⟩
    · exact ⟨(hr .t2).trans (congrArg Unp1Ckpt.t2 hP1Eq), trivial⟩
    · exact ⟨(hr .s0).trans (congrArg Unp1Ckpt.s0 hP1Eq), trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨(hr .a1).trans (congrArg Unp1Ckpt.a1 hP1Eq), trivial⟩
    · exact ⟨(hr .a2).trans (congrArg Unp1Ckpt.a2 hP1Eq), trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨(hr .a5).trans (congrArg Unp1Ckpt.a5 hP1Eq), trivial⟩
    · exact ⟨(hr .a6).trans (congrArg Unp1Ckpt.a6 hP1Eq), trivial⟩
    · exact ⟨(hr .a7).trans (congrArg Unp1Ckpt.a7 hP1Eq), trivial⟩
    · exact ⟨(hr .s2).trans (congrArg Unp1Ckpt.s2 hP1Eq), trivial⟩
    · exact ⟨hS31, trivial⟩
    · exact ⟨(hr .s4).trans (congrArg Unp1Ckpt.s4 hP1Eq), trivial⟩
    · exact ⟨(hr .s5).trans (congrArg Unp1Ckpt.s5 hP1Eq), trivial⟩
    · exact ⟨(hr .s6).trans (congrArg Unp1Ckpt.s6 hP1Eq), trivial⟩
    · exact ⟨hS71, rfl⟩
    · exact ⟨(hr .s8).trans (congrArg Unp1Ckpt.s8 hP1Eq), trivial⟩
    · exact ⟨(hr .s9).trans (congrArg Unp1Ckpt.s9 hP1Eq), trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨(hr .t3).trans (congrArg Unp1Ckpt.t3 hP1Eq), trivial⟩
    · exact ⟨(hr .t4).trans (congrArg Unp1Ckpt.t4 hP1Eq), trivial⟩
    · exact ⟨(hr .t5).trans (congrArg Unp1Ckpt.t5 hP1Eq), trivial⟩
    · exact ⟨(hr .t6).trans (congrArg Unp1Ckpt.t6 hP1Eq), trivial⟩
  let loOut : Nat → BitVec 32 := fun j =>
    if j == 8 then ck1.s8 &&& 0x1fffffff#32 else if j == 7 then ck1.a1 &&& 0x1fffffff#32 else
    if j == 6 then ck1.t5 &&& 0x1fffffff#32 else if j == 5 then ck1.t4 &&& 0x1fffffff#32 else
    if j == 4 then ck1.t2 &&& 0x1fffffff#32 else if j == 3 then ck1.t1 &&& 0x1fffffff#32 else
    if j == 2 then ck1.t0 &&& 0x1fffffff#32 else if j == 1 then ck1.a7 &&& 0x1fffffff#32 else
    if j == 0 then ck1.a6 &&& 0x1fffffff#32 else loInit j
  let hiOut : Nat → BitVec 32 := fun j =>
    if j == 8 then ck1.t3 >>> 13 else if j == 7 then ck1.s0 &&& 0x1fffffff#32 else
    if j == 6 then ck1.a5 &&& 0x1fffffff#32 else if j == 5 then ck1.s6 &&& 0x1fffffff#32 else
    if j == 4 then ck1.s5 &&& 0x1fffffff#32 else if j == 3 then ck1.a2 &&& 0x1fffffff#32 else
    if j == 2 then ck1.s9 &&& 0x1fffffff#32 else if j == 1 then (ck1.t6 <<< 1) >>> 3 else
    if j == 0 then ck1.s4 &&& 0x1fffffff#32 else hiInit j
  let m2 : CryptoMemV2 :=
    ⟨.word (spF + 464#32) 9 loOut, .word (spF + 3816#32) 9 hiOut,
     .empty, .empty, .empty, .empty⟩
  obtain ⟨⟨_, regs2, mem2⟩, s2, hB2, hL2, ⟨hP2, hR2, hM2⟩, hCk2⟩ :=
    cryptoSymTraceV2_checkpoint env tr_b_unp2 hT.2.2.2.2.2.2 ⟨0x6001324c#32, r1, m1⟩ fr2 s1
      (fun cs => (cs.mem, cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .s2).eval,
        (cs.regs.get .s3).eval, (cs.regs.get .s7).eval))
      (m2, 0x600132de#32, (spF + 464#32) + (-464#32), c0.s2, 0x1fffffff#32,
        (spF + 3816#32) + (-1400#32))
      ⟨hP1.trans (congrArg pc64 (congrArg Unp1Ckpt.pc hP1Eq)), hAg1, hM1b⟩ rfl
  have hMem2Eq : mem2 = m2 := congrArg Prod.fst hCk2
  have hP2Eq : (regs2.get .sp).eval = (spF + 464#32) + (-464#32) :=
    congrArg (fun x => x.2.2.1) hCk2
  have hLoEq : (CryptoRegionV2.word (spF + 464#32) 9 loOut).asSep =
      (CryptoRegionV2.word (spF + 464#32) 9 (scalarWideLoLimbs w)).asSep :=
    wordRegionV2_congr _ 9 loOut (scalarWideLoLimbs w) fun j hj => by
      match j with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
      | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | _ + 9 => omega
  have hHiEq : (CryptoRegionV2.word (spF + 3816#32) 9 hiOut).asSep =
      (CryptoRegionV2.word (spF + 3816#32) 9 (scalarWideHiLimbs w)).asSep :=
    wordRegionV2_congr _ 9 hiOut (scalarWideHiLimbs w) fun j hj => by
      match j with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
      | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | _ + 9 => omega
  have hS7Eq : (regs2.get .s7).eval = (spF + 3816#32) + (-1400#32) :=
    congrArg (fun x => x.2.2.2.2.2) hCk2
  refine ⟨s2, cal12OfRf s2.mach.data.regs,
    ⟨⟨_, (hAt.1.choose_spec.trans hB1).trans hB2⟩,
     hL2.trans (hL1.trans hAt.2.1),
     hP2.trans (congrArg pc64 (congrArg (fun x => x.2.1) hCk2)),
     (hR2 .sp).1.trans (hP2Eq.trans (by rw [BitVec.add_assoc]; simp)), rfl, ?_⟩,
    (hR2 .s2).1.trans (congrArg (fun x => x.2.2.2.1) hCk2),
    (hR2 .s3).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk2),
    (hR2 .s7).1.trans (hS7Eq.trans (by
      rw [BitVec.add_assoc]; exact congrArg (spF + ·) (by decide)))⟩
  rw [hMem2Eq] at hM2
  have hSep2 := (cryptoMemV2_mk2_unmatch hM2).2.2
  rw [hLoEq, hHiEq] at hSep2
  let pLoW := (CryptoRegionV2.word (spF + 464#32) 9 (scalarWideLoLimbs w)).asSep
  let pHiW := (CryptoRegionV2.word (spF + 3816#32) 9 (scalarWideHiLimbs w)).asSep
  change s2.mach.data.dmem =⋆ pLoW ⋆ pHiW ⋆ fr2 at hSep2
  change s2.mach.data.dmem =⋆ pW16 ⋆ pLoW ⋆ pHiW ⋆ fr
  exact sep_eq_vr (by dsimp only [fr2]; ac_rfl) hSep2


/-! ## 5. Segment B2 (`0x6001_32de..0x6001_3398`): Montgomery Mul, Carry-Add, `sub_l`, `to_bytes` -/

/-- Executes the 9-limb carry-propagating addition loop (`0x6001_3350..0x6001_3370`), adding
`loW` (`spF + 464`) and `hiW` (`spF + 3816`) into `spF + 880` (`scalarAddLimb loW hiW`). -/
private theorem vr_carry_add_loop {env : MmioEnv 32} {st0 s : MmioState 32}
    {spF : BitVec 32} {c0 : CurveCal12} {loW hiW : Nat → BitVec 32} (fr : Mem 32 → Prop)
    (hSpAl : spF.toNat % 4 = 0) (hSpNW : spF.toNat + 4192 < 2 ^ 32)
    (hS0 : c0.s0 = spF + 880#32) (hS1 : c0.s1 = spF + 3816#32)
    (hS3 : c0.s3 = 0x1fffffff#32) (hS4 : c0.s4 = spF + 464#32)
    (hAt : CurveAt env st0 s 0x60013350#32 spF c0
      ((CryptoRegionV2.word (spF + 880#32) 9 (fun _ => 0#32)).asSep ⋆
       (CryptoRegionV2.word (spF + 464#32) 9 loW).asSep ⋆
       (CryptoRegionV2.word (spF + 3816#32) 9 hiW).asSep ⋆ fr)) :
    ∃ s' c1, CurveAt env st0 s' 0x60013370#32 spF c1
      ((CryptoRegionV2.word (spF + 880#32) 9 (scalarAddLimb loW hiW)).asSep ⋆
       (CryptoRegionV2.word (spF + 464#32) 9 loW).asSep ⋆
       (CryptoRegionV2.word (spF + 3816#32) 9 hiW).asSep ⋆ fr) ∧
      c1.s2 = c0.s2 := by
  have hT := chk_bc_b2; have hBr := chk_bc_br
  have hV880 := (vr_slot_valid hSpAl hSpNW 880 9 (fun _ => 0#32) (by decide) (by decide)).1
  have hV464 := (vr_slot_valid hSpAl hSpNW 464 9 loW (by decide) (by decide)).1
  have hV3816 := (vr_slot_valid hSpAl hSpNW 3816 9 hiW (by decide) (by decide)).1
  obtain ⟨s0, r0, hAt0, hR0, hO0⟩ :=
    aluStep_curveAt tr_b_add_init hT.2.2.2.2.2.1
      (fun r => ((r.get .a0).eval, (r.get .a1).eval))
      0x60013354#32 spF c0 (spF + 916#32, 0#32) hAt rfl
  let outAt : Nat → Nat → BitVec 32 := fun k i => if i < k then scalarAddLimb loW hiW i else 0#32
  let Inv : Nat → MmioState 32 → Prop := fun k u =>
    u.mach.pc = pc64 (if k < 9 then 0x60013354#32 else 0x60013370#32) ∧
    u.mach.data.regs.get .sp = spF ∧ u.mach.data.regs.get .s2 = c0.s2 ∧
    u.mach.data.regs.get .s3 = 0x1fffffff#32 ∧ u.mach.data.regs.get .a0 = spF + 916#32 ∧
    u.mach.data.regs.get .a1 = scalarCarryStep loW hiW k ∧
    u.mach.data.regs.get .s0 = (spF + 880#32) + BitVec.ofNat 32 (4 * k) ∧
    u.mach.data.regs.get .s4 = (spF + 464#32) + BitVec.ofNat 32 (4 * k) ∧
    u.mach.data.regs.get .s1 = (spF + 3816#32) + BitVec.ofNat 32 (4 * k) ∧
    (u.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + 880#32) 9 (outAt k)).asSep ⋆
      (CryptoRegionV2.word (spF + 464#32) 9 loW).asSep ⋆
      (CryptoRegionV2.word (spF + 3816#32) 9 hiW).asSep ⋆ fr)
  have hStep : ∀ k u, Inv k u → k < 9 →
      ∃ n u', Boot0Steps env n u u' ∧ u'.mmioLog = u.mmioLog ∧ Inv (k + 1) u' := by
    intro k u hI hk
    rcases hI with ⟨hPc, hSp, hS2u, hS3u, hA0u, hA1u, hS0u, hS4u, hS1u, hMu⟩
    simp only [hk, ↓reduceIte] at hPc
    let mU : CryptoMemV2 :=
      ⟨.word (spF + 880#32) 9 (outAt k), .word (spF + 464#32) 9 loW,
       .word (spF + 3816#32) 9 hiW, .empty, .empty, .empty⟩
    have hMU : mU.Matches fr u.mach.data.dmem :=
      ⟨hV880, hV464, hV3816, trivial, trivial, trivial, by
        unfold CryptoMemV2.asSep CryptoRegionV2.asSep; dsimp only [mU]
        simp only [Std.ExtHashMap.sep_emp]; exact hMu⟩
    let rfu := u.mach.data.regs
    let rU : CryptoRegsV2 :=
      ⟨⟨⟨.val 0#32, .val rfu.X1, .val spF, .val rfu.X3⟩,
        ⟨.val rfu.X4, .val rfu.X5, .val rfu.X6, .val rfu.X7⟩,
        ⟨.ptr 0 (spF + 880#32) (BitVec.ofNat 32 (4 * k)),
         .ptr 2 (spF + 3816#32) (BitVec.ofNat 32 (4 * k)),
         .val (spF + 916#32), .val (scalarCarryStep loW hiW k)⟩,
        ⟨.val rfu.X12, .val rfu.X13, .val rfu.X14, .val rfu.X15⟩⟩,
       ⟨⟨.val rfu.X16, .val rfu.X17, .val c0.s2, .val 0x1fffffff#32⟩,
        ⟨.ptr 1 (spF + 464#32) (BitVec.ofNat 32 (4 * k)),
         .val rfu.X21, .val rfu.X22, .val rfu.X23⟩,
        ⟨.val rfu.X24, .val rfu.X25, .val rfu.X26, .val rfu.X27⟩,
        ⟨.val rfu.X28, .val rfu.X29, .val rfu.X30, .val rfu.X31⟩⟩⟩
    have hAgU : rU.agrees mU rfu := by
      intro r; cases r <;> dsimp only [rU, CryptoRegsV2.get, RBank16.get, RQuad.get, RVal.eval,
        RVal.Valid, mU, CryptoMemV2.baseOf, CryptoRegionV2.base]
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hSp, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hS0u, rfl⟩
      · exact ⟨hS1u, rfl⟩
      · exact ⟨hA0u, trivial⟩
      · exact ⟨hA1u, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hS2u, trivial⟩
      · exact ⟨hS3u, trivial⟩
      · exact ⟨hS4u, rfl⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
    have h4kN : (BitVec.ofNat 32 (4 * k)).toNat = 4 * k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hLw1 := symV2_lw0_word 2 .a2 .s1 0x60013354#32 (spF + 3816#32) 2 9 hiW
      (BitVec.ofNat 32 (4 * k)) rU mU rfl rfl (by rw [h4kN]; omega) (by rw [h4kN]; omega)
    rw [h4kN, show 4 * k / 4 = k by omega] at hLw1
    let r1 := rU.set .a2 (.val (hiW k))
    have hLw2 := symV2_lw0_word 4 .a3 .s4 0x60013356#32 (spF + 464#32) 1 9 loW
      (BitVec.ofNat 32 (4 * k)) r1 mU rfl rfl (by rw [h4kN]; omega) (by rw [h4kN]; omega)
    rw [h4kN, show 4 * k / 4 = k by omega] at hLw2
    let r2 := r1.set .a3 (.val (loW k))
    let cNext := scalarCarryStep loW hiW (k + 1)
    let r6 := ((((r2.set .a1 (.val (scalarCarryStep loW hiW k >>> 29))).set .a1
      (.val ((scalarCarryStep loW hiW k >>> 29) + hiW k))).set .a1 (.val cNext)).set .a2
      (.val (cNext &&& 0x1fffffff#32)))
    let outNext := fun j => if j == k then scalarAddLimb loW hiW k else outAt k j
    let mU' := mU.set 0 (.word (spF + 880#32) 9 outNext)
    have hSw := symV2_sw0_word 2 .a2 .s0 0x60013364#32 (spF + 880#32) (cNext &&& 0x1fffffff#32)
      0 9 (outAt k) (BitVec.ofNat 32 (4 * k)) r6 mU rfl rfl rfl
      (by rw [h4kN]; omega) (by rw [h4kN]; omega)
    rw [h4kN, show 4 * k / 4 = k by omega] at hSw
    let rEnd1 := r6.set .s0 (.ptr 0 (spF + 880#32) (BitVec.ofNat 32 (4 * k) + 4#32))
    let rEnd2 := rEnd1.set .s4 (.ptr 1 (spF + 464#32) (BitVec.ofNat 32 (4 * k) + 4#32))
    let rEnd := rEnd2.set .s1 (.ptr 2 (spF + 3816#32) (BitVec.ofNat 32 (4 * k) + 4#32))
    have hRun : cryptoSymTraceV2 tr_b_add_body ⟨0x60013354#32, rU, mU⟩ =
        some ⟨0x6001336c#32, rEnd, mU'⟩ :=
      symV2_cons rfl hLw1 (symV2_cons rfl hLw2 (symV2_cons rfl rfl (symV2_cons rfl rfl
        (symV2_cons rfl rfl (symV2_cons rfl rfl (symV2_cons rfl hSw
          (symV2_cons rfl (symV2_addi_ptr 2 .s0 .s0 4 0x60013366#32 (spF + 880#32) _ 0 _ mU' rfl)
            (symV2_cons rfl (symV2_addi_ptr 2 .s4 .s4 4 0x60013368#32 (spF + 464#32) _ 1 _ mU' rfl)
              (symV2_cons rfl
                (symV2_addi_ptr 2 .s1 .s1 4 0x6001336a#32 (spF + 3816#32) _ 2 _ mU' rfl)
                rfl)))))))))
    obtain ⟨v1, hBv1, hLv1, ⟨hPv1, hRv1, hMv1⟩⟩ :=
      cryptoSymTraceV2_sound env tr_b_add_body hT.2.2.2.2.2.2.1 ⟨hPc, hAgU, hMU⟩ hRun
    have hPv1' : v1.mach.pc = pc64 0x6001336c#32 := hPv1
    obtain ⟨v2, hBrS, hLv2, hPv2, hRv2, hDv2⟩ :=
      boot0Step_bne env hPv1' hBr.2.2.1 (by decide)
    have h4K1 : BitVec.ofNat 32 (4 * k) + 4#32 = BitVec.ofNat 32 (4 * (k + 1)) := by
      rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 32) (by omega)
    have hBrEq : (v1.mach.data.regs.get .s0 != v1.mach.data.regs.get .a0) = decide (k + 1 < 9) := by
      rw [(hRv1 .s0).1, (hRv1 .a0).1]
      change ((spF + 880#32) + (BitVec.ofNat 32 (4 * k) + 4#32) != spF + 916#32) = _
      rw [h4K1, BitVec.add_assoc, show (880#32 : BitVec 32) = BitVec.ofNat 32 880 from rfl,
          ← BitVec.ofNat_add]
      simp only [bne]
      by_cases hlt : k + 1 < 9
      · have hne : spF + BitVec.ofNat 32 (880 + 4 * (k + 1)) ≠ spF + 916#32 := fun heq => by
          have hsub := congrArg (· - spF) heq
          rw [BitVec.add_comm spF, BitVec.add_comm spF,
              BitVec.add_sub_cancel, BitVec.add_sub_cancel] at hsub
          have := congrArg BitVec.toNat hsub
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
        simp [hlt, hne]
      · have heq : spF + BitVec.ofNat 32 (880 + 4 * (k + 1)) = spF + 916#32 := by
          have hk8 : k = 8 := by omega
          subst hk8; rfl
        simp [hlt, heq]
    rw [hBrEq] at hPv2
    have hOutEq : (CryptoRegionV2.word (spF + 880#32) 9 outNext).asSep =
        (CryptoRegionV2.word (spF + 880#32) 9 (outAt (k + 1))).asSep :=
      wordRegionV2_congr _ 9 outNext (outAt (k + 1)) fun j _ => by
        dsimp only [outNext, outAt]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [beq_eq_false_iff_ne.mpr hjk, show j < k + 1 ↔ j < k by omega]
    have hMemV2 : v2.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + 880#32) 9 (outAt (k + 1))).asSep ⋆
        (CryptoRegionV2.word (spF + 464#32) 9 loW).asSep ⋆
        (CryptoRegionV2.word (spF + 3816#32) 9 hiW).asSep ⋆ fr := by
      rw [hDv2, ← hOutEq]
      have hm := hMv1.2.2.2.2.2.2
      unfold CryptoMemV2.asSep CryptoRegionV2.asSep at hm
      dsimp only [mU', mU, CryptoMemV2.set, CryptoMemV2.withSet, id] at hm
      simp only [Std.ExtHashMap.sep_emp] at hm; exact hm
    refine ⟨_, v2, hBv1.trans (boot0Steps_one hBrS), by rw [hLv2, hLv1],
      by by_cases hlt : k + 1 < 9 <;> simp [hlt] at hPv2 ⊢ <;> exact hPv2.trans (by decide),
      hRv2 ▸ (hRv1 .sp).1, hRv2 ▸ (hRv1 .s2).1, hRv2 ▸ (hRv1 .s3).1, hRv2 ▸ (hRv1 .a0).1,
      hRv2 ▸ (hRv1 .a1).1,
      hRv2 ▸ (hRv1 .s0).1.trans (by
        change (spF + 880#32) + (BitVec.ofNat 32 (4 * k) + 4#32) = _; rw [h4K1]),
      hRv2 ▸ (hRv1 .s4).1.trans (by
        change (spF + 464#32) + (BitVec.ofNat 32 (4 * k) + 4#32) = _; rw [h4K1]),
      hRv2 ▸ (hRv1 .s1).1.trans (by
        change (spF + 3816#32) + (BitVec.ofNat 32 (4 * k) + 4#32) = _; rw [h4K1]), hMemV2⟩
  have hInv0 : Inv 0 s0 :=
    ⟨hAt0.2.2.1, hAt0.2.2.2.1, congrArg CurveCal12.s2 hAt0.2.2.2.2.1,
      (congrArg CurveCal12.s3 hAt0.2.2.2.2.1).trans hS3,
      (hR0 .a0).trans (congrArg Prod.fst hO0), (hR0 .a1).trans (congrArg Prod.snd hO0),
      (congrArg CurveCal12.s0 hAt0.2.2.2.2.1).trans (hS0.trans (BitVec.add_zero _).symm),
      (congrArg CurveCal12.s4 hAt0.2.2.2.2.1).trans (hS4.trans (BitVec.add_zero _).symm),
      (congrArg CurveCal12.s1 hAt0.2.2.2.2.1).trans (hS1.trans (BitVec.add_zero _).symm),
      by rw [wordRegionV2_congr _ 9 (outAt 0) (fun _ => 0#32)
           (fun _ _ => by dsimp only [outAt]; simp)]
         exact hAt0.2.2.2.2.2⟩
  obtain ⟨_, sEnd, hBLp, hLLp, hEnd⟩ :=
    boot0Steps_loop_bdd 9 Inv hStep 9 0 s0 (by decide) hInv0
  rcases hEnd with ⟨hPEnd, hSpEnd, hS2End, _, _, _, _, _, _, hMEnd⟩
  simp only [show ¬(9 < 9) by decide, ↓reduceIte] at hPEnd
  rw [wordRegionV2_congr _ 9 (outAt 9) (scalarAddLimb loW hiW) (fun j hj => by
        dsimp only [outAt]; simp [hj])] at hMEnd
  exact ⟨sEnd, cal12OfRf sEnd.mach.data.regs,
    ⟨⟨_, hAt0.1.choose_spec.trans hBLp⟩, hLLp.trans hAt0.2.1, hPEnd, hSpEnd, rfl, hMEnd⟩, hS2End⟩

/-- **Segment B (`0x6001_311a..0x6001_3398`, `Scalar::from_bytes_mod_order_wide`):**
Reduces the 64-byte challenge digest `hB` at `spF + 3976` modulo `edL` into 32 canonical LE bytes
`hCanon` at `spF + 432` satisfying `leBytesToNat hCanon = leBytesToNat hB % edL < edL`. -/
theorem vr_segment_b_correct {env : MmioEnv 32} (vc : VerifyRawScalarContracts env)
    {st0 s : MmioState 32} {spCal : BitVec 32} {calWords : Nat} {c0 : CurveCal12}
    {calW s464 s880 s1136 s3696 s3816 : Nat → BitVec 32} {s432 hB : Nat → UInt8}
    (fr : Mem 32 → Prop) (hCal : 144 ≤ calWords)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hSpFAl : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0)
    (hSpFNW : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32)
    (hS1 : c0.s1 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 3976#32)
    (hS7 : c0.s7 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 2416#32)
    (hAt : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      CurveAt env st0 s 0x6001311a#32 spF c0
        ((CryptoRegionV2.word spCal calWords calW).asSep ⋆
         (CryptoRegionV2.byte (spF + 432#32) 32 s432).asSep ⋆
         (CryptoRegionV2.word (spF + 464#32) 9 s464).asSep ⋆
         (CryptoRegionV2.word (spF + 880#32) 9 s880).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 16 s1136).asSep ⋆
         (CryptoRegionV2.word (spF + 3696#32) 9 s3696).asSep ⋆
         (CryptoRegionV2.word (spF + 3816#32) 9 s3816).asSep ⋆
         (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ fr)) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    ∃ s' cEnd calW' s464' s880' s1136' s3696' s3816' hCanon,
      CurveAt env st0 s' 0x60013398#32 spF cEnd
        ((CryptoRegionV2.word spCal calWords calW').asSep ⋆
         (CryptoRegionV2.byte (spF + 432#32) 32 hCanon).asSep ⋆
         (CryptoRegionV2.word (spF + 464#32) 9 s464').asSep ⋆
         (CryptoRegionV2.word (spF + 880#32) 9 s880').asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 16 s1136').asSep ⋆
         (CryptoRegionV2.word (spF + 3696#32) 9 s3696').asSep ⋆
         (CryptoRegionV2.word (spF + 3816#32) 9 s3816').asSep ⋆
         (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ fr) ∧
      cEnd.s2 = c0.s2 ∧ cEnd.s3 = spF + 880#32 ∧
      leBytesToNat ((List.range 32).map hCanon) = leBytesToNat ((List.range 64).map hB) % edL ∧
      leBytesToNat ((List.range 32).map hCanon) < edL := by
  intro spF
  have hT1 := chk_bc_b1; have hT2 := chk_bc_b2
  have h464 := vr_slot_valid hSpFAl hSpFNW 464 9 s464 (by decide) (by decide)
  have h880 := vr_slot_valid hSpFAl hSpFNW 880 9 s880 (by decide) (by decide)
  have h1136 := vr_slot_valid hSpFAl hSpFNW 1136 16 s1136 (by decide) (by decide)
  have h3696 := vr_slot_valid hSpFAl hSpFNW 3696 9 s3696 (by decide) (by decide)
  have h3816 := vr_slot_valid hSpFAl hSpFNW 3816 9 s3816 (by decide) (by decide)
  have h432NW : (spF + 432#32).toNat + 32 ≤ 2 ^ 32 := by
    have h4 := (vr_slot_valid hSpFAl hSpFNW 432 8 s464 (by decide) (by decide)).2.2
    change (spF + 432#32).toNat + 32 < 2 ^ 32 at h4; omega
  let pCal0 := (CryptoRegionV2.word spCal calWords calW).asSep
  let p432i := (CryptoRegionV2.byte (spF + 432#32) 32 s432).asSep
  let p464i := (CryptoRegionV2.word (spF + 464#32) 9 s464).asSep
  let p880i := (CryptoRegionV2.word (spF + 880#32) 9 s880).asSep
  let p1136i := (CryptoRegionV2.word (spF + 1136#32) 16 s1136).asSep
  let p3696i := (CryptoRegionV2.word (spF + 3696#32) 9 s3696).asSep
  let p3816i := (CryptoRegionV2.word (spF + 3816#32) 9 s3816).asSep
  let pH := (CryptoRegionV2.byte (spF + 3976#32) 64 hB).asSep
  let pRoR := (CryptoRegionV2.rodata RODATA_SCALAR29_R_OFF 36).asSep
  let pRoRR := (CryptoRegionV2.rodata RODATA_SCALAR29_RR_OFF 36).asSep
  let pRoL := (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep
  let bRo := pRoR ⋆ pRoRR ⋆ pRoL ⋆ fr
  -- 1. `memset(spF + 1136, 0, 64)` (`s3 := spF + 1136`)
  let fr1 := pCal0 ⋆ p432i ⋆ p464i ⋆ p880i ⋆ p3696i ⋆ p3816i ⋆ pH ⋆ bRo
  obtain ⟨s1, hAt1⟩ := vr_memset (retPc := 0x60013130#32) (c1 := { c0 with s3 := spF + 1136#32 })
    fr1 tr_b_ms64 hT1.1 (by decide) h1136.2.1 h1136.2.2 (by decide) hAt (by
      change pCal0 ⋆ p432i ⋆ p464i ⋆ p880i ⋆ p1136i ⋆ p3696i ⋆ p3816i ⋆ pH ⋆
        pRoR ⋆ pRoRR ⋆ pRoL ⋆ fr = p1136i ⋆ fr1
      dsimp only [fr1, bRo]; ac_rfl) rfl
  -- 2. 16×4 byte-to-u32 unpack loop (`0x60013130..0x60013160`)
  let p1136z := (CryptoRegionV2.word (spF + 1136#32) 16 (fun _ => 0#32)).asSep
  let fr2 := pCal0 ⋆ p432i ⋆ p464i ⋆ p880i ⋆ p3696i ⋆ p3816i ⋆ bRo
  obtain ⟨s2, c2, hAt2, hC2S2, hC2S7⟩ :=
    vr_unpack_bytes64_loop (c0 := { c0 with s3 := spF + 1136#32 }) fr2 hSpFAl hSpFNW hS1 rfl
      (hAt1.reframe (by change p1136z ⋆ fr1 = p1136z ⋆ pH ⋆ fr2; dsimp only [fr1, fr2]; ac_rfl))
  -- 3. 100-insn 16-word → `(lo, hi)` `Scalar29` unpack (`0x60013160..0x600132de`)
  let w := leBytesToWord hB
  let loW := scalarWideLoLimbs w
  let hiW := scalarWideHiLimbs w
  let p1136w := (CryptoRegionV2.word (spF + 1136#32) 16 w).asSep
  let fr3 := pCal0 ⋆ p432i ⋆ p880i ⋆ p3696i ⋆ pH ⋆ bRo
  obtain ⟨s3, c3, hAt3, hC3S2, hC3S3, _⟩ :=
    vr_unpack_wide_16w fr3 hSpFAl hSpFNW (hC2S7.trans hS7)
      (hAt2.reframe (by
        change p1136w ⋆ pH ⋆ fr2 = p1136w ⋆ p464i ⋆ p3816i ⋆ fr3
        dsimp only [fr2, fr3]; ac_rfl))
  have hBndWide := scalarWide_bnds w
  have hLoLt261 : scalar29Val (fun i => loW i.val) < 2 ^ 261 :=
    scalar29Val_lt_pow261 _ (fun i => hBndWide.1 i.val i.isLt)
  have hHiLt261 : scalar29Val (fun i => hiW i.val) < 2 ^ 261 :=
    scalar29Val_lt_pow261 _ (fun i => hBndWide.2 i.val i.isLt)
  have hProdR : scalar29Val (fun i => loW i.val) * scalar29Val (fun i => roScalarRW i.val) <
      edL * 2 ^ 261 := by
    rw [rodata_scalarR_val]
    have hr := Nat.mod_lt (2 ^ 261) (by decide : 0 < edL)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hLoLt261 (by decide : 0 < 2 ^ 261 % edL))
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hr))
  have hProdRR : scalar29Val (fun i => hiW i.val) * scalar29Val (fun i => roScalarRRW i.val) <
      edL * 2 ^ 261 := by
    rw [rodata_scalarRR_val]
    have hrr := Nat.mod_lt (2 ^ 522) (by decide : 0 < edL)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hHiLt261 (by decide : 0 < 2 ^ 522 % edL))
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hrr))
  -- 4. `montMul(sp+880, sp+464, RODATA_R)` (`s4 := spF + 464`)
  let pLo := (CryptoRegionV2.word (spF + 464#32) 9 loW).asSep
  let pHi := (CryptoRegionV2.word (spF + 3816#32) 9 hiW).asSep
  let pRWord := (CryptoRegionV2.word 0x6001_67e8#32 9 roScalarRW).asSep
  let pRRWord := (CryptoRegionV2.word 0x6001_680c#32 9 roScalarRRW).asSep
  let fr4 := p1136w ⋆ pHi ⋆ p432i ⋆ p3696i ⋆ pH ⋆ pRoRR ⋆ fr
  obtain ⟨s4, calW4, loMW, hAt4, hLoMB, hLoMLt, hLoMC⟩ :=
    vr_montMul vc (pOut := spF + 880#32) (pA := spF + 464#32) (pB := 0x6001_67e8#32)
      (retPc := 0x600132f6#32) (c1 := { c3 with s4 := spF + 464#32 })
      fr4 tr_b_mm1 hT2.1 hCal hVCal hCalNW h880.1 h880.2.2
      ⟨h464.2.1, Nat.le_of_lt h464.2.2⟩ ⟨by decide, by decide⟩ hBndWide.1 rodata_scalarR_bnd hProdR
      (by decide) hAt3 (by
        have hR := rodata_scalarR_eq_word
        change p1136w ⋆ pLo ⋆ pHi ⋆ fr3 = pCal0 ⋆ p880i ⋆ pLo ⋆ pRWord ⋆ pRoL ⋆ fr4
        dsimp only [fr3, bRo, fr4, pRoR, pRWord]; rw [hR]; ac_rfl) rfl
  have hLoMEq : scalar29Val (fun i => loMW i.val) = scalar29Val (fun i => loW i.val) % edL :=
    scalar29_mont_lo_eq hLoMLt (by rw [← rodata_scalarR_val]; exact hLoMC)
  -- 5. `memcpy(sp+464, sp+880, 36)` (`loMW → sp+464`)
  let pCal4 := (CryptoRegionV2.word spCal calWords calW4).asSep
  let pLoM880 := (CryptoRegionV2.word (spF + 880#32) 9 loMW).asSep
  let fr5 := pRWord ⋆ pRoL ⋆ fr4
  obtain ⟨s5, calW5, hAt5⟩ :=
    vr_memcpy (retPc := 0x60013306#32) (c1 := { c3 with s4 := spF + 464#32 })
      fr5 tr_b_cp1 hT2.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW (by decide)
      h464.2.1 h464.2.2 h880.2.1 h880.2.2 (by decide) hAt4
      (by change pCal4 ⋆ pLoM880 ⋆ pLo ⋆ pRWord ⋆ pRoL ⋆ fr4 = pCal4 ⋆ pLo ⋆ pLoM880 ⋆ fr5
          dsimp only [fr5]; ac_rfl) rfl
  -- 6. `montMul(sp+880, sp+3816, RODATA_RR)` (`s0 := spF + 880`, `s1 := spF + 3816`)
  let pCal5 := (CryptoRegionV2.word spCal calWords calW5).asSep
  let pLoM464 := (CryptoRegionV2.word (spF + 464#32) 9 loMW).asSep
  let fr6 := pLoM464 ⋆ p1136w ⋆ p432i ⋆ p3696i ⋆ pH ⋆ pRWord ⋆ fr
  let c6 : CurveCal12 :=
    { c3 with s0 := spF + 880#32, s1 := spF + 3816#32, s4 := spF + 464#32 }
  have h3816Eq : spF + 3816#32 = (spF + 2047#32) + 1769#32 := by
    rw [BitVec.add_assoc spF, show (2047#32 : BitVec 32) + 1769#32 = 3816#32 by decide]
  have h3696Eq : spF + 3696#32 = (spF + 2047#32) + 1649#32 := by
    rw [BitVec.add_assoc spF, show (2047#32 : BitVec 32) + 1649#32 = 3696#32 by decide]
  obtain ⟨s6, calW6, hiMW, hAt6, hHiMB, hHiMLt, hHiMC⟩ :=
    vr_montMul vc (pOut := spF + 880#32) (pA := spF + 3816#32) (pB := 0x6001_680c#32)
      (retPc := 0x6001332a#32) (c1 := c6)
      fr6 tr_b_mm2 hT2.2.2.1 hCal ⟨hVCal.1, hVCal.2⟩ hCalNW
      ⟨h880.2.1, Nat.le_of_lt h880.2.2⟩ h880.2.2
      ⟨h3816.2.1, Nat.le_of_lt h3816.2.2⟩ ⟨by decide, by decide⟩
      hBndWide.2 rodata_scalarRR_bnd hProdRR (by decide) hAt5
      (by have hRR := rodata_scalarRR_eq_word
          change pCal5 ⋆ pLoM464 ⋆ pLoM880 ⋆ fr5 = pCal5 ⋆ pLoM880 ⋆ pHi ⋆ pRRWord ⋆ pRoL ⋆ fr6
          dsimp only [fr5, fr4, fr6, pRoRR, pRRWord]; rw [hRR]; ac_rfl)
      (by dsimp only [c6]; rw [h3816Eq]; rfl)
  have hHiMEq : scalar29Val (fun i => hiMW i.val) =
      (scalar29Val (fun i => hiW i.val) * 2 ^ 261) % edL :=
    scalar29_mont_hi_eq hHiMLt (by rw [← rodata_scalarRR_val]; exact hHiMC)
  -- 7. `memcpy(sp+3816, sp+880, 36)` (`hiMW → sp+3816`)
  let pCal6 := (CryptoRegionV2.word spCal calWords calW6).asSep
  let pHiM880 := (CryptoRegionV2.word (spF + 880#32) 9 hiMW).asSep
  let fr7 := pRRWord ⋆ pRoL ⋆ fr6
  obtain ⟨s7, calW7, hAt7⟩ :=
    vr_memcpy (retPc := 0x60013340#32) (c1 := c6)
      fr7 tr_b_cp2 hT2.2.2.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW (by decide)
      h3816.2.1 h3816.2.2 h880.2.1 h880.2.2 (by decide) hAt6
      (by change pCal6 ⋆ pHiM880 ⋆ pHi ⋆ pRRWord ⋆ pRoL ⋆ fr6 = pCal6 ⋆ pHi ⋆ pHiM880 ⋆ fr7
          dsimp only [fr7]; ac_rfl)
      (by rw [h3816Eq]; rfl)
  -- 8. `memset(sp+880, 0, 36)`
  let pCal7 := (CryptoRegionV2.word spCal calWords calW7).asSep
  let pHiM3816 := (CryptoRegionV2.word (spF + 3816#32) 9 hiMW).asSep
  let fr8 := pCal7 ⋆ pHiM3816 ⋆ fr7
  obtain ⟨s8, hAt8⟩ :=
    vr_memset (retPc := 0x60013350#32) (c1 := c6)
      fr8 tr_b_ms36 hT2.2.2.2.2.1 (by decide) h880.2.1 h880.2.2 (by decide) hAt7
      (by change pCal7 ⋆ pHiM3816 ⋆ pHiM880 ⋆ fr7 = pHiM880 ⋆ fr8; dsimp only [fr8]; ac_rfl) rfl
  -- 9. 9-limb carry-add loop (`0x60013350..0x60013370`)
  let pZero880 := (CryptoRegionV2.word (spF + 880#32) 9 (fun _ => 0#32)).asSep
  let fr9 := pCal7 ⋆ pRRWord ⋆ pRoL ⋆ p1136w ⋆ p432i ⋆ p3696i ⋆ pH ⋆ pRWord ⋆ fr
  obtain ⟨s9, c9, hAt9, hC9S2⟩ :=
    vr_carry_add_loop (c0 := c6) fr9 hSpFAl hSpFNW rfl rfl hC3S3 rfl
      (hAt8.reframe (by
        change pZero880 ⋆ fr8 = pZero880 ⋆ pLoM464 ⋆ pHiM3816 ⋆ fr9
        dsimp only [fr8, fr7, fr6, fr9]; ac_rfl))
  have hSumLt261 : scalar29Val (fun i => loMW i.val) + scalar29Val (fun i => hiMW i.val) <
      2 ^ 261 := Nat.lt_trans (by omega : _ < 2 * edL) edL_double_lt_pow261
  obtain ⟨hAddBnd, hAddVal⟩ := scalar29_carryAdd_sound loMW hiMW hLoMB hHiMB hSumLt261
  -- 10. `Scalar29::sub_l(sp+3696, sp+880)` (`s3 := spF + 880`)
  let sumW := scalarAddLimb loMW hiMW
  let pSum := (CryptoRegionV2.word (spF + 880#32) 9 sumW).asSep
  let fr10 := pLoM464 ⋆ pHiM3816 ⋆ pRRWord ⋆ p1136w ⋆ p432i ⋆ pH ⋆ pRWord ⋆ fr
  obtain ⟨s10, c10, calW10, redW, hAt10, hC10S2, hC10S3, hRedBnd, hRedSub⟩ :=
    vr_subL vc (retPc := 0x60013386#32) (c1 := { c9 with s3 := spF + 880#32 })
      fr10 tr_b_subl hT2.2.2.2.2.2.2.2.1 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW
      h3696.1 h3696.2.2 ⟨h880.2.1, Nat.le_of_lt h880.2.2⟩ hAddBnd (by decide) hAt9
      (by change pSum ⋆ pLoM464 ⋆ pHiM3816 ⋆ fr9 = pCal7 ⋆ p3696i ⋆ pSum ⋆ pRoL ⋆ fr10
          dsimp only [fr9, fr10]; ac_rfl)
      (by rw [h3696Eq]; rfl)
  rw [hAddVal] at hRedSub
  obtain ⟨hRedMod, hRedLt⟩ := scalar29_fromBytesWide_sound hLoMLt hHiMLt hLoMEq hHiMEq hRedSub
  have hRedBnd8 : (redW 8).toNat < 2 ^ 24 := scalar29_limb8_lt_pow24 hRedLt
  -- 11. `Scalar29::to_bytes(sp+432, sp+3696)`
  let pCal10 := (CryptoRegionV2.word spCal calWords calW10).asSep
  let pRed := (CryptoRegionV2.word (spF + 3696#32) 9 redW).asSep
  let fr11 := pSum ⋆ pRoL ⋆ pLoM464 ⋆ pHiM3816 ⋆ pRRWord ⋆ p1136w ⋆ pH ⋆ pRWord ⋆ fr
  obtain ⟨s11, c11, calW11, hCanon, hAt11, hC11S2, hC11S3, hCanonVal⟩ :=
    vr_toBytes (retPc := 0x60013398#32) (c1 := c10)
      fr11 tr_b_tob hT2.2.2.2.2.2.2.2.2 (by omega) ⟨hVCal.1, hVCal.2⟩ hCalNW
      h432NW ⟨h3696.2.1, Nat.le_of_lt h3696.2.2⟩
      (fun i hi => hRedBnd i (by omega)) hRedBnd8 (by decide) hAt10
      (by change pCal10 ⋆ pRed ⋆ pSum ⋆ pRoL ⋆ fr10 = pCal10 ⋆ p432i ⋆ pRed ⋆ fr11
          dsimp only [fr10, fr11]; ac_rfl)
      (by rw [h3696Eq]; rfl)
  have hFinalEq : leBytesToNat ((List.range 32).map hCanon) =
      leBytesToNat ((List.range 64).map hB) % edL := by
    rw [hCanonVal, hRedMod, scalarWide_val w, leBytesToNat_64_eq_leWords16 hB]
  let pCal11 := (CryptoRegionV2.word spCal calWords calW11).asSep
  let pCanon := (CryptoRegionV2.byte (spF + 432#32) 32 hCanon).asSep
  refine ⟨s11, c11, calW11, loMW, sumW, w, redW, hiMW, hCanon, hAt11.reframe ?_,
    hC11S2.trans (hC10S2.trans (hC9S2.trans (hC3S2.trans hC2S2))), hC11S3.trans hC10S3,
    hFinalEq, hCanonVal.symm ▸ hRedLt⟩
  change pCal11 ⋆ pCanon ⋆ pRed ⋆ fr11 =
    pCal11 ⋆ pCanon ⋆ pLoM464 ⋆ pSum ⋆ p1136w ⋆ pRed ⋆ pHiM3816 ⋆ pH ⋆ pRoR ⋆ pRoRR ⋆ pRoL ⋆ fr
  dsimp only [fr11, pRoR, pRoRR, pRWord, pRRWord]
  rw [rodata_scalarR_eq_word, rodata_scalarRR_eq_word]; ac_rfl



end -- public section

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.vr_segment_b_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vr_segment_b_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
