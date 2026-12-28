/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.FeSqrKernel

/-!
# Core-0 `fe_mul`/`fe_dbl` & Core-1 `fe_dbl` Kernels (`P256.Ecdh3Bio.FeMulC0DblKernel`)

Verifies the remaining three field-arithmetic kernels specific to `p256_ecdh_3core_c0` and
`p256_ecdh_3core_c1` over `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`):
1. `reloc_blt_step`: relocatable signed `BLT` branch step lemma.
2. `feDblC0_spec`: Core 0's 4-byte `fe_dbl` (`c0@0x80c`, `mv a2, a1; j fe_add`) composed with
   `P256.Subr.FieldKernels.feAdd_spec`.
3. `feDblC1_spec`: Core 1's single-pass 180-byte alias-safe `fe_dbl` (`c1@0x1d8..0x28c`),
   proving `out.val < 2^256 ∧ out.val % p256 = (2 * x.val) % p256`.
4. `feMulC0_spec`: Core 0's 368-byte 2x-unrolled 4-limb `fe_mul` (`c0@0x818..0x988`, zero-`zero_w`
   Pass 1 via `bltz a0`, read-accumulate Pass 2) composed with `montRed8Lazy_spec`.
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

/-! ## 1. Relocatable `BLT` Branch Step & Core-0 `fe_dbl` (`c0@0x80c`) -/

private theorem int64_ofInt_toInt' (x : Int64) : Int64.ofInt x.toInt = x := by
  exact Int64.ofInt_toInt x

private theorem pcAt_even' {subrBase : BitVec 32} {off : Nat}
    (hal : subrBase.toNat % 2 = 0) (hoff : off % 2 = 0) :
    ((pcAt subrBase off).toBitVec.setWidth 32).toNat % 2 = 0 := by
  rw [pcAt_setWidth32, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Relocatable signed conditional branch (`BLT rs1, rs2, delta`) step under `CtProfile.bao1x`. -/
theorem reloc_blt_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {rs1 rs2 : Reg} {delta : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.BLT rs1 rs2 (.int64 delta)⟩))
    (hlo : (d.regs.get rs1).slt (d.regs.get rs2) = true → 0 ≤ (off : Int) + delta.toInt)
    (hhi : (d.regs.get rs1).slt (d.regs.get rs2) = true →
      subrBase.toNat + ((off : Int) + delta.toInt).toNat < 2 ^ 32)
    (hpar : (d.regs.get rs1).slt (d.regs.get rs2) = true →
      ((off : Int) + delta.toInt).toNat % 2 = 0)
    (hcont :
      let taken := (d.regs.get rs1).slt (d.regs.get rs2)
      let nextPc :=
        if taken then pcAt subrBase ((off : Int) + delta.toInt).toNat
        else pcAt subrBase (off + sz)
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨d, nextPc⟩, tr ++ [LeakEvent.fetch (subrBase + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
    Kraken.Effects.All]
  rw [pcAt_nextPc, pcAt_setWidth32]
  cases ht : (d.regs.get rs1).slt (d.regs.get rs2) with
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hcont ⊢
    exact hcont
  | true =>
    simp only [ht, ↓reduceIte] at hcont ⊢
    have hbt : pcAt subrBase off + delta = pcAt subrBase ((off : Int) + delta.toInt).toNat := by
      conv => lhs; rw [← int64_ofInt_toInt' delta]
      exact pcAt_add_int (hlo ht) (hhi ht) (by omega)
    have hev := pcAt_even' hal (hpar ht)
    rw [hbt]
    change Kraken.Effects.All _
      (if ((pcAt subrBase ((off : Int) + delta.toInt).toNat).toBitVec.setWidth 32).toNat % 2 = 0
        then Kraken.Effects.done
          { data := d,
            pc := Int64.ofBitVec (((pcAt subrBase
              ((off : Int) + delta.toInt).toNat).toBitVec.setWidth 32).zeroExtend 64) }
        else _)
    rw [hev, ite_eq_left rfl, pcAt_setWidth32]
    exact hcont

/-- Core 0 `fe_dbl` (`c0@0x80c`): `mv a2, a1; j fe_add` (4 bytes), alias-safe via `feAdd_spec`. -/
theorem feDblC0_spec {img : ByteArray}
    {baseAddr dblBase addBase foldBase outPtr xPtr : BitVec 32}
    {x old : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {deltaAdd deltaFold : Int64}
    (halImg : baseAddr.toNat % 2 = 0) (hfitImg : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hsubAdd : SubImageAt img feAddBodySubr baseAddr addBase)
    (hsubFold : SubImageAt img lazyFoldAddSubr baseAddr foldBase)
    (halAdd : addBase.toNat % 2 = 0) (halFold : foldBase.toNat % 2 = 0)
    (hDblOff : dblBase.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hDblGe : baseAddr.toNat ≤ dblBase.toNat)
    (hmvDec : decodeAt img (dblBase.toNat - baseAddr.toNat) = some (2, ⟨.ADD .a2 .x0 .a1⟩))
    (hjDblDec : decodeAt img (dblBase.toNat - baseAddr.toNat + 2) =
      some (2, ⟨.JAL .x0 (.int64 deltaAdd)⟩))
    (hjDblTgt : ((dblBase.toNat - baseAddr.toNat + 2 : Nat) : Int) + deltaAdd.toInt =
      ((addBase.toNat - baseAddr.toNat : Nat) : Int))
    (hjAddOff : addBase.toNat - baseAddr.toNat + 194 < img.size)
    (hjAddDec : decodeAt img (addBase.toNat - baseAddr.toNat + 194) =
      some (2, ⟨.JAL .x0 (.int64 deltaFold)⟩))
    (hjAddTgt : ((addBase.toNat - baseAddr.toNat + 194 : Nat) : Int) + deltaFold.toInt =
      ((foldBase.toNat - baseAddr.toNat : Nat) : Int))
    (houtAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr)
    (hrx : Fe8Readable d.dmem xPtr x)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val < 2 ^ 256 ∧
          out.val % p256 = (2 * x.val) % p256 ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++
          [LeakEvent.fetch dblBase 2, .fetch (dblBase + 2#32) 2, .jump] ++
          feAddBodyLeak addBase xPtr xPtr ++
          [LeakEvent.fetch (addBase + 194#32) 2, .jump] ++
          lazyFoldAddLeak foldBase outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt dblBase 0⟩, tr⟩ := by
  have hpc0 : pcAt dblBase 0 = pcAt baseAddr (dblBase.toNat - baseAddr.toNat) := by
    unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hpc0]
  have hmvBlk : decodeAluBlock img (dblBase.toNat - baseAddr.toNat) 1 =
      some [(2, .ADD .a2 .x0 .a1)] := by
    simp only [decodeAluBlock, hmvDec]
    rfl
  refine reloc_aluBlock_step [(2, .ADD .a2 .x0 .a1)] halImg hfitImg hmvBlk ?_
  have h2off : dblBase.toNat - baseAddr.toNat + blockByteSize [(2, .ADD .a2 .x0 .a1)] =
      dblBase.toNat - baseAddr.toNat + 2 := rfl
  rw [h2off]
  have hdbl2 : dblBase.toNat - baseAddr.toNat + 2 < img.size := by omega
  have hlo : 0 ≤ ((dblBase.toNat - baseAddr.toNat + 2 : Nat) : Int) + deltaAdd.toInt := by omega
  have htn : (((dblBase.toNat - baseAddr.toNat + 2 : Nat) : Int) + deltaAdd.toInt).toNat =
      addBase.toNat - baseAddr.toNat := by omega
  refine reloc_jal_step (sz := 2) (rd := .x0) (delta := deltaAdd) halImg hfitImg hdbl2 hjDblDec
    hlo (by have := hsubAdd.2.2.1; have := hsubAdd.1; omega) (by rw [htn]; omega) ?_
  have hx0 : ∀ v, (evalAluOps d.regs [(2, .ADD .a2 .x0 .a1)]).set .x0 v =
      evalAluOps d.regs [(2, .ADD .a2 .x0 .a1)] := fun v => by simp [RegFile.set]
  have hpcAdd : pcAt baseAddr
      (((dblBase.toNat - baseAddr.toNat + 2 : Nat) : Int) + deltaAdd.toInt).toNat =
      pcAt addBase 0 := by
    rw [htn]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    have := hsubAdd.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hx0, hpcAdd]
  have hregs : let rf1 := evalAluOps d.regs [(2, .ADD .a2 .x0 .a1)]
      rf1.get .a0 = outPtr ∧ rf1.get .a1 = xPtr ∧ rf1.get .a2 = xPtr ∧
      rf1.get .sp = d.regs.get .sp ∧ rf1.get .ra = d.regs.get .ra := by
    dsimp only [evalAluOps, evalAluOp32]
    refine ⟨(RegFile.get_set_of_ne _ (by decide) _).trans ha0,
      (RegFile.get_set_of_ne _ (by decide) _).trans ha1,
      by rw [RegFile.get_set_same _ (by decide), show d.regs.get .x0 = 0#32 from rfl,
        BitVec.zero_add, ha1],
      RegFile.get_set_of_ne _ (by decide) _, RegFile.get_set_of_ne _ (by decide) _⟩
  refine eventually_trans _ _ _ _
    (feAdd_spec halImg hfitImg hsubAdd hsubFold halAdd halFold hjAddOff hjAddDec hjAddTgt
      houtAl hxAl hxAl hregs.1 hregs.2.1 hregs.2.2.1 hrx hrx hmem) ?_
  rintro st ⟨hpc, ha0', hsp', hra', ⟨out, _, hlt, hmod, hdm'⟩, hlk⟩
  have hdb0 : baseAddr + BitVec.ofNat 32 (dblBase.toNat - baseAddr.toNat) = dblBase := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdb2 : baseAddr + BitVec.ofNat 32 (dblBase.toNat - baseAddr.toNat + 2) = dblBase + 2#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine .done _ ⟨by rw [hregs.2.2.2.2] at hpc; exact hpc, ha0', hsp'.trans hregs.2.2.2.1,
    hra'.trans hregs.2.2.2.2, ⟨out, hlt, ?_, hdm'⟩, ?_⟩
  · rw [hmod, show x.val + x.val = 2 * x.val by omega]
  · rw [hlk, hregs.2.2.2.2, aluBlockLeak, aluBlockLeak, hdb0, hdb2]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

/-! ## 2. Core-1 Single-Pass Alias-Safe `fe_dbl` (`c1@0x1d8..0x28c`, 180 B) -/

/-- Exact 180-byte single-pass `fe_dbl` (`FE_INCLUDE_DBL`) halfwords from `p256_ecdh_3core_c1`. -/
noncomputable def feDblC1Hws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c1 0x1d8 0x28c

noncomputable def feDblC1Subr : ByteArray :=
  bioHalfwordsToBytes feDblC1Hws

theorem feDblC1Subr_size : feDblC1Subr.size = 180 := by
  rw [feDblC1Subr, size_bioHalfwordsToBytes]; decide

theorem feDblC1_subimage_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) feDblC1Subr 0#32 0x1d8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-- `u32` left-shift-1 + top-bit carry identity. -/
private theorem u32_shl1_or_bit (x prevBit : BitVec 32) (hp : prevBit.toNat ≤ 1) :
    ((x <<< 1) ||| prevBit).toNat + 2 ^ 32 * (x.ushiftRight 31).toNat =
      2 * x.toNat + prevBit.toNat ∧ (x.ushiftRight 31).toNat ≤ 1 := by
  have hx := x.isLt
  have hshl : (x <<< 1).toNat = (2 * x.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hshr : (x.ushiftRight 31).toNat = x.toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hbit0 : (x <<< 1).toNat % 2 = 0 := by rw [hshl]; omega
  have hor : ((x <<< 1) ||| prevBit).toNat = (x <<< 1).toNat + prevBit.toNat := by
    rw [BitVec.toNat_or]
    rcases (by omega : prevBit.toNat = 0 ∨ prevBit.toNat = 1) with h0 | h1
    · rw [h0]; simp
    · rw [h1]
      have hlor1 : ∀ a : Nat, a % 2 = 0 → a ||| 1 = a + 1 := fun a ha => by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero]
          have h1 : (a + 1) % 2 = 1 := by omega
          simp [ha, h1]
        | succ k =>
          have h1s : Nat.testBit 1 (k + 1) = false := by
            have hdiv : 1 / 2 ^ (k + 1) = 0 :=
              Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          have ha1 : (a + 1) / 2 = a / 2 := by omega
          rw [Nat.testBit_or, h1s, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ, ha1]
      exact hlor1 _ hbit0
  omega

/-- `u32` subtraction with borrow identity. -/
private theorem u32_sub_borrow (a b : BitVec 32) :
    (a - b).toNat + b.toNat = a.toNat + 2 ^ 32 * (cond (a.ult b) 1#32 0#32).toNat ∧
    (cond (a.ult b) 1#32 0#32).toNat ≤ 1 := by
  have ha := a.isLt; have hb := b.isLt
  have hsub : (a - b).toNat = (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]
  cases hc : a.ult b
  · have hge : b.toNat ≤ a.toNat := by rw [BitVec.ult, decide_eq_false_iff_not] at hc; omega
    simp only [Bool.cond_false, BitVec.toNat_ofNat]; omega
  · have hlt : a.toNat < b.toNat := by rw [BitVec.ult, decide_eq_true_eq] at hc; exact hc
    simp only [Bool.cond_true, BitVec.toNat_ofNat]; omega

private theorem feDblC1_arith_int
    (B P x0 x1 x2 x3 x4 x5 x6 x7 s0 s1 s2 s3 s4 s5 s6 c u0 u1 u2 u3 u4 u5 u6 u7
     h k r0 c1 r1 c2 r2 c3 b3 r3 b4 r4 b5 r5 b6 d6 r6 b7 a5' r7 : Int)
    (hp : P = B ^ 8 - B ^ 7 + B ^ 6 + B ^ 3 - 1)
    (hsh0 : u0 + B * s0 = 2 * x0)
    (hsh1 : u1 + B * s1 = 2 * x1 + s0)
    (hsh2 : u2 + B * s2 = 2 * x2 + s1)
    (hsh3 : u3 + B * s3 = 2 * x3 + s2)
    (hsh4 : u4 + B * s4 = 2 * x4 + s3)
    (hsh5 : u5 + B * s5 = 2 * x5 + s4)
    (hsh6 : u6 + B * s6 = 2 * x6 + s5)
    (hsh7 : u7 + B * c = 2 * x7 + s6)
    (hk : k = c + h) (hr0 : r0 + B * c1 = u0 + k)
    (hr1 : r1 + B * c2 = u1 + c1) (hr2 : r2 + B * c3 = u2 + c2)
    (hb3 : b3 + c3 = k) (hr3 : r3 + b3 = u3 + B * b4)
    (hr4 : r4 + b4 = u4 + B * b5) (hr5 : r5 + b5 = u5 + B * b6)
    (hd6 : d6 = b6 + k) (hr6 : r6 + d6 = u6 + B * b7)
    (ha5 : a5' + b7 = k) (hr7 : r7 + B * h = u7 + a5') :
    (r0 + B * r1 + B ^ 2 * r2 + B ^ 3 * r3 + B ^ 4 * r4 + B ^ 5 * r5 +
      B ^ 6 * r6 + B ^ 7 * r7) + k * P =
    2 * (x0 + B * x1 + B ^ 2 * x2 + B ^ 3 * x3 + B ^ 4 * x4 + B ^ 5 * x5 +
      B ^ 6 * x6 + B ^ 7 * x7) := by
  have er0 : r0 = u0 + k - B * c1 := by omega
  have er1 : r1 = u1 + c1 - B * c2 := by omega
  have er2 : r2 = u2 + c2 - B * c3 := by omega
  have eb3 : b3 = k - c3 := by omega
  have er3 : r3 = u3 + B * b4 - b3 := by omega
  have er4 : r4 = u4 + B * b5 - b4 := by omega
  have er5 : r5 = u5 + B * b6 - b5 := by omega
  have er6 : r6 = u6 + B * b7 - d6 := by omega
  have ea5 : a5' = k - b7 := by omega
  have er7 : r7 = u7 + a5' - B * h := by omega
  have eu0 : u0 = 2 * x0 - B * s0 := by omega
  have eu1 : u1 = 2 * x1 + s0 - B * s1 := by omega
  have eu2 : u2 = 2 * x2 + s1 - B * s2 := by omega
  have eu3 : u3 = 2 * x3 + s2 - B * s3 := by omega
  have eu4 : u4 = 2 * x4 + s3 - B * s4 := by omega
  have eu5 : u5 = 2 * x5 + s4 - B * s5 := by omega
  have eu6 : u6 = 2 * x6 + s5 - B * s6 := by omega
  have eu7 : u7 = 2 * x7 + s6 - B * c := by omega
  rw [er0, er1, er2, er3, eb3, er4, er5, er6, hd6, er7, ea5,
      eu0, eu1, eu2, eu3, eu4, eu5, eu6, eu7, hk, hp]
  grind

private theorem feDblC1_arith_nat
    {x0 x1 x2 x3 x4 x5 x6 x7 s0 s1 s2 s3 s4 s5 s6 c u0 u1 u2 u3 u4 u5 u6 u7
     h k r0 c1 r1 c2 r2 c3 b3 r3 b4 r4 b5 r5 b6 d6 r6 b7 a5' r7 : Nat}
    (hsh0 : u0 + 2 ^ 32 * s0 = 2 * x0)
    (hsh1 : u1 + 2 ^ 32 * s1 = 2 * x1 + s0)
    (hsh2 : u2 + 2 ^ 32 * s2 = 2 * x2 + s1)
    (hsh3 : u3 + 2 ^ 32 * s3 = 2 * x3 + s2)
    (hsh4 : u4 + 2 ^ 32 * s4 = 2 * x4 + s3)
    (hsh5 : u5 + 2 ^ 32 * s5 = 2 * x5 + s4)
    (hsh6 : u6 + 2 ^ 32 * s6 = 2 * x6 + s5)
    (hsh7 : u7 + 2 ^ 32 * c = 2 * x7 + s6)
    (hk : k = c + h) (hr0 : r0 + 2 ^ 32 * c1 = u0 + k)
    (hr1 : r1 + 2 ^ 32 * c2 = u1 + c1) (hr2 : r2 + 2 ^ 32 * c3 = u2 + c2)
    (hb3 : b3 + c3 = k) (hr3 : r3 + b3 = u3 + 2 ^ 32 * b4)
    (hr4 : r4 + b4 = u4 + 2 ^ 32 * b5) (hr5 : r5 + b5 = u5 + 2 ^ 32 * b6)
    (hd6 : d6 = b6 + k) (hr6 : r6 + d6 = u6 + 2 ^ 32 * b7)
    (ha5 : a5' + b7 = k) (hr7 : r7 + 2 ^ 32 * h = u7 + a5') :
    (r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 + 2 ^ 128 * r4 + 2 ^ 160 * r5 +
      2 ^ 192 * r6 + 2 ^ 224 * r7) + k * p256 =
    2 * (x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 + 2 ^ 128 * x4 + 2 ^ 160 * x5 +
      2 ^ 192 * x6 + 2 ^ 224 * x7) := by
  have hpow : ∀ m : Nat, ((2 ^ 32 : Int) ^ m) = ((2 ^ (32 * m) : Nat) : Int) := fun m => by
    have h1 : (2 ^ 32 : Int) = ((2 ^ 32 : Nat) : Int) := by rfl
    rw [h1, ← Int.natCast_pow, ← Nat.pow_mul]
  have hpI : (p256 : Int) = (2 ^ 32 : Int) ^ 8 - (2 ^ 32 : Int) ^ 7 +
      (2 ^ 32 : Int) ^ 6 + (2 ^ 32 : Int) ^ 3 - 1 := by
    rw [p256_formula, hpow 8, hpow 7, hpow 6, hpow 3]
    have hle1 : 2 ^ 224 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    have hle2 : 1 ≤ 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 := by
      have : 1 ≤ 2 ^ 96 := Nat.one_le_pow _ _ (by decide)
      omega
    omega
  have hI := feDblC1_arith_int (2 ^ 32) p256 x0 x1 x2 x3 x4 x5 x6 x7
    s0 s1 s2 s3 s4 s5 s6 c u0 u1 u2 u3 u4 u5 u6 u7
    h k r0 c1 r1 c2 r2 c3 b3 r3 b4 r4 b5 r5 b6 d6 r6 b7 a5' r7 hpI
    (by exact_mod_cast hsh0) (by exact_mod_cast hsh1) (by exact_mod_cast hsh2)
    (by exact_mod_cast hsh3) (by exact_mod_cast hsh4) (by exact_mod_cast hsh5)
    (by exact_mod_cast hsh6) (by exact_mod_cast hsh7) (by exact_mod_cast hk)
    (by exact_mod_cast hr0) (by exact_mod_cast hr1) (by exact_mod_cast hr2)
    (by exact_mod_cast hb3) (by exact_mod_cast hr3) (by exact_mod_cast hr4)
    (by exact_mod_cast hr5) (by exact_mod_cast hd6) (by exact_mod_cast hr6)
    (by exact_mod_cast ha5) (by exact_mod_cast hr7)
  have hB1 : (2 ^ 32 : Int) = ((2 ^ 32 : Nat) : Int) := by simp
  rw [hpow 2, hpow 3, hpow 4, hpow 5, hpow 6, hpow 7, hB1] at hI
  exact Int.natCast_inj.mp (by
    simp only [Int.natCast_add, Int.natCast_mul]
    exact hI)

private theorem u32_add_toNat_of_lt {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem u32_sub_toNat_of_le {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat + b.toNat = a.toNat := by
  rw [BitVec.toNat_sub]
  have ha := a.isLt
  omega

private theorem dbl_carry_le_k (k u0 u1 u2 r0 r1 r2 c1 c2 c3 : Nat)
    (hu0 : u0 < 2 ^ 32) (hu1 : u1 < 2 ^ 32) (hu2 : u2 < 2 ^ 32) (_ : c3 ≤ 1)
    (hr0 : r0 + 2 ^ 32 * c1 = u0 + k) (hr1 : r1 + 2 ^ 32 * c2 = u1 + c1)
    (hr2 : r2 + 2 ^ 32 * c3 = u2 + c2) : c3 ≤ k := by omega

private theorem dbl_borrow_le_k (k u3 u4 u5 u6 b3 r3 b4 r4 b5 r5 b6 d6 r6 b7 : Nat)
    (_ : b7 ≤ 1) (hb3 : b3 ≤ k) (hr3 : r3 + b3 = u3 + 2 ^ 32 * b4)
    (hr4 : r4 + b4 = u4 + 2 ^ 32 * b5) (hr5 : r5 + b5 = u5 + 2 ^ 32 * b6)
    (hd6 : d6 = b6 + k) (hr6 : r6 + d6 = u6 + 2 ^ 32 * b7)
    (hr3lt : r3 < 2 ^ 32) (hr4lt : r4 < 2 ^ 32) (hr5lt : r5 < 2 ^ 32) (hr6lt : r6 < 2 ^ 32) :
    b7 ≤ k := by omega

private theorem dbl_r7_eq (u7 c h k b7 a5' r7 u7c : Nat)
    (hu7 : u7 < 2 ^ 32) (hu7c : u7c < 2 ^ 32) (hc : c ≤ 1) (hh : h ≤ 1) (hb7 : b7 ≤ 1)
    (huc : u7c + 2 ^ 32 * h = u7 + c) (hk : k = c + h) (ha5 : a5' + b7 = k)
    (hr7 : r7 = (u7 + a5') % 2 ^ 32) :
    r7 + 2 ^ 32 * h = u7 + a5' := by omega

/-- Pure 8-limb arithmetic soundness of `FE_INCLUDE_DBL`: `r.val + k * p256 = 2 * x.val`. -/
private theorem feDblC1_arith (x : Fe8)
    {c u7 k r0 c1 u1 r1 c2 u2 r2 c3 b3 u3 b4 r3 u4 b5 r4 u5 b6 r5 d6 u6 b7 r6 r7 : BitVec 32}
    (hc : x.l7.ushiftRight 31 = c) (hu7 : ((x.l7 <<< 1) ||| x.l6.ushiftRight 31) = u7)
    (hk : c + cond ((u7 + c).ult c) 1#32 0#32 = k) (hr0 : (x.l0 <<< 1) + k = r0)
    (hc1 : cond (r0.ult k) 1#32 0#32 = c1) (hu1 : ((x.l1 <<< 1) ||| x.l0.ushiftRight 31) = u1)
    (hr1 : u1 + c1 = r1) (hc2 : cond (r1.ult c1) 1#32 0#32 = c2)
    (hu2 : ((x.l2 <<< 1) ||| x.l1.ushiftRight 31) = u2) (hr2 : u2 + c2 = r2)
    (hc3 : cond (r2.ult c2) 1#32 0#32 = c3) (hb3 : k - c3 = b3)
    (hu3 : ((x.l3 <<< 1) ||| x.l2.ushiftRight 31) = u3)
    (hb4 : cond (u3.ult b3) 1#32 0#32 = b4) (hr3 : u3 - b3 = r3)
    (hu4 : ((x.l4 <<< 1) ||| x.l3.ushiftRight 31) = u4)
    (hb5 : cond (u4.ult b4) 1#32 0#32 = b5) (hr4 : u4 - b4 = r4)
    (hu5 : ((x.l5 <<< 1) ||| x.l4.ushiftRight 31) = u5)
    (hb6 : cond (u5.ult b5) 1#32 0#32 = b6) (hr5 : u5 - b5 = r5)
    (hd6 : b6 + k = d6) (hu6 : ((x.l6 <<< 1) ||| x.l5.ushiftRight 31) = u6)
    (hb7 : cond (u6.ult d6) 1#32 0#32 = b7) (hr6 : u6 - d6 = r6)
    (hr7 : u7 + (k - b7) = r7) :
    let out : Fe8 := ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
    out.val < 2 ^ 256 ∧ out.val % p256 = (2 * x.val) % p256 := by
  dsimp only
  have hsh0 : (x.l0 <<< 1).toNat + 2 ^ 32 * (x.l0.ushiftRight 31).toNat = 2 * x.l0.toNat ∧
      (x.l0.ushiftRight 31).toNat ≤ 1 := by
    have := u32_shl1_or_bit x.l0 0#32 (by decide)
    simpa using this
  obtain ⟨hsh1, hb1⟩ := u32_shl1_or_bit x.l1 (x.l0.ushiftRight 31) hsh0.2
  obtain ⟨hsh2, hb2⟩ := u32_shl1_or_bit x.l2 (x.l1.ushiftRight 31) hb1
  obtain ⟨hsh3, hb3s⟩ := u32_shl1_or_bit x.l3 (x.l2.ushiftRight 31) hb2
  obtain ⟨hsh4, hb4s⟩ := u32_shl1_or_bit x.l4 (x.l3.ushiftRight 31) hb3s
  obtain ⟨hsh5, hb5s⟩ := u32_shl1_or_bit x.l5 (x.l4.ushiftRight 31) hb4s
  obtain ⟨hsh6, hb6s⟩ := u32_shl1_or_bit x.l6 (x.l5.ushiftRight 31) hb5s
  obtain ⟨hsh7, hb7s⟩ := u32_shl1_or_bit x.l7 (x.l6.ushiftRight 31) hb6s
  rw [hu1] at hsh1; rw [hu2] at hsh2; rw [hu3] at hsh3; rw [hu4] at hsh4
  rw [hu5] at hsh5; rw [hu6] at hsh6; rw [hu7, hc] at hsh7; rw [hc] at hb7s
  obtain ⟨huc, hch⟩ := u32_add_cond_spec u7 c
  generalize cond ((u7 + c).ult c) 1#32 0#32 = h at hk huc hch
  have hkEq : k.toNat = c.toNat + h.toNat := by
    rw [← hk]
    exact u32_add_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hb7s hch) (by decide))
  obtain ⟨hr0', hc1'⟩ := u32_add_cond_spec (x.l0 <<< 1) k
  rw [hr0, hc1] at hr0' hc1'
  obtain ⟨hr1', hc2'⟩ := u32_add_cond_spec u1 c1
  rw [hr1, hc2] at hr1' hc2'
  obtain ⟨hr2', hc3'⟩ := u32_add_cond_spec u2 c2
  rw [hr2, hc3] at hr2' hc3'
  have hc3LeK : c3.toNat ≤ k.toNat :=
    dbl_carry_le_k k.toNat (x.l0 <<< 1).toNat u1.toNat u2.toNat r0.toNat r1.toNat r2.toNat
      c1.toNat c2.toNat c3.toNat (x.l0 <<< 1).isLt u1.isLt u2.isLt hc3' hr0' hr1' hr2'
  have hb3Eq : b3.toNat + c3.toNat = k.toNat := by
    rw [← hb3]
    exact u32_sub_toNat_of_le hc3LeK
  obtain ⟨hr3', hbb4⟩ := u32_sub_borrow u3 b3
  rw [hr3] at hr3'; rw [hb4] at hr3' hbb4
  obtain ⟨hr4', hbb5⟩ := u32_sub_borrow u4 b4
  rw [hr4] at hr4'; rw [hb5] at hr4' hbb5
  obtain ⟨hr5', hbb6⟩ := u32_sub_borrow u5 b5
  rw [hr5] at hr5'; rw [hb6] at hr5' hbb6
  have hkLe2 : k.toNat ≤ 2 := hkEq ▸ Nat.add_le_add hb7s hch
  have hd6Eq : d6.toNat = b6.toNat + k.toNat := by
    rw [← hd6]
    exact u32_add_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hbb6 hkLe2) (by decide))
  obtain ⟨hr6', hbb7⟩ := u32_sub_borrow u6 d6
  rw [hr6] at hr6'; rw [hb7] at hr6' hbb7
  have hb3LeK : b3.toNat ≤ k.toNat := hb3Eq ▸ Nat.le_add_right _ _
  have hb7LeK : b7.toNat ≤ k.toNat :=
    dbl_borrow_le_k k.toNat u3.toNat u4.toNat u5.toNat u6.toNat b3.toNat r3.toNat
      b4.toNat r4.toNat b5.toNat r5.toNat b6.toNat d6.toNat r6.toNat b7.toNat
      hbb7 hb3LeK hr3' hr4' hr5' hd6Eq hr6' r3.isLt r4.isLt r5.isLt r6.isLt
  have ha5Eq : (k - b7).toNat + b7.toNat = k.toNat := u32_sub_toNat_of_le hb7LeK
  generalize k - b7 = a5' at ha5Eq hr7
  have hr7Eq : r7.toNat + 2 ^ 32 * h.toNat = u7.toNat + a5'.toNat :=
    dbl_r7_eq u7.toNat c.toNat h.toNat k.toNat b7.toNat a5'.toNat r7.toNat (u7 + c).toNat
      u7.isLt (u7 + c).isLt hb7s hch hbb7 huc hkEq ha5Eq (by rw [← hr7, BitVec.toNat_add])
  let out : Fe8 := ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  refine ⟨out.val_lt, ?_⟩
  have hRel : out.val + k.toNat * p256 = 2 * x.val :=
    feDblC1_arith_nat hsh0.1 hsh1 hsh2 hsh3 hsh4 hsh5 hsh6 hsh7 hkEq hr0' hr1' hr2' hb3Eq hr3'
      hr4' hr5' hd6Eq hr6' ha5Eq hr7Eq
  rw [← hRel, Nat.add_mul_mod_self_right]

noncomputable def feDblC1Leak (base outPtr xPtr : BitVec 32) (retAddr : BitVec 32) : LeakTrace 32 :=
  [LeakEvent.fetch base 2, .load (xPtr + 28#32) .W32,
   .fetch (base + 0x02#32) 2, .load (xPtr + 24#32) .W32,
   .fetch (base + 0x04#32) 4, .fetch (base + 0x08#32) 4, .fetch (base + 0x0c#32) 4,
   .fetch (base + 0x10#32) 2, .fetch (base + 0x12#32) 2, .fetch (base + 0x14#32) 4,
   .fetch (base + 0x18#32) 4, .fetch (base + 0x1c#32) 2,
   .fetch (base + 0x1e#32) 2, .load xPtr .W32,
   .fetch (base + 0x20#32) 4, .fetch (base + 0x24#32) 2, .fetch (base + 0x26#32) 2,
   .fetch (base + 0x28#32) 2, .store outPtr .W32,
   .fetch (base + 0x2a#32) 2, .load (xPtr + 4#32) .W32,
   .fetch (base + 0x2c#32) 4, .fetch (base + 0x30#32) 4, .fetch (base + 0x34#32) 2,
   .fetch (base + 0x36#32) 2, .fetch (base + 0x38#32) 2,
   .fetch (base + 0x3a#32) 2, .store (outPtr + 4#32) .W32,
   .fetch (base + 0x3c#32) 4,
   .fetch (base + 0x40#32) 4, .load (xPtr + 8#32) .W32,
   .fetch (base + 0x44#32) 4, .fetch (base + 0x48#32) 2, .fetch (base + 0x4a#32) 2,
   .fetch (base + 0x4c#32) 2,
   .fetch (base + 0x4e#32) 2, .store (outPtr + 8#32) .W32,
   .fetch (base + 0x50#32) 4, .fetch (base + 0x54#32) 4,
   .fetch (base + 0x58#32) 4, .load (xPtr + 12#32) .W32,
   .fetch (base + 0x5c#32) 4, .fetch (base + 0x60#32) 2, .fetch (base + 0x62#32) 2,
   .fetch (base + 0x64#32) 4, .fetch (base + 0x68#32) 4,
   .fetch (base + 0x6c#32) 2, .store (outPtr + 12#32) .W32,
   .fetch (base + 0x6e#32) 2, .load (xPtr + 16#32) .W32,
   .fetch (base + 0x70#32) 4, .fetch (base + 0x74#32) 2, .fetch (base + 0x76#32) 2,
   .fetch (base + 0x78#32) 4, .fetch (base + 0x7c#32) 4,
   .fetch (base + 0x80#32) 2, .store (outPtr + 16#32) .W32,
   .fetch (base + 0x82#32) 2, .load (xPtr + 20#32) .W32,
   .fetch (base + 0x84#32) 4, .fetch (base + 0x88#32) 2, .fetch (base + 0x8a#32) 2,
   .fetch (base + 0x8c#32) 4, .fetch (base + 0x90#32) 4,
   .fetch (base + 0x94#32) 2, .store (outPtr + 20#32) .W32,
   .fetch (base + 0x96#32) 2, .fetch (base + 0x98#32) 2, .fetch (base + 0x9a#32) 2,
   .fetch (base + 0x9c#32) 4, .fetch (base + 0xa0#32) 4, .fetch (base + 0xa4#32) 4,
   .fetch (base + 0xa8#32) 4,
   .fetch (base + 0xac#32) 2, .store (outPtr + 24#32) .W32,
   .fetch (base + 0xae#32) 2,
   .fetch (base + 0xb0#32) 2, .store (outPtr + 28#32) .W32,
   .fetch (base + 0xb2#32) 2, .jalr (retAddr &&& ~~~1#32)]

/-- `Std.ExtHashMap.emp`-terminated contiguous word array (definitionally equal to `fe8At` on 8
limbs). -/
noncomputable def wordsAtE (base : BitVec 32) : List (BitVec 32) → Mem 32 → Prop
  | [] => Std.ExtHashMap.emp
  | w :: rest => Eq ((UInt32.ofBitVec w).At base) ⋆ wordsAtE (base + 4#32) rest

private theorem wordsAtE_split (base : BitVec 32) (ws : List (BitVec 32)) (i : Nat)
    (hi : i < ws.length) :
    ∀ (dm : Mem 32) (R : Mem 32 → Prop), (dm =⋆ wordsAtE base ws ⋆ R) →
      ∃ F, (dm =⋆ Eq ((UInt32.ofBitVec (ws[i]'hi)).At (base + BitVec.ofNat 32 (4 * i))) ⋆ F) ∧
        ∀ w' dm',
          (dm' =⋆ Eq ((UInt32.ofBitVec w').At (base + BitVec.ofNat 32 (4 * i))) ⋆ F) →
          (dm' =⋆ wordsAtE base (ws.set i w') ⋆ R) := by
  induction ws generalizing base i with
  | nil => simp at hi
  | cons hd tl ih =>
    intro dm R hmem
    cases i with
    | zero =>
      refine ⟨wordsAtE (base + 4#32) tl ⋆ R, ?_, fun w' dm' h' => ?_⟩
      · simp only [wordsAtE, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hmem ⊢
        ecancel
      · simp only [List.set_cons_zero, wordsAtE, Nat.mul_zero, BitVec.add_zero] at h' ⊢
        ecancel
    | succ k =>
      have hk : k < tl.length := by simp at hi; omega
      have hmem' : dm =⋆ wordsAtE (base + 4#32) tl ⋆ (Eq ((UInt32.ofBitVec hd).At base) ⋆ R) := by
        simp only [wordsAtE] at hmem; ecancel
      obtain ⟨F, hF, hRest⟩ := ih (base + 4#32) k hk dm _ hmem'
      have haddr : base + 4#32 + BitVec.ofNat 32 (4 * k) = base + BitVec.ofNat 32 (4 * (k + 1)) :=
        by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr] at hF
      refine ⟨F, hF, fun w' dm' h' => ?_⟩
      have h1 := hRest w' dm' (haddr.symm ▸ h')
      have h2 : dm' =⋆ Eq ((UInt32.ofBitVec hd).At base) ⋆
          wordsAtE (base + 4#32) (tl.set k w') ⋆ R := by ecancel
      simpa only [List.set_cons_succ, wordsAtE] using h2

private theorem wordsAtE_read_cell {dm : Mem 32} {base : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} (hmem : dm =⋆ wordsAtE base ws ⋆ R) (i : Nat) (hi : i < ws.length) :
    ∃ F, dm =⋆ Eq ((UInt32.ofBitVec (ws[i]'hi)).At (base + BitVec.ofNat 32 (4 * i))) ⋆ F :=
  let ⟨F, hF, _⟩ := wordsAtE_split base ws i hi dm R hmem
  ⟨F, hF⟩

/-- Alias-safe `fe8At` limb list equivalence: `fe8At ptr x = wordsAtE ptr [l0..l7]`. -/
theorem fe8At_eq_wordsAt (ptr : BitVec 32) (x : Fe8) :
    fe8At ptr x = wordsAtE ptr [x.l0, x.l1, x.l2, x.l3, x.l4, x.l5, x.l6, x.l7] := by
  have h1 : ptr + 4#32 + 4#32 = ptr + 8#32 := by rw [BitVec.add_assoc]; rfl
  have h2 : ptr + 8#32 + 4#32 = ptr + 12#32 := by rw [BitVec.add_assoc]; rfl
  have h3 : ptr + 12#32 + 4#32 = ptr + 16#32 := by rw [BitVec.add_assoc]; rfl
  have h4 : ptr + 16#32 + 4#32 = ptr + 20#32 := by rw [BitVec.add_assoc]; rfl
  have h5 : ptr + 20#32 + 4#32 = ptr + 24#32 := by rw [BitVec.add_assoc]; rfl
  have h6 : ptr + 24#32 + 4#32 = ptr + 28#32 := by rw [BitVec.add_assoc]; rfl
  simp only [fe8At, wordsAtE, h1, h2, h3, h4, h5, h6, Std.ExtHashMap.sep_emp,
    Std.ExtHashMap.sep_assoc]

private def dblKOps : List (Nat × Operation) :=
  [(4, .ADDI .tp .a3 (.int64 0)), (4, .SRLI .a5 .a2 31), (4, .SRLI .a3 .a3 31),
   (2, .SLLI .a2 .a2 1), (2, .OR .a2 .a2 .a3), (4, .ADD .a3 .a2 .a5),
   (4, .SLTU .a4 .a3 .a5), (2, .ADD .a5 .a5 .a4)]

private def dblL0Ops : List (Nat × Operation) :=
  [(4, .SRLI .s0 .a3 31), (2, .SLLI .a3 .a3 1), (2, .ADD .a3 .a3 .a5)]

private def dblL1Ops : List (Nat × Operation) :=
  [(4, .SLTU .t0 .a3 .a5), (4, .SRLI .s1 .a4 31), (2, .SLLI .a4 .a4 1),
   (2, .OR .a4 .a4 .s0), (2, .ADD .a4 .a4 .t0)]

private def dblL2Ops : List (Nat × Operation) :=
  [(4, .SRLI .s0 .a3 31), (2, .SLLI .a3 .a3 1), (2, .OR .a3 .a3 .s1), (2, .ADD .a3 .a3 .t0)]

private def dblL3Ops : List (Nat × Operation) :=
  [(4, .SRLI .s1 .a4 31), (2, .SLLI .a4 .a4 1), (2, .OR .a4 .a4 .s0),
   (4, .SLTU .t1 .a4 .t0), (4, .SUB .a4 .a4 .t0)]

private def dblL4Ops : List (Nat × Operation) :=
  [(4, .SRLI .s0 .a4 31), (2, .SLLI .a4 .a4 1), (2, .OR .a4 .a4 .s1),
   (4, .SLTU .t0 .a4 .t1), (4, .SUB .a4 .a4 .t1)]

private def dblL5Ops : List (Nat × Operation) :=
  [(4, .SRLI .s1 .a4 31), (2, .SLLI .a4 .a4 1), (2, .OR .a4 .a4 .s0),
   (4, .SLTU .a3 .a4 .t0), (4, .SUB .a4 .a4 .t0)]

private def dblL6Ops : List (Nat × Operation) :=
  [(2, .ADD .a3 .a3 .a5), (2, .ADD .a4 .x0 .tp), (2, .SLLI .a4 .a4 1),
   (4, .OR .a4 .a4 .s1), (4, .SLTU .t0 .a4 .a3), (4, .SUB .a4 .a4 .a3),
   (4, .SUB .a5 .a5 .t0)]

private def dblKPost (rf rf' : RegFile 32) : Prop :=
  let c := (rf.get .a2).ushiftRight 31
  let u7 := ((rf.get .a2) <<< 1) ||| (rf.get .a3).ushiftRight 31
  rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .sp = rf.get .sp ∧
  rf'.get .ra = rf.get .ra ∧ rf'.get .a2 = u7 ∧ rf'.get .tp = rf.get .a3 ∧
  rf'.get .a5 = c + cond ((u7 + c).ult c) 1#32 0#32

private theorem eval_dblKOps (rf : RegFile 32) : dblKPost rf (evalAluOps rf dblKOps) := by
  cases rf
  dsimp only [dblKPost, dblKOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, BitVec.add_zero _, rfl⟩

private def dblL0Post (rf rf' : RegFile 32) : Prop :=
  rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .sp = rf.get .sp ∧
  rf'.get .ra = rf.get .ra ∧ rf'.get .a2 = rf.get .a2 ∧ rf'.get .tp = rf.get .tp ∧
  rf'.get .a5 = rf.get .a5 ∧ rf'.get .s0 = (rf.get .a3).ushiftRight 31 ∧
  rf'.get .a3 = ((rf.get .a3) <<< 1) + rf.get .a5

private theorem eval_dblL0Ops (rf : RegFile 32) : dblL0Post rf (evalAluOps rf dblL0Ops) := by
  cases rf
  dsimp only [dblL0Post, dblL0Ops, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def dblL1Post (rf rf' : RegFile 32) : Prop :=
  let c1 := cond ((rf.get .a3).ult (rf.get .a5)) 1#32 0#32
  rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .sp = rf.get .sp ∧
  rf'.get .ra = rf.get .ra ∧ rf'.get .a2 = rf.get .a2 ∧ rf'.get .tp = rf.get .tp ∧
  rf'.get .a5 = rf.get .a5 ∧ rf'.get .s1 = (rf.get .a4).ushiftRight 31 ∧
  rf'.get .t0 = c1 ∧ rf'.get .a4 = (((rf.get .a4) <<< 1) ||| rf.get .s0) + c1

private theorem eval_dblL1Ops (rf : RegFile 32) : dblL1Post rf (evalAluOps rf dblL1Ops) := by
  cases rf
  dsimp only [dblL1Post, dblL1Ops, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def dblL2Post (rf rf' : RegFile 32) : Prop :=
  rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .sp = rf.get .sp ∧
  rf'.get .ra = rf.get .ra ∧ rf'.get .a2 = rf.get .a2 ∧ rf'.get .tp = rf.get .tp ∧
  rf'.get .a5 = rf.get .a5 ∧ rf'.get .s0 = (rf.get .a3).ushiftRight 31 ∧
  rf'.get .t0 = rf.get .t0 ∧
  rf'.get .a3 = (((rf.get .a3) <<< 1) ||| rf.get .s1) + rf.get .t0

private theorem eval_dblL2Ops (rf : RegFile 32) : dblL2Post rf (evalAluOps rf dblL2Ops) := by
  cases rf
  dsimp only [dblL2Post, dblL2Ops, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def dblL3Post (rf rf' : RegFile 32) : Prop :=
  let u3 := ((rf.get .a4) <<< 1) ||| rf.get .s0
  rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .sp = rf.get .sp ∧
  rf'.get .ra = rf.get .ra ∧ rf'.get .a2 = rf.get .a2 ∧ rf'.get .tp = rf.get .tp ∧
  rf'.get .a5 = rf.get .a5 ∧ rf'.get .s1 = (rf.get .a4).ushiftRight 31 ∧
  rf'.get .t1 = cond (u3.ult (rf.get .t0)) 1#32 0#32 ∧ rf'.get .a4 = u3 - rf.get .t0

private theorem eval_dblL3Ops (rf : RegFile 32) : dblL3Post rf (evalAluOps rf dblL3Ops) := by
  cases rf
  dsimp only [dblL3Post, dblL3Ops, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def dblL4Post (rf rf' : RegFile 32) : Prop :=
  let u4 := ((rf.get .a4) <<< 1) ||| rf.get .s1
  rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .sp = rf.get .sp ∧
  rf'.get .ra = rf.get .ra ∧ rf'.get .a2 = rf.get .a2 ∧ rf'.get .tp = rf.get .tp ∧
  rf'.get .a5 = rf.get .a5 ∧ rf'.get .s0 = (rf.get .a4).ushiftRight 31 ∧
  rf'.get .t0 = cond (u4.ult (rf.get .t1)) 1#32 0#32 ∧ rf'.get .a4 = u4 - rf.get .t1

private theorem eval_dblL4Ops (rf : RegFile 32) : dblL4Post rf (evalAluOps rf dblL4Ops) := by
  cases rf
  dsimp only [dblL4Post, dblL4Ops, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def dblL5Post (rf rf' : RegFile 32) : Prop :=
  let u5 := ((rf.get .a4) <<< 1) ||| rf.get .s0
  rf'.get .a0 = rf.get .a0 ∧ rf'.get .sp = rf.get .sp ∧
  rf'.get .ra = rf.get .ra ∧ rf'.get .a2 = rf.get .a2 ∧ rf'.get .tp = rf.get .tp ∧
  rf'.get .a5 = rf.get .a5 ∧ rf'.get .s1 = (rf.get .a4).ushiftRight 31 ∧
  rf'.get .a3 = cond (u5.ult (rf.get .t0)) 1#32 0#32 ∧ rf'.get .a4 = u5 - rf.get .t0

private theorem eval_dblL5Ops (rf : RegFile 32) : dblL5Post rf (evalAluOps rf dblL5Ops) := by
  cases rf
  dsimp only [dblL5Post, dblL5Ops, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def dblL6Post (rf rf' : RegFile 32) : Prop :=
  let d6 := rf.get .a3 + rf.get .a5
  let u6 := ((rf.get .tp) <<< 1) ||| rf.get .s1
  let b7 := cond (u6.ult d6) 1#32 0#32
  rf'.get .a0 = rf.get .a0 ∧ rf'.get .sp = rf.get .sp ∧
  rf'.get .ra = rf.get .ra ∧ rf'.get .a2 = rf.get .a2 ∧
  rf'.get .a4 = u6 - d6 ∧ rf'.get .a5 = rf.get .a5 - b7

private theorem eval_dblL6Ops (rf : RegFile 32) : dblL6Post rf (evalAluOps rf dblL6Ops) := by
  cases rf
  dsimp only [dblL6Post, dblL6Ops, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> simp

private def dblB3Ops : List (Nat × Operation) :=
  [(4, .SLTU .t0 .a3 .t0), (4, .SUB .t0 .a5 .t0)]

private noncomputable def checkDblDecs1 (hws : List (BitVec 16)) : Bool :=
  decide (decodeHwsAt hws (0 / 2) = some (2, ⟨.LW .a2 ⟨.a1, .int64 28⟩⟩)) &&
  decide (decodeHwsAt hws (2 / 2) = some (2, ⟨.LW .a3 ⟨.a1, .int64 24⟩⟩)) &&
  decide (decodeHwsAluBlock hws (4 / 2) dblKOps.length = some dblKOps) &&
  decide (decodeHwsAt hws (0x1e / 2) = some (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x20 / 2) dblL0Ops.length = some dblL0Ops) &&
  decide (decodeHwsAt hws (0x28 / 2) = some (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩)) &&
  decide (decodeHwsAt hws (0x2a / 2) = some (2, ⟨.LW .a4 ⟨.a1, .int64 4⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x2c / 2) dblL1Ops.length = some dblL1Ops) &&
  decide (decodeHwsAt hws (0x3a / 2) = some (2, ⟨.SW .a4 ⟨.a0, .int64 4⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x3c / 2) 1 = some [(4, .SLTU .t0 .a4 .t0)]) &&
  decide (decodeHwsAt hws (0x40 / 2) = some (4, ⟨.LW .a3 ⟨.a1, .int64 8⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x44 / 2) dblL2Ops.length = some dblL2Ops) &&
  decide (decodeHwsAt hws (0x4e / 2) = some (2, ⟨.SW .a3 ⟨.a0, .int64 8⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x50 / 2) dblB3Ops.length = some dblB3Ops)

private noncomputable def checkDblDecs2 (hws : List (BitVec 16)) : Bool :=
  decide (decodeHwsAt hws (0x58 / 2) = some (4, ⟨.LW .a4 ⟨.a1, .int64 12⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x5c / 2) dblL3Ops.length = some dblL3Ops) &&
  decide (decodeHwsAt hws (0x6c / 2) = some (2, ⟨.SW .a4 ⟨.a0, .int64 12⟩⟩)) &&
  decide (decodeHwsAt hws (0x6e / 2) = some (2, ⟨.LW .a4 ⟨.a1, .int64 16⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x70 / 2) dblL4Ops.length = some dblL4Ops) &&
  decide (decodeHwsAt hws (0x80 / 2) = some (2, ⟨.SW .a4 ⟨.a0, .int64 16⟩⟩)) &&
  decide (decodeHwsAt hws (0x82 / 2) = some (2, ⟨.LW .a4 ⟨.a1, .int64 20⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x84 / 2) dblL5Ops.length = some dblL5Ops) &&
  decide (decodeHwsAt hws (0x94 / 2) = some (2, ⟨.SW .a4 ⟨.a0, .int64 20⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x96 / 2) dblL6Ops.length = some dblL6Ops) &&
  decide (decodeHwsAt hws (0xac / 2) = some (2, ⟨.SW .a4 ⟨.a0, .int64 24⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0xae / 2) 1 = some [(2, .ADD .a2 .a2 .a5)]) &&
  decide (decodeHwsAt hws (0xb0 / 2) = some (2, ⟨.SW .a2 ⟨.a0, .int64 28⟩⟩)) &&
  decide (decodeHwsAt hws (0xb2 / 2) = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩))

private theorem dbl_decs_1_b : checkDblDecs1 feDblC1Hws = true := by decide +kernel

private theorem dbl_decs_2_b : checkDblDecs2 feDblC1Hws = true := by decide +kernel

private theorem dbl_decs_1 :
    decodeAt feDblC1Subr 0 = some (2, ⟨.LW .a2 ⟨.a1, .int64 28⟩⟩) ∧
    decodeAt feDblC1Subr 2 = some (2, ⟨.LW .a3 ⟨.a1, .int64 24⟩⟩) ∧
    decodeAluBlock feDblC1Subr 4 dblKOps.length = some dblKOps ∧
    decodeAt feDblC1Subr 0x1e = some (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩) ∧
    decodeAluBlock feDblC1Subr 0x20 dblL0Ops.length = some dblL0Ops ∧
    decodeAt feDblC1Subr 0x28 = some (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩) ∧
    decodeAt feDblC1Subr 0x2a = some (2, ⟨.LW .a4 ⟨.a1, .int64 4⟩⟩) ∧
    decodeAluBlock feDblC1Subr 0x2c dblL1Ops.length = some dblL1Ops ∧
    decodeAt feDblC1Subr 0x3a = some (2, ⟨.SW .a4 ⟨.a0, .int64 4⟩⟩) ∧
    decodeAluBlock feDblC1Subr 0x3c 1 = some [(4, .SLTU .t0 .a4 .t0)] ∧
    decodeAt feDblC1Subr 0x40 = some (4, ⟨.LW .a3 ⟨.a1, .int64 8⟩⟩) ∧
    decodeAluBlock feDblC1Subr 0x44 dblL2Ops.length = some dblL2Ops ∧
    decodeAt feDblC1Subr 0x4e = some (2, ⟨.SW .a3 ⟨.a0, .int64 8⟩⟩) ∧
    decodeAluBlock feDblC1Subr 0x50 dblB3Ops.length = some dblB3Ops := by
  have h := dbl_decs_1_b
  simp only [checkDblDecs1, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩
  exact ⟨decodeAt_of_hws rfl h1, decodeAt_of_hws rfl h2, decodeAluBlock_of_hws rfl h3,
    decodeAt_of_hws rfl h4, decodeAluBlock_of_hws rfl h5, decodeAt_of_hws rfl h6,
    decodeAt_of_hws rfl h7, decodeAluBlock_of_hws rfl h8, decodeAt_of_hws rfl h9,
    decodeAluBlock_of_hws (ops := [(4, .SLTU .t0 .a4 .t0)]) rfl h10,
    decodeAt_of_hws rfl h11, decodeAluBlock_of_hws rfl h12, decodeAt_of_hws rfl h13,
    decodeAluBlock_of_hws rfl h14⟩

private theorem dbl_decs_2 :
    decodeAt feDblC1Subr 0x58 = some (4, ⟨.LW .a4 ⟨.a1, .int64 12⟩⟩) ∧
    decodeAluBlock feDblC1Subr 0x5c dblL3Ops.length = some dblL3Ops ∧
    decodeAt feDblC1Subr 0x6c = some (2, ⟨.SW .a4 ⟨.a0, .int64 12⟩⟩) ∧
    decodeAt feDblC1Subr 0x6e = some (2, ⟨.LW .a4 ⟨.a1, .int64 16⟩⟩) ∧
    decodeAluBlock feDblC1Subr 0x70 dblL4Ops.length = some dblL4Ops ∧
    decodeAt feDblC1Subr 0x80 = some (2, ⟨.SW .a4 ⟨.a0, .int64 16⟩⟩) ∧
    decodeAt feDblC1Subr 0x82 = some (2, ⟨.LW .a4 ⟨.a1, .int64 20⟩⟩) ∧
    decodeAluBlock feDblC1Subr 0x84 dblL5Ops.length = some dblL5Ops ∧
    decodeAt feDblC1Subr 0x94 = some (2, ⟨.SW .a4 ⟨.a0, .int64 20⟩⟩) ∧
    decodeAluBlock feDblC1Subr 0x96 dblL6Ops.length = some dblL6Ops ∧
    decodeAt feDblC1Subr 0xac = some (2, ⟨.SW .a4 ⟨.a0, .int64 24⟩⟩) ∧
    decodeAluBlock feDblC1Subr 0xae 1 = some [(2, .ADD .a2 .a2 .a5)] ∧
    decodeAt feDblC1Subr 0xb0 = some (2, ⟨.SW .a2 ⟨.a0, .int64 28⟩⟩) ∧
    decodeAt feDblC1Subr 0xb2 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by
  have h := dbl_decs_2_b
  simp only [checkDblDecs2, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩
  exact ⟨decodeAt_of_hws rfl h1, decodeAluBlock_of_hws rfl h2, decodeAt_of_hws rfl h3,
    decodeAt_of_hws rfl h4, decodeAluBlock_of_hws rfl h5, decodeAt_of_hws rfl h6,
    decodeAt_of_hws rfl h7, decodeAluBlock_of_hws rfl h8, decodeAt_of_hws rfl h9,
    decodeAluBlock_of_hws rfl h10, decodeAt_of_hws rfl h11,
    decodeAluBlock_of_hws (ops := [(2, .ADD .a2 .a2 .a5)]) rfl h12,
    decodeAt_of_hws rfl h13, decodeAt_of_hws rfl h14⟩

private theorem reloc_alu_cont {subr : ByteArray} {subrBase : BitVec 32} {off nextOff : Nat}
    {ops : List (Nat × Operation)} {d : MachineData 32} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop} {P : RegFile 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hdec : decodeAluBlock subr off ops.length = some ops)
    (hnext : off + blockByteSize ops = nextOff)
    (hEval : P (evalAluOps d.regs ops))
    (hcont : ∀ rf' : RegFile 32, P rf' →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨{ regs := rf', dmem := d.dmem, csrs := d.csrs }, pcAt subrBase nextOff⟩,
         tr ++ aluBlockLeak subrBase off ops⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine reloc_aluBlock_step ops hal hfit hdec ?_
  rw [hnext]
  exact hcont _ hEval

/-- Chunk 1 of Core-1 `fe_dbl` (`+0x00..+0x58`): computes `k`, `u7`, stores `r0..r2`, computes `b3`.
-/
private theorem feDblC1_chunk1_spec {subrBase outPtr xPtr : BitVec 32}
    {x old : Fe8} {c u7 k r0 c1 u1 r1 c2 u2 r2 c3 b3 : BitVec 32}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feDblC1Subr.size ≤ 2 ^ 32)
    (houtAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr)
    (hc : x.l7.ushiftRight 31 = c) (hu7 : ((x.l7 <<< 1) ||| x.l6.ushiftRight 31) = u7)
    (hk : c + cond ((u7 + c).ult c) 1#32 0#32 = k) (hr0 : (x.l0 <<< 1) + k = r0)
    (hc1 : cond (r0.ult k) 1#32 0#32 = c1) (hu1 : ((x.l1 <<< 1) ||| x.l0.ushiftRight 31) = u1)
    (hr1 : u1 + c1 = r1) (hc2 : cond (r1.ult c1) 1#32 0#32 = c2)
    (hu2 : ((x.l2 <<< 1) ||| x.l1.ushiftRight 31) = u2) (hr2 : u2 + c2 = r2)
    (hc3 : cond (r2.ult c2) 1#32 0#32 = c3) (hb3 : k - c3 = b3)
    (hmem : d.dmem =⋆ wordsAtE outPtr [old.l0, old.l1, old.l2, old.l3, old.l4, old.l5, old.l6,
      old.l7] ⋆ R)
    (hx76 : (∃ F, d.dmem =⋆ Eq ((UInt32.ofBitVec x.l7).At (xPtr + 28#32)) ⋆ F) ∧
            (∃ F, d.dmem =⋆ Eq ((UInt32.ofBitVec x.l6).At (xPtr + 24#32)) ⋆ F) ∧
            (∃ F, d.dmem =⋆ Eq ((UInt32.ofBitVec x.l0).At xPtr) ⋆ F))
    (hx1 : ∀ w0 dm, (dm =⋆ wordsAtE outPtr [w0, old.l1, old.l2, old.l3, old.l4, old.l5, old.l6,
      old.l7] ⋆ R) →
      ∃ F, dm =⋆ Eq ((UInt32.ofBitVec x.l1).At (xPtr + 4#32)) ⋆ F)
    (hx2 : ∀ w0 w1 dm, (dm =⋆ wordsAtE outPtr [w0, w1, old.l2, old.l3, old.l4, old.l5, old.l6,
      old.l7] ⋆ R) →
      ∃ F, dm =⋆ Eq ((UInt32.ofBitVec x.l2).At (xPtr + 8#32)) ⋆ F) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feDblC1Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x58 ∧
        st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .a1 = xPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .a2 = u7 ∧ st.ms.data.regs.get .tp = x.l6 ∧
        st.ms.data.regs.get .a5 = k ∧ st.ms.data.regs.get .s0 = x.l2.ushiftRight 31 ∧
        st.ms.data.regs.get .t0 = b3 ∧
        (st.ms.data.dmem =⋆ wordsAtE outPtr [r0, r1, r2, old.l3, old.l4, old.l5, old.l6,
          old.l7] ⋆ R) ∧
        st.leak = tr ++
          [LeakEvent.fetch subrBase 2, .load (xPtr + 28#32) .W32,
           .fetch (subrBase + 0x02#32) 2, .load (xPtr + 24#32) .W32,
           .fetch (subrBase + 0x04#32) 4, .fetch (subrBase + 0x08#32) 4,
             .fetch (subrBase + 0x0c#32) 4,
           .fetch (subrBase + 0x10#32) 2, .fetch (subrBase + 0x12#32) 2,
             .fetch (subrBase + 0x14#32) 4,
           .fetch (subrBase + 0x18#32) 4, .fetch (subrBase + 0x1c#32) 2,
           .fetch (subrBase + 0x1e#32) 2, .load xPtr .W32,
           .fetch (subrBase + 0x20#32) 4, .fetch (subrBase + 0x24#32) 2,
             .fetch (subrBase + 0x26#32) 2,
           .fetch (subrBase + 0x28#32) 2, .store outPtr .W32,
           .fetch (subrBase + 0x2a#32) 2, .load (xPtr + 4#32) .W32,
           .fetch (subrBase + 0x2c#32) 4, .fetch (subrBase + 0x30#32) 4,
             .fetch (subrBase + 0x34#32) 2,
           .fetch (subrBase + 0x36#32) 2, .fetch (subrBase + 0x38#32) 2,
           .fetch (subrBase + 0x3a#32) 2, .store (outPtr + 4#32) .W32,
           .fetch (subrBase + 0x3c#32) 4,
           .fetch (subrBase + 0x40#32) 4, .load (xPtr + 8#32) .W32,
           .fetch (subrBase + 0x44#32) 4, .fetch (subrBase + 0x48#32) 2,
             .fetch (subrBase + 0x4a#32) 2,
           .fetch (subrBase + 0x4c#32) 2,
           .fetch (subrBase + 0x4e#32) 2, .store (outPtr + 8#32) .W32,
           .fetch (subrBase + 0x50#32) 4, .fetch (subrBase + 0x54#32) 4])
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz := feDblC1Subr_size
  rcases hx76 with ⟨⟨F7, hF7⟩, ⟨F6, hF6⟩, ⟨F0, hF0⟩⟩
  have hd1 := dbl_decs_1
  have ha1_1 : (d.regs.set .a2 x.l7).get .a1 = xPtr := by
    rw [RegFile.get_set_of_ne _ (by decide), ha1]
  refine reloc_lw_step (off := 0) (sz := 2) (rd := .a2) (rs1 := .a1) (imm := 28)
    (v := x.l7) (R := F7) hal hfit (by omega) hd1.1
    (by rw [ha1]; exact hF7) (by rw [ha1]; exact isAligned_add_mul4 hxAl 7) ?_
  refine reloc_lw_step (off := 2) (sz := 2) (rd := .a3) (rs1 := .a1) (imm := 24)
    (v := x.l6) (R := F6) hal hfit (by omega) hd1.2.1
    (by rw [ha1_1]; exact hF6) (by rw [ha1_1]; exact isAligned_add_mul4 hxAl 6) ?_
  refine reloc_alu_cont (nextOff :=
    0x1e) hal hfit hd1.2.2.1 rfl (eval_dblKOps _) fun rfK hrfKE => ?_
  dsimp only [dblKPost] at hrfKE
  have hGK : ∀ r, r ≠ .a2 → r ≠ .a3 → ((d.regs.set .a2 x.l7).set .a3 x.l6).get r = d.regs.get r :=
    fun r h2 h3 => (RegFile.get_set_of_ne _ h3.symm _).trans (RegFile.get_set_of_ne _ h2.symm _)
  have hKA2 : ((d.regs.set .a2 x.l7).set .a3 x.l6).get .a2 = x.l7 :=
    (RegFile.get_set_of_ne _ (by decide) _).trans (RegFile.get_set_same _ (by decide) _)
  have hKA3 : ((d.regs.set .a2 x.l7).set .a3 x.l6).get .a3 = x.l6 :=
    RegFile.get_set_same _ (by decide) _
  simp only [hKA2, hKA3, hGK .a0 (by decide) (by decide), hGK .a1 (by decide) (by decide),
    hGK .sp (by decide) (by decide), hGK .ra (by decide) (by decide), ha0, ha1,
    hc, hu7, hk] at hrfKE
  refine reloc_lw_step (off := 0x1e) (sz := 2) (rd := .a3) (rs1 := .a1) (imm := 0)
    (v := x.l0) (R := F0) hal hfit (by omega) hd1.2.2.2.1
    (by rw [hrfKE.2.1]; simpa using hF0) (by rw [hrfKE.2.1]; simpa using hxAl) ?_
  refine reloc_alu_cont (nextOff :=
    0x28) hal hfit hd1.2.2.2.2.1 rfl (eval_dblL0Ops _) fun rf0 hrf0E => ?_
  dsimp only [dblL0Post] at hrf0E
  have hG0 : ∀ r, r ≠ .a3 → (rfK.set .a3 x.l0).get r = rfK.get r :=
    fun r hr => RegFile.get_set_of_ne _ hr.symm _
  have hS0 : (rfK.set .a3 x.l0).get .a3 = x.l0 := RegFile.get_set_same _ (by decide) _
  simp only [hS0, hG0 .a0 (by decide), hG0 .a1 (by decide),
    hG0 .sp (by decide), hG0 .ra (by decide), hG0 .a2 (by decide), hG0 .tp (by decide),
    hG0 .a5 (by decide), hrfKE.1, hrfKE.2.1, hrfKE.2.2.1, hrfKE.2.2.2.1, hrfKE.2.2.2.2.1,
    hrfKE.2.2.2.2.2.1, hrfKE.2.2.2.2.2.2, hr0] at hrf0E
  obtain ⟨Fw0, hFw0, hFw0Set⟩ := wordsAtE_split outPtr
    [old.l0, old.l1, old.l2, old.l3, old.l4, old.l5, old.l6, old.l7] 0 (by simp) d.dmem R hmem
  refine reloc_sw_step (off := 0x28) (sz := 2) (rs1 := .a0) (rs2 := .a3) (imm := 0)
    (old := old.l0) (R := Fw0) hal hfit (by omega) hd1.2.2.2.2.2.1
    (by rw [hrf0E.1]; simpa using hFw0) (by rw [hrf0E.1]; simpa using houtAl) fun dm0 hdm0 => ?_
  have hdm0W : dm0 =⋆ wordsAtE outPtr [r0, old.l1, old.l2, old.l3, old.l4, old.l5, old.l6,
    old.l7] ⋆ R := by
    apply hFw0Set; rw [hrf0E.1, hrf0E.2.2.2.2.2.2.2.2] at hdm0; simpa using hdm0
  obtain ⟨F1, hF1⟩ := hx1 r0 dm0 hdm0W
  refine reloc_lw_step (off := 0x2a) (sz := 2) (rd := .a4) (rs1 := .a1) (imm := 4)
    (v := x.l1) (R := F1) hal hfit (by omega) hd1.2.2.2.2.2.2.1
    (by rw [hrf0E.2.1]; exact hF1) (by rw [hrf0E.2.1]; exact isAligned_add_mul4 hxAl 1) ?_
  refine reloc_alu_cont (nextOff :=
    0x3a) hal hfit hd1.2.2.2.2.2.2.2.1 rfl (eval_dblL1Ops _) fun rf1 hrf1E => ?_
  dsimp only [dblL1Post] at hrf1E
  have hG1 : ∀ r, r ≠ .a4 → (rf0.set .a4 x.l1).get r = rf0.get r :=
    fun r hr => RegFile.get_set_of_ne _ hr.symm _
  have hS1 : (rf0.set .a4 x.l1).get .a4 = x.l1 := RegFile.get_set_same _ (by decide) _
  simp only [hS1, hG1 .a0 (by decide), hG1 .a1 (by decide),
    hG1 .sp (by decide), hG1 .ra (by decide), hG1 .a2 (by decide), hG1 .tp (by decide),
    hG1 .a5 (by decide), hG1 .s0 (by decide), hG1 .a3 (by decide),
    hrf0E.1, hrf0E.2.1, hrf0E.2.2.1, hrf0E.2.2.2.1, hrf0E.2.2.2.2.1, hrf0E.2.2.2.2.2.1,
    hrf0E.2.2.2.2.2.2.1, hrf0E.2.2.2.2.2.2.2.1, hrf0E.2.2.2.2.2.2.2.2, hc1, hu1, hr1] at hrf1E
  obtain ⟨Fw1, hFw1, hFw1Set⟩ := wordsAtE_split outPtr
    [r0, old.l1, old.l2, old.l3, old.l4, old.l5, old.l6, old.l7] 1 (by simp) dm0 R hdm0W
  refine reloc_sw_step (off := 0x3a) (sz := 2) (rs1 := .a0) (rs2 := .a4) (imm := 4)
    (old := old.l1) (R := Fw1) hal hfit (by omega) hd1.2.2.2.2.2.2.2.2.1
    (by rw [hrf1E.1]; exact hFw1) (by rw [hrf1E.1]; exact isAligned_add_mul4 houtAl 1) fun dm1 hdm1
      => ?_
  have hdm1W : dm1 =⋆ wordsAtE outPtr [r0, r1, old.l2, old.l3, old.l4, old.l5, old.l6,
    old.l7] ⋆ R := by
    apply hFw1Set; rw [hrf1E.1, hrf1E.2.2.2.2.2.2.2.2.2] at hdm1; exact hdm1
  refine reloc_aluBlock_step [(4, .SLTU .t0 .a4 .t0)] hal hfit hd1.2.2.2.2.2.2.2.2.2.1 ?_
  have h40 : 0x3a + 2 + blockByteSize [(4, .SLTU .t0 .a4 .t0)] = 0x40 := rfl
  rw [h40]
  obtain ⟨rf1c, hrf1c⟩ : ∃ r, evalAluOps rf1 [(4, .SLTU .t0 .a4 .t0)] = r := ⟨_, rfl⟩
  have hrf1cE : rf1c.get .a0 = outPtr ∧ rf1c.get .a1 = xPtr ∧ rf1c.get .sp = d.regs.get .sp ∧
      rf1c.get .ra = d.regs.get .ra ∧ rf1c.get .a2 = u7 ∧ rf1c.get .tp = x.l6 ∧
      rf1c.get .a5 = k ∧ rf1c.get .s1 = x.l1.ushiftRight 31 ∧ rf1c.get .t0 = c2 := by
    rw [← hrf1c]; dsimp only [evalAluOps, evalAluOp32]
    refine ⟨(RegFile.get_set_of_ne _ (by decide) _).trans hrf1E.1,
      (RegFile.get_set_of_ne _ (by decide) _).trans hrf1E.2.1,
      (RegFile.get_set_of_ne _ (by decide) _).trans hrf1E.2.2.1,
      (RegFile.get_set_of_ne _ (by decide) _).trans hrf1E.2.2.2.1,
      (RegFile.get_set_of_ne _ (by decide) _).trans hrf1E.2.2.2.2.1,
      (RegFile.get_set_of_ne _ (by decide) _).trans hrf1E.2.2.2.2.2.1,
      (RegFile.get_set_of_ne _ (by decide) _).trans hrf1E.2.2.2.2.2.2.1,
      (RegFile.get_set_of_ne _ (by decide) _).trans hrf1E.2.2.2.2.2.2.2.1,
      by rw [RegFile.get_set_same _ (by decide), hrf1E.2.2.2.2.2.2.2.2.2,
        hrf1E.2.2.2.2.2.2.2.2.1, hc2]⟩
  rw [hrf1c]
  obtain ⟨F2, hF2⟩ := hx2 r0 r1 dm1 hdm1W
  refine reloc_lw_step (off := 0x40) (sz := 4) (rd := .a3) (rs1 := .a1) (imm := 8)
    (v := x.l2) (R := F2) hal hfit (by omega) hd1.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hrf1cE.2.1]; exact hF2) (by rw [hrf1cE.2.1]; exact isAligned_add_mul4 hxAl 2) ?_
  refine reloc_alu_cont (nextOff :=
    0x4e) hal hfit hd1.2.2.2.2.2.2.2.2.2.2.2.1 rfl (eval_dblL2Ops _) fun rf2 hrf2E => ?_
  dsimp only [dblL2Post] at hrf2E
  have hG2 : ∀ r, r ≠ .a3 → (rf1c.set .a3 x.l2).get r = rf1c.get r :=
    fun r hr => RegFile.get_set_of_ne _ hr.symm _
  have hS2 : (rf1c.set .a3 x.l2).get .a3 = x.l2 := RegFile.get_set_same _ (by decide) _
  simp only [hS2, hG2 .a0 (by decide), hG2 .a1 (by decide),
    hG2 .sp (by decide), hG2 .ra (by decide), hG2 .a2 (by decide), hG2 .tp (by decide),
    hG2 .a5 (by decide), hG2 .s1 (by decide), hG2 .t0 (by decide),
    hrf1cE.1, hrf1cE.2.1, hrf1cE.2.2.1, hrf1cE.2.2.2.1, hrf1cE.2.2.2.2.1, hrf1cE.2.2.2.2.2.1,
    hrf1cE.2.2.2.2.2.2.1, hrf1cE.2.2.2.2.2.2.2.1, hrf1cE.2.2.2.2.2.2.2.2, hu2, hr2] at hrf2E
  obtain ⟨Fw2, hFw2, hFw2Set⟩ := wordsAtE_split outPtr
    [r0, r1, old.l2, old.l3, old.l4, old.l5, old.l6, old.l7] 2 (by simp) dm1 R hdm1W
  refine reloc_sw_step (off := 0x4e) (sz := 2) (rs1 := .a0) (rs2 := .a3) (imm := 8)
    (old := old.l2) (R := Fw2) hal hfit (by omega) hd1.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hrf2E.1]; exact hFw2) (by rw [hrf2E.1]; exact isAligned_add_mul4 houtAl 2) fun dm2 hdm2
      => ?_
  have hdm2W : dm2 =⋆ wordsAtE outPtr [r0, r1, r2, old.l3, old.l4, old.l5, old.l6, old.l7] ⋆ R := by
    apply hFw2Set; rw [hrf2E.1, hrf2E.2.2.2.2.2.2.2.2.2] at hdm2; exact hdm2
  refine reloc_aluBlock_step dblB3Ops hal hfit hd1.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_
  have h58 : 0x4e + 2 + blockByteSize dblB3Ops = 0x58 := rfl
  rw [h58]
  obtain ⟨rf2c, hrf2c⟩ : ∃ r, evalAluOps rf2 dblB3Ops = r := ⟨_, rfl⟩
  have hrf2cE : rf2c.get .a0 = outPtr ∧ rf2c.get .a1 = xPtr ∧ rf2c.get .sp = d.regs.get .sp ∧
      rf2c.get .ra = d.regs.get .ra ∧ rf2c.get .a2 = u7 ∧ rf2c.get .tp = x.l6 ∧
      rf2c.get .a5 = k ∧ rf2c.get .s0 = x.l2.ushiftRight 31 ∧ rf2c.get .t0 = b3 := by
    rw [← hrf2c]; dsimp only [dblB3Ops, evalAluOps, evalAluOp32]
    refine ⟨by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrf2E.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrf2E.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrf2E.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrf2E.2.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrf2E.2.2.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrf2E.2.2.2.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrf2E.2.2.2.2.2.2.1,
      by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hrf2E.2.2.2.2.2.2.2.1,
      by rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), hrf2E.2.2.2.2.2.2.1, hrf2E.2.2.2.2.2.2.2.2.2,
        hrf2E.2.2.2.2.2.2.2.2.1, hc3, hb3]⟩
  rw [hrf2c]
  refine .done _ ⟨rfl, hrf2cE.1, hrf2cE.2.1, hrf2cE.2.2.1, hrf2cE.2.2.2.1, hrf2cE.2.2.2.2.1,
    hrf2cE.2.2.2.2.2.1, hrf2cE.2.2.2.2.2.2.1, hrf2cE.2.2.2.2.2.2.2.1, hrf2cE.2.2.2.2.2.2.2.2,
    hdm2W, ?_⟩
  rw [ha1, ha1_1, hrfKE.2.1, hrf0E.1, hrf0E.2.1, hrf1E.1, hrf1cE.2.1, hrf2E.1]
  have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  simp only [dblKOps, dblL0Ops, dblL1Ops, dblL2Ops, dblB3Ops, aluBlockLeak, hz0, BitVec.add_zero,
    List.append_assoc, List.cons_append, List.nil_append]; rfl

/-- Core 1 single-pass `fe_dbl` spec (`c1@0x1d8..0x28c`), supporting BOTH disjoint (`outPtr ≠ xPtr`)
and in-place (`outPtr = xPtr`) via the per-step `hxStep` readability premise! -/
theorem feDblC1_spec_gen {subrBase outPtr xPtr : BitVec 32}
    {x old : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feDblC1Subr.size ≤ 2 ^ 32)
    (houtAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr)
    (hmem : d.dmem =⋆ wordsAtE outPtr [old.l0, old.l1, old.l2, old.l3, old.l4, old.l5, old.l6,
      old.l7] ⋆ R)
    -- `x[k]` is readable after limbs `0..k-1` of `outPtr` have been overwritten (true for both
    -- disjoint & alias!):
    (hx76 : (∃ F, d.dmem =⋆ Eq ((UInt32.ofBitVec x.l7).At (xPtr + 28#32)) ⋆ F) ∧
            (∃ F, d.dmem =⋆ Eq ((UInt32.ofBitVec x.l6).At (xPtr + 24#32)) ⋆ F) ∧
            (∃ F, d.dmem =⋆ Eq ((UInt32.ofBitVec x.l0).At xPtr) ⋆ F))
    (hx1 : ∀ w0 dm, (dm =⋆ wordsAtE outPtr [w0, old.l1, old.l2, old.l3, old.l4, old.l5, old.l6,
      old.l7] ⋆ R) →
      ∃ F, dm =⋆ Eq ((UInt32.ofBitVec x.l1).At (xPtr + 4#32)) ⋆ F)
    (hx2 : ∀ w0 w1 dm, (dm =⋆ wordsAtE outPtr [w0, w1, old.l2, old.l3, old.l4, old.l5, old.l6,
      old.l7] ⋆ R) →
      ∃ F, dm =⋆ Eq ((UInt32.ofBitVec x.l2).At (xPtr + 8#32)) ⋆ F)
    (hx3 : ∀ w0 w1 w2 dm, (dm =⋆ wordsAtE outPtr [w0, w1, w2, old.l3, old.l4, old.l5, old.l6,
      old.l7] ⋆ R) →
      ∃ F, dm =⋆ Eq ((UInt32.ofBitVec x.l3).At (xPtr + 12#32)) ⋆ F)
    (hx4 : ∀ w0 w1 w2 w3 dm, (dm =⋆ wordsAtE outPtr [w0, w1, w2, w3, old.l4, old.l5, old.l6,
      old.l7] ⋆ R) →
      ∃ F, dm =⋆ Eq ((UInt32.ofBitVec x.l4).At (xPtr + 16#32)) ⋆ F)
    (hx5 : ∀ w0 w1 w2 w3 w4 dm, (dm =⋆ wordsAtE outPtr [w0, w1, w2, w3, w4, old.l5, old.l6,
      old.l7] ⋆ R) →
      ∃ F, dm =⋆ Eq ((UInt32.ofBitVec x.l5).At (xPtr + 20#32)) ⋆ F) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feDblC1Subr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val < 2 ^ 256 ∧
          out.val % p256 = (2 * x.val) % p256 ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ feDblC1Leak subrBase outPtr xPtr (d.regs.get .ra))
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz := feDblC1Subr_size
  obtain ⟨c, hc⟩ : ∃ v, x.l7.ushiftRight 31 = v := ⟨_, rfl⟩
  obtain ⟨u7, hu7⟩ : ∃ v, ((x.l7 <<< 1) ||| x.l6.ushiftRight 31) = v := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ v, c + cond ((u7 + c).ult c) 1#32 0#32 = v := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ v, (x.l0 <<< 1) + k = v := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ v, cond (r0.ult k) 1#32 0#32 = v := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ v, ((x.l1 <<< 1) ||| x.l0.ushiftRight 31) = v := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ v, u1 + c1 = v := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ v, cond (r1.ult c1) 1#32 0#32 = v := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, ((x.l2 <<< 1) ||| x.l1.ushiftRight 31) = v := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ v, u2 + c2 = v := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ v, cond (r2.ult c2) 1#32 0#32 = v := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ v, k - c3 = v := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ v, ((x.l3 <<< 1) ||| x.l2.ushiftRight 31) = v := ⟨_, rfl⟩
  obtain ⟨b4, hb4⟩ : ∃ v, cond (u3.ult b3) 1#32 0#32 = v := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ v, u3 - b3 = v := ⟨_, rfl⟩
  obtain ⟨u4, hu4⟩ : ∃ v, ((x.l4 <<< 1) ||| x.l3.ushiftRight 31) = v := ⟨_, rfl⟩
  obtain ⟨b5, hb5⟩ : ∃ v, cond (u4.ult b4) 1#32 0#32 = v := ⟨_, rfl⟩
  obtain ⟨r4, hr4⟩ : ∃ v, u4 - b4 = v := ⟨_, rfl⟩
  obtain ⟨u5, hu5⟩ : ∃ v, ((x.l5 <<< 1) ||| x.l4.ushiftRight 31) = v := ⟨_, rfl⟩
  obtain ⟨b6, hb6⟩ : ∃ v, cond (u5.ult b5) 1#32 0#32 = v := ⟨_, rfl⟩
  obtain ⟨r5, hr5⟩ : ∃ v, u5 - b5 = v := ⟨_, rfl⟩
  obtain ⟨d6, hd6⟩ : ∃ v, b6 + k = v := ⟨_, rfl⟩
  obtain ⟨u6, hu6⟩ : ∃ v, ((x.l6 <<< 1) ||| x.l5.ushiftRight 31) = v := ⟨_, rfl⟩
  obtain ⟨b7, hb7⟩ : ∃ v, cond (u6.ult d6) 1#32 0#32 = v := ⟨_, rfl⟩
  obtain ⟨r6, hr6⟩ : ∃ v, u6 - d6 = v := ⟨_, rfl⟩
  obtain ⟨r7, hr7⟩ : ∃ v, u7 + (k - b7) = v := ⟨_, rfl⟩
  -- Chunk 2: +0x58 .. +0xb4 (L3, L4, L5, L6, L7, ret)
  refine eventually_trans _ _ _ _
    (feDblC1_chunk1_spec hal hfit houtAl hxAl ha0 ha1 hc hu7 hk hr0 hc1 hu1 hr1 hc2 hu2 hr2 hc3 hb3
      hmem hx76 hx1 hx2) ?_
  rintro ⟨⟨d3, pc3⟩, tr3⟩ ⟨hpc3, ha03, ha13, hsp3, hra3, ha23, htp3, ha53, hs03, ht03, hdm3, hlk3⟩
  dsimp only at hpc3 ha03 ha13 hsp3 hra3 ha23 htp3 ha53 hs03 ht03 hdm3 hlk3
  subst hpc3 hlk3
  have hd2 := dbl_decs_2
  -- L3
  obtain ⟨F3, hF3⟩ := hx3 r0 r1 r2 d3.dmem hdm3
  refine reloc_lw_step (off := 0x58) (sz := 4) (rd := .a4) (rs1 := .a1) (imm := 12)
    (v := x.l3) (R := F3) hal hfit (by omega) hd2.1
    (by rw [ha13]; exact hF3) (by rw [ha13]; exact isAligned_add_mul4 hxAl 3) ?_
  refine reloc_alu_cont (nextOff := 0x6c) hal hfit hd2.2.1 rfl (eval_dblL3Ops _) fun rf3 hrf3E => ?_
  dsimp only [dblL3Post] at hrf3E
  have hG3 : ∀ r, r ≠ .a4 → (d3.regs.set .a4 x.l3).get r = d3.regs.get r :=
    fun r hr => RegFile.get_set_of_ne _ hr.symm _
  have hS3 : (d3.regs.set .a4 x.l3).get .a4 = x.l3 := RegFile.get_set_same _ (by decide) _
  simp only [hS3, hG3 .a0 (by decide), hG3 .a1 (by decide),
    hG3 .sp (by decide), hG3 .ra (by decide), hG3 .a2 (by decide), hG3 .tp (by decide),
    hG3 .a5 (by decide), hG3 .s0 (by decide), hG3 .t0 (by decide),
    ha03, ha13, hsp3, hra3, ha23, htp3, ha53, hs03, ht03, hu3, hb4, hr3] at hrf3E
  obtain ⟨Fw3, hFw3, hFw3Set⟩ := wordsAtE_split outPtr
    [r0, r1, r2, old.l3, old.l4, old.l5, old.l6, old.l7] 3 (by simp) d3.dmem R hdm3
  refine reloc_sw_step (off := 0x6c) (sz := 2) (rs1 := .a0) (rs2 := .a4) (imm := 12)
    (old := old.l3) (R := Fw3) hal hfit (by omega) hd2.2.2.1
    (by rw [hrf3E.1]; exact hFw3) (by rw [hrf3E.1]; exact isAligned_add_mul4 houtAl 3) fun dm3 hdm3'
      => ?_
  have hdm3W : dm3 =⋆ wordsAtE outPtr [r0, r1, r2, r3, old.l4, old.l5, old.l6, old.l7] ⋆ R := by
    apply hFw3Set; rw [hrf3E.1, hrf3E.2.2.2.2.2.2.2.2.2] at hdm3'; exact hdm3'
  -- L4
  obtain ⟨F4, hF4⟩ := hx4 r0 r1 r2 r3 dm3 hdm3W
  refine reloc_lw_step (off := 0x6e) (sz := 2) (rd := .a4) (rs1 := .a1) (imm := 16)
    (v := x.l4) (R := F4) hal hfit (by omega) hd2.2.2.2.1
    (by rw [hrf3E.2.1]; exact hF4) (by rw [hrf3E.2.1]; exact isAligned_add_mul4 hxAl 4) ?_
  refine reloc_alu_cont (nextOff :=
    0x80) hal hfit hd2.2.2.2.2.1 rfl (eval_dblL4Ops _) fun rf4 hrf4E => ?_
  dsimp only [dblL4Post] at hrf4E
  have hG4 : ∀ r, r ≠ .a4 → (rf3.set .a4 x.l4).get r = rf3.get r :=
    fun r hr => RegFile.get_set_of_ne _ hr.symm _
  have hS4 : (rf3.set .a4 x.l4).get .a4 = x.l4 := RegFile.get_set_same _ (by decide) _
  simp only [hS4, hG4 .a0 (by decide), hG4 .a1 (by decide),
    hG4 .sp (by decide), hG4 .ra (by decide), hG4 .a2 (by decide), hG4 .tp (by decide),
    hG4 .a5 (by decide), hG4 .s1 (by decide), hG4 .t1 (by decide),
    hrf3E.1, hrf3E.2.1, hrf3E.2.2.1, hrf3E.2.2.2.1, hrf3E.2.2.2.2.1, hrf3E.2.2.2.2.2.1,
    hrf3E.2.2.2.2.2.2.1, hrf3E.2.2.2.2.2.2.2.1, hrf3E.2.2.2.2.2.2.2.2.1, hu4, hb5, hr4] at hrf4E
  obtain ⟨Fw4, hFw4, hFw4Set⟩ := wordsAtE_split outPtr
    [r0, r1, r2, r3, old.l4, old.l5, old.l6, old.l7] 4 (by simp) dm3 R hdm3W
  refine reloc_sw_step (off := 0x80) (sz := 2) (rs1 := .a0) (rs2 := .a4) (imm := 16)
    (old := old.l4) (R := Fw4) hal hfit (by omega) hd2.2.2.2.2.2.1
    (by rw [hrf4E.1]; exact hFw4) (by rw [hrf4E.1]; exact isAligned_add_mul4 houtAl 4) fun dm4 hdm4
      => ?_
  have hdm4W : dm4 =⋆ wordsAtE outPtr [r0, r1, r2, r3, r4, old.l5, old.l6, old.l7] ⋆ R := by
    apply hFw4Set; rw [hrf4E.1, hrf4E.2.2.2.2.2.2.2.2.2] at hdm4; exact hdm4
  -- L5
  obtain ⟨F5, hF5⟩ := hx5 r0 r1 r2 r3 r4 dm4 hdm4W
  refine reloc_lw_step (off := 0x82) (sz := 2) (rd := .a4) (rs1 := .a1) (imm := 20)
    (v := x.l5) (R := F5) hal hfit (by omega) hd2.2.2.2.2.2.2.1
    (by rw [hrf4E.2.1]; exact hF5) (by rw [hrf4E.2.1]; exact isAligned_add_mul4 hxAl 5) ?_
  refine reloc_alu_cont (nextOff :=
    0x94) hal hfit hd2.2.2.2.2.2.2.2.1 rfl (eval_dblL5Ops _) fun rf5 hrf5E => ?_
  dsimp only [dblL5Post] at hrf5E
  have hG5 : ∀ r, r ≠ .a4 → (rf4.set .a4 x.l5).get r = rf4.get r :=
    fun r hr => RegFile.get_set_of_ne _ hr.symm _
  have hS5 : (rf4.set .a4 x.l5).get .a4 = x.l5 := RegFile.get_set_same _ (by decide) _
  simp only [hS5, hG5 .a0 (by decide),
    hG5 .sp (by decide), hG5 .ra (by decide), hG5 .a2 (by decide), hG5 .tp (by decide),
    hG5 .a5 (by decide), hG5 .s0 (by decide), hG5 .t0 (by decide),
    hrf4E.1, hrf4E.2.2.1, hrf4E.2.2.2.1, hrf4E.2.2.2.2.1, hrf4E.2.2.2.2.2.1,
    hrf4E.2.2.2.2.2.2.1, hrf4E.2.2.2.2.2.2.2.1, hrf4E.2.2.2.2.2.2.2.2.1, hu5, hb6, hr5] at hrf5E
  obtain ⟨Fw5, hFw5, hFw5Set⟩ := wordsAtE_split outPtr
    [r0, r1, r2, r3, r4, old.l5, old.l6, old.l7] 5 (by simp) dm4 R hdm4W
  refine reloc_sw_step (off := 0x94) (sz := 2) (rs1 := .a0) (rs2 := .a4) (imm := 20)
    (old := old.l5) (R := Fw5) hal hfit (by omega) hd2.2.2.2.2.2.2.2.2.1
    (by rw [hrf5E.1]; exact hFw5) (by rw [hrf5E.1]; exact isAligned_add_mul4 houtAl 5) fun dm5 hdm5
      => ?_
  have hdm5W : dm5 =⋆ wordsAtE outPtr [r0, r1, r2, r3, r4, r5, old.l6, old.l7] ⋆ R := by
    apply hFw5Set; rw [hrf5E.1, hrf5E.2.2.2.2.2.2.2.2] at hdm5; exact hdm5
  -- L6 + L7 + ret
  refine reloc_alu_cont (nextOff :=
    0xac) hal hfit hd2.2.2.2.2.2.2.2.2.2.1 rfl (eval_dblL6Ops _) fun rf6 hrf6E => ?_
  dsimp only [dblL6Post] at hrf6E
  rw [hrf5E.1, hrf5E.2.1, hrf5E.2.2.1, hrf5E.2.2.2.1, hrf5E.2.2.2.2.1, hrf5E.2.2.2.2.2.1,
    hrf5E.2.2.2.2.2.2.1, hrf5E.2.2.2.2.2.2.2.1, hd6, hu6, hb7, hr6] at hrf6E
  obtain ⟨Fw6, hFw6, hFw6Set⟩ := wordsAtE_split outPtr
    [r0, r1, r2, r3, r4, r5, old.l6, old.l7] 6 (by simp) dm5 R hdm5W
  refine reloc_sw_step (off := 0xac) (sz := 2) (rs1 := .a0) (rs2 := .a4) (imm := 24)
    (old := old.l6) (R := Fw6) hal hfit (by omega) hd2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hrf6E.1]; exact hFw6) (by rw [hrf6E.1]; exact isAligned_add_mul4 houtAl 6) fun dm6 hdm6
      => ?_
  have hdm6W : dm6 =⋆ wordsAtE outPtr [r0, r1, r2, r3, r4, r5, r6, old.l7] ⋆ R := by
    apply hFw6Set; rw [hrf6E.1, hrf6E.2.2.2.2.1] at hdm6; exact hdm6
  refine reloc_aluBlock_step [(2, .ADD .a2 .a2 .a5)] hal hfit hd2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  have hb0 : 0xac + 2 + blockByteSize [(2, .ADD .a2 .a2 .a5)] = 0xb0 := rfl
  rw [hb0]
  obtain ⟨rf7, hrf7⟩ : ∃ r, evalAluOps rf6 [(2, .ADD .a2 .a2 .a5)] = r := ⟨_, rfl⟩
  have hrf7E : rf7.get .a0 = outPtr ∧ rf7.get .sp = d.regs.get .sp ∧
      rf7.get .ra = d.regs.get .ra ∧ rf7.get .a2 = r7 := by
    rw [← hrf7]; dsimp only [evalAluOps, evalAluOp32]
    refine ⟨(RegFile.get_set_of_ne _ (by decide) _).trans hrf6E.1,
      (RegFile.get_set_of_ne _ (by decide) _).trans hrf6E.2.1,
      (RegFile.get_set_of_ne _ (by decide) _).trans hrf6E.2.2.1,
      by rw [RegFile.get_set_same _ (by decide), hrf6E.2.2.2.1, hrf6E.2.2.2.2.2, hr7]⟩
  rw [hrf7]
  obtain ⟨Fw7, hFw7, hFw7Set⟩ := wordsAtE_split outPtr
    [r0, r1, r2, r3, r4, r5, r6, old.l7] 7 (by simp) dm6 R hdm6W
  refine reloc_sw_step (off := 0xb0) (sz := 2) (rs1 := .a0) (rs2 := .a2) (imm := 28)
    (old := old.l7) (R := Fw7) hal hfit (by omega) hd2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hrf7E.1]; exact hFw7) (by rw [hrf7E.1]; exact isAligned_add_mul4 houtAl 7) fun dm7 hdm7
      => ?_
  have hdm7W : dm7 =⋆ wordsAtE outPtr [r0, r1, r2, r3, r4, r5, r6, r7] ⋆ R := by
    apply hFw7Set; rw [hrf7E.1, hrf7E.2.2.2] at hdm7; exact hdm7
  refine reloc_ret_step (off := 0xb2) (sz := 2) hal hfit (by omega) hd2.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_
  obtain ⟨houtLt, houtMod⟩ := feDblC1_arith x hc hu7 hk hr0 hc1 hu1 hr1 hc2 hu2 hr2 hc3 hb3
    hu3 hb4 hr3 hu4 hb5 hr4 hu5 hb6 hr5 hd6 hu6 hb7 hr6 hr7
  let out : Fe8 := ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  rw [← fe8At_eq_wordsAt outPtr out] at hdm7W
  refine .done _ ⟨by rw [hrf7E.2.2.1], hrf7E.1, hrf7E.2.1, hrf7E.2.2.1,
    ⟨out, houtLt, houtMod, hdm7W⟩, ?_⟩
  rw [ha13, hrf3E.1, hrf3E.2.1, hrf4E.1, hrf4E.2.1, hrf5E.1, hrf6E.1, hrf7E.1, hrf7E.2.2.1]
  simp only [feDblC1Leak, dblL3Ops, dblL4Ops, dblL5Ops, dblL6Ops, aluBlockLeak,
    List.append_assoc, List.cons_append, List.nil_append]; rfl

/-- Disjoint specialization of `feDblC1_spec_gen` (`x` stays readable across stores to `outPtr`). -/
theorem feDblC1_spec_disj {subrBase outPtr xPtr : BitVec 32}
    {x old : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feDblC1Subr.size ≤ 2 ^ 32)
    (houtAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R)
    (hxDisj : ∀ ws : List (BitVec 32), ws.length = 8 →
      ∀ dm, (dm =⋆ wordsAtE outPtr ws ⋆ R) → Fe8Readable dm xPtr x) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feDblC1Subr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val < 2 ^ 256 ∧
          out.val % p256 = (2 * x.val) % p256 ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ feDblC1Leak subrBase outPtr xPtr (d.regs.get .ra))
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rw [fe8At_eq_wordsAt] at hmem
  have hr0 := hxDisj _ rfl d.dmem hmem
  exact feDblC1_spec_gen hal hfit houtAl hxAl ha0 ha1 hmem
    ⟨hr0.2.2.2.2.2.2.2, hr0.2.2.2.2.2.2.1, hr0.1⟩
    (fun _ dm h => (hxDisj _ rfl dm h).2.1)
    (fun _ _ dm h => (hxDisj _ rfl dm h).2.2.1)
    (fun _ _ _ dm h => (hxDisj _ rfl dm h).2.2.2.1)
    (fun _ _ _ _ dm h => (hxDisj _ rfl dm h).2.2.2.2.1)
    (fun _ _ _ _ _ dm h => (hxDisj _ rfl dm h).2.2.2.2.2.1)

/-- In-place specialization of `feDblC1_spec_gen` (`outPtr = xPtr`). -/
theorem feDblC1_spec_inplace {subrBase ptr : BitVec 32}
    {x : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feDblC1Subr.size ≤ 2 ^ 32)
    (hAl : isAligned .W32 ptr = true)
    (ha0 : d.regs.get .a0 = ptr) (ha1 : d.regs.get .a1 = ptr)
    (hmem : d.dmem =⋆ fe8At ptr x ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feDblC1Subr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = ptr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val < 2 ^ 256 ∧
          out.val % p256 = (2 * x.val) % p256 ∧
          st.ms.data.dmem =⋆ fe8At ptr out ⋆ R) ∧
        st.leak = tr ++ feDblC1Leak subrBase ptr ptr (d.regs.get .ra))
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rw [fe8At_eq_wordsAt] at hmem
  exact feDblC1_spec_gen hal hfit hAl hAl ha0 ha1 hmem
    ⟨wordsAtE_read_cell hmem (i := 7) (by simp),
     wordsAtE_read_cell hmem (i := 6) (by simp),
     by simpa using wordsAtE_read_cell hmem (i := 0) (by simp)⟩
    (fun _ dm h => wordsAtE_read_cell h (i := 1) (by simp))
    (fun _ _ dm h => wordsAtE_read_cell h (i := 2) (by simp))
    (fun _ _ _ dm h => wordsAtE_read_cell h (i := 3) (by simp))
    (fun _ _ _ _ dm h => wordsAtE_read_cell h (i := 4) (by simp))
    (fun _ _ _ _ _ dm h => wordsAtE_read_cell h (i := 5) (by simp))


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
