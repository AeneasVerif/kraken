/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.RoundingDzBase

/-!
# ML-DSA Relocatable `Decompose` (24 Binaries) & `ver6587` `UseHint` (8 Binaries)
(`BioCrypto.Pqc.Subr.MlDsa.RoundingDzDecomp`)

Relocatable `ByteIsConstantTimeAt` (`CtProfile.bao1x`) and FIPS 204 equivalence proofs for:
1. Branchless ML-DSA-44 `Decompose` (`decomp44Subr`, 50 B, 8 `w7_rm44_{i32,ovl}_c{0..3}` binaries),
2. Branchless ML-DSA-65/87 `Decompose` (`decomp6587Subr`, 42 B, 16 `w7_rm{65,87}_{i32,ovl}_c{0..3}`
   binaries),
3. Sparse-hint ML-DSA-65/87 `UseHint` (`ver6587DecompUseHintSubr`, 64 B, 8 `w7_ver{65,87}_c{0..3}`
   binaries).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Relocatable `ByteIsConstantTimeAt` (`CtProfile.bao1x`) Proofs for `Decompose` -/

private def decomp44Block1 : List (Nat × Instr) :=
  [ (4, ⟨.SRAI .a3 .a2 31⟩), (4, ⟨.AND .a3 .a3 .x26⟩), (4, ⟨.ADD .a2 .a2 .a3⟩),
    (4, ⟨.ADD .a3 .a2 .t2⟩), (4, ⟨.MULH .a3 .a3 .s0⟩), (4, ⟨.SRLI .a3 .a3 14⟩) ]

private def decomp44Block2 : List (Nat × Instr) :=
  [ (4, ⟨.MUL .x27 .a3 .t1⟩), (4, ⟨.SUB .a2 .a2 .x27⟩), (4, ⟨.SLTIU .s1 .a3 (.int64 44)⟩),
    (4, ⟨.XORI .x27 .s1 (.int64 1)⟩), (4, ⟨.SUB .a2 .a2 .x27⟩), (4, ⟨.SUB .s1 .x0 .s1⟩),
    (2, ⟨.AND .a3 .a3 .s1⟩) ]

private def decomp6587Block1 : List (Nat × Instr) :=
  [ (2, ⟨.ADD .a3 .x0 .a2⟩), (2, ⟨.SRAI .a3 .a3 31⟩), (4, ⟨.AND .a3 .a3 .x26⟩),
    (4, ⟨.ADD .a2 .a2 .a3⟩), (2, ⟨.ADD .a3 .x0 .a2⟩), (2, ⟨.ADD .a3 .a3 .t2⟩),
    (4, ⟨.MULH .a3 .a3 .s0⟩), (4, ⟨.SRLI .a3 .a3 15⟩) ]

private theorem decomp44Block2_exec {off : Nat} (hoff : off < 4096)
    (hchk2 : checkStraightLineBlock Config.rv32imc decomp44Subr (BitVec.ofNat 32 off)
      (Int64.ofNat (off + 24)) decomp44Block2 = true)
    (c r1Raw : BitVec 32)
    (x1 x2 x3 x4 x5 x9 x10 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30
      x31 : BitVec 32)
    (s : MachineData 32) (L1 : LeakTrace 32) :
    let base : BitVec 32 := BitVec.ofNat 32 off
    let r0Raw := c - r1Raw * 190464#32
    let lt44 : BitVec 32 := if r1Raw.ult 44#32 then 1#32 else 0#32
    let wrap := lt44 ^^^ 1#32
    let r0Out := r0Raw - wrap
    let mask := 0#32 - lt44
    let r1Out := r1Raw &&& mask
    let rMid : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, 190464#32, 95231#32, 369459553#32, x9, x10, x11, c, r1Raw, x14, x15,
       x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29, x30, x31⟩
    let rEnd : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, 190464#32, 95231#32, 369459553#32, mask, x10, x11, r0Out, r1Out, x14,
       x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, wrap, x28, x29, x30, x31⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x decomp44Subr base)
      (· = ⟨⟨{ s with regs := rEnd }, Int64.ofNat (off + 50)⟩,
        L1 ++ [ .fetch (base + 24#32) 4, .fetch (base + 28#32) 4, .fetch (base + 32#32) 4,
          .fetch (base + 36#32) 4, .fetch (base + 40#32) 4, .fetch (base + 44#32) 4,
          .fetch (base + 48#32) 2 ]⟩)
      ⟨⟨{ s with regs := rMid }, Int64.ofNat (off + 24)⟩, L1⟩ := by
  intro base r0Raw lt44 wrap r0Out mask r1Out rMid rEnd
  refine straightLineBlock_sound (block := decomp44Block2) hchk2 ?_
  dsimp only [decomp44Block2, execStraightLineCT, execDecodedCT, execDecoded,
    Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
    RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
    Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rMid, rEnd, base]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [decomp_reloc_pcAdd hoff (a := 24) (b := 4) (by decide),
    decomp_reloc_pcAdd hoff (a := 28) (b := 4) (by decide),
    decomp_reloc_pcAdd hoff (a := 32) (b := 4) (by decide),
    decomp_reloc_pcAdd hoff (a := 36) (b := 4) (by decide),
    decomp_reloc_pcAdd hoff (a := 40) (b := 4) (by decide),
    decomp_reloc_pcAdd hoff (a := 44) (b := 4) (by decide),
    decomp_reloc_pcAdd hoff (a := 48) (b := 2) (by decide),
    decomp_reloc_pcStep hoff (k := 24) (by decide),
    decomp_reloc_pcStep hoff (k := 28) (by decide),
    decomp_reloc_pcStep hoff (k := 32) (by decide),
    decomp_reloc_pcStep hoff (k := 36) (by decide),
    decomp_reloc_pcStep hoff (k := 40) (by decide),
    decomp_reloc_pcStep hoff (k := 44) (by decide),
    decomp_reloc_pcStep hoff (k := 48) (by decide)]
  simp only [show BitVec.setWidth 32 (Int64.toBitVec 44) = 44#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 1) = 1#32 by decide,
    ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- **`decomp44Subr` (`50 B`, 13 straight-line instrs) Relocatable CT & FIPS 204 Equivalence:**
Verified ONCE (`CtProfile.bao1x`), computes exact FIPS 204 `MlDsaRoundingMath.decompose a 95232`
in `(x13, x12)` with constant 13-fetch secret-independent trace across ALL **8**
`w7_rm44_{i32,ovl}_c{0..3}` binaries via `SubImageAt`! -/
theorem decomp44_ct_correct (e : BioCryptoImage × Nat) (he : e ∈ decomp44Entries)
    (a : BitVec 32) (hlo : -(mldsaQ : Int) < a.toInt) (hhi : a.toInt < mldsaQ)
    (s : MachineData 32) :
    let off := e.2
    let r0 := (((((s.regs.set .x26 8380417#32).set .t1 190464#32).set .t2 95231#32).set
      .s0 369459553#32).set .a2 a)
    ∃ L : LeakTrace 32, L.length = 13 ∧
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (bioImageTextBytes e.1) 0#32)
        (fun st => st.ms.pc = Int64.ofNat (off + 50) ∧
          ((st.ms.data.regs.X13.toNat : Int), st.ms.data.regs.X12.toInt) =
            decompose a.toInt mldsa44.gamma2 ∧
          st.ms.data.dmem = s.dmem ∧ st.leak = L)
        ⟨⟨{ s with regs := r0 }, Int64.ofNat off⟩, []⟩ := by
  have hsub := mldsa_decompose_useHint_subimages.1 e he
  have hoffProps : e.2 < 4096 ∧ e.2 % 2 = 0 := of_decide_eq_true
    (List.all_eq_true.mp (show decomp44Entries.all
      (fun x => decide (x.2 < 4096 ∧ x.2 % 2 = 0)) = true by decide +kernel) e he)
  have hbaseNat : (BitVec.ofNat 32 e.2).toNat = e.2 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e.2 < 2 ^ 32)]
  have hsz50 : decomp44Subr.size = 50 := by decide
  have hfit : (BitVec.ofNat 32 e.2).toNat + decomp44Subr.size < 2 ^ 32 := by
    rw [hbaseNat, hsz50]; omega
  have heven : (BitVec.ofNat 32 e.2).toNat % 2 = 0 := by rw [hbaseNat]; exact hoffProps.2
  have hchk1 := checkStraightLineBlock_reloc hfit heven 0 decomp44Block1 (by decide) (by decide)
  have hchk2 := checkStraightLineBlock_reloc hfit heven 24 decomp44Block2 (by decide) (by decide)
  rw [hbaseNat, Nat.add_zero] at hchk1
  rw [hbaseNat] at hchk2
  let base : BitVec 32 := BitVec.ofNat 32 e.2
  let L1 : LeakTrace 32 :=
    [ .fetch base 4, .fetch (base + 4#32) 4, .fetch (base + 8#32) 4,
      .fetch (base + 12#32) 4, .fetch (base + 16#32) 4, .fetch (base + 20#32) 4 ]
  let L2 : LeakTrace 32 := L1 ++
    [ .fetch (base + 24#32) 4, .fetch (base + 28#32) 4, .fetch (base + 32#32) 4,
      .fetch (base + 36#32) 4, .fetch (base + 40#32) 4, .fetch (base + 44#32) 4,
      .fetch (base + 48#32) 2 ]
  refine ⟨L2, by simp [L2, L1], eventually_byteStepCT_subimage hsub ?_⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  let r1Raw := (rvMulh (c + 95231#32) 369459553#32).ushiftRight 14
  let rMid : RegFile 32 :=
    ⟨x1, x2, x3, x4, x5, 190464#32, 95231#32, 369459553#32, x9, x10, x11, c, r1Raw, x14, x15,
     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29, x30, x31⟩
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x decomp44Subr
      (BitVec.ofNat 32 e.2))
      (· = ⟨⟨{ regs := rMid, dmem := dm, csrs := csrs }, Int64.ofNat (e.2 + 24)⟩, L1⟩)
      ⟨⟨{ regs := (((((⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
          x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩ :
          RegFile 32).set .x26 8380417#32).set .t1 190464#32).set .t2 95231#32).set
          .s0 369459553#32).set .a2 a, dmem := dm, csrs := csrs }, Int64.ofNat e.2⟩, []⟩ := by
    refine straightLineBlock_sound (block := decomp44Block1) hchk1 ?_
    dsimp only [decomp44Block1, execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All,
      List.cons_append, List.nil_append, rMid, L1, base, c, r1Raw]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have h0 : Int64.ofNat e.2 = Int64.ofNat (e.2 + 0) := rfl
    rw [h0, decomp_reloc_pcAdd hoffProps.1 (a := 0) (b := 4) (by decide),
      decomp_reloc_pcAdd hoffProps.1 (a := 4) (b := 4) (by decide),
      decomp_reloc_pcAdd hoffProps.1 (a := 8) (b := 4) (by decide),
      decomp_reloc_pcAdd hoffProps.1 (a := 12) (b := 4) (by decide),
      decomp_reloc_pcAdd hoffProps.1 (a := 16) (b := 4) (by decide),
      decomp_reloc_pcAdd hoffProps.1 (a := 20) (b := 4) (by decide),
      decomp_reloc_pcStep hoffProps.1 (k := 0) (by decide),
      decomp_reloc_pcStep hoffProps.1 (k := 4) (by decide),
      decomp_reloc_pcStep hoffProps.1 (k := 8) (by decide),
      decomp_reloc_pcStep hoffProps.1 (k := 12) (by decide),
      decomp_reloc_pcStep hoffProps.1 (k := 16) (by decide),
      decomp_reloc_pcStep hoffProps.1 (k := 20) (by decide), BitVec.add_zero]
    simp only [↓reduceIte, List.nil_append]
  have h2 := decomp44Block2_exec hoffProps.1 hchk2 c r1Raw x1 x2 x3 x4 x5 x9 x10 x11 x14 x15
    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31
    { regs := rMid, dmem := dm, csrs := csrs } L1
  refine eventually_bind h1 ?_; rintro _ rfl
  refine eventually_mono h2 ?_; rintro _ rfl
  exact ⟨rfl, rv32Decomp44_eq_math a hlo hhi, rfl, rfl⟩

private theorem decomp6587Block2_exec {off : Nat} (hoff : off < 4096)
    (hchk2 : checkStraightLineBlock Config.rv32imc decomp6587Subr (BitVec.ofNat 32 off)
      (Int64.ofNat (off + 24))
      [ (4, ⟨.MUL .x27 .a3 .t1⟩), (4, ⟨.SUB .a2 .a2 .x27⟩), (4, ⟨.SRLI .x27 .a3 4⟩),
        (4, ⟨.SUB .a2 .a2 .x27⟩), (2, ⟨.ANDI .a3 .a3 (.int64 15)⟩) ] = true)
    (c r1Raw : BitVec 32)
    (x1 x2 x3 x4 x5 x9 x10 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30
      x31 : BitVec 32)
    (s : MachineData 32) (L1 : LeakTrace 32) :
    let base : BitVec 32 := BitVec.ofNat 32 off
    let r0Raw := c - r1Raw * 523776#32
    let wrap := r1Raw.ushiftRight 4
    let r0Out := r0Raw - wrap
    let r1Out := r1Raw &&& 15#32
    let rMid : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, x9, x10, x11, c, r1Raw,
       x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29,
       x30, x31⟩
    let rEnd : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, x9, x10, x11, r0Out, r1Out,
       x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, wrap, x28, x29,
       x30, x31⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x decomp6587Subr base)
      (· = ⟨⟨{ s with regs := rEnd }, Int64.ofNat (off + 42)⟩,
        L1 ++ [ .fetch (base + 24#32) 4, .fetch (base + 28#32) 4, .fetch (base + 32#32) 4,
          .fetch (base + 36#32) 4, .fetch (base + 40#32) 2 ]⟩)
      ⟨⟨{ s with regs := rMid }, Int64.ofNat (off + 24)⟩, L1⟩ := by
  intro base r0Raw wrap r0Out r1Out rMid rEnd
  refine straightLineBlock_sound hchk2 ?_
  let rAfterSrli : RegFile 32 :=
    ⟨x1, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, x9, x10, x11, r0Raw, r1Raw,
     x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, wrap, x28, x29,
     x30, x31⟩
  let Lmid : LeakTrace 32 := L1 ++
    [ .fetch (base + 24#32) 4, .fetch (base + 28#32) 4, .fetch (base + 32#32) 4 ]
  refine execStraightLineCT_split
    (b1 := [ (4, ⟨.MUL .x27 .a3 .t1⟩), (4, ⟨.SUB .a2 .a2 .x27⟩), (4, ⟨.SRLI .x27 .a3 4⟩) ])
    (b2 := [ (4, ⟨.SUB .a2 .a2 .x27⟩), (2, ⟨.ANDI .a3 .a3 (.int64 15)⟩) ])
    (st1 := ⟨⟨{ s with regs := rAfterSrli }, Int64.ofNat (off + 36)⟩, Lmid⟩) ?_ ?_
  · dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rMid, rAfterSrli, Lmid, base]
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [decomp_reloc_pcAdd hoff (a := 24) (b := 4) (by decide),
      decomp_reloc_pcAdd hoff (a := 28) (b := 4) (by decide),
      decomp_reloc_pcAdd hoff (a := 32) (b := 4) (by decide),
      decomp_reloc_pcStep hoff (k := 24) (by decide),
      decomp_reloc_pcStep hoff (k := 28) (by decide),
      decomp_reloc_pcStep hoff (k := 32) (by decide)]
    simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rAfterSrli, rEnd, Lmid, base]
    refine ⟨rfl, rfl, ?_⟩
    rw [decomp_reloc_pcAdd hoff (a := 36) (b := 4) (by decide),
      decomp_reloc_pcAdd hoff (a := 40) (b := 2) (by decide),
      decomp_reloc_pcStep hoff (k := 36) (by decide),
      decomp_reloc_pcStep hoff (k := 40) (by decide)]
    simp only [show BitVec.setWidth 32 (Int64.toBitVec 15) = 15#32 by decide,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl

/-- **`decomp6587Subr` (`42 B`, 13 straight-line instrs) Relocatable CT & FIPS 204 Equivalence:**
Verified ONCE (`CtProfile.bao1x`), computes exact FIPS 204 `MlDsaRoundingMath.decompose a 261888`
in `(x13, x12)` with constant 13-fetch secret-independent trace across ALL **16**
`w7_rm{65,87}_{i32,ovl}_c{0..3}` binaries via `SubImageAt`! -/
theorem decomp6587_ct_correct (e : BioCryptoImage × Nat) (he : e ∈ decomp6587Entries)
    (a : BitVec 32) (hlo : -(mldsaQ : Int) < a.toInt) (hhi : a.toInt < mldsaQ)
    (s : MachineData 32) :
    let off := e.2
    let r0 := (((((s.regs.set .x26 8380417#32).set .t1 523776#32).set .t2 261887#32).set
      .s0 268697857#32).set .a2 a)
    ∃ L : LeakTrace 32, L.length = 13 ∧
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (bioImageTextBytes e.1) 0#32)
        (fun st => st.ms.pc = Int64.ofNat (off + 42) ∧
          ((st.ms.data.regs.X13.toNat : Int), st.ms.data.regs.X12.toInt) =
            decompose a.toInt mldsa65.gamma2 ∧
          st.ms.data.dmem = s.dmem ∧ st.leak = L)
        ⟨⟨{ s with regs := r0 }, Int64.ofNat off⟩, []⟩ := by
  have hsub := mldsa_decompose_useHint_subimages.2.1 e he
  have hoffProps : e.2 < 4096 ∧ e.2 % 2 = 0 := of_decide_eq_true
    (List.all_eq_true.mp (show decomp6587Entries.all
      (fun x => decide (x.2 < 4096 ∧ x.2 % 2 = 0)) = true by decide +kernel) e he)
  have hbaseNat : (BitVec.ofNat 32 e.2).toNat = e.2 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e.2 < 2 ^ 32)]
  have hsz42 : decomp6587Subr.size = 42 := by decide
  have hfit : (BitVec.ofNat 32 e.2).toNat + decomp6587Subr.size < 2 ^ 32 := by
    rw [hbaseNat, hsz42]; omega
  have heven : (BitVec.ofNat 32 e.2).toNat % 2 = 0 := by rw [hbaseNat]; exact hoffProps.2
  have hchk1 := checkStraightLineBlock_reloc hfit heven 0 decomp6587Block1 (by decide) (by decide)
  have hchk2 := checkStraightLineBlock_reloc hfit heven 24
    [ (4, ⟨.MUL .x27 .a3 .t1⟩), (4, ⟨.SUB .a2 .a2 .x27⟩), (4, ⟨.SRLI .x27 .a3 4⟩),
      (4, ⟨.SUB .a2 .a2 .x27⟩), (2, ⟨.ANDI .a3 .a3 (.int64 15)⟩) ] (by decide) (by decide)
  rw [hbaseNat, Nat.add_zero] at hchk1
  rw [hbaseNat] at hchk2
  let base : BitVec 32 := BitVec.ofNat 32 e.2
  let L1 : LeakTrace 32 :=
    [ .fetch base 2, .fetch (base + 2#32) 2, .fetch (base + 4#32) 4,
      .fetch (base + 8#32) 4, .fetch (base + 12#32) 2, .fetch (base + 14#32) 2,
      .fetch (base + 16#32) 4, .fetch (base + 20#32) 4 ]
  let L2 : LeakTrace 32 := L1 ++
    [ .fetch (base + 24#32) 4, .fetch (base + 28#32) 4, .fetch (base + 32#32) 4,
      .fetch (base + 36#32) 4, .fetch (base + 40#32) 2 ]
  refine ⟨L2, by simp [L2, L1], eventually_byteStepCT_subimage hsub ?_⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  let r1Raw := (rvMulh (c + 261887#32) 268697857#32).ushiftRight 15
  let rMid : RegFile 32 :=
    ⟨x1, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, x9, x10, x11, c, r1Raw,
     x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29,
     x30, x31⟩
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x decomp6587Subr
      (BitVec.ofNat 32 e.2))
      (· = ⟨⟨{ regs := rMid, dmem := dm, csrs := csrs }, Int64.ofNat (e.2 + 24)⟩, L1⟩)
      ⟨⟨{ regs := (((((⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
          x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩ :
          RegFile 32).set .x26 8380417#32).set .t1 523776#32).set .t2 261887#32).set
          .s0 268697857#32).set .a2 a, dmem := dm, csrs := csrs }, Int64.ofNat e.2⟩, []⟩ := by
    refine straightLineBlock_sound (block := decomp6587Block1) hchk1 ?_
    let rSrai : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, x9, x10, x11, a,
       a.sshiftRight 31, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25,
       8380417#32, x27, x28, x29, x30, x31⟩
    let Lsrai : LeakTrace 32 := [ .fetch base 2, .fetch (base + 2#32) 2 ]
    refine execStraightLineCT_split
      (b1 := [ (2, ⟨.ADD .a3 .x0 .a2⟩), (2, ⟨.SRAI .a3 .a3 31⟩) ])
      (b2 := [ (4, ⟨.AND .a3 .a3 .x26⟩), (4, ⟨.ADD .a2 .a2 .a3⟩), (2, ⟨.ADD .a3 .x0 .a2⟩),
        (2, ⟨.ADD .a3 .a3 .t2⟩), (4, ⟨.MULH .a3 .a3 .s0⟩), (4, ⟨.SRLI .a3 .a3 15⟩) ])
      (st1 := ⟨⟨{ regs := rSrai, dmem := dm, csrs := csrs }, Int64.ofNat (e.2 + 4)⟩, Lsrai⟩) ?_ ?_
    · dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
        Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
        RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
        Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rSrai, Lsrai, base]
      refine ⟨rfl, rfl, ?_⟩
      have h0 : Int64.ofNat e.2 = Int64.ofNat (e.2 + 0) := rfl
      rw [BitVec.zero_add, h0,
        decomp_reloc_pcAdd hoffProps.1 (a := 0) (b := 2) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 2) (b := 2) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 0) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 2) (by decide), BitVec.add_zero]
      simp only [List.nil_append, List.cons_append]
    · dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
        Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
        RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
        Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All,
        rSrai, Lsrai, rMid, L1, base, c, r1Raw]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      rw [BitVec.zero_add,
        decomp_reloc_pcAdd hoffProps.1 (a := 4) (b := 4) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 8) (b := 4) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 12) (b := 2) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 14) (b := 2) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 16) (b := 4) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 20) (b := 4) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 4) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 8) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 12) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 14) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 16) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 20) (by decide)]
      simp only [↓reduceIte, List.cons_append, List.nil_append]
  have h2 := decomp6587Block2_exec hoffProps.1 hchk2 c r1Raw x1 x2 x3 x4 x5 x9 x10 x11
    x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31
    { regs := rMid, dmem := dm, csrs := csrs } L1
  refine eventually_bind h1 ?_; rintro _ rfl
  refine eventually_mono h2 ?_; rintro _ rfl
  exact ⟨rfl, rv32Decomp6587_eq_math a hlo hhi, rfl, rfl⟩

/-! ## 2. Sparse-Hint `ver6587` `UseHint` Verification Block (`w7_ver{65,87}_c{0..3}`) -/

private theorem ver6587Adjust_exec {off : Nat} (hoff : off < 4096)
    (hchk : checkStraightLineBlock Config.rv32imc ver6587DecompUseHintSubr (BitVec.ofNat 32 off)
      (Int64.ofNat (off + 40))
      [ (4, ⟨.MUL .x27 .a3 .t1⟩), (4, ⟨.SUB .a2 .a2 .x27⟩), (4, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩),
        (4, ⟨.SLTU .x27 .a2 .s1⟩), (2, ⟨.SLLI .x27 .x27 1⟩), (2, ⟨.ADDI .x27 .x27 (.int64 (-1))⟩),
        (2, ⟨.ADD .a3 .a3 .x27⟩), (2, ⟨.ANDI .a3 .a3 (.int64 15)⟩) ] = true)
    (ra c r1 : BitVec 32)
    (x2 x3 x4 x5 x10 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30
      x31 : BitVec 32)
    (dm : Mem 32) (csrs : CsrFile 32) (tr : LeakTrace 32) :
    let base : BitVec 32 := BitVec.ofNat 32 off
    let gt0 : BitVec 32 :=
      if (c - r1 * 523776#32 + 4294967295#32).ult 261888#32 then 1#32 else 0#32
    let delta := (gt0 <<< 1) + 4294967295#32
    let r1Out := (r1 + delta) &&& 15#32
    let rIn : RegFile 32 :=
      ⟨ra, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, 261888#32, x10, x11, c, r1,
       x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29,
       x30, x31⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ver6587DecompUseHintSubr base)
      (fun st => st.ms.pc = Int64.ofNat (off + 64) ∧ st.ms.data.regs.X13 = r1Out ∧
        st.ms.data.regs.X1 = ra ∧ st.ms.data.dmem = dm ∧
        st.leak = tr ++ [ .fetch (base + 40#32) 4, .fetch (base + 44#32) 4,
          .fetch (base + 48#32) 4, .fetch (base + 52#32) 4, .fetch (base + 56#32) 2,
          .fetch (base + 58#32) 2, .fetch (base + 60#32) 2, .fetch (base + 62#32) 2 ])
      ⟨⟨{ regs := rIn, dmem := dm, csrs := csrs }, Int64.ofNat (off + 40)⟩, tr⟩ := by
  intro base gt0 delta r1Out rIn
  refine straightLineBlock_sound hchk ?_
  let rMid : RegFile 32 :=
    ⟨ra, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, 261888#32, x10, x11,
     c - r1 * 523776#32 + 4294967295#32, r1, x14, x15, x16, x17, x18, x19, x20, x21, x22,
     x23, x24, x25, 8380417#32, gt0 <<< 1, x28, x29, x30, x31⟩
  let trMid : LeakTrace 32 := tr ++
    [ .fetch (base + 40#32) 4, .fetch (base + 44#32) 4, .fetch (base + 48#32) 4,
      .fetch (base + 52#32) 4, .fetch (base + 56#32) 2 ]
  refine execStraightLineCT_split
    (b1 := [ (4, ⟨.MUL .x27 .a3 .t1⟩), (4, ⟨.SUB .a2 .a2 .x27⟩),
      (4, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩), (4, ⟨.SLTU .x27 .a2 .s1⟩), (2, ⟨.SLLI .x27 .x27 1⟩) ])
    (b2 := [ (2, ⟨.ADDI .x27 .x27 (.int64 (-1))⟩), (2, ⟨.ADD .a3 .a3 .x27⟩),
      (2, ⟨.ANDI .a3 .a3 (.int64 15)⟩) ])
    (st1 := ⟨⟨{ regs := rMid, dmem := dm, csrs := csrs }, Int64.ofNat (off + 58)⟩, trMid⟩) ?_ ?_
  · dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rIn, rMid, trMid, base, gt0]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [decomp_reloc_pcAdd hoff (a := 40) (b := 4) (by decide),
      decomp_reloc_pcAdd hoff (a := 44) (b := 4) (by decide),
      decomp_reloc_pcAdd hoff (a := 48) (b := 4) (by decide),
      decomp_reloc_pcAdd hoff (a := 52) (b := 4) (by decide),
      decomp_reloc_pcAdd hoff (a := 56) (b := 2) (by decide),
      decomp_reloc_pcStep hoff (k := 40) (by decide),
      decomp_reloc_pcStep hoff (k := 44) (by decide),
      decomp_reloc_pcStep hoff (k := 48) (by decide),
      decomp_reloc_pcStep hoff (k := 52) (by decide),
      decomp_reloc_pcStep hoff (k := 56) (by decide)]
    simp only [show BitVec.setWidth 32 (-1 : Int64).toBitVec = 4294967295#32 by decide,
      ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
  · dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rMid, trMid, base, delta, r1Out]
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [decomp_reloc_pcAdd hoff (a := 58) (b := 2) (by decide),
      decomp_reloc_pcAdd hoff (a := 60) (b := 2) (by decide),
      decomp_reloc_pcAdd hoff (a := 62) (b := 2) (by decide),
      decomp_reloc_pcStep hoff (k := 58) (by decide),
      decomp_reloc_pcStep hoff (k := 60) (by decide),
      decomp_reloc_pcStep hoff (k := 62) (by decide)]
    simp only [show BitVec.setWidth 32 (-1 : Int64).toBitVec = 4294967295#32 by decide,
      show BitVec.setWidth 32 (Int64.toBitVec 15) = 15#32 by decide,
      List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- **`ver6587DecompUseHintSubr` (`64 B`) Relocatable Verification across ALL 8
`w7_ver{65,87}_c{0..3}` Binaries:**
Computes exact FIPS 204 `MlDsaRoundingMath.useHint (hmask.getLsbD 0) a.toInt mldsa65.gamma2`
in `x13` and advances `x1 := hmask >>> 1`, with trace independent of `a`! -/
theorem ver6587_decompUseHint_correct (e : BioCryptoImage × Nat)
    (he : e ∈ ver6587DecompUseHintEntries) (a hmask : BitVec 32)
    (hlo : -(mldsaQ : Int) < a.toInt) (hhi : a.toInt < mldsaQ) (s : MachineData 32) :
    let off := e.2
    let r0 := ((((((s.regs.set .x26 8380417#32).set .t1 523776#32).set .t2 261887#32).set
      .s0 268697857#32).set .s1 261888#32).set .a2 a).set .ra hmask
    ∃ L : LeakTrace 32,
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (bioImageTextBytes e.1) 0#32)
        (fun st => st.ms.pc = Int64.ofNat (off + 64) ∧
          (st.ms.data.regs.X13.toNat : Int) =
            useHint (hmask.getLsbD 0) a.toInt mldsa65.gamma2 ∧
          st.ms.data.regs.X1 = hmask.ushiftRight 1 ∧
          st.ms.data.dmem = s.dmem ∧ st.leak = L)
        ⟨⟨{ s with regs := r0 }, Int64.ofNat off⟩, []⟩ := by
  have hsub := mldsa_decompose_useHint_subimages.2.2.2 e he
  have hoffProps : e.2 < 4096 ∧ e.2 % 2 = 0 := of_decide_eq_true
    (List.all_eq_true.mp (show ver6587DecompUseHintEntries.all
      (fun x => decide (x.2 < 4096 ∧ x.2 % 2 = 0)) = true by decide +kernel) e he)
  have hbaseNat : (BitVec.ofNat 32 e.2).toNat = e.2 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e.2 < 2 ^ 32)]
  have hsz64 : ver6587DecompUseHintSubr.size = 64 := by decide
  have hfit : (BitVec.ofNat 32 e.2).toNat + ver6587DecompUseHintSubr.size < 2 ^ 32 := by
    rw [hbaseNat, hsz64]; omega
  have heven : (BitVec.ofNat 32 e.2).toNat % 2 = 0 := by rw [hbaseNat]; exact hoffProps.2
  let ver6587PrefixBlock : List (Nat × Instr) :=
    [ (2, ⟨.ADD .a3 .x0 .a2⟩), (2, ⟨.SRAI .a3 .a3 31⟩), (4, ⟨.AND .a3 .a3 .x26⟩),
      (4, ⟨.ADD .a2 .a2 .a3⟩), (2, ⟨.ADD .a3 .x0 .a2⟩), (2, ⟨.ADD .a3 .a3 .t2⟩),
      (4, ⟨.MULH .a3 .a3 .s0⟩), (2, ⟨.SRLI .a3 .a3 15⟩), (2, ⟨.ANDI .a3 .a3 (.int64 15)⟩) ]
  have hchk1 := checkStraightLineBlock_reloc hfit heven 0 ver6587PrefixBlock (by decide) (by decide)
  have hchk2 := checkStraightLineBlock_reloc hfit heven 28 ver6587ShiftBlock (by decide) (by decide)
  have hchk3 := checkStraightLineBlock_reloc hfit heven 40
    [ (4, ⟨.MUL .x27 .a3 .t1⟩), (4, ⟨.SUB .a2 .a2 .x27⟩), (4, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩),
      (4, ⟨.SLTU .x27 .a2 .s1⟩), (2, ⟨.SLLI .x27 .x27 1⟩), (2, ⟨.ADDI .x27 .x27 (.int64 (-1))⟩),
      (2, ⟨.ADD .a3 .a3 .x27⟩), (2, ⟨.ANDI .a3 .a3 (.int64 15)⟩) ] (by decide) (by decide)
  have hfd24 := fetchDecode_reloc (Nat.le_of_lt hfit) heven (by decide)
    (show fetchDecode Config.rv32imc ver6587DecompUseHintSubr 0#32 (Int64.ofNat 24) =
      some (4, ⟨.BEQ .ra .x0 (.int64 (Int64.ofNat 40))⟩) by decide)
  have hfd36 := fetchDecode_reloc (Nat.le_of_lt hfit) heven (by decide)
    (show fetchDecode Config.rv32imc ver6587DecompUseHintSubr 0#32 (Int64.ofNat 36) =
      some (4, ⟨.BEQ .x27 .x0 (.int64 (Int64.ofNat 28))⟩) by decide)
  rw [hbaseNat, Nat.add_zero] at hchk1
  rw [hbaseNat] at hchk2 hchk3 hfd24 hfd36
  let base : BitVec 32 := BitVec.ofNat 32 e.2
  let L1 : LeakTrace 32 :=
    [ .fetch base 2, .fetch (base + 2#32) 2, .fetch (base + 4#32) 4, .fetch (base + 8#32) 4,
      .fetch (base + 12#32) 2, .fetch (base + 14#32) 2, .fetch (base + 16#32) 4,
      .fetch (base + 20#32) 2, .fetch (base + 22#32) 2 ]
  let L : LeakTrace 32 :=
    if hmask == 0#32 then L1 ++ [.fetch (base + 24#32) 4, .branch true]
    else if (hmask &&& 1#32) == 0#32 then
      L1 ++ [.fetch (base + 24#32) 4, .branch false, .fetch (base + 28#32) 4,
        .fetch (base + 32#32) 4, .fetch (base + 36#32) 4, .branch true]
    else
      L1 ++ [.fetch (base + 24#32) 4, .branch false, .fetch (base + 28#32) 4,
        .fetch (base + 32#32) 4, .fetch (base + 36#32) 4, .branch false,
        .fetch (base + 40#32) 4, .fetch (base + 44#32) 4, .fetch (base + 48#32) 4,
        .fetch (base + 52#32) 4, .fetch (base + 56#32) 2, .fetch (base + 58#32) 2,
        .fetch (base + 60#32) 2, .fetch (base + 62#32) 2]
  refine ⟨L, eventually_byteStepCT_subimage hsub ?_⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  let c := a + ((a.sshiftRight 31) &&& 8380417#32)
  let r1 := ((rvMulh (c + 261887#32) 268697857#32).ushiftRight 15) &&& 15#32
  let rMid : RegFile 32 :=
    ⟨hmask, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, 261888#32, x10, x11, c, r1,
     x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29,
     x30, x31⟩
  let rInit : RegFile 32 :=
    ⟨hmask, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, 261888#32, x10, x11, a, x13,
     x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29,
     x30, x31⟩
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ver6587DecompUseHintSubr base)
      (· = ⟨⟨{ regs := rMid, dmem := dm, csrs := csrs }, Int64.ofNat (e.2 + 24)⟩, L1⟩)
      ⟨⟨{ regs := rInit, dmem := dm, csrs := csrs }, Int64.ofNat e.2⟩, []⟩ := by
    refine straightLineBlock_sound (block := ver6587PrefixBlock) hchk1 ?_
    let rSrai : RegFile 32 :=
      ⟨hmask, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, 261888#32, x10, x11, a,
       a.sshiftRight 31, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25,
       8380417#32, x27, x28, x29, x30, x31⟩
    let Lsrai : LeakTrace 32 := [ .fetch base 2, .fetch (base + 2#32) 2 ]
    let rSrli : RegFile 32 :=
      ⟨hmask, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, 261888#32, x10, x11, c,
       (rvMulh (c + 261887#32) 268697857#32).ushiftRight 15, x14, x15, x16, x17, x18, x19,
       x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29, x30, x31⟩
    let Lsrli : LeakTrace 32 :=
      [ .fetch base 2, .fetch (base + 2#32) 2, .fetch (base + 4#32) 4, .fetch (base + 8#32) 4,
        .fetch (base + 12#32) 2, .fetch (base + 14#32) 2, .fetch (base + 16#32) 4,
        .fetch (base + 20#32) 2 ]
    refine execStraightLineCT_split
      (b1 := [ (2, ⟨.ADD .a3 .x0 .a2⟩), (2, ⟨.SRAI .a3 .a3 31⟩) ])
      (b2 := [ (4, ⟨.AND .a3 .a3 .x26⟩), (4, ⟨.ADD .a2 .a2 .a3⟩), (2, ⟨.ADD .a3 .x0 .a2⟩),
        (2, ⟨.ADD .a3 .a3 .t2⟩), (4, ⟨.MULH .a3 .a3 .s0⟩), (2, ⟨.SRLI .a3 .a3 15⟩),
        (2, ⟨.ANDI .a3 .a3 (.int64 15)⟩) ])
      (st1 := ⟨⟨{ regs := rSrai, dmem := dm, csrs := csrs }, Int64.ofNat (e.2 + 4)⟩, Lsrai⟩) ?_ ?_
    · dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
        Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
        RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
        Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rInit, rSrai, Lsrai, base]
      refine ⟨rfl, rfl, ?_⟩
      have h0 : Int64.ofNat e.2 = Int64.ofNat (e.2 + 0) := rfl
      rw [BitVec.zero_add, h0,
        decomp_reloc_pcAdd hoffProps.1 (a := 0) (b := 2) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 2) (b := 2) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 0) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 2) (by decide), BitVec.add_zero]
      simp only [List.nil_append, List.cons_append]
    · refine execStraightLineCT_split
        (b1 := [ (4, ⟨.AND .a3 .a3 .x26⟩), (4, ⟨.ADD .a2 .a2 .a3⟩), (2, ⟨.ADD .a3 .x0 .a2⟩),
          (2, ⟨.ADD .a3 .a3 .t2⟩), (4, ⟨.MULH .a3 .a3 .s0⟩), (2, ⟨.SRLI .a3 .a3 15⟩) ])
        (b2 := [ (2, ⟨.ANDI .a3 .a3 (.int64 15)⟩) ])
        (st1 := ⟨⟨{ regs := rSrli, dmem := dm, csrs := csrs }, Int64.ofNat (e.2 + 22)⟩, Lsrli⟩)
        ?_ ?_
      · dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
          Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
          RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
          Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All,
          rSrai, Lsrai, rSrli, Lsrli, base, c]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [BitVec.zero_add,
          decomp_reloc_pcAdd hoffProps.1 (a := 4) (b := 4) (by decide),
          decomp_reloc_pcAdd hoffProps.1 (a := 8) (b := 4) (by decide),
          decomp_reloc_pcAdd hoffProps.1 (a := 12) (b := 2) (by decide),
          decomp_reloc_pcAdd hoffProps.1 (a := 14) (b := 2) (by decide),
          decomp_reloc_pcAdd hoffProps.1 (a := 16) (b := 4) (by decide),
          decomp_reloc_pcAdd hoffProps.1 (a := 20) (b := 2) (by decide),
          decomp_reloc_pcStep hoffProps.1 (k := 4) (by decide),
          decomp_reloc_pcStep hoffProps.1 (k := 8) (by decide),
          decomp_reloc_pcStep hoffProps.1 (k := 12) (by decide),
          decomp_reloc_pcStep hoffProps.1 (k := 14) (by decide),
          decomp_reloc_pcStep hoffProps.1 (k := 16) (by decide),
          decomp_reloc_pcStep hoffProps.1 (k := 20) (by decide)]
        simp only [↓reduceIte, List.cons_append, List.nil_append]
      · dsimp only [execStraightLineCT, execDecodedCT, execDecoded,
          Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
          RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
          Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All,
          rSrli, Lsrli, rMid, L1, base, r1]
        refine ⟨rfl, ?_⟩
        rw [decomp_reloc_pcAdd hoffProps.1 (a := 22) (b := 2) (by decide),
          decomp_reloc_pcStep hoffProps.1 (k := 22) (by decide)]
        simp only [show BitVec.setWidth 32 (Int64.toBitVec 15) = 15#32 by decide,
          List.cons_append, List.nil_append]
  refine eventually_bind h1 ?_; rintro _ rfl
  refine step_branch_reloc_ct (isEq := true) hoffProps.1 hoffProps.2 (by decide) (by decide)
    (by decide) (by decide) hfd24 ?_ ?_
  · intro hz
    change (hmask == 0#32) = true at hz
    have hmz : hmask = 0#32 := beq_iff_eq.mp hz
    have hlsb : hmask.getLsbD 0 = false := by rw [hmz]; decide
    have hsr : hmask.ushiftRight 1 = 0#32 := by rw [hmz]; decide
    have hmath := rv32UseHint6587_eq_math false a hlo hhi
    exact .done _ ⟨rfl, by rw [hlsb, ← hmath]; rfl, by change hmask = _; rw [hsr, hmz], rfl,
      by simp only [L, hz, ↓reduceIte]; rfl⟩
  · intro hnz
    change (hmask == 0#32) = false at hnz
    let rSh : RegFile 32 :=
      ⟨hmask.ushiftRight 1, x2, x3, x4, x5, 523776#32, 261887#32, 268697857#32, 261888#32,
       x10, x11, c, r1, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25,
       8380417#32, hmask &&& 1#32, x28, x29, x30, x31⟩
    let tr2 : LeakTrace 32 := L1 ++ [.fetch (base + 24#32) 4, .branch false,
      .fetch (base + 28#32) 4, .fetch (base + 32#32) 4]
    have h2 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ver6587DecompUseHintSubr base)
        (· = ⟨⟨{ regs := rSh, dmem := dm, csrs := csrs }, Int64.ofNat (e.2 + 36)⟩, tr2⟩)
        ⟨⟨{ regs := rMid, dmem := dm, csrs := csrs }, Int64.ofNat (e.2 + 28)⟩,
         L1 ++ [.fetch (base + 24#32) 4, .branch false]⟩ := by
      refine straightLineBlock_sound (block := ver6587ShiftBlock) hchk2 ?_
      dsimp only [ver6587ShiftBlock, execStraightLineCT, execDecodedCT, execDecoded,
        Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
        RegFile.set, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
        Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All, rMid, rSh, tr2, base]
      refine ⟨rfl, rfl, ?_⟩
      rw [decomp_reloc_pcAdd hoffProps.1 (a := 28) (b := 4) (by decide),
        decomp_reloc_pcAdd hoffProps.1 (a := 32) (b := 4) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 28) (by decide),
        decomp_reloc_pcStep hoffProps.1 (k := 32) (by decide)]
      simp only [show BitVec.setWidth 32 (Int64.toBitVec 1) = 1#32 by decide,
        List.append_assoc, List.cons_append, List.nil_append]
    refine eventually_bind h2 ?_; rintro _ rfl
    have hlsbEq : ((hmask &&& 1#32) == 0#32) = !(hmask.getLsbD 0) := by
      have h1 : (hmask &&& 1#32).toNat = hmask.toNat % 2 := by
        rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
      have hbit : hmask.getLsbD 0 = decide (hmask.toNat % 2 = 1) := by
        simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      rw [hbit]
      by_cases hev : hmask.toNat % 2 = 0
      · have hz : hmask &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h1, hev]; rfl)
        rw [hz, hev]; decide
      · have hod : hmask.toNat % 2 = 1 := by omega
        have ho : hmask &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by rw [h1, hod]; rfl)
        rw [ho, hod]; decide
    refine step_branch_reloc_ct (isEq := true) hoffProps.1 hoffProps.2 (by decide) (by decide)
      (by decide) (by decide) hfd36 ?_ ?_
    · intro hbit0
      change ((hmask &&& 1#32) == 0#32) = true at hbit0
      have hlsb : hmask.getLsbD 0 = false := by
        have h1 := hbit0; rw [hlsbEq] at h1
        cases hb : hmask.getLsbD 0 <;> rw [hb] at h1 <;> first | rfl | exact Bool.noConfusion h1
      have hmath := rv32UseHint6587_eq_math false a hlo hhi
      exact .done _ ⟨rfl, by rw [hlsb, ← hmath]; rfl, rfl, rfl, by
        simp only [L, hnz, hbit0, Bool.false_eq_true, ↓reduceIte, tr2, List.append_assoc,
          List.cons_append, List.nil_append]; rfl⟩
    · intro hbit1
      change ((hmask &&& 1#32) == 0#32) = false at hbit1
      have hlsb : hmask.getLsbD 0 = true := by
        have h1 := hbit1; rw [hlsbEq] at h1
        cases hb : hmask.getLsbD 0 <;> rw [hb] at h1 <;> first | rfl | exact Bool.noConfusion h1
      have hmath := rv32UseHint6587_eq_math true a hlo hhi
      have h3 := ver6587Adjust_exec hoffProps.1 hchk3 (hmask.ushiftRight 1) c r1 x2 x3 x4 x5
        x10 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (hmask &&& 1#32) x28 x29 x30 x31
        dm csrs (tr2 ++ [.fetch (base + 36#32) 4, .branch false])
      refine eventually_mono h3 fun st ⟨hpc, hr13, hx1, hdm, hlk⟩ =>
        ⟨hpc, by rw [hr13, hlsb, ← hmath]; rfl, hx1, hdm, by
          rw [hlk]
          simp only [L, hnz, hbit1, Bool.false_eq_true, ↓reduceIte, tr2, List.append_assoc,
            List.cons_append, List.nil_append]; rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
