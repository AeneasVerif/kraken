/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Baochip-1x Platform Address & Interrupt Pin Map
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap`)

Single architectural source of truth for the Baochip-1x 32-bit physical address map,
matching `AxiFabric.lean`, `LsuDcache.lean`, `CsrPeriphs.lean`, and `CsrTrap.lean` bit-for-bit:

- **AXI4 Crossbar Apertures (`1 → 3`):**
  - `M0`: `0x4000_0000..0x5FFF_FFFF` (`PA[31:28] = 010?`)
  - `M2`: `0x6000_0000..0x7FFF_FFFF` (`PA[31:28] = 011?`)
  - `M1`: `0xE000_0000..0xEFFF_FFFF` (`PA[31:28] = 1110`, CSRs via `adapter1`)
  - Unmapped: internal `AxiAperture.decerr` sink
  - **PMA IO Region (`isIoRange`):** `PA[31:28] ∈ {4, 5} ∪ {A..F}` (matches
  `LsuDcache.baochipPmaIsIo`)
- **CSR Bridge Base Tag:** `PA[31:18] = 0x3800` (`0xE000_0000..0xE003_FFFF`, `29` named banks)
- **CPU External IRQ Pin Mask:** `cpuIrqPinMask = 0x40FF_FFFF` (`{0..23, 30}` active in `cram_axi`)

Strictly RTL helpers, constants, and `.Wf` / `QExprRel` proofs only (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes

@[expose] public section

/-! ## 1. AXI4 Crossbar Aperture Constants & Decoder -/

def axiM0Base : BitVec 32 := 0x4000_0000#32
def axiM0End  : BitVec 32 := 0x5FFF_FFFF#32
def axiM0Bits : Nat       := 29

def axiM2Base : BitVec 32 := 0x6000_0000#32
def axiM2End  : BitVec 32 := 0x7FFF_FFFF#32
def axiM2Bits : Nat       := 29

def axiM1Base : BitVec 32 := 0xE000_0000#32
def axiM1End  : BitVec 32 := 0xEFFF_FFFF#32
def axiM1Bits : Nat       := 28

section QuartzDecoders
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Baochip-1x `1 → 3` AXI4 crossbar aperture decoder (`PA[31:28] → (hit, AxiAperture)`).
Matches `AxiFabric.decodeBaoCrossbarAddr` bit-for-bit. -/
def decodeCrossbarAperture (top4 : QExpr var fn (.bits 4)) :
    QExpr var fn (.pair .bool AxiAperture.qtype) :=
  (quartz|
    match $top4 with
    | b"010?" => (true,  AxiAperture.m0)
    | b"1110" => (true,  AxiAperture.m1)
    | b"011?" => (true,  AxiAperture.m2)
    | _       => (false, AxiAperture.decerr))

/-- Baochip-1x PMA IO-region predicate on `PA[31:29]` (`PA[31:28] ∈ {4, 5} ∪ {A..F}`).
Matches `LsuDcache.baochipPmaIsIo` (without the JTAG `godmode` bypass term) bit-for-bit. -/
@[reducible] def isIoRangeHi3 (physHi3 : QExpr var fn (.bits 3)) : QExpr var fn .bool :=
  (quartz| ($physHi3 == 2#3) || ($physHi3[2] && ($physHi3[1] || $physHi3[0])))

/-- Baochip-1x PMA IO-region predicate on full 32-bit physical address `PA`. -/
@[reducible] def isIoRange (physAddr : QExpr var fn (.bits 32)) : QExpr var fn .bool :=
  isIoRangeHi3 (quartz| $physAddr[31:29])

/-- CSR bridge address-range hit on 30-bit word address `PA[31:2]` (`PA[31:18] == 0x3800`).
Matches `CsrPeriphs.stepCsrBridge` (`awAddr[29:16] == 14336#14`). -/
@[reducible] def isCsrBridgeWordAddr (wordAddr : QExpr var fn (.bits 30)) : QExpr var fn .bool :=
  (quartz| $wordAddr[29:16] == 0x3800#14)

end QuartzDecoders

/-! ## 2. CSR Bridge Base Tag & Named Bank IDs (`0xE000_0000..0xE003_FFFF`) -/

def csrBridgeBaseAddr : BitVec 32 := 0xE000_0000#32
def csrBridgeEndAddr  : BitVec 32 := 0xE003_FFFF#32
def csrBridgeBaseTag  : BitVec 14 := 0x3800#14
def csrBankByteStride : Nat       := 0x1000
def csrBankWordStride : Nat       := 0x400

/-- 16-bit word-addressed CSR index `(bankId << 10) | regOff` matching `CsrPeriphs.csrAddrVal`. -/
abbrev csrWordAddr (bankId regOff : Nat) : Nat := bankId * 1024 + regOff

-- Named CSR peripheral bank IDs (`PA[17:12]`, matching `CsrPeriphs.csrBankTable` 1:1).
def bankD11cTime     : Nat := 0
def bankSusres       : Nat := 1
def bankCoreUser     : Nat := 2
def bankCsrWtest     : Nat := 3
def bankIrqArray0    : Nat := 4
def bankIrqArray1    : Nat := 5
def bankIrqArray10   : Nat := 6
def bankIrqArray11   : Nat := 7
def bankIrqArray12   : Nat := 8
def bankIrqArray13   : Nat := 9
def bankIrqArray14   : Nat := 10
def bankIrqArray15   : Nat := 11
def bankIrqArray16   : Nat := 12
def bankIrqArray17   : Nat := 13
def bankIrqArray18   : Nat := 14
def bankIrqArray19   : Nat := 15
def bankIrqArray2    : Nat := 16
def bankIrqArray3    : Nat := 17
def bankIrqArray4    : Nat := 18
def bankIrqArray5    : Nat := 19
def bankIrqArray6    : Nat := 20
def bankIrqArray7    : Nat := 21
def bankIrqArray8    : Nat := 22
def bankIrqArray9    : Nat := 23
def bankMailbox      : Nat := 24
def bankMbClient     : Nat := 25
def bankResetStatus  : Nat := 26
def bankTicktimer    : Nat := 27
def bankCramsocTimer : Nat := 28

def numCsrBanks : Nat := 29

/-! ## 3. CPU External Interrupt Pin Mask (`{0..23, 30}` in `cram_axi`) -/

/-- Exact 32-bit mask of wired `VexRiscvAxi4.externalInterruptArray` pins (`{0..23, 30}`).
Bits `24..29` and `31` are tied to `0` in `cram_axi`. -/
def cpuIrqPinMask : BitVec 32 := 0x40FF_FFFF#32

-- Named non-`irqarray` CPU external interrupt bit assignments (verified in `cram_axi`).
def cpuIrqTicktimer    : Nat := 20
def cpuIrqSusres       : Nat := 21
def cpuIrqMailbox      : Nat := 22
def cpuIrqMbClient     : Nat := 23
def cpuIrqCramsocTimer : Nat := 30

/-! ## 4. PHOAS `QExprRel` Well-Formedness & Constant Sanity Lemmas (`<= std3`) -/

theorem decodeCrossbarAperture_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {γv γf} {e1 : QExpr var1 fn1 (.bits 4)} {e2 : QExpr var2 fn2 (.bits 4)}
    (he : QExprRel γv γf e1 e2) :
    QExprRel γv γf (decodeCrossbarAperture e1) (decodeCrossbarAperture e2) := by
  unfold decodeCrossbarAperture
  repeat (first | exact he | constructor)

theorem isIoRangeHi3_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {γv γf} {e1 : QExpr var1 fn1 (.bits 3)} {e2 : QExpr var2 fn2 (.bits 3)}
    (he : QExprRel γv γf e1 e2) :
    QExprRel γv γf (isIoRangeHi3 e1) (isIoRangeHi3 e2) := by
  unfold isIoRangeHi3
  repeat (first | exact he | constructor)

theorem isIoRange_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {γv γf} {e1 : QExpr var1 fn1 (.bits 32)} {e2 : QExpr var2 fn2 (.bits 32)}
    (he : QExprRel γv γf e1 e2) :
    QExprRel γv γf (isIoRange e1) (isIoRange e2) := by
  unfold isIoRange isIoRangeHi3
  repeat (first | exact he | constructor)

theorem isCsrBridgeWordAddr_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {γv γf} {e1 : QExpr var1 fn1 (.bits 30)} {e2 : QExpr var2 fn2 (.bits 30)}
    (he : QExprRel γv γf e1 e2) :
    QExprRel γv γf (isCsrBridgeWordAddr e1) (isCsrBridgeWordAddr e2) := by
  unfold isCsrBridgeWordAddr
  repeat (first | exact he | constructor)

theorem addrMap_constants_sanity :
    csrBridgeBaseTag.toNat = 14336 ∧
    csrBridgeBaseAddr.extractLsb' 18 14 = csrBridgeBaseTag ∧
    csrBridgeEndAddr.extractLsb' 18 14 = csrBridgeBaseTag ∧
    cpuIrqPinMask.getLsbD cpuIrqTicktimer = true ∧
    cpuIrqPinMask.getLsbD cpuIrqSusres = true ∧
    cpuIrqPinMask.getLsbD cpuIrqMailbox = true ∧
    cpuIrqPinMask.getLsbD cpuIrqMbClient = true ∧
    cpuIrqPinMask.getLsbD cpuIrqCramsocTimer = true ∧
    cpuIrqPinMask.getLsbD 24 = false ∧
    cpuIrqPinMask.getLsbD 31 = false := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
