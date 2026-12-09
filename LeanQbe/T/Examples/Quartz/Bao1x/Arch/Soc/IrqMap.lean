/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude

/-!
# Baochip-1x SoC Interrupt Array Map (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap`)

Single canonical architectural configuration table for all `20` LiteX `irqarray0..19`
16-channel `EventSourceFlex` interrupt banks (`20 × 114 = 2,280` FF, `320` raw channels),
verified 1:1 against `LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrPeriphs` and taped-out `cram_axi`:

- `bankId`: CSR bank index `PA[17:12]` (`4..23`, matching `CsrPeriphs.irqBankIdTable`)
- `ifIdx`: LiteX CSR readback interface index (`bankId - 1`, `interface3..22`)
- `chBase`: first `eventsourceflex` channel index (`16 * idx`, `0..304`)
- `zeroMask`: 16-bit mask of raw IRQ channels tied to `1'b0` in `cram_axi`
  (`irqarray0`: `0xff0e`, `irqarray16`: `0x0008`, `irqarray17`/`irqarray19`: `0xf000`, all others
  `0x0000`)
- `cpuIrqBit`: `VexRiscvAxi4.externalInterruptArray` bit driven by this bank (`0..19`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap

@[expose] public section

/-- Architectural configuration record for one `irqarray{0..19}` interrupt bank. -/
structure IrqArrayEntry where
  idx       : Nat
  name      : String
  bankId    : Nat
  ifIdx     : Nat
  chBase    : Nat
  width     : Nat := 16
  zeroMask  : BitVec 16 := 0#16
  cpuIrqBit : Nat
  deriving DecidableEq, Repr

/-- Complete 20-entry canonical table for `irqarray0..19` (`20 × 16 = 320` raw channels). -/
def irqArrayTable : List IrqArrayEntry :=
  [ { idx := 0,  name := "irqarray0",  bankId := 4,  ifIdx := 3,  chBase := 0,
      zeroMask := 0xff0e#16, cpuIrqBit := 0  }
  , { idx := 1,  name := "irqarray1",  bankId := 5,  ifIdx := 4,  chBase := 16,
      zeroMask := 0x0000#16, cpuIrqBit := 1  }
  , { idx := 2,  name := "irqarray2",  bankId := 16, ifIdx := 15, chBase := 32,
      zeroMask := 0x0000#16, cpuIrqBit := 2  }
  , { idx := 3,  name := "irqarray3",  bankId := 17, ifIdx := 16, chBase := 48,
      zeroMask := 0x0000#16, cpuIrqBit := 3  }
  , { idx := 4,  name := "irqarray4",  bankId := 18, ifIdx := 17, chBase := 64,
      zeroMask := 0x0000#16, cpuIrqBit := 4  }
  , { idx := 5,  name := "irqarray5",  bankId := 19, ifIdx := 18, chBase := 80,
      zeroMask := 0x0000#16, cpuIrqBit := 5  }
  , { idx := 6,  name := "irqarray6",  bankId := 20, ifIdx := 19, chBase := 96,
      zeroMask := 0x0000#16, cpuIrqBit := 6  }
  , { idx := 7,  name := "irqarray7",  bankId := 21, ifIdx := 20, chBase := 112,
      zeroMask := 0x0000#16, cpuIrqBit := 7  }
  , { idx := 8,  name := "irqarray8",  bankId := 22, ifIdx := 21, chBase := 128,
      zeroMask := 0x0000#16, cpuIrqBit := 8  }
  , { idx := 9,  name := "irqarray9",  bankId := 23, ifIdx := 22, chBase := 144,
      zeroMask := 0x0000#16, cpuIrqBit := 9  }
  , { idx := 10, name := "irqarray10", bankId := 6,  ifIdx := 5,  chBase := 160,
      zeroMask := 0x0000#16, cpuIrqBit := 10 }
  , { idx := 11, name := "irqarray11", bankId := 7,  ifIdx := 6,  chBase := 176,
      zeroMask := 0x0000#16, cpuIrqBit := 11 }
  , { idx := 12, name := "irqarray12", bankId := 8,  ifIdx := 7,  chBase := 192,
      zeroMask := 0x0000#16, cpuIrqBit := 12 }
  , { idx := 13, name := "irqarray13", bankId := 9,  ifIdx := 8,  chBase := 208,
      zeroMask := 0x0000#16, cpuIrqBit := 13 }
  , { idx := 14, name := "irqarray14", bankId := 10, ifIdx := 9,  chBase := 224,
      zeroMask := 0x0000#16, cpuIrqBit := 14 }
  , { idx := 15, name := "irqarray15", bankId := 11, ifIdx := 10, chBase := 240,
      zeroMask := 0x0000#16, cpuIrqBit := 15 }
  , { idx := 16, name := "irqarray16", bankId := 12, ifIdx := 11, chBase := 256,
      zeroMask := 0x0008#16, cpuIrqBit := 16 }
  , { idx := 17, name := "irqarray17", bankId := 13, ifIdx := 12, chBase := 272,
      zeroMask := 0xf000#16, cpuIrqBit := 17 }
  , { idx := 18, name := "irqarray18", bankId := 14, ifIdx := 13, chBase := 288,
      zeroMask := 0x0000#16, cpuIrqBit := 18 }
  , { idx := 19, name := "irqarray19", bankId := 15, ifIdx := 14, chBase := 304,
      zeroMask := 0xf000#16, cpuIrqBit := 19 } ]

/-- Hardware bank-ID projection matching `CsrPeriphs.irqBankIdTable`. -/
def irqBankIds : List Nat := irqArrayTable.map (·.bankId)

/-! ## Structural Table-Integrity Theorems (`<= std3`) -/

theorem irqArrayTable_length : irqArrayTable.length = 20 := rfl

theorem irqArrayTable_uniqueBankIds : (irqArrayTable.map (·.bankId)).Nodup := by
  decide

theorem irqArrayTable_uniqueCpuIrqBits : (irqArrayTable.map (·.cpuIrqBit)).Nodup := by
  decide

theorem irqArrayTable_invariants :
    (∀ e ∈ irqArrayTable, 4 ≤ e.bankId ∧ e.bankId ≤ 23 ∧ e.ifIdx + 1 = e.bankId ∧
      e.chBase = 16 * e.idx ∧ e.cpuIrqBit = e.idx ∧ e.width = 16) ∧
    (irqArrayTable.map (·.width)).sum = 320 := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
