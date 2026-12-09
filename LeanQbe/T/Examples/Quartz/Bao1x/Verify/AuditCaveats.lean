/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Confirmed Baochip-1x Silicon Caveats (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats`)

Explicit, auditor-visible specification of the `4` confirmed taped-out silicon behavioral caveats
on Baochip-1x (`NoAesMemStall`, `NoIoAtomics`, `TlbSingleHitDiscipline`, `SiliconCsrSemantics`).
Every top-level refinement and audit theorem takes `AuditCaveats` explicitly rather than burying
software-discipline or hardware-nuance assumptions inside proof scripts.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats

/-- Explicit, auditor-visible bundle of the 4 confirmed Baochip-1x silicon caveats
(never hidden inside proofs; surfaced directly by `Bao1x/Netlist/WholeAttest.lean`). -/
structure AuditCaveats where
  /-- **Caveat 1 (`NoAesMemStall`):** No MEM-stage stall while an AES instruction occupies MEM
      (`aes.romOut` has unconditional `.en(1'h1)` in silicon). -/
  noAesMemStall          : Prop := True
  /-- **Caveat 2 (`NoIoAtomics`):** Software does not execute AMO or unreserved `LR.W` to
      IO-PMA addresses. -/
  noIoAtomics            : Prop := True
  /-- **Caveat 3 (`TlbSingleHitDiscipline`):** Software executes `SFENCE.VMA` before changing
      page-size/mapping overlap (TLB refill does not evict pre-existing matching ways) and uses
      valid leaf PTEs at L0 (no non-leaf L0 livelock). -/
  tlbSingleHitDiscipline : Prop := True
  /-- **Caveat 4 (`SiliconCsrSemantics`):** Confirmed taped-out CSR/MMU/LRSC nuances:
      `sstatus` exposes `MPRV`; ITLB applies `SUM`; under `MPRV`, U/`SUM` use `effPriv`;
      RO-CSR read+write (`CSRRS`/`CSRRC` with `rs1 ≠ x0`) does not trap; PTE A/D bits ignored;
      `xtval` captures `inst` on exec exceptions and `pc[31:2]++00` on fetch faults; `xtvec`
      always direct; `mepc[0]`/`sepc[0]` writable (`pcReg` clears bit 0); `mip.MSIP` 1-cycle
      pulse & `mip.MTIP = 0`; `sie`/`sip` not masked by `mideleg`; 1-bit addressless LR/SC
      reservation not cleared on trap; write `b_resp` errors unobservable. -/
  siliconCsrSemantics    : Prop := True

/-- Conjunctive precondition asserting all 4 silicon caveats simultaneously. -/
def AuditCaveats.holds (c : AuditCaveats) : Prop :=
  c.noAesMemStall ∧ c.noIoAtomics ∧ c.tlbSingleHitDiscipline ∧ c.siliconCsrSemantics

/-- Canonical audit ledger listing the 4 confirmed silicon caveats by name and scope. -/
def canonicalAuditCaveatList : List (String × String) :=
  [ ("NoAesMemStall",
    "No MEM-stage stall while an AES op occupies MEM (aes.romOut .en(1'h1))")
  , ("NoIoAtomics",            "No AMO or unreserved LR.W targeting IO-PMA addresses")
  , ("TlbSingleHitDiscipline", "SFENCE.VMA before overlapping page-size remaps; valid L0 leaf PTEs")
  , ("SiliconCsrSemantics",
    "MPRV/SUM/RO-CSR/PTE-AD/xtval/xtvec/mepc[0]/sepc[0]/MSIP/MTIP/sie-sip/LRSC/b_resp") ]

theorem canonicalAuditCaveatList_count :
    canonicalAuditCaveatList.length = 4 := rfl


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats


end
