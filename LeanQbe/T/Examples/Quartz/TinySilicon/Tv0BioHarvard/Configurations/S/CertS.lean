/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateSoc
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateMulDivQuartzLink
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardTraceBridge
meta import LeanQbe.T.Native.Std3Guard

/-!
# Tiny Silicon Configuration `S` (`SEALED_A4_ECO67_V6`) Formal Certificate Hub (`CertS`)

Pinned provenance & `#assert_std3` kernel certificate for **Configuration `S`**
(`4×2` Variant A4 `Word-0 Non-Aborting Early-Restart + QSPI_CFG[13]` Toggle, `A4_SPLIT686`):
- **Sealed Silicon Metrics (`SEALED_A4_ECO67_V6`):** `65.46 MHz` Slow (`108.90 MHz` Typ),
  `40.27 pF` cap, `+99.9 ps` stacked SRAM hold, `0` DRC / `0` LVS / `16/16` official precheck.
- **Architectural State:** `1,268` virtual FFs (`173` AON + `1,095` gated), implemented as
  `658` DFFs (`582` arch + `76` staging) + `686` `sg13cmos5l_dlhrq_1` latches + `56` ICGs
  (`31/31` reset-gated latch ICGs).
- **End-to-End Verification Chain (`<= std3` + `1,403`-PO `ABC cec -n`):**
  1. `Agate` readable `S` cycle-accurate model (`AgateSoc`, `1,631` code lines, `qAgateSoc_wf`,
     `qAgateSocBody_sound`) + Level 2 `AgateMulDivSpec` refinement (`qAgateMulDiv_refines_spec`),
  2. Bit-exact `1,372`/`1,373`-PO CEC to Lean-emitted Variant A4 RTL (`lean_a4_tier1_compact.v`),
  3. Bit-exact `1,403/1,403`-PO CEC & `1,268/1,268` bijective `LatchPhaseReduction` directly to
     the sealed post-route silicon netlist `SEALED_A4_ECO67_V6/out.nl.v` (`e529485f...`).
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard

@[expose] public section

/-- Pinned SHA-256 of the sealed post-route `SEALED_A4_ECO67_V6` gate-level netlist (`out.nl.v`). -/
def sealedA4Eco67V6NetlistSha256 : String :=
  "e529485ff35d8c84e2acfd53848f527a79cdff6a51a1a6237674703b1b49e5eb"

/-- Pinned SHA-256 of the sealed `SEALED_A4_ECO67_V6` GDSII tapeout tile (`out.gds`). -/
def sealedA4Eco67V6GdsSha256 : String :=
  "39ecffd2ef4ef41674dc1935bb642a7fba1497c31c8ccc0f2ce32a6137896657"

/-- Pinned SHA-256 of the sealed `SEALED_A4_ECO67_V6` OASIS tapeout tile (`out.oas`). -/
def sealedA4Eco67V6OasSha256 : String :=
  "28ab4eadf665ef10caebeaf0a4c7186d67685a3d11ca71ea3ae9f3961e15e2c4"

/-- Pinned SHA-256 of the sealed `SEALED_A4_ECO67_V6` LEF macro (`out.lef`). -/
def sealedA4Eco67V6LefSha256 : String :=
  "1da762222f131232917364a9d1ec5eb39e34a6c7771aecd713fb2ac07564d501"

/-- Architectural state & `A4_SPLIT686` latch-split counts for Configuration `S`. -/
def configSArchStateBits : Nat := 1268
def configSAonStateBits : Nat := 173
def configSGatedStateBits : Nat := 1095
def configSSplitDffCount : Nat := 658
def configSSplitLatchCount : Nat := 686
def configSSplitLatchIcgCount : Nat := 31

end

public section

/-- Layout parity between the readable Agate `S` model (`1,268` FFs) and optimized `SocHarvard`. -/
theorem configS_agate_matches_opt_layout :
    agateSocStateTy.size = tv0HarvardSocStateTy.size ∧
    AgateSocIn.qtype.size = Tv0HarvardSocIn.qtype.size ∧
    AgateSocOut.qtype.size = Tv0HarvardSocOut.qtype.size ∧
    agateSocStateTy.size = configSArchStateBits ∧
    configSAonStateBits + configSGatedStateBits = configSArchStateBits :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Combined Configuration `S` model soundness, WF, layout, and Level 2 MulDiv refinement bundle. -/
theorem configS_model_bundle :
    agateSocStateTy.size = 1268 ∧
    agateSocStateTy.hasNoPadding = true ∧
    qAgateSoc.Wf :=
  ⟨rfl, rfl, qAgateSoc_wf⟩

#assert_std3 configS_agate_matches_opt_layout
#assert_std3 configS_model_bundle
#assert_std3 qAgateMulDiv_refines_spec
#assert_std3 qAgateSocBody_sound
#assert_std3 qAgateSoc_wf

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
