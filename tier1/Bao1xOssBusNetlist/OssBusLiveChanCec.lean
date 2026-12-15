/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusLiveLeafCec
public import Bao1xOssBusNetlist.OssBusLiveAxi2AhbCec
public import Bao1xOssBusNetlist.OssBusLiveBioChanCec

/-!
# Umbrella Re-Export for Live x86-64 JIT Open-Source BIO Channel CEC (`OssBusLiveChanCec`)

Opt-in umbrella target (NOT in `defaultTargets` of `tier1/lakefile.toml`) uniting the three
per-netlist live verified x86-64 JIT certification modules:
1. `OssBusLiveLeafCec`: `ahb2apb_bio_sfr_gl.v` (`84` FF + mutant) & `axil_cdc_gl.v` (`322` FF +
   mutant).
2. `OssBusLiveAxi2AhbCec`: `axi2ahb_gl.v` (`2,428` FF + mutant).
3. `OssBusLiveBioChanCec`: `oss_bio_chan_gl.v` (`2,607` FF + mutant).
-/

set_option autoImplicit false

namespace Bao1xOssBusNetlist.OssBusLiveChanCec.Live

public section

export Bao1xOssBusNetlist.OssBusLiveLeafCec.Live (
  ahb2apb_sha256_verified
  axil_cdc_sha256_verified
  ahb2apb_netlist_equiv
  axil_cdc_zero_gap_verified
  ahb2apb_mutant_nonequiv
  axil_cdc_mutant_nonequiv
  leaf_all_verified
)

export Bao1xOssBusNetlist.OssBusLiveAxi2AhbCec.Live (
  axi2ahb_sha256_verified
  axi2ahb_zero_gap_verified
  axi2ahb_mutant_nonequiv
  axi2ahb_all_verified
)

export Bao1xOssBusNetlist.OssBusLiveBioChanCec.Live (
  oss_bio_chan_sha256_verified
  oss_bio_chan_zero_gap_verified
  oss_bio_chan_mutant_nonequiv
  oss_bio_chan_all_verified
)

end

end Bao1xOssBusNetlist.OssBusLiveChanCec.Live
