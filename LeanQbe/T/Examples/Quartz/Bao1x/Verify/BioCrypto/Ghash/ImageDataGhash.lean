/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageTypes
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageElab

/-!
# Baochip-1x BIO Core 3 Persistent Shoup-22 GHASH Image (`BioCrypto.Ghash.ImageDataGhash`)

Canonical linked binary data for BaoWeb's live-deployed Core 3 persistent `IFRAM0`-DMA
22-bit `(4,6,6,6)` Shoup GHASH firmware image (`ghash_shoup22_dma_c3`, `708 B` code +
`3,376 B` stack = `4,084 / 4,096 B` private SRAM), assembled in-process during `lake build`
via pure-Lean `Kraken.RISCV.GasAssembler` (`bio_pqc_image!`, zero checked-in binaries or hex
dumps) and SHA-256 locked against `bao1x_ghash_manifest.json` by
`scripts/check_bao1x_bio_ghash_sha256.py`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

bio_pqc_image! ghash_shoup22_dma_c3 "../Ghash/ghash_shoup22_dma_c3.S" 3376
  "81d4870caedc06e01d8e3555e3871d417a405f09b24e1f0f41436ce7071b78c8"

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
