/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageTypes
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageElab

/-!
# BaoWeb 3-Core `2K+1P` Zero-Host-Keccak ML-KEM-768 Firmware Images (`ImageData2k1p`)

Canonical linked binary data for the 3 live-deployed BaoWeb Wave-14 `2K+1P` ML-KEM-768
autonomous encapsulation firmware binaries (`cores = [0, 1, 2]`; Core 3 OFF / `0 B` for live
BaoWeb GHASH, zero host Keccak):
- `baoweb_2k1p_768_c0` (`K0`, `FIFO0/x16`, `ev[24]`): `2,776 + 212 = 2,988 B`, stack `976 B`
- `baoweb_2k1p_768_c1` (`K1`, `FIFO1/x17`, `ev[26]`): `2,636 + 212 = 2,848 B`, stack `976 B`
- `baoweb_2k1p_768_c2` (`P`, `FIFO2/x18`, `ev[28]`): `1,880 + 360 = 2,240 B`, stack `1,568 B`

Assembled in-process via pure-Lean `Kraken.RISCV.GasAssembler` (`bio_pqc_image!`) and SHA-256
locked against `audit_report.json` (`0` Kraken TCB types in generated kernel terms).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

bio_pqc_image! baoweb_2k1p_768_c0 "mlkem/baoweb_2k1p_prod/baoweb_2k1p_768_c0.S" 976
  "23bcabc55590aff536d2eeda66e5b4d477440a832319937c0492938293790433"

bio_pqc_image! baoweb_2k1p_768_c1 "mlkem/baoweb_2k1p_prod/baoweb_2k1p_768_c1.S" 976
  "10a2516da08632bd06d9f005d4c88fcda52550609cb7bf833f17eda67de1250f"

bio_pqc_image! baoweb_2k1p_768_c2 "mlkem/baoweb_2k1p_prod/baoweb_2k1p_768_c2.S" 1568
  "be6b2d413103c1324e873185bdac4ece87ab4a43fc3a5e71035e83b6c453fb76"

/-- All 3 live-deployed BaoWeb Wave-14 `2K+1P` ML-KEM-768 production binaries (`K0`, `K1`, `P`). -/
def allBaoWeb2k1p768Images : List BioCryptoImage := [
  baoweb_2k1p_768_c0, baoweb_2k1p_768_c1, baoweb_2k1p_768_c2
]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
