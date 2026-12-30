/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlKem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlDsaDet
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlDsaOther

/-!
# Baochip-1x BIO PQC Firmware Images Aggregator (`BioCrypto.Pqc.ImageDataPqc`)

Re-exports all 184 unique finalized Baochip-1x BIO ML-KEM (FIPS 203, 81 binaries across 5 suites,
including the 3 hardened BaoWeb `MLKEM-17-H01` production binaries) and ML-DSA (FIPS 204, 103
unique binaries / 116 suite slots across 5 suites) firmware images (175 unique SHA-256 digests,
197 total suite slots), assembled in-process via pure-Lean `Kraken.RISCV.GasAssembler`
(`bio_pqc_image!`) and SHA-256 locked against `bao1x_pqc_manifest.json`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-- All 103 unique finalized Baochip-1x BIO ML-DSA (FIPS 204) binary images. -/
def allMlDsaImages : List BioCryptoImage :=
  allMlDsaW74BioDetImages ++ allMlDsaOtherImages

/-- All 184 unique finalized Baochip-1x BIO PQC (81 ML-KEM + 103 ML-DSA) binary images
(covering all 175 unique SHA-256 binary payloads across 10 suites). -/
def allPqcImages : List BioCryptoImage :=
  allMlKemImages ++ allMlDsaImages

/-- All 197 suite-slot image entries across all 10 Baochip-1x BIO PQC suites
(81 ML-KEM slots + 116 ML-DSA slots). -/
def allPqcSuiteSlots : List BioCryptoImage :=
  allMlKemImages ++
  allMlDsaW74BioDetImages ++ allMlDsaW7OnlineUncachedImages ++
  allMlDsaW53BioConvergedImages ++ allMlDsaW6ShrinkBatch1BioImages ++ allMlDsaW7BioOnlyImages

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
