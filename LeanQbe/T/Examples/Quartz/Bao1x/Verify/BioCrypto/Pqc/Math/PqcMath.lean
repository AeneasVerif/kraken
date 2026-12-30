/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemPlantardMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.NttCoreMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemNttMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemParamMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlDsaFieldNttMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlDsaRoundingMath

/-!
# Shared Bao1x PQC Mathematical Foundations (`PqcMath` Aggregator)

Re-exports FIPS 202 Keccak + FIPS 203 ML-KEM-768 (`BoringSsl.Ref.MlKem768`) together with all
Bao1x post-quantum arithmetic & algebraic proof libraries (`<= std3`, `0` sorry, `0` Kraken TCB):
- `MlKemPlantardMath`: Unsigned Plantard (`q = 3329`, `p' = 257`, `p' = 769`) & 16-bit SWAR bounds
- `MlKemNttMath`: Generic 7-layer incomplete 256-pt NTT/INTT round-trip & convolution theorem
- `MlKemParamMath`: Parameterized FIPS 203 ML-KEM-{512, 768, 1024} (`k = 3` exact equivalence
  with `BoringSsl.Ref.MlKem768`), algebraic `Compress_d`/`Decompress_d`, SWAR `CBD_2`/`CBD_3`,
  and branchless `dec12_chk`
- `MlDsaFieldNttMath`: Parameterized FIPS 204 ML-DSA-{44, 65, 87} (`q = 8380417`), Montgomery /
  Barrett / Shoup / Plantard mod `8380417`, 8-layer 256-pt NTT/INTT, and Kronecker `FNT-257` /
  `NTT-769` CRT equivalence (`c·s₁`, `c·s₂`, `c·t₀`)
- `MlDsaRoundingMath`: `Power2Round`, `Decompose`, `HighBits`, `LowBits`, branchless firmware
  `decomposeFast`, `MakeHint`/`UseHint` (incl. sparse-hint verification), `d_hat = NTT(t₀ - s₂)`
  folding, and oblivious fixed-`M` danger-zone & suspect-check soundness
-/
