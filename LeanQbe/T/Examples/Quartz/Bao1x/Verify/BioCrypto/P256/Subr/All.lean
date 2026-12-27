/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MathBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.RelocKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.FieldKernels
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MontKernels
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.SafeGcdKernel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MemUtilKernels
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.XyzzKernels

/-!
# Shared Relocatable NIST P-256 BIO Subroutine Library (`P256.Subr.All`)

Unified re-export of all 7 modules in the shared relocatable NIST P-256 Baochip-1x BIO
subroutine library (`<= std3`, zero `sorry`, zero Kraken TCB leakage in pure math specs):

1. **`P256.Subr.MathBridge`**: Pure algebraic bridge `P256CurveMath`/`P256FieldMath`/
   `P256SafeGcdMath` ↔ `FiatCrypto.P256Ecc.CurveMath` & `BoringSsl.Ref.EcdsaP256`.
2. **`P256.Subr.RelocKit`**: Relocatable `ByteCtStep` (`CtProfile.bao1x`), chunk-aware
   `SubImageAt`, `Fe8` separation predicates, and ALU-block stepping kit.
3. **`P256.Subr.FieldKernels`**: Shared `.Llazy_fold_add_reg` (17 binaries),
   `.Llazy_fold_sub_reg` (10 binaries), `fe_cneg_p` (12 binaries), `fe_freeze` (7 binaries),
   `fe_add` (3 binaries), and `fe_sub` (8 binaries).
4. **`P256.Subr.MontKernels`**: Shared `.Lmont_red8_lazy` (7 binaries), `sub8_buf` (2 binaries),
   and `csel8` (2 binaries).
5. **`P256.Subr.SafeGcdKernel`**: Shared `init_p_9` (2 binaries), `sg_limb0` (2 binaries),
   `DS_SWAR_STEP` (5 binaries), `dsMul2x2` (7 binaries), and `divsteps_swar_half` (2 binaries).
6. **`P256.Subr.MemUtilKernels`**: Shared `copy_w` (8 binaries), `zero_w` (8 binaries), `cmov_w`
   (8 binaries), and `is_zero_mask` (3 binaries).
7. **`P256.Subr.XyzzKernels`**: Shared `run_bc` bytecode interpreter (all 7 multi-core ECDSA
   binaries) and certified `.rodata` XYZZ point tables (`bc_dbl`, `bc_mmadd`, `bc_dbl_xzz`,
   `bc_xyzz_add`).
-/
