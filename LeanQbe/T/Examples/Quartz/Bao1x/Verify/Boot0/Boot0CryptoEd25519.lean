/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Spec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0WordTree4
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSymV2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CodeProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519GatesProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SqProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519MulProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1Proof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveClosed
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519NafProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519FieldPrime
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519StrausProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519OuterWrappers
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CombohashProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Rfc8032Bridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Finale

/-!
# Umbrella Module: Bao1x `boot0` Ed25519 / Curve25519 Cryptographic Verification
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoEd25519`)

Re-exports the modular, strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`),
zero-`sorry`, zero-`native_decide`, zero-`bv_decide` Ed25519 / Curve25519 verification stack
targeting the exact pinned `93,296`-byte `bao1x-boot0.img` binary:

- `Boot0Ed25519Spec`: RFC 8032 Ed25519ph / strict oracles (`rfc8032Ed25519phOracle`,
  `rfc8032Ed25519phStrictOracle`), all 4 burned-in pubkeys verified canonical non-small-order
  Curve25519 points (`bao1xBoot0_pubkeys_valid_ed25519`), exact `.rodata` cryptographic constants
  (`bao1xBoot0_ed25519_rodata_exact`), self-signature header/points & RFC 8032 `"abc"` vector.
- `Boot0WordTree4` & `Boot0CryptoSymV2`: Unified `Tree4` / `WordTree4` 4-way radix-tree memory
  model and strict-CPS SRAM+register separation-logic symbolic executor (`CryptoRegsV2`,
  `CryptoMemV2`, `cryptoSymRunV2`, `CryptoCallSpec`, `fe2625_shift_mul`).
- `Boot0Ed25519CodeProof`: Universal RV32IMC machine-code proofs over `Boot0Steps` for
  `subtle::black_box`, `FieldElement2625::conditional_assign`, `Scalar29::to_bytes`, `memcmp`,
  and `FieldElement2625::reduce`.
- `Boot0Ed25519GatesProof`: Composed multi-function machine-code proofs for `FieldElement2625::neg`
  and `sub_assign`, `InternalSignature::try_from` scalar range/rejection,
  `VerifyingKey::verify_prehashed` / `verify_strict` / `verify_raw` gates, and `is_small_order`.
- `Boot0Ed25519SqProof` & `Boot0Ed25519Mul{Phase1,Proof}`: Full machine-code proofs of
  `FieldElement2625::square_internal`, `square`, and `mul` (`1,255` steps, `47` callers) mod `p`.
- `Boot0Ed25519Tier1{Mem,Bytes,Points,}Proof`: Machine-code proofs of `memset`, `memcpy`,
  `FieldElement2625::to_bytes`, `ct_eq`, `CompletedPoint::{as_projective,as_extended}`,
  `pow2k`, and `25`-call `pow22501`.
- `Boot0Ed25519Curve{Base,Ops,Proof,Closed}`: Machine-code proofs of `fe2625_reduce63`,
  full return-to-`ra` `FieldElement2625::{neg,sub_assign}`, zero-assumption instantiations of
  `CurveBaseContracts` & `SmallOrderContracts`, and all 5 zero-assumption Curve25519 group
  operations (`as_projective_niels`, `ProjectivePoint::double`, semantic `is_small_order`, and
  `EdwardsPoint` add/sub `ProjectiveNielsPoint`).
- `Boot0Ed25519Naf{Base,Proof}`: Zero-assumption machine-code proofs of width-5 NAF
  (`Scalar::non_adjacent_form(5)`, discharging the sole panic edge in `verify_raw`) and
  `NafLookupTable5::<ProjectiveNielsPoint>::from` (`[P, 3P, ..., 15P]`).
- `Boot0Ed25519FieldPrime` & `Boot0Ed25519VerifyMath`: Kernel-checked primality of
  `p25519 = 2^255 - 19` (`p25519_prime`, `feMul_feInv`, `edD_nonsquare`), complete Twisted-Edwards
  group law (`edPointAdd_assoc`, `edPointMul8_add`), `edScalarmult` / `edOddMul` / Straus step
  algebra, canonical encoding injectivity & round-trip (`edPointEncode_inj`,
  `edPointDecode_edPointEncode`), and the RFC 8032 Straus finale theorems
  (`ed25519_straus_implies_verify{Core,_prehashed,_prehashed_strict,_strict}`).
- `Boot0Ed25519Decompress{Math,Helpers,Base,Proof}`: Zero-assumption
  machine-code proof of `CompressedEdwardsY::decompress` / `VerifyingKey::from_bytes`
  (`PC_VERIFYING_KEY_NEW`, 391 insns, 36 callees, including unaligned 40-byte `memcpy` via
  `Boot0Ed25519VerifyRawPrepMemcpy` and `dalekDecompress_sound` → `bao1xBoot0_decompress_correct`).
- `Boot0Ed25519Straus{Base,Proof}`: Zero-assumption machine-code proof of `VerifyingKey::verify_raw`
  identity init, 256-iteration Straus width-5 NAF double-scalar multiplication (discharging all 4
  panic edges via `naf5_dispatch_spec`), `ProjectivePoint::as_extended`, `EdwardsPoint::compress`,
  and 13-register epilogue (`bao1xBoot0_verify_raw_straus_compress_zeroAssump`), bridged directly
  to `edPointEncode (edPointAdd (edZMul (nafSum aNaf) A) (edZMul (nafSum bNaf) B))`.
- `Boot0Ed25519Scalar{SubL,Phase1,Phase2A,Phase2B,Proof}`: Zero-assumption machine-code proofs of
  `Scalar29::sub_l` (`bao1xBoot0_scalar29_sub_l_correct`) and `Scalar29::montgomery_mul` mod `edL`
  (`dalekScalarMontMulSpec_mod_L`, `bao1xBoot0_scalar29_montgomery_mul_mod_L`).
- `Boot0Ed25519SigTryFrom{Phase1,Phase2A,Phase2B,Phase2C,Proof}`: Zero-assumption
  machine-code proofs of canonical scalar rejection (`canonical_bytes_iff_lt_edL`) and full
  `InternalSignature::try_from` (`bao1xBoot0_internalSignature_tryFrom_correct`,
  `internalSigTryFromCallSpec`, using `bao1xBoot0_memcpy_unaligned_64_to1` from
  `Boot0Ed25519VerifyRawPrepMemcpy`).
- `Boot0Ed25519{OuterBase,VerifyPrehashedProof,VerifyStrictBase,OuterWrappers}`:
  Machine-code verification of all 107 RV32IMAC instructions across both outer `ed25519-dalek`
  wrappers (`VerifyingKey::verify_prehashed` `0x6000_6c72` and `VerifyingKey::verify_strict`
  `0x6001_3816`, including zero-assumption `bao1xBoot0_memcpy_unaligned_64_from1` from
  `Boot0Ed25519VerifyRawPrepMemcpy`, `InternalSignature::try_from`, `Sha512::finalize`,
  `decompress`, `is_small_order`, `memcmp(32)`, and non-vacuous trace-scoped `COMBOHASH`
  contracts + `outerWrapperContracts_nonvacuous`), bridged directly to RFC 8032
  `ed25519phVerifySpec` and `ed25519VerifyStrictSpec`
  (`bao1xBoot0_verify_{prehashed,strict}_implies_rfc8032`).
- `Boot0Ed25519Combohash{Base,Drivers,Proof}`: Hardware `COMBOHASH` MMIO SHA-256/SHA-512
  machine-code proofs (`bao1xBoot0_combohash_sha256_compress_block_correct`,
  `bao1xBoot0_combohash_sha512_compress_blocks_correct`, `bao1xBoot0_sha512_finalize_correct`,
  `bao1xBoot0_sha512_finalize_framed`, and `bao1xBoot0_combohash_drivers_nonvacuous`), verifying
  FIPS 180-4 SHA-512 padding, final block streaming, and digest readback over `Boot0Steps`.
- `Boot0Ed25519Rfc8032Bridge`: End-to-end `SigCheckRunContract` bridge connecting
  `Boot0ValidateSound.sigCheckCallContract_mk_rfc8032` directly to the Phase-2B machine-code
  proofs (`bao1xBoot0_rfc8032_obligation1_decompress` zero-assumption;
  `bao1xBoot0_sigCheckRunContract_rfc8032_of_verifyRaw` parameterized solely over trace-scoped
  `VerifyRawContract`).
- `Boot0Ed25519VerifyRawPrep{Math,MemBase,MemcpyBase,Memcpy,Scalar,Naf,SegA1,SegA2,SegA3a,SegA3,}`:
  Complete machine-code proof of all 576 RV32IMAC instructions in `VerifyingKey::verify_raw`'s top
  half (`0x6001_2cfe..0x6001_3490`): domain prefix + `R || pk || msg` `COMBOHASH` SHA-512
  streaming/padding/digest readout, 512-bit `Scalar::from_bytes_mod_order_wide` (`Scalar29`
  Montgomery reduction mod `edL`), width-5 NAF encoding, and `NafLookupTable5` construction
  (`bao1xBoot0_verify_raw_prep_correct`, `bao1xBoot0_verify_raw_prep_digest_eq`).
- `Boot0Ed25519Finale`: Zero-cryptographic-assumption end-to-end RFC 8032 closure directly over
  official `v0.10.0` `bao1x-boot0.img` — `sha512CompressBlocksContract_concrete`, full 837-insn
  `bao1xBoot0_verify_raw_correct` (`0x6001_2cfe..0x6001_3802`, zero unproved callees),
  `verifyRawContract_concrete` (`stackWords = 1856 ≤ 3992`),
  `outerWrapperContracts_concrete_nonvacuous`,
  `bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump`, and the crown-jewel
  `bao1xBoot0_rustEntry_rfc8032_endToEnd`.
-/
