# Baochip-1x `boot0` Formal Verification (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0`)

Machine-checked Lean 4 verification directly over the exact **official `v0.10.0` `bao1x-boot0.img`
binary** under unified M-mode `Kraken.RISCV.MmioByteSteps` (`RV32IMAC` + `Zicsr` + `Zifencei` +
Bao1x `cflush.d.l1`), bridged to the certified **11,548-FF Baochip-1x Quartz/Silicon netlist**.

All verified modules enforce `module`, `set_option autoImplicit false`, strictly `<= std3`
(`[propext, Classical.choice, Quot.sound]`), zero `sorry`, zero `native_decide`, zero `bv_decide`,
and zero custom axioms.

---

## Attested Binary Artifacts (`v0.10.0`, `xous-core/bao1x-boot#v0100`)

| Artifact | Size | Load Address | Commit / Toolchain | Cryptographic Digest |
| :--- | ---: | :--- | :--- | :--- |
| `bao1x-boot0.img` | `93,296` B (`0x16c70`) | `0x6000_0000` (`BOOT0_START`) | `v0.10.0` (`5397e1b48`) | SHA-256 `c16498abcbbdd4d5eadc9cfb9bc2db4087b54bdc98bb3d10a29bd1b30f6ab97f` |
| `boot0 partition` (zero-padded `128 KiB`, kernel-proved `<= std3`) | `131,072` B (`0x20000`) | `0x6000_0000..0x6001_ffff` | `baobit` `441559d7e1984623ec0a52f60f90240c740b6c41` | SHA-512 `a0680a73106600c4ece34f9393fc5c8eed4885e844b1b78b58fb3a8a299a885cd794c667a5e787083bce46bf7aff8d3f4affa6a93a38ba7b507bb0d47c70fa01` |
| `boot0 code only` (`[0x300..93296]`, kernel-proved `<= std3`) | `92,528` B (`0x16970`) | `0x6000_0300..0x6001_6c6f` | `baobit` `441559d7e1984623ec0a52f60f90240c740b6c41` | SHA-512 `563802e7f10fd0ca0a1c700c6313eff624aa57d9cd88d3c33af4b720eff5480432e01c116925a324a96e12d92953d7cb6076ea4557a22058e1a61be4c2b4dee2` |
| `bao1x-boot1.img` (handoff ABI) | `195,584` B (`0x2fc00`) | `0x6002_0000` (`BOOT1_START`) | `v0.10.0` (`5397e1b48`) | SHA-256 `b847c946c43eda01910384b08d1b8c562a0c4cd40416191195096da0b57dd703` |

Both official `v0.10.0` `baobit` SHA-512 audit reference digests from
`https://github.com/betrusted-io/xous-core/tree/dev/bao1x-boot#v0100` are proved directly inside
Lean 4's kernel (`<= std3`, zero `native_decide`, zero custom axioms) over `bao1xBoot0Bytes` via
`Boot0Sha512PartCert` and `Boot0Sha512CodeCert`, and composed with every functional, security,
silicon, and cryptographic property in the unified top-level theorem
`bao1xBoot0_v0100_verified_endToEnd` (`Bao1xBoot0EndToEnd.lean`).

Burned-in Ed25519 root public keys (`0x6000_00bc`, `4 × 36` B):
- Slot `0` (`"bao1"`), Slot `1` (`"bao2"`), Slot `2` (`"beta"`), Slot `3` (`"dev "`,
  `DEVELOPER_KEY_SLOT` — unique slot carrying tag `0x2076_6564`).
- All 4 keys are proved valid, non-small-order Curve25519 points (`Boot0Ed25519Spec`).

---

## Module Inventory (`92` Core Modules + Public Entrypoint)

| Layer | Module | Role & Headline Theorems |
| :--- | :--- | :--- |
| **Data, Hash Certs & Spec** | `Boot0ImageData{Types,Lo,Hi,}.lean` | Exact `93,296`-byte `bao1x-boot0.img` sharded radix tree (`bao1xBoot0Bytes_size`, `bao1xBoot0Bytes_get`) |
| | `Boot0Sha512Kit.lean` | Pure-`Nat` GMP FIPS 180-4 SHA-512 kernel proved equivalent to `Sha512.Spec.sha512`, `bao1xBoot0PartitionBytes` (`128 KiB`), `bao1xBoot0CodeOnlyBytes` (`92,528` B), and official `v0.10.0` `baobit` constants |
| | `Boot0Sha512PartCert.lean` | Kernel-checked `<= std3` SHA-512 proof of `v0.10.0` `boot0 partition` (`bao1xBoot0_v0100_partition_sha512_exact`: `a0680a73...47c70fa01`) |
| | `Boot0Sha512CodeCert.lean` | Kernel-checked `<= std3` SHA-512 proof of `v0.10.0` `boot0 code only` (`bao1xBoot0_v0100_codeOnly_sha512_exact`: `563802e7...4c2b4dee2`) |
| | `Boot0Header.lean` | Physical address map, `SignatureInFlash`, `StaticsInRom`, 4 pubkeys, jump table, KAT & 13 `COMBOHASH` table certs |
| | `Boot0Specs.lean` | `Boot0Step`/`Boot0Steps`, 3-aperture `Bao1xMmioMemLayout`, `EarlyInitComplete`, `SigCheckOracle`, `KeyNotRevoked`, `ImageAcceptedUnderKey`, `SecretsWipedSpec`, `TrappedInBoot0`, `JumpedToBoot1` |
| | `Boot0VerifierCore.lean` | Fast fetch-decode bridge, MMIO-log combinators, self-loop trap closure (`trappedInBoot0_of_selfLoop`), symbolic executor (`symExecSteps_sound`) |
| | `Boot0RomGmp.lean` | Pure-GMP `RadixTree4` chunk readers and `boot0U{16,32}At` bridges |
| | `Boot0ProofKit.lean` | Shared `MmioByteSteps.deterministic`, `SramMapped`, `memLoad*`, `MemReadsBytes`, loop combinators |
| **Hardware & Silicon Bridge** | `Boot0HwDecodeBridge.lean` | `bao1xBoot0_mmio_aperture_routing`, `bao1xBoot0_decode_agrees_with_vexRiscv` |
| | `Boot0AuditCaveatsProof.lean` | `bao1xBoot0_discharges_auditCaveats` (zero AES, zero `SFENCE.VMA`/`satp`, zero `LR.W`/`SC.W`, all 6 AMOs pinned to M2 SRAM) |
| | `Boot0SiliconBridge.lean` | `baochip1xSilicon_reset_to_boot0_entry` (POR → `pc = mtvec = 0x6000_0000`), `baochip1xSilicon_boot0_inNetlist_and_m0_pins`, `baochip1xSilicon_pAxi_handshakes_adapter0` |
| **Early Hardware Init & Traps** | `Boot0EarlyInitKit.lean` | Local stepping, SRAM framing, and symbolic-block automation for early init |
| | `Boot0EntryAndTrapsProof.lean` | `bao1xBoot0_entry_trampolines`, `bao1xBoot0_abort_and_die_trapped` (`20` `die_no_std` sleds), `bao1xBoot0_rrc_secMode_init`, `bao1xBoot0_sram_irq_sensor_mesh_init`, `bao1xBoot0_timer0_init` |
| | `Boot0ClockInitProof.lean` | `bao1xBoot0_clock_350mhz_init` (350/348 MHz CGU + PLL + `StaticsInRom` + `check_pll`) |
| | `Boot0CoreUserProof.lean` | `bao1xBoot0_coreUser_set_init` (`Coreuser::set` M1 `0xE000_2000`) |
| | `Boot0HashAndKatProof.lean` | `bao1xBoot0_init_hash` (13-table `SCERAM` load + `COMBOHASH` init + `MFSM_DONE`) |
| | `Boot0EarlyInitProof.lean` | `bao1xBoot0_hash_engine_init_and_kat`, `bao1xBoot0_earlyInit_complete` (all 7 `EarlyInitComplete` blocks from `0x6000_0000`) |
| **Whole-Binary CFG & Policy** | `Boot0CfgBitmaps.lean` | Exact reachable code / entry / vtable bitmaps over `[0x6000_0000, 0x6001_4004)` |
| | `Boot0CfgScan.lean` | Kernel-checked bank-by-bank instruction scanner (`bao1xBoot0_cfg_scan_b00..b10`) |
| | `Boot0CfgStepCases.lean` | `Boot0Step` case-split classification for every RV32IMAC 32-bit and 16-bit opcode |
| | `Boot0CfgNonEscape.lean` | `bao1xBoot0_rodata_tables_and_mtvec_exact`, `bao1xBoot0_whole_binary_nonEscape` (`0x6000_6a68: c.jr t0` sole ROM exit) |
| | `Boot0CfgAndPolicyProof.lean` | `bao1xBoot0_compare_refkeys_gates`, `bao1xBoot0_mutual_distrust_gates`, `bao1xBoot0_selfCheck_gates`, `bao1xBoot0_devMode_gates`, `bao1xBoot0_altBoot_selection_exact`, `bao1xBoot0_bootLoop_gates`, `bao1xBoot0_policy_dichotomy` |
| **`validate_image`, `erase_secrets`, `rust_entry`** | `Boot0ValidateGates.lean` | Gates 1–4a (`pk_src.magic`, `sig.magic`, `version`, `function_codes` loop) & Gate 5b (`bao1xBoot0_revocation_check_exact`: 138-step 5× flushed dual-OWC revocation gate) |
| | `Boot0ValidateSound.lean` | Gates 4b, 5a, 5b-branch, 5c–5e (including FIDO2 `aad_len ≤ 60` gate), Gate 6 (`bao1xBoot0_validateImage_jumpTable_safe`, ARB), Gate 7 (sret `Ok` packaging), trace-specific `SigCheckRunContract` + conditional Phase-2B constructor `sigCheckCallContract_mk_rfc8032` + `sha512HasherHolds_nonvacuous_prefix`, `bao1xBoot0_validate_image_sound` |
| | `Boot0EraseSecretsProof.lean` | `SecretsWipedStrongSpec` (dynamic `CoreUserBoot0Init` + `RrcSecModeInit` + all 8 ordered 32-bit `AORAM` zero-writes + 47-step zero-contract + OWC 85 `< 15` gate; static `.rodata` & call-site certs for `KEY_SLOTS` `0x03` / `ERASE_PROOF` / OWC 85 advance), `bao1xBoot0_erase_secrets_sound` |
| | `Boot0RustEntryPolicyProof.lean` | `rust_entry` call sites & gates, `bao1xBoot0_rustEntry_devKey_forces_wipe`, `bao1xBoot0_rustEntry_boot_policy` (end-to-end `validate_image` → `erase_secrets` → `jump_to` / `TrappedInBoot0`) |
| **Crypto KAT, Ed25519 & `boot1` ABI** | `Boot0CryptoKat.lean` | FIPS 180-4 SHA-256/SHA-512 constants & KAT (`bao1xBoot0_sha512_kat_matches_fips180_4`), all 13 `COMBOHASH` tables & MMIO driver, `bao1xBoot0_jumpTo_exec`, `bao1xBoot0_boot1_handoff_abi` |
| | `Boot0Ed25519Spec.lean` | RFC 8032 `rfc8032Ed25519phOracle` / `rfc8032Ed25519phStrictOracle`, `bao1xBoot0_pubkeys_valid_ed25519`, `bao1xBoot0_ed25519_rodata_exact`, `bao1xBoot0_self_sig_header_and_points_valid` |
| | `Boot0CryptoSym.lean` | Flat-register symbolic execution engine for fixed-step-count / branchless field/scalar routines |
| | `Boot0Ed25519CodeProof.lean` | `curve25519-dalek` machine-code proofs (`bao1xBoot0_subtle_black_box_correct`, `bao1xBoot0_fe2625_ct_assign_correct`, `bao1xBoot0_scalar29_to_bytes_correct`, `bao1xBoot0_memcmp_correct`, `bao1xBoot0_fe2625_reduce_mod_p25519`) |
| | `Boot0Ed25519GatesProof.lean` | Composed Ed25519 field & signature verification gates (`bao1xBoot0_fe2625_neg_mod_p25519`, `bao1xBoot0_fe2625_sub_mod_p25519`, `bao1xBoot0_scalar_highbit_check_exact`, `bao1xBoot0_verify_prehashed_gates`, `bao1xBoot0_verify_strict_gates`, `bao1xBoot0_verify_raw_domain_and_combohash`, `bao1xBoot0_is_small_order_calls_exact`) |
| | `Boot0CryptoSymV2.lean` | Scalable Phase-2B symbolic execution & arithmetic kit (`WordTree4`, `CryptoRegsV2`, `CryptoMemV2`, `CryptoCallSpec`, `fe2625_shift_mul`) |
| | `Boot0Ed25519SqProof.lean` | `FieldElement2625::square_internal` & reduced `square` machine-code proofs mod `p25519` (`bao1xBoot0_fe2625_square_internal_correct`, `bao1xBoot0_fe2625_square_mod_p25519`) |
| | `Boot0Ed25519Mul{Phase1,Proof}.lean` | `1,255`-step `FieldElement2625::mul` (`47` callers) machine-code proof mod `p25519` (`bao1xBoot0_fe2625_mul_mod_p25519`, `fe2625MulCallSpec`) |
| | `Boot0Ed25519Tier1{Mem,Bytes,Points,}Proof.lean` | Tier-1 `curve25519-dalek` machine-code proofs: `memset`, `memcpy`, `FieldElement2625::to_bytes`, `ct_eq`, `CompletedPoint::{as_projective,as_extended}`, `pow2k`, and `25`-call `pow22501` |
| | `Boot0Ed25519Curve{Base,Ops,Proof,Closed}.lean` | Curve25519 arithmetic machine-code proofs (`fe2625_reduce63`, full return-to-`ra` `FieldElement2625::{neg,sub_assign}`, zero-assumption `CurveBaseContracts`/`SmallOrderContracts`, and all 5 zero-assumption Curve25519 group ops: `as_projective_niels`, `ProjectivePoint::double`, semantic `is_small_order`, `EdwardsPoint` add/sub `ProjectiveNielsPoint`) |
| | `Boot0Ed25519Naf{Base,Proof}.lean` | Zero-assumption width-5 NAF (`Scalar::non_adjacent_form(5)`, discharging the sole panic edge in `verify_raw`) & `NafLookupTable5::<ProjectiveNielsPoint>::from` (`[P, 3P, ..., 15P]`) machine-code proofs |
| | `Boot0Ed25519FieldPrime.lean` | Kernel-verified `<= std3` primality of `p25519 = 2^255 - 19` (`p25519_prime`), exact Fermat inversion (`feMul_feInv`), and `edD_nonsquare` |
| | `Boot0Ed25519VerifyMath.lean` | Complete Twisted-Edwards group law (`edPointAdd_assoc`, `edPointMul8_add`), Straus/NAF scalar-mul algebra, `edPointEncode_inj` & `edPointDecode_edPointEncode`, and RFC 8032 Straus finale bridge (`ed25519_straus_implies_verify{Core,_prehashed,_prehashed_strict,_strict}`) |
| | `Boot0Ed25519UnalignedMemcpy{Base,}.lean` | Zero-assumption unaligned 40-byte `memcpy` machine-code proofs (`bao1xBoot0_memcpy_unaligned_40_to3`, `bao1xBoot0_memcpy_unaligned_40_from3`) for `Option<EdwardsPoint>` sret layout |
| | `Boot0Ed25519Decompress{Math,Helpers,Base,Proof}.lean` | Zero-assumption machine-code proof of `CompressedEdwardsY::decompress` / `VerifyingKey::from_bytes` (`PC_VERIFYING_KEY_NEW`, 391 insns, 36 callees: `dalekDecompress_sound`, `bao1xBoot0_decompress_correct`) |
| | `Boot0Ed25519Straus{Base,Proof}.lean` | Zero-assumption machine-code proof of `VerifyingKey::verify_raw` identity init, 256-iter width-5 NAF Straus loop (discharging all 4 panic edges via `naf5_dispatch_spec`), `ProjectivePoint::as_extended`, `EdwardsPoint::compress`, & 13-reg epilogue (`bao1xBoot0_verify_raw_compress_epilogue_correct`, `bao1xBoot0_straus_loop_correct`, `bao1xBoot0_verify_raw_straus_compress_zeroAssump`) |
| | `Boot0Ed25519Scalar{SubL,Phase1,Phase2A,Phase2B,Proof}.lean` | Zero-assumption `Scalar29` machine-code proofs: `Scalar29::sub_l` (`bao1xBoot0_scalar29_sub_l_correct`) and `Scalar29::montgomery_mul` mod `edL` (`dalekScalarMontMulSpec_mod_L`, `bao1xBoot0_scalar29_montgomery_mul_mod_L`) |
| | `Boot0Ed25519SigTryFrom{Phase1,Phase2A,Phase2B,Phase2C,Memcpy,Proof}.lean` | Zero-assumption `InternalSignature::try_from` machine-code proofs: canonical `< edL` scalar rejection (`canonical_bytes_iff_lt_edL`), unaligned 64-byte `memcpy(dst+1, src, 64)` (`bao1xBoot0_memcpy_unaligned_64_to1`), and full `InternalSignature::try_from` (`bao1xBoot0_internalSignature_tryFrom_correct`, `internalSigTryFromCallSpec`) |
| | `Boot0Ed25519Unaligned64.lean` | Zero-assumption unaligned 64-byte `memcpy` machine-code proof (`bao1xBoot0_memcpy_unaligned_64_from1`) for `InternalSignature` extraction |
| | `Boot0Ed25519{OuterBase,VerifyPrehashedProof,VerifyStrictBase,OuterWrappers}.lean` | Machine-code verification of `VerifyingKey::verify_prehashed` (`0x6000_6c72`, 47 insns) & `VerifyingKey::verify_strict` (`0x6001_3816`, 60 insns, zero-assumption `InternalSignature::try_from` + `Sha512::finalize` + `decompress` + `is_small_order` + `memcmp` + read-only `MsgPreservingFrame`, trace-scoped `COMBOHASH` contracts + `outerWrapperContracts_nonvacuous`), bridged directly to RFC 8032 `ed25519phVerifySpec` & `ed25519VerifyStrictSpec` (`bao1xBoot0_verify_{prehashed,strict}_implies_rfc8032`) |
| | `Boot0Ed25519Combohash{Base,Drivers,Proof}.lean` | Hardware `COMBOHASH` MMIO SHA-256/SHA-512 machine-code proofs (`bao1xBoot0_combohash_sha256_compress_block_correct`, `bao1xBoot0_combohash_sha512_compress_blocks_correct`, `bao1xBoot0_sha512_finalize_correct`, `bao1xBoot0_sha512_finalize_framed`, `bao1xBoot0_combohash_drivers_nonvacuous`) verifying FIPS 180-4 SHA-512 padding, final block streaming, and digest readback over `Boot0Steps` |
| | `Boot0Ed25519Rfc8032Bridge.lean` | End-to-end `SigCheckRunContract` bridge (`bao1xBoot0_rfc8032_obligation1_decompress` zero-assumption; `bao1xBoot0_sigCheckRunContract_rfc8032_of_verifyRaw` assembling `SigCheckRunContract env rfc8032Ed25519phOracle hRun` parameterized solely over trace-scoped `VerifyRawContract`) |
| | `Boot0Ed25519VerifyRawPrep{Math,MemBase,MemcpyBase,Memcpy,Scalar,Naf,SegA1,SegA2,SegA3a,SegA3,}.lean` | Complete 11-module machine-code proof of all 576 RV32IMAC instructions in `VerifyingKey::verify_raw`'s top half (`0x6001_2cfe..0x6001_3490`): domain prefix + `R \|\| pk \|\| msg` `COMBOHASH` SHA-512 streaming/padding/digest readout, 512-bit `Scalar::from_bytes_mod_order_wide` (`Scalar29` Montgomery reduction mod `edL`), width-5 NAF encoding, and `NafLookupTable5` construction (`bao1xBoot0_verify_raw_prep_correct`, `bao1xBoot0_verify_raw_prep_digest_eq`) |
| | `Boot0Ed25519Finale.lean` | Zero-cryptographic-assumption RFC 8032 closure directly over official `v0.10.0` `bao1x-boot0.img`: `sha512CompressBlocksContract_concrete`, full 837-insn `bao1xBoot0_verify_raw_correct` (`0x6001_2cfe..0x6001_3802`, zero unproved callees), `verifyRawContract_concrete` (`stackWords = 1856 ≤ 3992`), `outerWrapperContracts_concrete_nonvacuous`, `bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump`, and crown-jewel `bao1xBoot0_rustEntry_rfc8032_endToEnd` |
| | `Boot0CryptoEd25519.lean` | Clean umbrella re-exporting all Ed25519 / Curve25519 verification modules (`Spec`, `CryptoSym{,V2}`, `CodeProof`, `GatesProof`, `SqProof`, `MulProof`, `Tier1Proof`, `CurveProof`, `CurveClosed`, `NafProof`, `FieldPrime`, `VerifyMath`, `DecompressProof`, `StrausProof`, `ScalarProof`, `SigTryFromProof`, `OuterWrappers`, `CombohashProof`, `Rfc8032Bridge`, `VerifyRawPrep`, `Finale`) |
| **Public Auditor Entrypoint** | `Bao1xBoot0EndToEnd.lean` | Unified top-level theorem `bao1xBoot0_v0100_verified_endToEnd` (pinning both official `v0.10.0` `baobit` SHA-512 digests + all silicon/early-init/security/crypto/COMBOHASH/zero-cryptographic-assumption RFC 8032 `rust_entry`/non-vacuity guarantees), plus `bao1xBoot0_silicon_reset_caveats_and_earlyInit`, `bao1xBoot0_noncrypto_boot_security_endToEnd`, `bao1xBoot0_crypto_kat_ed25519_and_boot1_abi`, `bao1xBoot0_endToEnd_nonvacuity_witness` |

---

## TCB & Verification Boundary Notes

1. **ISA & Hardware Bridge:** Instruction execution uses `Kraken.RISCV.MmioByteSteps .rv32imacM`
   directly on the raw `93,296`-byte image (`bao1xBoot0Bytes`). `Boot0HwDecodeBridge` proves
   exact 3-aperture AXI4 routing (`M0`/`M1`/`M2`) and `Kraken ↔ VexRiscv` decoder agreement;
   `Boot0AuditCaveatsProof` discharges the Baochip-1x silicon `AuditCaveats`; and
   `Boot0SiliconBridge` links power-on reset (`pc = mtvec = 0x6000_0000`), in-netlist M1
   peripherals (`CoreUser`, `IrqArray13`, `CramsocTimer`, `CsrBridge`), and all 5 M0 `p_axi_*`
   channels to any certified 11,548-FF `Baochip1xSiliconCorrectness` netlist.
2. **Non-Cryptographic vs. Cryptographic Separation (Zero Axioms):**
   `validate_image` and `rust_entry` non-cryptographic security properties (header checks,
   burned-in key selection, 5× flushed dual-OWC revocation, FIDO2 `aad_len ≤ 60`, jump-table
   anti-rollback, anti-glitch key complement, developer-key / `DEVELOPER_MODE` secret wipe,
   whole-binary non-escape, and `jump_to` ABI handoff) are parameterized over a trace-specific
   pure-`Prop` `SigCheckRunContract env oracle hRun` (zero Lean axioms, enforcing 164-byte
   `Option<EdwardsPoint>` sret at `PC_VERIFYING_KEY_NEW`, full 192-byte `MemHasVerifyingKey` at
   `PC_VERIFY_PREHASHED`/`PC_VERIFY_STRICT`, prefix-faithful `Sha512HasherHolds` over both SRAM
   and `COMBOHASH` MMIO logs, and `CombohashPrehashedConsistent`/`CombohashStrictConsistent`).
   `sigCheckCallContract_mk_rfc8032` is a conditional Phase-2B modular composition constructor
   assembling `SigCheckRunContract env oracle hRun` for `rfc8032Ed25519phOracle` /
   `rfc8032Ed25519phStrictOracle` from those 3 hardware-faithful leaf obligations, while
   `sha512HasherHolds_nonvacuous_prefix`, `memHasVerifyingKey_nonvacuous_boot0_pubkeys`, and
   `rfc8032_strict_sig_nonvacuous` prove zero-hypothesis concrete non-vacuity directly in Lean's
   kernel. `Boot0CryptoKat` and `Boot0CryptoEd25519` (`Boot0Ed25519Spec`, `Boot0Ed25519CodeProof`,
   `Boot0Ed25519GatesProof`) discharge the FIPS 180-4 constants/KAT, hardware `COMBOHASH` MMIO
   driver, burned-in Curve25519 point validity, `curve25519-dalek` fixed-step-count / branchless
   field/scalar primitives (functional & fixed-step-count correctness, not relational CT
   non-interference), zero-assumption Curve25519
   group/NAF/decompression/Straus+compress/Scalar29/`InternalSignature::try_from` machine-code
   proofs (`Boot0Ed25519{Mul,Tier1*,Curve*,Naf*,Decompress*,Straus*,Scalar*,SigTryFrom*}`), pure
   RFC 8032 Straus finale algebra (`Boot0Ed25519FieldPrime`, `Boot0Ed25519VerifyMath`), and
   `verify_prehashed` / `verify_strict` / `is_small_order` machine-code gates, and ALL 837 RV32IMAC
   instructions of `VerifyingKey::verify_raw` (`0x6001_2cfe..0x6001_3802`, zero unproved callees)
   in `Boot0Ed25519VerifyRawPrep*` & `Boot0Ed25519Finale` (`bao1xBoot0_verify_raw_correct`,
   `verifyRawContract_concrete`, `outerWrapperContracts_concrete_nonvacuous`,
   `bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump`, `bao1xBoot0_rustEntry_rfc8032_endToEnd`).
   **Explicit Non-Cryptographic Premises of the End-to-End RFC 8032 Closure:** cryptographic
   signature verification has **zero** remaining cryptographic assumptions or unproved callees.
   `bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump` and `bao1xBoot0_rustEntry_rfc8032_endToEnd`
   explicitly state their exact remaining non-cryptographic boundary conditions:
   - External M0 hardware `COMBOHASH` poll liveness (`CombohashDriver.CombohashDoneLiveness env`)
     and hardware SHA-512 digest-readback fidelity (`CombohashPrehashedConsistent` /
     `CombohashStrictConsistent` inside `ValidateImageRun`, verified against the exact ordered
     `COMBOHASH` DMA write stream),
   - Caller SRAM frame validity (`InSramSpan spVal 1352`) and strict-arm message address non-wrap
     (`hdr.aadLen ≠ 0#32 → a1 + a2 < 2^32`), and
   - Three multi-call-safe event-count/`sp`-scoped `FirstReturnSteps` premises (`hFromFirstRet`
     guarded by `hRun.disc ≠ 0#32`, `hPhFirstRet` scoped by
     `pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32)`, and `hStFirstRet` scoped
     by `pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16)`): strictly separating
     Visit #1 from Visit #2 across paranoid recheck, `self_check 1 → 2`, `boot_order` fallback, and
     the intra-`validate_image` 4-key loop via `validate_image`'s mandatory `OPT2 := 4` reset at
     `0x6000_af70` / `0x6000_b1d4` (certified universally in
     `Boot0Ed25519OuterBase.multiCall_countOpt2_separation`; a future Stage-2 `Boot0StepsInCrypto`
     upgrade can eliminate these 3 premises altogether).
3. **External Peripheral Liveness & Indirect-Call Discipline:**
   `Boot0EarlyInitProof` assumes explicit external MMIO readiness predicates (`DuartReadyLiveness`,
   `PllLockLiveness`, `HashDoneLiveness`) for external M0 polls; `Boot0CfgNonEscape` assumes
   `Boot0IndirectDiscipline` on runtime `ra`/vtable targets (with all 65 `.rodata` jump-table
   entries and all 15 vtable pointers statically certified inside `inBoot0EntryPc`).
4. **Verified Real-Binary Finding (`mtvec` 4-Byte Hardware Masking):**
   Under the RISC-V privileged specification (`mtvec &&& ~~~3#32`), neither `abort`
   (`0x6000_045a`) nor `_start_trap_aligned` (`0x6000_22ce`) in official `v0.10.0`
   `bao1x-boot0.img` is 4-byte aligned (both are `2 mod 4` under RVC):
   - `_start_trap_aligned` (`0x6000_22ce`) masks to `0x6000_22cc` (`c.j -104 → 0x6000_2264`),
     which jumps cleanly into the 4× `c.nop` sled (`0x6000_2264..0x6000_226a`) directly preceding
     the trap handler body (`0x6000_226c`), certifying why the upstream `boot0_irq.rs` nop-sled
     workaround succeeds on silicon.
   - `abort` (`0x6000_045a`) masks to `0x6000_0458` (halfword `0x0000`, illegal instruction),
     causing any early synchronous exception before `mtvec` is switched to enter a 1-step
     fail-safe infinite self-trap loop at `0x6000_0458` — strictly contained inside `InBoot0Rom`
     with zero escape, bypassing the debug `'u'` DUART loop at `0x6000_045a`.
