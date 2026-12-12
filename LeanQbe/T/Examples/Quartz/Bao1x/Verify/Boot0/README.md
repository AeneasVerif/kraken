# Baochip-1x `boot0` Formal Verification

`LeanQbe/T/Examples/Quartz/Bao1x/Verify/Boot0/` (`89` Lean 4 modules) and its companion hardware-refinement directory `../KrakenRefines/MMode/` (`7` Lean 4 modules, entrypoint [`Bao1xBoot0SiliconRefines.lean`](../KrakenRefines/MMode/Bao1xBoot0SiliconRefines.lean)) contain machine-checked Lean 4 proofs about the `v0.10.0` `bao1x-boot0.img` bootloader binary for the Baochip-1x RISC-V SoC.

Execution semantics are given by [`Kraken.RISCV.MmioByteSteps`](../../../../../../../Kraken/RISCV/MmioSem.lean) (`.rv32imacM`: `RV32IMAC` + `Zicsr` + `Zifencei` + Bao1x `cflush.d.l1`) operating directly on the embedded `93,296`-byte machine-code image, paired with refinement theorems connecting the ISA model to the `11,548`-FF Baochip-1x Quartz RTL model and any `Baochip1xSiliconCorrectness`-certified gate-level netlist.

All `96` modules (`89` under `Boot0/` + `7` under `KrakenRefines/MMode/`) use `module` and `set_option autoImplicit false`, and all `225` registered headline theorems (`175` in [`scripts/headlines.d/bao1x_boot0.txt`](../../../../../../../scripts/headlines.d/bao1x_boot0.txt) and `50` in [`scripts/headlines.d/bao1x_mmode.txt`](../../../../../../../scripts/headlines.d/bao1x_mmode.txt)) depend only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with no `sorry`, `native_decide`, `bv_decide`, or custom axioms.

---

## Target Binary and Reference Digests

The verified image is the `v0.10.0` `bao1x-boot0.img` release documented at [xous-core/bao1x-boot#v0100](https://github.com/betrusted-io/xous-core/tree/dev/bao1x-boot#v0100) (`xous-core` commit `5397e1b488c081566cef2c0e597e05426f67c1c3`, `baobit` commit `441559d7e1984623ec0a52f60f90240c740b6c41`).

| Artifact | Size | Address Range | Reference Digest | How Checked |
| :--- | ---: | :--- | :--- | :--- |
| `bao1x-boot0.img` (raw image) | `93,296` B (`0x16c70`) | `0x6000_0000..0x6001_6c6f` | SHA-256 `c16498abcbbdd4d5eadc9cfb9bc2db4087b54bdc98bb3d10a29bd1b30f6ab97f` (MD5 `33df6f9f2b4eabd569a125895f8bc1fa`) | [`scripts/check_boot0_bytes_sha256.py`](../../../../../../../scripts/check_boot0_bytes_sha256.py) |
| `boot0 partition` (zero-padded `128 KiB`) | `131,072` B (`0x20000`) | `0x6000_0000..0x6001_ffff` | SHA-512 `a0680a73106600c4ece34f9393fc5c8eed4885e844b1b78b58fb3a8a299a885cd794c667a5e787083bce46bf7aff8d3f4affa6a93a38ba7b507bb0d47c70fa01` | Lean kernel ([`Boot0Sha512PartCert.lean`](Boot0Sha512PartCert.lean)) + Python script |
| `boot0 code only` (`[0x300..93296]`) | `92,528` B (`0x16970`) | `0x6000_0300..0x6001_6c6f` | SHA-512 `563802e7f10fd0ca0a1c700c6313eff624aa57d9cd88d3c33af4b720eff5480432e01c116925a324a96e12d92953d7cb6076ea4557a22058e1a61be4c2b4dee2` | Lean kernel ([`Boot0Sha512CodeCert.lean`](Boot0Sha512CodeCert.lean)) + Python script |
| `bao1x-boot1.img` (handoff ABI only) | `195,584` B (`0x2fc00`) | `0x6002_0000` (`BOOT1_START`) | SHA-256 `b847c946c43eda01910384b08d1b8c562a0c4cd40416191195096da0b57dd703` | Header/trampoline ABI constants in [`Boot0CryptoKat.lean`](Boot0CryptoKat.lean) |

Both published `v0.10.0` `baobit` SHA-512 digests (`boot0 partition` and `boot0 code only`) are proved inside Lean's kernel against `Sha512.Spec.sha512` over the same `bao1xBoot0Bytes` definition used by all execution proofs, and are included directly in the top-level theorem `bao1xBoot0_v0100_verified_endToEnd`.

Burned-in Ed25519 root public keys (`0x6000_00bc`, `4 × 36` B):
- Slot `0` (`"bao1"`), Slot `1` (`"bao2"`), Slot `2` (`"beta"`), and Slot `3` (`"dev "`, `DEVELOPER_KEY_SLOT` — unique slot with tag `0x2076_6564`).
- All four keys are proved to decode canonically to valid, non-small-order Curve25519 points (`bao1xBoot0_pubkeys_valid_ed25519` in [`Boot0Ed25519Spec.lean`](Boot0Ed25519Spec.lean)).

---

## Building and Checking

All `Boot0/` and `KrakenRefines/MMode/` modules are imported by [`LeanQbe/T/Examples/Hub.lean`](../../../../Hub.lean), so they build with the default `LeanQbe` target. To build only the `boot0` verification entrypoints and check the embedded image bytes:

```bash
# Build the Boot0 ISA/crypto entrypoint and the companion M-mode silicon refinement entrypoint
lake build \
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Bao1xBoot0EndToEnd \
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.Bao1xBoot0SiliconRefines

# Independently reconstruct bao1xBoot0Bytes from Boot0ImageData{Types,Lo,Hi}.lean
# and verify its length (93,296 B), SHA-256, MD5, and both v0.10.0 SHA-512 digests
python3 scripts/check_boot0_bytes_sha256.py
```

Axiom guards (`#guard_msgs in #print axioms`) are checked during compilation on the top-level theorems, and all headline declarations are tracked in:
- [`scripts/headlines.d/bao1x_boot0.txt`](../../../../../../../scripts/headlines.d/bao1x_boot0.txt) (`175` theorems)
- [`scripts/headlines.d/bao1x_mmode.txt`](../../../../../../../scripts/headlines.d/bao1x_mmode.txt) (`50` theorems)

---

## Top-Level Theorems

| Theorem | Module | What It States |
| :--- | :--- | :--- |
| `bao1xBoot0_v0100_verified_endToEnd` | [`Bao1xBoot0EndToEnd.lean`](Bao1xBoot0EndToEnd.lean) | Conjunction of `Boot0V0100Sha512Certified` (image length `93,296`, both `v0.10.0` SHA-512 digests, and `baobit` commit string) together with the four bundles below. |
| `bao1xBoot0_silicon_reset_caveats_and_earlyInit` | [`Bao1xBoot0EndToEnd.lean`](Bao1xBoot0EndToEnd.lean) | Silicon POR reset to `pc = mtvec = 0x6000_0000` (M-mode, `satp = 0`), in-netlist M1 peripheral theorems (`CoreUser`, `IrqArray13`, `CramsocTimer`, adapters, `CsrBridge`) and 5-channel M0 `p_axi_*` read/write handshakes, 3-aperture routing and `Kraken ↔ VexRiscv` decoder agreement, `AuditCaveats` discharge, 7-block `EarlyInitComplete`, and trap containment for `abort`, `_resume_context`, and all `20` `die_no_std` sleds. |
| `bao1xBoot0_noncrypto_boot_security_endToEnd` | [`Bao1xBoot0EndToEnd.lean`](Bao1xBoot0EndToEnd.lean) | Whole-binary CFG non-escape (`PC_JUMP_TO_JR = 0x6000_6a68` is the sole ROM exit), policy dichotomy (`TrappedInBoot0` or `JumpedToBoot1` with `ImageAcceptedUnderKey` and dev-key/OWC-85 `SecretsWipedSpec`), standalone `validate_image` soundness, `erase_secrets` soundness (`SecretsWipedStrongSpec`), and `rust_entry` boot handoff / dev-key wipe / rejection trap parameterized over `(oracle : SigCheckOracle)` and trace-specific `SigCheckRunContract`. |
| `bao1xBoot0_crypto_kat_ed25519_and_boot1_abi` | [`Bao1xBoot0EndToEnd.lean`](Bao1xBoot0EndToEnd.lean) | FIPS 180-4 SHA-256/SHA-512 `.rodata` constants and SHA-512 KAT, all `13` `COMBOHASH` constant tables (`428` words) and MMIO driver/poll proofs, `bao1x-boot1.img` handoff ABI and `jump_to`, validity of all 4 burned-in root keys, Curve25519 `.rodata` and self-signature header/point checks, Ed25519 machine-code proofs (`mul`, `square`, `pow22501`, `is_small_order`, width-5 NAF, `NafLookupTable5::from`, `decompress`, Straus + `compress`, `Scalar29::montgomery_mul`, `InternalSignature::try_from`, `COMBOHASH` SHA-256/SHA-512/`Sha512::finalize`, `837`-instruction `verify_raw`), RFC 8032 algebra, and the end-to-end RFC 8032 `SigCheckRunContract` and `rust_entry` theorems below. |
| `bao1xBoot0_endToEnd_nonvacuity_witness` | [`Bao1xBoot0EndToEnd.lean`](Bao1xBoot0EndToEnd.lean) | Concrete `MmioEnv 32` and `Mem 32` witnessing layout/liveness predicates, concrete `Boot0Steps` segments (`0x6000_0000 → PC_START / PC_RUST_ENTRY → CoreUser`, `jump_to → JumpedToBoot1`, `die_no_std → TrappedInBoot0`), `Boot0PolicyExecution.trapped`, `Sha512HasherHolds`, 192-byte `MemHasVerifyingKey` for all 4 root keys, a concrete valid strict RFC 8032 Ed25519ph signature, `COMBOHASH` driver witnesses, and `OuterWrapperContracts` inhabitation. |
| `bao1xBoot0_v0100_partition_sha512_exact`, `bao1xBoot0_v0100_codeOnly_sha512_exact` | [`Boot0Sha512PartCert.lean`](Boot0Sha512PartCert.lean), [`Boot0Sha512CodeCert.lean`](Boot0Sha512CodeCert.lean) | Kernel-checked FIPS 180-4 `Sha512.Spec.sha512` proofs of the `128 KiB` zero-padded partition (`a0680a73...47c70fa01`) and `[0x300..93296]` code slice (`563802e7...4c2b4dee2`). |
| `bao1xBoot0_verify_raw_correct`, `bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump`, `bao1xBoot0_rustEntry_rfc8032_endToEnd` | [`Boot0Ed25519Finale.lean`](Boot0Ed25519Finale.lean) | Full `837`-instruction machine-code proof of `VerifyingKey::verify_raw` (`0x6001_2cfe..0x6001_3802`) with no unproved callees, instantiation of `SigCheckRunContract` for `rfc8032Ed25519phOracle` without cryptographic oracle hypotheses, and composition with `rust_entry` boot policy. |
| `bao1xCore_mmode_trace_refines_kraken`, `coreMModeRefines_nonvacuous` | [`../KrakenRefines/MMode/CoreMModeRefines.lean`](../KrakenRefines/MMode/CoreMModeRefines.lean) | Live multi-cycle `CoreBusStep` M-mode refinement for RV32IM M2 cycles with live RF/RAM/CSR coupling and quiet-IRQ preservation, standalone per-instruction unit bridges (`Zicsr`, `mModeTrap`, `MRET`, 16-bit RVC, 32-bit M0/M1 IO `LW`/`SW`), and a concrete 2-cycle non-vacuity witness. |
| `baochip1xQuartz_boot0_earlyInit_and_security`, `baochip1xSilicon_boot0_earlyInit_of_cert`, `baochip1xSilicon_boot0_security_and_crypto_of_cert`, `boot0_trampoline_k2_n2_coupled`, `baochip1xSilicon_boot0_closedRun_nonvacuity` | [`../KrakenRefines/MMode/Bao1xBoot0SiliconRefines.lean`](../KrakenRefines/MMode/Bao1xBoot0SiliconRefines.lean) | Transports coupled `QuartzBoot0ClosedRun` traces (`Boot0QuartzTraceCoupled`) across any `Baochip1xSiliconCorrectness` certificate, derives external M0 register state from `p_axi_*` pin events (`ValidRiscvM0Writes`), and provides concrete active-clock witnesses for POR reset and a 2-cycle (`k = 2, n = 2`) pre-loaded trampoline drain. |

---

## Verification Layers

1. **Binary Image, Header, and SHA-512 Certificates (`Boot0ImageData*`, `Boot0RomGmp`, `Boot0Sha512*`, `Boot0Header`):**
   Embeds all `93,296` bytes of `bao1x-boot0.img` as a 4-way radix tree (`bao1xBoot0Bytes`), proves a pure-`Nat` FIPS 180-4 SHA-512 evaluator equivalent to `Sha512.Spec.sha512`, and checks both published `v0.10.0` SHA-512 digests in the Lean kernel. Verifies the `SignatureInFlash` header, `StaticsInRom`, 4 burned-in pubkeys, jump tables, KAT bytes, and 13 `COMBOHASH` constant tables.
2. **ISA-to-Hardware Bridge and `AuditCaveats` (`Boot0HwDecodeBridge`, `Boot0AuditCaveatsProof`, `Boot0SiliconBridge`, `../KrakenRefines/MMode/*`):**
   Checks 3-aperture routing (`M0`: `0x4000_0000..0x5FFF_FFFF`, `M1`: `0xE000_0000..0xE003_FFFF`, `M2`: `0x6000_0000..0x7FFF_FFFF`), `Kraken ↔ VexRiscv` instruction decoding agreement, and Bao1x's four documented silicon caveats in [`../AuditCaveats.lean`](../AuditCaveats.lean) (`NoAesMemStall`: zero `Zknd`/`Zkne` AES instructions in the linear executable stream; `TlbSingleHitDiscipline`: zero `SFENCE.VMA`/`satp`/S-mode CSR instructions across all `40,962` even offsets; `NoIoAtomics`: zero `LR.W`/`SC.W`, and all `6` AMO sites — `5` `amoor.w` + `1` `amoadd.w` — targeting Main SRAM; plus `SiliconCsrSemantics`). Links POR reset (`pc = mtvec = 0x6000_0000`), in-netlist M1 peripherals, and 5-channel M0 `p_axi_*` pins to `Baochip1xSiliconCorrectness`.
3. **Early Hardware Initialization and Traps (`Boot0EarlyInitKit`, `Boot0EntryAndTrapsProof`, `Boot0ClockInitProof`, `Boot0CoreUserProof`, `Boot0HashAndKatProof`, `Boot0EarlyInitProof`):**
   Steps through reset trampolines, RRC security-mode setup, `Coreuser::set`, 350/348 MHz clock/PLL initialization, SRAM trim, IRQ/sensor/mesh setup, `Timer0`, `init_hash` (13-table `SCERAM` load + `COMBOHASH` init), and the SHA-512 KAT gate, plus permanent `TrappedInBoot0` containment for `abort`, `_resume_context`, and all `20` 17-copy `die_no_std` sleds.
4. **Whole-Binary CFG Non-Escape and Boot Policy (`Boot0CfgBitmaps`, `Boot0CfgScan`, `Boot0CfgStepCases`, `Boot0CfgNonEscape`, `Boot0CfgAndPolicyProof`):**
   Scans all `25,540` instructions across `[0x6000_0000, 0x6001_4004)` and proves that `PC_JUMP_TO_JR = 0x6000_6a68` (`c.jr t0`) is the only instruction that can leave `InBoot0Rom`, together with `.rodata` `SecurityConfiguration` / `ALTBOOT_TBL` certificates and `rust_entry` policy gates (`compare_refkeys`, mutual distrust, self-check, dev-mode / OWC 85, `alt_boot1` selection, boot loop, policy dichotomy).
5. **`validate_image`, `erase_secrets`, and `rust_entry` (`Boot0ValidateGates`, `Boot0ValidateSound`, `Boot0EraseSecretsProof`, `Boot0RustEntryPolicyProof`):**
   Verifies header magic/version/function-code checks, the 138-step 5× flushed dual-OWC revocation check, FIDO2 `aad_len ≤ 60` check, jump-table safety, anti-rollback check, `Ok` sret packaging, `erase_secrets` (`CoreUserBoot0Init`, `RrcSecModeInit`, 8 ordered 32-bit `AORAM` zero-writes, and OWC 85 `< 15` gate), and `rust_entry`'s developer-key wipe requirement and `jump_to` / rejection outcomes.
6. **SHA-512 KAT, `COMBOHASH` Drivers, Ed25519 / Ed25519ph Machine Code, and `boot1` ABI (`Boot0CryptoKat`, `Boot0WordTree4`, `Boot0Ed25519*`, `Boot0CryptoSymV2`):**
   Proves FIPS 180-4 SHA-256/SHA-512 `.rodata` constants, the embedded SHA-512 KAT, `COMBOHASH` MMIO block-compression and `Sha512::finalize` drivers, primality of `p25519 = 2^255 - 19`, Twisted-Edwards group law and Straus/RFC 8032 algebra, and continuous entry-to-`ra` RV32IMAC machine-code proofs of `curve25519-dalek` / `ed25519-dalek` routines (`FieldElement2625::{reduce,neg,sub_assign,square,mul,to_bytes,pow2k,pow22501}`, `ct_assign`, `ct_eq`, `subtle::black_box`, `memset`, `memcpy`, `memcmp`, `EdwardsPoint` / `ProjectivePoint` / `CompletedPoint` group operations and `is_small_order`, `CompressedEdwardsY::decompress`, `Scalar29::{to_bytes,sub_l,montgomery_mul}`, `Scalar::non_adjacent_form(5)`, `NafLookupTable5::from`, `InternalSignature::try_from`, `VerifyingKey::{verify_raw,verify_prehashed,verify_strict}`), closing `SigCheckRunContract` for `rfc8032Ed25519phOracle` and composing with `rust_entry`. Also checks `v0.10.0` `bao1x-boot1.img` handoff header/trampoline ABI and `jump_to`.

---

## Assumptions, Scope, and Limitations

The proofs establish properties of the `v0.10.0` binary under the following explicit boundaries and hypotheses:

1. **ISA-to-RTL and Silicon Refinement Boundary:**
   - All functional and cryptographic proofs in `Boot0/` execute on `Kraken.RISCV.MmioByteSteps .rv32imacM` over `bao1xBoot0Bytes`.
   - In [`../KrakenRefines/MMode/CoreMModeRefines.lean`](../KrakenRefines/MMode/CoreMModeRefines.lean), live multi-cycle `CoreBusStep` refinement (`bao1xCore_mmode_trace_refines_kraken`) covers RV32IM M2 cycles with live register-file, RAM, and CSR coupling and quiet external IRQs. `Zicsr`, synchronous M-mode traps (`csrsAgree32ExceptMtval`, noting that VexRiscv RTL latches `exe.inst`/`dec.inst` into `excBadAddr` where Kraken specifies `mtval`), `MRET` (requiring `MPP = 3` and even `mepc[0] = 0`; `MPP ≠ 3` is out of model and returns `none`), 16-bit RVC, and 32-bit M0/M1 MMIO `LW`/`SW` are proved as standalone per-instruction unit bridges rather than composed through the multi-cycle EX-to-WB pipeline.
   - In [`../KrakenRefines/MMode/Bao1xBoot0SiliconRefines.lean`](../KrakenRefines/MMode/Bao1xBoot0SiliconRefines.lean), whole-chip silicon theorems transport coupled runs (`Boot0QuartzTraceCoupled`, assuming cycle-by-cycle `Boot0ChipKrakenRel` and lane-aligned `ValidRiscvM0Writes`) across any `Baochip1xSiliconCorrectness` certificate. Concrete active-clock hardware witnesses are proved for POR reset (`1` cycle) and a pre-loaded 2-cycle (`k = 2, n = 2`) trampoline drain (`boot0_trampoline_k2_n2_coupled`, starting from `CoreBareMModeInv` with WB/MEM pre-loaded — not an active-clock POR-to-trampoline ICache refill prefix), alongside a standalone synthetic bus-model pin-replay witness (`SocStepView`). There is no multi-million-cycle active-clock RTL/netlist trace from POR through `jump_to`.
2. **Continuous Function Proofs vs. Structured Orchestrator Trace Records:**
   - Cryptographic routines (`decompress`, `verify_raw`, `verify_prehashed`, `verify_strict`, `InternalSignature::try_from`, `Scalar29::montgomery_mul`, `FieldElement2625::mul`/`square`/`pow22501`, `is_small_order`, width-5 NAF, `NafLookupTable5::from`, `COMBOHASH` drivers) are proved continuously instruction-by-instruction from entry to `ra` with explicit separation-logic memory framing.
   - Top-level orchestrators (`EarlyInitGlueRun`, `ValidateImageRun`, `EraseSecretsRun`, `RustEntryBootRun`, `RustEntryRejectRun`) prove each hardware-init block or security-critical gate directly on `Boot0Steps` and chain those blocks along a single `Boot0Steps` trace via record-supplied inter-gate reachability legs (such as formatting/logging glue between gates), rather than symbolically executing every helper instruction across the whole bootloader.
   - In `Boot0EraseSecretsProof`, `SecretsWipedStrongSpec` dynamically proves `CoreUserBoot0Init`, `RrcSecModeInit`, all 8 ordered 32-bit `AORAM` zero-writes (`47` steps), and the OWC 85 `< 15` branch gate (`3` steps); the `KEY_SLOTS` `0x03` mask, `ERASE_PROOF` table, and OWC 85 advance call sites are checked statically via `.rodata` and instruction-decoding certificates.
3. **External M0 Peripherals and the `COMBOHASH` Hardware Accelerator:**
   - External M0 status polling loops assume explicit liveness predicates (`DuartReadyLiveness`, `Timer0PendingLiveness`, PLL lock at `SYSCTRL + 0x10`, and `CombohashDoneLiveness`).
   - The `COMBOHASH` accelerator is external to the verified in-netlist M1 subsystem and is modeled at the MMIO boundary: proofs verify that `bao1x-boot0.img` streams FIPS 180-4 padded blocks to `0x4002_0400` and reads digests back from `0x4002_0600` (`(+4, +0)` word pairs in `Sha512::finalize`, ascending `+0..+60` in `verify_raw`), while `CombohashPrehashedConsistent` / `CombohashStrictConsistent` assume the hardware engine computes FIPS 180-4 `sha512` on the streamed blocks.
4. **Remaining Non-Cryptographic Premises of End-to-End RFC 8032 Closure:**
   `bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump` and `bao1xBoot0_rustEntry_rfc8032_endToEnd` eliminate cryptographic oracle hypotheses and unproved callees, but explicitly require:
   - `CombohashDriver.CombohashDoneLiveness env` and hardware digest fidelity (`CombohashPrehashedConsistent` / `CombohashStrictConsistent` inside `ValidateImageRun`),
   - caller SRAM frame bounds (`InSramSpan spVal 1352`) and strict-arm message address non-wrap (`hdr.aadLen ≠ 0#32 → a1 + a2 < 2^32`), and
   - three event-count/`sp`-scoped `FirstReturnSteps` premises (`hFromFirstRet` guarded by `disc ≠ 0#32`, `hPhFirstRet` scoped by `pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32)`, and `hStFirstRet` scoped by `pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16)`), separating repeated visits across paranoid recheck, `self_check`, `boot_order` fallback, and the 4-key loop (`multiCall_countOpt2_separation`).
5. **Whole-Binary CFG Non-Escape (`Boot0CfgNonEscape`):**
   Assumes `Boot0IndirectDiscipline` on runtime `ra` and vtable targets (and `mstatus.MPP = 3` at `PC_UNIQUE_MRET = 0x6000_2368`), while statically certifying that all `65` entries across the `4` `.rodata` jump tables and all `15` `.rodata` vtable code pointers land in `inBoot0EntryPc`.
6. **Non-Vacuity Witness Scope:**
   `bao1xBoot0_endToEnd_nonvacuity_witness` concretely inhabits the memory layout, all 4 liveness predicates, `0x6000_0000 → PC_START / PC_RUST_ENTRY → CoreUser`, `jump_to → JumpedToBoot1`, `die_no_std → TrappedInBoot0`, `Boot0PolicyExecution.trapped` (0-step constructor on `boot0ConcreteTrapState`), `Sha512HasherHolds`, 192-byte `MemHasVerifyingKey` for all 4 root keys, a real strict RFC 8032 Ed25519ph signature, `COMBOHASH` drivers, and `OuterWrapperContracts`. It does not existentially instantiate multi-function `EarlyInitGlueRun`, `ValidateImageRun`, `RustEntryBootRun`, or `Boot0PolicyExecution.booted` traces; its `SigCheckRunContract` witness uses `acceptAllSigOracle`.
7. **`CompressedEdwardsY::decompress` Behavior on Non-Canonical Inputs:**
   `Boot0Ed25519DecompressProof` models `curve25519-dalek`'s exact behavior via `dalekDecompressSpec`: `yRaw ≥ p25519` is reduced modulo `p25519` rather than rejected, and negative zero `(x = 0, sign = 1)` is accepted. This matches RFC 8032 `edPointDecode` on canonical inputs, which holds for all 4 burned-in root keys (`bao1xBoot0_pubkeys_valid_ed25519`) and for `verify_prehashed` / `verify_strict` because `memcmp` compares `R'.compress()` byte-for-byte against `sig[0..32]` (`edPointDecode_edPointEncode`).
8. **Out of Scope / Not Proved:**
   - Post-quantum / SLH-DSA signature verification (not linked into `v0.10.0` `bao1x-boot0.img`).
   - Relational constant-time / side-channel non-interference for `boot0`'s Ed25519 machine code (proofs establish functional and fixed-step-count / branchless execution, not timing/cache non-interference).
   - Physical fault injection or glitch resistance beyond verifying the presence and functional behavior of the binary's software checks (redundant OWC reads, key complement check, `die_no_std` sleds).
   - Execution of `bao1x-boot1.img`, loader, or kernel after `jump_to`.

---

## Binary Note: `mtvec` 4-Byte Alignment Masking

Under RISC-V direct-mode trap dispatch (`mtvec &&& ~~~3#32`), neither `abort` (`0x6000_045a`) nor `_start_trap_aligned` (`0x6000_22ce`) in `v0.10.0` `bao1x-boot0.img` is 4-byte aligned (both are `2 mod 4` due to RVC):
- `_start_trap_aligned` (`0x6000_22ce`) masks to `0x6000_22cc` (`c.j -104 → 0x6000_2264`), landing inside the 4× `c.nop` sled (`0x6000_2264..0x6000_226a`) immediately before the trap handler body (`0x6000_226c`), consistent with the upstream `boot0_irq.rs` nop-sled workaround.
- `abort` (`0x6000_045a`) masks to `0x6000_0458` (halfword `0x0000`, illegal instruction), so any synchronous exception while `mtvec = PC_ABORT` enters a 1-step infinite self-trap loop at `0x6000_0458` (contained in `InBoot0Rom`, bypassing the `'u'` DUART loop at `0x6000_045a`).

---

## Module Inventory

### `Boot0/` (`89` Modules)

| Layer | Modules | Role |
| :--- | :--- | :--- |
| **Image Data, SHA-512 Certs & Core Specs (`12`)** | [`Boot0ImageDataTypes.lean`](Boot0ImageDataTypes.lean), [`Boot0ImageDataLo.lean`](Boot0ImageDataLo.lean), [`Boot0ImageDataHi.lean`](Boot0ImageDataHi.lean), [`Boot0ImageData.lean`](Boot0ImageData.lean) | Embedded `93,296`-byte `bao1x-boot0.img` radix tree (`bao1xBoot0Bytes_size`, `bao1xBoot0Bytes_get`). |
| | [`Boot0RomGmp.lean`](Boot0RomGmp.lean) | Pure-`Nat` radix-tree chunk readers and `boot0U16At` / `boot0U32At` bridges. |
| | [`Boot0Sha512Kit.lean`](Boot0Sha512Kit.lean), [`Boot0Sha512PartCert.lean`](Boot0Sha512PartCert.lean), [`Boot0Sha512CodeCert.lean`](Boot0Sha512CodeCert.lean) | Pure-`Nat` FIPS 180-4 SHA-512 kernel proved equivalent to `Sha512.Spec.sha512`, plus kernel-checked proofs of the `v0.10.0` `boot0 partition` (`128 KiB`) and `boot0 code only` (`92,528` B) SHA-512 digests. |
| | [`Boot0Header.lean`](Boot0Header.lean), [`Boot0Specs.lean`](Boot0Specs.lean), [`Boot0VerifierCore.lean`](Boot0VerifierCore.lean), [`Boot0ProofKit.lean`](Boot0ProofKit.lean) | Address map, `SignatureInFlash`/`StaticsInRom`/pubkey/`.rodata` certs, `Boot0Step`/`Boot0Steps`, 3-aperture `Bao1xMmioMemLayout`, `EarlyInitComplete`, `SigCheckOracle`, `ImageAcceptedUnderKey`, `SecretsWipedSpec`, `TrappedInBoot0`, `JumpedToBoot1`, symbolic executor, and shared memory/step combinators. |
| **Hardware & Silicon Bridge (`3`)** | [`Boot0HwDecodeBridge.lean`](Boot0HwDecodeBridge.lean), [`Boot0AuditCaveatsProof.lean`](Boot0AuditCaveatsProof.lean), [`Boot0SiliconBridge.lean`](Boot0SiliconBridge.lean) | 3-aperture AXI4 routing and `Kraken ↔ VexRiscv` decoder agreement, `AuditCaveats` discharge (0 AES, 0 `SFENCE.VMA`/`satp`/S-mode CSRs, 0 `LR.W`/`SC.W`, 6 AMOs pinned to M2 SRAM), POR reset to `0x6000_0000`, in-netlist M1 peripherals, and 5-channel M0 `p_axi_*` read/write handshakes. |
| **Early Hardware Init & Traps (`6`)** | [`Boot0EarlyInitKit.lean`](Boot0EarlyInitKit.lean), [`Boot0EntryAndTrapsProof.lean`](Boot0EntryAndTrapsProof.lean), [`Boot0ClockInitProof.lean`](Boot0ClockInitProof.lean), [`Boot0CoreUserProof.lean`](Boot0CoreUserProof.lean), [`Boot0HashAndKatProof.lean`](Boot0HashAndKatProof.lean), [`Boot0EarlyInitProof.lean`](Boot0EarlyInitProof.lean) | Entry trampolines, `abort` / `_resume_context` / `20` `die_no_std` trap closures, RRC security mode, `Coreuser::set`, 350/348 MHz clock/PLL init, SRAM trim, IRQ/sensor/mesh init, `Timer0`, `init_hash` (13-table `SCERAM` load + `COMBOHASH` init), SHA-512 KAT gate, and `bao1xBoot0_earlyInit_complete`. |
| **Whole-Binary CFG & Policy (`5`)** | [`Boot0CfgBitmaps.lean`](Boot0CfgBitmaps.lean), [`Boot0CfgScan.lean`](Boot0CfgScan.lean), [`Boot0CfgStepCases.lean`](Boot0CfgStepCases.lean), [`Boot0CfgNonEscape.lean`](Boot0CfgNonEscape.lean), [`Boot0CfgAndPolicyProof.lean`](Boot0CfgAndPolicyProof.lean) | Reachable code/entry/vtable bitmaps over `[0x6000_0000, 0x6001_4004)`, bank-by-bank scanner (`25,540` instructions), RV32IMAC opcode case classification, whole-binary non-escape (`PC_JUMP_TO_JR = 0x6000_6a68` sole exit), and `rust_entry` policy gates / policy dichotomy. |
| **`validate_image`, `erase_secrets`, `rust_entry` (`4`)** | [`Boot0ValidateGates.lean`](Boot0ValidateGates.lean), [`Boot0ValidateSound.lean`](Boot0ValidateSound.lean), [`Boot0EraseSecretsProof.lean`](Boot0EraseSecretsProof.lean), [`Boot0RustEntryPolicyProof.lean`](Boot0RustEntryPolicyProof.lean) | `validate_image` Gates 1–7 (including 138-step dual-OWC revocation, `aad_len ≤ 60`, jump-table safety, ARB, sret packaging), `SigCheckRunContract`, `erase_secrets` (`SecretsWipedStrongSpec` + OWC 85 gate), and `rust_entry` boot handoff / developer-key wipe / rejection trap. |
| **Crypto KAT, `boot1` ABI, Ed25519 Spec & SymExec (`5`)** | [`Boot0CryptoKat.lean`](Boot0CryptoKat.lean), [`Boot0WordTree4.lean`](Boot0WordTree4.lean), [`Boot0Ed25519Spec.lean`](Boot0Ed25519Spec.lean), [`Boot0CryptoSymV2.lean`](Boot0CryptoSymV2.lean), [`Boot0CryptoEd25519.lean`](Boot0CryptoEd25519.lean) | FIPS 180-4 SHA-256/SHA-512 constants and KAT, 13 `COMBOHASH` tables + MMIO driver, `jump_to` and `bao1x-boot1.img` handoff ABI, unified `Tree4` / `WordTree4` 4-way radix tree, RFC 8032 Ed25519/Ed25519ph oracle specs, 4 burned-in pubkeys, symbolic execution kit (`CryptoSymV2` + `cryptoSymRunV2`), and Ed25519 re-export module. |
| **Ed25519 Field, Curve, NAF & Decompression (`21`)** | [`Boot0Ed25519CodeProof.lean`](Boot0Ed25519CodeProof.lean), [`Boot0Ed25519GatesProof.lean`](Boot0Ed25519GatesProof.lean), [`Boot0Ed25519SqProof.lean`](Boot0Ed25519SqProof.lean), [`Boot0Ed25519MulPhase1.lean`](Boot0Ed25519MulPhase1.lean), [`Boot0Ed25519MulProof.lean`](Boot0Ed25519MulProof.lean) | `subtle::black_box`, `ct_assign`, `Scalar29::to_bytes`, `memcmp`, `FieldElement2625::{reduce,neg,sub,square,mul}` (`1,255`-step `mul`), and Ed25519 gate/call-graph lemmas. |
| | [`Boot0Ed25519Tier1MemProof.lean`](Boot0Ed25519Tier1MemProof.lean), [`Boot0Ed25519Tier1BytesProof.lean`](Boot0Ed25519Tier1BytesProof.lean), [`Boot0Ed25519Tier1PointsProof.lean`](Boot0Ed25519Tier1PointsProof.lean), [`Boot0Ed25519Tier1Proof.lean`](Boot0Ed25519Tier1Proof.lean) | `memset`, `memcpy`, `FieldElement2625::to_bytes`, `ct_eq`, `CompletedPoint::{as_projective,as_extended}`, `pow2k`, and `pow22501`. |
| | [`Boot0Ed25519CurveBase.lean`](Boot0Ed25519CurveBase.lean), [`Boot0Ed25519CurveOps.lean`](Boot0Ed25519CurveOps.lean), [`Boot0Ed25519CurveProof.lean`](Boot0Ed25519CurveProof.lean), [`Boot0Ed25519CurveClosed.lean`](Boot0Ed25519CurveClosed.lean) | `fe2625_reduce63`, full return-to-`ra` `neg`/`sub_assign`, `as_projective_niels`, `ProjectivePoint::double`, `is_small_order`, and `EdwardsPoint` add/sub `ProjectiveNielsPoint`. |
| | [`Boot0Ed25519NafBase.lean`](Boot0Ed25519NafBase.lean), [`Boot0Ed25519NafProof.lean`](Boot0Ed25519NafProof.lean), [`Boot0Ed25519FieldPrime.lean`](Boot0Ed25519FieldPrime.lean), [`Boot0Ed25519VerifyMath.lean`](Boot0Ed25519VerifyMath.lean) | Width-5 NAF (`Scalar::non_adjacent_form(5)`), `NafLookupTable5::from`, kernel primality of `p25519 = 2^255 - 19`, Twisted-Edwards group law, and RFC 8032 Straus verification algebra. |
| | [`Boot0Ed25519DecompressMath.lean`](Boot0Ed25519DecompressMath.lean), [`Boot0Ed25519DecompressHelpers.lean`](Boot0Ed25519DecompressHelpers.lean), [`Boot0Ed25519DecompressBase.lean`](Boot0Ed25519DecompressBase.lean), [`Boot0Ed25519DecompressProof.lean`](Boot0Ed25519DecompressProof.lean) | Full `391`-instruction (`36`-callee) proof of `CompressedEdwardsY::decompress` / `VerifyingKey::from_bytes` (`0x6001_1232..0x6001_16ec`). |
| **Ed25519 Straus, Scalar29, `try_from`, `COMBOHASH`, `verify_raw` & Closure (`32`)** | [`Boot0Ed25519StrausBase.lean`](Boot0Ed25519StrausBase.lean), [`Boot0Ed25519StrausProof.lean`](Boot0Ed25519StrausProof.lean) | 256-iteration width-5 NAF Straus loop, `ProjectivePoint::as_extended`, `EdwardsPoint::compress`, and epilogue. |
| | [`Boot0Ed25519ScalarSubL.lean`](Boot0Ed25519ScalarSubL.lean), [`Boot0Ed25519ScalarPhase1.lean`](Boot0Ed25519ScalarPhase1.lean), [`Boot0Ed25519ScalarPhase2A.lean`](Boot0Ed25519ScalarPhase2A.lean), [`Boot0Ed25519ScalarPhase2B.lean`](Boot0Ed25519ScalarPhase2B.lean), [`Boot0Ed25519ScalarProof.lean`](Boot0Ed25519ScalarProof.lean) | `Scalar29::sub_l` and `Scalar29::montgomery_mul` mod `edL`. |
| | [`Boot0Ed25519SigTryFromPhase1.lean`](Boot0Ed25519SigTryFromPhase1.lean), [`Boot0Ed25519SigTryFromPhase2A.lean`](Boot0Ed25519SigTryFromPhase2A.lean), [`Boot0Ed25519SigTryFromPhase2B.lean`](Boot0Ed25519SigTryFromPhase2B.lean), [`Boot0Ed25519SigTryFromPhase2C.lean`](Boot0Ed25519SigTryFromPhase2C.lean), [`Boot0Ed25519SigTryFromProof.lean`](Boot0Ed25519SigTryFromProof.lean) | Canonical `< edL` scalar rejection and full `InternalSignature::try_from`. |
| | [`Boot0Ed25519CombohashBase.lean`](Boot0Ed25519CombohashBase.lean), [`Boot0Ed25519CombohashDrivers.lean`](Boot0Ed25519CombohashDrivers.lean), [`Boot0Ed25519CombohashProof.lean`](Boot0Ed25519CombohashProof.lean) | Hardware `COMBOHASH` MMIO SHA-256 block compression, SHA-512 multi-block compression, and `Sha512::finalize` padding/digest readback proofs. |
| | [`Boot0Ed25519OuterBase.lean`](Boot0Ed25519OuterBase.lean), [`Boot0Ed25519VerifyPrehashedProof.lean`](Boot0Ed25519VerifyPrehashedProof.lean), [`Boot0Ed25519VerifyStrictBase.lean`](Boot0Ed25519VerifyStrictBase.lean), [`Boot0Ed25519OuterWrappers.lean`](Boot0Ed25519OuterWrappers.lean), [`Boot0Ed25519Rfc8032Bridge.lean`](Boot0Ed25519Rfc8032Bridge.lean) | `VerifyingKey::verify_prehashed` (`0x6000_6c72`, 47 instructions), `VerifyingKey::verify_strict` (`0x6001_3816`, 60 instructions), `multiCall_countOpt2_separation`, and `SigCheckRunContract` bridge. |
| | [`Boot0Ed25519VerifyRawPrepMath.lean`](Boot0Ed25519VerifyRawPrepMath.lean), [`Boot0Ed25519VerifyRawPrepMemBase.lean`](Boot0Ed25519VerifyRawPrepMemBase.lean), [`Boot0Ed25519VerifyRawPrepMemcpyBase.lean`](Boot0Ed25519VerifyRawPrepMemcpyBase.lean), [`Boot0Ed25519VerifyRawPrepMemcpy.lean`](Boot0Ed25519VerifyRawPrepMemcpy.lean), [`Boot0Ed25519VerifyRawPrepScalar.lean`](Boot0Ed25519VerifyRawPrepScalar.lean), [`Boot0Ed25519VerifyRawPrepNaf.lean`](Boot0Ed25519VerifyRawPrepNaf.lean), [`Boot0Ed25519VerifyRawPrepSegA1.lean`](Boot0Ed25519VerifyRawPrepSegA1.lean), [`Boot0Ed25519VerifyRawPrepSegA2.lean`](Boot0Ed25519VerifyRawPrepSegA2.lean), [`Boot0Ed25519VerifyRawPrepSegA3a.lean`](Boot0Ed25519VerifyRawPrepSegA3a.lean), [`Boot0Ed25519VerifyRawPrepSegA3.lean`](Boot0Ed25519VerifyRawPrepSegA3.lean), [`Boot0Ed25519VerifyRawPrep.lean`](Boot0Ed25519VerifyRawPrep.lean) | Top `576` RV32IMAC instructions of `VerifyingKey::verify_raw` (`0x6001_2cfe..0x6001_3490`) and general pure-M2 / unaligned `memcpy`: domain prefix + `R \|\| pk \|\| msg` `COMBOHASH` streaming/padding/readout, 512-bit `Scalar::from_bytes_mod_order_wide`, width-5 NAF, and `NafLookupTable5` setup. |
| | [`Boot0Ed25519Finale.lean`](Boot0Ed25519Finale.lean) | Full `837`-instruction `verify_raw` proof, concrete `VerifyRawContract` / `OuterWrapperContracts`, and end-to-end RFC 8032 `SigCheckRunContract` and `rust_entry` closure. |
| **Public Entrypoint (`1`)** | [`Bao1xBoot0EndToEnd.lean`](Bao1xBoot0EndToEnd.lean) | Exports `bao1xBoot0_v0100_verified_endToEnd` and the four component headline theorems with `#guard_msgs in #print axioms` guards. |

### Companion `../KrakenRefines/MMode/` (`7` Modules)

| Module | Role |
| :--- | :--- |
| [`CoreCsrBridge.lean`](../KrakenRefines/MMode/CoreCsrBridge.lean) | WARL-masked 9-CSR coupling (`csrsAgree32`), `NoActiveIrq`, and parametric unit-level `Zicsr` / trap / `MRET` bridges. |
| [`CoreBoot0OpsBridge.lean`](../KrakenRefines/MMode/CoreBoot0OpsBridge.lean) | Unit-level bridges for 16-bit RVC, 32-bit `JALR`, `cflush.d.l1` / `fence.i` cache-flush coherence, M2 `AMO_W`, and M3 RV32IM M2 delegation. |
| [`Boot0QuartzInit.lean`](../KrakenRefines/MMode/Boot0QuartzInit.lean) | Hardware register predicates (`Boot0QuartzInitState`, `Boot0SiliconInitState`), 5-channel M0 pin projection, and `ExtSocPeriphs` state machine. |
| [`MmioFabricBridge.lean`](../KrakenRefines/MMode/MmioFabricBridge.lean) | Cycle-accurate unit-level M0 (`adapter0`) and M1 (`adapter1` + `CsrBridge` + `CsrSubsys` banks 2/9/28) fabric round-trip theorems. |
| [`SocStepView.lean`](../KrakenRefines/MMode/SocStepView.lean) | Single-peel `qCramAxiSoc` view (`5,803` FF), `Boot0Header`/`Boot0Specs` alignment with `Boot0QuartzInit`, `M0LogRefines` (8/16/32-bit M0 reads), and standalone bus-model pin-replay non-vacuity. |
| [`CoreMModeRefines.lean`](../KrakenRefines/MMode/CoreMModeRefines.lean) | `MModeStepView`, standalone per-instruction `MmioByteStep .rv32imacM` unit bridges, live multi-cycle `CoreBusStep` RV32IM M2 trace refinement, and 2-cycle non-vacuity witness. |
| [`Bao1xBoot0SiliconRefines.lean`](../KrakenRefines/MMode/Bao1xBoot0SiliconRefines.lean) | Whole-chip `Boot0ChipKrakenRel` / `Boot0QuartzTraceCoupled` composition, silicon certificate transport (`baochip1xSilicon_boot0_{earlyInit,security_and_crypto}_of_cert`), active-clock POR + 2-cycle trampoline drain (`boot0_trampoline_k2_n2_coupled`), and non-vacuity. |

---

## Related Documentation

- [`../../README.md`](../../README.md): Baochip-1x top-level verification index.
- [`../KrakenRefines/README.md`](../KrakenRefines/README.md): Bao1x `Kraken.RISCV` refinement and end-to-end compiled RV32IM silicon execution.
- [`../../Netlist/README.md`](../../Netlist/README.md): Silicon netlist TCB and `Baochip1xSiliconCorrectness` certificate construction.
- [`../AuditCaveats.lean`](../AuditCaveats.lean): Four explicit Baochip-1x silicon caveats (`NoAesMemStall`, `NoIoAtomics`, `TlbSingleHitDiscipline`, `SiliconCsrSemantics`).
- [`../../BAOCHIP_VERIFICATION_ARCHITECTURE.md`](../../BAOCHIP_VERIFICATION_ARCHITECTURE.md): Whole-chip Baochip-1x Quartz RTL and gate-level verification architecture.
- [`Kraken/RISCV/Test/README.md`](../../../../../../../Kraken/RISCV/Test/README.md): Differential tests for Kraken's RISC-V semantics.
