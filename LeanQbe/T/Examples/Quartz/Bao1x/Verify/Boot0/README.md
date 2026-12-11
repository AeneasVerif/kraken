# Baochip-1x `boot0` Formal Verification (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0`)

Machine-checked Lean 4 verification directly over the exact **official `v0.10.0` `bao1x-boot0.img`
binary** under unified M-mode `Kraken.RISCV.MmioByteSteps` (`RV32IMAC` + `Zicsr` + `Zifencei` +
Bao1x `cflush.d.l1`), bridged to the certified **11,548-FF Baochip-1x Quartz/Silicon netlist**.

All verified modules enforce `module`, `set_option autoImplicit false`, strictly `<= std3`
(`[propext, Classical.choice, Quot.sound]`), zero `sorry`, zero `native_decide`, zero `bv_decide`,
and zero custom axioms.

---

## Attested Binary Artifacts

| Artifact | Size | Load Address | Commit / Tag | SHA-256 |
| :--- | ---: | :--- | :--- | :--- |
| `bao1x-boot0.img` | `93,296` B (`0x16c70`) | `0x6000_0000` (`BOOT0_START`) | `v0.10.0` (`5397e1b4`) | `c16498abcbbdd4d5eadc9cfb9bc2db4087b54bdc98bb3d10a29bd1b30f6ab97f` |
| `bao1x-boot1.img` (handoff ABI) | `195,584` B (`0x2fc00`) | `0x6002_0000` (`BOOT1_START`) | `v0.10.0` (`5397e1b4`) | `b847c946c43eda01910384b08d1b8c562a0c4cd40416191195096da0b57dd703` |

Burned-in Ed25519 root public keys (`0x6000_00bc`, `4 × 36` B):
- Slot `0` (`"bao1"`), Slot `1` (`"bao2"`), Slot `2` (`"beta"`), Slot `3` (`"dev "`,
  `DEVELOPER_KEY_SLOT` — unique slot carrying tag `0x2076_6564`).
- All 4 keys are proved valid, non-small-order Curve25519 points (`Boot0Ed25519Spec`).

---

## Module Inventory (`33` Core Modules + Public Entrypoint)

| Layer | Module | Role & Headline Theorems |
| :--- | :--- | :--- |
| **Data & Spec** | `Boot0ImageData{Types,Lo,Hi,}.lean` | Exact `93,296`-byte `bao1x-boot0.img` sharded radix tree (`bao1xBoot0Bytes_size`, `bao1xBoot0Bytes_get`) |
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
| | `Boot0CryptoSym.lean` | Flat-register symbolic execution engine for constant-time field/scalar routines |
| | `Boot0Ed25519CodeProof.lean` | `curve25519-dalek` machine-code proofs (`bao1xBoot0_subtle_black_box_correct`, `bao1xBoot0_fe2625_ct_assign_correct`, `bao1xBoot0_scalar29_to_bytes_correct`, `bao1xBoot0_memcmp_correct`, `bao1xBoot0_fe2625_reduce_mod_p25519`) |
| | `Boot0Ed25519GatesProof.lean` | Composed Ed25519 field & signature verification gates (`bao1xBoot0_fe2625_neg_mod_p25519`, `bao1xBoot0_fe2625_sub_mod_p25519`, `bao1xBoot0_scalar_highbit_check_exact`, `bao1xBoot0_verify_prehashed_gates`, `bao1xBoot0_verify_strict_gates`, `bao1xBoot0_verify_raw_domain_and_combohash`, `bao1xBoot0_is_small_order_calls_exact`) |
| | `Boot0CryptoEd25519.lean` | Clean umbrella re-exporting all 4 Ed25519 modules (`Spec`, `CryptoSym`, `CodeProof`, `GatesProof`) |
| **Public Auditor Entrypoint** | `Bao1xBoot0EndToEnd.lean` | Top-level composed theorems: `bao1xBoot0_silicon_reset_caveats_and_earlyInit`, `bao1xBoot0_noncrypto_boot_security_endToEnd`, `bao1xBoot0_crypto_kat_ed25519_and_boot1_abi`, `bao1xBoot0_endToEnd_nonvacuity_witness` |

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
   driver, burned-in Curve25519 point validity, `curve25519-dalek` constant-time field/scalar
   primitives, and `verify_prehashed` / `verify_strict` / `is_small_order` machine-code gates.
   Full end-to-end machine-code discharge of the outer Ed25519 scalar-multiplication loop remains
   the Phase-2B follow-on (no axioms assumed).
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
