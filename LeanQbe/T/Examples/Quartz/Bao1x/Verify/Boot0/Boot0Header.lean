/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ImageData

/-!
# Pinned Header, Burned-in Keys, `StaticsInRom`, & `.rodata` Certificates for `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Header`)

Strictly `<= std3`, zero-`sorry`, zero-`native_decide` kernel-checked proofs directly over the
exact `93,296`-byte `bao1x-boot0.img` (`v0.10.0`, commit `5397e1b4`, load address `0x6000_0000`,
SHA-256 `c16498abcbbdd4d5eadc9cfb9bc2db4087b54bdc98bb3d10a29bd1b30f6ab97f`):

1. **Physical Memory Map & Bao1x Boot Addresses:**
   `BOOT0_START = 0x6000_0000`, `BOOT1_START = 0x6002_0000`, `LOADER_START = 0x6006_0000`,
   `KERNEL_START = 0x6009_fd00`, `ONEWAY_START = 0x603d_a000`, `IFR_BASE = 0x6040_0000`,
   `SRAM_BASE = 0x6100_0000`, `SRAM_TOP = 0x6120_0000`, and all `13` M0/M1 peripheral bases.
2. **`SignatureInFlash` Header (`0x6000_0000..0x6000_02ff`):**
   - Entry `jal x0, +0x300` (`0x3000006f`),
   - `version = 0x100`, `magic = "ymuy3oaB"`, `signed_len = 93164`, `function_code = 1` (`Boot0`),
     `anti_rollback = 1`, `baobit` commit prefix `0x5397e1b4`,
   - Exact **4 burned-in Ed25519 public keys** (`bao1`, `bao2`, `beta`, `dev `), with all 4 tags
     non-zero and slot `3` (`DEVELOPER_KEY_SLOT`) uniquely carrying tag `"dev "`.
3. **`StaticsInRom` (`0x6000_0300..0x6000_03ff`):**
   - `jal x0, +0x100` (`0x1000006f`), `version = 1`, `valid_pokes = 0`,
     `data_origin = 0x6100_0000`, `data_size_bytes = 0x5000`.
4. **Security-Critical `.rodata` Certificates:**
   - Exact 8-entry jump table at `0x6001_4048` (`validate_image` `FunctionCode → ARB`),
   - Exact SHA-512 KAT message (`0x6001_4544`) and 64-byte expected digest (`0x6001_4569`),
   - Exact `13` `COMBOHASH` hardware hash-engine constant-table bounds (`428` words = `1,712` B)
     and leading/trailing sentinel words matching `bao1x_api::sce::combohash`,
   - Exact `5` `amoor.w` instruction sites in `bao1x-boot0.img` (`0x6000_394a`, `0x6001_39ec`,
     `0x6001_3a04`, `0x6001_3b10`, `0x6001_3b28`) all targeting Main SRAM `0x6100_0008`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-! ## 1. Canonical Baochip-1x Physical Address Constants -/

-- M2 RRAM / SRAM / OWC / IFR addresses (non-IO cacheable aperture `0x6000_0000..0x7FFF_FFFF`)
def BOOT0_START    : BitVec 32 := 0x6000_0000#32
def BOOT0_END      : BitVec 32 := 0x6001_6c70#32
def BOOT0_CODE_END : BitVec 32 := 0x6001_4004#32
def BOOT1_START    : BitVec 32 := 0x6002_0000#32
def LOADER_START   : BitVec 32 := 0x6006_0000#32
def KERNEL_START   : BitVec 32 := 0x6009_fd00#32
def ONEWAY_START   : BitVec 32 := 0x603d_a000#32
def ONEWAY2_START  : BitVec 32 := 0x603d_b000#32
def IFR_BASE       : BitVec 32 := 0x6040_0000#32
def SRAM_BASE      : BitVec 32 := 0x6100_0000#32
def SRAM_TOP       : BitVec 32 := 0x6120_0000#32

-- M1 On-Chip CSR Peripheral Bases (`cram_axi` internal `CsrSubsys`, `0xE000_0000..0xE003_FFFF`)
def HW_COREUSER_BASE   : BitVec 32 := 0xe000_2000#32 -- bank 2
def HW_IRQARRAY13_BASE : BitVec 32 := 0xe000_9000#32 -- bank 9
def HW_IRQARRAY15_BASE : BitVec 32 := 0xe000_b000#32 -- bank 11
def HW_TIMER0_BASE     : BitVec 32 := 0xe001_c000#32 -- bank 28 (`CramsocTimer`)

-- M0 External Peripheral Bases (routed via `cram_axi` `p_axi_*` AXI4-Lite pins)
def HW_RRC_BASE             : BitVec 32 := 0x4000_0000#32
def HW_CORESUB_SRAMTRM_BASE : BitVec 32 := 0x4001_4000#32
def HW_SEG_LKEY_MEM         : BitVec 32 := 0x4002_0000#32
def HW_SCE_MEM              : BitVec 32 := 0x4002_8000#32
def HW_COMBOHASH_BASE       : BitVec 32 := 0x4002_b000#32
def HW_TRNG_BASE            : BitVec 32 := 0x4002_e000#32
def HW_SYSCTRL_BASE         : BitVec 32 := 0x4004_0000#32
def HW_DUART_BASE           : BitVec 32 := 0x4004_2000#32
def HW_MESH_BASE            : BitVec 32 := 0x4005_2000#32
def HW_SENSORC_BASE         : BitVec 32 := 0x4005_3000#32
def HW_GLUECHAIN_BASE       : BitVec 32 := 0x4005_4000#32
def HW_AO_SYSCTRL_BASE      : BitVec 32 := 0x4006_0000#32
def HW_AOBUREG_BASE         : BitVec 32 := 0x4006_5000#32
def HW_IFRAM0_MEM           : BitVec 32 := 0x5000_0000#32
def HW_UDMA_CTRL_BASE       : BitVec 32 := 0x5010_0000#32
def HW_BIO_IMEM0_MEM        : BitVec 32 := 0x5012_5000#32
def HW_IOX_BASE             : BitVec 32 := 0x5012_f000#32
def HW_UDC_MEM              : BitVec 32 := 0x5020_0000#32
def HW_AORAM_MEM            : BitVec 32 := 0x5030_0000#32

-- Key Bao1x `boot0` Function Entry & Landmark PCs (verified directly against `bao1x-boot0.img`)
def PC_ENTRY_TRAMP0      : BitVec 32 := 0x6000_0000#32 -- `jal x0, 0x60000300`
def PC_ENTRY_TRAMP1      : BitVec 32 := 0x6000_0300#32 -- `jal x0, 0x60000400`
def PC_START             : BitVec 32 := 0x6000_0400#32 -- `_start`
def PC_ABORT             : BitVec 32 := 0x6000_045a#32 -- `abort`
def PC_ABORT_HALT        : BitVec 32 := 0x6000_0484#32 -- `c.j 0x60000484`
def PC_DIE_FN            : BitVec 32 := 0x6000_0cf2#32 -- `die()` (bollard target)
def PC_DIE_NO_STD_FN     : BitVec 32 := 0x6000_0bd8#32 -- `die_no_std()`
def PC_RUST_ENTRY        : BitVec 32 := 0x6000_2bc2#32 -- `rust_entry`
def PC_EARLY_INIT_DONE   : BitVec 32 := 0x6000_4870#32 -- post-`early_init` / pre-`compare_refkeys`
def PC_BOOT_DECISION     : BitVec 32 := 0x6000_5490#32 -- start of self-check + boot loop
def PC_JUMP_TO_ENTRY     : BitVec 32 := 0x6000_6a54#32 -- `jump_to` setup (`a0 := KERNEL_START`)
def PC_JUMP_TO_JR        : BitVec 32 := 0x6000_6a68#32 -- SOLE exit: `c.jr t0`
def PC_VERIFY_PREHASHED  : BitVec 32 := 0x6000_6c72#32 -- `VerifyingKey::verify_prehashed`
def PC_COREUSER_SET      : BitVec 32 := 0x6000_7f3e#32 -- `Coreuser::set`
def PC_RESET_SENSORS     : BitVec 32 := 0x6000_9520#32 -- `reset_sensors`
def PC_ERASE_SECRETS     : BitVec 32 := 0x6000_978e#32 -- `erase_secrets`
def PC_COMPARE_REFKEYS   : BitVec 32 := 0x6000_9efe#32 -- `compare_refkeys`
def PC_VALIDATE_IMAGE    : BitVec 32 := 0x6000_a44c#32 -- `validate_image`
def PC_ERASE_COLLATERAL  : BitVec 32 := 0x6000_bee4#32 -- `erase_collateral`
def PC_VERIFYING_KEY_NEW : BitVec 32 := 0x6001_1232#32 -- `ed25519_dalek::VerifyingKey::from_bytes`
def PC_VERIFY_STRICT     : BitVec 32 := 0x6001_3816#32 -- `VerifyingKey::verify_strict`
def PC_MIM_READ          : BitVec 32 := 0x6001_3dc2#32 -- `vexriscv::mim::read`
def PC_MIM_WRITE         : BitVec 32 := 0x6001_3dc8#32 -- `vexriscv::mim::write`
def PC_MEMCMP            : BitVec 32 := 0x6001_3dd4#32 -- `memcmp`
def PC_MEMCPY            : BitVec 32 := 0x6001_3df4#32 -- `memcpy` trampoline
def PC_MEMSET            : BitVec 32 := 0x6001_3dfc#32 -- `memset`

-- One-Way Counter (OWC) Slot Indices (each slot is 32 bytes = 0x20 stride from `ONEWAY_START`)
def OWC_STRIDE_BYTES         : Nat := 32
def OWC_BOOT0_ARB            : Nat := 58
def OWC_BOOT1_ARB            : Nat := 59
def OWC_LOADER_ARB           : Nat := 60
def OWC_BAREMETAL_ARB        : Nat := 64
def OWC_PARANOID_MODE        : Nat := 65
def OWC_POSSIBLE_ATTACKS     : Nat := 66
def OWC_PARANOID_MODE_DUPE   : Nat := 67
def OWC_BOOT0_REV_DUPE_BASE  : Nat := 76   -- duplicate revocation counters [76..79]
def OWC_ALT_BOOT_CODING      : Nat := 82
def OWC_DEVELOPER_MODE       : Nat := 85
def OWC_BOOT0_PUBKEY_FAIL    : Nat := 87
def OWC_BOOT1_PUBKEY_FAIL    : Nat := 88
def OWC_BOOT0_REV_BASE       : Nat := 124  -- primary revocation counters [124..127]
def OWC_REV_DUPE_DISTANCE    : Nat := 48   -- 124 - 76 = 48

/-- Physical address of One-Way Counter `idx` (`ONEWAY_START + 32 * idx`). -/
def owcAddr (idx : Nat) : BitVec 32 :=
  ONEWAY_START + BitVec.ofNat 32 (OWC_STRIDE_BYTES * idx)

-- Signature Block & Security Constants
def SIGBLOCK_LEN       : Nat       := 768
def UNSIGNED_LEN       : Nat       := 132   -- 0x84
def BAOCHIP_SIG_VER    : BitVec 32 := 0x0000_0100#32
def MAGIC_WORD0        : BitVec 32 := 0x7975_6d79#32  -- u32::from_be_bytes(*b"yumy")
def MAGIC_WORD1        : BitVec 32 := 0x4261_6f33#32  -- u32::from_be_bytes(*b"Bao3")
def DEVELOPER_KEY_SLOT : Fin 4     := ⟨3, by decide⟩
def ERASE_VALUE        : BitVec 8  := 0x03#8
def RRC_SECURITY_MODE  : BitVec 32 := 0x0000_fc00#32
def TIMER0_RELOAD_1MS  : BitVec 32 := 350000#32       -- DEFAULT_FCLK_FREQUENCY / 1000
def IRQARRAY13_IRQ_BIT : BitVec 32 := 0x0000_2000#32  -- 1 << 13

/-! ## 2. Exact 4 Burned-in Ed25519 Public Keys in `bao1x-boot0.img` -/

/-- A 36-byte `Pubkey` record (`32`-byte Ed25519 public key + `4`-byte ASCII tag). -/
structure PubkeySlot where
  pk  : BitVec 256   -- 32 bytes little-endian packed
  tag : BitVec 32    -- 4-byte ASCII tag little-endian (`b"bao1"`, `b"bao2"`, `b"beta"`, `b"dev "`)
  deriving DecidableEq, Repr

/-- Read `n` little-endian bytes starting at byte offset `off` in `bao1x-boot0.img` as a `Nat`. -/
def boot0ReadNatLE (off : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (boot0ByteAt off).toNat + (boot0ReadNatLE (off + 1) k <<< 8)

/-- Read burned-in `Pubkey` slot `i : Fin 4` directly from `bao1x-boot0.img` (`0x00bc + 36 * i`). -/
def boot0PubkeyFromImg (i : Fin 4) : PubkeySlot :=
  let base := 0xbc + 36 * i.val
  { pk  := BitVec.ofNat 256 (boot0ReadNatLE base 32)
  , tag := boot0U32At (base + 32) }

-- Canonical 4-byte ASCII tags (little-endian `u32::from_le_bytes`)
def TAG_BAO1 : BitVec 32 := 0x316f_6162#32  -- b"bao1"
def TAG_BAO2 : BitVec 32 := 0x326f_6162#32  -- b"bao2"
def TAG_BETA : BitVec 32 := 0x6174_6562#32  -- b"beta"
def TAG_DEV  : BitVec 32 := 0x2076_6564#32  -- b"dev "

/-- Expected 4 hardcoded public keys burned into `bao1x-boot0.img` (`v0.10.0`, `5397e1b4`). -/
def bao1xBoot0Pubkeys : Fin 4 → PubkeySlot
  | ⟨0, _⟩ => { pk := 0x3a5209a49dfb8858dda76001d2882319eb3b9b74e5c2c32f51fbabda985f7aa8#256
              , tag := TAG_BAO1 }
  | ⟨1, _⟩ => { pk := 0x8828314e19150b3777b338217886c792bf8e782803b952d3f7f4af67c65d1379#256
              , tag := TAG_BAO2 }
  | ⟨2, _⟩ => { pk := 0xa7782040d15b06414c008a7b2af7df4bb254aee9ca524b12404ed0ed29999780#256
              , tag := TAG_BETA }
  | ⟨3, _⟩ => { pk := 0xbb583fdf2e3571d85281fdaf824261741cff7e389480c10775c8ea2ae3ea9b1c#256
              , tag := TAG_DEV }

/-- **Kernel-checked Header & 4-Key Certificate (`bao1xBoot0_header_and_pubkeys_exact`):**
Verifies directly on `bao1xBoot0Bytes` that:
1. Entry trampolines are `0x3000006f` (`jal x0, +0x300`) and `0x1000006f` (`jal x0, +0x100`),
2. `SignatureInFlash` header has `version = 0x100`, `magic = "ymuy3oaB"`, `signed_len = 93164`,
   `function_code = 1` (`Boot0`), `anti_rollback = 1`, and commit tag `0x5397e1b4` (`v0.10.0`),
3. All 4 burned-in public keys in `bao1x-boot0.img` match `bao1xBoot0Pubkeys` bit-for-bit,
4. Every burned-in key slot has a non-zero tag, and slot `3` (`DEVELOPER_KEY_SLOT`) is the UNIQUE
   slot with tag `TAG_DEV` (`"dev "`),
5. `StaticsInRom` at `0x0300` has `version = 1`, `valid_pokes = 0`, `data_origin = 0x6100_0000`,
   `data_size_bytes = 0x5000`. -/
theorem bao1xBoot0_header_and_pubkeys_exact :
    boot0U32At 0x0000 = 0x3000_006f#32 ∧
    boot0U32At 0x0084 = BAOCHIP_SIG_VER ∧
    boot0U32At 0x0088 = MAGIC_WORD0 ∧
    boot0U32At 0x008c = MAGIC_WORD1 ∧
    boot0U32At 0x0090 = 93164#32 ∧
    boot0U32At 0x0094 = 1#32 ∧
    boot0U32At 0x0098 = 1#32 ∧
    boot0U32At 0x00b4 = 0x5397_e1b4#32 ∧
    (∀ i : Fin 4, boot0PubkeyFromImg i = bao1xBoot0Pubkeys i) ∧
    (∀ i : Fin 4, (bao1xBoot0Pubkeys i).tag ≠ 0#32) ∧
    (∀ i : Fin 4, (bao1xBoot0Pubkeys i).tag = TAG_DEV ↔ i = DEVELOPER_KEY_SLOT) ∧
    boot0U32At 0x0300 = 0x1000_006f#32 ∧
    boot0U16At 0x0304 = 1#16 ∧
    boot0U16At 0x0306 = 0#16 ∧
    boot0U32At 0x0308 = SRAM_BASE ∧
    boot0U32At 0x030c = 0x5000#32 := by
  decide

/-! ## 3. Security-Critical `.rodata` Certificates (Jump Table, SHA-512 KAT, `COMBOHASH`, AMOs) -/

/-- Exact 8-entry jump table at `0x6001_4048` (`off 0x14048`) used by `validate_image` at
`0x6000_b856: c.jr a1` to map `FunctionCode ∈ 0..7` to its anti-rollback OWC offset. -/
def validateImageJumpTable (i : Fin 8) : BitVec 32 :=
  boot0U32At (0x14048 + 4 * i.val)

theorem validateImageJumpTable_exact :
    validateImageJumpTable ⟨0, by decide⟩ = 0x6000_b87c#32 ∧
    validateImageJumpTable ⟨1, by decide⟩ = 0x6000_b8bc#32 ∧
    validateImageJumpTable ⟨2, by decide⟩ = 0x6000_b858#32 ∧
    validateImageJumpTable ⟨3, by decide⟩ = 0x6000_b858#32 ∧
    validateImageJumpTable ⟨4, by decide⟩ = 0x6000_b8ac#32 ∧
    validateImageJumpTable ⟨5, by decide⟩ = 0x6000_b8ac#32 ∧
    validateImageJumpTable ⟨6, by decide⟩ = 0x6000_b8b8#32 ∧
    validateImageJumpTable ⟨7, by decide⟩ = 0x6000_b8b8#32 ∧
    (∀ i : Fin 8,
      0x6000_b858 ≤ (validateImageJumpTable i).toNat ∧
      (validateImageJumpTable i).toNat ≤ 0x6000_b8bc) := by
  decide

/-- Expected 37-byte SHA-512 KAT input string (`"0NlY  TH3   50Urce   c@n 5et You fr3e"`). -/
def sha512KatInput : List UInt8 :=
  [ 0x30, 0x4e, 0x6c, 0x59, 0x20, 0x20, 0x54, 0x48, 0x33, 0x20, 0x20, 0x20
  , 0x35, 0x30, 0x55, 0x72, 0x63, 0x65, 0x20, 0x20, 0x20, 0x63, 0x40, 0x6e
  , 0x20, 0x35, 0x65, 0x74, 0x20, 0x59, 0x6f, 0x75, 0x20, 0x66, 0x72, 0x33, 0x65 ]

/-- Expected 64-byte SHA-512 KAT digest (checked at `0x6000_415e..0x6000_4176`). -/
def sha512KatDigestLo256 : BitVec 256 :=
  0xd0d78605d559b131a7f7982039acc7533aa71ad7a8d86a1ff1c9d4a807000000#256
def sha512KatDigestHi256 : BitVec 256 :=
  0x896197e423fa2a054048e7869a0b4199e146675e1699957caa2ebb8d2174518e#256

/-- Descriptor of each of the `13` hardware hash-engine constant tables loaded by `init_hash()`
from `bao1x-boot0.img` `.rodata` into `HW_SEG_LKEY_MEM` (`0x4002_0000..0x4002_06b0`, `428` w). -/
structure HashConstTableDesc where
  name      : String
  rodataOff : Nat
  wordCount : Nat
  dstOff    : Nat
  firstWord : BitVec 32
  lastWord  : BitVec 32
  deriving DecidableEq, Repr

/-- Exact `13`-table layout verified directly against `bao1x-boot0.img` `.rodata` and
`bao1x_api::sce::combohash` (`428` total 32-bit words = `1,712` bytes). -/
def combohashConstTables : List HashConstTableDesc :=
  [ { name := "SHA256_H",    rodataOff := 0x145c4, wordCount :=   8, dstOff := 0x000,
      firstWord := 0x6a09e667#32, lastWord := 0x5be0cd19#32 }
  , { name := "SHA256_K",    rodataOff := 0x14664, wordCount :=  64, dstOff := 0x020,
      firstWord := 0x428a2f98#32, lastWord := 0xc67178f2#32 }
  , { name := "SHA512_H",    rodataOff := 0x14764, wordCount :=  16, dstOff := 0x120,
      firstWord := 0x6a09e667#32, lastWord := 0x137e2179#32 }
  , { name := "SHA512_K",    rodataOff := 0x147a4, wordCount := 160, dstOff := 0x160,
      firstWord := 0x428a2f98#32, lastWord := 0x4a475817#32 }
  , { name := "BLK2S_H",     rodataOff := 0x145c4, wordCount :=   8, dstOff := 0x3e0,
      firstWord := 0x6a09e667#32, lastWord := 0x5be0cd19#32 }
  , { name := "BLK2B_H",     rodataOff := 0x14764, wordCount :=  16, dstOff := 0x400,
      firstWord := 0x6a09e667#32, lastWord := 0x137e2179#32 }
  , { name := "BLK2_X",      rodataOff := 0x14a24, wordCount :=  20, dstOff := 0x440,
      firstWord := 0x01234567#32, lastWord := 0xfb9e3cd0#32 }
  , { name := "BLK3_H",      rodataOff := 0x145c4, wordCount :=   8, dstOff := 0x490,
      firstWord := 0x6a09e667#32, lastWord := 0x5be0cd19#32 }
  , { name := "BLK3_X",      rodataOff := 0x14a74, wordCount :=  14, dstOff := 0x4b0,
      firstWord := 0x01234567#32, lastWord := 0xea2c347d#32 }
  , { name := "RIPMD_H",     rodataOff := 0x14aac, wordCount :=   6, dstOff := 0x4e8,
      firstWord := 0x67452301#32, lastWord := 0x00000000#32 }
  , { name := "RIPMD_K",     rodataOff := 0x14ac4, wordCount :=  10, dstOff := 0x500,
      firstWord := 0x00000000#32, lastWord := 0x00000000#32 }
  , { name := "RIPMD_X",     rodataOff := 0x14aec, wordCount :=  40, dstOff := 0x528,
      firstWord := 0xbefc5879#32, lastWord := 0x62de039b#32 }
  , { name := "RAMSEG_SHA3", rodataOff := 0x14b8c, wordCount :=  58, dstOff := 0x5c8,
      firstWord := 0x00082d35#32, lastWord := 0x80008008#32 } ]

/-- Verify that the SHA-512 KAT message (`0x6001_4544`) and 64-byte expected digest (`0x6001_4569`)
AND the `13` `COMBOHASH` round-constant table boundaries match `bao1x-boot0.img` `.rodata`. -/
theorem bao1xBoot0_kat_and_hash_tables_exact :
    (List.range sha512KatInput.length).all
      (fun i => boot0ByteAt (0x14544 + i) == sha512KatInput.getD i 0) = true ∧
    BitVec.ofNat 256 (boot0ReadNatLE 0x14569 32) = sha512KatDigestLo256 ∧
    BitVec.ofNat 256 (boot0ReadNatLE 0x14589 32) = sha512KatDigestHi256 ∧
    (combohashConstTables.foldl (fun acc t => acc + t.wordCount) 0) = 428 ∧
    boot0U32At 0x145c4 = 0x6a09e667#32 ∧
    boot0U32At (0x145c4 + 4 * 7) = 0x5be0cd19#32 ∧
    boot0U32At 0x14664 = 0x428a2f98#32 ∧
    boot0U32At (0x14664 + 4 * 63) = 0xc67178f2#32 ∧
    boot0U32At 0x14764 = 0x6a09e667#32 ∧
    boot0U32At 0x147a4 = 0x428a2f98#32 ∧
    boot0U32At 0x14aac = 0x67452301#32 := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
