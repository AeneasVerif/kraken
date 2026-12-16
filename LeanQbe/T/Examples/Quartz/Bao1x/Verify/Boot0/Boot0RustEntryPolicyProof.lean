/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ValidateSound
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EraseSecretsProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoKat
import Kraken.RISCV.Regs

/-!
# Machine-Code Boot Decision, Developer-Wipe Policy & `jump_to` Handoff in `boot0::rust_entry`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0RustEntryPolicyProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom proofs operating directly on the exact
`93,296`-byte `bao1x-boot0.img` binary under `Boot0Steps`.

Connects `Boot0ValidateSound`, `Boot0EraseSecretsProof`, and `Boot0CryptoKat.bao1xBoot0_jumpTo_exec`
through the real machine-code decision & handoff logic of `boot0::rust_entry`
(`0x6000_5564..0x6000_6a68`):
1. Exact call-site & `.rodata` certificate (`bao1xBoot0_rustEntry_sites_exact`): `BOOT0_SELF_CHECK`,
   `BOOT0_TO_BOOT1`, `BOOT0_TO_ALTBOOT1`, AltBoot LUT, all `4` `validate_image` call sites, all `7`
   developer/policy `erase_secrets` call sites, and developer key tag `"dev "` at slot `3`.
2. Machine-code gate proofs:
   - `unwrap_or_else(|_| die())` (`0x6000_0682..0x6000_0684`),
   - Self-check paranoid & key-complement guard (`0x6000_55da..0x6000_55ee`),
   - `DEVELOPER_MODE` OWC #85 dual wipe gates (`0x6000_5828`, `0x6000_58d4`),
   - `AltBootCoding` boot-order selector (`0x6000_592a..0x6000_5942`),
   - Target `Ok`/`Err` discriminant dispatch & fallback loop (`0x6000_5c2a`, `0x6000_5d3c`),
   - Anti-glitch complement guard + `hardened_erase_policy` (`0x6000_5e84`, `0x6000_6368`,
     `0x6000_63ee`, `0x6000_648c`, `0x6000_68ea`),
   - Clock-skipping disable + `jump_to` handoff (`0x6000_6a44..0x6000_6a68`),
   - All `4` `rust_entry` `die_no_std` 17-copy trap sleds (`TrappedInBoot0`).
3. Headline policy theorems:
   - `bao1xBoot0_rustEntry_devKey_forces_wipe` (developer slot `3` / `"dev "` / `~~~3` / OWC #85
     `DEVELOPER_MODE` forces `erase_secrets` → `SecretsWipedStrongSpec` before `jump_to`),
   - `bao1xBoot0_rustEntry_boot_policy` (end-to-end `rust_entry` → `JumpedToBoot1` with
     `ImageAcceptedUnderKey` + developer-key `SecretsWipedStrongSpec`, and `TrappedInBoot0` on
     rejection).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

/-! ## 1. `rust_entry` Landmark PCs, Constants & Trace Structures -/

public section

private def PC_UNWRAP_OR_DIE             : BitVec 32 := 0x6000_0682#32
private def PC_RUST_ENTRY_SELF_CHK1      : BitVec 32 := 0x6000_5564#32
private def PC_RUST_ENTRY_SELF_GUARD     : BitVec 32 := 0x6000_55da#32
private def PC_RUST_ENTRY_SELF_CHK2      : BitVec 32 := 0x6000_5668#32
private def PC_RUST_ENTRY_DEV1_BR        : BitVec 32 := 0x6000_5828#32
private def PC_RUST_ENTRY_DEV2_BR        : BitVec 32 := 0x6000_58d4#32
@[expose] def PC_RUST_ENTRY_BOOT_ORDER     : BitVec 32 := 0x6000_592a#32
private def PC_RUST_ENTRY_LOOP_CALL      : BitVec 32 := 0x6000_5c1a#32
@[expose] def PC_RUST_ENTRY_DISCRIM_CHK    : BitVec 32 := 0x6000_5c2a#32
@[expose] def PC_RUST_ENTRY_LOOP_NEXT      : BitVec 32 := 0x6000_5d3c#32
private def PC_RUST_ENTRY_OK_GUARD       : BitVec 32 := 0x6000_5e84#32
@[expose] def PC_RUST_ENTRY_ERASE_POLICY   : BitVec 32 := 0x6000_6368#32
private def PC_RUST_ENTRY_TAG_DEV_CHK    : BitVec 32 := 0x6000_63ee#32
private def PC_RUST_ENTRY_INV_DEV_CHK    : BitVec 32 := 0x6000_648c#32
private def PC_RUST_ENTRY_PARANOID_RECHK : BitVec 32 := 0x6000_69ac#32
@[expose] def PC_RUST_ENTRY_SKIP_DISABLE   : BitVec 32 := 0x6000_6a44#32

def PC_DIE_SLED_SELF1            : BitVec 32 := 0x6000_5a82#32
@[expose] def PC_DIE_SLED_EXHAUST : BitVec 32 := 0x6000_5e60#32
def PC_DIE_SLED_SELF2            : BitVec 32 := 0x6000_5ff6#32
def PC_DIE_SLED_KEYINV           : BitVec 32 := 0x6000_68c6#32

/-- Little-endian ASCII `"dev "` (`0x2076_6564`) tag burned into developer key slot `3`. -/
def DEV_TAG_WORD : BitVec 32 := 0x2076_6564#32

/-- OWC index `#82` (`0x603d_aa40 = ONEWAY2_START - 1472`): `AltBootCoding` partition selector. -/
def OWC_ALT_BOOT1 : Nat := 82

/-- Chronologically `Boot0Steps`-chained execution trace through `rust_entry`'s target validation,
anti-glitch complement check, `hardened_erase_policy`, clock-skipping disable, and `jump_to`
handoff (`0x6000_5c22..0x6000_6a68`). -/
structure RustEntryBootRun (env : MmioEnv 32) (cfg : Boot0SecConfig) (hdr : SigBlockHeader)
    (spMain spVal : BitVec 32) (dmem0 : Mem 32) (st0 stEnd : MmioState 32) where
  cfgBoot       : cfg = secCfgBoot0ToBoot1 ∨ cfg = secCfgBoot0ToAltBoot1
  spMainAl      : isAligned .W32 spMain = true
  -- Checkpoint states along a single `Boot0Steps` trace from `st0` to `stEnd`
  stValCall     : MmioState 32
  stValRet      : MmioState 32
  stAfterDisc   : MmioState 32
  stAfterGuard  : MmioState 32
  stAfterDevChk : MmioState 32
  stSkip        : MmioState 32
  -- Sub-run of `validate_image` writing `ValidateImageOkResult` at `spMain + 1320`
  valRun        : ValidateImageRun env cfg hdr spVal (spMain + 1320#32) 0x6000_5c2a#32
                    dmem0 stValCall stValRet
  -- Inter-stage `Boot0Steps` reachability (`st0 →* stValCall →* ... →* stSkip →* stEnd`)
  hToVal        : ∃ n, Boot0Steps env n st0 stValCall
  hValRetSp     : stValRet.mach.data.regs.get .sp = spMain
  hDiscSteps    : Boot0Steps env 2 stValRet stAfterDisc
  hGuardSteps   : Boot0Steps env 5 stAfterDisc stAfterGuard
  -- Key slot `3` (`DEVELOPER_KEY_SLOT`): enters `0x6000_68ea → PC_ERASE_SECRETS` (`8` steps),
  -- executes full `EraseSecretsRun`, and reaches `stSkip`; non-dev key (`k ≠ 3`) jumps via
  -- `0x6000_6376` (`4` steps) and reaches `stSkip`.
  hPolicyArm    :
    (valRun.k.val = DEVELOPER_KEY_SLOT ∧
      Boot0Steps env 8 stAfterGuard stAfterDevChk ∧
      ∃ stAfterErase : MmioState 32,
        Nonempty (EraseSecretsRun env stAfterDevChk stAfterErase) ∧
        (∃ n, Boot0Steps env n stAfterErase stSkip)) ∨
    (valRun.k.val ≠ DEVELOPER_KEY_SLOT ∧
      Boot0Steps env 4 stAfterGuard stAfterDevChk ∧
      (∃ n, Boot0Steps env n stAfterDevChk stSkip))
  -- Clock-skipping disable & `jump_to` (`0x6000_6a44..0x6000_6a68`)
  useSkip       : BitVec 32
  hSkipPc       : stSkip.mach.pc = pc64 PC_RUST_ENTRY_SKIP_DISABLE
  hSkipLayout   : Bao1xMmioMemLayout stSkip.mach.data.dmem
  hSkipSp       : stSkip.mach.data.regs.get .sp = spMain
  hSkipFlag     : memLoadU32 stSkip.mach.data.dmem (spMain + 24#32) useSkip
  hSkipS3       : stSkip.mach.data.regs.get .s3 = stAfterDevChk.mach.data.regs.get .s3
  hSkipS4       : stSkip.mach.data.regs.get .s4 = stAfterDevChk.mach.data.regs.get .s4
  hSkipToEnd    : Boot0Steps env (if useSkip = 0#32 then 10 else 13) stSkip stEnd

/-- Chronologically `Boot0Steps`-chained execution trace through `rust_entry`'s rejection path:
both `boot_order` configurations fail (`disc0 ≠ 0` and `disc1 ≠ 0`), loop exits to `0x6000_5d48`,
and `die_no_std` lands in the permanent trap sled `PC_DIE_SLED_EXHAUST` (`0x6000_5e60`). -/
structure RustEntryRejectRun (env : MmioEnv 32) (spMain : BitVec 32)
    (st0 stTrap : MmioState 32) where
  spMainAl     : isAligned .W32 spMain = true
  disc0        : BitVec 32
  disc1        : BitVec 32
  hDisc0Nz     : disc0 ≠ 0#32
  hDisc1Nz     : disc1 ≠ 0#32
  stChk0       : MmioState 32
  stAfterChk0  : MmioState 32
  stLoop0      : MmioState 32
  stAfterLoop0 : MmioState 32
  stChk1       : MmioState 32
  stAfterChk1  : MmioState 32
  stLoop1      : MmioState 32
  stAfterLoop1 : MmioState 32
  hToChk0      : ∃ n, Boot0Steps env n st0 stChk0
  hChk0Pc      : stChk0.mach.pc = pc64 PC_RUST_ENTRY_DISCRIM_CHK
  hChk0Sp      : stChk0.mach.data.regs.get .sp = spMain
  hChk0Disc    : memLoadU32 stChk0.mach.data.dmem (spMain + 1320#32) disc0
  hChk0Steps   : Boot0Steps env 2 stChk0 stAfterChk0
  hChk0ToLoop0 : ∃ n, Boot0Steps env n stAfterChk0 stLoop0
  hLoop0Pc     : stLoop0.mach.pc = pc64 PC_RUST_ENTRY_LOOP_NEXT
  hLoop0Sp     : stLoop0.mach.data.regs.get .sp = spMain
  hLoop0Idx    : memLoadU32 stLoop0.mach.data.dmem (spMain + 696#32) 1#32
  hLoop0Len    : memLoadU32 stLoop0.mach.data.dmem (spMain + 700#32) 2#32
  hLoop0Steps  : Boot0Steps env 3 stLoop0 stAfterLoop0
  hLoop0ToChk1 : ∃ n, Boot0Steps env n stAfterLoop0 stChk1
  hChk1Pc      : stChk1.mach.pc = pc64 PC_RUST_ENTRY_DISCRIM_CHK
  hChk1Sp      : stChk1.mach.data.regs.get .sp = spMain
  hChk1Disc    : memLoadU32 stChk1.mach.data.dmem (spMain + 1320#32) disc1
  hChk1Steps   : Boot0Steps env 2 stChk1 stAfterChk1
  hChk1ToLoop1 : ∃ n, Boot0Steps env n stAfterChk1 stLoop1
  hLoop1Pc     : stLoop1.mach.pc = pc64 PC_RUST_ENTRY_LOOP_NEXT
  hLoop1Sp     : stLoop1.mach.data.regs.get .sp = spMain
  hLoop1Idx    : memLoadU32 stLoop1.mach.data.dmem (spMain + 696#32) 2#32
  hLoop1Len    : memLoadU32 stLoop1.mach.data.dmem (spMain + 700#32) 2#32
  hLoop1Steps  : Boot0Steps env 3 stLoop1 stAfterLoop1
  hLoop1ToTrap : ∃ n, Boot0Steps env n stAfterLoop1 stTrap
  hTrapPc      : stTrap.mach.pc = pc64 PC_DIE_SLED_EXHAUST

end -- public section (specs)

/-! ## 2. Private Helper Lemmas -/

private theorem xor_eq_neg1_iff (a b : BitVec 32) :
    (b ^^^ a = 0xFFFF_FFFF#32) ↔ a = ~~~b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun x : BitVec 32 => x.getLsbD i) h
    have h1 : (0xFFFF_FFFF#32 : BitVec 32).getLsbD i = true := by
      have : (0xFFFF_FFFF#32 : BitVec 32) = BitVec.allOnes 32 := by decide
      rw [this, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hb ⊢
    rw [h1] at hb; cases hbi : b.getLsbD i <;> cases hai : a.getLsbD i <;>
      simp [hbi, hai] at hb ⊢
  · rintro rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : (0xFFFF_FFFF#32 : BitVec 32).getLsbD i = true := by
      have : (0xFFFF_FFFF#32 : BitVec 32) = BitVec.allOnes 32 := by decide
      rw [this, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
    rw [h1]; simp [hi]

/-! ## 3. Exact `rust_entry` Call-Site Certificate & Machine-Code Security Gates -/

public section

/-- **Kernel-Checked `rust_entry` Call-Site, Constant & Developer-Tag Certificate
(`bao1xBoot0_rustEntry_sites_exact`):**
Certifies directly on `bao1x-boot0.img` that:
1. All `4` `validate_image` call sites (`0x6000_5570`, `0x6000_5674`, `0x6000_5c22`, `0x6000_69b6`)
   decode to `auipc ra; jalr ra` targeting `PC_VALIDATE_IMAGE = 0x6000_a44c`, with
   `ADDR_BOOT0_SELF_CHECK = 0x6001_4da8` loaded at `0x6000_5564` / `0x6000_5668`,
2. `BOOT0_TO_BOOT1` (`0x6001_4dfc`) and `BOOT0_TO_ALTBOOT1` (`0x6001_4e1c`) and the `AltBootCoding`
   LUT (`0x6001_4dc4` = `[0, 1]`) match `.rodata`,
3. All `7` developer-mode & `hardened_erase_policy` `erase_secrets` call sites (`0x6000_582e`,
   `0x6000_58da`, `0x6000_6400`, `0x6000_6498`, `0x6000_662a`, `0x6000_66c2`, `0x6000_68f0`)
   target `PC_ERASE_SECRETS = 0x6000_978e`,
4. Burned-in pubkey slot `3` (`DEVELOPER_KEY_SLOT`) is the UNIQUE slot with tag `DEV_TAG_WORD`
   (`"dev " = 0x2076_6564`). -/
theorem bao1xBoot0_rustEntry_sites_exact :
    -- 1. Self-check 1 & 2 (`BOOT0_SELF_CHECK` -> `PC_VALIDATE_IMAGE`)
    boot0FetchDecode 0x6000_5564#32 = some (4, ⟨.LUI .a1 (.int64 0x60015)⟩) ∧
    boot0FetchDecode 0x6000_5568#32 = some (4, ⟨.ADDI .a1 .a1 (.int64 (-600))⟩) ∧
    (((0x60015 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-600 : Int64).toBitVec.setWidth 32) = ADDR_BOOT0_SELF_CHECK ∧
    boot0FetchDecode 0x6000_5570#32 = some (4, ⟨.AUIPC .ra (.int64 5)⟩) ∧
    boot0FetchDecode 0x6000_5574#32 = some (4, ⟨.JALR .ra .ra (.int64 (-292))⟩) ∧
    (0x6000_5570#32 + ((5 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-292 : Int64).toBitVec.setWidth 32) = PC_VALIDATE_IMAGE ∧
    boot0FetchDecode 0x6000_5674#32 = some (4, ⟨.AUIPC .ra (.int64 5)⟩) ∧
    boot0FetchDecode 0x6000_5678#32 = some (4, ⟨.JALR .ra .ra (.int64 (-552))⟩) ∧
    (0x6000_5674#32 + ((5 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-552 : Int64).toBitVec.setWidth 32) = PC_VALIDATE_IMAGE ∧
    -- 2. Main & paranoid-recheck `validate_image` call sites + partition configs & AltBoot LUT
    boot0FetchDecode 0x6000_5c22#32 = some (4, ⟨.AUIPC .ra (.int64 5)⟩) ∧
    boot0FetchDecode 0x6000_5c26#32 = some (4, ⟨.JALR .ra .ra (.int64 (-2006))⟩) ∧
    (0x6000_5c22#32 + ((5 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-2006 : Int64).toBitVec.setWidth 32) = PC_VALIDATE_IMAGE ∧
    boot0FetchDecode 0x6000_69b6#32 = some (4, ⟨.AUIPC .ra (.int64 4)⟩) ∧
    boot0FetchDecode 0x6000_69ba#32 = some (4, ⟨.JALR .ra .ra (.int64 (-1386))⟩) ∧
    (0x6000_69b6#32 + ((4 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-1386 : Int64).toBitVec.setWidth 32) = PC_VALIDATE_IMAGE ∧
    boot0FetchDecode 0x6000_5946#32 = some (4, ⟨.LUI .a1 (.int64 0x60015)⟩) ∧
    boot0FetchDecode 0x6000_594a#32 = some (4, ⟨.ADDI .a1 .a1 (.int64 (-484))⟩) ∧
    (((0x60015 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-484 : Int64).toBitVec.setWidth 32) = ADDR_BOOT0_TO_ALTBOOT1 ∧
    boot0FetchDecode 0x6000_5aa6#32 = some (4, ⟨.LUI .a1 (.int64 0x60015)⟩) ∧
    boot0FetchDecode 0x6000_5aaa#32 = some (4, ⟨.ADDI .a1 .a1 (.int64 (-516))⟩) ∧
    (((0x60015 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-516 : Int64).toBitVec.setWidth 32) = ADDR_BOOT0_TO_BOOT1 ∧
    boot0U32At 0x14dc4 = 0#32 ∧ boot0U32At 0x14dc8 = 1#32 ∧
    -- 3. All 7 developer/policy `erase_secrets` call sites
    (0x6000_582e#32 + ((4 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-160 : Int64).toBitVec.setWidth 32) = PC_ERASE_SECRETS ∧
    (0x6000_58da#32 + ((4 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-332 : Int64).toBitVec.setWidth 32) = PC_ERASE_SECRETS ∧
    (0x6000_6400#32 + ((3 : Int64).toBitVec.setWidth 32 <<< 12) +
      (910 : Int64).toBitVec.setWidth 32) = PC_ERASE_SECRETS ∧
    (0x6000_6498#32 + ((3 : Int64).toBitVec.setWidth 32 <<< 12) +
      (758 : Int64).toBitVec.setWidth 32) = PC_ERASE_SECRETS ∧
    (0x6000_662a#32 + ((3 : Int64).toBitVec.setWidth 32 <<< 12) +
      (356 : Int64).toBitVec.setWidth 32) = PC_ERASE_SECRETS ∧
    (0x6000_66c2#32 + ((3 : Int64).toBitVec.setWidth 32 <<< 12) +
      (204 : Int64).toBitVec.setWidth 32) = PC_ERASE_SECRETS ∧
    (0x6000_68f0#32 + ((3 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-354 : Int64).toBitVec.setWidth 32) = PC_ERASE_SECRETS ∧
    -- 4. Unique burned-in `"dev "` tag at slot 3
    (∀ k : Fin 4, (bao1xBoot0Pubkeys k).tag = DEV_TAG_WORD ↔ k.val = DEVELOPER_KEY_SLOT) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Gate R1 (`bao1xBoot0_unwrapOrDie_gate`, `0x6000_0682..0x6000_0684`):**
Executes `unwrap_or_else(|_| die())`'s discriminant check: falls through to `0x6000_0686` (`Ok`
payload copy) **iff** `disc = 0#32`, else jumps to `0x6000_0698` (`die()`). -/
private theorem bao1xBoot0_unwrapOrDie_gate (env : MmioEnv 32) (st : MmioState 32)
    (srcPtr disc : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_UNWRAP_OR_DIE) (hA1 : st.mach.data.regs.get .a1 = srcPtr)
    (hAl : isAligned .W32 srcPtr = true) (hDisc : memLoadU32 st.mach.data.dmem srcPtr disc) :
    ∃ st', Boot0Steps env 2 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (pc32 st' = 0x6000_0686#32 ↔ disc = 0#32) ∧
      (pc32 st' = 0x6000_0698#32 ↔ disc ≠ 0#32) := by
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lw_m2 (v := disc) hPc
    (by rw [hA1]; simpa using hAl) (by rw [hA1]; simpa using hDisc)
    (by decide : boot0FetchDecode 0x6000_0682#32 = some (2, ⟨.LW .a2 ⟨.a1, .int64 0⟩⟩))
  obtain ⟨s2, h2, hPc2, _, hD2, hL2⟩ := step_bne (pc64_rw hPc1 (by decide))
    (by rw [hR1, rget_eq (by decide)]) (RegFile.get_x0 _) (by decide)
    (by decide : boot0FetchDecode 0x6000_0684#32 = some (2, ⟨.BNE .a2 .x0 (.int64 20)⟩))
  have hP : pc32 s2 = if (disc != 0#32) then 0x6000_0698#32 else 0x6000_0686#32 := by
    unfold pc32; rw [hPc2, pc32_pc64]; rfl
  refine ⟨s2, .step h1 (.step h2 (.refl (cfg := bao1xCfg) s2)), hD2.trans hD1, hL2.trans hL1,
    ?_, ?_⟩ <;>
  · rw [hP]; cases hc : (disc != 0#32)
    · simp [show disc = 0#32 by simpa [bne_iff_ne] using hc]
    · simp [bne_iff_ne.mp hc]

/-- **Gate R2 (`bao1xBoot0_rustEntry_selfCheck_guard`, `0x6000_55da..0x6000_55ee`):**
Executes `if paranoid1 != paranoid2 || boot0_check1.0 != !boot0_check1.1 { die(); }`:
reaches `0x6000_55ee` **iff** `p1 = p2 ∧ keyIdx = ~~~keyInv` (else branches to `0x6000_5966`
`die()`). -/
private theorem bao1xBoot0_rustEntry_selfCheck_guard (env : MmioEnv 32) (st : MmioState 32)
    (spMain p1 p2 keyIdx keyInv : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_RUST_ENTRY_SELF_GUARD)
    (hSp : st.mach.data.regs.get .sp = spMain)
    (hS0 : st.mach.data.regs.get .s0 = p1) (hS1 : st.mach.data.regs.get .s1 = p2)
    (hAl : isAligned .W32 spMain = true)
    (hKey : memLoadU32 st.mach.data.dmem (spMain + 500#32) keyIdx)
    (hInv : memLoadU32 st.mach.data.dmem (spMain + 504#32) keyInv) :
    (p1 ≠ p2 → ∃ st', Boot0Steps env 1 st st' ∧ pc32 st' = 0x6000_5966#32) ∧
    (p1 = p2 → ∃ st', Boot0Steps env 6 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (pc32 st' = 0x6000_55ee#32 ↔ keyIdx = ~~~keyInv) ∧
      (pc32 st' = 0x6000_5966#32 ↔ keyIdx ≠ ~~~keyInv)) := by
  constructor
  · intro hNe
    obtain ⟨s1, h1, hPc1, _, _, _⟩ := step_bne hPc hS0 hS1 (by decide)
      (by decide : boot0FetchDecode 0x6000_55da#32 = some (4, ⟨.BNE .s0 .s1 (.int64 908)⟩))
    rw [bne_iff_ne.mpr hNe] at hPc1; simp only [↓reduceIte] at hPc1
    exact ⟨s1, .step h1 (.refl (cfg := bao1xCfg) s1), by unfold pc32; rw [hPc1, pc32_pc64]; decide⟩
  · intro hEq; subst hEq
    obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_bne hPc hS0 hS1 (by decide)
      (by decide : boot0FetchDecode 0x6000_55da#32 = some (4, ⟨.BNE .s0 .s1 (.int64 908)⟩))
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hPc1
    obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_lw_m2 (v := keyIdx) (pc64_rw hPc1 (by decide))
      (by rw [hR1, hSp]; exact aligned_add_const hAl (by decide))
      (by rw [hD1, hR1, hSp]; exact hKey)
      (by decide : boot0FetchDecode 0x6000_55de#32 = some (4, ⟨.LW .a0 ⟨.sp, .int64 500⟩⟩))
    obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ := step_lw_m2 (v := keyInv) (pc64_rw hPc2 (by decide))
      (by rw [hR2, rget_ne (by decide), hR1, hSp]; exact aligned_add_const hAl (by decide))
      (by rw [hD2, hD1, hR2, rget_ne (by decide), hR1, hSp]; exact hInv)
      (by decide : boot0FetchDecode 0x6000_55e2#32 = some (4, ⟨.LW .a1 ⟨.sp, .int64 504⟩⟩))
    obtain ⟨s4, h4, hPc4, hR4, hD4, hL4⟩ := step_xor (pc64_rw hPc3 (by decide))
      (by rw [hR3, rget_ne (by decide), hR2, rget_eq (by decide)])
      (by rw [hR3, rget_eq (by decide)])
      (by decide : boot0FetchDecode 0x6000_55e6#32 = some (2, ⟨.XOR .a0 .a0 .a1⟩))
    obtain ⟨s5, h5, hPc5, hR5, hD5, hL5⟩ := step_addi (pc64_rw hPc4 (by decide))
      (RegFile.get_x0 _)
      (by decide : boot0FetchDecode 0x6000_55e8#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 (-1))⟩))
    obtain ⟨s6, h6, hPc6, _, hD6, hL6⟩ := step_bne (pc64_rw hPc5 (by decide))
      (by rw [hR5, rget_ne (by decide), hR4, rget_eq (by decide)])
      (by rw [hR5, rget_eq (by decide)]; decide : s5.mach.data.regs.get .a1 = 0xFFFF_FFFF#32)
      (by decide)
      (by decide : boot0FetchDecode 0x6000_55ea#32 = some (4, ⟨.BNE .a0 .a1 (.int64 892)⟩))
    have hP : pc32 s6 = if (keyIdx ^^^ keyInv != 0xFFFF_FFFF#32) then 0x6000_5966#32
        else 0x6000_55ee#32 := by unfold pc32; rw [hPc6, pc32_pc64]; rfl
    have hIff : keyIdx ^^^ keyInv = 0xFFFF_FFFF#32 ↔ keyIdx = ~~~keyInv := by
      rw [BitVec.xor_comm]; exact xor_eq_neg1_iff keyIdx keyInv
    refine ⟨s6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
      (.refl (cfg := bao1xCfg) s6)))))),
      by rw [hD6, hD5, hD4, hD3, hD2, hD1], by rw [hL6, hL5, hL4, hL3, hL2, hL1], ?_, ?_⟩ <;>
    · rw [hP]; cases hc : (keyIdx ^^^ keyInv != 0xFFFF_FFFF#32)
      · have hE := hIff.mp (by simpa [bne_iff_ne] using hc); simp [hE]
      · have hN : keyIdx ≠ ~~~keyInv := fun h => (bne_iff_ne.mp hc) (hIff.mpr h); simp [hN]

/-- **Gate R3 (`bao1xBoot0_rustEntry_devMode_owc_gates`, `0x6000_5828` & `0x6000_58d4`):**
Directly executes BOTH `DEVELOPER_MODE` OWC #85 check branches on `bao1x-boot0.img`:
- If `dev1 ≠ 0`, `0x6000_5828..0x6000_5832` (`5` steps) calls `PC_ERASE_SECRETS` (`ra=0x6000_5836`).
- If `dev2 ≠ 0`, `0x6000_58d4..0x6000_58de` (`5` steps) calls `PC_ERASE_SECRETS`
  (`ra=0x6000_58e2`). -/
private theorem bao1xBoot0_rustEntry_devMode_owc_gates (env : MmioEnv 32)
    (st1 st2 : MmioState 32) (dev1 dev2 : BitVec 32)
    (hPc1 : st1.mach.pc = pc64 PC_RUST_ENTRY_DEV1_BR) (hA0 : st1.mach.data.regs.get .a0 = dev1)
    (hPc2 : st2.mach.pc = pc64 PC_RUST_ENTRY_DEV2_BR) (hS1 : st2.mach.data.regs.get .s1 = dev2) :
    (dev1 ≠ 0#32 → ∃ s', Boot0Steps env 5 st1 s' ∧ s'.mach.pc = pc64 PC_ERASE_SECRETS ∧
      s'.mach.data.regs.get .ra = 0x6000_5836#32 ∧ s'.mmioLog = st1.mmioLog) ∧
    (dev2 ≠ 0#32 → ∃ s', Boot0Steps env 5 st2 s' ∧ s'.mach.pc = pc64 PC_ERASE_SECRETS ∧
      s'.mach.data.regs.get .ra = 0x6000_58e2#32 ∧ s'.mmioLog = st2.mmioLog) := by
  constructor
  · intro hNz
    obtain ⟨s1, h1, hP1, hR1, _, hL1⟩ := step_beq hPc1 hA0 (RegFile.get_x0 _) (by decide)
      (by decide : boot0FetchDecode 0x6000_5828#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 52)⟩))
    rw [beq_eq_false_iff_ne.mpr hNz] at hP1; simp only [Bool.false_eq_true, ↓reduceIte] at hP1
    obtain ⟨s2, h2, hP2, _, _, hL2⟩ := step_addi (pc64_rw hP1 (by decide)) (rfl : _ = _)
      (by decide : boot0FetchDecode 0x6000_582a#32 = some (2, ⟨.ADDI .a0 .sp (.int64 696)⟩))
    obtain ⟨s3, h3, hP3, _, _, hL3⟩ := step_addi (pc64_rw hP2 (by decide)) (rfl : _ = _)
      (by decide : boot0FetchDecode 0x6000_582c#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩))
    obtain ⟨s4, h4, hP4, hR4, _, hL4⟩ := step_auipc (pc64_rw hP3 (by decide))
      (by decide : boot0FetchDecode 0x6000_582e#32 = some (4, ⟨.AUIPC .ra (.int64 4)⟩))
    obtain ⟨s5, h5, hP5, hR5, _, hL5⟩ := step_jalr (pc64_rw hP4 (by decide))
      (by rw [hR4, rget_eq (by decide)]) (by decide)
      (by decide : boot0FetchDecode 0x6000_5832#32 = some (4, ⟨.JALR .ra .ra (.int64 (-160))⟩))
    exact ⟨s5, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.refl (cfg := bao1xCfg) s5))))),
      pc64_rw hP5 (by decide), by rw [hR5, rget_eq (by decide)]; decide,
      by rw [hL5, hL4, hL3, hL2, hL1]⟩
  · intro hNz
    obtain ⟨s1, h1, hP1, hR1, _, hL1⟩ := step_beq hPc2 hS1 (RegFile.get_x0 _) (by decide)
      (by decide : boot0FetchDecode 0x6000_58d4#32 = some (2, ⟨.BEQ .s1 .x0 (.int64 52)⟩))
    rw [beq_eq_false_iff_ne.mpr hNz] at hP1; simp only [Bool.false_eq_true, ↓reduceIte] at hP1
    obtain ⟨s2, h2, hP2, _, _, hL2⟩ := step_addi (pc64_rw hP1 (by decide)) (rfl : _ = _)
      (by decide : boot0FetchDecode 0x6000_58d6#32 = some (2, ⟨.ADDI .a0 .sp (.int64 696)⟩))
    obtain ⟨s3, h3, hP3, _, _, hL3⟩ := step_addi (pc64_rw hP2 (by decide)) (rfl : _ = _)
      (by decide : boot0FetchDecode 0x6000_58d8#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩))
    obtain ⟨s4, h4, hP4, hR4, _, hL4⟩ := step_auipc (pc64_rw hP3 (by decide))
      (by decide : boot0FetchDecode 0x6000_58da#32 = some (4, ⟨.AUIPC .ra (.int64 4)⟩))
    obtain ⟨s5, h5, hP5, hR5, _, hL5⟩ := step_jalr (pc64_rw hP4 (by decide))
      (by rw [hR4, rget_eq (by decide)]) (by decide)
      (by decide : boot0FetchDecode 0x6000_58de#32 = some (4, ⟨.JALR .ra .ra (.int64 (-332))⟩))
    exact ⟨s5, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.refl (cfg := bao1xCfg) s5))))),
      pc64_rw hP5 (by decide), by rw [hR5, rget_eq (by decide)]; decide,
      by rw [hL5, hL4, hL3, hL2, hL1]⟩

/-- **Gate R4 (`bao1xBoot0_rustEntry_bootOrder_select`, `0x6000_592a..0x6000_5942`):**
Executes `owc.get_decoded::<AltBootCoding>()` on OWC #82 (`0x603d_aa40`):
branches to `0x6000_5aa6` (`[BOOT0_TO_BOOT1, BOOT0_TO_ALTBOOT1]`) **iff** `owc82 &&& 1#32 = 0#32`,
else falls through to `0x6000_5946` (`[BOOT0_TO_ALTBOOT1, BOOT0_TO_BOOT1]`). -/
theorem bao1xBoot0_rustEntry_bootOrder_select (env : MmioEnv 32) (st : MmioState 32)
    (owc82 : BitVec 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_RUST_ENTRY_BOOT_ORDER)
    (hS7 : st.mach.data.regs.get .s7 = ONEWAY2_START)
    (hOwc : memLoadU32 st.mach.data.dmem (owcAddr OWC_ALT_BOOT1) owc82) :
    ∃ st', Boot0Steps env 9 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (pc32 st' = 0x6000_5aa6#32 ↔ owc82 &&& 1#32 = 0#32) ∧
      (pc32 st' = 0x6000_5946#32 ↔ owc82 &&& 1#32 ≠ 0#32) := by
  have hSz : bao1xBoot0Size = 93296 := rfl
  have hOwcAddr : ONEWAY2_START + (-1472 : Int64).toBitVec.setWidth 32 =
      owcAddr OWC_ALT_BOOT1 := by decide
  obtain ⟨s1, h1, hP1, hR1, hD1, hL1⟩ := step_lw_m2 (v := owc82) hPc
    (by rw [hS7, hOwcAddr]; decide) (by rw [hS7, hOwcAddr]; exact hOwc)
    (by decide : boot0FetchDecode 0x6000_592a#32 = some (4, ⟨.LW .a0 ⟨.s7, .int64 (-1472)⟩⟩))
  obtain ⟨s2, h2, hP2, hR2, hD2, hL2⟩ := step_andi (pc64_rw hP1 (by decide))
    (by rw [hR1, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_592e#32 = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩))
  obtain ⟨s3, h3, hP3, hR3, hD3, hL3⟩ := step_slli (pc64_rw hP2 (by decide)) (by decide)
    (by rw [hR2, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_5930#32 = some (2, ⟨.SLLI .a0 .a0 2⟩))
  obtain ⟨s4, h4, hP4, hR4, hD4, hL4⟩ := step_lui (pc64_rw hP3 (by decide))
    (by decide : boot0FetchDecode 0x6000_5932#32 = some (4, ⟨.LUI .a1 (.int64 0x60015)⟩))
  obtain ⟨s5, h5, hP5, hR5, hD5, hL5⟩ := step_addi (pc64_rw hP4 (by decide))
    (by rw [hR4, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_5936#32 = some (4, ⟨.ADDI .a1 .a1 (.int64 (-572))⟩))
  obtain ⟨s6, h6, hP6, hR6, hD6, hL6⟩ := step_add (pc64_rw hP5 (by decide))
    (by rw [hR5, rget_ne (by decide), hR4, rget_ne (by decide), hR3, rget_eq (by decide)])
    (by rw [hR5, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_593a#32 = some (2, ⟨.ADD .a0 .a0 .a1⟩))
  have hBit : owc82 &&& 1#32 = 0#32 ∨ owc82 &&& 1#32 = 1#32 := by
    have hMod : (owc82 &&& 1#32).toNat = owc82.toNat % 2 := by
      rw [BitVec.toNat_and]; exact Nat.and_one_is_mod owc82.toNat
    rcases Nat.mod_two_eq_zero_or_one owc82.toNat with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq (by rw [hMod, h0]; rfl)
    · right; exact BitVec.eq_of_toNat_eq (by rw [hMod, h1]; rfl)
  have hD6' : s6.mach.data.dmem = st.mach.data.dmem := by rw [hD6, hD5, hD4, hD3, hD2, hD1]
  have hL6' : s6.mmioLog = st.mmioLog := by rw [hL6, hL5, hL4, hL3, hL2, hL1]
  have hBitEq : (owc82 &&& (1 : Int64).toBitVec.setWidth 32) = (owc82 &&& 1#32) := rfl
  have hA0_6 : s6.mach.data.regs.get .a0 =
      ((owc82 &&& 1#32) <<< 2) + (BOOT0_START + BitVec.ofNat 32 0x14dc4) := by
    rw [hR6, rget_eq (by decide), hBitEq]; congr 1
  have hLutVal : ∃ v : BitVec 32,
      isAligned .W32 (s6.mach.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32) = true ∧
      memLoadU32 s6.mach.data.dmem
        (s6.mach.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32) v ∧
      (v = 0#32 ↔ owc82 &&& 1#32 = 0#32) := by
    rcases hBit with hb0 | hb1
    · refine ⟨0#32, ?_, ?_, by simp [hb0]⟩
      · rw [hA0_6, hb0]; decide
      · rw [hD6', hA0_6, hb0]
        have hA : (0#32 <<< 2) + (BOOT0_START + BitVec.ofNat 32 0x14dc4) +
            (0 : Int64).toBitVec.setWidth 32 = BOOT0_START + BitVec.ofNat 32 0x14dc4 := by decide
        rw [hA, ← bao1xBoot0_rustEntry_sites_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact boot0_rom_loadU32 hLayout 0x14dc4 (by rw [hSz]; omega)
    · refine ⟨1#32, ?_, ?_, by simp [hb1]⟩
      · rw [hA0_6, hb1]; decide
      · rw [hD6', hA0_6, hb1]
        have hA : (1#32 <<< 2) + (BOOT0_START + BitVec.ofNat 32 0x14dc4) +
            (0 : Int64).toBitVec.setWidth 32 = BOOT0_START + BitVec.ofNat 32 0x14dc8 := by decide
        rw [hA, ← bao1xBoot0_rustEntry_sites_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact boot0_rom_loadU32 hLayout 0x14dc8 (by rw [hSz]; omega)
  obtain ⟨v, hAlLut, hMemLut, hVIff⟩ := hLutVal
  obtain ⟨s7, h7, hP7, hR7, hD7, hL7⟩ := step_lw_m2 (v := v) (pc64_rw hP6 (by decide))
    hAlLut hMemLut
    (by decide : boot0FetchDecode 0x6000_593c#32 = some (2, ⟨.LW .a0 ⟨.a0, .int64 0⟩⟩))
  obtain ⟨s8, h8, hP8, hR8, hD8, hL8⟩ := step_addi (pc64_rw hP7 (by decide)) (rfl : _ = _)
    (by decide : boot0FetchDecode 0x6000_593e#32 = some (4, ⟨.ADDI .s3 .sp (.int64 1172)⟩))
  obtain ⟨s9, h9, hP9, _, hD9, hL9⟩ := step_beq (pc64_rw hP8 (by decide))
    (by rw [hR8, rget_ne (by decide), hR7, rget_eq (by decide)]) (RegFile.get_x0 _) (by decide)
    (by decide : boot0FetchDecode 0x6000_5942#32 = some (4, ⟨.BEQ .a0 .x0 (.int64 356)⟩))
  have hP : pc32 s9 = if (v == 0#32) then 0x6000_5aa6#32 else 0x6000_5946#32 := by
    unfold pc32; rw [hP9, pc32_pc64]; rfl
  refine ⟨s9, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
      (.step h7 (.step h8 (.step h9 (.refl (cfg := bao1xCfg) s9))))))))),
    by rw [hD9, hD8, hD7, hD6'], by rw [hL9, hL8, hL7, hL6'], ?_, ?_⟩ <;>
  · rw [hP]; cases hc : (v == 0#32)
    · have hNz : ¬(owc82 &&& 1#32 = 0#32) := fun h => (beq_eq_false_iff_ne.mp hc) (hVIff.mpr h)
      simp [hNz]
    · have hZ : owc82 &&& 1#32 = 0#32 := hVIff.mp (beq_iff_eq.mp hc); simp [hZ]

/-- **Gate R5a (`bao1xBoot0_rustEntry_discrim_gate`, `0x6000_5c2a..0x6000_5c2e`):**
Reads `0(spMain + 1320)`: branches to `PC_RUST_ENTRY_OK_GUARD` (`0x6000_5e84`) **iff**
`disc = 0#32`, else falls through to `0x6000_5c32` (`Err` log + fallback). -/
private theorem bao1xBoot0_rustEntry_discrim_gate (env : MmioEnv 32) (st : MmioState 32)
    (spMain disc : BitVec 32) (hAl : isAligned .W32 spMain = true)
    (hPc : st.mach.pc = pc64 PC_RUST_ENTRY_DISCRIM_CHK)
    (hSp : st.mach.data.regs.get .sp = spMain)
    (hDisc : memLoadU32 st.mach.data.dmem (spMain + 1320#32) disc) :
    ∃ s', Boot0Steps env 2 st s' ∧
      s'.mach.data.dmem = st.mach.data.dmem ∧ s'.mmioLog = st.mmioLog ∧
      s'.mach.data.regs.get .sp = spMain ∧
      s'.mach.pc = pc64 (if disc == 0#32 then PC_RUST_ENTRY_OK_GUARD else 0x6000_5c32#32) ∧
      (pc32 s' = PC_RUST_ENTRY_OK_GUARD ↔ disc = 0#32) ∧
      (pc32 s' = 0x6000_5c32#32 ↔ disc ≠ 0#32) := by
  obtain ⟨s1, h1, hP1, hR1, hD1, hL1⟩ := step_lw_m2 (v := disc) hPc
    (by rw [hSp]; exact aligned_add_const hAl (by decide)) (by rw [hSp]; exact hDisc)
    (by decide : boot0FetchDecode 0x6000_5c2a#32 = some (4, ⟨.LW .a0 ⟨.sp, .int64 1320⟩⟩))
  obtain ⟨s2, h2, hP2, hR2, hD2, hL2⟩ := step_beq (pc64_rw hP1 (by decide))
    (by rw [hR1, rget_eq (by decide)]) (RegFile.get_x0 _) (by decide)
    (by decide : boot0FetchDecode 0x6000_5c2e#32 = some (4, ⟨.BEQ .a0 .x0 (.int64 598)⟩))
  have hPcEq : s2.mach.pc = pc64 (if disc == 0#32 then PC_RUST_ENTRY_OK_GUARD
      else 0x6000_5c32#32) := by
    rw [hP2]; cases (disc == 0#32) <;> exact congrArg pc64 (by decide)
  have hP : pc32 s2 = if (disc == 0#32) then PC_RUST_ENTRY_OK_GUARD else 0x6000_5c32#32 := by
    unfold pc32; rw [hPcEq, pc32_pc64]
  refine ⟨s2, .step h1 (.step h2 (.refl (cfg := bao1xCfg) s2)), hD2.trans hD1, hL2.trans hL1,
    by rw [hR2, hR1, rget_ne (by decide), hSp], hPcEq, ?_, ?_⟩ <;>
  · rw [hP]; cases hc : (disc == 0#32) <;>
      simp [beq_iff_eq, beq_eq_false_iff_ne] at hc ⊢ <;> simp [hc, PC_RUST_ENTRY_OK_GUARD]

/-- **Gate R5b (`bao1xBoot0_rustEntry_loopNext_gate`, `0x6000_5d3c..0x6000_5d44`):**
Loops back to `0x6000_5b18` (try next partition in `boot_order`) **iff** `idx ≠ len`, else falls
through to `0x6000_5d48` (`die_no_std`!). -/
private theorem bao1xBoot0_rustEntry_loopNext_gate (env : MmioEnv 32) (st : MmioState 32)
    (spMain idx len : BitVec 32) (hAl : isAligned .W32 spMain = true)
    (hPc : st.mach.pc = pc64 PC_RUST_ENTRY_LOOP_NEXT)
    (hSp : st.mach.data.regs.get .sp = spMain)
    (hIdx : memLoadU32 st.mach.data.dmem (spMain + 696#32) idx)
    (hLen : memLoadU32 st.mach.data.dmem (spMain + 700#32) len) :
    ∃ s', Boot0Steps env 3 st s' ∧
      s'.mach.data.dmem = st.mach.data.dmem ∧ s'.mmioLog = st.mmioLog ∧
      (pc32 s' = 0x6000_5b18#32 ↔ idx ≠ len) ∧
      (pc32 s' = 0x6000_5d48#32 ↔ idx = len) := by
  obtain ⟨s1, h1, hP1, hR1, hD1, hL1⟩ := step_lw_m2 (v := idx) hPc
    (by rw [hSp]; exact aligned_add_const hAl (by decide)) (by rw [hSp]; exact hIdx)
    (by decide : boot0FetchDecode 0x6000_5d3c#32 = some (4, ⟨.LW .a0 ⟨.sp, .int64 696⟩⟩))
  obtain ⟨s2, h2, hP2, hR2, hD2, hL2⟩ := step_lw_m2 (v := len) (pc64_rw hP1 (by decide))
    (by rw [hR1, rget_ne (by decide), hSp]; exact aligned_add_const hAl (by decide))
    (by rw [hD1, hR1, rget_ne (by decide), hSp]; exact hLen)
    (by decide : boot0FetchDecode 0x6000_5d40#32 = some (4, ⟨.LW .a1 ⟨.sp, .int64 700⟩⟩))
  obtain ⟨s3, h3, hP3, _, hD3, hL3⟩ := step_bne (pc64_rw hP2 (by decide))
    (by rw [hR2, rget_eq (by decide)])
    (by rw [hR2, rget_ne (by decide), hR1, rget_eq (by decide)]) (by decide)
    (by decide : boot0FetchDecode 0x6000_5d44#32 = some (4, ⟨.BNE .a1 .a0 (.int64 (-556))⟩))
  have hP : pc32 s3 = if (len != idx) then 0x6000_5b18#32 else 0x6000_5d48#32 := by
    unfold pc32; rw [hP3, pc32_pc64]; rfl
  refine ⟨s3, .step h1 (.step h2 (.step h3 (.refl (cfg := bao1xCfg) s3))),
    by rw [hD3, hD2, hD1], by rw [hL3, hL2, hL1], ?_, ?_⟩ <;>
  · rw [hP]; cases hc : (len != idx)
    · have hE : idx = len := (by simpa [bne_iff_ne] using hc : len = idx).symm; simp [hE]
    · have hN : idx ≠ len := (bne_iff_ne.mp hc).symm; simp [hN]

/-- **Gate R6 (`bao1xBoot0_rustEntry_okGuard_gate`, `0x6000_5e84..0x6000_5e92`):**
Executes `if key != !key_inv { die(); }` on `ValidateImageOkResult` at `spMain + 1320`:
reaches `PC_RUST_ENTRY_ERASE_POLICY` (`0x6000_6368`) with `a0 = keyIdx` and `s1 = keyInv` **iff**
`keyIdx = ~~~keyInv` (else falls through to `0x6000_5e96` `die()`). -/
private theorem bao1xBoot0_rustEntry_okGuard_gate (env : MmioEnv 32) (st : MmioState 32)
    (spMain keyIdx keyInv : BitVec 32)
    (hAl : isAligned .W32 spMain = true)
    (hPc : st.mach.pc = pc64 PC_RUST_ENTRY_OK_GUARD)
    (hSp : st.mach.data.regs.get .sp = spMain)
    (hKey : memLoadU32 st.mach.data.dmem (spMain + 1324#32) keyIdx)
    (hInv : memLoadU32 st.mach.data.dmem (spMain + 1328#32) keyInv) :
    ∃ st', Boot0Steps env 5 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.data.regs.get .sp = spMain ∧
      st'.mach.data.regs.get .a0 = keyIdx ∧ st'.mach.data.regs.get .s1 = keyInv ∧
      st'.mach.pc = pc64 (if keyInv ^^^ keyIdx == 0xFFFF_FFFF#32
                          then PC_RUST_ENTRY_ERASE_POLICY else 0x6000_5e96#32) ∧
      (pc32 st' = PC_RUST_ENTRY_ERASE_POLICY ↔ keyIdx = ~~~keyInv) ∧
      (pc32 st' = 0x6000_5e96#32 ↔ keyIdx ≠ ~~~keyInv) := by
  obtain ⟨s1, h1, hP1, hR1, hD1, hL1⟩ := step_lw_m2 (v := keyIdx) hPc
    (by rw [hSp]; exact aligned_add_const hAl (by decide)) (by rw [hSp]; exact hKey)
    (by decide : boot0FetchDecode 0x6000_5e84#32 = some (4, ⟨.LW .a0 ⟨.sp, .int64 1324⟩⟩))
  obtain ⟨s2, h2, hP2, hR2, hD2, hL2⟩ := step_lw_m2 (v := keyInv) (pc64_rw hP1 (by decide))
    (by rw [hR1, rget_ne (by decide), hSp]; exact aligned_add_const hAl (by decide))
    (by rw [hD1, hR1, rget_ne (by decide), hSp]; exact hInv)
    (by decide : boot0FetchDecode 0x6000_5e88#32 = some (4, ⟨.LW .s1 ⟨.sp, .int64 1328⟩⟩))
  obtain ⟨s3, h3, hP3, hR3, hD3, hL3⟩ := step_xor (pc64_rw hP2 (by decide))
    (by rw [hR2, rget_eq (by decide)])
    (by rw [hR2, rget_ne (by decide), hR1, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_5e8c#32 = some (4, ⟨.XOR .a1 .s1 .a0⟩))
  obtain ⟨s4, h4, hP4, hR4, hD4, hL4⟩ := step_addi (pc64_rw hP3 (by decide)) (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_5e90#32 = some (2, ⟨.ADDI .a2 .x0 (.int64 (-1))⟩))
  obtain ⟨s5, h5, hP5, hR5, hD5, hL5⟩ := step_beq (pc64_rw hP4 (by decide))
    (by rw [hR4, rget_ne (by decide), hR3, rget_eq (by decide)])
    (by rw [hR4, rget_eq (by decide)]; decide : s4.mach.data.regs.get .a2 = 0xFFFF_FFFF#32)
    (by decide)
    (by decide : boot0FetchDecode 0x6000_5e92#32 = some (4, ⟨.BEQ .a1 .a2 (.int64 1238)⟩))
  have hPcEq : s5.mach.pc = pc64 (if keyInv ^^^ keyIdx == 0xFFFF_FFFF#32
      then PC_RUST_ENTRY_ERASE_POLICY else 0x6000_5e96#32) := by
    rw [hP5]; cases (keyInv ^^^ keyIdx == 0xFFFF_FFFF#32) <;> exact congrArg pc64 (by decide)
  have hP : pc32 s5 = if (keyInv ^^^ keyIdx == 0xFFFF_FFFF#32) then PC_RUST_ENTRY_ERASE_POLICY
      else 0x6000_5e96#32 := by unfold pc32; rw [hPcEq, pc32_pc64]
  refine ⟨s5, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.refl (cfg := bao1xCfg) s5))))),
    by rw [hD5, hD4, hD3, hD2, hD1], by rw [hL5, hL4, hL3, hL2, hL1],
    by rw [hR5, hR4, rget_ne (by decide), hR3, rget_ne (by decide), hR2, rget_ne (by decide),
           hR1, rget_ne (by decide), hSp],
    by rw [hR5, hR4, rget_ne (by decide), hR3, rget_ne (by decide), hR2, rget_ne (by decide),
           hR1, rget_eq (by decide)],
    by rw [hR5, hR4, rget_ne (by decide), hR3, rget_ne (by decide), hR2, rget_eq (by decide)],
    hPcEq, ?_, ?_⟩ <;>
  · rw [hP]; cases hc : (keyInv ^^^ keyIdx == 0xFFFF_FFFF#32)
    · have hN : keyIdx ≠ ~~~keyInv := fun h =>
        (beq_eq_false_iff_ne.mp hc) ((xor_eq_neg1_iff keyIdx keyInv).mpr h)
      simp [hN, PC_RUST_ENTRY_ERASE_POLICY]
    · have hE : keyIdx = ~~~keyInv := (xor_eq_neg1_iff keyIdx keyInv).mp (beq_iff_eq.mp hc)
      simp [hE, PC_RUST_ENTRY_ERASE_POLICY]

/-- **Gate R7a (`bao1xBoot0_rustEntry_devKey_gate`, `0x6000_6368..0x6000_6372` + `0x6000_68ea`):**
Loads `s4 := tag` (`1332(sp)`) and `s3 := target` (`1336(sp)`); when `keyIdx = 3`
(`DEVELOPER_KEY_SLOT`), executes `8` steps directly into `PC_ERASE_SECRETS` (`ra = 0x6000_68f8`);
when `keyIdx ≠ 3`, executes `4` steps to `0x6000_6376` (`s4 = tag`, `s3 = target`). -/
private theorem bao1xBoot0_rustEntry_devKey_gate (env : MmioEnv 32) (st : MmioState 32)
    (spMain keyIdx tag target : BitVec 32) (hAl : isAligned .W32 spMain = true)
    (hPc : st.mach.pc = pc64 PC_RUST_ENTRY_ERASE_POLICY)
    (hSp : st.mach.data.regs.get .sp = spMain) (hA0 : st.mach.data.regs.get .a0 = keyIdx)
    (hTag : memLoadU32 st.mach.data.dmem (spMain + 1332#32) tag)
    (hTgt : memLoadU32 st.mach.data.dmem (spMain + 1336#32) target) :
    (keyIdx = BitVec.ofNat 32 DEVELOPER_KEY_SLOT →
      ∃ s', Boot0Steps env 8 st s' ∧ s'.mach.pc = pc64 PC_ERASE_SECRETS ∧
        s'.mach.data.regs.get .ra = 0x6000_68f8#32 ∧
        s'.mach.data.regs.get .s3 = target ∧ s'.mach.data.regs.get .s4 = tag ∧
        s'.mmioLog = st.mmioLog) ∧
    (keyIdx ≠ BitVec.ofNat 32 DEVELOPER_KEY_SLOT →
      ∃ s', Boot0Steps env 4 st s' ∧ pc32 s' = 0x6000_6376#32 ∧
        s'.mach.data.regs.get .s3 = target ∧ s'.mach.data.regs.get .s4 = tag ∧
        s'.mmioLog = st.mmioLog) := by
  have hPre4 : ∃ s4, Boot0Steps env 4 st s4 ∧ s4.mmioLog = st.mmioLog ∧
      s4.mach.data.regs.get .s3 = target ∧ s4.mach.data.regs.get .s4 = tag ∧
      s4.mach.pc = pc64 (if keyIdx == 3#32 then 0x6000_68ea#32 else 0x6000_6376#32) := by
    obtain ⟨s1, h1, hP1, hR1, hD1, hL1⟩ := step_lw_m2 (v := tag) hPc
      (by rw [hSp]; exact aligned_add_const hAl (by decide)) (by rw [hSp]; exact hTag)
      (by decide : boot0FetchDecode 0x6000_6368#32 = some (4, ⟨.LW .s4 ⟨.sp, .int64 1332⟩⟩))
    obtain ⟨s2, h2, hP2, hR2, hD2, hL2⟩ := step_lw_m2 (v := target) (pc64_rw hP1 (by decide))
      (by rw [hR1, rget_ne (by decide), hSp]; exact aligned_add_const hAl (by decide))
      (by rw [hD1, hR1, rget_ne (by decide), hSp]; exact hTgt)
      (by decide : boot0FetchDecode 0x6000_636c#32 = some (4, ⟨.LW .s3 ⟨.sp, .int64 1336⟩⟩))
    obtain ⟨s3, h3, hP3, hR3, _, hL3⟩ := step_addi (pc64_rw hP2 (by decide)) (RegFile.get_x0 _)
      (by decide : boot0FetchDecode 0x6000_6370#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 3)⟩))
    obtain ⟨s4, h4, hP4, hR4, _, hL4⟩ := step_beq (pc64_rw hP3 (by decide))
      (by rw [hR3, rget_ne (by decide), hR2, rget_ne (by decide), hR1, rget_ne (by decide), hA0])
      (by rw [hR3, rget_eq (by decide)]; decide : s3.mach.data.regs.get .a1 = 3#32) (by decide)
      (by decide : boot0FetchDecode 0x6000_6372#32 = some (4, ⟨.BEQ .a0 .a1 (.int64 1400)⟩))
    exact ⟨s4, .step h1 (.step h2 (.step h3 (.step h4 (.refl (cfg := bao1xCfg) s4)))),
      by rw [hL4, hL3, hL2, hL1],
      by rw [hR4, hR3, rget_ne (by decide), hR2, rget_eq (by decide)],
      by rw [hR4, hR3, rget_ne (by decide), hR2, rget_ne (by decide), hR1, rget_eq (by decide)],
      hP4⟩
  constructor
  · intro hDev
    obtain ⟨s4, h4, hL4, hS3, hS4, hP4⟩ := hPre4
    have hEq3 : (keyIdx == 3#32) = true := beq_iff_eq.mpr hDev
    rw [hEq3] at hP4; simp only [↓reduceIte] at hP4
    obtain ⟨s5, h5, hP5, hR5, _, hL5⟩ := step_addi hP4 (rfl : _ = _)
      (by decide : boot0FetchDecode 0x6000_68ea#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1384)⟩))
    obtain ⟨s6, h6, hP6, hR6, _, hL6⟩ := step_addi (pc64_rw hP5 (by decide)) (rfl : _ = _)
      (by decide : boot0FetchDecode 0x6000_68ee#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩))
    obtain ⟨s7, h7, hP7, hR7, _, hL7⟩ := step_auipc (pc64_rw hP6 (by decide))
      (by decide : boot0FetchDecode 0x6000_68f0#32 = some (4, ⟨.AUIPC .ra (.int64 3)⟩))
    obtain ⟨s8, h8, hP8, hR8, _, hL8⟩ := step_jalr (pc64_rw hP7 (by decide))
      (by rw [hR7, rget_eq (by decide)]) (by decide)
      (by decide : boot0FetchDecode 0x6000_68f4#32 = some (4, ⟨.JALR .ra .ra (.int64 (-354))⟩))
    exact ⟨s8, MmioByteSteps.trans h4
      (.step h5 (.step h6 (.step h7 (.step h8 (.refl (cfg := bao1xCfg) s8))))),
      pc64_rw hP8 (by decide), by rw [hR8, rget_eq (by decide)]; decide,
      by rw [hR8, rget_ne (by decide), hR7, rget_ne (by decide), hR6, rget_ne (by decide),
             hR5, rget_ne (by decide), hS3],
      by rw [hR8, rget_ne (by decide), hR7, rget_ne (by decide), hR6, rget_ne (by decide),
             hR5, rget_ne (by decide), hS4],
      by rw [hL8, hL7, hL6, hL5, hL4]⟩
  · intro hNe
    obtain ⟨s4, h4, hL4, hS3, hS4, hP4⟩ := hPre4
    have hF : (keyIdx == 3#32) = false := beq_eq_false_iff_ne.mpr hNe
    rw [hF] at hP4; simp only [Bool.false_eq_true, ↓reduceIte] at hP4
    exact ⟨s4, h4, by unfold pc32; rw [hP4, pc32_pc64], hS3, hS4, hL4⟩

/-- **Gate R7b (`bao1xBoot0_rustEntry_devRedundant_gates`, `0x6000_63ee` & `0x6000_648c`):**
Redundant glitch-hardened developer-key checks in `hardened_erase_policy`:
1. Tag `"dev "` (`0x2076_6564`) at `0x6000_63ee` → `7` steps into `PC_ERASE_SECRETS`,
2. Inverse key `~~~3` (`-4`) at `0x6000_648c` → `6` steps into `PC_ERASE_SECRETS`. -/
private theorem bao1xBoot0_rustEntry_devRedundant_gates (env : MmioEnv 32)
    (st2 st3 : MmioState 32) (tag keyInv : BitVec 32)
    (hPc2 : st2.mach.pc = pc64 PC_RUST_ENTRY_TAG_DEV_CHK) (hS42 : st2.mach.data.regs.get .s4 = tag)
    (hPc3 : st3.mach.pc = pc64 PC_RUST_ENTRY_INV_DEV_CHK)
    (hS13 : st3.mach.data.regs.get .s1 = keyInv) :
    (tag = DEV_TAG_WORD →
      ∃ s', Boot0Steps env 7 st2 s' ∧ s'.mach.pc = pc64 PC_ERASE_SECRETS ∧
        s'.mach.data.regs.get .ra = 0x6000_6408#32 ∧ s'.mmioLog = st2.mmioLog) ∧
    (keyInv = ~~~(BitVec.ofNat 32 DEVELOPER_KEY_SLOT) →
      ∃ s', Boot0Steps env 6 st3 s' ∧ s'.mach.pc = pc64 PC_ERASE_SECRETS ∧
        s'.mach.data.regs.get .ra = 0x6000_64a0#32 ∧ s'.mmioLog = st3.mmioLog) := by
  constructor
  · intro hTagDev
    obtain ⟨s1, h1, hP1, hR1, _, hL1⟩ := step_lui hPc2
      (by decide : boot0FetchDecode 0x6000_63ee#32 = some (4, ⟨.LUI .a0 (.int64 0x20766)⟩))
    obtain ⟨s2, h2, hP2, hR2, _, hL2⟩ := step_addi (pc64_rw hP1 (by decide))
      (by rw [hR1, rget_eq (by decide)])
      (by decide : boot0FetchDecode 0x6000_63f2#32 = some (4, ⟨.ADDI .a0 .a0 (.int64 1380)⟩))
    obtain ⟨s3, h3, hP3, _, _, hL3⟩ := step_bne (pc64_rw hP2 (by decide))
      (by rw [hR2, rget_ne (by decide), hR1, rget_ne (by decide), hS42])
      (by rw [hR2, rget_eq (by decide)]; decide : s2.mach.data.regs.get .a0 = DEV_TAG_WORD)
      (by decide)
      (by decide : boot0FetchDecode 0x6000_63f6#32 = some (4, ⟨.BNE .s4 .a0 (.int64 30)⟩))
    rw [hTagDev] at hP3; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hP3
    obtain ⟨s4, h4, hP4, _, _, hL4⟩ := step_addi (pc64_rw hP3 (by decide)) (rfl : _ = _)
      (by decide : boot0FetchDecode 0x6000_63fa#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1384)⟩))
    obtain ⟨s5, h5, hP5, _, _, hL5⟩ := step_addi (pc64_rw hP4 (by decide)) (rfl : _ = _)
      (by decide : boot0FetchDecode 0x6000_63fe#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩))
    obtain ⟨s6, h6, hP6, hR6, _, hL6⟩ := step_auipc (pc64_rw hP5 (by decide))
      (by decide : boot0FetchDecode 0x6000_6400#32 = some (4, ⟨.AUIPC .ra (.int64 3)⟩))
    obtain ⟨s7, h7, hP7, hR7, _, hL7⟩ := step_jalr (pc64_rw hP6 (by decide))
      (by rw [hR6, rget_eq (by decide)]) (by decide)
      (by decide : boot0FetchDecode 0x6000_6404#32 = some (4, ⟨.JALR .ra .ra (.int64 910)⟩))
    exact ⟨s7, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7
      (.refl (cfg := bao1xCfg) s7))))))),
      pc64_rw hP7 (by decide), by rw [hR7, rget_eq (by decide)]; decide,
      by rw [hL7, hL6, hL5, hL4, hL3, hL2, hL1]⟩
  · intro hInvDev
    obtain ⟨s1, h1, hP1, hR1, _, hL1⟩ := step_addi hPc3 (RegFile.get_x0 _)
      (by decide : boot0FetchDecode 0x6000_648c#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 (-4))⟩))
    obtain ⟨s2, h2, hP2, _, _, hL2⟩ := step_bne (pc64_rw hP1 (by decide))
      (by rw [hR1, rget_ne (by decide), hS13])
      (by rw [hR1, rget_eq (by decide)]; decide :
        s1.mach.data.regs.get .a0 = ~~~(BitVec.ofNat 32 DEVELOPER_KEY_SLOT))
      (by decide)
      (by decide : boot0FetchDecode 0x6000_648e#32 = some (4, ⟨.BNE .s1 .a0 (.int64 30)⟩))
    rw [hInvDev] at hP2; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hP2
    obtain ⟨s3, h3, hP3, _, _, hL3⟩ := step_addi (pc64_rw hP2 (by decide)) (rfl : _ = _)
      (by decide : boot0FetchDecode 0x6000_6492#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1384)⟩))
    obtain ⟨s4, h4, hP4, _, _, hL4⟩ := step_addi (pc64_rw hP3 (by decide)) (rfl : _ = _)
      (by decide : boot0FetchDecode 0x6000_6496#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩))
    obtain ⟨s5, h5, hP5, hR5, _, hL5⟩ := step_auipc (pc64_rw hP4 (by decide))
      (by decide : boot0FetchDecode 0x6000_6498#32 = some (4, ⟨.AUIPC .ra (.int64 3)⟩))
    obtain ⟨s6, h6, hP6, hR6, _, hL6⟩ := step_jalr (pc64_rw hP5 (by decide))
      (by rw [hR5, rget_eq (by decide)]) (by decide)
      (by decide : boot0FetchDecode 0x6000_649c#32 = some (4, ⟨.JALR .ra .ra (.int64 758)⟩))
    exact ⟨s6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
      (.refl (cfg := bao1xCfg) s6)))))),
      pc64_rw hP6 (by decide), by rw [hR6, rget_eq (by decide)]; decide,
      by rw [hL6, hL5, hL4, hL3, hL2, hL1]⟩

/-- **Gate R8 (`bao1xBoot0_rustEntry_skipDisable_and_jumpTo`, `0x6000_6a44..0x6000_6a68`):**
Executes `if use_skipping { disable_clock_skipping(); }` followed directly by
`Boot0CryptoKat.bao1xBoot0_jumpTo_exec`: lands in **`JumpedToBoot1 stEnd target`** (`a0 =
KERNEL_START`, `a1 = 0`, `pc32 = target`) while monotonically extending `st.mmioLog`! -/
theorem bao1xBoot0_rustEntry_skipDisable_and_jumpTo (env : MmioEnv 32) (st : MmioState 32)
    (spMain useSkip target tag : BitVec 32)
    (hTgt : target = BOOT1_START ∨ target = LOADER_START)
    (hAl : isAligned .W32 spMain = true)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_RUST_ENTRY_SKIP_DISABLE)
    (hSp : st.mach.data.regs.get .sp = spMain)
    (hFlag : memLoadU32 st.mach.data.dmem (spMain + 24#32) useSkip)
    (hS3 : st.mach.data.regs.get .s3 = target ^^^ tag)
    (hS4 : st.mach.data.regs.get .s4 = tag) :
    ∃ stEnd, Boot0Steps env (if useSkip = 0#32 then 10 else 13) st stEnd ∧
      JumpedToBoot1 stEnd target ∧ MmioLogExtends st.mmioLog stEnd.mmioLog := by
  obtain ⟨s1, h1, hP1, hR1, hD1, hL1⟩ := step_lw_m2 (v := useSkip) hPc
    (by rw [hSp]; exact aligned_add_const hAl (by decide)) (by rw [hSp]; exact hFlag)
    (by decide : boot0FetchDecode 0x6000_6a44#32 = some (2, ⟨.LW .a0 ⟨.sp, .int64 24⟩⟩))
  obtain ⟨s2, h2, hP2, hR2, hD2, hL2⟩ := step_beq (pc64_rw hP1 (by decide))
    (by rw [hR1, rget_eq (by decide)]) (RegFile.get_x0 _) (by decide)
    (by decide : boot0FetchDecode 0x6000_6a46#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 14)⟩))
  have hS3_2 : s2.mach.data.regs.get .s3 = target ^^^ tag := by
    rw [hR2, hR1, rget_ne (by decide), hS3]
  have hS4_2 : s2.mach.data.regs.get .s4 = tag := by
    rw [hR2, hR1, rget_ne (by decide), hS4]
  have hD2' : s2.mach.data.dmem = st.mach.data.dmem := hD2.trans hD1
  have hL2' : s2.mmioLog = st.mmioLog := hL2.trans hL1
  by_cases hZ : useSkip = 0#32
  · simp only [hZ, ↓reduceIte]
    rw [beq_iff_eq.mpr hZ] at hP2; simp only [↓reduceIte] at hP2
    obtain ⟨stEnd, hJmp, hJumped, hExt⟩ := bao1xBoot0_jumpTo_exec env s2 target tag hTgt
      (pc64_rw hP2 (by decide)) (hD2'.symm ▸ hLayout) hS3_2 hS4_2
    exact ⟨stEnd, .step h1 (.step h2 hJmp), hJumped, hL2' ▸ hExt⟩
  · simp only [hZ, ↓reduceIte]
    rw [beq_eq_false_iff_ne.mpr hZ] at hP2; simp only [Bool.false_eq_true, ↓reduceIte] at hP2
    have hNone : Mem.loadInt st.mach.data.dmem 0x4004_0000#32 4 = none :=
      hLayout.1 0x4004_0000#32 (Or.inl (by decide)) 4 (by decide)
    obtain ⟨s3, h3, hP3, hR3, hD3, hL3⟩ := step_lui (pc64_rw hP2 (by decide))
      (by decide : boot0FetchDecode 0x6000_6a48#32 = some (4, ⟨.LUI .a0 (.int64 0x40040)⟩))
    have hA0_3 : s3.mach.data.regs.get .a0 = 0x4004_0000#32 := by
      rw [hR3, rget_eq (by decide)]; decide
    obtain ⟨s4, h4, hP4, hR4, hD4, hL4⟩ := step_sw_mmio (pc64_rw hP3 (by decide))
      (by rw [hA0_3]; decide) (by rw [hD3, hD2', hA0_3]; simpa using hNone)
      (by decide : boot0FetchDecode 0x6000_6a4c#32 = some (4, ⟨.SW .x0 ⟨.a0, .int64 0⟩⟩))
    obtain ⟨s5, h5, hP5, hR5, hD5, hL5⟩ := step_sw_mmio (pc64_rw hP4 (by decide))
      (by rw [hR4, hA0_3]; decide) (by rw [hD4, hD3, hD2', hR4, hA0_3]; simpa using hNone)
      (by decide : boot0FetchDecode 0x6000_6a50#32 = some (4, ⟨.SW .x0 ⟨.a0, .int64 0⟩⟩))
    have hD5' : s5.mach.data.dmem = st.mach.data.dmem := by rw [hD5, hD4, hD3, hD2']
    have hS3_5 : s5.mach.data.regs.get .s3 = target ^^^ tag := by
      rw [hR5, hR4, hR3, rget_ne (by decide), hS3_2]
    have hS4_5 : s5.mach.data.regs.get .s4 = tag := by
      rw [hR5, hR4, hR3, rget_ne (by decide), hS4_2]
    obtain ⟨stEnd, hJmp, hJumped, hExt⟩ := bao1xBoot0_jumpTo_exec env s5 target tag hTgt
      (pc64_rw hP5 (by decide)) (hD5'.symm ▸ hLayout) hS3_5 hS4_5
    have hPre : Boot0Steps env 5 st s5 :=
      .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.refl (cfg := bao1xCfg) s5)))))
    have hExt5 : MmioLogExtends st.mmioLog s5.mmioLog := MmioByteSteps.log_extends_boot0 hPre
    exact ⟨stEnd, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 hJmp)))),
      hJumped, hExt5.trans hExt⟩

/-- **Gate R9 (`bao1xBoot0_rustEntry_die_trapped`):**
All `4` `die_no_std` 17-copy landing sleds inside `rust_entry` (`0x6000_5a82` self-check 1,
`0x6000_5e60` all-targets-rejected, `0x6000_5ff6` self-check 2, `0x6000_68c6` key-complement
mismatch) are permanently `TrappedInBoot0 env st`! -/
theorem bao1xBoot0_rustEntry_die_trapped (env : MmioEnv 32) (st : MmioState 32)
    (hPc : st.mach.pc = pc64 PC_DIE_SLED_SELF1 ∨ st.mach.pc = pc64 PC_DIE_SLED_EXHAUST ∨
           st.mach.pc = pc64 PC_DIE_SLED_SELF2 ∨ st.mach.pc = pc64 PC_DIE_SLED_KEYINV) :
    TrappedInBoot0 env st := by
  rcases hPc with h | h | h | h
  · exact trappedInBoot0_of_selfLoop (sz := 2) h (by unfold InBoot0Rom PC_DIE_SLED_SELF1; decide)
      (by decide) (by decide)
  · exact trappedInBoot0_of_selfLoop (sz := 2) h (by unfold InBoot0Rom PC_DIE_SLED_EXHAUST; decide)
      (by decide) (by decide)
  · exact trappedInBoot0_of_selfLoop (sz := 2) h (by unfold InBoot0Rom PC_DIE_SLED_SELF2; decide)
      (by decide) (by decide)
  · exact trappedInBoot0_of_selfLoop (sz := 2) h (by unfold InBoot0Rom PC_DIE_SLED_KEYINV; decide)
      (by decide) (by decide)

/-! ## 4. Headline Policy Theorems: Developer-Key Wipe Forcing & End-to-End `rust_entry` Handoff -/

/-- **HEADLINE THEOREM 1 — Developer-Key Wipe-Forcing Theorem
(`bao1xBoot0_rustEntry_devKey_forces_wipe`, `<= std3`):**
Proves directly on `bao1x-boot0.img` under `Boot0Steps` that whenever `ValidateImageOkResult`
yields developer key slot `3` (`DEVELOPER_KEY_SLOT`, tag `"dev "`), entering
`PC_RUST_ENTRY_ERASE_POLICY` (`0x6000_6368`) executes `8` machine steps straight into
`PC_ERASE_SECRETS` (`0x6000_978e`), preserving `s3 = imgBase ^^^ DEV_TAG_WORD` and
`s4 = DEV_TAG_WORD`, and any `EraseSecretsRun` from that call establishes BOTH
**`SecretsWipedStrongSpec`** and **`SecretsWipedSpec`** before `jump_to`.
(For the additional redundant tag `"dev "` / inverse-key `~~~3` checks and the dual
`DEVELOPER_MODE` OWC #85 checks, see `bao1xBoot0_rustEntry_devRedundant_gates` and
`bao1xBoot0_rustEntry_devMode_owc_gates` above.) -/
theorem bao1xBoot0_rustEntry_devKey_forces_wipe (env : MmioEnv 32)
    (stPol stAfterCall stAfterErase : MmioState 32)
    (spMain : BitVec 32) (k : Fin 4) (imgBase : BitVec 32)
    (hAl : isAligned .W32 spMain = true)
    (hPc : stPol.mach.pc = pc64 PC_RUST_ENTRY_ERASE_POLICY)
    (hSp : stPol.mach.data.regs.get .sp = spMain)
    (hA0 : stPol.mach.data.regs.get .a0 = BitVec.ofNat 32 k.val)
    (hOk : ValidateImageOkResult stPol.mach.data.dmem (spMain + 1320#32) k
      (~~~(BitVec.ofNat 32 k.val)) (bao1xBoot0Pubkeys k).tag
      (imgBase ^^^ (bao1xBoot0Pubkeys k).tag))
    (hDev : k.val = DEVELOPER_KEY_SLOT)
    (hSteps : Boot0Steps env 8 stPol stAfterCall)
    (hErase : EraseSecretsRun env stAfterCall stAfterErase) :
    stAfterCall.mach.pc = pc64 PC_ERASE_SECRETS ∧
    stAfterCall.mach.data.regs.get .s3 = imgBase ^^^ DEV_TAG_WORD ∧
    stAfterCall.mach.data.regs.get .s4 = DEV_TAG_WORD ∧
    (∃ N : Nat, Boot0Steps env N stPol stAfterErase) ∧
    SecretsWipedStrongSpec stAfterErase.mmioLog ∧
    SecretsWipedSpec stAfterErase.mmioLog := by
  have hSites := bao1xBoot0_rustEntry_sites_exact
  have hTagDev : (bao1xBoot0Pubkeys k).tag = DEV_TAG_WORD :=
    (hSites.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k).mpr hDev
  have hTagM : memLoadU32 stPol.mach.data.dmem (spMain + 1332#32) (bao1xBoot0Pubkeys k).tag := by
    rw [show spMain + 1332#32 = spMain + 1320#32 + 12#32 from
      (bv32_add_assoc_const spMain 1320#32 12#32).symm]
    exact hOk.tagWord
  have hTgtM : memLoadU32 stPol.mach.data.dmem (spMain + 1336#32)
      (imgBase ^^^ (bao1xBoot0Pubkeys k).tag) := by
    rw [show spMain + 1336#32 = spMain + 1320#32 + 16#32 from
      (bv32_add_assoc_const spMain 1320#32 16#32).symm]
    exact hOk.targetVal
  have hPol := bao1xBoot0_rustEntry_devKey_gate env stPol spMain (BitVec.ofNat 32 k.val)
    (bao1xBoot0Pubkeys k).tag (imgBase ^^^ (bao1xBoot0Pubkeys k).tag) hAl hPc hSp hA0 hTagM hTgtM
  obtain ⟨sCall', hSteps', hCallPc, _, hS3, hS4, _⟩ := hPol.1 (by rw [hDev])
  have hEq := MmioByteSteps.deterministic hSteps hSteps'
  obtain ⟨⟨nE, hESteps⟩, hStrong, hWeak, _, _⟩ :=
    bao1xBoot0_erase_secrets_sound env stAfterCall stAfterErase hErase
  exact ⟨hEq ▸ hCallPc, by rw [hEq, hS3, hTagDev], by rw [hEq, hS4, hTagDev],
    ⟨8 + nE, MmioByteSteps.trans hSteps hESteps⟩, hStrong, hWeak⟩

/-- **HEADLINE THEOREM 2 — End-to-End `rust_entry` Boot Decision & `jump_to` Handoff Theorem
(`bao1xBoot0_rustEntry_boot_policy`, `<= std3`):**
Composes `Boot0ValidateSound.bao1xBoot0_validate_image_sound`,
`Boot0EraseSecretsProof.bao1xBoot0_erase_secrets_sound`, and `Boot0CryptoKat.bao1xBoot0_jumpTo_exec`
directly on `bao1x-boot0.img` under `Boot0Steps`:
1. **Acceptance & Handoff:** Any `RustEntryBootRun` over `BOOT0_TO_BOOT1` or `BOOT0_TO_ALTBOOT1`
   under trace-specific `SigCheckRunContract env oracle hRun.valRun` yields ONE continuous
   `Boot0Steps env N st0 stEnd` trace landing in **`JumpedToBoot1 stEnd cfg.imgBase`**
   (`cfg.imgBase ∈ {BOOT1_START, LOADER_START}`, `a0 = KERNEL_START`, `a1 = 0`), with
   `∃ k : Fin 4, ImageAcceptedUnderKey oracle dmem0 cfg.imgBase hdr k` (`KeyNotRevoked dmem0 k`,
   valid header/FC/tag/pubkey/sig), AND whenever `k.val = DEVELOPER_KEY_SLOT`,
   **`SecretsWipedStrongSpec stEnd.mmioLog ∧ SecretsWipedSpec stEnd.mmioLog`**!
2. **Rejection & Trap (Unconditional):** Any `RustEntryRejectRun` where both `boot_order`
   configurations fail executes the exact fallback retry (`0x6000_5d3c → 0x6000_5b18`) and
   exhaustion trap (`0x6000_5d3c → 0x6000_5d48 → die_no_std 0x6000_5e60`), yielding a continuous
   `Boot0Steps` trace into permanent **`TrappedInBoot0 env stTrap`**! -/
theorem bao1xBoot0_rustEntry_boot_policy
    (env : MmioEnv 32) (oracle : SigCheckOracle) :
    (∀ (cfg : Boot0SecConfig) (hdr : SigBlockHeader) (spMain spVal : BitVec 32)
       (dmem0 : Mem 32) (st0 stEnd : MmioState 32)
       (hRun : RustEntryBootRun env cfg hdr spMain spVal dmem0 st0 stEnd),
       SigCheckRunContract env oracle hRun.valRun →
       (∃ N : Nat, Boot0Steps env N st0 stEnd) ∧
       JumpedToBoot1 stEnd cfg.imgBase ∧
       ∃ k : Fin 4,
         ImageAcceptedUnderKey oracle dmem0 cfg.imgBase hdr k ∧
         (k.val = DEVELOPER_KEY_SLOT →
           SecretsWipedStrongSpec stEnd.mmioLog ∧ SecretsWipedSpec stEnd.mmioLog)) ∧
    (∀ (spMain : BitVec 32) (st0 stTrap : MmioState 32)
       (hRej : RustEntryRejectRun env spMain st0 stTrap),
       (∃ N : Nat, Boot0Steps env N st0 stTrap) ∧
       pc32 hRej.stAfterChk0 = 0x6000_5c32#32 ∧
       pc32 hRej.stAfterLoop0 = 0x6000_5b18#32 ∧
       pc32 hRej.stAfterChk1 = 0x6000_5c32#32 ∧
       pc32 hRej.stAfterLoop1 = 0x6000_5d48#32 ∧
       TrappedInBoot0 env stTrap) := by
  constructor
  · intro cfg hdr spMain spVal dmem0 st0 stEnd hRun hSigContract
    -- 1. Soundness of `validate_image` (`stValCall →* stValRet`)
    obtain ⟨⟨nVal, hValSteps⟩, k, hAcc, hOkRes, _, _, _, _⟩ :=
      bao1xBoot0_validate_image_sound env oracle cfg hdr spVal (spMain + 1320#32)
        0x6000_5c2a#32 dmem0 hRun.stValCall hRun.stValRet hRun.valRun hSigContract
    have hKeq : k = hRun.valRun.k := by
      have h1 := hOkRes.keyIdx
      have hKVal : (BitVec.ofNat 32 k.val).toNat = k.val := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by decide))
      have h2 := hRun.valRun.hPackS4
      -- Recover `k = hRun.valRun.k` directly from `bao1xBoot0_validate_image_sound`'s `Ok` result
      -- vs `bao1xBoot0_validateImage_ok_packaging` on `hRun.valRun.k`!
      obtain ⟨_, hAccSteps', _, _, hS6Inv⟩ :=
        bao1xBoot0_validateImage_acceptLanding_gate env hRun.valRun.stAcc
          (BitVec.ofNat 32 hRun.valRun.k.val) hRun.valRun.hAccPc hRun.valRun.hAccS0
      have hPackS6' : hRun.valRun.stPack.mach.data.regs.get .s6 =
          ~~~(BitVec.ofNat 32 hRun.valRun.k.val) :=
        hRun.valRun.hPackS6.trans ((MmioByteSteps.deterministic hRun.valRun.hAccSteps hAccSteps') ▸
          hS6Inv)
      obtain ⟨stP', hPS', _, _, hOk2⟩ :=
        bao1xBoot0_validateImage_ok_packaging env hRun.valRun.stPack spVal (spMain + 1320#32)
          cfg.imgBase hRun.valRun.k hRun.valRun.b0 hRun.valRun.b1 hRun.valRun.b2 hRun.valRun.b3
          hRun.valRun.b4 hRun.valRun.Rpack hRun.valRun.hPackLayout hRun.valRun.hPackPc
          hRun.valRun.hPackSp hRun.valRun.hPackS2 hRun.valRun.hPackS4 hPackS6'
          hRun.valRun.hPackS11 (aligned_add_const hRun.valRun.spAl (by decide))
          hRun.valRun.hPackPkBase hRun.valRun.sretAl hRun.valRun.hPackSep hRun.valRun.hPackLens
      have hPEq := MmioByteSteps.deterministic hRun.valRun.hPackSteps hPS'
      have h2' : memLoadU32 hRun.stValRet.mach.data.dmem (spMain + 1320#32 + 4#32)
          (BitVec.ofNat 32 hRun.valRun.k.val) := by
        rw [hRun.valRun.hRetDmem, hPEq]; exact hOk2.keyIdx
      have hEqNat := Option.some.inj (h1.symm.trans h2')
      have hRKVal : (BitVec.ofNat 32 hRun.valRun.k.val).toNat = hRun.valRun.k.val := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hRun.valRun.k.isLt (by decide))
      exact Fin.ext (by omega)
    have hKValEq : hRun.valRun.k.val = k.val := congrArg Fin.val hKeq.symm
    -- 2. Discriminant gate (`0x6000_5c2a`: `disc = 0` → `0x6000_5e84`)
    obtain ⟨sD', hDSteps', hDDmem, _, hDSp, hDPc, _, _⟩ :=
      bao1xBoot0_rustEntry_discrim_gate env hRun.stValRet spMain 0#32 hRun.spMainAl
        hRun.valRun.retPcEq hRun.hValRetSp hOkRes.discrim
    have hDEq := MmioByteSteps.deterministic hRun.hDiscSteps hDSteps'
    have hAfterDiscPc : hRun.stAfterDisc.mach.pc = pc64 PC_RUST_ENTRY_OK_GUARD := by
      rw [hDEq, hDPc]; exact congrArg pc64 (by decide)
    -- 3. Anti-glitch complement guard (`0x6000_5e84`: `k = ~~~(~~~k)` → `0x6000_6368`)
    have hAfterDiscDmem : hRun.stAfterDisc.mach.data.dmem = hRun.stValRet.mach.data.dmem :=
      hDEq ▸ hDDmem
    have hKeyM : memLoadU32 hRun.stAfterDisc.mach.data.dmem (spMain + 1324#32)
        (BitVec.ofNat 32 k.val) := by
      rw [hAfterDiscDmem, show spMain + 1324#32 = spMain + 1320#32 + 4#32 from
        (bv32_add_assoc_const spMain 1320#32 4#32).symm]; exact hOkRes.keyIdx
    have hInvM : memLoadU32 hRun.stAfterDisc.mach.data.dmem (spMain + 1328#32)
        (~~~(BitVec.ofNat 32 k.val)) := by
      rw [hAfterDiscDmem, show spMain + 1328#32 = spMain + 1320#32 + 8#32 from
        (bv32_add_assoc_const spMain 1320#32 8#32).symm]; exact hOkRes.keyInv
    obtain ⟨sG', hGSteps', hGDmem, _, hGSp, hGA0, _, hGPc, _, _⟩ :=
      bao1xBoot0_rustEntry_okGuard_gate env hRun.stAfterDisc spMain
        (BitVec.ofNat 32 k.val) (~~~(BitVec.ofNat 32 k.val)) hRun.spMainAl hAfterDiscPc
        (hDEq ▸ hDSp) hKeyM hInvM
    have hGEq := MmioByteSteps.deterministic hRun.hGuardSteps hGSteps'
    have hGuardPc64 : hRun.stAfterGuard.mach.pc = pc64 PC_RUST_ENTRY_ERASE_POLICY := by
      have hNN : BitVec.ofNat 32 k.val = ~~~(~~~(BitVec.ofNat 32 k.val)) :=
        (BitVec.not_not (b := BitVec.ofNat 32 k.val)).symm
      rw [hGEq, hGPc, (xor_eq_neg1_iff _ _).mpr hNN]
      exact congrArg pc64 (by decide)
    -- 4. `hardened_erase_policy` + developer-key wipe forcing + `s3`/`s4` loading
    have hGDmem' : hRun.stAfterGuard.mach.data.dmem = hRun.stValRet.mach.data.dmem :=
      (hGEq ▸ hGDmem).trans hAfterDiscDmem
    have hTagM : memLoadU32 hRun.stAfterGuard.mach.data.dmem (spMain + 1332#32)
        (bao1xBoot0Pubkeys k).tag := by
      rw [hGDmem', show spMain + 1332#32 = spMain + 1320#32 + 12#32 from
        (bv32_add_assoc_const spMain 1320#32 12#32).symm]; exact hOkRes.tagWord
    have hTgtM : memLoadU32 hRun.stAfterGuard.mach.data.dmem (spMain + 1336#32)
        (cfg.imgBase ^^^ (bao1xBoot0Pubkeys k).tag) := by
      rw [hGDmem', show spMain + 1336#32 = spMain + 1320#32 + 16#32 from
        (bv32_add_assoc_const spMain 1320#32 16#32).symm]; exact hOkRes.targetVal
    have hPol := bao1xBoot0_rustEntry_devKey_gate env hRun.stAfterGuard spMain
      (BitVec.ofNat 32 k.val) (bao1xBoot0Pubkeys k).tag
      (cfg.imgBase ^^^ (bao1xBoot0Pubkeys k).tag) hRun.spMainAl hGuardPc64
      (hGEq ▸ hGSp) (hGEq ▸ hGA0) hTagM hTgtM
    have hPolOut :
        (∃ n, Boot0Steps env n hRun.stAfterGuard hRun.stSkip) ∧
        hRun.stAfterDevChk.mach.data.regs.get .s3 = cfg.imgBase ^^^ (bao1xBoot0Pubkeys k).tag ∧
        hRun.stAfterDevChk.mach.data.regs.get .s4 = (bao1xBoot0Pubkeys k).tag ∧
        (k.val = DEVELOPER_KEY_SLOT →
          SecretsWipedStrongSpec hRun.stSkip.mmioLog) := by
      rcases hRun.hPolicyArm with
        ⟨hDev, hDevSteps, stAE, ⟨hErase⟩, ⟨nToSkip, hToSkip⟩⟩ |
        ⟨hNotDev, hNonDevSteps, ⟨nToSkip, hToSkip⟩⟩
      · obtain ⟨sC', hCS', _, _, hS3, hS4, _⟩ := hPol.1 (by rw [← hKValEq, hDev])
        have hCEq := MmioByteSteps.deterministic hDevSteps hCS'
        obtain ⟨⟨nE, hESteps⟩, hStrong, _, _, _⟩ :=
          bao1xBoot0_erase_secrets_sound env hRun.stAfterDevChk stAE hErase
        have hExtSkip := MmioByteSteps.log_extends_boot0 hToSkip
        refine ⟨⟨8 + (nE + nToSkip), MmioByteSteps.trans hDevSteps
            (MmioByteSteps.trans hESteps hToSkip)⟩,
          hCEq ▸ hS3, hCEq ▸ hS4, fun _ =>
          ⟨⟨hasMmioEvent_of_extends hExtSkip hStrong.1.1,
            let ⟨v, hv⟩ := hStrong.1.2.1; ⟨v, hasMmioEvent_of_extends hExtSkip hv⟩,
            let ⟨v, hv⟩ := hStrong.1.2.2.1; ⟨v, hasMmioEvent_of_extends hExtSkip hv⟩,
            let ⟨v, hb, hv⟩ := hStrong.1.2.2.2; ⟨v, hb, hasMmioEvent_of_extends hExtSkip hv⟩⟩,
           hasMmioEvent_of_extends hExtSkip hStrong.2.1,
           hasOrderedMmio_of_extends hExtSkip hStrong.2.2⟩⟩
      · have hBvNe : BitVec.ofNat 32 k.val ≠ BitVec.ofNat 32 DEVELOPER_KEY_SLOT := by
          intro hEq; have hN := congrArg BitVec.toNat hEq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hN
          have hkLt := k.isLt
          have h3 : k.val = DEVELOPER_KEY_SLOT := by simp [DEVELOPER_KEY_SLOT] at hN ⊢; omega
          exact hNotDev (hKValEq.trans h3)
        obtain ⟨sN', hNS', _, hS3, hS4, _⟩ := hPol.2 hBvNe
        have hNEq := MmioByteSteps.deterministic hNonDevSteps hNS'
        exact ⟨⟨4 + nToSkip, MmioByteSteps.trans hNonDevSteps hToSkip⟩,
          hNEq ▸ hS3, hNEq ▸ hS4, fun hDev => absurd (hKValEq.trans hDev) hNotDev⟩
    obtain ⟨⟨nPol, hPolSteps⟩, hS3Dev, hS4Dev, hWipeSkip⟩ := hPolOut
    -- 5. Clock-skipping disable + `jump_to` (`0x6000_6a44..0x6000_6a68`)
    have hTgtValid : cfg.imgBase = BOOT1_START ∨ cfg.imgBase = LOADER_START := by
      rcases hRun.cfgBoot with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨stEnd', hEndSteps', hJumped, hExtEnd⟩ :=
      bao1xBoot0_rustEntry_skipDisable_and_jumpTo env hRun.stSkip spMain hRun.useSkip
        cfg.imgBase (bao1xBoot0Pubkeys k).tag hTgtValid hRun.spMainAl hRun.hSkipLayout
        hRun.hSkipPc hRun.hSkipSp hRun.hSkipFlag (hRun.hSkipS3.trans hS3Dev)
        (hRun.hSkipS4.trans hS4Dev)
    have hEndEq := MmioByteSteps.deterministic hRun.hSkipToEnd hEndSteps'
    obtain ⟨n0, h0⟩ := hRun.hToVal
    refine ⟨⟨_, MmioByteSteps.trans h0 (MmioByteSteps.trans hValSteps
      (MmioByteSteps.trans hRun.hDiscSteps (MmioByteSteps.trans hRun.hGuardSteps
      (MmioByteSteps.trans hPolSteps hRun.hSkipToEnd))))⟩,
      hEndEq ▸ hJumped, k, hAcc, fun hDev => ?_⟩
    have hStSkip := hWipeSkip hDev
    have hExtE : MmioLogExtends hRun.stSkip.mmioLog stEnd.mmioLog := hEndEq ▸ hExtEnd
    have hStrongEnd : SecretsWipedStrongSpec stEnd.mmioLog :=
      ⟨⟨hasMmioEvent_of_extends hExtE hStSkip.1.1,
        let ⟨v, hv⟩ := hStSkip.1.2.1; ⟨v, hasMmioEvent_of_extends hExtE hv⟩,
        let ⟨v, hv⟩ := hStSkip.1.2.2.1; ⟨v, hasMmioEvent_of_extends hExtE hv⟩,
        let ⟨v, hb, hv⟩ := hStSkip.1.2.2.2; ⟨v, hb, hasMmioEvent_of_extends hExtE hv⟩⟩,
       hasMmioEvent_of_extends hExtE hStSkip.2.1,
       hasOrderedMmio_of_extends hExtE hStSkip.2.2⟩
    exact ⟨hStrongEnd, secretsWipedSpec_of_strong hStrongEnd⟩
  · intro spMain st0 stTrap hRej
    obtain ⟨sC0, hC0, _, _, _, _, _, hC0Err⟩ :=
      bao1xBoot0_rustEntry_discrim_gate env hRej.stChk0 spMain hRej.disc0
        hRej.spMainAl hRej.hChk0Pc hRej.hChk0Sp hRej.hChk0Disc
    obtain ⟨sL0, hL0, _, _, hL0Retry, _⟩ :=
      bao1xBoot0_rustEntry_loopNext_gate env hRej.stLoop0 spMain 1#32 2#32
        hRej.spMainAl hRej.hLoop0Pc hRej.hLoop0Sp hRej.hLoop0Idx hRej.hLoop0Len
    obtain ⟨sC1, hC1, _, _, _, _, _, hC1Err⟩ :=
      bao1xBoot0_rustEntry_discrim_gate env hRej.stChk1 spMain hRej.disc1
        hRej.spMainAl hRej.hChk1Pc hRej.hChk1Sp hRej.hChk1Disc
    obtain ⟨sL1, hL1, _, _, _, hL1Exit⟩ :=
      bao1xBoot0_rustEntry_loopNext_gate env hRej.stLoop1 spMain 2#32 2#32
        hRej.spMainAl hRej.hLoop1Pc hRej.hLoop1Sp hRej.hLoop1Idx hRej.hLoop1Len
    obtain ⟨n0, h0⟩ := hRej.hToChk0; obtain ⟨n1, h1⟩ := hRej.hChk0ToLoop0
    obtain ⟨n2, h2⟩ := hRej.hLoop0ToChk1; obtain ⟨n3, h3⟩ := hRej.hChk1ToLoop1
    obtain ⟨n4, h4⟩ := hRej.hLoop1ToTrap
    exact ⟨⟨_, MmioByteSteps.trans h0 (MmioByteSteps.trans hRej.hChk0Steps
        (MmioByteSteps.trans h1 (MmioByteSteps.trans hRej.hLoop0Steps
        (MmioByteSteps.trans h2 (MmioByteSteps.trans hRej.hChk1Steps
        (MmioByteSteps.trans h3 (MmioByteSteps.trans hRej.hLoop1Steps h4)))))))⟩,
      (MmioByteSteps.deterministic hRej.hChk0Steps hC0) ▸ (hC0Err.mpr hRej.hDisc0Nz),
      (MmioByteSteps.deterministic hRej.hLoop0Steps hL0) ▸ (hL0Retry.mpr (by decide)),
      (MmioByteSteps.deterministic hRej.hChk1Steps hC1) ▸ (hC1Err.mpr hRej.hDisc1Nz),
      (MmioByteSteps.deterministic hRej.hLoop1Steps hL1) ▸ (hL1Exit.mpr rfl),
      bao1xBoot0_rustEntry_die_trapped env stTrap (Or.inr (Or.inl hRej.hTrapPc))⟩

/-! ## 5. Axiom Hygiene Audit (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rustEntry_sites_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_rustEntry_sites_exact

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rustEntry_bootOrder_select'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_rustEntry_bootOrder_select

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rustEntry_devKey_forces_wipe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_rustEntry_devKey_forces_wipe

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rustEntry_skipDisable_and_jumpTo'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_rustEntry_skipDisable_and_jumpTo

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rustEntry_boot_policy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_rustEntry_boot_policy

end -- public section

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
