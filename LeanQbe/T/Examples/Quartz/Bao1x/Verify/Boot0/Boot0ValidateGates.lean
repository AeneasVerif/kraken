/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ProofKit

/-!
# Machine-Code Security Gate Proofs for `validate_image` on `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ValidateGates`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom proofs operating directly on the exact
`93,296`-byte `bao1x-boot0.img` binary under `Boot0Steps`
(`Kraken.RISCV.MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START`).

Contains:
1. Landmark PCs, burned-in `.rodata` certificates (`SecurityConfiguration`, `KEY_SLOTS`,
   `ERASE_PROOF`), and memory-read predicates (`memLoadU32`, `memLoadU8`, `MemBytesAt`,
   `MemHasSigHeader`, `ValidateImageOkResult`).
2. Compact linear-term single-instruction `Boot0Step` stepping helpers reusing
   `Kraken.RISCV.RegFile` lemmas (zero `cases r1 <;> cases r2` blowup).
3. Exact machine-code proofs of core `validate_image` gates:
   - Gate 1 (`pk_src.magic`), Gate 2 (`sig.magic`), Gate 3 (`sig.version`),
   - Gate 4a (`function_codes` membership loop),
   - Gate 5b (138-step 5× flushed dual-OWC revocation gate).
   (Remaining branch/jump-table/ARB/Ok-packaging gates, `SigCheckCallContract`, and
   `bao1xBoot0_validate_image_sound` live in `Boot0ValidateSound.lean`.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

/-! ## 1. Landmark PCs, Burned-in `.rodata` Addresses & Memory Predicates -/

@[expose] public section

-- `validate_image` (`0x6000_a44c..0x6000_bee4`) landmark PCs
def PC_VALIDATE_IMAGE_END       : BitVec 32 := 0x6000_bd5e#32
def PC_VALIDATE_IMAGE_RET       : BitVec 32 := 0x6000_a832#32
def PC_VALIDATE_IMAGE_JUMPTABLE : BitVec 32 := 0x6000_b856#32
def PC_SHA512_COMPRESS          : BitVec 32 := 0x6001_3d22#32
def PC_SHA512_FINALIZE          : BitVec 32 := 0x6000_6d02#32
def PC_SHA256_COMPRESS          : BitVec 32 := 0x6001_3ccc#32
def PC_CHACHA_REFILL            : BitVec 32 := 0x6000_8200#32
def PC_RANDOM_DELAY_OUTLINED    : BitVec 32 := 0x6000_be38#32
def PC_UART_WRITE_FMT           : BitVec 32 := 0x6000_7482#32
def PC_HEAP_ALLOC               : BitVec 32 := 0x6001_39c8#32
def PC_HEAP_DEALLOC             : BitVec 32 := 0x6000_750c#32
def PC_VEC_EXTEND               : BitVec 32 := 0x6000_6b2c#32
def PC_STRING_FROM              : BitVec 32 := 0x6000_bd5e#32
def PC_U32_TO_STRING            : BitVec 32 := 0x6000_bdb8#32

-- `erase_secrets` (`0x6000_978e..0x6000_9efe`) & `Coreuser::set` landmark PCs
def PC_ERASE_SECRETS_END        : BitVec 32 := 0x6000_9efe#32
def PC_ERASE_SECRETS_RET        : BitVec 32 := 0x6000_9e7a#32
def PC_COREUSER_SET_RET         : BitVec 32 := 0x6000_81fe#32
def PC_MEMSET_RET               : BitVec 32 := 0x6001_3e5a#32
def PC_MEMCPY_BODY              : BitVec 32 := 0x6001_3e68#32
def PC_MEMCPY_RET               : BitVec 32 := 0x6001_3ef2#32
def PC_SLOTMGR_NEW              : BitVec 32 := 0x6000_788c#32
def PC_SLOTMGR_READ             : BitVec 32 := 0x6000_75f0#32
def PC_SLOTMGR_GET_ACL          : BitVec 32 := 0x6000_76fa#32
def PC_SLOTMGR_READ_UNCHECKED   : BitVec 32 := 0x6000_78a6#32
def PC_SLOTMGR_WRITE            : BitVec 32 := 0x6000_7960#32
def PC_SLOTMGR_SET_ACL          : BitVec 32 := 0x6000_7dc0#32
def PC_VEC_RESIZE_ERASE         : BitVec 32 := 0x6000_749c#32

-- Burned-in `.rodata` addresses in `bao1x-boot0.img`
def ADDR_BOOT0_SELF_CHECK       : BitVec 32 := 0x6001_4da8#32
def ADDR_BOOT0_TO_BOOT1         : BitVec 32 := 0x6001_4dfc#32
def ADDR_BOOT0_TO_ALTBOOT1      : BitVec 32 := 0x6001_4e1c#32
def ADDR_KEY_SLOTS              : BitVec 32 := 0x6001_5a80#32
def ADDR_ERASE_PROOF            : BitVec 32 := 0x6001_5ae0#32

/-- Unpacked `SecurityConfiguration` passed in `a1` to `validate_image`. -/
structure Boot0SecConfig where
  fcPtr   : BitVec 32
  fcLen   : BitVec 32
  imgBase : BitVec 32
  pkSrc   : BitVec 32
  revOwc  : BitVec 32
  deriving DecidableEq, Repr

/-- The 3 burned-in `SecurityConfiguration` descriptors used by `bao1x-boot0.img`. -/
def secCfgBoot0Self : Boot0SecConfig :=
  { fcPtr := 0x6001_4d8c#32, fcLen := 1#32, imgBase := BOOT0_START,
    pkSrc := BOOT0_START, revOwc := BitVec.ofNat 32 OWC_BOOT0_REV_BASE }

def secCfgBoot0ToBoot1 : Boot0SecConfig :=
  { fcPtr := 0x6001_4dbc#32, fcLen := 2#32, imgBase := BOOT1_START,
    pkSrc := BOOT0_START, revOwc := BitVec.ofNat 32 OWC_BOOT0_REV_BASE }

def secCfgBoot0ToAltBoot1 : Boot0SecConfig :=
  { fcPtr := 0x6001_4e10#32, fcLen := 3#32, imgBase := LOADER_START,
    pkSrc := BOOT0_START, revOwc := BitVec.ofNat 32 OWC_BOOT0_REV_BASE }

/-- Byte-slice read predicate (definitionally identical to `Boot0ProofKit.MemReadsBytes`). -/
def MemBytesAt (dmem : Mem 32) (base : BitVec 32) (bs : List UInt8) : Prop :=
  ∀ i < bs.length,
    Mem.loadInt dmem (base + BitVec.ofNat 32 i) 1 = some ((bs.getD i 0).toNat : Int)

/-- Parsed `SignatureInFlash` header stored in `dmem` at `base` (either `imgBase` or `sp+48`). -/
structure MemHasSigHeader (dmem : Mem 32) (base : BitVec 32) (hdr : SigBlockHeader) : Prop where
  signature    : memLoadSig64 dmem (base + 0x04#32) hdr.signature
  aadLen       : memLoadU32 dmem (base + 0x44#32) hdr.aadLen
  version      : memLoadU32 dmem (base + 0x84#32) hdr.version
  magic0       : memLoadU32 dmem (base + 0x88#32) hdr.magic0
  magic1       : memLoadU32 dmem (base + 0x8c#32) hdr.magic1
  signedLen    : memLoadU32 dmem (base + 0x90#32) hdr.signedLen
  functionCode : memLoadU32 dmem (base + 0x94#32) hdr.functionCode
  antiRollback : memLoadU32 dmem (base + 0x98#32) hdr.antiRollback

/-- Return-struct ABI written by `validate_image` into sret pointer `sretPtr` (`s2`):
`0(sretPtr) = 0` (`Ok`), `4(sretPtr) = k`, `8(sretPtr) = kInv`, `12(sretPtr) = tag`,
`16(sretPtr) = target`. -/
structure ValidateImageOkResult (dmem : Mem 32) (sretPtr : BitVec 32)
    (k : Fin 4) (kInv tag target : BitVec 32) : Prop where
  discrim   : memLoadU32 dmem sretPtr 0#32
  keyIdx    : memLoadU32 dmem (sretPtr + 4#32) (BitVec.ofNat 32 k.val)
  keyInv    : memLoadU32 dmem (sretPtr + 8#32) kInv
  tagWord   : memLoadU32 dmem (sretPtr + 12#32) tag
  targetVal : memLoadU32 dmem (sretPtr + 16#32) target

/-- Exact next `MmioState 32` produced by a non-CSR step from `st`. -/
def nextMmio (env : MmioEnv 32) (st : MmioState 32) (regs' : RegFile 32)
    (dmem' : Mem 32) (pc' : BitVec 32) (log' : List (MmioEvent 32)) : MmioState 32 :=
  { mach := ⟨{ regs := regs', dmem := dmem',
               csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, pc64 pc'⟩
  , mmioLog := log'
  , tick := st.tick + 1 }

/-- Exact 32-bit saturating addition implemented at `0x6000_aaf0..aafa` and `0x6000_ab50..ab5a`. -/
def rvSatAdd32 (acc x : BitVec 32) : BitVec 32 :=
  let sum := x + acc
  let carry := if sum.ult acc then 1#32 else 0#32
  (0#32 - carry) ||| sum

/-- Iterated saturating accumulation of `v` into `acc` (`n` times). -/
def rvSatAddRepeat (v : BitVec 32) : Nat → BitVec 32 → BitVec 32
  | 0, acc     => acc
  | n + 1, acc => rvSatAddRepeat v n (rvSatAdd32 acc v)

/-- Anti-rollback OWC counter index selected by `validate_image` jump table for `fc < 8`. -/
def expectedArbOwc (fc : Fin 8) : Option Nat :=
  match fc.val with
  | 1 => some OWC_BOOT0_ARB
  | 2 | 3 => some OWC_BOOT1_ARB
  | 4 | 5 => some OWC_LOADER_ARB
  | 6 | 7 => some OWC_BAREMETAL_ARB
  | _ => none

end -- @[expose] public section

/-! ## 2. Private Kernel-Safe Stepping & Separation Helpers -/

private theorem pcInImage_boot0_of_dec {pc : BitVec 32} {p : Nat × Instr}
    (hDec : boot0FetchDecode pc = some p) :
    pcInImage BOOT0_START bao1xBoot0Bytes.size (pc64 pc) := by
  unfold boot0FetchDecode fetchDecodeFast at hDec
  split at hDec
  · rename_i hCond
    unfold pcInImage
    rw [pc64_toUInt64_toNat, bao1xBoot0Bytes_size]
    have hSz : bao1xBoot0Size = 93296 := rfl
    rw [hSz] at hCond
    exact ⟨by decide, hCond.1, hCond.2.1⟩
  · cases hDec

private theorem pc64_add_nat' (a : BitVec 32) (sz : Nat) :
    Int64.ofBitVec (((pc64 a).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64) =
      pc64 (a + BitVec.ofNat 32 sz) := by
  rw [pc32_pc64]; rfl

private theorem pc64_add_i64_w32 (a : BitVec 32) (imm : Int64) :
    (pc64 a + imm).toBitVec.setWidth 32 = a + imm.toBitVec.setWidth 32 := by
  unfold pc64
  apply BitVec.eq_of_toNat_eq
  change ((a.setWidth 64 + imm.toBitVec).setWidth 32).toNat =
    (a + imm.toBitVec.setWidth 32).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have h1 := a.isLt
  have h2 : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))
  rw [h2, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod, Nat.mod_eq_of_lt h1]

private theorem req_access_mmio (env : MmioEnv 32) (orig : MachineState 32) (tick : Nat)
    (log : List (MmioEvent 32))
    (access : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32) {uCause : Nat}
    (hAcc : ∀ span ok, evalEffectsMmio bao1xCfg.priv env orig tick log (access span ok) uCause =
      evalEffectsMmio bao1xCfg.priv env orig tick log (ok ()) uCause)
    (addr bytes : BitVec 32) (ok : Unit → Effects 32) :
    evalEffectsMmio bao1xCfg.priv env orig tick log
        (Kraken.require_access access addr bytes ok) uCause =
      evalEffectsMmio bao1xCfg.priv env orig tick log (ok ()) uCause := by
  unfold Kraken.require_access; dsimp only; split
  · exact hAcc _ _
  · rw [hAcc, hAcc]

private theorem bv32_sext (x : BitVec 32) : x.signExtend 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_zext (x : BitVec 32) : x.zeroExtend 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_w32 (x : BitVec 32) : x.setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_ofInt_nat (x : BitVec 32) : BitVec.ofInt 32 (x.toNat : Int) = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; have := x.isLt; omega

private theorem bv8_ofInt_nat (x : BitVec 8) : BitVec.ofInt 8 (x.toNat : Int) = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; have := x.isLt; omega

private theorem mmioStep_mk_gen (img : ByteArray) {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {ins : Instr} {mach' : MachineState 32}
    {log' : List (MmioEvent 32)}
    (hPc : st.mach.pc = pc64 pc)
    (hIn : pcInImage BOOT0_START img.size (pc64 pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ins .done)
    (hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
       pc64 pc⟩ st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 pc⟩ sz ins .done) uCause = some (mach', log')) :
    MmioByteStep bao1xCfg img BOOT0_START env st
      { mach := mach', mmioLog := log', tick := st.tick + 1 } := by
  refine ⟨by rw [hPc]; exact hIn, ?_⟩
  dsimp only
  rw [hPc, hStepB, hEv]

private theorem boot0Step_mk_core {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {ins : Instr} {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ins))
    (hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
       pc64 pc⟩ st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 pc⟩ sz ins .done) uCause = some (mach', log')) :
    Boot0Step env st { mach := mach', mmioLog := log', tick := st.tick + 1 } :=
  mmioStep_mk_gen bao1xBoot0Bytes hPc (pcInImage_boot0_of_dec hDec)
    (stepB_of_boot0FetchDecode hDec) hEv

private theorem step_next {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {ins : Instr}
    (regs' : RegFile 32) (dmem' : Mem 32) (pc' : BitVec 32) (log' : List (MmioEvent 32))
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ins))
    (hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
       pc64 pc⟩ st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 pc⟩ sz ins .done) uCause =
      some (⟨{ regs := regs', dmem := dmem',
               csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
             pc64 pc'⟩, log')) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 pc' ∧ st'.mach.data.regs = regs' ∧
      st'.mach.data.dmem = dmem' ∧ st'.mmioLog = log' :=
  ⟨nextMmio env st regs' dmem' pc' log', boot0Step_mk_core hPc hDec hEv, rfl, rfl, rfl, rfl⟩

private theorem boot0ReadNatLE_byte (off : Nat) :
    ∀ (n i : Nat), i < n →
      ((boot0ReadNatLE off n >>> (8 * i)) % 256) = (boot0ByteAt (off + i)).toNat
  | 0, _, hi => by omega
  | n + 1, 0, _ => by
    unfold boot0ReadNatLE
    simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero]
    have hlt : (boot0ByteAt off).toNat < 256 := (boot0ByteAt off).toBitVec.isLt
    rw [Nat.shiftLeft_eq]; omega
  | n + 1, i + 1, hi => by
    unfold boot0ReadNatLE
    have hlt : (boot0ByteAt off).toNat < 256 := (boot0ByteAt off).toBitVec.isLt
    have hdiv : ((boot0ByteAt off).toNat + (boot0ReadNatLE (off + 1) n <<< 8)) >>>
        (8 * (i + 1)) = (boot0ReadNatLE (off + 1) n) >>> (8 * i) := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (8 * (i + 1)) = 256 * 2 ^ (8 * i) := by
        rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hstep : ((boot0ByteAt off).toNat + boot0ReadNatLE (off + 1) n * 256) / 256 =
          boot0ReadNatLE (off + 1) n := by omega
      exact congrArg (· / 2 ^ (8 * i)) hstep
    rw [hdiv, boot0ReadNatLE_byte (off + 1) n i (by omega), Nat.add_assoc, Nat.add_comm 1 i]

private theorem xor_or_zero_iff (a b c d : BitVec 32) :
    ((a ^^^ b) ||| (c ^^^ d)) = 0#32 ↔ a = b ∧ c = d := by
  constructor
  · intro h
    refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
    · have := congrArg (fun x : BitVec 32 => x.getLsbD i) h
      simp at this; exact this.1
    · have := congrArg (fun x : BitVec 32 => x.getLsbD i) h
      simp at this; exact this.2
  · rintro ⟨rfl, rfl⟩; simp

private theorem magic1_imm_eq :
    ((0x42617 : Int64).toBitVec.setWidth 32 <<< 12) + ((-205 : Int64).toBitVec.setWidth 32) =
      MAGIC_WORD1 := by decide

private theorem magic0_imm_eq :
    ((0x79757 : Int64).toBitVec.setWidth 32 <<< 12) + ((-647 : Int64).toBitVec.setWidth 32) =
      MAGIC_WORD0 := by decide

/-! ## 3. Public `.rodata` Certificates, Determinism & Stepping Primitives -/

public section

/-- **Kernel-checked `SecurityConfiguration` `.rodata` Certificate
(`bao1xBoot0_secConfigs_exact`):**
Verifies all 3 burned-in `SecurityConfiguration` records (`BOOT0_SELF_CHECK`, `BOOT0_TO_BOOT1`,
`BOOT0_TO_ALTBOOT1`) and their allowed `FunctionCode` tables directly in `bao1x-boot0.img`. -/
theorem bao1xBoot0_secConfigs_exact :
    boot0U32At 0x14da8 = secCfgBoot0Self.fcPtr ∧
    boot0U32At 0x14dac = secCfgBoot0Self.fcLen ∧
    boot0U32At 0x14db0 = secCfgBoot0Self.imgBase ∧
    boot0U32At 0x14db4 = secCfgBoot0Self.pkSrc ∧
    boot0U32At 0x14db8 = secCfgBoot0Self.revOwc ∧
    boot0U32At 0x14d8c = 1#32 ∧
    boot0U32At 0x14dfc = secCfgBoot0ToBoot1.fcPtr ∧
    boot0U32At 0x14e00 = secCfgBoot0ToBoot1.fcLen ∧
    boot0U32At 0x14e04 = secCfgBoot0ToBoot1.imgBase ∧
    boot0U32At 0x14e08 = secCfgBoot0ToBoot1.pkSrc ∧
    boot0U32At 0x14e0c = secCfgBoot0ToBoot1.revOwc ∧
    boot0U32At 0x14dbc = 2#32 ∧
    boot0U32At 0x14dc0 = 3#32 ∧
    boot0U32At 0x14e1c = secCfgBoot0ToAltBoot1.fcPtr ∧
    boot0U32At 0x14e20 = secCfgBoot0ToAltBoot1.fcLen ∧
    boot0U32At 0x14e24 = secCfgBoot0ToAltBoot1.imgBase ∧
    boot0U32At 0x14e28 = secCfgBoot0ToAltBoot1.pkSrc ∧
    boot0U32At 0x14e2c = secCfgBoot0ToAltBoot1.revOwc ∧
    boot0U32At 0x14e10 = 2#32 ∧
    boot0U32At 0x14e14 = 3#32 ∧
    boot0U32At 0x14e18 = 6#32 := by
  decide

/-- **Kernel-checked `KEY_SLOTS` & `ERASE_PROOF` `.rodata` Certificate:**
Verifies all 8 `KEY_SLOTS` entries at `0x6001_5a80` carry `rw_perms = 2` (`ReadWrite`), and
`ERASE_PROOF` at `0x6001_5ae0` is slot `0xff`. -/
theorem bao1xBoot0_keySlots_rodata_exact :
    (∀ i : Fin 8, boot0ByteAt (0x15a80 + 12 * i.val + 1) = 2) ∧
    boot0ByteAt 0x15ae0 = 0 ∧
    boot0ByteAt 0x15ae1 = 2 ∧
    boot0U32At 0x15ae4 = 0x0000_00ff#32 := by
  decide

theorem MmioByteSteps.log_extends_boot0 {env : MmioEnv 32} {n : Nat} {s s' : MmioState 32}
    (h : Boot0Steps env n s s') : MmioLogExtends s.mmioLog s'.mmioLog :=
  MmioByteSteps.log_extends h

theorem pc64_rw {st : MmioState 32} {a b : BitVec 32}
    (h : st.mach.pc = pc64 a) (hab : a = b) : st.mach.pc = pc64 b :=
  h.trans (congrArg pc64 hab)

theorem aligned_add_const {base off : BitVec 32}
    (hb : isAligned .W32 base = true) (ho : isAligned .W32 off = true) :
    isAligned .W32 (base + off) = true := by
  simp only [isAligned, beq_iff_eq] at hb ho ⊢
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat hb; have h2 := congrArg BitVec.toNat ho
  simp [BitVec.extractLsb'_toNat] at h1 h2 ⊢; omega

theorem boot0_rom_loadU32 {dmem : Mem 32} (hLayout : Bao1xMmioMemLayout dmem)
    (off : Nat) (hOff : off + 4 ≤ bao1xBoot0Size) :
    memLoadU32 dmem (BOOT0_START + BitVec.ofNat 32 off) (boot0U32At off) :=
  hLayout.2.2.2 off hOff

theorem boot0_rom_loadU8 {dmem : Mem 32} (hLayout : Bao1xMmioMemLayout dmem)
    (off : Nat) (hOff : off < bao1xBoot0Size) :
    memLoadU8 dmem (BOOT0_START + BitVec.ofNat 32 off) (boot0ByteAt off).toBitVec :=
  hLayout.2.1 off hOff

theorem memLoadU32_of_sep {dmem : Mem 32} {addr v : BitVec 32} {R : Mem 32 → Prop}
    (h : dmem =⋆ Eq ((Int.toBytes 4 v.toInt).At addr) ⋆ R) :
    memLoadU32 dmem addr v := by
  unfold memLoadU32
  have h1 := Mem.loadInt_sep (Int.toBytes 4 v.toInt) addr 4 R dmem h
    (Int.toBytes_length 4 v.toInt) (by decide)
  rw [ofBytes_toBytes] at h1
  have hMod : v.toInt.take 32 = (v.toNat : Int) := by
    unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]; have := v.isLt; split <;> omega
  rw [hMod] at h1; exact h1

/-- Any `Bao1xMmioMemLayout dmem` contains all 4 burned-in Ed25519 public keys and tags at
`0x6000_00bc + 36 * k.val`. -/
theorem bao1xBoot0Pubkey_in_layout {dmem : Mem 32} (hLayout : Bao1xMmioMemLayout dmem)
    (k : Fin 4) :
    memLoadPk32 dmem (BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val))
      (bao1xBoot0Pubkeys k).pk ∧
    memLoadU32 dmem (BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val) + 32#32)
      (bao1xBoot0Pubkeys k).tag := by
  have hExact := bao1xBoot0_header_and_pubkeys_exact.2.2.2.2.2.2.2.2.1 k
  have hSz : bao1xBoot0Size = 93296 := rfl
  constructor
  · intro i hi
    have hOff : 0xbc + 36 * k.val + i < bao1xBoot0Size := by rw [hSz]; omega
    have hAddr : BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val) + BitVec.ofNat 32 i =
        BOOT0_START + BitVec.ofNat 32 (0xbc + 36 * k.val + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BOOT0_START]; omega
    rw [hAddr]
    have hPk : (bao1xBoot0Pubkeys k).pk =
        BitVec.ofNat 256 (boot0ReadNatLE (0xbc + 36 * k.val) 32) :=
      (congrArg PubkeySlot.pk hExact).symm
    have hByte : (boot0ByteAt (0xbc + 36 * k.val + i)).toBitVec =
        (bao1xBoot0Pubkeys k).pk.extractLsb' (8 * i) 8 := by
      rw [hPk]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
      have hmod : (boot0ReadNatLE (0xbc + 36 * k.val) 32 % 2 ^ 256) >>> (8 * i) % 2 ^ 8 =
          boot0ReadNatLE (0xbc + 36 * k.val) 32 >>> (8 * i) % 2 ^ 8 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ 256 = 2 ^ (8 * i) * (2 ^ 8 * 2 ^ (248 - 8 * i)) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
      rw [hmod]; exact (boot0ReadNatLE_byte (0xbc + 36 * k.val) 32 i hi).symm
    rw [← hByte]; exact boot0_rom_loadU8 hLayout (0xbc + 36 * k.val + i) hOff
  · have hOff : 0xbc + 36 * k.val + 32 + 4 ≤ bao1xBoot0Size := by rw [hSz]; omega
    have hAddr : BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val) + 32#32 =
        BOOT0_START + BitVec.ofNat 32 (0xbc + 36 * k.val + 32) := by
      apply BitVec.eq_of_toNat_eq; simp [BOOT0_START]; omega
    rw [hAddr]
    have hTag : boot0U32At (0xbc + 36 * k.val + 32) = (bao1xBoot0Pubkeys k).tag :=
      congrArg PubkeySlot.tag hExact
    rw [← hTag]; exact boot0_rom_loadU32 hLayout (0xbc + 36 * k.val + 32) hOff

/-- Burned-in 4-byte tag bytes of pubkey slot `k` reassemble to `(bao1xBoot0Pubkeys k).tag`. -/
theorem bao1xBoot0Pubkey_tag_bytes {dmem : Mem 32} (hLayout : Bao1xMmioMemLayout dmem)
    (k : Fin 4) :
    let base := BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val)
    let b0 := (boot0ByteAt (0xbc + 36 * k.val + 32)).toBitVec
    let b1 := (boot0ByteAt (0xbc + 36 * k.val + 33)).toBitVec
    let b2 := (boot0ByteAt (0xbc + 36 * k.val + 34)).toBitVec
    let b3 := (boot0ByteAt (0xbc + 36 * k.val + 35)).toBitVec
    memLoadU8 dmem (base + 32#32) b0 ∧ memLoadU8 dmem (base + 33#32) b1 ∧
    memLoadU8 dmem (base + 34#32) b2 ∧ memLoadU8 dmem (base + 35#32) b3 ∧
    (((b1.zeroExtend 32 <<< 8) ||| b0.zeroExtend 32) |||
     ((b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24))) = (bao1xBoot0Pubkeys k).tag := by
  have hSz : bao1xBoot0Size = 93296 := rfl
  have hB : ∀ j : Nat, j < 4 →
      memLoadU8 dmem (BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val) +
        BitVec.ofNat 32 (32 + j)) (boot0ByteAt (0xbc + 36 * k.val + (32 + j))).toBitVec := by
    intro j hj
    have hA : BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val) + BitVec.ofNat 32 (32 + j) =
        BOOT0_START + BitVec.ofNat 32 (0xbc + 36 * k.val + (32 + j)) := by
      apply BitVec.eq_of_toNat_eq; simp [BOOT0_START]; omega
    rw [hA]; exact boot0_rom_loadU8 hLayout _ (by rw [hSz]; omega)
  refine ⟨hB 0 (by decide), hB 1 (by decide), hB 2 (by decide), hB 3 (by decide), ?_⟩
  rcases k with ⟨kv, hkv⟩
  have : ∀ j : Fin 4,
      let b0 := (boot0ByteAt (0xbc + 36 * j.val + 32)).toBitVec
      let b1 := (boot0ByteAt (0xbc + 36 * j.val + 33)).toBitVec
      let b2 := (boot0ByteAt (0xbc + 36 * j.val + 34)).toBitVec
      let b3 := (boot0ByteAt (0xbc + 36 * j.val + 35)).toBitVec
      (((b1.zeroExtend 32 <<< 8) ||| b0.zeroExtend 32) |||
       ((b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24))) =
        (bao1xBoot0Pubkeys j).tag := by decide
  exact this ⟨kv, hkv⟩

/-- Direct `Boot0Step` constructors returning existential opaque states (linear term size). -/
theorem step_lui {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LUI rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [bv32_sext, pc64_add_nat'])

theorem step_auipc {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.AUIPC rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + ((imm.toBitVec.setWidth 32) <<< 12)) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [pc64_add_nat', pc32_pc64, bv32_sext])

theorem step_addi {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (h1 : st.mach.data.regs.get rs1 = v1)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ADDI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 + imm.toBitVec.setWidth 32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [h1, pc64_add_nat'])

theorem step_xori {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (h1 : st.mach.data.regs.get rs1 = v1)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.XORI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 ^^^ imm.toBitVec.setWidth 32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [h1, pc64_add_nat'])

theorem step_ori {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (h1 : st.mach.data.regs.get rs1 = v1)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ORI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 ||| imm.toBitVec.setWidth 32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [h1, pc64_add_nat'])

theorem step_andi {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (h1 : st.mach.data.regs.get rs1 = v1)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ANDI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 &&& imm.toBitVec.setWidth 32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [h1, pc64_add_nat'])

theorem step_slli {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {sh : Nat} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (hSh : sh < 32) (h1 : st.mach.data.regs.get rs1 = v1)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SLLI rd rs1 sh⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 <<< sh) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
    rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]; rw [h1, pc64_add_nat'])

theorem step_add {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ADD rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 + v2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat'])

theorem step_sub {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SUB rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 - v2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat'])

theorem step_xor {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.XOR rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 ^^^ v2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat'])

theorem step_or {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.OR rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 ||| v2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat'])

theorem step_sltu {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SLTU rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (if v1.ult v2 then 1#32 else 0#32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat'])

theorem step_mul {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.MUL rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 * v2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat'])

theorem step_fence_i {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    (hPc : st.mach.pc = pc64 pc) (hDec : boot0FetchDecode pc = some (sz, ⟨.FENCE_I⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [pc64_add_nat'])

theorem step_cflush {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    (hPc : st.mach.pc = pc64 pc) (hDec : boot0FetchDecode pc = some (sz, ⟨.CFLUSH_D_L1⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [pc64_add_nat'])

theorem step_jal {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JAL rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + imm.toBitVec.setWidth 32) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
    rw [pc64_add_nat', pc32_pc64, pc64_add_i64_w32]; simp only [hAl, ↓reduceIte]; rfl)

theorem step_jalr {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (h1 : st.mach.data.regs.get rs1 = v1)
    (hAl : ((v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JALR rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 ((v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    have hTgt : (Int64.ofBitVec
        (((v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
        (v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32 := pc32_pc64 _
    have hLnk : (Int64.ofBitVec ((pc + BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32 =
        pc + BitVec.ofNat 32 sz := pc32_pc64 _
    simp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Config.ialign, Xlen.bits,
      bao1xCfg, h1, pc32_pc64, hTgt, hLnk, hAl, ↓reduceIte]; rfl)

theorem step_beq {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs1 rs2 : Reg} {imm : Int64} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (if v1 == v2 then pc + imm.toBitVec.setWidth 32
                          else pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
    dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]; rw [h1, h2]
    cases (v1 == v2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, pc64_add_nat', pc64_add_i64_w32, hAl] <;> rfl)

theorem step_bne {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs1 rs2 : Reg} {imm : Int64} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (if v1 != v2 then pc + imm.toBitVec.setWidth 32
                          else pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
    dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]; rw [h1, h2]
    cases (v1 != v2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, pc64_add_nat', pc64_add_i64_w32, hAl] <;> rfl)

theorem step_blt {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs1 rs2 : Reg} {imm : Int64} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BLT rs1 rs2 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (if v1.slt v2 then pc + imm.toBitVec.setWidth 32
                          else pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
    dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]; rw [h1, h2]
    cases (v1.slt v2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, pc64_add_nat', pc64_add_i64_w32, hAl] <;> rfl)

theorem step_bltu {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs1 rs2 : Reg} {imm : Int64} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BLTU rs1 rs2 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (if v1.ult v2 then pc + imm.toBitVec.setWidth 32
                          else pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
    dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]; rw [h1, h2]
    cases (v1.ult v2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, pc64_add_nat', pc64_add_i64_w32, hAl] <;> rfl)

theorem step_bgeu {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs1 rs2 : Reg} {imm : Int64} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BGEU rs1 rs2 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (if !v1.ult v2 then pc + imm.toBitVec.setWidth 32
                          else pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
    dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]; rw [h1, h2]
    cases (!v1.ult v2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, pc64_add_nat', pc64_add_i64_w32, hAl] <;> rfl)

theorem step_lw_m2 {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {v : BitVec 32} (hPc : st.mach.pc = pc64 pc)
    (hAl : isAligned .W32 (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) = true)
    (hMem : memLoadU32 st.mach.data.dmem
      (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) v)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd ⟨rs1, .int64 imm⟩⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd v ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.load
      MachineData.setReg MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
      MemWidth.bytes]
    simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [req_access_mmio _ _ _ _ .require_read_access (fun _ _ => rfl)]
    change evalEffectsMmio bao1xCfg.priv env _ st.tick st.mmioLog
      (match Mem.loadInt st.mach.data.dmem
        (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) 4 with | _ => _) uCause = _
    rw [hMem]; dsimp only [evalEffectsMmio, MemWidth.bits]
    rw [bv32_ofInt_nat, bv32_sext, pc64_add_nat'])

theorem step_lbu_m2 {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {b : BitVec 8} (hPc : st.mach.pc = pc64 pc)
    (hMem : memLoadU8 st.mach.data.dmem
      (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) b)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LBU rd ⟨rs1, .int64 imm⟩⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (b.zeroExtend 32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.load
      MachineData.setReg MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
      MemWidth.bytes, isAligned]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [req_access_mmio _ _ _ _ .require_read_access (fun _ _ => rfl)]
    change evalEffectsMmio bao1xCfg.priv env _ st.tick st.mmioLog
      (match Mem.loadInt st.mach.data.dmem
        (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) 1 with | _ => _) uCause = _
    rw [hMem]; dsimp only [evalEffectsMmio, MemWidth.bits]
    rw [bv8_ofInt_nat, pc64_add_nat'])

theorem step_sw_m2 {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs2 rs1 : Reg} {imm : Int64} {oldV : Int} (hPc : st.mach.pc = pc64 pc)
    (hAl : isAligned .W32 (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) = true)
    (hMem : Mem.loadInt st.mach.data.dmem
      (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) 4 = some oldV)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 ⟨rs1, .int64 imm⟩⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem = Mem.storeInt st.mach.data.dmem
        (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) 4
        (st.mach.data.regs.get rs2).toInt ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
      MemWidth.bytes]
    simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [req_access_mmio _ _ _ _ .require_write_access (fun _ _ => rfl)]
    change evalEffectsMmio bao1xCfg.priv env _ st.tick st.mmioLog
      (match Mem.loadInt st.mach.data.dmem
        (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) 4 with | _ => _) uCause = _
    rw [hMem]; dsimp only [evalEffectsMmio]; rw [bv32_w32, pc64_add_nat'])

theorem step_sw_mmio {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs2 rs1 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hAl : isAligned .W32 (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) = true)
    (hNone : Mem.loadInt st.mach.data.dmem
      (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) 4 = none)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 ⟨rs1, .int64 imm⟩⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = .write (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32)
        (st.mach.data.regs.get rs2) 32 :: st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
      MemWidth.bytes]
    simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [req_access_mmio _ _ _ _ .require_write_access (fun _ _ => rfl)]
    change evalEffectsMmio bao1xCfg.priv env _ st.tick st.mmioLog
      (match Mem.loadInt st.mach.data.dmem
        (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) 4 with | _ => _) uCause = _
    rw [hNone]; dsimp only [evalEffectsMmio]; rw [bv32_w32, bv32_zext, pc64_add_nat'])

theorem step_lw_mmio {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hAl : isAligned .W32 (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) = true)
    (hNone : Mem.loadInt st.mach.data.dmem
      (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) 4 = none)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd ⟨rs1, .int64 imm⟩⟩)) :
    let addr := st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32
    let rv := env.mmioRead st.tick addr 32
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd rv ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = .read addr rv 32 :: st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MachineData.load
      MachineData.setReg MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
      MemWidth.bytes]
    simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [req_access_mmio _ _ _ _ .require_read_access (fun _ _ => rfl)]
    change evalEffectsMmio bao1xCfg.priv env _ st.tick st.mmioLog
      (match Mem.loadInt st.mach.data.dmem
        (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) 4 with | _ => _) uCause = _
    rw [hNone]; dsimp only [evalEffectsMmio]; rw [bv32_sext, bv32_zext, pc64_add_nat'])

/-- `rvSatAdd32 acc x = 0#32` iff BOTH `acc = 0#32` AND `x = 0#32`. -/
theorem rvSatAdd32_eq_zero_iff (acc x : BitVec 32) :
    rvSatAdd32 acc x = 0#32 ↔ acc = 0#32 ∧ x = 0#32 := by
  unfold rvSatAdd32; dsimp only
  cases hlt : (x + acc).ult acc with
  | true =>
    simp only [↓reduceIte]
    have hne : (0#32 - 1#32) ||| (x + acc) ≠ 0#32 := by
      intro hz; have h0 := congrArg (fun b : BitVec 32 => b.getLsbD 0) hz; simp at h0
    have hltNat : (x + acc).toNat < acc.toNat := BitVec.ult_iff_toNat_lt.mp hlt
    exact ⟨fun hz => absurd hz hne, fun ⟨h1, h2⟩ => by subst h1; subst h2; simp at hltNat⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.zero_or]
    have hge : acc.toNat ≤ (x + acc).toNat := by
      have hnot : ¬ ((x + acc).toNat < acc.toNat) := fun h => by
        rw [BitVec.ult_iff_toNat_lt.mpr h] at hlt; cases hlt
      omega
    have hNoWrap : x.toNat + acc.toNat < 2 ^ 32 :=
      Decidable.byContradiction fun hWrap => by
        have hle : 2 ^ 32 ≤ x.toNat + acc.toNat := by omega
        have hAdd : (x + acc).toNat = x.toNat + acc.toNat - 2 ^ 32 := by
          rw [BitVec.toNat_add]; have hx := x.isLt; have ha := acc.isLt; omega
        have hx := x.isLt; omega
    constructor
    · intro hz
      have hnat := congrArg BitVec.toNat hz
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hNoWrap] at hnat
      have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
      rw [h0] at hnat
      exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
    · rintro ⟨rfl, rfl⟩; rfl

theorem rvSatAddRepeat_eq_zero_iff (v : BitVec 32) :
    ∀ n acc, rvSatAddRepeat v n acc = 0#32 ↔ acc = 0#32 ∧ (n = 0 ∨ v = 0#32)
  | 0, acc => by simp [rvSatAddRepeat]
  | n + 1, acc => by
    unfold rvSatAddRepeat
    rw [rvSatAddRepeat_eq_zero_iff v n (rvSatAdd32 acc v), rvSatAdd32_eq_zero_iff]
    constructor
    · rintro ⟨⟨ha, hv⟩, _⟩; exact ⟨ha, Or.inr hv⟩
    · rintro ⟨ha, h⟩
      rcases h with h0 | hv
      · omega
      · exact ⟨⟨ha, hv⟩, Or.inr hv⟩

theorem rget_ne {regs : RegFile 32} {r1 r2 : Reg} {v : BitVec 32}
    (h : r1 ≠ r2) : (regs.set r1 v).get r2 = regs.get r2 :=
  RegFile.get_set_of_ne regs h v

theorem rget_eq {regs : RegFile 32} {r : Reg} {v : BitVec 32}
    (h : r ≠ .x0) : (regs.set r v).get r = v :=
  RegFile.get_set_same regs h v

theorem bv32_add_assoc_const (x a b : BitVec 32) : (x + a) + b = x + (a + b) :=
  BitVec.add_assoc x a b

end -- public section (helpers)

/-! ## 4. Exact Machine-Code Security Gates 1–5b inside `validate_image` -/

private theorem magic_branch_iff (m0 m1 : BitVec 32) (pcPass pcFail p : BitVec 32)
    (hNe : pcFail ≠ pcPass)
    (hP : p = if ((m1 ^^^ MAGIC_WORD1) ||| (m0 ^^^ MAGIC_WORD0) != 0#32)
              then pcFail else pcPass) :
    (p = pcPass ↔ m0 = MAGIC_WORD0 ∧ m1 = MAGIC_WORD1) ∧
    (p = pcFail ↔ ¬(m0 = MAGIC_WORD0 ∧ m1 = MAGIC_WORD1)) := by
  rw [hP]
  cases hc : ((m1 ^^^ MAGIC_WORD1) ||| (m0 ^^^ MAGIC_WORD0) != 0#32)
  · have ⟨hm1, hm0⟩ := (xor_or_zero_iff m1 MAGIC_WORD1 m0 MAGIC_WORD0).mp
      (by simpa [bne_iff_ne] using hc)
    simp [hm0, hm1, hNe.symm]
  · have hnot : ¬(m0 = MAGIC_WORD0 ∧ m1 = MAGIC_WORD1) := fun ⟨hm0, hm1⟩ =>
      (bne_iff_ne.mp hc) ((xor_or_zero_iff m1 MAGIC_WORD1 m0 MAGIC_WORD0).mpr ⟨hm1, hm0⟩)
    simp [hnot, hNe]

/-- Unified single iteration of both 5× flushed OWC saturating-add loops
(`0x6000_aaca..0x6000_ab0e` primary and `0x6000_ab2a..0x6000_ab6e` duplicate):
executes `fence.i`, `cflush.d.l1`, 4 NOPs, `c.j +18`, `c.lw rT1, 0(rAddr)`, `c.addi rCnt, -1`,
saturating add into `rAcc`, `c.j +18`, `c.bnez rCnt, -68`. Note `rT2` may alias `rAcc`. -/
private theorem bao1xBoot0_owc_iter (env : MmioEnv 32) (st : MmioState 32)
    (pc0 : BitVec 32) (rAddr rAcc rCnt rT1 rT2 : Reg)
    (addr v acc : BitVec 32) (cnt : Nat)
    (hCnt : 0 < cnt) (hCntLt : cnt ≤ 4)
    (hNe : rAddr ≠ rAcc ∧ rAddr ≠ rCnt ∧ rAddr ≠ rT1 ∧ rAddr ≠ rT2 ∧
           rAcc ≠ rCnt ∧ rAcc ≠ rT1 ∧ rCnt ≠ rT1 ∧ rCnt ≠ rT2 ∧ rT1 ≠ rT2 ∧
           rAcc ≠ .x0 ∧ rCnt ≠ .x0 ∧ rT1 ≠ .x0 ∧ rT2 ≠ .x0)
    (hAlJ : (pc0 + 16#32 + (18 : Int64).toBitVec.setWidth 32).toNat % 2 = 0 ∧
            (pc0 + 50#32 + (18 : Int64).toBitVec.setWidth 32).toNat % 2 = 0 ∧
            (pc0 + 68#32 + (-68 : Int64).toBitVec.setWidth 32).toNat % 2 = 0)
    (hDecs :
      boot0FetchDecode pc0 = some (4, ⟨.FENCE_I⟩) ∧
      boot0FetchDecode (pc0 + 4#32) = some (4, ⟨.CFLUSH_D_L1⟩) ∧
      boot0FetchDecode (pc0 + 8#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
      boot0FetchDecode (pc0 + 10#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
      boot0FetchDecode (pc0 + 12#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
      boot0FetchDecode (pc0 + 14#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
      boot0FetchDecode (pc0 + 16#32) = some (2, ⟨.JAL .x0 (.int64 18)⟩) ∧
      boot0FetchDecode (pc0 + 34#32) = some (2, ⟨.LW rT1 ⟨rAddr, .int64 0⟩⟩) ∧
      boot0FetchDecode (pc0 + 36#32) = some (2, ⟨.ADDI rCnt rCnt (.int64 (-1))⟩) ∧
      boot0FetchDecode (pc0 + 38#32) = some (2, ⟨.ADD rT1 rT1 rAcc⟩) ∧
      boot0FetchDecode (pc0 + 40#32) = some (4, ⟨.SLTU rT2 rT1 rAcc⟩) ∧
      boot0FetchDecode (pc0 + 44#32) = some (4, ⟨.SUB rAcc .x0 rT2⟩) ∧
      boot0FetchDecode (pc0 + 48#32) = some (2, ⟨.OR rAcc rAcc rT1⟩) ∧
      boot0FetchDecode (pc0 + 50#32) = some (2, ⟨.JAL .x0 (.int64 18)⟩) ∧
      boot0FetchDecode (pc0 + 68#32) = some (2, ⟨.BNE rCnt .x0 (.int64 (-68))⟩))
    (hPc : st.mach.pc = pc64 pc0)
    (hAddr : st.mach.data.regs.get rAddr = addr)
    (hAcc : st.mach.data.regs.get rAcc = acc)
    (hCntR : st.mach.data.regs.get rCnt = BitVec.ofNat 32 cnt)
    (hAl : isAligned .W32 addr = true)
    (hMem : memLoadU32 st.mach.data.dmem addr v) :
    ∃ st', Boot0Steps env 15 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (∀ r : Reg, r ≠ rAcc → r ≠ rCnt → r ≠ rT1 → r ≠ rT2 →
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      st'.mach.data.regs.get rAcc = rvSatAdd32 acc v ∧
      st'.mach.data.regs.get rCnt = BitVec.ofNat 32 (cnt - 1) ∧
      st'.mach.pc = pc64 (if cnt - 1 = 0 then pc0 + 70#32 else pc0) := by
  rcases hNe with ⟨hAR, hAC, hAT1, hAT2, hRC, hRT1, hCT1, hCT2, hT12,
    hAcc0, hCnt0, hT10, hT20⟩
  rcases hDecs with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_fence_i hPc d1
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_cflush hPc1 d2
  obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ := step_addi
    (pc64_rw hPc2 (by rw [BitVec.add_assoc]; rfl)) (RegFile.get_x0 _) d3
  obtain ⟨s4, h4, hPc4, hR4, hD4, hL4⟩ := step_addi
    (pc64_rw hPc3 (by rw [BitVec.add_assoc]; rfl)) (RegFile.get_x0 _) d4
  obtain ⟨s5, h5, hPc5, hR5, hD5, hL5⟩ := step_addi
    (pc64_rw hPc4 (by rw [BitVec.add_assoc]; rfl)) (RegFile.get_x0 _) d5
  obtain ⟨s6, h6, hPc6, hR6, hD6, hL6⟩ := step_addi
    (pc64_rw hPc5 (by rw [BitVec.add_assoc]; rfl)) (RegFile.get_x0 _) d6
  obtain ⟨s7, h7, hPc7, hR7, hD7, hL7⟩ := step_jal
    (pc64_rw hPc6 (by rw [BitVec.add_assoc]; rfl)) hAlJ.1 d7
  have hR7' : s7.mach.data.regs = st.mach.data.regs := by
    rw [hR7, RegFile.set_x0, hR6, RegFile.set_x0, hR5, RegFile.set_x0,
        hR4, RegFile.set_x0, hR3, RegFile.set_x0, hR2, hR1]
  have hD7' : s7.mach.data.dmem = st.mach.data.dmem := by rw [hD7, hD6, hD5, hD4, hD3, hD2, hD1]
  have hL7' : s7.mmioLog = st.mmioLog := by rw [hL7, hL6, hL5, hL4, hL3, hL2, hL1]
  have hPc7' : s7.mach.pc = pc64 (pc0 + 34#32) :=
    pc64_rw hPc7 (by rw [BitVec.add_assoc]; congr 1)
  obtain ⟨s8, h8, hPc8, hR8, hD8, hL8⟩ := step_lw_m2 (v := v) hPc7'
    (by rw [hR7', hAddr]; simpa using hAl) (by rw [hD7', hR7', hAddr]; simpa using hMem) d8
  obtain ⟨s9, h9, hPc9, hR9, hD9, hL9⟩ := step_addi
    (pc64_rw hPc8 (by rw [BitVec.add_assoc]; rfl)) (by rw [hR8, rget_ne hCT1.symm, hR7', hCntR]) d9
  obtain ⟨s10, h10, hPc10, hR10, hD10, hL10⟩ := step_add
    (pc64_rw hPc9 (by rw [BitVec.add_assoc]; rfl))
    (by rw [hR9, rget_ne hCT1, hR8, rget_eq hT10])
    (by rw [hR9, rget_ne hRC.symm, hR8, rget_ne hRT1.symm, hR7', hAcc]) d10
  obtain ⟨s11, h11, hPc11, hR11, hD11, hL11⟩ := step_sltu
    (pc64_rw hPc10 (by rw [BitVec.add_assoc]; rfl))
    (by rw [hR10, rget_eq hT10])
    (by rw [hR10, rget_ne hRT1.symm, hR9, rget_ne hRC.symm, hR8, rget_ne hRT1.symm, hR7', hAcc])
    d11
  obtain ⟨s12, h12, hPc12, hR12, hD12, hL12⟩ := step_sub
    (pc64_rw hPc11 (by rw [BitVec.add_assoc]; rfl))
    (RegFile.get_x0 _) (by rw [hR11, rget_eq hT20]) d12
  obtain ⟨s13, h13, hPc13, hR13, hD13, hL13⟩ := step_or
    (pc64_rw hPc12 (by rw [BitVec.add_assoc]; rfl))
    (by rw [hR12, rget_eq hAcc0])
    (by rw [hR12, rget_ne hRT1, hR11, rget_ne hT12.symm, hR10, rget_eq hT10]) d13
  obtain ⟨s14, h14, hPc14, hR14, hD14, hL14⟩ := step_jal
    (pc64_rw hPc13 (by rw [BitVec.add_assoc]; rfl)) hAlJ.2.1 d14
  have hAcc14 : s14.mach.data.regs.get rAcc = rvSatAdd32 acc v := by
    rw [hR14, RegFile.set_x0, hR13, rget_eq hAcc0]; rfl
  have hCnt14 : s14.mach.data.regs.get rCnt = BitVec.ofNat 32 (cnt - 1) := by
    rw [hR14, RegFile.set_x0, hR13, rget_ne hRC, hR12, rget_ne hRC, hR11, rget_ne hCT2.symm,
        hR10, rget_ne hCT1.symm, hR9, rget_eq hCnt0,
        show (-1 : Int64).toBitVec.setWidth 32 = (0xFFFF_FFFF#32 : BitVec 32) by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change (cnt % 2 ^ 32 + 4294967295) % 2 ^ 32 = (cnt - 1) % 2 ^ 32; omega
  have hPc14' : s14.mach.pc = pc64 (pc0 + 68#32) :=
    pc64_rw hPc14 (by rw [BitVec.add_assoc]; congr 1)
  obtain ⟨s15, h15, hPc15, hR15, hD15, hL15⟩ := step_bne hPc14' hCnt14 (RegFile.get_x0 _)
    hAlJ.2.2 d15
  refine ⟨s15,
    .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7 (.step h8 (.step h9
      (.step h10 (.step h11 (.step h12 (.step h13 (.step h14 (.step h15
        (.refl (cfg := bao1xCfg) s15))))))))))))))),
    by rw [hD15, hD14, hD13, hD12, hD11, hD10, hD9, hD8, hD7'],
    by rw [hL15, hL14, hL13, hL12, hL11, hL10, hL9, hL8, hL7'],
    fun r h1r h2r h3r h4r => by
      rw [hR15, hR14, RegFile.set_x0, hR13, rget_ne h1r.symm, hR12, rget_ne h1r.symm,
          hR11, rget_ne h4r.symm, hR10, rget_ne h3r.symm, hR9, rget_ne h2r.symm,
          hR8, rget_ne h3r.symm, hR7'],
    hR15 ▸ hAcc14, hR15 ▸ hCnt14, ?_⟩
  by_cases hz : cnt - 1 = 0
  · simp only [hz, ↓reduceIte] at hPc15 ⊢
    have hZ : (BitVec.ofNat 32 0 != 0#32) = false := by decide
    rw [hZ] at hPc15; simp only [Bool.false_eq_true, ↓reduceIte] at hPc15
    exact pc64_rw hPc15 (by rw [BitVec.add_assoc]; rfl)
  · have hne : (BitVec.ofNat 32 (cnt - 1) != 0#32) = true := by
      rw [bne_iff_ne]; intro h; have hn := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at hn; simp at hn; omega
    simp only [hz, ↓reduceIte]; rw [hne] at hPc15; simp only [↓reduceIte] at hPc15
    exact pc64_rw hPc15 (by
      rw [BitVec.add_assoc, show (68#32 : BitVec 32) + (-68 : Int64).toBitVec.setWidth 32 = 0#32
        by decide, BitVec.add_zero])

/-- 4 consecutive iterations (60 steps) of `bao1xBoot0_owc_iter` from `cnt = 4` down to `0`. -/
private theorem bao1xBoot0_owc_4iters (env : MmioEnv 32) (st : MmioState 32)
    (pc0 : BitVec 32) (rAddr rAcc rCnt rT1 rT2 : Reg) (addr v : BitVec 32)
    (hNe : rAddr ≠ rAcc ∧ rAddr ≠ rCnt ∧ rAddr ≠ rT1 ∧ rAddr ≠ rT2 ∧
           rAcc ≠ rCnt ∧ rAcc ≠ rT1 ∧ rCnt ≠ rT1 ∧ rCnt ≠ rT2 ∧ rT1 ≠ rT2 ∧
           rAcc ≠ .x0 ∧ rCnt ≠ .x0 ∧ rT1 ≠ .x0 ∧ rT2 ≠ .x0)
    (hAlJ : (pc0 + 16#32 + (18 : Int64).toBitVec.setWidth 32).toNat % 2 = 0 ∧
            (pc0 + 50#32 + (18 : Int64).toBitVec.setWidth 32).toNat % 2 = 0 ∧
            (pc0 + 68#32 + (-68 : Int64).toBitVec.setWidth 32).toNat % 2 = 0)
    (hDecs :
      boot0FetchDecode pc0 = some (4, ⟨.FENCE_I⟩) ∧
      boot0FetchDecode (pc0 + 4#32) = some (4, ⟨.CFLUSH_D_L1⟩) ∧
      boot0FetchDecode (pc0 + 8#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
      boot0FetchDecode (pc0 + 10#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
      boot0FetchDecode (pc0 + 12#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
      boot0FetchDecode (pc0 + 14#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
      boot0FetchDecode (pc0 + 16#32) = some (2, ⟨.JAL .x0 (.int64 18)⟩) ∧
      boot0FetchDecode (pc0 + 34#32) = some (2, ⟨.LW rT1 ⟨rAddr, .int64 0⟩⟩) ∧
      boot0FetchDecode (pc0 + 36#32) = some (2, ⟨.ADDI rCnt rCnt (.int64 (-1))⟩) ∧
      boot0FetchDecode (pc0 + 38#32) = some (2, ⟨.ADD rT1 rT1 rAcc⟩) ∧
      boot0FetchDecode (pc0 + 40#32) = some (4, ⟨.SLTU rT2 rT1 rAcc⟩) ∧
      boot0FetchDecode (pc0 + 44#32) = some (4, ⟨.SUB rAcc .x0 rT2⟩) ∧
      boot0FetchDecode (pc0 + 48#32) = some (2, ⟨.OR rAcc rAcc rT1⟩) ∧
      boot0FetchDecode (pc0 + 50#32) = some (2, ⟨.JAL .x0 (.int64 18)⟩) ∧
      boot0FetchDecode (pc0 + 68#32) = some (2, ⟨.BNE rCnt .x0 (.int64 (-68))⟩))
    (hPc : st.mach.pc = pc64 pc0)
    (hAddr : st.mach.data.regs.get rAddr = addr) (hAcc : st.mach.data.regs.get rAcc = v)
    (hCntR : st.mach.data.regs.get rCnt = BitVec.ofNat 32 4)
    (hAl : isAligned .W32 addr = true) (hMem : memLoadU32 st.mach.data.dmem addr v) :
    ∃ st', Boot0Steps env 60 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (∀ r : Reg, r ≠ rAcc → r ≠ rCnt → r ≠ rT1 → r ≠ rT2 →
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      st'.mach.data.regs.get rAcc = rvSatAddRepeat v 4 v ∧
      st'.mach.pc = pc64 (pc0 + 70#32) := by
  have ⟨hAR, hAC, hAT1, hAT2, _⟩ := hNe
  obtain ⟨p1, hp1, hp1D, hp1L, hp1P, hp1A, hp1C, hp1Pc⟩ :=
    bao1xBoot0_owc_iter env st pc0 rAddr rAcc rCnt rT1 rT2 addr v v 4
      (by decide) (by decide) hNe hAlJ hDecs hPc hAddr hAcc hCntR hAl hMem
  have hA1 := (hp1P rAddr hAR hAC hAT1 hAT2).trans hAddr
  obtain ⟨p2, hp2, hp2D, hp2L, hp2P, hp2A, hp2C, hp2Pc⟩ :=
    bao1xBoot0_owc_iter env p1 pc0 rAddr rAcc rCnt rT1 rT2 addr v _ 3
      (by decide) (by decide) hNe hAlJ hDecs hp1Pc hA1 hp1A hp1C hAl (hp1D.symm ▸ hMem)
  have hA2 := (hp2P rAddr hAR hAC hAT1 hAT2).trans hA1
  obtain ⟨p3, hp3, hp3D, hp3L, hp3P, hp3A, hp3C, hp3Pc⟩ :=
    bao1xBoot0_owc_iter env p2 pc0 rAddr rAcc rCnt rT1 rT2 addr v _ 2
      (by decide) (by decide) hNe hAlJ hDecs hp2Pc hA2 hp2A hp2C hAl
      (hp2D.symm ▸ hp1D.symm ▸ hMem)
  have hA3 := (hp3P rAddr hAR hAC hAT1 hAT2).trans hA2
  obtain ⟨p4, hp4, hp4D, hp4L, hp4P, hp4A, _, hp4Pc⟩ :=
    bao1xBoot0_owc_iter env p3 pc0 rAddr rAcc rCnt rT1 rT2 addr v _ 1
      (by decide) (by decide) hNe hAlJ hDecs hp3Pc hA3 hp3A hp3C hAl
      (hp3D.symm ▸ hp2D.symm ▸ hp1D.symm ▸ hMem)
  exact ⟨p4, MmioByteSteps.trans hp1 (MmioByteSteps.trans hp2 (MmioByteSteps.trans hp3 hp4)),
    by rw [hp4D, hp3D, hp2D, hp1D], by rw [hp4L, hp3L, hp2L, hp1L],
    fun r h1 h2 h3 h4 => (hp4P r h1 h2 h3 h4).trans ((hp3P r h1 h2 h3 h4).trans
      ((hp2P r h1 h2 h3 h4).trans (hp1P r h1 h2 h3 h4))), hp4A, hp4Pc⟩

/-- Shared 8-instruction magic-word comparison ALU core
(`lui; addi; xor; lui; addi; xor; or; bne`). -/
private theorem bao1xBoot0_magic_alu_core (env : MmioEnv 32) (st : MmioState 32)
    (pc0 : BitVec 32) (immFail : Int64) (m0 m1 : BitVec 32)
    (hPc : st.mach.pc = pc64 pc0)
    (hA0 : st.mach.data.regs.get .a0 = m1) (hA1 : st.mach.data.regs.get .a1 = m0)
    (hAl : (pc0 + 22#32 + immFail.toBitVec.setWidth 32).toNat % 2 = 0)
    (hNe : pc0 + 22#32 + immFail.toBitVec.setWidth 32 ≠ pc0 + 24#32)
    (hDecs :
      boot0FetchDecode pc0 = some (4, ⟨.LUI .a2 (.int64 0x42617)⟩) ∧
      boot0FetchDecode (pc0 + 4#32) = some (4, ⟨.ADDI .a2 .a2 (.int64 (-205))⟩) ∧
      boot0FetchDecode (pc0 + 8#32) = some (2, ⟨.XOR .a0 .a0 .a2⟩) ∧
      boot0FetchDecode (pc0 + 10#32) = some (4, ⟨.LUI .a2 (.int64 0x79757)⟩) ∧
      boot0FetchDecode (pc0 + 14#32) = some (4, ⟨.ADDI .a2 .a2 (.int64 (-647))⟩) ∧
      boot0FetchDecode (pc0 + 18#32) = some (2, ⟨.XOR .a1 .a1 .a2⟩) ∧
      boot0FetchDecode (pc0 + 20#32) = some (2, ⟨.OR .a0 .a0 .a1⟩) ∧
      boot0FetchDecode (pc0 + 22#32) = some (2, ⟨.BNE .a0 .x0 (.int64 immFail)⟩)) :
    ∃ st', Boot0Steps env 8 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (pc32 st' = pc0 + 24#32 ↔ m0 = MAGIC_WORD0 ∧ m1 = MAGIC_WORD1) ∧
      (pc32 st' = pc0 + 22#32 + immFail.toBitVec.setWidth 32 ↔
        ¬(m0 = MAGIC_WORD0 ∧ m1 = MAGIC_WORD1)) := by
  rcases hDecs with ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lui hPc d1
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_addi hPc1 (by rw [hR1, rget_eq (by decide)]) d2
  obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ := step_xor (pc64_rw hPc2 (by rw [BitVec.add_assoc]; rfl))
    (by rw [hR2, rget_ne (by decide), hR1, rget_ne (by decide), hA0])
    (by rw [hR2, rget_eq (by decide), magic1_imm_eq]) d3
  obtain ⟨s4, h4, hPc4, hR4, hD4, hL4⟩ := step_lui (pc64_rw hPc3 (by rw [BitVec.add_assoc]; rfl)) d4
  obtain ⟨s5, h5, hPc5, hR5, hD5, hL5⟩ := step_addi (pc64_rw hPc4 (by rw [BitVec.add_assoc]; rfl))
    (by rw [hR4, rget_eq (by decide)]) d5
  obtain ⟨s6, h6, hPc6, hR6, hD6, hL6⟩ := step_xor (pc64_rw hPc5 (by rw [BitVec.add_assoc]; rfl))
    (by rw [hR5, rget_ne (by decide), hR4, rget_ne (by decide), hR3, rget_ne (by decide),
            hR2, rget_ne (by decide), hR1, rget_ne (by decide), hA1])
    (by rw [hR5, rget_eq (by decide), magic0_imm_eq]) d6
  obtain ⟨s7, h7, hPc7, hR7, hD7, hL7⟩ := step_or (pc64_rw hPc6 (by rw [BitVec.add_assoc]; rfl))
    (by rw [hR6, rget_ne (by decide), hR5, rget_ne (by decide), hR4, rget_ne (by decide),
            hR3, rget_eq (by decide)]) (by rw [hR6, rget_eq (by decide)]) d7
  obtain ⟨s8, h8, hPc8, _, hD8, hL8⟩ := step_bne (pc64_rw hPc7 (by rw [BitVec.add_assoc]; rfl))
    (by rw [hR7, rget_eq (by decide)]) (RegFile.get_x0 _) hAl d8
  have hBr := magic_branch_iff m0 m1 (pc0 + 24#32)
    (pc0 + 22#32 + immFail.toBitVec.setWidth 32) (pc32 s8) hNe
    (by unfold pc32; rw [hPc8, pc32_pc64]; split
        · rfl
        · rw [BitVec.add_assoc]; rfl)
  exact ⟨s8, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7
      (.step h8 (.refl (cfg := bao1xCfg) s8)))))))),
    by rw [hD8, hD7, hD6, hD5, hD4, hD3, hD2, hD1],
    by rw [hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL1], hBr.1, hBr.2⟩

public section

/-- **Gate 1 (`bao1xBoot0_validateImage_pkMagic_gate`, `0x6000_a588..0x6000_a5b0`):**
Executes all 11 RV32IMAC instructions of `validate_image`'s `pk_src` magic check on
`bao1x-boot0.img` under `Boot0Steps`: reaches `0x6000_a5b0` **iff**
`m0 = MAGIC_WORD0 ∧ m1 = MAGIC_WORD1` (else jumps to `0x6000_a604` `Err`). -/
theorem bao1xBoot0_validateImage_pkMagic_gate (env : MmioEnv 32) (st : MmioState 32)
    (pkSrc m0 m1 : BitVec 32)
    (hPc : st.mach.pc = pc64 0x6000_a588#32) (hS5 : st.mach.data.regs.get .s5 = pkSrc)
    (hNz : pkSrc ≠ 0#32)
    (hAl0 : isAligned .W32 (pkSrc + 136#32) = true)
    (hAl1 : isAligned .W32 (pkSrc + 140#32) = true)
    (hM0 : memLoadU32 st.mach.data.dmem (pkSrc + 136#32) m0)
    (hM1 : memLoadU32 st.mach.data.dmem (pkSrc + 140#32) m1) :
    ∃ st', Boot0Steps env 11 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (pc32 st' = 0x6000_a5b0#32 ↔ m0 = MAGIC_WORD0 ∧ m1 = MAGIC_WORD1) ∧
      (pc32 st' = 0x6000_a604#32 ↔ ¬(m0 = MAGIC_WORD0 ∧ m1 = MAGIC_WORD1)) := by
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_bne hPc hS5 (RegFile.get_x0 _) (by decide)
    (by decide : boot0FetchDecode 0x6000_a588#32 = some (4, ⟨.BNE .s5 .x0 (.int64 8)⟩))
  rw [bne_iff_ne.mpr hNz] at hPc1; simp only [↓reduceIte] at hPc1
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_lw_m2 (v := m1) (pc64_rw hPc1 (by decide))
    (by rw [hR1, hS5]; exact hAl1) (by rw [hD1, hR1, hS5]; exact hM1)
    (by decide : boot0FetchDecode 0x6000_a590#32 = some (4, ⟨.LW .a0 ⟨.s5, .int64 140⟩⟩))
  obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ := step_lw_m2 (v := m0) (pc64_rw hPc2 (by decide))
    (by rw [hR2, rget_ne (by decide), hR1, hS5]; exact hAl0)
    (by rw [hD2, hD1, hR2, rget_ne (by decide), hR1, hS5]; exact hM0)
    (by decide : boot0FetchDecode 0x6000_a594#32 = some (4, ⟨.LW .a1 ⟨.s5, .int64 136⟩⟩))
  obtain ⟨sEnd, hCore, hDC, hLC, hP1, hP2⟩ := bao1xBoot0_magic_alu_core env s3
    0x6000_a598#32 86 m0 m1 (pc64_rw hPc3 (by decide))
    (by rw [hR3, rget_ne (by decide), hR2, rget_eq (by decide)])
    (by rw [hR3, rget_eq (by decide)]) (by decide) (by decide) (by decide)
  exact ⟨sEnd, .step h1 (.step h2 (.step h3 hCore)), by rw [hDC, hD3, hD2, hD1],
    by rw [hLC, hL3, hL2, hL1], hP1, hP2⟩

/-- **Gate 2 (`bao1xBoot0_validateImage_sigMagic_gate`, `0x6000_a692..0x6000_a6ae`):**
Executes all 10 instructions of the incoming `sig.sealed_data.magic` check on `bao1x-boot0.img`
under `Boot0Steps`: reaches `0x6000_a6ae` **iff** `hdr.magic0 = MAGIC_WORD0 ∧ hdr.magic1 =
MAGIC_WORD1` (else jumps to `0x6000_a746` `Err`). -/
theorem bao1xBoot0_validateImage_sigMagic_gate (env : MmioEnv 32) (st : MmioState 32)
    (spVal : BitVec 32) (hdr : SigBlockHeader)
    (hPc : st.mach.pc = pc64 0x6000_a692#32) (hSp : st.mach.data.regs.get .sp = spVal)
    (hAl0 : isAligned .W32 (spVal + 184#32) = true)
    (hAl1 : isAligned .W32 (spVal + 188#32) = true)
    (hSig : MemHasSigHeader st.mach.data.dmem (spVal + 48#32) hdr) :
    ∃ st', Boot0Steps env 10 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (pc32 st' = 0x6000_a6ae#32 ↔ hdr.magic0 = MAGIC_WORD0 ∧ hdr.magic1 = MAGIC_WORD1) ∧
      (pc32 st' = 0x6000_a746#32 ↔ ¬(hdr.magic0 = MAGIC_WORD0 ∧ hdr.magic1 = MAGIC_WORD1)) := by
  have hM0 : memLoadU32 st.mach.data.dmem (spVal + 184#32) hdr.magic0 := by
    rw [show spVal + 184#32 = spVal + 48#32 + 0x88#32 from
      (bv32_add_assoc_const spVal 48#32 0x88#32).symm]
    exact hSig.magic0
  have hM1 : memLoadU32 st.mach.data.dmem (spVal + 188#32) hdr.magic1 := by
    rw [show spVal + 188#32 = spVal + 48#32 + 0x8c#32 from
      (bv32_add_assoc_const spVal 48#32 0x8c#32).symm]
    exact hSig.magic1
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lw_m2 (v := hdr.magic1) hPc
    (by rw [hSp]; exact hAl1) (by rw [hSp]; exact hM1)
    (by decide : boot0FetchDecode 0x6000_a692#32 = some (2, ⟨.LW .a0 ⟨.sp, .int64 188⟩⟩))
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_lw_m2 (v := hdr.magic0) (pc64_rw hPc1 (by decide))
    (by rw [hR1, rget_ne (by decide), hSp]; exact hAl0)
    (by rw [hD1, hR1, rget_ne (by decide), hSp]; exact hM0)
    (by decide : boot0FetchDecode 0x6000_a694#32 = some (2, ⟨.LW .a1 ⟨.sp, .int64 184⟩⟩))
  obtain ⟨sEnd, hCore, hDC, hLC, hP1, hP2⟩ := bao1xBoot0_magic_alu_core env s2
    0x6000_a696#32 154 hdr.magic0 hdr.magic1 (pc64_rw hPc2 (by decide))
    (by rw [hR2, rget_ne (by decide), hR1, rget_eq (by decide)])
    (by rw [hR2, rget_eq (by decide)]) (by decide) (by decide) (by decide)
  exact ⟨sEnd, .step h1 (.step h2 hCore), by rw [hDC, hD2, hD1], by rw [hLC, hL2, hL1], hP1, hP2⟩

/-- **Gate 3 (`bao1xBoot0_validateImage_version_gate`, `0x6000_a6d0..0x6000_a6da`):**
Executes all 3 instructions of `sig.sealed_data.version == BAOCHIP_SIG_VER` on `bao1x-boot0.img`:
reaches `0x6000_a6da` **iff** `hdr.version = BAOCHIP_SIG_VER`, else jumps to `0x6000_a76c`. -/
theorem bao1xBoot0_validateImage_version_gate (env : MmioEnv 32) (st : MmioState 32)
    (spVal : BitVec 32) (hdr : SigBlockHeader)
    (hPc : st.mach.pc = pc64 0x6000_a6d0#32) (hSp : st.mach.data.regs.get .sp = spVal)
    (hAl : isAligned .W32 (spVal + 180#32) = true)
    (hSig : MemHasSigHeader st.mach.data.dmem (spVal + 48#32) hdr) :
    ∃ st', Boot0Steps env 3 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (pc32 st' = 0x6000_a6da#32 ↔ hdr.version = BAOCHIP_SIG_VER) ∧
      (pc32 st' = 0x6000_a76c#32 ↔ hdr.version ≠ BAOCHIP_SIG_VER) := by
  have hVer : memLoadU32 st.mach.data.dmem (spVal + 180#32) hdr.version := by
    rw [show spVal + 180#32 = spVal + 48#32 + 0x84#32 from
      (bv32_add_assoc_const spVal 48#32 0x84#32).symm]
    exact hSig.version
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lw_m2 (v := hdr.version) hPc
    (by rw [hSp]; exact hAl) (by rw [hSp]; exact hVer)
    (by decide : boot0FetchDecode 0x6000_a6d0#32 = some (2, ⟨.LW .a0 ⟨.sp, .int64 180⟩⟩))
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_addi (pc64_rw hPc1 (by decide))
    (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_a6d2#32 = some (4, ⟨.ADDI .a1 .x0 (.int64 256)⟩))
  obtain ⟨s3, h3, hPc3, _, hD3, hL3⟩ := step_bne (pc64_rw hPc2 (by decide))
    (by rw [hR2, rget_ne (by decide), hR1, rget_eq (by decide)])
    (by rw [hR2, rget_eq (by decide)]; decide : s2.mach.data.regs.get .a1 = BAOCHIP_SIG_VER)
    (by decide)
    (by decide : boot0FetchDecode 0x6000_a6d6#32 = some (4, ⟨.BNE .a0 .a1 (.int64 150)⟩))
  have hPc3' : pc32 s3 = if (hdr.version != BAOCHIP_SIG_VER) then 0x6000_a76c#32
      else 0x6000_a6da#32 := by unfold pc32; rw [hPc3, pc32_pc64]; rfl
  refine ⟨s3, .step h1 (.step h2 (.step h3 (.refl (cfg := bao1xCfg) s3))),
    by rw [hD3, hD2, hD1], by rw [hL3, hL2, hL1], ?_, ?_⟩ <;>
  · rw [hPc3']; cases hc : (hdr.version != BAOCHIP_SIG_VER)
    · simp [show hdr.version = BAOCHIP_SIG_VER by simpa [bne_iff_ne] using hc]
    · simp [bne_iff_ne.mp hc]

/-- **Gate 4a — `FunctionCode` Membership Loop (`0x6000_a838..0x6000_a846`):**
Executes the RV32IMAC membership loop on `bao1x-boot0.img` under `Boot0Steps`:
reaches `0x6000_a846` **iff** `∃ j : Fin rem, vals j = fc`; else jumps to `0x6000_a898`. -/
theorem bao1xBoot0_validateImage_funcCode_loop (env : MmioEnv 32) (rem : Nat) :
    ∀ (st : MmioState 32) (ptr fc : BitVec 32) (vals : Fin rem → BitVec 32),
      rem < 16 → st.mach.pc = pc64 0x6000_a838#32 →
      st.mach.data.regs.get .t0 = ptr → st.mach.data.regs.get .a1 = fc →
      st.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * rem) →
      (∀ j : Fin rem, isAligned .W32 (ptr + BitVec.ofNat 32 (4 * j.val)) = true) →
      (∀ j : Fin rem, memLoadU32 st.mach.data.dmem
        (ptr + BitVec.ofNat 32 (4 * j.val)) (vals j)) →
      ∃ n st', Boot0Steps env n st st' ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
        (pc32 st' = 0x6000_a846#32 ↔ ∃ j : Fin rem, vals j = fc) ∧
        (pc32 st' = 0x6000_a898#32 ↔ ∀ j : Fin rem, vals j ≠ fc) ∧
        (∀ m < n, ∀ sm, Boot0Steps env m st sm →
          pc32 sm ≠ 0x6000_a846#32 ∧ pc32 sm ≠ 0x6000_a898#32) := by
  induction rem with
  | zero =>
    intro st ptr fc vals _ hPc _ _ hA4 _ _
    obtain ⟨s1, h1, hPc1, _, hD1, hL1⟩ := step_beq hPc hA4 (RegFile.get_x0 _) (by decide)
      (by decide : boot0FetchDecode 0x6000_a838#32 = some (2, ⟨.BEQ .a4 .x0 (.int64 96)⟩))
    have hZ : (BitVec.ofNat 32 (4 * 0) == 0#32) = true := by decide
    rw [hZ] at hPc1; simp only [↓reduceIte] at hPc1
    refine ⟨1, s1, .step h1 (.refl (cfg := bao1xCfg) s1), hD1, hL1, ?_, ?_, ?_⟩
    · unfold pc32; rw [hPc1, pc32_pc64]
      exact ⟨fun h => absurd h (by decide), fun ⟨⟨_, hj⟩, _⟩ => by omega⟩
    · unfold pc32; rw [hPc1, pc32_pc64]
      exact ⟨fun _ ⟨_, hj⟩ => by omega, fun _ => by decide⟩
    · intro m hm sm hsm
      have hm0 : m = 0 := by omega
      subst hm0; have := mmioSteps_zero_eq hsm; subst this
      unfold pc32; rw [hPc, pc32_pc64]; decide
  | succ rem ih =>
    intro st ptr fc vals hLt hPc hT0 hA1 hA4 hAl hVals
    have hNz : (BitVec.ofNat 32 (4 * (rem + 1)) == 0#32) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have hn := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat] at hn; simp at hn; omega
    obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_beq hPc hA4 (RegFile.get_x0 _) (by decide)
      (by decide : boot0FetchDecode 0x6000_a838#32 = some (2, ⟨.BEQ .a4 .x0 (.int64 96)⟩))
    rw [hNz] at hPc1; simp only [Bool.false_eq_true, ↓reduceIte] at hPc1
    have hAl0 : isAligned .W32 (ptr + 0#32) = true := by simpa using hAl ⟨0, Nat.zero_lt_succ rem⟩
    have hV0 : memLoadU32 st.mach.data.dmem (ptr + 0#32) (vals ⟨0, Nat.zero_lt_succ rem⟩) := by
      simpa using hVals ⟨0, Nat.zero_lt_succ rem⟩
    obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_lw_m2 (v := vals ⟨0, Nat.zero_lt_succ rem⟩)
      (pc64_rw hPc1 (by decide)) (by rw [hR1, hT0]; exact hAl0)
      (by rw [hD1, hR1, hT0]; exact hV0)
      (by decide : boot0FetchDecode 0x6000_a83a#32 = some (4, ⟨.LW .a0 ⟨.t0, .int64 0⟩⟩))
    obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ := step_addi (pc64_rw hPc2 (by decide))
      (by rw [hR2, rget_ne (by decide), hR1, hT0])
      (by decide : boot0FetchDecode 0x6000_a83e#32 = some (2, ⟨.ADDI .t0 .t0 (.int64 4)⟩))
    obtain ⟨s4, h4, hPc4, hR4, hD4, hL4⟩ := step_addi (pc64_rw hPc3 (by decide))
      (by rw [hR3, rget_ne (by decide), hR2, rget_ne (by decide), hR1, hA4])
      (by decide : boot0FetchDecode 0x6000_a840#32 = some (2, ⟨.ADDI .a4 .a4 (.int64 (-4))⟩))
    have hA0s4 : s4.mach.data.regs.get .a0 = vals ⟨0, Nat.zero_lt_succ rem⟩ := by
      rw [hR4, rget_ne (by decide), hR3, rget_ne (by decide), hR2, rget_eq (by decide)]
    have hA1s4 : s4.mach.data.regs.get .a1 = fc := by
      rw [hR4, rget_ne (by decide), hR3, rget_ne (by decide), hR2, rget_ne (by decide), hR1, hA1]
    have hD4' : s4.mach.data.dmem = st.mach.data.dmem := by rw [hD4, hD3, hD2, hD1]
    have hL4' : s4.mmioLog = st.mmioLog := by rw [hL4, hL3, hL2, hL1]
    obtain ⟨s5, h5, hPc5, hR5, hD5, hL5⟩ := step_bne (pc64_rw hPc4 (by decide)) hA0s4 hA1s4
      (by decide)
      (by decide : boot0FetchDecode 0x6000_a842#32 = some (4, ⟨.BNE .a0 .a1 (.int64 (-10))⟩))
    have hPre5 : ∀ m < 5, ∀ sm, Boot0Steps env m st sm →
        pc32 sm ≠ 0x6000_a846#32 ∧ pc32 sm ≠ 0x6000_a898#32 := by
      intro m hm sm hsm
      cases m with
      | zero => have := mmioSteps_zero_eq hsm; subst this; unfold pc32; rw [hPc, pc32_pc64]; decide
      | succ m1 =>
        obtain ⟨x1, hx1, hsm1⟩ := mmioSteps_succ_elim hsm
        have e1 := MmioByteStep.deterministic hx1 h1; subst e1
        cases m1 with
        | zero =>
          have := mmioSteps_zero_eq hsm1; subst this; unfold pc32; rw [hPc1, pc32_pc64]; decide
        | succ m2 =>
          obtain ⟨x2, hx2, hsm2⟩ := mmioSteps_succ_elim hsm1
          have e2 := MmioByteStep.deterministic hx2 h2; subst e2
          cases m2 with
          | zero =>
            have := mmioSteps_zero_eq hsm2; subst this; unfold pc32; rw [hPc2, pc32_pc64]; decide
          | succ m3 =>
            obtain ⟨x3, hx3, hsm3⟩ := mmioSteps_succ_elim hsm2
            have e3 := MmioByteStep.deterministic hx3 h3; subst e3
            cases m3 with
            | zero =>
              have := mmioSteps_zero_eq hsm3; subst this; unfold pc32; rw [hPc3, pc32_pc64]; decide
            | succ m4 =>
              obtain ⟨x4, hx4, hsm4⟩ := mmioSteps_succ_elim hsm3
              have e4 := MmioByteStep.deterministic hx4 h4; subst e4
              have hm4 : m4 = 0 := by omega
              subst hm4; have := mmioSteps_zero_eq hsm4; subst this
              unfold pc32; rw [hPc4, pc32_pc64]; decide
    by_cases hEq : vals ⟨0, Nat.zero_lt_succ rem⟩ = fc
    · rw [hEq] at hPc5; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hPc5
      refine ⟨5, s5, .step h1 (.step h2 (.step h3 (.step h4 (.step h5
        (.refl (cfg := bao1xCfg) s5))))), hD5.trans hD4', hL5.trans hL4', ?_, ?_, hPre5⟩
      · unfold pc32; rw [hPc5, pc32_pc64]
        exact ⟨fun _ => ⟨⟨0, Nat.zero_lt_succ rem⟩, hEq⟩, fun _ => by decide⟩
      · unfold pc32; rw [hPc5, pc32_pc64]
        exact ⟨fun hc => absurd hc (by decide),
               fun hall => absurd hEq (hall ⟨0, Nat.zero_lt_succ rem⟩)⟩
    · rw [bne_iff_ne.mpr hEq] at hPc5; simp only [↓reduceIte] at hPc5
      have hT0' : s5.mach.data.regs.get .t0 = ptr + 4#32 := by
        rw [hR5, hR4, rget_ne (by decide), hR3, rget_eq (by decide)]
        exact congrArg (ptr + ·) (by decide)
      have hA4' : s5.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * rem) := by
        rw [hR5, hR4, rget_eq (by decide),
            show (-4 : Int64).toBitVec.setWidth 32 = (0xFFFF_FFFC#32 : BitVec 32) by decide]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        change (4 * (rem + 1) % 2 ^ 32 + 4294967292) % 2 ^ 32 = 4 * rem % 2 ^ 32; omega
      have hShift : ∀ j : Fin rem, (ptr + 4#32) + BitVec.ofNat 32 (4 * j.val) =
          ptr + BitVec.ofNat 32 (4 * (j.val + 1)) := by
        intro j; rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        change (4 + 4 * j.val % 2 ^ 32) % 2 ^ 32 = 4 * (j.val + 1) % 2 ^ 32; omega
      have hD5' : s5.mach.data.dmem = st.mach.data.dmem := hD5.trans hD4'
      obtain ⟨nRest, stEnd, hRest, hDmem, hLog, hPass, hFail, hPreRest⟩ :=
        ih s5 (ptr + 4#32) fc (fun j => vals ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (by omega)
          (pc64_rw hPc5 (by decide)) hT0' (hR5 ▸ hA1s4) hA4'
          (fun j => hShift j ▸ hAl ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => hD5'.symm ▸ hShift j ▸ hVals ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      refine ⟨nRest + 5, stEnd, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 hRest)))),
        hDmem.trans hD5', hLog.trans (hL5.trans hL4'), ?_, ?_, ?_⟩
      · rw [hPass]
        exact ⟨fun ⟨j, hj⟩ => ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩,
               fun ⟨⟨j, hjLt⟩, hj⟩ => match j, hjLt, hj with
                 | 0, _, hj => absurd hj hEq
                 | j' + 1, hjLt, hj => ⟨⟨j', Nat.lt_of_succ_lt_succ hjLt⟩, hj⟩⟩
      · rw [hFail]
        exact ⟨fun hall ⟨j, hjLt⟩ => match j, hjLt with
                 | 0, _ => hEq
                 | j' + 1, hjLt => hall ⟨j', Nat.lt_of_succ_lt_succ hjLt⟩,
               fun hall j => hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩⟩
      · intro m hm sm hsm
        by_cases hlt5 : m < 5
        · exact hPre5 m hlt5 sm hsm
        · have hmEq : m = (m - 5) + 5 := by omega
          rw [hmEq] at hsm
          obtain ⟨x1, hs1, hsm1⟩ := mmioSteps_succ_elim hsm
          have e1 := MmioByteStep.deterministic hs1 h1; subst e1
          obtain ⟨x2, hs2, hsm2⟩ := mmioSteps_succ_elim hsm1
          have e2 := MmioByteStep.deterministic hs2 h2; subst e2
          obtain ⟨x3, hs3, hsm3⟩ := mmioSteps_succ_elim hsm2
          have e3 := MmioByteStep.deterministic hs3 h3; subst e3
          obtain ⟨x4, hs4, hsm4⟩ := mmioSteps_succ_elim hsm3
          have e4 := MmioByteStep.deterministic hs4 h4; subst e4
          obtain ⟨x5, hs5, hsm5⟩ := mmioSteps_succ_elim hsm4
          have e5 := MmioByteStep.deterministic hs5 h5; subst e5
          exact hPreRest (m - 5) (by omega) sm hsm5

/-- **Gate 5b (`bao1xBoot0_revocation_check_exact`, `0x6000_aa94..0x6000_ab74`):**
**5× Flushed Dual-OWC Revocation Gate verified directly on `bao1x-boot0.img` under `Boot0Steps`!**
Executes all `138` machine instructions of `OneWayCounter::hardened_get2(124 + k, 76 + k)`:
stores `revA = rvSatAddRepeat vPri 4 vPri` to `404(sp)` (returning `memLoadU32` directly!) and
leaves `revB = rvSatAddRepeat vDup 4 vDup` in `s0`.
Passing both (`revA = 0#32 ∧ revB = 0#32`) holds **iff** `KeyNotRevoked st.mach.data.dmem k`. -/
theorem bao1xBoot0_revocation_check_exact (env : MmioEnv 32) (st : MmioState 32)
    (spVal : BitVec 32) (k : Fin 4) (vPri vDup : BitVec 32)
    (bSlot : List UInt8) (Rslot : Mem 32 → Prop)
    (hPc : st.mach.pc = pc64 0x6000_aa94#32)
    (hSp : st.mach.data.regs.get .sp = spVal)
    (hS6 : st.mach.data.regs.get .s6 = BitVec.ofNat 32 OWC_BOOT0_REV_BASE)
    (hS10 : st.mach.data.regs.get .s10 = ONEWAY_START)
    (hAl400 : isAligned .W32 (spVal + 400#32) = true)
    (hAl404 : isAligned .W32 (spVal + 404#32) = true)
    (hK : memLoadU32 st.mach.data.dmem (spVal + 400#32) (BitVec.ofNat 32 k.val))
    (hSlotSep : st.mach.data.dmem =⋆ Eq (bSlot.At (spVal + 404#32)) ⋆ Rslot)
    (hSlotLen : bSlot.length = 4)
    (hPri : memLoadU32 st.mach.data.dmem (owcAddr (OWC_BOOT0_REV_BASE + k.val)) vPri)
    (hDup : memLoadU32 st.mach.data.dmem (owcAddr (OWC_BOOT0_REV_DUPE_BASE + k.val)) vDup) :
    let revA := rvSatAddRepeat vPri 4 vPri
    let revB := rvSatAddRepeat vDup 4 vDup
    ∃ st', Boot0Steps env 138 st st' ∧
      st'.mach.pc = pc64 0x6000_ab96#32 ∧ st'.mmioLog = st.mmioLog ∧
      memLoadU32 st'.mach.data.dmem (spVal + 404#32) revA ∧
      st'.mach.data.regs.get .a0 = revA ∧ st'.mach.data.regs.get .s0 = revB ∧
      (revA = 0#32 ∧ revB = 0#32 ↔ KeyNotRevoked st.mach.data.dmem k) := by
  intro revA revB
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lw_m2 (v := BitVec.ofNat 32 k.val) hPc
    (by rw [hSp]; exact hAl400) (by rw [hSp]; exact hK)
    (by decide : boot0FetchDecode 0x6000_aa94#32 = some (4, ⟨.LW .a0 ⟨.sp, .int64 400⟩⟩))
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_add (pc64_rw hPc1 (by decide))
    (by rw [hR1, rget_eq (by decide)]) (by rw [hR1, rget_ne (by decide), hS6])
    (by decide : boot0FetchDecode 0x6000_aa98#32 = some (2, ⟨.ADD .a0 .a0 .s6⟩))
  have hA0_2 : s2.mach.data.regs.get .a0 = BitVec.ofNat 32 (OWC_BOOT0_REV_BASE + k.val) := by
    rw [hR2, rget_eq (by decide)]; apply BitVec.eq_of_toNat_eq; simp [OWC_BOOT0_REV_BASE]; omega
  obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ := step_addi (pc64_rw hPc2 (by decide)) hA0_2
    (by decide : boot0FetchDecode 0x6000_aa9a#32 = some (4, ⟨.ADDI .a1 .a0 (.int64 (-48))⟩))
  have hA1_3 : s3.mach.data.regs.get .a1 = BitVec.ofNat 32 (OWC_BOOT0_REV_DUPE_BASE + k.val) := by
    rw [hR3, rget_eq (by decide),
        show (-48 : Int64).toBitVec.setWidth 32 = (0xFFFF_FFD0#32 : BitVec 32) by decide]
    rcases k with ⟨kv, hkv⟩
    have : ∀ j : Fin 4, BitVec.ofNat 32 (OWC_BOOT0_REV_BASE + j.val) + 0xFFFF_FFD0#32 =
        BitVec.ofNat 32 (OWC_BOOT0_REV_DUPE_BASE + j.val) := by decide
    exact this ⟨kv, hkv⟩
  obtain ⟨s4, h4, hPc4, hR4, hD4, hL4⟩ := step_or (pc64_rw hPc3 (by decide)) hA1_3
    (by rw [hR3, rget_ne (by decide), hA0_2])
    (by decide : boot0FetchDecode 0x6000_aa9e#32 = some (4, ⟨.OR .a2 .a1 .a0⟩))
  obtain ⟨s5, h5, hPc5, hR5, hD5, hL5⟩ := step_jal (pc64_rw hPc4 (by decide)) (by decide)
    (by decide : boot0FetchDecode 0x6000_aaa2#32 = some (2, ⟨.JAL .x0 (.int64 18)⟩))
  obtain ⟨s6, h6, hPc6, hR6, hD6, hL6⟩ := step_addi (pc64_rw hPc5 (by decide)) (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_aab4#32 = some (4, ⟨.ADDI .a3 .x0 (.int64 255)⟩))
  have hA0_6 : s6.mach.data.regs.get .a0 = BitVec.ofNat 32 (OWC_BOOT0_REV_BASE + k.val) := by
    rw [hR6, rget_ne (by decide), hR5, RegFile.set_x0, hR4, rget_ne (by decide),
        hR3, rget_ne (by decide), hA0_2]
  have hA1_6 : s6.mach.data.regs.get .a1 = BitVec.ofNat 32 (OWC_BOOT0_REV_DUPE_BASE + k.val) := by
    rw [hR6, rget_ne (by decide), hR5, RegFile.set_x0, hR4, rget_ne (by decide), hA1_3]
  have hA2_6 : s6.mach.data.regs.get .a2 = BitVec.ofNat 32 (OWC_BOOT0_REV_DUPE_BASE + k.val) |||
      BitVec.ofNat 32 (OWC_BOOT0_REV_BASE + k.val) := by
    rw [hR6, rget_ne (by decide), hR5, RegFile.set_x0, hR4, rget_eq (by decide)]
  obtain ⟨s7, h7, hPc7', hR7, hD7, hL7⟩ := step_bgeu (pc64_rw hPc6 (by decide))
    (by rw [hR6, rget_eq (by decide)]; decide : s6.mach.data.regs.get .a3 = 255#32) hA2_6
    (by decide)
    (by decide : boot0FetchDecode 0x6000_aab8#32 = some (4, ⟨.BGEU .a3 .a2 (.int64 8)⟩))
  have hBndOk : (!(255#32 : BitVec 32).ult
      (BitVec.ofNat 32 (OWC_BOOT0_REV_DUPE_BASE + k.val) |||
       BitVec.ofNat 32 (OWC_BOOT0_REV_BASE + k.val))) = true := by
    rcases k with ⟨kv, hkv⟩
    have : ∀ j : Fin 4, (!(255#32 : BitVec 32).ult
        (BitVec.ofNat 32 (OWC_BOOT0_REV_DUPE_BASE + j.val) |||
         BitVec.ofNat 32 (OWC_BOOT0_REV_BASE + j.val))) = true := by decide
    exact this ⟨kv, hkv⟩
  rw [hBndOk] at hPc7'; simp only [↓reduceIte] at hPc7'
  obtain ⟨s8, h8, hPc8, hR8, hD8, hL8⟩ := step_slli (pc64_rw hPc7' (by decide)) (by decide)
    (by rw [hR7, hA0_6])
    (by decide : boot0FetchDecode 0x6000_aac0#32 = some (2, ⟨.SLLI .a0 .a0 5⟩))
  have hS10_8 : s8.mach.data.regs.get .s10 = ONEWAY_START := by
    rw [hR8, rget_ne (by decide), hR7, hR6, rget_ne (by decide), hR5, RegFile.set_x0,
        hR4, rget_ne (by decide), hR3, rget_ne (by decide), hR2, rget_ne (by decide),
        hR1, rget_ne (by decide), hS10]
  obtain ⟨s9, h9, hPc9, hR9, hD9, hL9⟩ := step_add (pc64_rw hPc8 (by decide))
    (by rw [hR8, rget_eq (by decide)]) hS10_8
    (by decide : boot0FetchDecode 0x6000_aac2#32 = some (4, ⟨.ADD .a2 .a0 .s10⟩))
  have hPriAddr : s9.mach.data.regs.get .a2 = owcAddr (OWC_BOOT0_REV_BASE + k.val) := by
    rw [hR9, rget_eq (by decide)]; rcases k with ⟨kv, hkv⟩
    have : ∀ j : Fin 4, (BitVec.ofNat 32 (OWC_BOOT0_REV_BASE + j.val) <<< 5) + ONEWAY_START =
        owcAddr (OWC_BOOT0_REV_BASE + j.val) := by decide
    exact this ⟨kv, hkv⟩
  have hPriAl : isAligned .W32 (owcAddr (OWC_BOOT0_REV_BASE + k.val)) = true := by
    rcases k with ⟨kv, hkv⟩
    have : ∀ j : Fin 4, isAligned .W32 (owcAddr (OWC_BOOT0_REV_BASE + j.val)) = true := by decide
    exact this ⟨kv, hkv⟩
  have hD9' : s9.mach.data.dmem = st.mach.data.dmem := by
    rw [hD9, hD8, hD7, hD6, hD5, hD4, hD3, hD2, hD1]
  have hL9' : s9.mmioLog = st.mmioLog := by rw [hL9, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL1]
  obtain ⟨s10, h10, hPc10, hR10, hD10, hL10⟩ := step_lw_m2 (v := vPri) (pc64_rw hPc9 (by decide))
    (by rw [hPriAddr]; simpa using hPriAl) (by rw [hD9', hPriAddr]; simpa using hPri)
    (by decide : boot0FetchDecode 0x6000_aac6#32 = some (2, ⟨.LW .a0 ⟨.a2, .int64 0⟩⟩))
  obtain ⟨s11, h11, hPc11, hR11, hD11, hL11⟩ := step_addi (pc64_rw hPc10 (by decide))
    (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_aac8#32 = some (2, ⟨.ADDI .a3 .x0 (.int64 4)⟩))
  have hD11' : s11.mach.data.dmem = st.mach.data.dmem := by rw [hD11, hD10, hD9']
  have hL11' : s11.mmioLog = st.mmioLog := by rw [hL11, hL10, hL9']
  have hPriDec : _ := (by decide :
    boot0FetchDecode 0x6000_aaca#32 = some (4, ⟨.FENCE_I⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 4#32) = some (4, ⟨.CFLUSH_D_L1⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 8#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 10#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 12#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 14#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 16#32) = some (2, ⟨.JAL .x0 (.int64 18)⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 34#32) = some (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 36#32) = some (2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 38#32) = some (2, ⟨.ADD .a4 .a4 .a0⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 40#32) = some (4, ⟨.SLTU .a0 .a4 .a0⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 44#32) = some (4, ⟨.SUB .a0 .x0 .a0⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 48#32) = some (2, ⟨.OR .a0 .a0 .a4⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 50#32) = some (2, ⟨.JAL .x0 (.int64 18)⟩) ∧
    boot0FetchDecode (0x6000_aaca#32 + 68#32) = some (2, ⟨.BNE .a3 .x0 (.int64 (-68))⟩))
  have hPriNe : _ := (by decide :
    (Reg.a2 ≠ .a0 ∧ Reg.a2 ≠ .a3 ∧ Reg.a2 ≠ .a4 ∧ Reg.a2 ≠ .a0 ∧
     Reg.a0 ≠ .a3 ∧ Reg.a0 ≠ .a4 ∧ Reg.a3 ≠ .a4 ∧ Reg.a3 ≠ .a0 ∧ Reg.a4 ≠ .a0 ∧
     Reg.a0 ≠ .x0 ∧ Reg.a3 ≠ .x0 ∧ Reg.a4 ≠ .x0 ∧ Reg.a0 ≠ .x0))
  have hPriJ : _ := (by decide :
    (0x6000_aaca#32 + 16#32 + (18 : Int64).toBitVec.setWidth 32).toNat % 2 = 0 ∧
    (0x6000_aaca#32 + 50#32 + (18 : Int64).toBitVec.setWidth 32).toNat % 2 = 0 ∧
    (0x6000_aaca#32 + 68#32 + (-68 : Int64).toBitVec.setWidth 32).toNat % 2 = 0)
  have hA2_11 : s11.mach.data.regs.get .a2 = owcAddr (OWC_BOOT0_REV_BASE + k.val) := by
    rw [hR11, rget_ne (by decide), hR10, rget_ne (by decide), hPriAddr]
  have hA0_11 : s11.mach.data.regs.get .a0 = vPri := by
    rw [hR11, rget_ne (by decide), hR10, rget_eq (by decide)]
  have hA3_11 : s11.mach.data.regs.get .a3 = BitVec.ofNat 32 4 := by
    rw [hR11, rget_eq (by decide)]; decide
  -- 4 flushed iterations of primary OWC loop (60 steps)
  obtain ⟨p4, hp4, hp4D, hp4L, hp4P, hp4A0, hp4Pc⟩ :=
    bao1xBoot0_owc_4iters env s11 0x6000_aaca#32 .a2 .a0 .a3 .a4 .a0 _ vPri
      hPriNe hPriJ hPriDec (pc64_rw hPc11 (by decide)) hA2_11 hA0_11 hA3_11
      hPriAl (hD11'.symm ▸ hPri)
  -- Duplicate OWC setup (5 steps)
  obtain ⟨d0, h12, hPc12, hR12, hD12, hL12⟩ := step_jal (pc64_rw hp4Pc (by decide)) (by decide)
    (by decide : boot0FetchDecode 0x6000_ab10#32 = some (2, ⟨.JAL .x0 (.int64 18)⟩))
  have hA1_d0 : d0.mach.data.regs.get .a1 = BitVec.ofNat 32 (OWC_BOOT0_REV_DUPE_BASE + k.val) := by
    rw [hR12, RegFile.set_x0, hp4P .a1 (by decide) (by decide) (by decide) (by decide),
        hR11, rget_ne (by decide), hR10, rget_ne (by decide), hR9, rget_ne (by decide),
        hR8, rget_ne (by decide), hR7, hA1_6]
  have hS10_d0 : d0.mach.data.regs.get .s10 = ONEWAY_START := by
    rw [hR12, RegFile.set_x0, hp4P .s10 (by decide) (by decide) (by decide) (by decide),
        hR11, rget_ne (by decide), hR10, rget_ne (by decide), hR9, rget_ne (by decide), hS10_8]
  obtain ⟨d1, h13, hPc13, hR13, hD13, hL13⟩ := step_slli (pc64_rw hPc12 (by decide)) (by decide)
    hA1_d0 (by decide : boot0FetchDecode 0x6000_ab22#32 = some (2, ⟨.SLLI .a1 .a1 5⟩))
  obtain ⟨d2, h14, hPc14, hR14, hD14, hL14⟩ := step_add (pc64_rw hPc13 (by decide))
    (by rw [hR13, rget_eq (by decide)]) (by rw [hR13, rget_ne (by decide), hS10_d0])
    (by decide : boot0FetchDecode 0x6000_ab24#32 = some (2, ⟨.ADD .a1 .a1 .s10⟩))
  have hDupAddr : d2.mach.data.regs.get .a1 = owcAddr (OWC_BOOT0_REV_DUPE_BASE + k.val) := by
    rw [hR14, rget_eq (by decide)]; rcases k with ⟨kv, hkv⟩
    have : ∀ j : Fin 4, (BitVec.ofNat 32 (OWC_BOOT0_REV_DUPE_BASE + j.val) <<< 5) + ONEWAY_START =
        owcAddr (OWC_BOOT0_REV_DUPE_BASE + j.val) := by decide
    exact this ⟨kv, hkv⟩
  have hDupAl : isAligned .W32 (owcAddr (OWC_BOOT0_REV_DUPE_BASE + k.val)) = true := by
    rcases k with ⟨kv, hkv⟩
    have : ∀ j : Fin 4, isAligned .W32 (owcAddr (OWC_BOOT0_REV_DUPE_BASE + j.val)) = true := by
      decide
    exact this ⟨kv, hkv⟩
  have hD_d2 : d2.mach.data.dmem = st.mach.data.dmem := by rw [hD14, hD13, hD12, hp4D, hD11']
  have hL_d2 : d2.mmioLog = st.mmioLog := by rw [hL14, hL13, hL12, hp4L, hL11']
  obtain ⟨d3, h15, hPc15, hR15, hD15, hL15⟩ := step_lw_m2 (v := vDup) (pc64_rw hPc14 (by decide))
    (by rw [hDupAddr]; simpa using hDupAl) (by rw [hD_d2, hDupAddr]; simpa using hDup)
    (by decide : boot0FetchDecode 0x6000_ab26#32 = some (2, ⟨.LW .s0 ⟨.a1, .int64 0⟩⟩))
  obtain ⟨d4, h16, hPc16, hR16, hD16, hL16⟩ := step_addi (pc64_rw hPc15 (by decide))
    (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_ab28#32 = some (2, ⟨.ADDI .a2 .x0 (.int64 4)⟩))
  have hD_d4 : d4.mach.data.dmem = st.mach.data.dmem := by rw [hD16, hD15, hD_d2]
  have hL_d4 : d4.mmioLog = st.mmioLog := by rw [hL16, hL15, hL_d2]
  have hDupDec : _ := (by decide :
    boot0FetchDecode 0x6000_ab2a#32 = some (4, ⟨.FENCE_I⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 4#32) = some (4, ⟨.CFLUSH_D_L1⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 8#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 10#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 12#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 14#32) = some (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 16#32) = some (2, ⟨.JAL .x0 (.int64 18)⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 34#32) = some (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 36#32) = some (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 38#32) = some (2, ⟨.ADD .a3 .a3 .s0⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 40#32) = some (4, ⟨.SLTU .a4 .a3 .s0⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 44#32) = some (4, ⟨.SUB .s0 .x0 .a4⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 48#32) = some (2, ⟨.OR .s0 .s0 .a3⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 50#32) = some (2, ⟨.JAL .x0 (.int64 18)⟩) ∧
    boot0FetchDecode (0x6000_ab2a#32 + 68#32) = some (2, ⟨.BNE .a2 .x0 (.int64 (-68))⟩))
  have hDupNe : _ := (by decide :
    (Reg.a1 ≠ .s0 ∧ Reg.a1 ≠ .a2 ∧ Reg.a1 ≠ .a3 ∧ Reg.a1 ≠ .a4 ∧
     Reg.s0 ≠ .a2 ∧ Reg.s0 ≠ .a3 ∧ Reg.a2 ≠ .a3 ∧ Reg.a2 ≠ .a4 ∧ Reg.a3 ≠ .a4 ∧
     Reg.s0 ≠ .x0 ∧ Reg.a2 ≠ .x0 ∧ Reg.a3 ≠ .x0 ∧ Reg.a4 ≠ .x0))
  have hDupJ : _ := (by decide :
    (0x6000_ab2a#32 + 16#32 + (18 : Int64).toBitVec.setWidth 32).toNat % 2 = 0 ∧
    (0x6000_ab2a#32 + 50#32 + (18 : Int64).toBitVec.setWidth 32).toNat % 2 = 0 ∧
    (0x6000_ab2a#32 + 68#32 + (-68 : Int64).toBitVec.setWidth 32).toNat % 2 = 0)
  have hA1_d4 : d4.mach.data.regs.get .a1 = owcAddr (OWC_BOOT0_REV_DUPE_BASE + k.val) := by
    rw [hR16, rget_ne (by decide), hR15, rget_ne (by decide), hDupAddr]
  have hS0_d4 : d4.mach.data.regs.get .s0 = vDup := by
    rw [hR16, rget_ne (by decide), hR15, rget_eq (by decide)]
  have hA2_d4 : d4.mach.data.regs.get .a2 = BitVec.ofNat 32 4 := by
    rw [hR16, rget_eq (by decide)]; decide
  -- 4 flushed iterations of duplicate OWC loop (60 steps)
  obtain ⟨q4, hq4, hq4D, hq4L, hq4P, hq4S0, hq4Pc⟩ :=
    bao1xBoot0_owc_4iters env d4 0x6000_ab2a#32 .a1 .s0 .a2 .a3 .a4 _ vDup
      hDupNe hDupJ hDupDec (pc64_rw hPc16 (by decide)) hA1_d4 hS0_d4 hA2_d4
      hDupAl (hD_d4.symm ▸ hDup)
  have hSp_q4 : q4.mach.data.regs.get .sp = spVal := by
    rw [hq4P .sp (by decide) (by decide) (by decide) (by decide),
        hR16, rget_ne (by decide), hR15, rget_ne (by decide), hR14, rget_ne (by decide),
        hR13, rget_ne (by decide), hR12, RegFile.set_x0,
        hp4P .sp (by decide) (by decide) (by decide) (by decide),
        hR11, rget_ne (by decide), hR10, rget_ne (by decide), hR9, rget_ne (by decide),
        hR8, rget_ne (by decide), hR7, hR6, rget_ne (by decide), hR5, RegFile.set_x0,
        hR4, rget_ne (by decide), hR3, rget_ne (by decide), hR2, rget_ne (by decide),
        hR1, rget_ne (by decide), hSp]
  have hA0_q4 : q4.mach.data.regs.get .a0 = revA := by
    rw [hq4P .a0 (by decide) (by decide) (by decide) (by decide),
        hR16, rget_ne (by decide), hR15, rget_ne (by decide), hR14, rget_ne (by decide),
        hR13, rget_ne (by decide), hR12, RegFile.set_x0, hp4A0]
  have hD_q4 : q4.mach.data.dmem = st.mach.data.dmem := by rw [hq4D, hD_d4]
  have hL_q4 : q4.mmioLog = st.mmioLog := by rw [hq4L, hL_d4]
  have hSlotLoad := Mem.loadInt_sep bSlot (spVal + 404#32) 4 Rslot _ hSlotSep hSlotLen (by decide)
  obtain ⟨q5, h17, hPc17, hR17, hD17, hL17⟩ := step_sw_m2 (oldV := Int.ofBytes bSlot)
    (pc64_rw hq4Pc (by decide)) (by rw [hSp_q4]; exact hAl404)
    (by rw [hD_q4, hSp_q4]; exact hSlotLoad)
    (by decide : boot0FetchDecode 0x6000_ab70#32 = some (4, ⟨.SW .a0 ⟨.sp, .int64 404⟩⟩))
  obtain ⟨q6, h18, hPc18, hR18, hD18, hL18⟩ := step_jal (pc64_rw hPc17 (by decide)) (by decide)
    (by decide : boot0FetchDecode 0x6000_ab74#32 = some (2, ⟨.JAL .x0 (.int64 34)⟩))
  have hMidDup : Boot0Steps env 67 p4 q6 :=
    .step h12 (.step h13 (.step h14 (.step h15 (.step h16
      (MmioByteSteps.trans hq4 (.step h17 (.step h18 (.refl (cfg := bao1xCfg) q6))))))))
  have hRevAMem : memLoadU32 q6.mach.data.dmem (spVal + 404#32) revA := by
    have hSep' : q6.mach.data.dmem =⋆
        Eq ((Int.toBytes 4 revA.toInt).At (spVal + 404#32)) ⋆ Rslot := by
      rw [hD18, hD17, hD_q4, hSp_q4, hA0_q4]
      exact Mem.storeInt_sep (spVal + 404#32) 4 bSlot Rslot st.mach.data.dmem
        ⟨hSlotSep, hSlotLen⟩ revA.toInt
    exact memLoadU32_of_sep hSep'
  refine ⟨q6,
    .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7 (.step h8 (.step h9
      (.step h10 (.step h11 (MmioByteSteps.trans hp4 hMidDup))))))))))),
    pc64_rw hPc18 (by decide), by rw [hL18, hL17, hL_q4], hRevAMem,
    by rw [hR18, RegFile.set_x0, hR17, hA0_q4],
    by rw [hR18, RegFile.set_x0, hR17, hq4S0], ?_⟩
  rw [rvSatAddRepeat_eq_zero_iff, rvSatAddRepeat_eq_zero_iff]; unfold KeyNotRevoked
  constructor
  · rintro ⟨⟨hvp, _⟩, ⟨hvd, _⟩⟩; subst hvp; subst hvd; exact ⟨hPri, hDup⟩
  · rintro ⟨hp0, hd0⟩
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    have hvp : vPri = 0#32 := BitVec.eq_of_toNat_eq
      (by have := Option.some.inj (hPri.symm.trans hp0); omega)
    have hvd : vDup = 0#32 := BitVec.eq_of_toNat_eq
      (by have := Option.some.inj (hDup.symm.trans hd0); omega)
    exact ⟨⟨hvp, Or.inr hvp⟩, ⟨hvd, Or.inr hvd⟩⟩

/-! ## 5. Axiom Hygiene Audit (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_validateImage_pkMagic_gate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_validateImage_pkMagic_gate

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_validateImage_sigMagic_gate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_validateImage_sigMagic_gate

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_validateImage_version_gate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_validateImage_version_gate

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_validateImage_funcCode_loop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_validateImage_funcCode_loop

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_revocation_check_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_revocation_check_exact

end -- public section (gates 1-5b)

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
