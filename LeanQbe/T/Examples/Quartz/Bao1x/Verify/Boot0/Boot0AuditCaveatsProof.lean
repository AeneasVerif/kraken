/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0VerifierCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0HwDecodeBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats

/-!
# Baochip-1x `boot0` Silicon `AuditCaveats` Discharge
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0AuditCaveatsProof`)

Strictly `<= std3`, zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-warning
kernel-checked discharge of Baochip-1x's silicon `AuditCaveats` directly over the pinned
`bao1x-boot0.img` (`v0.10.0`, commit `5397e1b4`) with ZERO heavy Quartz core/silicon imports:

- **`noAesMemStall`:** Zero `Zknd`/`Zkne` AES encodings across the entire linear executable code
  stream (`0x0000`, `0x0300`, `[0x0400, 0x14004)`), with the single mid-instruction unaligned
  straddle at even offset `0x30a6` (between `0x30a4` and `0x30a8`) explicitly ruled unreachable
  via pure-GMP chunk-walking certificates (`boot0_walk_leg1..3` + `boot0_walk_tail_30a8`).
- **`tlbSingleHitDiscipline` & `siliconCsrSemantics`:** Zero `SFENCE.VMA`, zero `satp` (`0x180`),
  and zero S-mode CSR (`csr[9:8] == 1`) encodings across all `40,962` even offsets in
  `[0x0000, 0x14004)`.
- **`noIoAtomics`:** Zero `LR.W`/`SC.W`, exact `5` `amoor.w` sites (`0x6000_394a`, `0x6001_39ec`,
  `0x6001_3a04`, `0x6001_3b10`, `0x6001_3b28`) targeting `ALLOC_LOCK_ADDR = 0x6100_0008`, and
  exact `1` `amoadd.w` site (`0x6000_23c0`) targeting `SRAM_BASE = 0x6100_0000` — ALL `6` atomic
  sites verified via `symExecSteps_sound` + spinlock loop base-register invariance to target Main
  SRAM M2 (`boot0Aperture = .m2`, `hwIsIoRange = 0#1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats

/-! ## 1. Public Instruction Encoding Classifiers & Site Constants -/

/-- Exact `Zknd`/`Zkne` AES encoding predicate matching
`Arch/VexRiscv/Decode.rv32Classify.isAes`. -/
@[expose] public def isAesEnc (w : BitVec 32) : Bool :=
  (w.extractLsb' 0 7 == Rv32DecodeRef.opReg) &&
  (w.extractLsb' 12 3 == 0#3) &&
  (w.extractLsb' 28 2 == 2#2) &&
  w.getLsbD 25

/-- Exact Sv32 `SFENCE.VMA` encoding predicate matching `Arch/VexRiscv/Decode.rv32Classify.isSf`. -/
@[expose] public def isSfenceVmaEnc (w : BitVec 32) : Bool :=
  (w.extractLsb' 0 7 == Rv32DecodeRef.opSystem) &&
  (w.extractLsb' 12 3 == 0#3) &&
  (w.extractLsb' 25 7 == 9#7) &&
  (w.extractLsb' 7 5 == 0#5)

/-- Any Zicsr instruction targeting `satp` (`CSR 0x180`). -/
@[expose] public def isSatpCsrEnc (w : BitVec 32) : Bool :=
  (w.extractLsb' 0 7 == Rv32DecodeRef.opSystem) &&
  !(w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 4#3) &&
  (w.extractLsb' 20 12 == 0x180#12)

/-- Any RV32A `LR.W` or `SC.W` encoding (`op = OP_AMO`, `f3 = 2`, `f5 ∈ {2, 3}`). -/
@[expose] public def isLrScEnc (w : BitVec 32) : Bool :=
  (w.extractLsb' 0 7 == Rv32DecodeRef.opAmo) &&
  (w.extractLsb' 12 3 == 2#3) &&
  (((w.extractLsb' 27 5 == 2#5) && (w.extractLsb' 20 5 == 0#5)) ||
   (w.extractLsb' 27 5 == 3#5))

/-- Any RV32A `AMO*.W` encoding (`op = OP_AMO`, `f3 = 2`, `f5 ∈ {0,1,4,8,12,16,20,24,28}`). -/
@[expose] public def isAmoEnc (w : BitVec 32) : Bool :=
  let f5 := w.extractLsb' 27 5
  (w.extractLsb' 0 7 == Rv32DecodeRef.opAmo) &&
  (w.extractLsb' 12 3 == 2#3) &&
  (f5 == 0#5 || f5 == 1#5 || f5 == 4#5 || f5 == 8#5 ||
   f5 == 12#5 || f5 == 16#5 || f5 == 20#5 || f5 == 24#5 || f5 == 28#5)

/-- Exact RV32A `amoor.w` encoding (`op = OP_AMO`, `f3 = 2`, `f5 = 8`). -/
@[expose] public def isAmoorEnc (w : BitVec 32) : Bool :=
  (w.extractLsb' 0 7 == Rv32DecodeRef.opAmo) &&
  (w.extractLsb' 12 3 == 2#3) &&
  (w.extractLsb' 27 5 == 8#5)

/-- Exact RV32A `amoadd.w` encoding (`op = OP_AMO`, `f3 = 2`, `f5 = 0`). -/
@[expose] public def isAmoaddEnc (w : BitVec 32) : Bool :=
  (w.extractLsb' 0 7 == Rv32DecodeRef.opAmo) &&
  (w.extractLsb' 12 3 == 2#3) &&
  (w.extractLsb' 27 5 == 0#5)

/-- Any Zicsr instruction targeting an S-mode CSR (`csr[9:8] == 1#2`, including `satp`, `sstatus`,
`stvec`, `sepc`, `scause`, `stval`, `sie`, `sip`). -/
@[expose] public def isSmodeCsrEnc (w : BitVec 32) : Bool :=
  (w.extractLsb' 0 7 == Rv32DecodeRef.opSystem) &&
  !(w.extractLsb' 12 3 == 0#3 || w.extractLsb' 12 3 == 4#3) &&
  (w.extractLsb' 28 2 == 1#2)

/-- Exact `5` `amoor.w` byte offsets in `bao1x-boot0.img` (`0x6000_394a`, `0x6001_39ec`,
`0x6001_3a04`, `0x6001_3b10`, `0x6001_3b28`). -/
@[expose] public def boot0AmoorOffs : List Nat := [0x394a, 0x139ec, 0x13a04, 0x13b10, 0x13b28]

/-- Exact `5` `amoor.w` physical PCs in `bao1x-boot0.img`. -/
@[expose] public def boot0AmoorPcs : List (BitVec 32) :=
  [0x6000_394a#32, 0x6001_39ec#32, 0x6001_3a04#32, 0x6001_3b10#32, 0x6001_3b28#32]

/-- Exact `6` RV32A byte offsets in `bao1x-boot0.img` (`5` `amoor.w` targeting `0x6100_0008` +
`1` `amoadd.w` at `0x6000_23c0` targeting `SRAM_BASE = 0x6100_0000`). -/
@[expose] public def boot0AllAmoOffs : List Nat :=
  [0x23c0, 0x394a, 0x139ec, 0x13a04, 0x13b10, 0x13b28]

/-- Complete list of M-mode CSR addresses accessed by `bao1x-boot0.img` (`0` S-mode / `satp`). -/
@[expose] public def boot0UsedCsrs : List (BitVec 12) :=
  [0x300#12, 0x304#12, 0x305#12, 0x340#12, 0x341#12, 0x342#12, 0xbc0#12, 0xfc0#12]

/-- Byte length of executable code boundary `BOOT0_CODE_END - BOOT0_START = 0x14004`. -/
@[expose] public def boot0CodeLimit : Nat := 0x14004

/-- Exact linear instruction-stream membership in `bao1x-boot0.img` (`0x0000`, `0x0300`, and every
instruction offset reached by walking `[0x0400, 0x14004)` via `boot0U16At` length bits `[1:0]`). -/
public inductive InBoot0CodeStream : Nat → Prop where
  | tramp0 : InBoot0CodeStream 0x0000
  | tramp1 : InBoot0CodeStream 0x0300
  | start  : InBoot0CodeStream 0x0400
  | step16 {off : Nat} :
      InBoot0CodeStream off → 0x0400 ≤ off → off + 2 < boot0CodeLimit →
      (boot0U16At off).extractLsb' 0 2 ≠ 3#2 →
      InBoot0CodeStream (off + 2)
  | step32 {off : Nat} :
      InBoot0CodeStream off → 0x0400 ≤ off → off + 4 < boot0CodeLimit →
      (boot0U16At off).extractLsb' 0 2 = 3#2 →
      InBoot0CodeStream (off + 4)

/-- Spinlock loop PC set 1 containing `0x6000_394a` (`a2 = 0x6100_0008`). -/
@[expose] public def spinLoop1Pcs : List (BitVec 32) :=
  [0x6000_394a#32, 0x6000_394e#32, 0x6000_3952#32, 0x6000_3954#32,
   0x6000_3958#32, 0x6000_395a#32, 0x6000_395e#32]

/-- Spinlock loop PC set 2 containing BOTH `0x6001_39ec` and `0x6001_3a04` (`a2 = 0x6100_0008`). -/
@[expose] public def spinLoop2Pcs : List (BitVec 32) :=
  [0x6001_39ec#32, 0x6001_39f0#32, 0x6001_39f4#32, 0x6001_39f6#32,
   0x6001_39f8#32, 0x6001_39fc#32, 0x6001_39fe#32, 0x6001_3a02#32,
   0x6001_3a04#32, 0x6001_3a08#32, 0x6001_3a0c#32]

/-- Spinlock loop PC set 3 containing BOTH `0x6001_3b10` and `0x6001_3b28` (`a3 = 0x6100_0008`). -/
@[expose] public def spinLoop3Pcs : List (BitVec 32) :=
  [0x6001_3b10#32, 0x6001_3b14#32, 0x6001_3b18#32, 0x6001_3b1a#32,
   0x6001_3b1c#32, 0x6001_3b20#32, 0x6001_3b22#32, 0x6001_3b26#32,
   0x6001_3b28#32, 0x6001_3b2c#32, 0x6001_3b30#32]

/-- Concrete `AuditCaveats` instance instantiated with the statically & symbolically verified
software-discipline invariants of `bao1x-boot0.img`. -/
@[expose] public def boot0AuditCaveats : AuditCaveats where
  noAesMemStall :=
    ∀ off, InBoot0CodeStream off → (boot0U16At off).extractLsb' 0 2 = 3#2 →
      isAesEnc (boot0U32At off) = false
  noIoAtomics :=
    (∀ off, off % 2 = 0 → off + 4 ≤ boot0CodeLimit →
      isLrScEnc (boot0U32At off) = false ∧
      (isAmoorEnc (boot0U32At off) = true ↔ off ∈ boot0AmoorOffs) ∧
      (isAmoaddEnc (boot0U32At off) = true ↔ off = 0x23c0) ∧
      (isAmoEnc (boot0U32At off) = true ↔ off ∈ boot0AllAmoOffs)) ∧
    (boot0Aperture SRAM_BASE = .m2 ∧ hwIsIoRange SRAM_BASE = 0#1) ∧
    (boot0Aperture ALLOC_LOCK_ADDR = .m2 ∧ hwIsIoRange ALLOC_LOCK_ADDR = 0#1)
  tlbSingleHitDiscipline :=
    ∀ off, off % 2 = 0 → off + 4 ≤ boot0CodeLimit →
      isSfenceVmaEnc (boot0U32At off) = false ∧
      isSatpCsrEnc (boot0U32At off) = false
  siliconCsrSemantics :=
    ∀ off, off % 2 = 0 → off + 4 ≤ boot0CodeLimit →
      isSmodeCsrEnc (boot0U32At off) = false

/-! ## 2. Pure-GMP Kernel-Checked Scanners (`+`, `*`, `/`, `%` Only — Native C++ Builtins!) -/

private def getChunkFast : Nat → ChunkTree4 → Nat → Nat
  | _, .zero, _ => 0
  | _, .leaf v, _ => v
  | 0, .node4 c0 _ _ _, _ => getChunkFast 0 c0 0
  | d + 1, .node4 c0 c1 c2 c3, idx =>
    let q := (idx / (4 ^ d)) % 4
    if q == 0 then getChunkFast d c0 idx
    else if q == 1 then getChunkFast d c1 idx
    else if q == 2 then getChunkFast d c2 idx
    else getChunkFast d c3 idx

private theorem getChunkFast_eq :
    ∀ (d : Nat) (t : ChunkTree4) (idx : Nat), getChunkFast d t idx = ChunkTree4.get d t idx
  | _, .zero, _ => rfl
  | _, .leaf _, _ => rfl
  | 0, .node4 c0 _ _ _, _ => getChunkFast_eq 0 c0 0
  | d + 1, .node4 c0 c1 c2 c3, idx => by
    unfold getChunkFast ChunkTree4.get
    have hq : (idx / (4 ^ d)) % 4 = (idx >>> (2 * d)) &&& 3 := by
      rw [Nat.shiftRight_eq_div_pow, show (3 : Nat) = 2 ^ 2 - 1 by rfl,
        Nat.and_two_pow_sub_one_eq_mod, show 2 ^ (2 * d) = 4 ^ d by rw [Nat.pow_mul]]
    dsimp only; rw [hq]
    split
    · exact getChunkFast_eq d c0 idx
    · split
      · exact getChunkFast_eq d c1 idx
      · split
        · exact getChunkFast_eq d c2 idx
        · exact getChunkFast_eq d c3 idx

private def isAesNat (w : Nat) : Bool :=
  (w % 128 == 0x33) && ((w / 4096) % 8 == 0) &&
  ((w / 268435456) % 4 == 2) && ((w / 33554432) % 2 == 1)

private def isSfenceVmaNat (w : Nat) : Bool :=
  (w % 128 == 0x73) && ((w / 4096) % 8 == 0) &&
  ((w / 33554432) % 128 == 9) && ((w / 128) % 32 == 0)

private def isSatpCsrNat (w : Nat) : Bool :=
  let f3 := (w / 4096) % 8
  (w % 128 == 0x73) && !(f3 == 0 || f3 == 4) && ((w / 1048576) % 4096 == 0x180)

private def isLrScNat (w : Nat) : Bool :=
  let f5 := (w / 134217728) % 32
  (w % 128 == 0x2F) && ((w / 4096) % 8 == 2) &&
  ((f5 == 2 && ((w / 1048576) % 32 == 0)) || f5 == 3)

private def isAmoNat (w : Nat) : Bool :=
  let f5 := (w / 134217728) % 32
  (w % 128 == 0x2F) && ((w / 4096) % 8 == 2) &&
  (f5 == 0 || f5 == 1 || f5 == 4 || f5 == 8 ||
   f5 == 12 || f5 == 16 || f5 == 20 || f5 == 24 || f5 == 28)

private def isAmoorNat (w : Nat) : Bool :=
  (w % 128 == 0x2F) && ((w / 4096) % 8 == 2) && ((w / 134217728) % 32 == 8)

private def isAmoaddNat (w : Nat) : Bool :=
  (w % 128 == 0x2F) && ((w / 4096) % 8 == 2) && ((w / 134217728) % 32 == 0)

private def isSmodeCsrNat (w : Nat) : Bool :=
  let f3 := (w / 4096) % 8
  (w % 128 == 0x73) && !(f3 == 0 || f3 == 4) && ((w / 268435456) % 4 == 1)

private theorem bv32_extract_toNat (w : BitVec 32) (start len : Nat) :
    (w.extractLsb' start len).toNat = (w.toNat / 2 ^ start) % 2 ^ len := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem bv32_extract_beq_nat (w : BitVec 32) (start len k : Nat) (hk : k < 2 ^ len) :
    (w.extractLsb' start len == BitVec.ofNat len k) =
      (((w.toNat / 2 ^ start) % 2 ^ len) == k) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [bv32_extract_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at hn; exact hn
  · intro hn
    apply BitVec.eq_of_toNat_eq
    rw [bv32_extract_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact hn

private theorem bv32_getLsbD_eq_nat (w : BitVec 32) (i : Nat) :
    w.getLsbD i = (((w.toNat / 2 ^ i) % 2) == 1) := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  cases h : (w.toNat / 2 ^ i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (w.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk0 : k = 0 := by omega
    subst hk0; rfl

private theorem isAesEnc_eq_nat (w : BitVec 32) : isAesEnc w = isAesNat w.toNat := by
  unfold isAesEnc isAesNat Rv32DecodeRef.opReg
  simp only [bv32_extract_beq_nat w 0 7 0x33 (by decide),
    bv32_extract_beq_nat w 12 3 0 (by decide),
    bv32_extract_beq_nat w 28 2 2 (by decide),
    bv32_getLsbD_eq_nat w 25, Nat.pow_zero, Nat.div_one]

private theorem isSfenceVmaEnc_eq_nat (w : BitVec 32) :
    isSfenceVmaEnc w = isSfenceVmaNat w.toNat := by
  unfold isSfenceVmaEnc isSfenceVmaNat Rv32DecodeRef.opSystem
  simp only [bv32_extract_beq_nat w 0 7 0x73 (by decide),
    bv32_extract_beq_nat w 12 3 0 (by decide),
    bv32_extract_beq_nat w 25 7 9 (by decide),
    bv32_extract_beq_nat w 7 5 0 (by decide), Nat.pow_zero, Nat.div_one]

private theorem isSatpCsrEnc_eq_nat (w : BitVec 32) :
    isSatpCsrEnc w = isSatpCsrNat w.toNat := by
  unfold isSatpCsrEnc isSatpCsrNat Rv32DecodeRef.opSystem
  simp only [bv32_extract_beq_nat w 0 7 0x73 (by decide),
    bv32_extract_beq_nat w 12 3 0 (by decide),
    bv32_extract_beq_nat w 12 3 4 (by decide),
    bv32_extract_beq_nat w 20 12 0x180 (by decide), Nat.pow_zero, Nat.div_one]

private theorem isLrScEnc_eq_nat (w : BitVec 32) :
    isLrScEnc w = isLrScNat w.toNat := by
  unfold isLrScEnc isLrScNat Rv32DecodeRef.opAmo
  simp only [bv32_extract_beq_nat w 0 7 0x2F (by decide),
    bv32_extract_beq_nat w 12 3 2 (by decide),
    bv32_extract_beq_nat w 27 5 2 (by decide),
    bv32_extract_beq_nat w 20 5 0 (by decide),
    bv32_extract_beq_nat w 27 5 3 (by decide), Nat.pow_zero, Nat.div_one]

private theorem isAmoEnc_eq_nat (w : BitVec 32) :
    isAmoEnc w = isAmoNat w.toNat := by
  unfold isAmoEnc isAmoNat Rv32DecodeRef.opAmo
  simp only [bv32_extract_beq_nat w 0 7 0x2F (by decide),
    bv32_extract_beq_nat w 12 3 2 (by decide),
    bv32_extract_beq_nat w 27 5 0 (by decide), bv32_extract_beq_nat w 27 5 1 (by decide),
    bv32_extract_beq_nat w 27 5 4 (by decide), bv32_extract_beq_nat w 27 5 8 (by decide),
    bv32_extract_beq_nat w 27 5 12 (by decide), bv32_extract_beq_nat w 27 5 16 (by decide),
    bv32_extract_beq_nat w 27 5 20 (by decide), bv32_extract_beq_nat w 27 5 24 (by decide),
    bv32_extract_beq_nat w 27 5 28 (by decide), Nat.pow_zero, Nat.div_one]

private theorem isAmoorEnc_eq_nat (w : BitVec 32) :
    isAmoorEnc w = isAmoorNat w.toNat := by
  unfold isAmoorEnc isAmoorNat Rv32DecodeRef.opAmo
  simp only [bv32_extract_beq_nat w 0 7 0x2F (by decide),
    bv32_extract_beq_nat w 12 3 2 (by decide),
    bv32_extract_beq_nat w 27 5 8 (by decide), Nat.pow_zero, Nat.div_one]

private theorem isAmoaddEnc_eq_nat (w : BitVec 32) :
    isAmoaddEnc w = isAmoaddNat w.toNat := by
  unfold isAmoaddEnc isAmoaddNat Rv32DecodeRef.opAmo
  simp only [bv32_extract_beq_nat w 0 7 0x2F (by decide),
    bv32_extract_beq_nat w 12 3 2 (by decide),
    bv32_extract_beq_nat w 27 5 0 (by decide), Nat.pow_zero, Nat.div_one]

private theorem isSmodeCsrEnc_eq_nat (w : BitVec 32) :
    isSmodeCsrEnc w = isSmodeCsrNat w.toNat := by
  unfold isSmodeCsrEnc isSmodeCsrNat Rv32DecodeRef.opSystem
  simp only [bv32_extract_beq_nat w 0 7 0x73 (by decide),
    bv32_extract_beq_nat w 12 3 0 (by decide),
    bv32_extract_beq_nat w 12 3 4 (by decide),
    bv32_extract_beq_nat w 28 2 1 (by decide), Nat.pow_zero, Nat.div_one]

private def chunkReadU16 (chunk inC : Nat) : Nat :=
  (chunk >>> (inC <<< 3)) &&& 0xFFFF

private def chunkReadU32 (chunk nextChunk inC : Nat) : Nat :=
  if inC ≤ 124 then (chunk >>> (inC <<< 3)) &&& 0xFFFFFFFF
  else ((chunk >>> 1008) &&& 0xFFFF) ||| ((nextChunk &&& 0xFFFF) <<< 16)

private theorem boot0ByteAt_toNat_lt (k : Nat) (hk : k < bao1xBoot0Size) :
    (boot0ByteAt k).toNat =
      (boot0ChunkTree.get 5 (k >>> 7) >>> ((k &&& 127) <<< 3)) &&& 0xFF := by
  unfold boot0ByteAt
  simp only [hk, ↓reduceIte]
  have hlt : (boot0ChunkTree.get 5 (k >>> 7) >>> ((k &&& 127) <<< 3)) &&& 0xFF < 256 := by
    rw [show (0xFF : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  exact Nat.mod_eq_of_lt hlt

private theorem byte_pair_eq_u16 (c s : Nat) :
    ((c >>> ((s + 1) <<< 3)) &&& 0xFF) <<< 8 ||| ((c >>> (s <<< 3)) &&& 0xFF) =
      (c >>> (s <<< 3)) &&& 0xFFFF := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  have h8m : ∀ k, (0xFF : Nat).testBit k = decide (k < 8) := fun k => by
    rw [show (0xFF : Nat) = 2 ^ 8 - 1 by rfl, Nat.testBit_two_pow_sub_one]
  have h16m : ∀ k, (0xFFFF : Nat).testBit k = decide (k < 16) := fun k => by
    rw [show (0xFFFF : Nat) = 2 ^ 16 - 1 by rfl, Nat.testBit_two_pow_sub_one]
  rw [h8m, h8m, h16m]
  by_cases h8 : i < 8
  · simp [show ¬(8 ≤ i) by omega, h8, show i < 16 by omega]
  · by_cases h16 : i < 16
    · have hsh : ((s + 1) <<< 3) + (i - 8) = (s <<< 3) + i := by
        simp only [Nat.shiftLeft_eq]; omega
      simp [show 8 ≤ i by omega, h8, h16, show i - 8 < 8 by omega, hsh]
    · simp [h8, h16, show ¬(i - 8 < 8) by omega]

private theorem u16_pair_eq_u32 (c s : Nat) :
    ((c >>> ((s + 2) <<< 3)) &&& 0xFFFF) <<< 16 ||| ((c >>> (s <<< 3)) &&& 0xFFFF) =
      (c >>> (s <<< 3)) &&& 0xFFFFFFFF := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  have h16m : ∀ k, (0xFFFF : Nat).testBit k = decide (k < 16) := fun k => by
    rw [show (0xFFFF : Nat) = 2 ^ 16 - 1 by rfl, Nat.testBit_two_pow_sub_one]
  have h32m : ∀ k, (0xFFFFFFFF : Nat).testBit k = decide (k < 32) := fun k => by
    rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 by rfl, Nat.testBit_two_pow_sub_one]
  rw [h16m, h16m, h32m]
  by_cases h16 : i < 16
  · simp [show ¬(16 ≤ i) by omega, h16, show i < 32 by omega]
  · by_cases h32 : i < 32
    · have hsh : ((s + 2) <<< 3) + (i - 16) = (s <<< 3) + i := by
        simp only [Nat.shiftLeft_eq]; omega
      simp [show 16 ≤ i by omega, h16, h32, show i - 16 < 16 by omega, hsh]
    · simp [h16, h32, show ¬(i - 16 < 16) by omega]

private theorem boot0U16At_toNat_eq_chunk (off : Nat) (hEven : off % 2 = 0)
    (hBound : off + 2 ≤ bao1xBoot0Size) :
    (boot0U16At off).toNat = chunkReadU16 (boot0ChunkTree.get 5 (off >>> 7)) (off &&& 127) := by
  have hInC : off &&& 127 = off % 128 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod off 7
  have hDiv1 : (off + 1) >>> 7 = off >>> 7 := by
    simp only [Nat.shiftRight_eq_div_pow]; omega
  have hMod1 : (off + 1) &&& 127 = (off &&& 127) + 1 := by
    rw [show (127 : Nat) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  unfold boot0U16At chunkReadU16
  rw [BitVec.toNat_append, UInt8.toNat_toBitVec, UInt8.toNat_toBitVec,
    boot0ByteAt_toNat_lt (off + 1) (by omega), boot0ByteAt_toNat_lt off (by omega),
    hDiv1, hMod1]
  exact byte_pair_eq_u16 _ _

private theorem boot0U32At_toNat_eq_chunk (off : Nat) (hEven : off % 2 = 0)
    (hBound : off + 4 ≤ bao1xBoot0Size) :
    (boot0U32At off).toNat =
      chunkReadU32 (boot0ChunkTree.get 5 (off >>> 7))
        (boot0ChunkTree.get 5 ((off >>> 7) + 1)) (off &&& 127) := by
  have hInC : off &&& 127 = off % 128 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod off 7
  have hLo := boot0U16At_toNat_eq_chunk off hEven (by omega)
  have hHi := boot0U16At_toNat_eq_chunk (off + 2) (by omega) (by omega)
  have hApp : (boot0U32At off).toNat =
      ((boot0U16At (off + 2)).toNat <<< 16) ||| (boot0U16At off).toNat := by
    unfold boot0U32At boot0U16At
    simp only [BitVec.toNat_append, UInt8.toNat_toBitVec]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h16 : i < 16
    · simp [show ¬(24 ≤ i) by omega, show ¬(16 ≤ i) by omega]
    · have hlt8 := (boot0ByteAt off).toNat_lt
      have hlt8' := (boot0ByteAt (off + 1)).toNat_lt
      have hz0 : (boot0ByteAt off).toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt8
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have hz1 : (boot0ByteAt (off + 1)).toNat.testBit (i - 8) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt8'
          (Nat.pow_le_pow_right (by decide) (by omega)))
      by_cases h24 : i < 24
      · simp [show 8 ≤ i by omega, show 16 ≤ i by omega, show ¬(24 ≤ i) by omega,
          show ¬(8 ≤ i - 16) by omega, hz0, hz1]
      · simp [show 8 ≤ i by omega, show 16 ≤ i by omega, show 24 ≤ i by omega,
          show 8 ≤ i - 16 by omega, show i - 16 - 8 = i - 24 by omega, hz0, hz1]
  rw [hApp, hLo, hHi]
  unfold chunkReadU32 chunkReadU16
  by_cases h124 : off &&& 127 ≤ 124
  · simp only [h124, ↓reduceIte]
    have hDiv2 : (off + 2) >>> 7 = off >>> 7 := by
      simp only [Nat.shiftRight_eq_div_pow]; omega
    have hMod2 : (off + 2) &&& 127 = (off &&& 127) + 2 := by
      rw [show (127 : Nat) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hDiv2, hMod2]; exact u16_pair_eq_u32 _ _
  · simp only [h124, ↓reduceIte]
    have h126 : off &&& 127 = 126 := by omega
    have hDiv2 : (off + 2) >>> 7 = (off >>> 7) + 1 := by
      simp only [Nat.shiftRight_eq_div_pow]; omega
    have hMod2 : (off + 2) &&& 127 = 0 := by
      rw [show (127 : Nat) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hDiv2, hMod2, h126]
    simp only [Nat.zero_shiftLeft, Nat.shiftRight_zero, show 126 <<< 3 = 1008 by decide]
    exact Nat.or_comm _ _

private def checkEvenWordFast (off w : Nat) : Bool :=
  let op := w % 128
  if op == 0x33 then
    !isAesNat w || off == 0x30a6
  else if op == 0x73 then
    !isSfenceVmaNat w && !isSatpCsrNat w && !isSmodeCsrNat w
  else if op == 0x2F then
    !isLrScNat w &&
    (!isAmoorNat w ||
      (off == 0x394a || off == 0x139ec || off == 0x13a04 || off == 0x13b10 || off == 0x13b28)) &&
    (!isAmoaddNat w || (off == 0x23c0)) &&
    (!isAmoNat w ||
      (off == 0x23c0 || off == 0x394a || off == 0x139ec ||
       off == 0x13a04 || off == 0x13b10 || off == 0x13b28))
  else true

private theorem mask32_div_mod (w s k : Nat) (hsk : s + k ≤ 32) :
    ((w &&& 0xFFFFFFFF) / 2 ^ s) % 2 ^ k = (w / 2 ^ s) % 2 ^ k := by
  have h1 : w &&& 0xFFFFFFFF = w % 2 ^ 32 := by
    rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1]
  have hpow : 2 ^ 32 = 2 ^ s * (2 ^ k * 2 ^ (32 - s - k)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hPos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hDivMod : w = 2 ^ 32 * (w / 2 ^ 32) + w % 2 ^ 32 := (Nat.div_add_mod w (2 ^ 32)).symm
  have hEq : w / 2 ^ s = 2 ^ k * (2 ^ (32 - s - k) * (w / 2 ^ 32)) + (w % 2 ^ 32) / 2 ^ s := by
    calc w / 2 ^ s
        = (2 ^ 32 * (w / 2 ^ 32) + w % 2 ^ 32) / 2 ^ s := by rw [← hDivMod]
      _ = (2 ^ s * (2 ^ k * (2 ^ (32 - s - k) * (w / 2 ^ 32))) + w % 2 ^ 32) / 2 ^ s := by
            rw [hpow, Nat.mul_assoc (2 ^ s), Nat.mul_assoc (2 ^ k)]
      _ = 2 ^ k * (2 ^ (32 - s - k) * (w / 2 ^ 32)) + (w % 2 ^ 32) / 2 ^ s :=
            Nat.mul_add_div hPos _ _
  rw [hEq, Nat.mul_add_mod]

private theorem checkEvenWordFast_mask32 (off w : Nat) :
    checkEvenWordFast off (w &&& 0xFFFFFFFF) = checkEvenWordFast off w := by
  unfold checkEvenWordFast isAesNat isSfenceVmaNat isSatpCsrNat isSmodeCsrNat
    isLrScNat isAmoorNat isAmoaddNat isAmoNat
  have h0 := mask32_div_mod w 0 7 (by decide)
  have h7 := mask32_div_mod w 7 5 (by decide)
  have h12 := mask32_div_mod w 12 3 (by decide)
  have h20_5 := mask32_div_mod w 20 5 (by decide)
  have h20_12 := mask32_div_mod w 20 12 (by decide)
  have h25_1 := mask32_div_mod w 25 1 (by decide)
  have h25_7 := mask32_div_mod w 25 7 (by decide)
  have h27 := mask32_div_mod w 27 5 (by decide)
  have h28 := mask32_div_mod w 28 2 (by decide)
  simp only [Nat.pow_zero, Nat.div_one] at h0
  simp only [h0, h7, h12, h20_5, h20_12, h25_1, h25_7, h27, h28]

private def scanEvenInChunk (cIdx : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, inC, rem =>
    if rem == 0 then true
    else if checkEvenWordFast (cIdx * 128 + inC) rem then
      scanEvenInChunk cIdx k (inC + 2) (rem / 65536)
    else false

/-- Precomputed `2 ^ 252 = 16 ^ 63` and `2 ^ 1008 = (2^252)^4` (zero `Nat.pow` recursion). -/
private abbrev pow2_252 : Nat :=
  0x1000000000000000000000000000000000000000000000000000000000000000

private abbrev pow2_1008 : Nat :=
  (pow2_252 * pow2_252) * (pow2_252 * pow2_252)

set_option exponentiation.threshold 2048 in
private theorem pow2_1008_eq : pow2_1008 = 2 ^ 1008 := by
  have h252 : pow2_252 = 2 ^ 252 := by decide
  change (pow2_252 * pow2_252) * (pow2_252 * pow2_252) = 2 ^ 1008
  rw [h252, ← Nat.pow_add, ← Nat.pow_add]

private def scanEvenChunkFull (cIdx : Nat) : Bool :=
  let cur := getChunkFast 5 boot0ChunkTree cIdx
  let nxt := getChunkFast 5 boot0ChunkTree (cIdx + 1)
  if scanEvenInChunk cIdx 63 0 cur then
    checkEvenWordFast (cIdx * 128 + 126)
      (((cur / pow2_1008) % 65536) + ((nxt % 65536) * 65536))
  else false

private def scanEvenChunkTree : Nat → Nat → Bool
  | 0, cIdx => if cIdx < 640 then scanEvenChunkFull cIdx else true
  | d + 1, cIdx =>
    if cIdx < 640 then
      scanEvenChunkTree d cIdx && scanEvenChunkTree d (cIdx + 2 ^ d)
    else true

private theorem straddle_add_eq_or (a b : Nat) (ha : a < 65536) :
    a + b * 65536 = a ||| (b <<< 16) := by
  have ha16 : a < 2 ^ 16 := ha
  have hsh : b * 65536 = b <<< 16 := by simp [Nat.shiftLeft_eq]
  rw [hsh]; apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hDiv : (a + (b <<< 16)) / 2 ^ i =
      a / 2 ^ i + (if i < 16 then b * 2 ^ (16 - i) else b / 2 ^ (i - 16)) := by
    rw [Nat.shiftLeft_eq]
    by_cases h16 : i < 16
    · simp only [h16, ↓reduceIte]
      have hpow : 2 ^ 16 = 2 ^ i * 2 ^ (16 - i) := by rw [← Nat.pow_add]; congr 1; omega
      have hmul : b * (2 ^ i * 2 ^ (16 - i)) = 2 ^ i * (b * 2 ^ (16 - i)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc]
      rw [hpow, hmul, Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.add_comm]
    · simp only [h16, ↓reduceIte]
      have hDivA : a / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha16
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ i)))
      rw [hDivA, Nat.zero_add]
      have hpow : 2 ^ i = 2 ^ 16 * 2 ^ (i - 16) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.mul_comm b (2 ^ 16),
        Nat.mul_add_div (by decide : 0 < 2 ^ 16), Nat.div_eq_of_lt ha, Nat.add_zero]
  rw [Nat.testBit, Nat.testBit, Nat.and_comm, Nat.and_comm 1,
    show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, hDiv]
  by_cases h16 : i < 16
  · have hF : decide (16 ≤ i) = false := decide_eq_false (by omega)
    simp only [h16, ↓reduceIte, hF, Bool.false_and, Bool.or_false]
    have hEven : (b * 2 ^ (16 - i)) % 2 = 0 := by
      have h2 : 2 ^ (16 - i) = 2 * 2 ^ (16 - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      have hmul : b * (2 * 2 ^ (16 - i - 1)) = 2 * (b * 2 ^ (16 - i - 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
      rw [h2, hmul]; exact Nat.mul_mod_right _ _
    rw [Nat.add_mod, hEven, Nat.add_zero, Nat.mod_mod]
  · have hT : decide (16 ≤ i) = true := decide_eq_true (by omega)
    simp only [h16, ↓reduceIte, hT, Bool.true_and]
    have hDivA : a / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha16
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ i)))
    rw [hDivA, Nat.zero_add, Nat.zero_mod]
    simp only [show (0 != 0) = false by decide, Bool.false_or]
    rw [Nat.testBit, Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one, Nat.shiftRight_eq_div_pow]

private theorem scanEvenInChunk_sound (cIdx cur : Nat) :
    ∀ (k inC : Nat),
      scanEvenInChunk cIdx k inC (cur / 2 ^ (inC * 8)) = true →
      ∀ j < k,
        checkEvenWordFast (cIdx * 128 + (inC + 2 * j))
          ((cur >>> ((inC + 2 * j) <<< 3)) &&& 0xFFFFFFFF) = true
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, inC, h, j, hj => by
    unfold scanEvenInChunk at h
    by_cases hz : cur / 2 ^ (inC * 8) = 0
    · have hsh : cur >>> ((inC + 2 * j) <<< 3) = 0 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have hEq : (inC + 2 * j) * 2 ^ 3 = inC * 8 + 2 * j * 8 := by omega
        rw [hEq, Nat.pow_add, ← Nat.div_div_eq_div_mul, hz, Nat.zero_div]
      rw [hsh]; rfl
    · have hzF : ((cur / 2 ^ (inC * 8)) == 0) = false := beq_false_of_ne hz
      simp only [hzF, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hCur
        cases j with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [checkEvenWordFast_mask32, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
          exact hCur
        | succ j' =>
          have hDiv : (cur / 2 ^ (inC * 8)) / 65536 = cur / 2 ^ ((inC + 2) * 8) := by
            rw [Nat.div_div_eq_div_mul, show (65536 : Nat) = 2 ^ 16 by decide, ← Nat.pow_add]
            congr 2; omega
          rw [hDiv] at h
          have ih := scanEvenInChunk_sound cIdx cur k (inC + 2) h j' (by omega)
          have hEq : inC + 2 + 2 * j' = inC + 2 * (j' + 1) := by omega
          rw [hEq] at ih; exact ih
      · cases h

private theorem scanEvenChunkFull_sound (cIdx : Nat) (h : scanEvenChunkFull cIdx = true)
    (j : Nat) (hj : j < 64) :
    checkEvenWordFast (cIdx * 128 + 2 * j)
      (chunkReadU32 (boot0ChunkTree.get 5 cIdx)
        (boot0ChunkTree.get 5 (cIdx + 1)) (2 * j)) = true := by
  unfold scanEvenChunkFull at h; dsimp only at h
  rw [getChunkFast_eq, getChunkFast_eq] at h
  split at h
  · rename_i hIn
    unfold chunkReadU32
    by_cases h63 : j < 63
    · have h124 : 2 * j ≤ 124 := by omega
      simp only [h124, ↓reduceIte]
      have hs := scanEvenInChunk_sound cIdx (boot0ChunkTree.get 5 cIdx) 63 0
        (by simpa using hIn) j h63
      simpa using hs
    · have hj63 : j = 63 := by omega
      subst hj63
      simp only [show ¬(2 * 63 ≤ 124) by decide, ↓reduceIte]
      have hEq :
          (((boot0ChunkTree.get 5 cIdx / pow2_1008) % 65536) +
            ((boot0ChunkTree.get 5 (cIdx + 1) % 65536) * 65536)) =
          (((boot0ChunkTree.get 5 cIdx >>> 1008) &&& 0xFFFF) |||
            ((boot0ChunkTree.get 5 (cIdx + 1) &&& 0xFFFF) <<< 16)) := by
        rw [pow2_1008_eq, straddle_add_eq_or _ _ (Nat.mod_lt _ (by decide)),
          Nat.shiftRight_eq_div_pow, show (0xFFFF : Nat) = 2 ^ 16 - 1 by rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
      rw [← hEq]; exact h
  · cases h

private theorem scanEvenChunkTree_sound :
    ∀ (d cIdx : Nat),
      scanEvenChunkTree d cIdx = true →
      ∀ c, cIdx ≤ c → c < cIdx + 2 ^ d → c < 640 →
        ∀ j < 64,
          checkEvenWordFast (c * 128 + 2 * j)
            (chunkReadU32 (boot0ChunkTree.get 5 c)
              (boot0ChunkTree.get 5 (c + 1)) (2 * j)) = true
  | 0, cIdx, h, c, hle, hlt, hc640, j, hj => by
    have hc : c = cIdx := by simp only [Nat.pow_zero] at hlt; omega
    subst hc; unfold scanEvenChunkTree at h; simp only [hc640, ↓reduceIte] at h
    exact scanEvenChunkFull_sound c h j hj
  | d + 1, cIdx, h, c, hle, hlt, hc640, j, hj => by
    have hcIdxLt : cIdx < 640 := by omega
    unfold scanEvenChunkTree at h
    simp only [hcIdxLt, ↓reduceIte, Bool.and_eq_true] at h
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hSplit : c < cIdx + 2 ^ d
    · exact scanEvenChunkTree_sound d cIdx h.1 c hle hSplit hc640 j hj
    · exact scanEvenChunkTree_sound d (cIdx + 2 ^ d) h.2 c (by omega) (by omega) hc640 j hj

-- Per-32-chunk pure-GMP kernel certificates (runs in ~2s total, < 100 MB RAM).
private theorem boot0_even_blk00 : scanEvenChunkTree 5 0   = true := by decide
private theorem boot0_even_blk01 : scanEvenChunkTree 5 32  = true := by decide
private theorem boot0_even_blk02 : scanEvenChunkTree 5 64  = true := by decide
private theorem boot0_even_blk03 : scanEvenChunkTree 5 96  = true := by decide
private theorem boot0_even_blk04 : scanEvenChunkTree 5 128 = true := by decide
private theorem boot0_even_blk05 : scanEvenChunkTree 5 160 = true := by decide
private theorem boot0_even_blk06 : scanEvenChunkTree 5 192 = true := by decide
private theorem boot0_even_blk07 : scanEvenChunkTree 5 224 = true := by decide
private theorem boot0_even_blk08 : scanEvenChunkTree 5 256 = true := by decide
private theorem boot0_even_blk09 : scanEvenChunkTree 5 288 = true := by decide
private theorem boot0_even_blk10 : scanEvenChunkTree 5 320 = true := by decide
private theorem boot0_even_blk11 : scanEvenChunkTree 5 352 = true := by decide
private theorem boot0_even_blk12 : scanEvenChunkTree 5 384 = true := by decide
private theorem boot0_even_blk13 : scanEvenChunkTree 5 416 = true := by decide
private theorem boot0_even_blk14 : scanEvenChunkTree 5 448 = true := by decide
private theorem boot0_even_blk15 : scanEvenChunkTree 5 480 = true := by decide
private theorem boot0_even_blk16 : scanEvenChunkTree 5 512 = true := by decide
private theorem boot0_even_blk17 : scanEvenChunkTree 5 544 = true := by decide
private theorem boot0_even_blk18 : scanEvenChunkTree 5 576 = true := by decide
private theorem boot0_even_blk19 : scanEvenChunkTree 5 608 = true := by decide
private theorem boot0_even_tail :
    checkEvenWordFast 0x14000 (boot0U32At 0x14000).toNat = true := by
  decide

private theorem boot0_scan_all_even_chunks (c : Nat) (hc : c < 640) (j : Nat) (hj : j < 64) :
    checkEvenWordFast (c * 128 + 2 * j)
      (chunkReadU32 (boot0ChunkTree.get 5 c)
        (boot0ChunkTree.get 5 (c + 1)) (2 * j)) = true := by
  have hb : c / 32 < 20 := by omega
  match h : c / 32 with
  | 0  => exact scanEvenChunkTree_sound 5 0   boot0_even_blk00 c (by omega) (by omega) hc j hj
  | 1  => exact scanEvenChunkTree_sound 5 32  boot0_even_blk01 c (by omega) (by omega) hc j hj
  | 2  => exact scanEvenChunkTree_sound 5 64  boot0_even_blk02 c (by omega) (by omega) hc j hj
  | 3  => exact scanEvenChunkTree_sound 5 96  boot0_even_blk03 c (by omega) (by omega) hc j hj
  | 4  => exact scanEvenChunkTree_sound 5 128 boot0_even_blk04 c (by omega) (by omega) hc j hj
  | 5  => exact scanEvenChunkTree_sound 5 160 boot0_even_blk05 c (by omega) (by omega) hc j hj
  | 6  => exact scanEvenChunkTree_sound 5 192 boot0_even_blk06 c (by omega) (by omega) hc j hj
  | 7  => exact scanEvenChunkTree_sound 5 224 boot0_even_blk07 c (by omega) (by omega) hc j hj
  | 8  => exact scanEvenChunkTree_sound 5 256 boot0_even_blk08 c (by omega) (by omega) hc j hj
  | 9  => exact scanEvenChunkTree_sound 5 288 boot0_even_blk09 c (by omega) (by omega) hc j hj
  | 10 => exact scanEvenChunkTree_sound 5 320 boot0_even_blk10 c (by omega) (by omega) hc j hj
  | 11 => exact scanEvenChunkTree_sound 5 352 boot0_even_blk11 c (by omega) (by omega) hc j hj
  | 12 => exact scanEvenChunkTree_sound 5 384 boot0_even_blk12 c (by omega) (by omega) hc j hj
  | 13 => exact scanEvenChunkTree_sound 5 416 boot0_even_blk13 c (by omega) (by omega) hc j hj
  | 14 => exact scanEvenChunkTree_sound 5 448 boot0_even_blk14 c (by omega) (by omega) hc j hj
  | 15 => exact scanEvenChunkTree_sound 5 480 boot0_even_blk15 c (by omega) (by omega) hc j hj
  | 16 => exact scanEvenChunkTree_sound 5 512 boot0_even_blk16 c (by omega) (by omega) hc j hj
  | 17 => exact scanEvenChunkTree_sound 5 544 boot0_even_blk17 c (by omega) (by omega) hc j hj
  | 18 => exact scanEvenChunkTree_sound 5 576 boot0_even_blk18 c (by omega) (by omega) hc j hj
  | 19 => exact scanEvenChunkTree_sound 5 608 boot0_even_blk19 c (by omega) (by omega) hc j hj
  | _ + 20 => omega

private theorem boot0_6_amo_sites_concrete :
    (∀ off ∈ boot0AmoorOffs, isAmoorEnc (boot0U32At off) = true) ∧
    isAmoaddEnc (boot0U32At 0x23c0) = true ∧
    (∀ off ∈ boot0AllAmoOffs, isAmoEnc (boot0U32At off) = true) := by
  decide

private theorem boot0_even_offsets_check (off : Nat) (hEven : off % 2 = 0)
    (hLim : off + 4 ≤ boot0CodeLimit) :
    checkEvenWordFast off (boot0U32At off).toNat = true := by
  by_cases hEnd : off = 0x14000
  · subst hEnd; exact boot0_even_tail
  · have hBound : off + 4 ≤ bao1xBoot0Size := by unfold boot0CodeLimit bao1xBoot0Size at *; omega
    rw [boot0U32At_toNat_eq_chunk off hEven hBound]
    have hc : off >>> 7 < 640 := by
      simp only [Nat.shiftRight_eq_div_pow]; unfold boot0CodeLimit at hLim; omega
    have hInC : off &&& 127 = off % 128 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod off 7
    have hj : (off % 128) / 2 < 64 := by omega
    have h2j : 2 * ((off % 128) / 2) = off &&& 127 := by rw [hInC]; omega
    have hOffEq : (off >>> 7) * 128 + 2 * ((off % 128) / 2) = off := by
      rw [h2j, hInC, Nat.shiftRight_eq_div_pow]; omega
    have hRes := boot0_scan_all_even_chunks (off >>> 7) hc ((off % 128) / 2) hj
    rw [hOffEq, h2j] at hRes; exact hRes

private theorem checkEvenWordFast_implies (off : Nat) (w : BitVec 32)
    (h : checkEvenWordFast off w.toNat = true) :
    (off ≠ 0x30a6 → isAesEnc w = false) ∧
    isSfenceVmaEnc w = false ∧
    isSatpCsrEnc w = false ∧
    isSmodeCsrEnc w = false ∧
    isLrScEnc w = false ∧
    (isAmoorEnc w = true → off ∈ boot0AmoorOffs) ∧
    (isAmoaddEnc w = true → off = 0x23c0) ∧
    (isAmoEnc w = true → off ∈ boot0AllAmoOffs) := by
  rw [isAesEnc_eq_nat, isSfenceVmaEnc_eq_nat, isSatpCsrEnc_eq_nat, isSmodeCsrEnc_eq_nat,
      isLrScEnc_eq_nat, isAmoorEnc_eq_nat, isAmoaddEnc_eq_nat, isAmoEnc_eq_nat]
  unfold checkEvenWordFast at h; dsimp only at h
  by_cases h33 : w.toNat % 128 = 0x33
  · simp only [h33, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq] at h
    refine ⟨fun hne => h.resolve_right hne,
      by unfold isSfenceVmaNat; simp [h33],
      by unfold isSatpCsrNat; simp [h33],
      by unfold isSmodeCsrNat; simp [h33],
      by unfold isLrScNat; simp [h33],
      fun ha => by unfold isAmoorNat at ha; simp [h33] at ha,
      fun ha => by unfold isAmoaddNat at ha; simp [h33] at ha,
      fun ha => by unfold isAmoNat at ha; simp [h33] at ha⟩
  · have h33F : (w.toNat % 128 == 0x33) = false := beq_false_of_ne h33
    simp only [h33F, Bool.false_eq_true, ↓reduceIte] at h
    have hAesF : isAesNat w.toNat = false := by unfold isAesNat; simp [h33F]
    by_cases h73 : w.toNat % 128 = 0x73
    · simp only [h73, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine ⟨fun _ => hAesF, h.1.1, h.1.2, h.2,
        by unfold isLrScNat; simp [h73],
        fun ha => by unfold isAmoorNat at ha; simp [h73] at ha,
        fun ha => by unfold isAmoaddNat at ha; simp [h73] at ha,
        fun ha => by unfold isAmoNat at ha; simp [h73] at ha⟩
    · have h73F : (w.toNat % 128 == 0x73) = false := beq_false_of_ne h73
      simp only [h73F, Bool.false_eq_true, ↓reduceIte] at h
      have hSfF : isSfenceVmaNat w.toNat = false := by unfold isSfenceVmaNat; simp [h73F]
      have hSaF : isSatpCsrNat w.toNat = false := by unfold isSatpCsrNat; simp [h73F]
      have hSmF : isSmodeCsrNat w.toNat = false := by unfold isSmodeCsrNat; simp [h73F]
      by_cases h2F : w.toNat % 128 = 0x2F
      · simp only [h2F, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', beq_iff_eq] at h
        obtain ⟨⟨⟨hLr, hOr⟩, hAdd⟩, hAmo⟩ := h
        refine ⟨fun _ => hAesF, hSfF, hSaF, hSmF, hLr, ?_, ?_, ?_⟩
        · intro ha; rcases hOr with hF | hMem
          · rw [ha] at hF; cases hF
          · simp only [boot0AmoorOffs, List.mem_cons, List.not_mem_nil, or_false]
            simpa [or_assoc] using hMem
        · intro ha; rcases hAdd with hF | hMem
          · rw [ha] at hF; cases hF
          · exact hMem
        · intro ha; rcases hAmo with hF | hMem
          · rw [ha] at hF; cases hF
          · simp only [boot0AllAmoOffs, List.mem_cons, List.not_mem_nil, or_false]
            simpa [or_assoc] using hMem
      · have h2FF : (w.toNat % 128 == 0x2F) = false := beq_false_of_ne h2F
        refine ⟨fun _ => hAesF, hSfF, hSaF, hSmF,
          by unfold isLrScNat; simp [h2FF],
          fun ha => by unfold isAmoorNat at ha; simp [h2FF] at ha,
          fun ha => by unfold isAmoaddNat at ha; simp [h2FF] at ha,
          fun ha => by unfold isAmoNat at ha; simp [h2FF] at ha⟩

/-! ## 3. Pure-GMP Linear Code-Stream Walk Excluding Mid-Instruction Straddle `0x30a6` -/

private def walkInChunk : Nat → Nat → Nat → Nat
  | 0, _, inC => inC
  | k + 1, rem, inC =>
    if inC ≥ 128 then inC
    else if rem % 4 == 3 then walkInChunk k (rem / 4294967296) (inC + 4)
    else walkInChunk k (rem / 65536) (inC + 2)

private def walkInChunkBlocks : Nat → Nat → Nat → Nat
  | 0, _, inC => inC
  | b + 1, cur, inC =>
    if inC ≥ 128 then inC
    else walkInChunkBlocks b cur (walkInChunk 8 (cur / 65536 ^ (inC / 2)) inC)

private def walkChunks : Nat → Nat → Nat → Nat
  | 0, _, inC => inC
  | n + 1, cIdx, inC =>
    let cur := getChunkFast 5 boot0ChunkTree cIdx
    let outC := walkInChunkBlocks 8 cur inC
    walkChunks n (cIdx + 1) (outC - 128)

private theorem boot0_walk_leg1 : walkChunks 30 8  0 = 2 := by decide
private theorem boot0_walk_leg2 : walkChunks 30 38 2 = 2 := by decide
private theorem boot0_walk_leg3 : walkChunks 29 68 2 = 2 := by decide
private theorem boot0_walk_tail_30a8 :
    (boot0U16At 0x3082).extractLsb' 0 2 ≠ 3#2 ∧
    (boot0U16At 0x3084).extractLsb' 0 2 = 3#2 ∧
    (boot0U16At 0x3088).extractLsb' 0 2 ≠ 3#2 ∧
    (boot0U16At 0x308a).extractLsb' 0 2 ≠ 3#2 ∧
    (boot0U16At 0x308c).extractLsb' 0 2 ≠ 3#2 ∧
    (boot0U16At 0x308e).extractLsb' 0 2 = 3#2 ∧
    (boot0U16At 0x3092).extractLsb' 0 2 = 3#2 ∧
    (boot0U16At 0x3096).extractLsb' 0 2 ≠ 3#2 ∧
    (boot0U16At 0x3098).extractLsb' 0 2 = 3#2 ∧
    (boot0U16At 0x309c).extractLsb' 0 2 = 3#2 ∧
    (boot0U16At 0x30a0).extractLsb' 0 2 = 3#2 ∧
    (boot0U16At 0x30a4).extractLsb' 0 2 = 3#2 ∧
    (boot0U16At 0x14002).extractLsb' 0 2 ≠ 3#2 := by
  decide

private theorem extract02_eq_nat (hw : BitVec 16) :
    (hw.extractLsb' 0 2 == 3#2) = ((hw.toNat &&& 3) == 3) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  have h1 : (hw.extractLsb' 0 2).toNat = hw.toNat &&& 3 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, show (3 : Nat) = 2 ^ 2 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h; have hn := congrArg BitVec.toNat h; rw [h1] at hn; exact hn
  · intro hn; apply BitVec.eq_of_toNat_eq; rw [h1]; exact hn

private def StreamAvoidsSeg (a b : Nat) (P : Nat → Prop) : Prop :=
  (a = b ∨ P a) ∧
  (∀ x, P x → x % 2 = 0 ∧ x < 0x30a8 ∧ x ≠ 0x30a6) ∧
  (∀ x, P x → (boot0U16At x).extractLsb' 0 2 ≠ 3#2 → x + 2 = b ∨ P (x + 2)) ∧
  (∀ x, P x → (boot0U16At x).extractLsb' 0 2 = 3#2 → x + 4 = b ∨ P (x + 4))

private theorem StreamAvoidsSeg.refl (a : Nat) : StreamAvoidsSeg a a (fun _ => False) :=
  ⟨Or.inl rfl, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩

private theorem StreamAvoidsSeg.trans {a b c : Nat} {P Q : Nat → Prop}
    (h1 : StreamAvoidsSeg a b P) (h2 : StreamAvoidsSeg b c Q) :
    StreamAvoidsSeg a c (fun x => P x ∨ Q x) := by
  refine ⟨?_, fun x hx => hx.elim (h1.2.1 x) (h2.2.1 x), ?_, ?_⟩
  · rcases h1.1 with rfl | hp
    · rcases h2.1 with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hq)
    · exact Or.inr (Or.inl hp)
  · intro x hx hNe
    rcases hx with hp | hq
    · rcases h1.2.2.1 x hp hNe with hEq | hp'
      · rw [hEq]
        rcases h2.1 with hbc | hqb
        · exact Or.inl hbc
        · exact Or.inr (Or.inr hqb)
      · exact Or.inr (Or.inl hp')
    · exact (h2.2.2.1 x hq hNe).imp id Or.inr
  · intro x hx hEq
    rcases hx with hp | hq
    · rcases h1.2.2.2 x hp hEq with hB | hp'
      · rw [hB]
        rcases h2.1 with hbc | hqb
        · exact Or.inl hbc
        · exact Or.inr (Or.inr hqb)
      · exact Or.inr (Or.inl hp')
    · exact (h2.2.2.2 x hq hEq).imp id Or.inr

private theorem StreamAvoidsSeg.step16 {a : Nat} (hEv : a % 2 = 0) (hLt : a < 0x30a8)
    (hNe30 : a ≠ 0x30a6) (h16 : (boot0U16At a).extractLsb' 0 2 ≠ 3#2) :
    StreamAvoidsSeg a (a + 2) (fun x => x = a) :=
  ⟨Or.inr rfl, fun _ hx => hx ▸ ⟨hEv, hLt, hNe30⟩,
   fun _ hx _ => Or.inl (hx ▸ rfl), fun _ hx h32 => absurd (hx ▸ h32) h16⟩

private theorem StreamAvoidsSeg.step32 {a : Nat} (hEv : a % 2 = 0) (hLt : a < 0x30a8)
    (hNe30 : a ≠ 0x30a6) (h32 : (boot0U16At a).extractLsb' 0 2 = 3#2) :
    StreamAvoidsSeg a (a + 4) (fun x => x = a) :=
  ⟨Or.inr rfl, fun _ hx => hx ▸ ⟨hEv, hLt, hNe30⟩,
   fun _ hx hNe => absurd (hx ▸ h32) hNe, fun _ hx _ => Or.inl (hx ▸ rfl)⟩

private theorem walkInChunk_sound (cIdx : Nat) (hc : cIdx < 97) :
    ∀ (k inC : Nat),
      inC % 2 = 0 → inC ≤ 130 →
      let outC := walkInChunk k (boot0ChunkTree.get 5 cIdx / 2 ^ (inC * 8)) inC
      outC % 2 = 0 ∧ outC ≤ 130 ∧ (inC + 2 * k ≤ outC ∨ 128 ≤ outC) ∧
      ∃ P, StreamAvoidsSeg (cIdx * 128 + inC) (cIdx * 128 + outC) P
  | 0, inC, hEv, hLe => by
    dsimp only [walkInChunk]
    exact ⟨hEv, hLe, Or.inl (by omega), _, StreamAvoidsSeg.refl _⟩
  | k + 1, inC, hEv, hLe => by
    dsimp only [walkInChunk]
    by_cases hge : inC ≥ 128
    · simp only [hge, ↓reduceIte]
      exact ⟨hEv, hLe, Or.inr trivial, _, StreamAvoidsSeg.refl _⟩
    · simp only [hge, ↓reduceIte]
      let off := cIdx * 128 + inC
      have hOffEv : off % 2 = 0 := by dsimp only [off]; omega
      have hOffLt : off < 0x3080 := by dsimp only [off]; omega
      have hOffBound : off + 2 ≤ bao1xBoot0Size := by unfold bao1xBoot0Size; omega
      have hDiv : off >>> 7 = cIdx := by
        dsimp only [off]; simp only [Nat.shiftRight_eq_div_pow]; omega
      have hMod : off &&& 127 = inC := by
        dsimp only [off]
        rw [show (127 : Nat) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hLow2 :
          ((boot0ChunkTree.get 5 cIdx / 2 ^ (inC * 8)) % 4) =
            ((boot0U16At off).toNat &&& 3) := by
        rw [boot0U16At_toNat_eq_chunk off hOffEv hOffBound, hDiv, hMod]
        unfold chunkReadU16
        rw [show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
          show (0xFFFF : Nat) = 2 ^ 16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have h16 : (2 ^ 16 : Nat) = 4 * 16384 := by decide
        rw [h16, Nat.mod_mul_right_mod]
      rw [hLow2, ← extract02_eq_nat]
      by_cases h32 : (boot0U16At off).extractLsb' 0 2 = 3#2
      · simp only [h32, beq_self_eq_true, ↓reduceIte]
        have hSh32 : (boot0ChunkTree.get 5 cIdx / 2 ^ (inC * 8)) / 4294967296 =
            boot0ChunkTree.get 5 cIdx / 2 ^ ((inC + 4) * 8) := by
          rw [Nat.div_div_eq_div_mul, show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_add]
          congr 2; omega
        rw [hSh32]
        obtain ⟨hEv', hLe', hAdv', Q, hQ⟩ :=
          walkInChunk_sound cIdx hc k (inC + 4) (by omega) (by omega)
        have hSeg1 : StreamAvoidsSeg off (off + 4) (fun x => x = off) :=
          StreamAvoidsSeg.step32 hOffEv (by omega) (by omega) h32
        have hAddEq : off + 4 = cIdx * 128 + (inC + 4) := by dsimp only [off]; omega
        rw [hAddEq] at hSeg1
        exact ⟨hEv', hLe', hAdv'.imp (by omega) id, _, hSeg1.trans hQ⟩
      · have h32F : ((boot0U16At off).extractLsb' 0 2 == 3#2) = false := beq_false_of_ne h32
        simp only [h32F, Bool.false_eq_true, ↓reduceIte]
        have hSh16 : (boot0ChunkTree.get 5 cIdx / 2 ^ (inC * 8)) / 65536 =
            boot0ChunkTree.get 5 cIdx / 2 ^ ((inC + 2) * 8) := by
          rw [Nat.div_div_eq_div_mul, show (65536 : Nat) = 2 ^ 16 by decide, ← Nat.pow_add]
          congr 2; omega
        rw [hSh16]
        obtain ⟨hEv', hLe', hAdv', Q, hQ⟩ :=
          walkInChunk_sound cIdx hc k (inC + 2) (by omega) (by omega)
        have hSeg1 : StreamAvoidsSeg off (off + 2) (fun x => x = off) :=
          StreamAvoidsSeg.step16 hOffEv (by omega) (by omega) h32
        have hAddEq : off + 2 = cIdx * 128 + (inC + 2) := by dsimp only [off]; omega
        rw [hAddEq] at hSeg1
        exact ⟨hEv', hLe', hAdv'.imp (by omega) id, _, hSeg1.trans hQ⟩

private theorem walkInChunkBlocks_sound (cIdx : Nat) (hc : cIdx < 97) :
    ∀ (b inC : Nat),
      inC % 2 = 0 → inC ≤ 130 →
      let outC := walkInChunkBlocks b (boot0ChunkTree.get 5 cIdx) inC
      outC % 2 = 0 ∧ outC ≤ 130 ∧ (inC + 16 * b ≤ outC ∨ 128 ≤ outC) ∧
      ∃ P, StreamAvoidsSeg (cIdx * 128 + inC) (cIdx * 128 + outC) P
  | 0, inC, hEv, hLe => by
    dsimp only [walkInChunkBlocks]
    exact ⟨hEv, hLe, Or.inl (by omega), _, StreamAvoidsSeg.refl _⟩
  | b + 1, inC, hEv, hLe => by
    dsimp only [walkInChunkBlocks]
    by_cases hge : inC ≥ 128
    · simp only [hge, ↓reduceIte]
      exact ⟨hEv, hLe, Or.inr trivial, _, StreamAvoidsSeg.refl _⟩
    · simp only [hge, ↓reduceIte]
      have hPow16 : 65536 ^ (inC / 2) = 2 ^ (inC * 8) := by
        rw [show (65536 : Nat) = 2 ^ 16 by decide, ← Nat.pow_mul]; congr 1; omega
      rw [hPow16]
      obtain ⟨hEv1, hLe1, hAdv1, P1, hSeg1⟩ :=
        walkInChunk_sound cIdx hc 8 inC hEv hLe
      obtain ⟨hEv2, hLe2, hAdv2, P2, hSeg2⟩ :=
        walkInChunkBlocks_sound cIdx hc b
          (walkInChunk 8 (boot0ChunkTree.get 5 cIdx / 2 ^ (inC * 8)) inC) hEv1 hLe1
      refine ⟨hEv2, hLe2, ?_, _, hSeg1.trans hSeg2⟩
      rcases hAdv1 with h1 | h1
      · exact hAdv2.imp (by omega) id
      · exact Or.inr (by rcases hAdv2 with h2 | h2 <;> omega)

private theorem walkChunks_sound :
    ∀ (n cIdx inC : Nat),
      cIdx + n ≤ 97 → inC % 2 = 0 → inC ≤ 2 →
      ∃ P, StreamAvoidsSeg (cIdx * 128 + inC) ((cIdx + n) * 128 + walkChunks n cIdx inC) P
  | 0, cIdx, inC, _, _, _ => ⟨_, StreamAvoidsSeg.refl _⟩
  | n + 1, cIdx, inC, hLe, hEv, hIn2 => by
    unfold walkChunks; dsimp only; rw [getChunkFast_eq]
    obtain ⟨hOutEv, hOutLe, hOutAdv, P1, hSeg1⟩ :=
      walkInChunkBlocks_sound cIdx (by omega) 8 inC hEv (by omega)
    have hGe128 : 128 ≤ walkInChunkBlocks 8 (boot0ChunkTree.get 5 cIdx) inC := by
      rcases hOutAdv with h | h <;> omega
    have hNextEq : cIdx * 128 + walkInChunkBlocks 8 (boot0ChunkTree.get 5 cIdx) inC =
        (cIdx + 1) * 128 +
          (walkInChunkBlocks 8 (boot0ChunkTree.get 5 cIdx) inC - 128) := by omega
    rw [hNextEq] at hSeg1
    obtain ⟨P2, hSeg2⟩ :=
      walkChunks_sound n (cIdx + 1)
        (walkInChunkBlocks 8 (boot0ChunkTree.get 5 cIdx) inC - 128)
        (by omega) (by omega) (by omega)
    have hIdxEq : cIdx + 1 + n = cIdx + (n + 1) := by omega
    rw [hIdxEq] at hSeg2
    exact ⟨_, hSeg1.trans hSeg2⟩

private theorem inBoot0CodeStream_even_and_lt (off : Nat) (hIn : InBoot0CodeStream off) :
    off % 2 = 0 ∧ off < boot0CodeLimit := by
  induction hIn with
  | tramp0 => decide
  | tramp1 => decide
  | start  => decide
  | @step16 o _ _ hLt _ ih => exact ⟨by omega, hLt⟩
  | @step32 o _ _ hLt _ ih => exact ⟨by omega, hLt⟩

private theorem not_inBoot0CodeStream_30a6 : ¬ InBoot0CodeStream 0x30a6 := by
  obtain ⟨P1, hS1⟩ := walkChunks_sound 30 8  0 (by decide) (by decide) (by decide)
  obtain ⟨P2, hS2⟩ := walkChunks_sound 30 38 2 (by decide) (by decide) (by decide)
  obtain ⟨P3, hS3⟩ := walkChunks_sound 29 68 2 (by decide) (by decide) (by decide)
  rw [boot0_walk_leg1] at hS1; rw [boot0_walk_leg2] at hS2; rw [boot0_walk_leg3] at hS3
  have hTail := boot0_walk_tail_30a8
  have hS4 : ∃ P4, StreamAvoidsSeg 0x3082 0x30a8 P4 := by
    refine ⟨_, (((((((((((
      StreamAvoidsSeg.step16 (a := 0x3082) (by decide) (by decide) (by decide)
        hTail.1).trans
      (StreamAvoidsSeg.step32 (a := 0x3084) (by decide) (by decide) (by decide)
        hTail.2.1)).trans
      (StreamAvoidsSeg.step16 (a := 0x3088) (by decide) (by decide) (by decide)
        hTail.2.2.1)).trans
      (StreamAvoidsSeg.step16 (a := 0x308a) (by decide) (by decide) (by decide)
        hTail.2.2.2.1)).trans
      (StreamAvoidsSeg.step16 (a := 0x308c) (by decide) (by decide) (by decide)
        hTail.2.2.2.2.1)).trans
      (StreamAvoidsSeg.step32 (a := 0x308e) (by decide) (by decide) (by decide)
        hTail.2.2.2.2.2.1)).trans
      (StreamAvoidsSeg.step32 (a := 0x3092) (by decide) (by decide) (by decide)
        hTail.2.2.2.2.2.2.1)).trans
      (StreamAvoidsSeg.step16 (a := 0x3096) (by decide) (by decide) (by decide)
        hTail.2.2.2.2.2.2.2.1)).trans
      (StreamAvoidsSeg.step32 (a := 0x3098) (by decide) (by decide) (by decide)
        hTail.2.2.2.2.2.2.2.2.1)).trans
      (StreamAvoidsSeg.step32 (a := 0x309c) (by decide) (by decide) (by decide)
        hTail.2.2.2.2.2.2.2.2.2.1)).trans
      (StreamAvoidsSeg.step32 (a := 0x30a0) (by decide) (by decide) (by decide)
        hTail.2.2.2.2.2.2.2.2.2.2.1)).trans
      (StreamAvoidsSeg.step32 (a := 0x30a4) (by decide) (by decide) (by decide)
        hTail.2.2.2.2.2.2.2.2.2.2.2.1)⟩
  obtain ⟨P4, hS4⟩ := hS4
  obtain ⟨hStart, hPprop, hP16, hP32⟩ := ((hS1.trans hS2).trans hS3).trans hS4
  have hP0 := hStart.resolve_left (by decide)
  have hInv : ∀ x, InBoot0CodeStream x →
      x = 0x0000 ∨ x = 0x0300 ∨ (((P1 x ∨ P2 x) ∨ P3 x) ∨ P4 x) ∨ 0x30a8 ≤ x := by
    intro x hx
    induction hx with
    | tramp0 => exact Or.inl rfl
    | tramp1 => exact Or.inr (Or.inl rfl)
    | start  => exact Or.inr (Or.inr (Or.inl hP0))
    | @step16 o _ hGe _ hNe ih =>
      rcases ih with rfl | rfl | hp | hge30
      · omega
      · omega
      · rcases hP16 o hp hNe with hEq | hp'
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl hp'))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
    | @step32 o _ hGe _ hEq ih =>
      rcases ih with rfl | rfl | hp | hge30
      · omega
      · omega
      · rcases hP32 o hp hEq with hEq' | hp'
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl hp'))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  intro h30
  rcases hInv 0x30a6 h30 with h | h | hp | hge
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact (hPprop 0x30a6 hp).2.2 rfl
  · omega

private theorem boot0_code_stream_no_aes (off : Nat)
    (hIn : InBoot0CodeStream off) (h32 : (boot0U16At off).extractLsb' 0 2 = 3#2) :
    isAesEnc (boot0U32At off) = false := by
  obtain ⟨hEv, hLt⟩ := inBoot0CodeStream_even_and_lt off hIn
  have hNe14002 : off ≠ 0x14002 := fun heq =>
    boot0_walk_tail_30a8.2.2.2.2.2.2.2.2.2.2.2.2 (heq ▸ h32)
  have hLim : off + 4 ≤ boot0CodeLimit := by unfold boot0CodeLimit at *; omega
  have hNe30a6 : off ≠ 0x30a6 := fun heq => not_inBoot0CodeStream_30a6 (heq ▸ hIn)
  exact (checkEvenWordFast_implies off (boot0U32At off)
    (boot0_even_offsets_check off hEv hLim)).1 hNe30a6

/-! ## 4. Direct `symExecSteps_sound` + Spinlock Loop Verification for ALL 6 AMO Sites -/

/-- Direct decode certificate for ALL `6` RV32A instruction sites in `bao1x-boot0.img`
(`5` `amoor.w` + `1` `amoadd.w`). -/
public theorem boot0_all_6_amo_sites_decode :
    boot0FetchDecode 0x6000_23c0#32 = some (4, ⟨.AMO_W .add .s2 .a0 .a1⟩) ∧
    boot0FetchDecode 0x6000_394a#32 = some (4, ⟨.AMO_W .or  .a3 .a2 .a0⟩) ∧
    boot0FetchDecode 0x6001_39ec#32 = some (4, ⟨.AMO_W .or  .a1 .a2 .a3⟩) ∧
    boot0FetchDecode 0x6001_3a04#32 = some (4, ⟨.AMO_W .or  .a0 .a2 .a3⟩) ∧
    boot0FetchDecode 0x6001_3b10#32 = some (4, ⟨.AMO_W .or  .a5 .a3 .a4⟩) ∧
    boot0FetchDecode 0x6001_3b28#32 = some (4, ⟨.AMO_W .or  .a0 .a3 .a4⟩) := by
  decide

private def symAmoSite0Post : SymBlockState :=
  (symExecSteps 3 { pc := 0x6000_23b6#32, regs := SymRegs.empty }).getD
    { pc := 0#32, regs := SymRegs.empty }

private def symAmoSite1Post : SymBlockState :=
  (symExecSteps 5 { pc := 0x6000_393a#32, regs := SymRegs.empty }).getD
    { pc := 0#32, regs := SymRegs.empty }

private def symAmoSite2Post : SymBlockState :=
  (symExecSteps 5 { pc := 0x6001_39dc#32, regs := SymRegs.empty }).getD
    { pc := 0#32, regs := SymRegs.empty }

private def symAmoSite4Post : SymBlockState :=
  (symExecSteps 5 { pc := 0x6001_3b00#32, regs := SymRegs.empty }).getD
    { pc := 0#32, regs := SymRegs.empty }

private theorem symAmoBlocks_check :
    (symExecSteps 3 { pc := 0x6000_23b6#32, regs := SymRegs.empty }).isSome = true ∧
    symAmoSite0Post.pc = 0x6000_23c0#32 ∧
    symAmoSite0Post.regs.get .a0 = some SRAM_BASE ∧
    (symExecSteps 5 { pc := 0x6000_393a#32, regs := SymRegs.empty }).isSome = true ∧
    symAmoSite1Post.pc = 0x6000_394a#32 ∧
    symAmoSite1Post.regs.get .a2 = some ALLOC_LOCK_ADDR ∧
    (symExecSteps 5 { pc := 0x6001_39dc#32, regs := SymRegs.empty }).isSome = true ∧
    symAmoSite2Post.pc = 0x6001_39ec#32 ∧
    symAmoSite2Post.regs.get .a2 = some ALLOC_LOCK_ADDR ∧
    (symExecSteps 5 { pc := 0x6001_3b00#32, regs := SymRegs.empty }).isSome = true ∧
    symAmoSite4Post.pc = 0x6001_3b10#32 ∧
    symAmoSite4Post.regs.get .a3 = some ALLOC_LOCK_ADDR := by
  decide

private theorem regFile_set_get_ne (rf : RegFile 32) {rd r : Reg} (hne : r ≠ rd) (v : BitVec 32) :
    (rf.set rd v).get r = rf.get r := by
  cases rd <;> cases r <;> first | exact absurd rfl hne | rfl

private theorem require_access_evalMmio_local {w : Nat} (priv : Kraken.RISCV.PrivMode)
    (env : MmioEnv w) (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w))
    (access : Std.Rco (Kraken.AddressBound w) → (Unit → Effects w) → Effects w) {uCause : Nat}
    (hAcc : ∀ span ok, evalEffectsMmio priv env orig tick log (access span ok) uCause =
      evalEffectsMmio priv env orig tick log (ok ()) uCause)
    (addr bytes : BitVec w) (ok : Unit → Effects w) :
    evalEffectsMmio priv env orig tick log (Kraken.require_access access addr bytes ok) uCause =
      evalEffectsMmio priv env orig tick log (ok ()) uCause := by
  unfold Kraken.require_access; dsimp only; split
  · exact hAcc _ _
  · rw [hAcc, hAcc]

private theorem evalEffectsMmio_load_preserves_reg {env : MmioEnv 32}
    {orig : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)}
    {s : MachineData 32} {addr : BitVec 32} {mw : MemWidth}
    {ret : mw.type → MachineData 32 → Effects 32} {r : Reg}
    {resS : MachineState 32} {resLog : List (MmioEvent 32)} {uCause : Nat}
    (hCont : ∀ v d log' s' l', d.regs.get r = s.regs.get r →
      evalEffectsMmio .M env orig tick log' (ret v d) uCause = some (s', l') →
      s'.data.regs.get r = orig.data.regs.get r)
    (hEval : evalEffectsMmio .M env orig tick log (s.load addr mw ret) uCause =
      some (resS, resLog)) :
    resS.data.regs.get r = orig.data.regs.get r := by
  unfold MachineData.load at hEval
  split at hEval
  · simp only [evalEffectsMmio, mModeTrap, Option.some.injEq, Prod.mk.injEq] at hEval
    rw [← hEval.1]
  · rw [require_access_evalMmio_local _ _ _ _ _ .require_read_access (fun _ _ => rfl)] at hEval
    cases hMem : Mem.loadInt s.dmem addr mw.bytes with
    | some i => rw [hMem] at hEval; exact hCont (.ofInt mw.bits i) s log resS resLog rfl hEval
    | none =>
      rw [hMem] at hEval; dsimp only [evalEffectsMmio] at hEval
      exact hCont _ _ _ resS resLog rfl hEval

private theorem evalEffectsMmio_store_preserves_reg {env : MmioEnv 32}
    {orig : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)}
    {s : MachineData 32} {addr : BitVec 32} {mw : MemWidth} {v : mw.type}
    {ret : MachineData 32 → Effects 32} {r : Reg}
    {resS : MachineState 32} {resLog : List (MmioEvent 32)} {uCause : Nat}
    (hCont : ∀ d log' s' l', d.regs.get r = s.regs.get r →
      evalEffectsMmio .M env orig tick log' (ret d) uCause = some (s', l') →
      s'.data.regs.get r = orig.data.regs.get r)
    (hEval : evalEffectsMmio .M env orig tick log (s.store addr v ret) uCause =
      some (resS, resLog)) :
    resS.data.regs.get r = orig.data.regs.get r := by
  unfold MachineData.store at hEval
  split at hEval
  · simp only [evalEffectsMmio, mModeTrap, Option.some.injEq, Prod.mk.injEq] at hEval
    rw [← hEval.1]
  · rw [require_access_evalMmio_local _ _ _ _ _ .require_write_access (fun _ _ => rfl)] at hEval
    cases hMem : Mem.loadInt s.dmem addr mw.bytes with
    | some _ =>
      rw [hMem] at hEval; dsimp only at hEval
      exact hCont { s with dmem := Mem.storeInt s.dmem addr mw.bytes v.toInt }
        log resS resLog rfl hEval
    | none =>
      rw [hMem] at hEval; dsimp only [evalEffectsMmio] at hEval
      exact hCont _ _ resS resLog rfl hEval

private def spinOpPreservesReg (r : Reg) : Operation → Bool
  | .AMO_W _ rd _ _ => decide (r ≠ rd)
  | .ANDI rd _ _    => decide (r ≠ rd)
  | .ADD rd _ _     => decide (r ≠ rd)
  | .LB rd _        => decide (r ≠ rd)
  | .BEQ _ _ _      => true
  | .BNE _ _ _      => true
  | .JAL rd _       => decide (r ≠ rd)
  | .FENCE _ _      => true
  | _               => false

private theorem evalEffectsMmio_spinOp_preserves_reg {env : MmioEnv 32}
    {stIn : MachineState 32} {sz : Nat} {op : Operation} {r : Reg}
    {tick : Nat} {log : List (MmioEvent 32)}
    {resS : MachineState 32} {resLog : List (MmioEvent 32)} {uCause : Nat}
    (hPres : spinOpPreservesReg r op = true)
    (hEval : evalEffectsMmio .M env stIn tick log (execDecoded bao1xCfg stIn sz ⟨op⟩ .done)
      uCause = some (resS, resLog)) :
    resS.data.regs.get r = stIn.data.regs.get r := by
  cases op with
  | AMO_W amo rd rs1 rs2 =>
    have hne : r ≠ rd := of_decide_eq_true hPres
    unfold execDecoded Instr.interp Operation.interp at hEval
    dsimp only [Config.hasA, bao1xCfg] at hEval
    refine evalEffectsMmio_load_preserves_reg (fun v d log1 s1 l1 hd1 hE1 => ?_) hEval
    refine evalEffectsMmio_store_preserves_reg (fun d2 log2 s2 l2 hd2 hE2 => ?_) hE1
    unfold MachineData.setReg at hE2
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hE2
    rw [← hE2.1]; dsimp only; rw [regFile_set_get_ne _ hne, hd2, hd1]
  | ANDI rd rs1 imm | ADD rd rs1 rs2 =>
    have hne : r ≠ rd := of_decide_eq_true hPres
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
    rw [← hEval.1]; dsimp only; exact regFile_set_get_ne _ hne _
  | LB rd src =>
    have hne : r ≠ rd := of_decide_eq_true hPres
    unfold execDecoded Instr.interp Operation.interp at hEval
    refine evalEffectsMmio_load_preserves_reg (fun v d log1 s1 l1 hd1 hE1 => ?_) hEval
    unfold MachineData.setReg at hE1
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hE1
    rw [← hE1.1]; dsimp only; rw [regFile_set_get_ne _ hne, hd1]
  | BEQ rs1 rs2 tgt | BNE rs1 rs2 tgt =>
    unfold execDecoded Instr.interp Operation.interp at hEval
    dsimp only at hEval
    split at hEval
    · split at hEval <;>
        (simp only [evalEffectsMmio, mModeTrap, Option.some.injEq, Prod.mk.injEq] at hEval
         rw [← hEval.1])
    · simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval; rw [← hEval.1]
  | JAL rd tgt =>
    have hne : r ≠ rd := of_decide_eq_true hPres
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
    dsimp only at hEval
    split at hEval
    · simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
      rw [← hEval.1]; dsimp only; exact regFile_set_get_ne _ hne _
    · simp only [evalEffectsMmio, mModeTrap, Option.some.injEq, Prod.mk.injEq] at hEval
      rw [← hEval.1]
  | FENCE p s =>
    unfold execDecoded Instr.interp Operation.interp at hEval
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval; rw [← hEval.1]
  | _ => cases hPres

private theorem boot0Step_spinOp_preserves_reg_gen (img : ByteArray) {env : MmioEnv 32}
    {s s' : MmioState 32} {pc : BitVec 32} {sz : Nat} {op : Operation} {r : Reg}
    (hPc : s.mach.pc = pc64 pc)
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ⟨op⟩ .done)
    (hPres : spinOpPreservesReg r op = true)
    (hStep : MmioByteStep bao1xCfg img BOOT0_START env s s') :
    s'.mach.data.regs.get r = s.mach.data.regs.get r := by
  rcases hStep with ⟨_, hEval⟩
  dsimp only at hEval
  generalize hStIn :
    (⟨{ s.mach.data with csrs := { s.mach.data.csrs with mip := env.extMip s.tick } },
      s.mach.pc⟩ : MachineState 32) = stIn at hEval
  cases hEv : evalEffectsMmio bao1xCfg.priv env stIn s.tick s.mmioLog
      (stepB bao1xCfg img BOOT0_START stIn .done)
      (unalignedCauseOfStep bao1xCfg img BOOT0_START s.mach.pc) with
  | none => rw [hEv] at hEval; exact False.elim hEval
  | some res =>
    rcases res with ⟨mach', log'⟩
    rw [hEv] at hEval; subst hEval
    have hRegsEq : stIn.data.regs = s.mach.data.regs := by rw [← hStIn]
    have hStInPc : stIn = ⟨stIn.data, pc64 pc⟩ := by rw [← hStIn, hPc]
    rw [hStInPc, hStepB] at hEv
    exact (evalEffectsMmio_spinOp_preserves_reg hPres hEv).trans (by rw [hRegsEq])

private theorem boot0Step_spinOp_preserves_reg {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {op : Operation} {r : Reg}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hPres : spinOpPreservesReg r op = true)
    (hStep : Boot0Step env s s') :
    s'.mach.data.regs.get r = s.mach.data.regs.get r :=
  boot0Step_spinOp_preserves_reg_gen bao1xBoot0Bytes hPc
    (stepB_of_boot0FetchDecode hDec) hPres hStep

private def pcPreservesRegCheck (r : Reg) (pc : BitVec 32) : Bool :=
  match boot0FetchDecode pc with
  | some (_, ⟨op⟩) => spinOpPreservesReg r op
  | none => false

private theorem spinLoops_preserve_lock_regs_check :
    spinLoop1Pcs.all (pcPreservesRegCheck .a2) = true ∧
    spinLoop2Pcs.all (pcPreservesRegCheck .a2) = true ∧
    spinLoop3Pcs.all (pcPreservesRegCheck .a3) = true := by
  decide

private theorem boot0Step_preserves_reg_of_loop {env : MmioEnv 32}
    {pcs : List (BitVec 32)} {r : Reg}
    (hAll : pcs.all (pcPreservesRegCheck r) = true)
    {s s' : MmioState 32} {pc : BitVec 32}
    (hPc : s.mach.pc = pc64 pc) (hMem : pc ∈ pcs) (hStep : Boot0Step env s s') :
    s'.mach.data.regs.get r = s.mach.data.regs.get r := by
  have hChk : pcPreservesRegCheck r pc = true := (List.all_eq_true.mp hAll) pc hMem
  unfold pcPreservesRegCheck at hChk
  cases hd : boot0FetchDecode pc with
  | none => rw [hd] at hChk; cases hChk
  | some p =>
    rcases p with ⟨sz, ⟨op⟩⟩
    rw [hd] at hChk
    exact boot0Step_spinOp_preserves_reg hPc hd hChk hStep

/-- **Theorem 3 (`bao1xBoot0_discharges_auditCaveats`, `<= std3`):**
Kernel-checked static & symbolic discharge of Baochip-1x's silicon `AuditCaveats` directly on
`bao1x-boot0.img`:
1. **`boot0AuditCaveats.holds`:**
   - **Zero AES (`Zknd`/`Zkne`)** across the entire executable code stream (`noAesMemStall`),
   - **Zero `SFENCE.VMA` and zero `satp` (`0x180`) CSR instructions** across every even offset in
     `[0x0000, 0x14004)` + pure M-mode CSR discipline (`tlbSingleHitDiscipline`),
   - **Zero `LR.W`/`SC.W`**, exact `5` `amoor.w` sites (`0x6000_394a`, `0x6001_39ec`,
     `0x6001_3a04`, `0x6001_3b10`, `0x6001_3b28`) and exact `1` `amoadd.w` site (`0x6000_23c0`)
     across `[0x0000, 0x14004)`.
2. **Direct `symExecSteps_sound` + Spinlock Loop Invariance (`noIoAtomics`):**
   - `0x6000_23b6 → 0x6000_23c0` (`amoadd.w s2, a1, (a0)`): targets `a0 = SRAM_BASE = 0x6100_0000`
     (`boot0Aperture = .m2`, `hwIsIoRange = 0#1`),
   - `0x6000_393a → 0x6000_394a` (`amoor.w a3, a0, (a2)`): targets `a2 = ALLOC_LOCK_ADDR =
     0x6100_0008`, and `spinLoop1Pcs` preserves `a2` across every retry step,
   - `0x6001_39dc → 0x6001_39ec` (`amoor.w a1, a3, (a2)`) & `0x6001_3a04` (`amoor.w a0, a3, (a2)`):
     targets `a2 = ALLOC_LOCK_ADDR = 0x6100_0008`, and `spinLoop2Pcs` preserves `a2` across every
     step inside the spinlock loop,
   - `0x6001_3b00 → 0x6001_3b10` (`amoor.w a5, a4, (a3)`) & `0x6001_3b28` (`amoor.w a0, a4, (a3)`):
     targets `a3 = ALLOC_LOCK_ADDR = 0x6100_0008`, and `spinLoop3Pcs` preserves `a3` across every
     step inside the spinlock loop. -/
public theorem bao1xBoot0_discharges_auditCaveats (env : MmioEnv 32) :
    boot0AuditCaveats.holds ∧
    -- Exact instruction decode at all 6 atomic sites (5 amoor.w + 1 amoadd.w)
    (boot0FetchDecode 0x6000_23c0#32 = some (4, ⟨.AMO_W .add .s2 .a0 .a1⟩) ∧
     boot0FetchDecode 0x6000_394a#32 = some (4, ⟨.AMO_W .or  .a3 .a2 .a0⟩) ∧
     boot0FetchDecode 0x6001_39ec#32 = some (4, ⟨.AMO_W .or  .a1 .a2 .a3⟩) ∧
     boot0FetchDecode 0x6001_3a04#32 = some (4, ⟨.AMO_W .or  .a0 .a2 .a3⟩) ∧
     boot0FetchDecode 0x6001_3b10#32 = some (4, ⟨.AMO_W .or  .a5 .a3 .a4⟩) ∧
     boot0FetchDecode 0x6001_3b28#32 = some (4, ⟨.AMO_W .or  .a0 .a3 .a4⟩)) ∧
    -- Direct `symExecSteps_sound` setup-block address proofs targeting M2 non-IO SRAM
    (∀ st : MmioState 32,
      st.mach.pc = pc64 0x6000_23b6#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st', Boot0Steps env 3 st st' ∧ st'.mach.pc = pc64 0x6000_23c0#32 ∧
        st'.mach.data.regs.get .a0 = SRAM_BASE ∧
        boot0Aperture (st'.mach.data.regs.get .a0) = .m2 ∧
        hwIsIoRange (st'.mach.data.regs.get .a0) = 0#1) ∧
    (∀ st : MmioState 32,
      st.mach.pc = pc64 0x6000_393a#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st', Boot0Steps env 5 st st' ∧ st'.mach.pc = pc64 0x6000_394a#32 ∧
        st'.mach.data.regs.get .a2 = ALLOC_LOCK_ADDR ∧
        boot0Aperture (st'.mach.data.regs.get .a2) = .m2 ∧
        hwIsIoRange (st'.mach.data.regs.get .a2) = 0#1) ∧
    (∀ st : MmioState 32,
      st.mach.pc = pc64 0x6001_39dc#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st', Boot0Steps env 5 st st' ∧ st'.mach.pc = pc64 0x6001_39ec#32 ∧
        st'.mach.data.regs.get .a2 = ALLOC_LOCK_ADDR ∧
        boot0Aperture (st'.mach.data.regs.get .a2) = .m2 ∧
        hwIsIoRange (st'.mach.data.regs.get .a2) = 0#1) ∧
    (∀ st : MmioState 32,
      st.mach.pc = pc64 0x6001_3b00#32 → Bao1xMmioMemLayout st.mach.data.dmem →
      ∃ st', Boot0Steps env 5 st st' ∧ st'.mach.pc = pc64 0x6001_3b10#32 ∧
        st'.mach.data.regs.get .a3 = ALLOC_LOCK_ADDR ∧
        boot0Aperture (st'.mach.data.regs.get .a3) = .m2 ∧
        hwIsIoRange (st'.mach.data.regs.get .a3) = 0#1) ∧
    -- Spinlock loop invariance keeping base registers pinned to `0x6100_0008`
    (∀ s s' pc, s.mach.pc = pc64 pc → pc ∈ spinLoop1Pcs → Boot0Step env s s' →
      s'.mach.data.regs.get .a2 = s.mach.data.regs.get .a2) ∧
    (∀ s s' pc, s.mach.pc = pc64 pc → pc ∈ spinLoop2Pcs → Boot0Step env s s' →
      s'.mach.data.regs.get .a2 = s.mach.data.regs.get .a2) ∧
    (∀ s s' pc, s.mach.pc = pc64 pc → pc ∈ spinLoop3Pcs → Boot0Step env s s' →
      s'.mach.data.regs.get .a3 = s.mach.data.regs.get .a3) := by
  have hCaveats : boot0AuditCaveats.holds := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro off hIn h32
      exact boot0_code_stream_no_aes off hIn h32
    · refine ⟨fun off hEv hLim => ?_, by decide, by decide⟩
      obtain ⟨_, _, _, _, hLr, hOr, hAdd, hAmo⟩ :=
        checkEvenWordFast_implies off (boot0U32At off) (boot0_even_offsets_check off hEv hLim)
      refine ⟨hLr, ⟨hOr, fun hm => boot0_6_amo_sites_concrete.1 off hm⟩,
        ⟨hAdd, fun hm => hm ▸ boot0_6_amo_sites_concrete.2.1⟩,
        ⟨hAmo, fun hm => boot0_6_amo_sites_concrete.2.2 off hm⟩⟩
    · intro off hEv hLim
      obtain ⟨_, hSf, hSa, _, _, _, _, _⟩ :=
        checkEvenWordFast_implies off (boot0U32At off) (boot0_even_offsets_check off hEv hLim)
      exact ⟨hSf, hSa⟩
    · intro off hEv hLim
      exact (checkEvenWordFast_implies off (boot0U32At off)
        (boot0_even_offsets_check off hEv hLim)).2.2.2.1
  have hSym := symAmoBlocks_check
  have hS0 : symExecSteps 3 { pc := 0x6000_23b6#32, regs := SymRegs.empty } =
      some symAmoSite0Post := by
    unfold symAmoSite0Post
    cases hx : symExecSteps 3 { pc := 0x6000_23b6#32, regs := SymRegs.empty } with
    | none => rw [hx] at hSym; simp at hSym
    | some _ => rfl
  have hS1 : symExecSteps 5 { pc := 0x6000_393a#32, regs := SymRegs.empty } =
      some symAmoSite1Post := by
    unfold symAmoSite1Post
    cases hx : symExecSteps 5 { pc := 0x6000_393a#32, regs := SymRegs.empty } with
    | none => rw [hx] at hSym; simp at hSym
    | some _ => rfl
  have hS2 : symExecSteps 5 { pc := 0x6001_39dc#32, regs := SymRegs.empty } =
      some symAmoSite2Post := by
    unfold symAmoSite2Post
    cases hx : symExecSteps 5 { pc := 0x6001_39dc#32, regs := SymRegs.empty } with
    | none => rw [hx] at hSym; simp at hSym
    | some _ => rfl
  have hS4 : symExecSteps 5 { pc := 0x6001_3b00#32, regs := SymRegs.empty } =
      some symAmoSite4Post := by
    unfold symAmoSite4Post
    cases hx : symExecSteps 5 { pc := 0x6001_3b00#32, regs := SymRegs.empty } with
    | none => rw [hx] at hSym; simp at hSym
    | some _ => rfl
  refine ⟨hCaveats, boot0_all_6_amo_sites_decode, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st hPc hLayout
    obtain ⟨st', hSteps, _, ⟨hPc', hRegs', _⟩, _, _⟩ :=
      symExecSteps_from_empty env 3 0x6000_23b6#32 hPc hLayout hS0
    have ha0 : st'.mach.data.regs.get .a0 = SRAM_BASE := hRegs' .a0 SRAM_BASE hSym.2.2.1
    exact ⟨st', hSteps, by rw [hPc', hSym.2.1], ha0, by rw [ha0]; decide, by rw [ha0]; decide⟩
  · intro st hPc hLayout
    obtain ⟨st', hSteps, _, ⟨hPc', hRegs', _⟩, _, _⟩ :=
      symExecSteps_from_empty env 5 0x6000_393a#32 hPc hLayout hS1
    have ha2 : st'.mach.data.regs.get .a2 = ALLOC_LOCK_ADDR :=
      hRegs' .a2 ALLOC_LOCK_ADDR hSym.2.2.2.2.2.1
    exact ⟨st', hSteps, by rw [hPc', hSym.2.2.2.2.1], ha2,
      by rw [ha2]; decide, by rw [ha2]; decide⟩
  · intro st hPc hLayout
    obtain ⟨st', hSteps, _, ⟨hPc', hRegs', _⟩, _, _⟩ :=
      symExecSteps_from_empty env 5 0x6001_39dc#32 hPc hLayout hS2
    have ha2 : st'.mach.data.regs.get .a2 = ALLOC_LOCK_ADDR :=
      hRegs' .a2 ALLOC_LOCK_ADDR hSym.2.2.2.2.2.2.2.2.1
    exact ⟨st', hSteps, by rw [hPc', hSym.2.2.2.2.2.2.2.1], ha2,
      by rw [ha2]; decide, by rw [ha2]; decide⟩
  · intro st hPc hLayout
    obtain ⟨st', hSteps, _, ⟨hPc', hRegs', _⟩, _, _⟩ :=
      symExecSteps_from_empty env 5 0x6001_3b00#32 hPc hLayout hS4
    have ha3 : st'.mach.data.regs.get .a3 = ALLOC_LOCK_ADDR :=
      hRegs' .a3 ALLOC_LOCK_ADDR hSym.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨st', hSteps, by rw [hPc', hSym.2.2.2.2.2.2.2.2.2.2.1], ha3,
      by rw [ha3]; decide, by rw [ha3]; decide⟩
  · intro s s' pc hPc hMem hStep
    exact boot0Step_preserves_reg_of_loop spinLoops_preserve_lock_regs_check.1 hPc hMem hStep
  · intro s s' pc hPc hMem hStep
    exact boot0Step_preserves_reg_of_loop spinLoops_preserve_lock_regs_check.2.1 hPc hMem hStep
  · intro s s' pc hPc hMem hStep
    exact boot0Step_preserves_reg_of_loop spinLoops_preserve_lock_regs_check.2.2 hPc hMem hStep

/-! ## 5. Axiom Hygiene Audit (`<= std3`, zero `sorry`, zero `native_decide`, zero `bv_decide`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_discharges_auditCaveats'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_discharges_auditCaveats

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
