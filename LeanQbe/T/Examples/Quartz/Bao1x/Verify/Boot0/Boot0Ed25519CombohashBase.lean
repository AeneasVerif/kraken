/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ProofKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSymV2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1MemProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Phase-2B Tier-4A: Hardware `COMBOHASH` SHA-256 & SHA-512 Driver Machine-Code Verification
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CombohashBase`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide`, zero-warning machine-code proofs directly over `Boot0Steps` on the official
`93,296`-byte `v0.10.0` `bao1x-boot0.img`:
1. `bao1xBoot0_combohash_sha256_compress_block_correct` (`0x6001_3ccc`, `30` insns)
2. `bao1xBoot0_combohash_sha512_compress_blocks_correct` (`0x6001_3d22`, `62` insns)
3. `bao1xBoot0_sha512_finalize_correct` (`0x6000_6d02`, `193` insns)
4. `bao1xBoot0_combohash_drivers_nonvacuous` (concrete zero-hypothesis witness for all 3 drivers)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. R82-Compatible (`rfl`-Identical) `CombohashDriver` Definitions -/

namespace CombohashDriver

public section

@[expose] def PC_SHA256_COMPRESS_BLOCK  : BitVec 32 := 0x6001_3ccc#32
@[expose] def PC_SHA512_COMPRESS_BLOCKS : BitVec 32 := 0x6001_3d22#32
@[expose] def PC_SHA512_FINALIZE        : BitVec 32 := 0x6000_6d02#32

@[expose] def COMBOHASH_SFR_CRFUNC : BitVec 32 := HW_COMBOHASH_BASE + 0x00#32
@[expose] def COMBOHASH_SFR_AR     : BitVec 32 := HW_COMBOHASH_BASE + 0x04#32
@[expose] def COMBOHASH_SFR_FR     : BitVec 32 := HW_COMBOHASH_BASE + 0x0c#32
@[expose] def COMBOHASH_SFR_OPT1   : BitVec 32 := HW_COMBOHASH_BASE + 0x10#32
@[expose] def COMBOHASH_SFR_OPT2   : BitVec 32 := HW_COMBOHASH_BASE + 0x14#32
@[expose] def COMBOHASH_SFR_OPT3   : BitVec 32 := HW_COMBOHASH_BASE + 0x18#32
@[expose] def COMBOHASH_SFR_MSG    : BitVec 32 := HW_COMBOHASH_BASE + 0x30#32
@[expose] def COMBOHASH_SFR_HOUT   : BitVec 32 := HW_COMBOHASH_BASE + 0x34#32

@[expose] def COMBOHASH_OPT3_HASH_SWAP : BitVec 32 := 0xb0#32
@[expose] def COMBOHASH_FR_CLEAR_ALL   : BitVec 32 := 0x0f#32
@[expose] def COMBOHASH_AR_START       : BitVec 32 := 0x5a#32

/-- `rfl`-identical to `Boot0HashAndKatProof.CombohashDoneLiveness`. -/
@[expose] def CombohashDoneLiveness (env : MmioEnv 32) : Prop :=
  ∀ t : Nat, ∃ k : Nat,
    env.mmioRead (t + 3 * k) (HW_COMBOHASH_BASE + 0x00c#32) 32 &&& 1#32 = 1#32

/-- `rfl`-identical to `Boot0ValidateGates.MemBytesAt`. -/
@[expose] def MemBytesAt (dmem : Mem 32) (base : BitVec 32) (bs : List UInt8) : Prop :=
  ∀ i < bs.length,
    Mem.loadInt dmem (base + BitVec.ofNat 32 i) 1 = some ((bs.getD i 0).toNat : Int)

/-- `rfl`-identical to R82 `Boot0ValidateSound.bytesU32LEAt`. -/
@[expose] def bytesU32LEAt (bs : List UInt8) (off : Nat) : BitVec 32 :=
  let b0 := (bs.getD off 0).toNat; let b1 := (bs.getD (off + 1) 0).toNat
  let b2 := (bs.getD (off + 2) 0).toNat; let b3 := (bs.getD (off + 3) 0).toNat
  BitVec.ofNat 32 (b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24))

/-- `rfl`-identical to `Boot0ValidateSound.sha512HasherStateBytesWithPad`: `168`-byte layout of
`bao1x_hal::sha512::Sha512` parameterized by arbitrary `4`-byte internal padding `pad1` (bytes
`28..31`) and `7`-byte trailing padding `pad2` (bytes `161..167`). -/
@[expose] def sha512HasherStateBytesWithPad (payload pad1 pad2 : List UInt8) : List UInt8 :=
  let blocks := payload.length / 128; let rem := payload.length % 128
  let tail := payload.drop (128 * blocks)
  let u32LE (w : BitVec 32) : List UInt8 :=
    [ UInt8.ofBitVec (w.setWidth 8), UInt8.ofBitVec ((w >>> 8).setWidth 8),
      UInt8.ofBitVec ((w >>> 16).setWidth 8), UInt8.ofBitVec ((w >>> 24).setWidth 8) ]
  let u128LE (n : Nat) : List UInt8 :=
    (List.range 16).map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)
  u32LE (HW_SEG_LKEY_MEM + 0x600#32) ++ u32LE 16#32 ++ u128LE blocks ++
  u32LE HW_COMBOHASH_BASE ++ pad1 ++
  tail ++ List.replicate (128 - rem) 0 ++ [UInt8.ofNat rem] ++ pad2

/-- `rfl`-identical to R82 `Boot0ValidateSound.sha512HasherStateBytes`. -/
@[expose] def sha512HasherStateBytes (payload : List UInt8) : List UInt8 :=
  let blocks := payload.length / 128; let rem := payload.length % 128
  let tail := payload.drop (128 * blocks)
  let u32LE (w : BitVec 32) : List UInt8 :=
    [ UInt8.ofBitVec (w.setWidth 8), UInt8.ofBitVec ((w >>> 8).setWidth 8),
      UInt8.ofBitVec ((w >>> 16).setWidth 8), UInt8.ofBitVec ((w >>> 24).setWidth 8) ]
  let u128LE (n : Nat) : List UInt8 :=
    (List.range 16).map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)
  u32LE (HW_SEG_LKEY_MEM + 0x600#32) ++ u32LE 16#32 ++ u128LE blocks ++
  u32LE HW_COMBOHASH_BASE ++ List.replicate 4 0 ++
  tail ++ List.replicate (128 - rem) 0 ++ [UInt8.ofNat rem] ++ List.replicate 7 0

theorem sha512HasherStateBytesWithPad_zero (payload : List UInt8) :
    sha512HasherStateBytesWithPad payload (List.replicate 4 0) (List.replicate 7 0) =
      sha512HasherStateBytes payload := rfl

theorem sha512HasherStateBytesWithPad_length (payload pad1 pad2 : List UInt8)
    (hp1 : pad1.length = 4) (hp2 : pad2.length = 7) :
    (sha512HasherStateBytesWithPad payload pad1 pad2).length = 168 := by
  unfold sha512HasherStateBytesWithPad; dsimp only
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range, List.length_replicate, List.length_drop, hp1, hp2]
  have hMod : payload.length - 128 * (payload.length / 128) = payload.length % 128 :=
    Nat.sub_eq_of_eq_add (Nat.add_comm _ _ ▸ (Nat.div_add_mod payload.length 128).symm)
  rw [hMod, Nat.add_assoc _ (payload.length % 128),
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ (by decide)))]

/-- Ordered M0 `COMBOHASH` SHA-256 1-block (`64`-byte) DMA & trigger write sequence. -/
@[expose] def combohashSha256BlockWrites (blk : List UInt8) : List (MmioEvent 32) :=
  ((List.range 16).map fun j =>
    MmioEvent.write (HW_SEG_LKEY_MEM + 0x400#32 + BitVec.ofNat 32 (4 * j))
      (bytesU32LEAt blk (4 * j)) 32) ++
  [ MmioEvent.write COMBOHASH_SFR_MSG 0#32 32, MmioEvent.write COMBOHASH_SFR_HOUT 0#32 32,
    MmioEvent.write COMBOHASH_SFR_OPT1 0#32 32, MmioEvent.write COMBOHASH_SFR_CRFUNC 0#32 32,
    MmioEvent.write COMBOHASH_SFR_OPT3 COMBOHASH_OPT3_HASH_SWAP 32,
    MmioEvent.write COMBOHASH_SFR_FR COMBOHASH_FR_CLEAR_ALL 32,
    MmioEvent.write COMBOHASH_SFR_AR COMBOHASH_AR_START 32 ]

/-- `rfl`-identical to R82 `Boot0ValidateSound.combohashSha512ChunkWrites`. -/
@[expose] def combohashSha512ChunkWrites (chunk : List UInt8) (nBlocks : Nat) :
    List (MmioEvent 32) :=
  ((List.range (32 * nBlocks)).map fun j =>
    MmioEvent.write (HW_SEG_LKEY_MEM + 0x400#32 + BitVec.ofNat 32 (4 * j))
      (bytesU32LEAt chunk (4 * j)) 32) ++
  [ MmioEvent.write (HW_COMBOHASH_BASE + 0x10#32) (BitVec.ofNat 32 (nBlocks - 1)) 32,
    MmioEvent.write HW_COMBOHASH_BASE 1#32 32,
    MmioEvent.write (HW_COMBOHASH_BASE + 0x04#32) 0x5a#32 32 ]

/-- `rfl`-identical to R82 `Boot0ValidateSound.combohashPrefixWritesAux`. -/
@[expose] def combohashPrefixWritesAux : Nat → List UInt8 → List (MmioEvent 32)
  | 0, _ => []
  | fuel + 1, bs =>
    let remBlocks := bs.length / 128
    if remBlocks = 0 then []
    else
      let c := min remBlocks 4
      combohashSha512ChunkWrites (bs.take (128 * c)) c ++
        combohashPrefixWritesAux fuel (bs.drop (128 * c))

/-- `rfl`-identical to R82 `Boot0ValidateSound.combohashPrefixWrites`. -/
@[expose] def combohashPrefixWrites (prefixBytes : List UInt8) : List (MmioEvent 32) :=
  combohashPrefixWritesAux (prefixBytes.length / 128) prefixBytes

/-- `rfl`-identical to R82 `Boot0ValidateSound.combohashBlockStreamWritesAux`. -/
@[expose] def combohashBlockStreamWritesAux : Nat → List UInt8 → List (MmioEvent 32)
  | 0, _ => []
  | n + 1, bs => combohashSha512ChunkWrites (bs.take 128) 1 ++
      combohashBlockStreamWritesAux n (bs.drop 128)

/-- `rfl`-identical to R82 `Boot0ValidateSound.combohashBlockStreamWrites`. -/
@[expose] def combohashBlockStreamWrites (bs : List UInt8) : List (MmioEvent 32) :=
  combohashBlockStreamWritesAux (bs.length / 128) bs

/-- `rfl`-identical to R82 `Boot0ValidateSound.combohashDigestReadEvents`. -/
@[expose] def combohashDigestReadEvents (digest64 : List UInt8) : List (MmioEvent 32) :=
  ((List.range 8).map fun w =>
    [ MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4))
        (bytesU32LEAt digest64 (8 * w + 4)) 32,
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w))
        (bytesU32LEAt digest64 (8 * w)) 32 ]).flatten

end -- public section
end CombohashDriver

open CombohashDriver

public section

/-! ## 2. `CryptoSymV2` Layout-Preserving Engine, MMIO Stepper, & Poll Loop -/

theorem chSep {P Q : Mem 32 → Prop} {m : Mem 32} (h : P m)
    (hEq : P = Q := by sep_perm) : Q m := hEq ▸ h

theorem sram_top_lt_pow32_ch : SRAM_TOP.toNat < 2 ^ 32 := by decide

private theorem bv32_add_toNat_sram {b : BitVec 32} {n m : Nat}
    (h : InSramSpan b n) (hm : m ≤ n) : (b + BitVec.ofNat 32 m).toNat = b.toNat + m := by
  have hSum : b.toNat + m < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hm _) (Nat.lt_of_le_of_lt h.2 sram_top_lt_pow32_ch)
  have hmLt : m < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left m b.toNat) hSum
  rw [bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ hmLt]; exact hSum),
      bv32_ofNat_toNat_lt _ hmLt]

theorem chSramSub {b : BitVec 32} {n m len : Nat}
    (h : InSramSpan b n) (hml : m + len ≤ n) : InSramSpan (b + BitVec.ofNat 32 m) len := by
  have hm : m ≤ n := Nat.le_trans (Nat.le_add_right m len) hml
  exact ⟨by rw [bv32_add_toNat_sram h hm]; exact Nat.le_trans h.1 (Nat.le_add_right _ _),
    by rw [bv32_add_toNat_sram h hm, Nat.add_assoc]
       exact Nat.le_trans (Nat.add_le_add_left hml _) h.2⟩

theorem bv32_al_sram {b : BitVec 32} {n m : Nat}
    (h : InSramSpan b n) (hm : m ≤ n) (hb : b.toNat % 4 = 0) (hm4 : m % 4 = 0) :
    (b + BitVec.ofNat 32 m).toNat % 4 = 0 := by
  rw [bv32_add_toNat_sram h hm, Nat.add_mod, hb, hm4]

theorem bv32_nw_sram {b : BitVec 32} {n m len : Nat}
    (h : InSramSpan b n) (hml : m + len ≤ n) : (b + BitVec.ofNat 32 m).toNat + len < 2 ^ 32 := by
  have hm : m ≤ n := Nat.le_trans (Nat.le_add_right m len) hml
  rw [bv32_add_toNat_sram h hm, Nat.add_assoc]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hml _) (Nat.lt_of_le_of_lt h.2 sram_top_lt_pow32_ch)

theorem bv32_ult_add (a : BitVec 32) (x y : Nat) (hx : a.toNat + x < 2 ^ 32)
    (hy : a.toNat + y < 2 ^ 32) :
    (a + BitVec.ofNat 32 x).ult (a + BitVec.ofNat 32 y) = decide (x < y) := by
  have hxLt : x < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hx
  have hyLt : y < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hy
  rw [BitVec.ult, bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ hxLt]; exact hx),
      bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ hyLt]; exact hy),
      bv32_ofNat_toNat_lt _ hxLt, bv32_ofNat_toNat_lt _ hyLt]
  by_cases h : x < y
  · rw [decide_eq_true h, decide_eq_true (Nat.add_lt_add_left h _)]
  · rw [decide_eq_false h, decide_eq_false (fun h' => h (Nat.lt_of_add_lt_add_left h'))]

theorem hasOrderedMmio_rev_self :
    ∀ evs : List (MmioEvent 32), HasOrderedMmio evs.reverse evs
  | [] => trivial | [_] => List.mem_cons_self ..
  | _ :: e' :: rest =>
    ⟨(e' :: rest).reverse, [], by rw [List.reverse_cons], hasOrderedMmio_rev_self (e' :: rest)⟩

theorem hasOrderedMmio_append_pfx {a b xs : List (MmioEvent 32)}
    (hx : HasOrderedMmio b xs) : HasOrderedMmio (a ++ b) xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons _ rs ih =>
    cases rs with
    | nil => exact List.mem_append_right a hx
    | cons _ _ =>
      rcases hx with ⟨p', s', rfl, hr⟩
      exact ⟨a ++ p', s', by rw [List.append_assoc, List.append_cons], ih hr⟩

theorem hasOrderedMmio_join {p1 p2 s1 s2 : List (MmioEvent 32)}
    (h1 : HasOrderedMmio p1 s1) (h2 : HasOrderedMmio p2 s2) :
    HasOrderedMmio (p2 ++ p1) (s1 ++ s2) := by
  have hSeg := HasOrderedMmio.of_segments [] [(p1, s1), (p2, s2)] (by
    intro seg hseg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl <;> assumption)
  simpa using hSeg

private theorem boot0Loop_iter {env : MmioEnv 32} {n : Nat} {Inv : Nat → MmioState 32 → Prop}
    (hStep : ∀ i s, Inv i s → i < n → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s') :
    ∀ m i s, i + m ≤ n → Inv i s → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + m) s'
  | 0, _, s, _, hi => ⟨0, s, .refl _, hi⟩
  | m + 1, i, s, hm, hi => by
      have hEq : i + 1 + m = i + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]
      obtain ⟨k1, s1, h1, hI1⟩ := hStep i s hi
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos m)) hm)
      obtain ⟨k2, s2, h2, hI2⟩ := boot0Loop_iter hStep m (i + 1) s1 (hEq.symm ▸ hm) hI1
      rw [hEq] at hI2; exact ⟨k1 + k2, s2, h1.trans h2, hI2⟩

/-! ### `CryptoSymV2` Layout Preservation (`Bao1xMmioMemLayout`) -/

@[expose] def CryptoRegionV2.InSram : CryptoRegionV2 → Prop
  | .empty | .rodata _ _ => True
  | .word b n _ => InSramSpan b (4 * n)
  | .byte b n _ => InSramSpan b n
  | .wordTree .. => False

abbrev CryptoRegionV2.InSramW : CryptoRegionV2 → Prop := CryptoRegionV2.InSram

@[expose] def CryptoMemV2.InSram (m : CryptoMemV2) : Prop :=
  m.r0.InSram ∧ m.r1.InSram ∧ m.r2.InSram ∧ m.r3.InSram ∧ m.r4.InSram ∧ m.r5.InSram

@[expose] def CryptoMemV2.InSramMask (wmask : Nat → Bool) (m : CryptoMemV2) : Prop :=
  (wmask 0 = true → m.r0.InSram) ∧ (wmask 1 = true → m.r1.InSram) ∧
  (wmask 2 = true → m.r2.InSram) ∧ (wmask 3 = true → m.r3.InSram) ∧
  (wmask 4 = true → m.r4.InSram) ∧ (wmask 5 = true → m.r5.InSram)

@[expose] def opStoreMaskOk (wmask : Nat → Bool) (regs : CryptoRegsV2) : Operation → Bool
  | .SW _ ⟨breg, _⟩ | .SB _ ⟨breg, _⟩ =>
    match regs.get breg with
    | .ptr tag _ _ => wmask tag
    | .val _ => false
  | _ => true

@[expose] def cryptoSymTraceV2W (wmask : Nat → Bool) :
    List (BitVec 32 × Nat × Operation) → CryptoSymStateV2 → Option CryptoSymStateV2
  | [], cs => some cs
  | (pc, sz, op) :: rest, cs =>
    if cs.pc == pc && opStoreMaskOk wmask cs.regs op then
      match cryptoSymOpV2 sz op cs with
      | some cs' => cryptoSymTraceV2W wmask rest cs'
      | none => none
    else none

private theorem opStoreMaskOk_sw (wmask : Nat → Bool) (regs : CryptoRegsV2) (rs2 breg : Reg)
    (off : ConstExpr) : opStoreMaskOk wmask regs (.SW rs2 ⟨breg, off⟩) =
    match regs.get breg with | .ptr tag _ _ => wmask tag | .val _ => false := rfl

private theorem opStoreMaskOk_sb (wmask : Nat → Bool) (regs : CryptoRegsV2) (rs2 breg : Reg)
    (off : ConstExpr) : opStoreMaskOk wmask regs (.SB rs2 ⟨breg, off⟩) =
    match regs.get breg with | .ptr tag _ _ => wmask tag | .val _ => false := rfl

private theorem inSramMask_get {wmask : Nat → Bool} {m : CryptoMemV2} (h : m.InSramMask wmask)
    {tag : Nat} {r : CryptoRegionV2} (hw : wmask tag = true) (hg : m.get tag = some r) :
    r.InSram := by
  rcases m with ⟨r0, r1, r2, r3, r4, r5⟩; rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  match tag with
  | 0 => cases hg; exact h0 hw | 1 => cases hg; exact h1 hw | 2 => cases hg; exact h2 hw
  | 3 => cases hg; exact h3 hw | 4 => cases hg; exact h4 hw | 5 => cases hg; exact h5 hw
  | _ + 6 => cases hg

private theorem inSramMask_set {wmask : Nat → Bool} {m : CryptoMemV2} (h : m.InSramMask wmask)
    (tag : Nat) {r : CryptoRegionV2} (hr : wmask tag = true → r.InSram) :
    (m.set tag r).InSramMask wmask := by
  rcases m with ⟨r0, r1, r2, r3, r4, r5⟩; rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  match tag with
  | 0 => exact ⟨hr, h1, h2, h3, h4, h5⟩ | 1 => exact ⟨h0, hr, h2, h3, h4, h5⟩
  | 2 => exact ⟨h0, h1, hr, h3, h4, h5⟩ | 3 => exact ⟨h0, h1, h2, hr, h4, h5⟩
  | 4 => exact ⟨h0, h1, h2, h3, hr, h5⟩ | 5 => exact ⟨h0, h1, h2, h3, h4, hr⟩
  | _ + 6 => exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem CryptoMemV2.baseOf_of_get {m : CryptoMemV2} {tag : Nat} {r : CryptoRegionV2}
    (hg : m.get tag = some r) : m.baseOf tag = r.base := by
  rcases m with ⟨r0, r1, r2, r3, r4, r5⟩
  match tag with | 0 | 1 | 2 | 3 | 4 | 5 => cases hg; rfl | _ + 6 => cases hg

private theorem mmioByteSteps_one_inv {img : ByteArray} {baseAddr : BitVec 32} {env : MmioEnv 32}
    {s0 s1 : MmioState 32} :
    MmioByteSteps bao1xCfg img baseAddr env 1 s0 s1 → MmioByteStep bao1xCfg img baseAddr env s0 s1
  | .step hs (.refl _) => hs

private theorem evalEffectsMmio_ite {env : MmioEnv 32} {stIn : MachineState 32}
    {tick uCause : Nat} {log : List (MmioEvent 32)} {c : Bool} {e1 e2 : Kraken.RISCV.Effects 32}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)} {P : Prop}
    (h : evalEffectsMmio .M env stIn tick log (if c then e1 else e2) uCause = some (mach', log'))
    (h1 : evalEffectsMmio .M env stIn tick log e1 uCause = some (mach', log') → P)
    (h2 : evalEffectsMmio .M env stIn tick log e2 uCause = some (mach', log') → P) : P := by
  cases c with | true => exact h1 h | false => exact h2 h

private theorem evalEffectsMmio_pite {env : MmioEnv 32} {stIn : MachineState 32}
    {tick uCause : Nat} {log : List (MmioEvent 32)} {p : Prop} [Decidable p]
    {e1 e2 : Kraken.RISCV.Effects 32} {mach' : MachineState 32} {log' : List (MmioEvent 32)}
      {P : Prop}
    (h : evalEffectsMmio .M env stIn tick log (if p then e1 else e2) uCause = some (mach', log'))
    (h1 : evalEffectsMmio .M env stIn tick log e1 uCause = some (mach', log') → P)
    (h2 : evalEffectsMmio .M env stIn tick log e2 uCause = some (mach', log') → P) : P := by
  by_cases hp : p <;> (simp only [hp, ↓reduceIte] at h; first | exact h1 h | exact h2 h)

private theorem evalEffectsMmio_done_dmem {env : MmioEnv 32} {stIn mach' : MachineState 32}
    {tick uCause : Nat} {log log' : List (MmioEvent 32)} {d' : MachineData 32} {npc : Int64}
    (h : evalEffectsMmio .M env stIn tick log (.done ⟨d', npc⟩) uCause = some (mach', log'))
    (hd : d'.dmem = stIn.data.dmem) : mach'.data.dmem = stIn.data.dmem := by
  injection h with hp; injection hp with h1 _; rw [← h1]; exact hd

private theorem evalEffectsMmio_gp_dmem {env : MmioEnv 32} {stIn mach' : MachineState 32}
    {tick uCause al : Nat} {log log' : List (MmioEvent 32)} {a : BitVec 32}
    (h : evalEffectsMmio .M env stIn tick log (.gp_unaligned a al) uCause = some (mach', log')) :
    mach'.data.dmem = stIn.data.dmem := by
  injection h with hp; injection hp with h1 _; rw [← h1]; rfl

private theorem evalEffectsMmio_unimp_dmem {env : MmioEnv 32} {stIn mach' : MachineState 32}
    {tick uCause : Nat} {log log' : List (MmioEvent 32)} {msg : String}
    (h : evalEffectsMmio .M env stIn tick log (.unimplemented msg) uCause = some (mach', log')) :
    mach'.data.dmem = stIn.data.dmem := by
  dsimp only [evalEffectsMmio] at h; split at h
  · cases h
  · injection h with hp; injection hp with h1 _; rw [← h1]; rfl

private theorem evalEffectsMmio_nonmem_load_dmem {env : MmioEnv 32} {stIn mach' : MachineState 32}
    {tick uCause bytes : Nat} {log log' : List (MmioEvent 32)} {m : Mem 32} {a : BitVec 32}
    {k : List UInt8 → Mem 32 → Kraken.RISCV.Effects 32}
    (h : evalEffectsMmio .M env stIn tick log (.nonmem_load m a bytes k) uCause =
      some (mach', log'))
    (hk : ∀ bs, evalEffectsMmio .M env stIn tick
      (.read a ((env.mmioRead tick a (bytes * 8)).zeroExtend 32) (bytes * 8) :: log)
      (k bs m) uCause = some (mach', log') → mach'.data.dmem = stIn.data.dmem) :
    mach'.data.dmem = stIn.data.dmem :=
  hk _ h

private theorem ch_sep_assoc {A B C : Mem 32 → Prop} : (A ⋆ B ⋆ C) = (A ⋆ (B ⋆ C)) :=
  Std.ExtHashMap.sep_assoc A B C

private theorem evalEffectsMmio_reqExec {env : MmioEnv 32} {stIn mach' : MachineState 32}
    {tick uCause : Nat} {log log' : List (MmioEvent 32)} {p : Std.Rco Int64}
    {k : Unit → Kraken.RISCV.Effects 32}
    (h : evalEffectsMmio .M env stIn tick log (.require_exec_access p k) uCause =
      some (mach', log')) :
    evalEffectsMmio .M env stIn tick log (k ()) uCause = some (mach', log') := h

private theorem evalEffectsMmio_noStore_dmem {env : MmioEnv 32} {stIn : MachineState 32}
    {tick uCause sz : Nat} {log : List (MmioEvent 32)} {op : Operation}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (hEq : evalEffectsMmio .M env stIn tick log
      (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log'))
    (hOp : IsNoStoreOpV2 op) : mach'.data.dmem = stIn.data.dmem := by
  cases op with
  | LUI _ c | AUIPC _ c | ADDI _ _ c | SLTI _ _ c | SLTIU _ _ c
  | XORI _ _ c | ORI _ _ c | ANDI _ _ c =>
    cases c with
    | int64 _ =>
      unfold execDecoded Instr.interp at hEq
      have hEq' := evalEffectsMmio_reqExec hEq
      dsimp only [Operation.interp, MachineData.setReg, Config.bits, Config.ialign, Xlen.bits,
        bao1xCfg] at hEq'
      exact evalEffectsMmio_done_dmem hEq' rfl
    | _ => cases hOp
  | SLLI _ _ sh | SRLI _ _ sh | SRAI _ _ sh =>
    unfold execDecoded Instr.interp at hEq
    have hEq' := evalEffectsMmio_reqExec hEq
    dsimp only [Operation.interp, Config.bits, Config.hasM, Config.ialign, Xlen.bits,
      bao1xCfg] at hEq'
    by_cases hSh : sh < 32
    · simp only [hSh, decide_true] at hEq'; unfold MachineData.setReg at hEq'
      exact evalEffectsMmio_done_dmem hEq' rfl
    · simp only [hSh, decide_false] at hEq'; exact evalEffectsMmio_unimp_dmem hEq'
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _ | XOR _ _ _
  | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _ | MUL _ _ _ | MULHU _ _ _ =>
    unfold execDecoded Instr.interp at hEq
    have hEq' := evalEffectsMmio_reqExec hEq
    dsimp only [Operation.interp, MachineData.setReg, Config.bits, Config.hasM, Config.ialign,
      Xlen.bits, bao1xCfg] at hEq'
    exact evalEffectsMmio_done_dmem hEq' rfl
  | JAL _ c | JALR _ _ c =>
    cases c with
    | int64 _ =>
      unfold execDecoded Instr.interp at hEq
      have hEq' := evalEffectsMmio_reqExec hEq
      dsimp only [Operation.interp, MachineData.setReg, Config.bits, Config.ialign, Xlen.bits,
        bao1xCfg] at hEq'
      exact evalEffectsMmio_pite hEq' (fun h => evalEffectsMmio_done_dmem h rfl)
        evalEffectsMmio_gp_dmem
    | _ => cases hOp
  | LW _ me | LBU _ me | LB _ me =>
    cases me with
    | mk b off =>
      cases off with
      | int64 _ =>
        unfold execDecoded Instr.interp at hEq
        have hEq' := evalEffectsMmio_reqExec hEq
        dsimp only [Operation.interp, MachineData.load, MachineData.setReg, Config.bits,
          Config.ialign, Xlen.bits, bao1xCfg] at hEq'
        refine evalEffectsMmio_ite hEq' evalEffectsMmio_gp_dmem (fun h => ?_)
        rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl)] at h
        cases hL : Mem.loadInt stIn.data.dmem _ _ with
        | some _ => rw [hL] at h; exact evalEffectsMmio_done_dmem h rfl
        | none =>
          rw [hL] at h
          exact evalEffectsMmio_nonmem_load_dmem h (fun _ h' => evalEffectsMmio_done_dmem h' rfl)
      | _ => cases hOp
  | _ => cases hOp

private theorem evalEffectsMmio_store_layout {env : MmioEnv 32} {stIn : MachineState 32}
    {tick uCause sz : Nat} {log : List (MmioEvent 32)} (isW : Bool) {rs2 breg : Reg} {imm : Int64}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (hEq : evalEffectsMmio .M env stIn tick log
      (execDecoded bao1xCfg stIn sz ⟨if isW then .SW rs2 ⟨breg, .int64 imm⟩
        else .SB rs2 ⟨breg, .int64 imm⟩⟩ .done) uCause = some (mach', log'))
    (hLay : Bao1xMmioMemLayout stIn.data.dmem)
    (hSpan : InSramSpan (stIn.data.regs.get breg + imm.toBitVec.setWidth 32)
      (if isW then 4 else 1)) : Bao1xMmioMemLayout mach'.data.dmem := by
  cases isW <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hEq hSpan
    unfold execDecoded Instr.interp at hEq
    have hEq' := evalEffectsMmio_reqExec hEq
    dsimp only [Operation.interp, MachineData.store, MemExpr.eval, Config.bits, Xlen.bits,
      bao1xCfg, ConstExpr.interp!] at hEq'
    exact evalEffectsMmio_ite hEq'
      (fun h => evalEffectsMmio_gp_dmem h ▸ hLay)
      (fun h => by
        rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl)] at h
        cases hL : Mem.loadInt stIn.data.dmem (stIn.data.regs.get breg +
            imm.toBitVec.setWidth 32) _ with
        | none =>
          rw [hL] at h; injection h with hp; injection hp with h1 _; rw [← h1]; exact hLay
        | some _ =>
          rw [hL] at h; injection h with hp; injection hp with h1 _
          rw [← h1]; exact sram_storeInt_preserves_layout hLay hSpan _))

private theorem mmioByteStep_execDecoded_eq {img : ByteArray} {env : MmioEnv 32}
    {st st' : MmioState 32} {pc : BitVec 32} {sz : Nat} {op : Operation}
    (hPc : st.mach.pc = pc64 pc)
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ⟨op⟩ .done)
    (hStep : MmioByteStep bao1xCfg img BOOT0_START env st st') :
    let stIn : MachineState 32 :=
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, pc64 pc⟩
    ∃ log', evalEffectsMmio .M env stIn st.tick st.mmioLog
      (execDecoded bao1xCfg stIn sz ⟨op⟩ .done)
      (unalignedCauseOfStep bao1xCfg img BOOT0_START (pc64 pc)) = some (st'.mach, log') := by
  rcases hStep with ⟨_, hEv⟩; dsimp only at hEv; rw [hPc, hStepB] at hEv
  split at hEv
  · rename_i mach' log' hEq; rw [hEv]; exact ⟨log', hEq⟩
  · exact False.elim hEv

@[expose] def opNoStoreB : Operation → Bool | .SW _ _ | .SB _ _ => false | _ => true
@[expose] def trNoStoreB (tr : List (BitVec 32 × Nat × Operation)) : Bool :=
  tr.all fun (_, _, op) => opNoStoreB op
private abbrev opHasNoStore : Operation → Bool := opNoStoreB
abbrev trHasNoStore : List (BitVec 32 × Nat × Operation) → Bool := trNoStoreB

private theorem cryptoSymMemV2_layout_step {env : MmioEnv 32} {wmask : Nat → Bool}
    {cpc : BitVec 32} {sz uCause : Nat} {op : Operation} {regs : CryptoRegsV2} {mem : CryptoMemV2}
    {cs1 : CryptoSymStateV2} {st st1 : MmioState 32} {frame : Mem 32 → Prop}
    {log' : List (MmioEvent 32)}
    (hM : (CryptoSymStateV2.mk cpc regs mem).Matches frame st)
    (hSr : mem.InSramMask wmask) (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hMaskOk : opStoreMaskOk wmask regs op = true)
    (h1 : cryptoSymMemV2 sz op ⟨cpc, regs, mem⟩ = some cs1)
    (hEv1 : evalEffectsMmio .M env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
       pc64 cpc⟩ st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 cpc⟩ sz ⟨op⟩ .done)
      uCause = some (st1.mach, log')) :
    cs1.mem.InSramMask wmask ∧ Bao1xMmioMemLayout st1.mach.data.dmem ∧
      (opNoStoreB op = true → st1.mach.data.dmem = st.mach.data.dmem) := by
  have hWs : ∀ {rd v npc},
      regs.withSet rd v (fun r' => some ⟨npc, r', mem⟩) = some cs1 → cs1.mem = mem :=
    fun h => by rw [CryptoRegsV2.withSet_eq] at h; injection h with he; subst he; rfl
  cases op with
  | LW _ me | LBU _ me | LB _ me =>
    cases me with | mk breg off => cases off with
    | int64 imm =>
      unfold cryptoSymMemV2 at h1; dsimp only at h1
      cases hR : regs.get breg with
      | val _ => rw [hR] at h1; cases h1
      | ptr tag _ _ =>
        rw [hR] at h1; dsimp only at h1
        cases hG : mem.get tag with
        | none => rw [hG] at h1; cases h1
        | some reg =>
          rw [hG] at h1
          cases reg <;> (try cases h1) <;> (
            dsimp only at h1; split at h1
            · have hEqD := evalEffectsMmio_noStore_dmem hEv1 trivial
              exact ⟨hWs h1 ▸ hSr, hEqD ▸ hLay, fun _ => hEqD⟩
            · cases h1)
    | _ => cases h1
  | SW rs2 me =>
    cases me with | mk breg off => cases off with
    | int64 imm =>
      rw [opStoreMaskOk_sw] at hMaskOk; unfold cryptoSymMemV2 at h1; dsimp only at h1
      cases hR : regs.get breg with
      | val _ => rw [hR] at h1; cases h1
      | ptr tag base o =>
        rw [hR] at hMaskOk h1; dsimp only at h1
        have hAgB := hM.2.1 breg; rw [hR] at hAgB
        have hAd : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 =
            base + (o + imm.toBitVec.setWidth 32) := by
          rw [hAgB.1, RVal.eval, BitVec.add_assoc]
        cases hG : mem.get tag with
        | none => rw [hG] at h1; cases h1
        | some reg =>
          rw [hG] at h1; have hRegSr := inSramMask_get hSr hMaskOk hG
          cases reg with
          | empty | byte _ _ _ | rodata _ _ => cases h1
          | wordTree _ _ _ _ => cases hRegSr
          | word b nW w =>
            dsimp only [CryptoRegionV2.InSram] at hRegSr; dsimp only at h1
            have hEqB : base = b := hAgB.2.trans (CryptoMemV2.baseOf_of_get hG)
            split at h1
            · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hC
              unfold withVal1 at h1; cases hV2 : regs.get rs2 <;> (
                rw [hV2] at h1; dsimp only at h1; rw [CryptoMemV2.withSet_eq] at h1
                injection h1 with he; subst he
                have hSelf : BitVec.ofNat 32 (o + imm.toBitVec.setWidth 32).toNat =
                    o + imm.toBitVec.setWidth 32 :=
                  BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
                have hSp4 : InSramSpan
                    (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 4 := by
                  rw [hAd, hEqB, ← hSelf]; exact chSramSub hRegSr hC.2
                exact ⟨inSramMask_set hSr tag (fun _ => hRegSr),
                  evalEffectsMmio_store_layout true hEv1 hLay hSp4, fun hf => by cases hf⟩)
            · cases h1
    | _ => cases h1
  | SB rs2 me =>
    cases me with | mk breg off => cases off with
    | int64 imm =>
      rw [opStoreMaskOk_sb] at hMaskOk; unfold cryptoSymMemV2 at h1; dsimp only at h1
      cases hR : regs.get breg with
      | val _ => rw [hR] at h1; cases h1
      | ptr tag base o =>
        rw [hR] at hMaskOk h1; dsimp only at h1
        have hAgB := hM.2.1 breg; rw [hR] at hAgB
        have hAd : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 =
            base + (o + imm.toBitVec.setWidth 32) := by
          rw [hAgB.1, RVal.eval, BitVec.add_assoc]
        cases hG : mem.get tag with
        | none => rw [hG] at h1; cases h1
        | some reg =>
          rw [hG] at h1; have hRegSr := inSramMask_get hSr hMaskOk hG
          cases reg with
          | empty | word _ _ _ | wordTree _ _ _ _ | rodata _ _ => cases h1
          | byte b nB bs =>
            dsimp only [CryptoRegionV2.InSram] at hRegSr; dsimp only at h1
            have hEqB : base = b := hAgB.2.trans (CryptoMemV2.baseOf_of_get hG)
            split at h1
            · rename_i hC; have hLt := Nat.blt_eq.mp hC
              unfold withVal1 at h1; cases hV2 : regs.get rs2 <;> (
                rw [hV2] at h1; dsimp only at h1; rw [CryptoMemV2.withSet_eq] at h1
                injection h1 with he; subst he
                have hSelf : BitVec.ofNat 32 (o + imm.toBitVec.setWidth 32).toNat =
                    o + imm.toBitVec.setWidth 32 :=
                  BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
                have hSp1 : InSramSpan
                    (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 1 := by
                  rw [hAd, hEqB, ← hSelf]; exact chSramSub hRegSr hLt
                exact ⟨inSramMask_set hSr tag (fun _ => hRegSr),
                  evalEffectsMmio_store_layout false hEv1 hLay hSp1, fun hf => by cases hf⟩)
            · cases h1
    | _ => cases h1
  | _ => cases h1

theorem cryptoSymTraceV2W_sound (env : MmioEnv 32) (wmask : Nat → Bool) :
    ∀ (tr : List (BitVec 32 × Nat × Operation)) {cs cs' : CryptoSymStateV2}
      {frame : Mem 32 → Prop} {st : MmioState 32},
      boot0CheckTrace tr → cs.Matches frame st → cs.mem.InSramMask wmask →
      Bao1xMmioMemLayout st.mach.data.dmem → cryptoSymTraceV2W wmask tr cs = some cs' →
      ∃ st', Boot0Steps env tr.length st st' ∧ st'.mmioLog = st.mmioLog ∧
        cs'.Matches frame st' ∧ cs'.mem.InSramMask wmask ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
        (trNoStoreB tr = true → st'.mach.data.dmem = st.mach.data.dmem)
  | [], _, _, _, st, _, hM, hSr, hLay, hRun => by
      unfold cryptoSymTraceV2W at hRun; injection hRun with hEq; subst hEq
      exact ⟨st, .refl _, rfl, hM, hSr, hLay, fun _ => rfl⟩
  | (pc, sz, op) :: rest, ⟨cpc, regs, mem⟩, cs', frame, st, ⟨hDec, hChkR⟩, hM, hSr, hLay, hRun => by
      unfold cryptoSymTraceV2W at hRun; split at hRun
      · rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        rcases hCond with ⟨hPcEq, hMaskOk⟩; subst hPcEq
        cases h1 : cryptoSymOpV2 sz op ⟨cpc, regs, mem⟩ with
        | none => rw [h1] at hRun; cases hRun
        | some cs1 =>
          rw [h1] at hRun
          have hStep1Run : cryptoSymTraceV2 [(cpc, sz, op)] ⟨cpc, regs, mem⟩ = some cs1 := by
            unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, h1]; rfl
          obtain ⟨st1, hB1, hL1, hM1⟩ :=
            cryptoSymTraceV2_sound env [(cpc, sz, op)] ⟨hDec, trivial⟩ hM hStep1Run
          have hS1 : Boot0Step env st st1 := mmioByteSteps_one_inv hB1
          obtain ⟨_, hEv1⟩ := mmioByteStep_execDecoded_eq hM.1 (stepB_of_boot0FetchDecode hDec) hS1
          dsimp only at hEv1
          have hLay1 : cs1.mem.InSramMask wmask ∧ Bao1xMmioMemLayout st1.mach.data.dmem ∧
              (opNoStoreB op = true → st1.mach.data.dmem = st.mach.data.dmem) := by
            unfold cryptoSymOpV2 at h1
            cases hA : cryptoSymAluV2 sz op ⟨cpc, regs, mem⟩ with
            | some sA =>
              rw [hA] at h1; injection h1 with hE; subst hE
              obtain ⟨hNo, hEqM⟩ := cryptoSymAluV2_mem_eq hA
              have hEqD := evalEffectsMmio_noStore_dmem hEv1 hNo
              exact ⟨hEqM ▸ hSr, hEqD ▸ hLay, fun _ => hEqD⟩
            | none =>
              rw [hA] at h1
              exact cryptoSymMemV2_layout_step hM hSr hLay hMaskOk h1 hEv1
          obtain ⟨st2, hB2, hL2, hM2, hSr2, hLay2, hD2⟩ :=
            cryptoSymTraceV2W_sound env wmask rest hChkR hM1 hLay1.1 hLay1.2.1 hRun
          exact ⟨st2, .step hS1 hB2, hL2.trans hL1, hM2, hSr2, hLay2, fun hNs => by
            simp only [trNoStoreB, List.all_cons, Bool.and_eq_true] at hNs
            exact (hD2 hNs.2).trans (hLay1.2.2 hNs.1)⟩
      · cases hRun

private theorem inSram_iff_mask_true (m : CryptoMemV2) :
    m.InSram ↔ m.InSramMask (fun _ => true) :=
  ⟨fun ⟨h0, h1, h2, h3, h4, h5⟩ => ⟨fun _ => h0, fun _ => h1, fun _ => h2,
                                     fun _ => h3, fun _ => h4, fun _ => h5⟩,
   fun ⟨h0, h1, h2, h3, h4, h5⟩ => ⟨h0 rfl, h1 rfl, h2 rfl, h3 rfl, h4 rfl, h5 rfl⟩⟩

private theorem opStoreMaskOk_true_of_step {sz : Nat} {op : Operation}
    {cpc : BitVec 32} {regs : CryptoRegsV2} {mem : CryptoMemV2} {cs1 : CryptoSymStateV2}
    (h1 : cryptoSymOpV2 sz op ⟨cpc, regs, mem⟩ = some cs1) :
    opStoreMaskOk (fun _ => true) regs op = true := by
  cases op with
  | SW _ me | SB _ me =>
    cases me with | mk breg off =>
      first | rw [opStoreMaskOk_sw] | rw [opStoreMaskOk_sb]
      cases hR : regs.get breg with
      | ptr _ _ _ => rfl
      | val _ =>
        unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2 at h1
        cases off with
        | int64 _ => dsimp only at h1; rw [hR] at h1; cases h1
        | _ => cases h1
  | _ => rfl

private theorem cryptoSymTraceV2_to_W_true :
    ∀ (tr : List (BitVec 32 × Nat × Operation)) {cs cs' : CryptoSymStateV2},
      cryptoSymTraceV2 tr cs = some cs' → cryptoSymTraceV2W (fun _ => true) tr cs = some cs'
  | [], _, _, hRun => hRun
  | (pc, sz, op) :: rest, ⟨cpc, regs, mem⟩, cs', hRun => by
      unfold cryptoSymTraceV2 at hRun; unfold cryptoSymTraceV2W
      split at hRun
      · rename_i hPcB
        cases h1 : cryptoSymOpV2 sz op ⟨cpc, regs, mem⟩ with
        | none => rw [h1] at hRun; cases hRun
        | some cs1 =>
          rw [h1] at hRun
          simp only [hPcB, opStoreMaskOk_true_of_step h1, Bool.and_self, ↓reduceIte]
          exact cryptoSymTraceV2_to_W_true rest hRun
      · cases hRun

theorem cryptoSymTraceV2_sound_layout (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) {cs cs' : CryptoSymStateV2}
    {frame : Mem 32 → Prop} {st : MmioState 32}
    (hChk : boot0CheckTrace tr) (hM : cs.Matches frame st) (hSr : cs.mem.InSram)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem) (hRun : cryptoSymTraceV2 tr cs = some cs') :
    ∃ st', Boot0Steps env tr.length st st' ∧ st'.mmioLog = st.mmioLog ∧
      cs'.Matches frame st' ∧ cs'.mem.InSram ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (trHasNoStore tr = true → st'.mach.data.dmem = st.mach.data.dmem) := by
  obtain ⟨st', hB, hL, hM', hSr', hLay', hD⟩ :=
    cryptoSymTraceV2W_sound env (fun _ => true) tr hChk hM
      ((inSram_iff_mask_true cs.mem).mp hSr) hLay (cryptoSymTraceV2_to_W_true tr hRun)
  exact ⟨st', hB, hL, hM', (inSram_iff_mask_true cs'.mem).mpr hSr', hLay', hD⟩

theorem symV2_ckpt_layout {α : Type} (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    {cs0 : CryptoSymStateV2} {frame : Mem 32 → Prop} {st0 : MmioState 32}
    (summary : CryptoSymStateV2 → α) (exp : α) (hMatch : cs0.Matches frame st0)
    (hSr : cs0.mem.InSram) (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2 tr cs0).map summary = some exp) :
    ∃ (cs1 : CryptoSymStateV2) (st1 : MmioState 32),
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      cs1.Matches frame st1 ∧ cs1.mem.InSram ∧ Bao1xMmioMemLayout st1.mach.data.dmem ∧
      (trHasNoStore tr = true → st1.mach.data.dmem = st0.mach.data.dmem) ∧ summary cs1 = exp := by
  cases hTr : cryptoSymTraceV2 tr cs0 with
  | none => rw [hTr] at hRun; cases hRun
  | some cs1 =>
    rw [hTr] at hRun; simp only [Option.map_some, Option.some.injEq] at hRun
    obtain ⟨st1, hB, hL, hM, hS, hLa, hD⟩ :=
      cryptoSymTraceV2_sound_layout env tr hChk hMatch hSr hLay hTr
    exact ⟨cs1, st1, hB, hL, hM, hS, hLa, hD, hRun⟩

private theorem agrees_ptr1 {r : CryptoRegionV2} {rf : RegFile 32} {reg : Reg} {off : BitVec 32}
    (hNe : reg ≠ .x0) (hEq : rf.get reg = r.base + off) :
    (mkCryptoRegsV2 rf [(reg, .ptr 0 r.base off)]).agrees
      ⟨r, .empty, .empty, .empty, .empty, .empty⟩ rf :=
  mkCryptoRegsV2_agrees _ rf _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; exact ⟨hNe, hEq, rfl⟩

private theorem mk1_run {α : Type} (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {r0 r1 : CryptoRegionV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32} (summary : CryptoSymStateV2 → α) (exp : α)
    (hPc : st0.mach.pc = pc64 pc0)
    (hAg : cr0.agrees ⟨r0, .empty, .empty, .empty, .empty, .empty⟩ st0.mach.data.regs)
    (hV : r0.Valid) (hM : (r0.asSep ⋆ frame) st0.mach.data.dmem) (hSr : r0.InSram)
    (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, ⟨r0, .empty, .empty, .empty, .empty, .empty⟩⟩).map
      (fun cs => (cs.mem, summary cs)) =
      some (⟨r1, .empty, .empty, .empty, .empty, .empty⟩, exp)) :
    ∃ (cs1 : CryptoSymStateV2) (st1 : MmioState 32),
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 cs1.pc ∧ cs1.regs.agrees cs1.mem st1.mach.data.regs ∧
      (r1.asSep ⋆ frame) st1.mach.data.dmem ∧ Bao1xMmioMemLayout st1.mach.data.dmem ∧
      (trHasNoStore tr = true → st1.mach.data.dmem = st0.mach.data.dmem) ∧ summary cs1 = exp := by
  obtain ⟨cs1, st1, hB, hL, ⟨hP, hR, hMe⟩, _, hLy, hD, hEq⟩ :=
    symV2_ckpt_layout env tr hChk (cs0 := ⟨pc0, cr0, ⟨r0, .empty, .empty, .empty, .empty, .empty⟩⟩)
      (fun cs => (cs.mem, summary cs)) (⟨r1, .empty, .empty, .empty, .empty, .empty⟩, exp)
      ⟨hPc, hAg, cryptoMemV2_mk1_matches hV hM⟩
      ⟨hSr, trivial, trivial, trivial, trivial, trivial⟩ hLay hRun
  simp only [Prod.mk.injEq] at hEq
  exact ⟨cs1, st1, hB, hL, hP, hR, (cryptoMemV2_mk1_unmatch (hEq.1 ▸ hMe)).2, hLy, hD, hEq.2⟩

theorem symV2_sb0_byte (sz : Nat) (rs2 breg : Reg) (cpc base v : BitVec 32)
    (tag nBytes : Nat) (bytes : Nat → UInt8) (off : BitVec 32) (regs : CryptoRegsV2)
    (mem : CryptoMemV2) (hB : regs.get breg = .ptr tag base off) (hV : regs.get rs2 = .val v)
    (hG : mem.get tag = some (.byte base nBytes bytes)) (hBnd : off.toNat < nBytes) :
    cryptoSymOpV2 sz (.SB rs2 ⟨breg, .int64 0⟩) ⟨cpc, regs, mem⟩ =
      some ⟨cpc + BitVec.ofNat 32 sz, regs,
        mem.set tag (.byte base nBytes
          (fun j => if j == off.toNat then UInt8.ofBitVec (v.setWidth 8) else bytes j))⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
  have hC : Nat.blt off.toNat nBytes = true := Nat.blt_eq.mpr hBnd
  simp only [hB, hG, hV, withVal1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    BitVec.add_zero, hC, ↓reduceIte, CryptoMemV2.withSet_eq]

private theorem evalEffectsMmio_reqExec_mpr {env : MmioEnv 32} {stIn : MachineState 32}
    {tick uCause : Nat} {log : List (MmioEvent 32)} {p : Std.Rco Int64}
    {k : Unit → Kraken.RISCV.Effects 32} {r : Option (MachineState 32 × List (MmioEvent 32))}
    (h : evalEffectsMmio .M env stIn tick log (k ()) uCause = r) :
    evalEffectsMmio .M env stIn tick log (.require_exec_access p k) uCause = r := h

private theorem chMmioSw {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs2 breg : Reg} {imm : Int64} {addr : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) :
    Boot0Step env st (mkNextState env st st.mach.data.regs st.mach.data.dmem
      (pc + BitVec.ofNat 32 sz) (.write addr (st.mach.data.regs.get rs2) 32 :: st.mmioLog)) := by
  apply boot0Step_of_eval hPc hDec; intro _
  unfold execDecoded Instr.interp
  apply evalEffectsMmio_reqExec_mpr
  dsimp only [Operation.interp, MachineData.store, MemExpr.eval, ConstExpr.interp!, Config.bits,
    Xlen.bits, bao1xCfg, MemWidth.bytes]
  simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl),
      hLayout.1 addr hAp 4 (by decide)]
  dsimp only [evalEffectsMmio, BitVec.ofBytes, BitVec.toBytes]
  rw [pc64_add_nat, BitVec.setWidth_eq, Int.toBytes_length, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]

theorem chMmioLwEx {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    (addr : BitVec 32) {sz : Nat} {rd breg : Reg} {imm : Int64}
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true) (hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) :
    let rv := env.mmioRead st.tick addr 32
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd rv ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = .read addr rv 32 :: st.mmioLog :=
  ⟨_, boot0Step_mmio_lw (env := env) (addr := addr) hLay hPc hDec hAddr hAl hAp, rfl, rfl, rfl, rfl⟩

theorem boot0Step_br_ex {env : MmioEnv 32} {st : MmioState 32} (bk : BrKind)
    {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc) (hDec : boot0FetchDecode pc = some (sz, ⟨bk.toOp rs1 rs2 imm⟩))
    (hAl : bk.eval (st.mach.data.regs.get rs1) (st.mach.data.regs.get rs2) = true →
      (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (if bk.eval (st.mach.data.regs.get rs1) (st.mach.data.regs.get rs2) = true
        then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog :=
  ⟨_, boot0Step_br bk hPc hDec hAl, rfl, rfl, rfl, rfl⟩

inductive MmioStepSpec
  | alu (pc : BitVec 32) (sz : Nat) (op : Operation)
  | sw  (pc : BitVec 32) (sz : Nat) (rs2 : Reg) (imm : Int64) (addr : BitVec 32)

@[expose] noncomputable def mmioAluOp : Operation → RegFile 32 → RegFile 32
  | .ADDI rd rs1 (.int64 imm), rf => rf.set rd (rf.get rs1 + imm.toBitVec.setWidth 32)
  | .ORI rd rs1 (.int64 imm), rf => rf.set rd (rf.get rs1 ||| imm.toBitVec.setWidth 32)
  | .ADD rd rs1 rs2, rf => rf.set rd (rf.get rs1 + rf.get rs2)
  | .SUB rd rs1 rs2, rf => rf.set rd (rf.get rs1 - rf.get rs2)
  | _, rf => rf

@[expose] noncomputable def mmioAluRd : Operation → Option Reg
  | .ADDI rd _ (.int64 _) | .ORI rd _ (.int64 _) | .ADD rd _ _ | .SUB rd _ _ => some rd
  | _ => none

@[expose] noncomputable def mmioStepCheck (baseReg : Reg) (pc0 pc1 : BitVec 32) :
    List MmioStepSpec → Bool
  | [] => pc0 == pc1
  | .alu pc sz op :: rest =>
    (pc0 == pc) && (mmioAluRd op).isSome && decide (mmioAluRd op ≠ some baseReg) &&
    decide (boot0FetchDecode pc = some (sz, ⟨op⟩)) &&
    mmioStepCheck baseReg (pc + BitVec.ofNat 32 sz) pc1 rest
  | .sw pc sz rs2 imm addr :: rest =>
    (pc0 == pc) && (HW_COMBOHASH_BASE + imm.toBitVec.setWidth 32 == addr) &&
    isAligned .W32 addr && decide (boot0Aperture addr = .m0) &&
    decide (boot0FetchDecode pc = some (sz, ⟨.SW rs2 ⟨baseReg, .int64 imm⟩⟩)) &&
    mmioStepCheck baseReg (pc + BitVec.ofNat 32 sz) pc1 rest

@[expose] noncomputable def mmioStepExec :
    List MmioStepSpec → RegFile 32 → List (MmioEvent 32) → RegFile 32 × List (MmioEvent 32)
  | [], rf, log => (rf, log)
  | .alu _ _ op :: rest, rf, log => mmioStepExec rest (mmioAluOp op rf) log
  | .sw _ _ rs2 _ addr :: rest, rf, log => mmioStepExec rest rf (.write addr (rf.get rs2) 32 :: log)

private theorem mmioStepExec_alu (pc : BitVec 32) (sz : Nat) (op : Operation)
    (rest : List MmioStepSpec) (rf : RegFile 32) (log : List (MmioEvent 32)) :
    mmioStepExec (.alu pc sz op :: rest) rf log = mmioStepExec rest (mmioAluOp op rf) log := rfl

private theorem mmioStepExec_sw (pc : BitVec 32) (sz : Nat) (rs2 : Reg) (imm : Int64)
    (addr : BitVec 32) (rest : List MmioStepSpec) (rf : RegFile 32) (log : List (MmioEvent 32)) :
    mmioStepExec (.sw pc sz rs2 imm addr :: rest) rf log =
      mmioStepExec rest rf (.write addr (rf.get rs2) 32 :: log) := rfl

theorem mmioStepCheck_nil (baseReg : Reg) (pc0 pc1 : BitVec 32) :
    mmioStepCheck baseReg pc0 pc1 [] = (pc0 == pc1) := rfl

theorem mmioStepCheck_alu (baseReg : Reg) (pc0 pc1 pc : BitVec 32) (sz : Nat)
    (op : Operation) (rest : List MmioStepSpec) :
    mmioStepCheck baseReg pc0 pc1 (.alu pc sz op :: rest) =
      ((pc0 == pc) && (mmioAluRd op).isSome && decide (mmioAluRd op ≠ some baseReg) &&
       decide (boot0FetchDecode pc = some (sz, ⟨op⟩)) &&
       mmioStepCheck baseReg (pc + BitVec.ofNat 32 sz) pc1 rest) := rfl

private theorem mmioStepCheck_sw (baseReg : Reg) (pc0 pc1 pc : BitVec 32) (sz : Nat)
    (rs2 : Reg) (imm : Int64) (addr : BitVec 32) (rest : List MmioStepSpec) :
    mmioStepCheck baseReg pc0 pc1 (.sw pc sz rs2 imm addr :: rest) =
      ((pc0 == pc) && (HW_COMBOHASH_BASE + imm.toBitVec.setWidth 32 == addr) &&
       isAligned .W32 addr && decide (boot0Aperture addr = .m0) &&
       decide (boot0FetchDecode pc = some (sz, ⟨.SW rs2 ⟨baseReg, .int64 imm⟩⟩)) &&
       mmioStepCheck baseReg (pc + BitVec.ofNat 32 sz) pc1 rest) := rfl

private theorem mmioStepExec_app (xs : List MmioStepSpec) (rf : RegFile 32)
    (l : List (MmioEvent 32)) : (mmioStepExec xs rf l).2 = (mmioStepExec xs rf []).2 ++ l := by
  induction xs generalizing rf l with
  | nil => rfl
  | cons hd rest ih =>
    cases hd with
    | alu => exact ih _ _
    | sw => rw [mmioStepExec_sw, mmioStepExec_sw, ih _ (_ :: l), ih _ [_], List.append_assoc]; rfl

private theorem mmioAluOp_preserves (op : Operation) (rf : RegFile 32) (r : Reg)
    (hNe : mmioAluRd op ≠ some r) : (mmioAluOp op rf).get r = rf.get r := by
  delta mmioAluOp; delta mmioAluRd at hNe
  cases op with
  | ADDI rd _ c | ORI rd _ c =>
    cases c with
    | int64 _ => exact regFile_get_set_of_ne rf (fun h => hNe (congrArg some h)) _ | _ => rfl
  | ADD rd _ _ | SUB rd _ _ => exact regFile_get_set_of_ne rf (fun h => hNe (congrArg some h)) _
  | _ => rfl

theorem mmioStepExec_preserves (xs : List MmioStepSpec) (rf : RegFile 32)
    (log : List (MmioEvent 32)) (r : Reg)
    (hNW : xs.all (fun s => match s with
      | .alu _ _ op => decide (mmioAluRd op ≠ some r) | .sw .. => true) = true) :
    (mmioStepExec xs rf log).1.get r = rf.get r := by
  induction xs generalizing rf log with
  | nil => rfl
  | cons hd rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hNW
    cases hd with
    | alu _ _ op =>
        rw [mmioStepExec_alu, ih _ _ hNW.2, mmioAluOp_preserves op rf r (of_decide_eq_true hNW.1)]
    | sw => rw [mmioStepExec_sw, ih _ _ hNW.2]

private theorem chMmioAluStep (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {op : Operation} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨op⟩)) (hOk : (mmioAluRd op).isSome = true) :
    Boot0Step env st (mkNextState env st (mmioAluOp op st.mach.data.regs)
      st.mach.data.dmem (pc + BitVec.ofNat 32 sz) st.mmioLog) := by
  cases op with
  | ADDI _ _ c | ORI _ _ c =>
    cases c with
    | int64 _ =>
      apply boot0Step_of_eval hPc hDec; intro _
      unfold execDecoded Instr.interp; apply evalEffectsMmio_reqExec_mpr
      dsimp only [Operation.interp, MachineData.setReg, mmioAluOp, ConstExpr.interp!, Config.bits,
        Xlen.bits, bao1xCfg]
      rw [pc64_add_nat]; rfl
    | _ => cases hOk
  | ADD _ _ _ | SUB _ _ _ =>
    apply boot0Step_of_eval hPc hDec; intro _
    unfold execDecoded Instr.interp; apply evalEffectsMmio_reqExec_mpr
    dsimp only [Operation.interp, MachineData.setReg, mmioAluOp, Config.bits, Xlen.bits, bao1xCfg]
    rw [pc64_add_nat]; rfl
  | _ => cases hOk

theorem mmioStepList_sound (env : MmioEnv 32) (baseReg : Reg) :
    ∀ (xs : List MmioStepSpec) (st : MmioState 32) (pc0 pc1 : BitVec 32),
      mmioStepCheck baseReg pc0 pc1 xs = true → Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.pc = pc64 pc0 → st.mach.data.regs.get baseReg = HW_COMBOHASH_BASE →
      ∃ st', Boot0Steps env xs.length st st' ∧ st'.mach.pc = pc64 pc1 ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        st'.mach.data.regs = (mmioStepExec xs st.mach.data.regs st.mmioLog).1 ∧
        st'.mmioLog = (mmioStepExec xs st.mach.data.regs st.mmioLog).2
  | [], st, pc0, pc1, hC, _, hPc, _ => by
      rw [mmioStepCheck_nil, beq_iff_eq] at hC
      subst hC; exact ⟨st, .refl _, hPc, rfl, rfl, rfl⟩
  | .alu pc sz op :: rest, st, pc0, pc1, hC, hLay, hPc, hBase => by
      rw [mmioStepCheck_alu] at hC
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
      rcases hC with ⟨⟨⟨⟨hEq, hOk⟩, hNe⟩, hDec⟩, hRest⟩; subst pc0
      have hS1 := chMmioAluStep env hPc hDec hOk
      obtain ⟨s2, hS2, hPc2, hD2, hR2, hL2⟩ := mmioStepList_sound env baseReg rest
        (mkNextState env st (mmioAluOp op st.mach.data.regs) st.mach.data.dmem
          (pc + BitVec.ofNat 32 sz) st.mmioLog) (pc + BitVec.ofNat 32 sz) pc1 hRest hLay rfl
        (by dsimp only [mkNextState]; rw [mmioAluOp_preserves op _ _ hNe, hBase])
      exact ⟨s2, .step hS1 hS2, hPc2, hD2, hR2, hL2⟩
  | .sw pc sz rs2 imm addr :: rest, st, pc0, pc1, hC, hLay, hPc, hBase => by
      rw [mmioStepCheck_sw] at hC
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
      rcases hC with ⟨⟨⟨⟨⟨hEq, hAd⟩, hAl⟩, hAp⟩, hDec⟩, hRest⟩; subst pc0
      have hS1 := chMmioSw (env := env) (addr := addr) hLay hPc hDec
        (by rw [hBase]; exact hAd) hAl (Or.inl hAp)
      obtain ⟨s2, hS2, hPc2, hD2, hR2, hL2⟩ := mmioStepList_sound env baseReg rest
        (mkNextState env st st.mach.data.regs st.mach.data.dmem (pc + BitVec.ofNat 32 sz)
          (.write addr (st.mach.data.regs.get rs2) 32 :: st.mmioLog))
        (pc + BitVec.ofNat 32 sz) pc1 hRest hLay rfl hBase
      exact ⟨s2, .step hS1 hS2, hPc2, hD2, hR2, hL2⟩

private theorem combohash_poll_live_core {env : MmioEnv 32} (baseReg : Reg)
    (hBaseNeA0 : .a0 ≠ baseReg)
    (pcHead pcAnd pcBr pcExit : BitVec 32)
    (hDec0 : boot0FetchDecode pcHead = some (2, ⟨.LW .a0 { base := baseReg, offset := .int64 12 }⟩))
    (hDec1 : boot0FetchDecode pcAnd = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩))
    (hDec2 : boot0FetchDecode pcBr = some (2, ⟨.BEQ .a0 .x0 (.int64 (-4))⟩))
    (hM0 : pcHead + 2#32 = pcAnd) (hM1 : pcAnd + 2#32 = pcBr)
    (hBack : pcBr + (-4 : Int64).toBitVec.setWidth 32 = pcHead)
    (hFall : pcBr + 2#32 = pcExit) (hAlH : pcHead.toNat % 2 = 0)
    (hLive : CombohashDoneLiveness env) (st : MmioState 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 pcHead)
    (hBase : st.mach.data.regs.get baseReg = HW_COMBOHASH_BASE) :
    ∃ (n : Nat) (st' : MmioState 32) (pfx : List (MmioEvent 32)) (v : BitVec 32),
      Boot0Steps env n st st' ∧ st'.mach.pc = pc64 pcExit ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      (∀ r, r ≠ .a0 → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      st'.mmioLog = pfx ++ st.mmioLog ∧
      v &&& 1#32 = 1#32 ∧ HasMmioEvent pfx (.read COMBOHASH_SFR_FR v 32) ∧
      (∀ e ∈ pfx, ∃ rv, e = .read COMBOHASH_SFR_FR rv 32) := by
  have hStepOne : ∀ s : MmioState 32, Bao1xMmioMemLayout s.mach.data.dmem →
      s.mach.pc = pc64 pcHead → s.mach.data.regs.get baseReg = HW_COMBOHASH_BASE →
      let rv := env.mmioRead s.tick COMBOHASH_SFR_FR 32
      ∃ s', Boot0Steps env 3 s s' ∧
        s'.mach.pc = pc64 (if rv &&& 1#32 = 1#32 then pcExit else pcHead) ∧
        s'.mach.data.dmem = s.mach.data.dmem ∧ s'.tick = s.tick + 3 ∧
        (∀ r, r ≠ .a0 → s'.mach.data.regs.get r = s.mach.data.regs.get r) ∧
        s'.mmioLog = .read COMBOHASH_SFR_FR rv 32 :: s.mmioLog := by
    intro s hL hP hB; dsimp only; let rv := env.mmioRead s.tick COMBOHASH_SFR_FR 32
    have hS0 := boot0Step_mmio_lw (env := env) (addr := COMBOHASH_SFR_FR) hL hP hDec0
      (by rw [hB]; decide) (by decide) (Or.inl (by decide))
    let s1 := mkNextState env s (s.mach.data.regs.set .a0 rv) s.mach.data.dmem pcAnd
      (.read COMBOHASH_SFR_FR rv 32 :: s.mmioLog)
    have hS1 := boot0Step_andi (env := env) (st := s1) rfl hDec1
    let s2 := mkNextState env s1
      (s1.mach.data.regs.set .a0 (s1.mach.data.regs.get .a0 &&& (1 : Int64).toBitVec.setWidth 32))
      s1.mach.data.dmem pcBr s1.mmioLog
    have hS2 := boot0Step_br (env := env) (st := s2) .beq rfl hDec2 (fun _ => hBack ▸ hAlH)
    have hA0_2 : s2.mach.data.regs.get .a0 = rv &&& 1#32 := by
      dsimp only [s2, s1, mkNextState]
      rw [regFile_get_set_same _ (by decide), regFile_get_set_same _ (by decide)]
      exact congrArg (rv &&& ·) (by decide)
    have hBit : rv &&& 1#32 = 0#32 ∨ rv &&& 1#32 = 1#32 := by
      have hLt : (rv &&& 1#32).toNat < 2 := by
        rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by decide)
      match h : (rv &&& 1#32).toNat with
      | 0 => exact Or.inl (BitVec.eq_of_toNat_eq h)
      | 1 => exact Or.inr (BitVec.eq_of_toNat_eq h)
      | _ + 2 => exact absurd hLt (Nat.not_lt.mpr (h ▸ Nat.le_add_left 2 _))
    rw [show (if BrKind.beq.eval (s2.mach.data.regs.get .a0) (s2.mach.data.regs.get .x0) = true
        then pcBr + (-4 : Int64).toBitVec.setWidth 32 else pcBr + 2#32) =
        if rv &&& 1#32 = 1#32 then pcExit else pcHead by
      rw [hA0_2, regFile_get_x0, hBack, hFall]
      rcases hBit with h | h <;> rw [h]
      · simp only [show BrKind.beq.eval 0#32 0#32 = true by decide,
          show (0#32 : BitVec 32) ≠ 1#32 by decide, ↓reduceIte]
      · simp only [show BrKind.beq.eval 1#32 0#32 = false by decide,
          Bool.false_eq_true, ↓reduceIte]] at hS2
    rw [hM0] at hS0; rw [hM1] at hS1
    refine ⟨_, .step hS0 (.step hS1 (.step hS2 (.refl _))), rfl, rfl, rfl, fun r hr => ?_, rfl⟩
    dsimp only [s2, s1, mkNextState]
    rw [regFile_get_set_of_ne _ hr.symm, regFile_get_set_of_ne _ hr.symm]
  have hInd : ∀ (k : Nat) (s : MmioState 32), Bao1xMmioMemLayout s.mach.data.dmem →
      s.mach.pc = pc64 pcHead → s.mach.data.regs.get baseReg = HW_COMBOHASH_BASE →
      env.mmioRead (s.tick + 3 * k) COMBOHASH_SFR_FR 32 &&& 1#32 = 1#32 →
      ∃ n st' pfx v, Boot0Steps env n s st' ∧ st'.mach.pc = pc64 pcExit ∧
        st'.mach.data.dmem = s.mach.data.dmem ∧
        (∀ r, r ≠ .a0 → st'.mach.data.regs.get r = s.mach.data.regs.get r) ∧
        st'.mmioLog = pfx ++ s.mmioLog ∧
        v &&& 1#32 = 1#32 ∧ HasMmioEvent pfx (.read COMBOHASH_SFR_FR v 32) ∧
        (∀ e ∈ pfx, ∃ rv, e = .read COMBOHASH_SFR_FR rv 32) := by
    intro k; induction k with
    | zero =>
      intro s hL hP hB hRdy; obtain ⟨s', hSt, hPc', hD', _, hReg', hLog'⟩ := hStepOne s hL hP hB
      simp only [Nat.mul_zero, Nat.add_zero] at hRdy; simp only [hRdy, ↓reduceIte] at hPc'
      exact ⟨3, s', [_], _, hSt, hPc', hD', hReg', hLog', hRdy, List.mem_cons_self ..,
        fun e he => by simp only [List.mem_singleton] at he; exact ⟨_, he⟩⟩
    | succ k' ih =>
      intro s hL hP hB hRdy; obtain ⟨s', hSt, hPc', hD', hT', hReg', hLog'⟩ := hStepOne s hL hP hB
      by_cases hNow : env.mmioRead s.tick COMBOHASH_SFR_FR 32 &&& 1#32 = 1#32
      · simp only [hNow, ↓reduceIte] at hPc'
        exact ⟨3, s', [_], _, hSt, hPc', hD', hReg', hLog', hNow, List.mem_cons_self ..,
          fun e he => by simp only [List.mem_singleton] at he; exact ⟨_, he⟩⟩
      · simp only [hNow, ↓reduceIte] at hPc'
        obtain ⟨n2, st2, pfx2, v, hSt2, hPc2, hD2, hReg2, hLog2, hV, hEv, hRds⟩ :=
          ih s' (hD' ▸ hL) hPc' ((hReg' baseReg hBaseNeA0.symm).trans hB)
          (by rw [hT', show s.tick + 3 + 3 * k' = s.tick + 3 * (k' + 1) by
                rw [Nat.mul_succ, Nat.add_comm (3 * k') 3, ← Nat.add_assoc]]; exact hRdy)
        refine ⟨3 + n2, st2, pfx2 ++ [_], v, hSt.trans hSt2, hPc2, hD2.trans hD',
          fun r hr => (hReg2 r hr).trans (hReg' r hr),
          by rw [hLog2, hLog', List.append_assoc]; rfl, hV, List.mem_append_left _ hEv, ?_⟩
        intro e he; simp only [List.mem_append, List.mem_singleton] at he
        rcases he with h1 | h2
        · exact hRds e h1
        · exact ⟨_, h2⟩
  obtain ⟨k, hk⟩ := hLive st.tick; exact hInd k st hLayout hPc hBase hk

theorem combohash_poll_live_reads {env : MmioEnv 32} (baseReg : Reg) (hBaseNeA0 : .a0 ≠ baseReg)
    (pcHead pcAnd pcBr pcExit : BitVec 32)
    (hDec0 : boot0FetchDecode pcHead = some (2, ⟨.LW .a0 { base := baseReg, offset := .int64 12 }⟩))
    (hDec1 : boot0FetchDecode pcAnd = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩))
    (hDec2 : boot0FetchDecode pcBr = some (2, ⟨.BEQ .a0 .x0 (.int64 (-4))⟩))
    (hM0 : pcHead + 2#32 = pcAnd) (hM1 : pcAnd + 2#32 = pcBr)
    (hBack : pcBr + (-4 : Int64).toBitVec.setWidth 32 = pcHead)
    (hFall : pcBr + 2#32 = pcExit) (hAlH : pcHead.toNat % 2 = 0)
    (hLive : CombohashDoneLiveness env) (st : MmioState 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 pcHead)
    (hBase : st.mach.data.regs.get baseReg = HW_COMBOHASH_BASE) :
    ∃ (n : Nat) (st' : MmioState 32) (pfx : List (MmioEvent 32)) (v : BitVec 32),
      Boot0Steps env n st st' ∧ st'.mach.pc = pc64 pcExit ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      (∀ r, r ≠ .a0 → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      st'.mmioLog = pfx ++ st.mmioLog ∧
      v &&& 1#32 = 1#32 ∧ HasMmioEvent pfx (.read COMBOHASH_SFR_FR v 32) ∧
      (∀ e ∈ pfx, ∃ rv, e = .read COMBOHASH_SFR_FR rv 32) :=
  combohash_poll_live_core baseReg hBaseNeA0 pcHead pcAnd pcBr pcExit
    hDec0 hDec1 hDec2 hM0 hM1 hBack hFall hAlH hLive st hLayout hPc hBase

private theorem combohash_poll_live {env : MmioEnv 32} (baseReg : Reg) (hBaseNeA0 : .a0 ≠ baseReg)
    (pcHead pcAnd pcBr pcExit : BitVec 32)
    (hDec0 : boot0FetchDecode pcHead = some (2, ⟨.LW .a0 { base := baseReg, offset := .int64 12 }⟩))
    (hDec1 : boot0FetchDecode pcAnd = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩))
    (hDec2 : boot0FetchDecode pcBr = some (2, ⟨.BEQ .a0 .x0 (.int64 (-4))⟩))
    (hM0 : pcHead + 2#32 = pcAnd) (hM1 : pcAnd + 2#32 = pcBr)
    (hBack : pcBr + (-4 : Int64).toBitVec.setWidth 32 = pcHead)
    (hFall : pcBr + 2#32 = pcExit) (hAlH : pcHead.toNat % 2 = 0)
    (hLive : CombohashDoneLiveness env) (st : MmioState 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 pcHead)
    (hBase : st.mach.data.regs.get baseReg = HW_COMBOHASH_BASE) :
    ∃ (n : Nat) (st' : MmioState 32) (pfx : List (MmioEvent 32)) (v : BitVec 32),
      Boot0Steps env n st st' ∧ st'.mach.pc = pc64 pcExit ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      (∀ r, r ≠ .a0 → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      st'.mmioLog = pfx ++ st.mmioLog ∧
      v &&& 1#32 = 1#32 ∧ HasMmioEvent pfx (.read COMBOHASH_SFR_FR v 32) := by
  obtain ⟨n, st', pfx, v, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    combohash_poll_live_core baseReg hBaseNeA0 pcHead pcAnd pcBr pcExit
      hDec0 hDec1 hDec2 hM0 hM1 hBack hFall hAlH hLive st hLayout hPc hBase
  exact ⟨n, st', pfx, v, h1, h2, h3, h4, h5, h6, h7⟩

theorem mmioStepExec_no_read (xs : List MmioStepSpec) (rf : RegFile 32) (l : List (MmioEvent 32))
    (hL : ∀ a v w, MmioEvent.read a v w ∉ l) :
    ∀ a v w, MmioEvent.read a v w ∉ (mmioStepExec xs rf l).2 := by
  induction xs generalizing rf l with
  | nil => exact hL
  | cons hd rest ih =>
    cases hd with
    | alu _ _ op => exact ih _ l hL
    | sw _ _ rs2 _ addr =>
      apply ih rf (.write addr (rf.get rs2) 32 :: l)
      intro a v w hm; simp only [List.mem_cons] at hm
      rcases hm with hEq | hIn
      · cases hEq
      · exact hL a v w hIn

private theorem ch_nat_mul_add_lt {a b k m : Nat} (ha : a < k) (hb : b < m) :
    a + k * b < k * m := by
  have h1 : a + k * b < k + k * b := Nat.add_lt_add_right ha (k * b)
  have h2 : k + k * b = k * (b + 1) := by rw [Nat.mul_succ, Nat.add_comm]
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_left k hb)

private theorem ch_pow2_32_eq : 256 * (256 * (256 * 256)) = 2 ^ 32 := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]

private theorem ch_byte4_horner (b0 b1 b2 b3 : Nat) :
    b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 =
      b0 + 256 * (b1 + 256 * (b2 + 256 * b3)) := by
  have h16 : (2 : Nat) ^ 16 = 256 * 256 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, Nat.pow_add, show (2 : Nat) ^ 8 = 256 from rfl]
  have h24 : (2 : Nat) ^ 24 = 256 * (256 * 256) := by
    rw [show (24 : Nat) = 8 + 16 from rfl, Nat.pow_add, h16, show (2 : Nat) ^ 8 = 256 from rfl]
  rw [show (2 : Nat) ^ 8 = 256 from rfl, h16, h24, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.add_assoc, Nat.add_assoc, Nat.mul_comm b1 256, Nat.mul_comm b2 (256 * 256),
      Nat.mul_comm b3 (256 * (256 * 256)), Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]

private theorem int_toBytes4_bytesU32LEAt (bs : List UInt8) (off : Nat) :
    Int.toBytes 4 (bytesU32LEAt bs off).toInt =
      [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0, bs.getD (off + 3) 0] := by
  have hb : ∀ u0 u1 u2 u3 : UInt8, Int.toBytes 4
      (BitVec.ofNat 32 (u0.toNat + (u1.toNat <<< 8) + (u2.toNat <<< 16) +
        (u3.toNat <<< 24))).toInt = [u0, u1, u2, u3] := fun u0 u1 u2 u3 => by
    have h0 : u0.toNat < 256 := u0.toBitVec.isLt; have h1 : u1.toNat < 256 := u1.toBitVec.isLt
    have h2 : u2.toNat < 256 := u2.toBitVec.isLt; have h3 : u3.toNat < 256 := u3.toBitVec.isLt
    let v := u0.toNat + (u1.toNat <<< 8) + (u2.toNat <<< 16) + (u3.toNat <<< 24)
    have hvEq : v = u0.toNat + 256 * (u1.toNat + 256 * (u2.toNat + 256 * u3.toNat)) := by
      dsimp only [v]; simp only [Nat.shiftLeft_eq]; exact ch_byte4_horner ..
    have hv : v < 2 ^ 32 :=
      ch_pow2_32_eq ▸ hvEq ▸ ch_nat_mul_add_lt h0 (ch_nat_mul_add_lt h1 (ch_nat_mul_add_lt h2 h3))
    have hOfB : Int.ofBytes [u0, u1, u2, u3] = (v : Int) := by
      rw [hvEq]; simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul,
        Int.zero_add, Int.natCast_add, Int.natCast_mul]
      rw [Int.mul_comm _ 256, Int.mul_comm _ 256, Int.mul_comm _ 256,
          Int.add_comm ((u0.toNat : Int)), Int.add_comm ((u1.toNat : Int)),
          Int.add_comm ((u2.toNat : Int))]; rfl
    have hTakeEq : (BitVec.ofNat 32 v).toInt.take 32 = (Int.ofBytes [u0, u1, u2, u3]).take 32 := by
      have hNat : (BitVec.ofNat 32 v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
      have hI : (BitVec.ofNat 32 v).toInt = (v : Int) ∨
          (BitVec.ofNat 32 v).toInt = (v : Int) - 4294967296 := by
        rw [BitVec.toInt, hNat]; split; · exact Or.inl rfl
        · exact Or.inr rfl
      simp only [Int.take, show (2 : Int) ^ 32 = 4294967296 from rfl, hOfB]
      rcases hI with h | h
      · rw [h]
      · rw [h, Int.sub_emod_right]
    rw [← Int.toBytes_emod 4, ← Int.toBytes_ofBytes_all [u0, u1, u2, u3]]
    change Int.toBytes 4 _ = Int.toBytes 4 (Int.ofBytes [u0, u1, u2, u3])
    rw [← Int.toBytes_emod 4 (Int.ofBytes [u0, u1, u2, u3]), hTakeEq]
  exact hb (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)

theorem wordRegionV2_bytesU32LEAt (base : BitVec 32) (nWords : Nat) (bs : List UInt8)
    (hLen : bs.length = 4 * nWords) :
    (CryptoRegionV2.word base nWords (fun j => bytesU32LEAt bs (4 * j))).asSep = Eq (bs.At base) :=
      by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only; congr 2
  have hFlat : ∀ k, 4 * k ≤ bs.length →
      (List.range k).flatMap (fun j => Int.toBytes 4 (bytesU32LEAt bs (4 * j)).toInt) =
        bs.take (4 * k) := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm4 : 4 * m + 4 ≤ bs.length := Nat.mul_succ 4 m ▸ hm
      have hSt : ∀ i < bs.length, bs.take (i + 1) = bs.take i ++ [bs.getD i 0] := fun i hi => by
        rw [List.take_succ_eq_append_getElem hi, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi, Option.getD_some]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          ih (Nat.le_trans (Nat.le_add_right _ 4) hm4), int_toBytes4_bytesU32LEAt, Nat.mul_succ,
          hSt (4 * m + 3) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hm4),
          hSt (4 * m + 2) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) hm4),
          hSt (4 * m + 1) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) hm4),
          hSt (4 * m) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) hm4)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hFlat nWords (Nat.le_of_eq hLen.symm), ← hLen, List.take_length]

theorem byteRegionV2_eq_list (base : BitVec 32) (bs : List UInt8) :
    (CryptoRegionV2.byte base bs.length (fun i => bs.getD i 0)).asSep = Eq (bs.At base) := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only; congr 2
  apply List.ext_getElem (by simp only [List.length_map, List.length_range])
  intro i _ hi2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi2, Option.getD_some]

theorem memBytesAt_of_sep (base : BitVec 32) (bs : List UInt8) (frame : Mem 32 → Prop)
    (dmem : Mem 32) (hLen : bs.length ≤ 2 ^ 32) (hMem : (Eq (bs.At base) ⋆ frame) dmem) :
    MemBytesAt dmem base bs := by
  intro i hi; rw [← byteRegionV2_eq_list base bs] at hMem
  have h1Eq : i + (bs.length - i) = bs.length := Nat.add_sub_of_le (Nat.le_of_lt hi)
  have h1 := byteRegionV2_split_at base i (bs.length - i) (fun j => bs.getD j 0) (h1Eq.symm ▸ hLen)
  rw [h1Eq] at h1
  have h2Eq : 1 + (bs.length - i - 1) = bs.length - i := by
    rw [Nat.add_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)]
  have h2 := byteRegionV2_split_at (base + BitVec.ofNat 32 i) 1 (bs.length - i - 1)
    (fun j => bs.getD (i + j) 0)
    (Nat.le_trans (h2Eq.symm ▸ Nat.sub_le bs.length i) hLen)
  rw [h2Eq] at h2
  have hOne : (CryptoRegionV2.byte (base + BitVec.ofNat 32 i) 1 (fun j => bs.getD (i +
      j) 0)).asSep =
      Eq ([bs.getD i 0].At (base + BitVec.ofNat 32 i)) := by
    unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
  rw [h1, h2, hOne] at hMem
  have hMem' : (Eq ([bs.getD i 0].At (base + BitVec.ofNat 32 i)) ⋆
      ((CryptoRegionV2.byte base i (fun j => bs.getD j 0)).asSep ⋆
       (CryptoRegionV2.byte (base + BitVec.ofNat 32 i + BitVec.ofNat 32 1) (bs.length - i - 1)
         (fun j => bs.getD (i + (1 + j)) 0)).asSep ⋆ frame)) dmem := by
    simp only [Std.ExtHashMap.sep_assoc] at hMem ⊢
    rw [Std.ExtHashMap.sep_comm_l] at hMem; exact hMem
  have hL := Mem.loadInt_sep [bs.getD i 0] (base + BitVec.ofNat 32 i) 1 _ dmem hMem' rfl
    (by decide)
  rw [hL]; simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]

theorem m0_dma_aperture (j n : Nat) (hj : j < n) (hn : n ≤ 128) :
    boot0Aperture (HW_SEG_LKEY_MEM + 0x400#32 + BitVec.ofNat 32 (4 * j)) = .m0 := by
  have hB : (HW_SEG_LKEY_MEM + 0x400#32).toNat = 0x4002_0400 := by decide
  have h4j : 4 * j < 512 := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hj hn) (by decide)
  have hSum : (HW_SEG_LKEY_MEM + 0x400#32 + BitVec.ofNat 32 (4 * j)).toNat = 0x4002_0400 + 4 * j :=
    by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hB, Nat.mod_eq_of_lt (Nat.lt_trans h4j (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left h4j 0x4002_0400) (by decide))]
  have hHi : (HW_SEG_LKEY_MEM + 0x400#32 + BitVec.ofNat 32 (4 * j)).extractLsb' 28 4 = 0x4#4 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hSum]
    have hDiv : (0x4002_0400 + 4 * j) / 2 ^ 28 = 4 := by
      rw [show (0x4002_0400 : Nat) = 0x20400 + 2 ^ 28 * 4 by decide, Nat.add_right_comm,
          Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left h4j 0x20400) (by decide)),
          Nat.zero_add]
    rw [hDiv]; decide
  rw [boot0Aperture, hHi]; decide

@[expose] def mEmpty : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
theorem mEmpty_matches (d : Mem 32) : mEmpty.Matches (Eq d) d :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, by
    unfold CryptoMemV2.asSep CryptoRegionV2.asSep; dsimp only [mEmpty]
    simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp]⟩
private theorem mEmpty_unmatch {d0 d1 : Mem 32} (h : mEmpty.Matches (Eq d0) d1) : d1 = d0 := by
  have hS := h.2.2.2.2.2.2
  unfold CryptoMemV2.asSep CryptoRegionV2.asSep at hS; dsimp only [mEmpty] at hS
  simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp] at hS; exact hS.symm

theorem symV2_alu_ckpt {α : Type} (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    {pc0 : BitVec 32} {st0 : MmioState 32} (summary : CryptoSymStateV2 → α) (exp : α)
    (hPc : st0.mach.pc = pc64 pc0)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, CryptoRegsV2.ofRegFile st0.mach.data.regs, mEmpty⟩).map
      summary = some exp) :
    ∃ (cs1 : CryptoSymStateV2) (st1 : MmioState 32),
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 cs1.pc ∧ cs1.regs.agrees cs1.mem st1.mach.data.regs ∧
      (cs1.mem = mEmpty → st1.mach.data.dmem = st0.mach.data.dmem) ∧ summary cs1 = exp := by
  obtain ⟨cs1, st1, hB, hL, ⟨hP, hR, hM⟩, hEq⟩ := symV2_ckpt env tr hChk summary exp
    ⟨hPc, CryptoRegsV2.ofRegFile_agrees mEmpty _, mEmpty_matches _⟩ hRun
  exact ⟨cs1, st1, hB, hL, hP, hR, fun hEm => mEmpty_unmatch (hEm ▸ hM), hEq⟩

/-! ### 2b. Compact Aligned `memcpy` (`0x6001_3df4`) via `CryptoSymV2` Layout Engine -/

structure McCkpt where
  pc : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t6 : BitVec 32
  s0 : BitVec 32
  ra : BitVec 32
  sp : BitVec 32
  cal : CalleeRegs
  mem : CryptoMemV2

@[expose] def getMcCkpt (cs : CryptoSymStateV2) : McCkpt :=
  { pc := cs.pc, a0 := (cs.regs.get .a0).eval, a1 := (cs.regs.get .a1).eval,
    a2 := (cs.regs.get .a2).eval, a3 := (cs.regs.get .a3).eval, a4 := (cs.regs.get .a4).eval,
    a6 := (cs.regs.get .a6).eval, a7 := (cs.regs.get .a7).eval, t6 := (cs.regs.get .t6).eval,
    s0 := (cs.regs.get .s0).eval, ra := (cs.regs.get .ra).eval, sp := (cs.regs.get .sp).eval,
    cal := getCalleeRegs cs.regs, mem := cs.mem }

private theorem ch_rvCal_mem :
    .s0 ∈ rvCalleeSaved ∧ .s1 ∈ rvCalleeSaved ∧ .s2 ∈ rvCalleeSaved ∧ .s3 ∈ rvCalleeSaved ∧
    .s4 ∈ rvCalleeSaved ∧ .s5 ∈ rvCalleeSaved ∧ .s6 ∈ rvCalleeSaved ∧ .s7 ∈ rvCalleeSaved ∧
    .s8 ∈ rvCalleeSaved ∧ .s9 ∈ rvCalleeSaved ∧ .s10 ∈ rvCalleeSaved ∧ .s11 ∈ rvCalleeSaved := by
  simp only [rvCalleeSaved, List.mem_cons, or_true, true_or, and_self]

theorem rfCalleeRegs_of_forall {rf1 rf2 : RegFile 32}
    (h : ∀ r ∈ rvCalleeSaved, rf1.get r = rf2.get r) : rfCalleeRegs rf1 = rfCalleeRegs rf2 := by
  have hm := ch_rvCal_mem; unfold rfCalleeRegs
  change CalleeRegs.mk (rf1.get .s0) (rf1.get .s1) (rf1.get .s2) (rf1.get .s3) (rf1.get .s4)
    (rf1.get .s5) (rf1.get .s6) (rf1.get .s7) (rf1.get .s8) (rf1.get .s9) (rf1.get .s10)
    (rf1.get .s11) = _
  rw [h .s0 hm.1, h .s1 hm.2.1, h .s2 hm.2.2.1, h .s3 hm.2.2.2.1, h .s4 hm.2.2.2.2.1,
      h .s5 hm.2.2.2.2.2.1, h .s6 hm.2.2.2.2.2.2.1, h .s7 hm.2.2.2.2.2.2.2.1,
      h .s8 hm.2.2.2.2.2.2.2.2.1, h .s9 hm.2.2.2.2.2.2.2.2.2.1, h .s10 hm.2.2.2.2.2.2.2.2.2.2.1,
      h .s11 hm.2.2.2.2.2.2.2.2.2.2.2]; rfl

theorem mc_seg_layout (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {m : CryptoMemV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32} (hPc : st0.mach.pc = pc64 pc0)
    (hAg : cr0.agrees m st0.mach.data.regs) (hM : m.Matches frame st0.mach.data.dmem)
    (hSr : m.InSram) (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (pc1 a0 a1 a2 a3 a4 a6 a7 t6 s0 ra sp : BitVec 32) (cal : CalleeRegs) (m1 : CryptoMemV2)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, m⟩).map getMcCkpt =
      some ⟨pc1, a0, a1, a2, a3, a4, a6, a7, t6, s0, ra, sp, cal, m1⟩) :
    ∃ st1, Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 pc1 ∧ m1.Matches frame st1.mach.data.dmem ∧ m1.InSram ∧
      Bao1xMmioMemLayout st1.mach.data.dmem ∧
      (trHasNoStore tr = true → st1.mach.data.dmem = st0.mach.data.dmem) ∧
      st1.mach.data.regs.get .a0 = a0 ∧ st1.mach.data.regs.get .a1 = a1 ∧
      st1.mach.data.regs.get .a2 = a2 ∧ st1.mach.data.regs.get .a3 = a3 ∧
      st1.mach.data.regs.get .a4 = a4 ∧ st1.mach.data.regs.get .a6 = a6 ∧
      st1.mach.data.regs.get .a7 = a7 ∧ st1.mach.data.regs.get .t6 = t6 ∧
      st1.mach.data.regs.get .s0 = s0 ∧ st1.mach.data.regs.get .ra = ra ∧
      st1.mach.data.regs.get .sp = sp ∧ rfCalleeRegs st1.mach.data.regs = cal := by
  obtain ⟨_, st1, hB, hL, ⟨hP, hR, hMe⟩, hSr1, hLy1, hD1, hEq⟩ :=
    symV2_ckpt_layout env tr hChk getMcCkpt ⟨pc1, a0, a1, a2, a3, a4, a6, a7, t6, s0, ra, sp, cal,
        m1⟩
      ⟨hPc, hAg, hM⟩ hSr hLay hRun
  exact ⟨st1, hB, hL, hP.trans (congrArg pc64 (congrArg McCkpt.pc hEq)),
    mem_matches_cast (congrArg McCkpt.mem hEq) hMe,
    (by have hM' : _ = m1 := congrArg McCkpt.mem hEq; exact hM' ▸ hSr1), hLy1, hD1,
    (hR .a0).1.trans (congrArg McCkpt.a0 hEq), (hR .a1).1.trans (congrArg McCkpt.a1 hEq),
    (hR .a2).1.trans (congrArg McCkpt.a2 hEq), (hR .a3).1.trans (congrArg McCkpt.a3 hEq),
    (hR .a4).1.trans (congrArg McCkpt.a4 hEq), (hR .a6).1.trans (congrArg McCkpt.a6 hEq),
    (hR .a7).1.trans (congrArg McCkpt.a7 hEq), (hR .t6).1.trans (congrArg McCkpt.t6 hEq),
    (hR .s0).1.trans (congrArg McCkpt.s0 hEq), (hR .ra).1.trans (congrArg McCkpt.ra hEq),
    (hR .sp).1.trans (congrArg McCkpt.sp hEq), calleeRegs_rf_eq hR (congrArg McCkpt.cal hEq)⟩

theorem mc_alu_seg (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {st0 : MmioState 32}
    (hPc : st0.mach.pc = pc64 pc0) (pc1 a0 a1 a2 a3 a4 a6 a7 t6 s0 ra sp : BitVec 32)
    (cal : CalleeRegs)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, CryptoRegsV2.ofRegFile st0.mach.data.regs, mEmpty⟩).map
      getMcCkpt = some ⟨pc1, a0, a1, a2, a3, a4, a6, a7, t6, s0, ra, sp, cal, mEmpty⟩) :
    ∃ st1, Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 pc1 ∧ st1.mach.data.dmem = st0.mach.data.dmem ∧
      st1.mach.data.regs.get .a0 = a0 ∧ st1.mach.data.regs.get .a1 = a1 ∧
      st1.mach.data.regs.get .a2 = a2 ∧ st1.mach.data.regs.get .a3 = a3 ∧
      st1.mach.data.regs.get .a4 = a4 ∧ st1.mach.data.regs.get .a6 = a6 ∧
      st1.mach.data.regs.get .a7 = a7 ∧ st1.mach.data.regs.get .t6 = t6 ∧
      st1.mach.data.regs.get .s0 = s0 ∧ st1.mach.data.regs.get .ra = ra ∧
      st1.mach.data.regs.get .sp = sp ∧ rfCalleeRegs st1.mach.data.regs = cal := by
  obtain ⟨_, st1, hB, hL, hP, hR, hD, hEq⟩ := symV2_alu_ckpt env tr hChk getMcCkpt
    ⟨pc1, a0, a1, a2, a3, a4, a6, a7, t6, s0, ra, sp, cal, mEmpty⟩ hPc hRun
  exact ⟨st1, hB, hL, hP.trans (congrArg pc64 (congrArg McCkpt.pc hEq)),
    hD (congrArg McCkpt.mem hEq),
    (hR .a0).1.trans (congrArg McCkpt.a0 hEq), (hR .a1).1.trans (congrArg McCkpt.a1 hEq),
    (hR .a2).1.trans (congrArg McCkpt.a2 hEq), (hR .a3).1.trans (congrArg McCkpt.a3 hEq),
    (hR .a4).1.trans (congrArg McCkpt.a4 hEq), (hR .a6).1.trans (congrArg McCkpt.a6 hEq),
    (hR .a7).1.trans (congrArg McCkpt.a7 hEq), (hR .t6).1.trans (congrArg McCkpt.t6 hEq),
    (hR .s0).1.trans (congrArg McCkpt.s0 hEq), (hR .ra).1.trans (congrArg McCkpt.ra hEq),
    (hR .sp).1.trans (congrArg McCkpt.sp hEq), calleeRegs_rf_eq hR (congrArg McCkpt.cal hEq)⟩

private noncomputable def tr_mc_p1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013df4#32, 4, .AUIPC .t1 (.int64 0)), (0x60013df8#32, 4, .JALR .x0 .t1 (.int64 116)),
   (0x60013e68#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x60013e6a#32, 2, .SW .s0 ⟨.sp, .int64 12⟩),
   (0x60013e6c#32, 2, .ADDI .a3 .x0 (.int64 16))]
private noncomputable def tr_mc_p2 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013e72#32, 4, .SUB .a3 .x0 .a0), (0x60013e76#32, 4, .ANDI .a6 .a3 (.int64 3)),
   (0x60013e7a#32, 4, .ADD .t6 .a0 .a6)]
private noncomputable def tr_mc_p3 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013e98#32, 4, .ADD .s0 .a1 .a6), (0x60013e9c#32, 4, .SUB .a7 .a2 .a6),
   (0x60013ea0#32, 4, .ANDI .a4 .a7 (.int64 (-4))), (0x60013ea4#32, 4, .ANDI .a2 .s0 (.int64 3)),
   (0x60013ea8#32, 4, .ADD .a3 .t6 .a4)]
private noncomputable def tr_mc_ep1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013ec2#32, 4, .ADD .a1 .s0 .a4), (0x60013ec6#32, 4, .ANDI .a2 .a7 (.int64 3)),
   (0x60013eca#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_mc_ep2 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013ed2#32, 2, .JAL .x0 (.int64 28)), (0x60013eee#32, 2, .LW .s0 ⟨.sp, .int64 12⟩),
   (0x60013ef0#32, 2, .ADDI .sp .sp (.int64 16))]

private theorem chk_mc_all :
    boot0CheckTrace tr_mc_p1 ∧ boot0CheckTrace tr_mc_p2 ∧ boot0CheckTrace tr_mc_p3 ∧
    boot0CheckTrace tr_mc_ep1 ∧ boot0CheckTrace tr_mc_ep2 ∧
    boot0CheckTrace [(0x60013eb2#32, 2, .ADD .a2 .x0 .s0)] ∧
    boot0CheckTrace [(0x60013eb4#32, 2, .LW .a5 ⟨.a2, .int64 0⟩)] ∧
    boot0CheckTrace [(0x60013eb6#32, 4, .SW .a5 ⟨.t6, .int64 0⟩)] ∧
    boot0CheckTrace [(0x60013eba#32, 2, .ADDI .t6 .t6 (.int64 4)),
                     (0x60013ebc#32, 2, .ADDI .a2 .a2 (.int64 4))] := by decide

private theorem chk_mc_br :
    boot0FetchDecode 0x60013e6e#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 102)⟩) ∧
    boot0FetchDecode 0x60013e7e#32 = some (4, ⟨.BGEU .a0 .t6 (.int64 26)⟩) ∧
    boot0FetchDecode 0x60013eac#32 = some (2, ⟨.BNE .a2 .x0 (.int64 72)⟩) ∧
    boot0FetchDecode 0x60013eae#32 = some (4, ⟨.BGEU .t6 .a3 (.int64 20)⟩) ∧
    boot0FetchDecode 0x60013eb6#32 = some (4, ⟨.SW .a5 ⟨.t6, .int64 0⟩⟩) ∧
    boot0FetchDecode 0x60013ebe#32 = some (4, ⟨.BLTU .t6 .a3 (.int64 (-10))⟩) ∧
    boot0FetchDecode 0x60013ece#32 = some (4, ⟨.BLTU .a3 .a4 (.int64 16)⟩) ∧
    boot0FetchDecode 0x60013ef2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem bao1xBoot0_memcpy_gen (env : MmioEnv 32) (st : MmioState 32)
    (restFrame : Mem 32 → Prop) (spBase dst src ra : BitVec 32) (nWords : Nat)
    (stackW srcW : Nat → BitVec 32) (InvMem : Nat → Mem 32 → List (MmioEvent 32) → Prop)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = src)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 (4 * nWords))
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0) (hNGe : 4 ≤ nWords)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 16)
    (hDstAl : dst.toNat % 4 = 0) (hDstNW : dst.toNat + 4 * nWords < 2 ^ 32)
    (hSrcAl : src.toNat % 4 = 0) (hSrcNW : src.toNat + 4 * nWords < 2 ^ 32)
    (hMem : ((CryptoRegionV2.word spBase 4 stackW).asSep ⋆ restFrame) st.mach.data.dmem)
    (hInv0 : ∀ d, Bao1xMmioMemLayout d →
      ((CryptoRegionV2.word spBase 4
        (fun j => if j == 3 then st.mach.data.regs.get .s0 else stackW j)).asSep ⋆
        restFrame) d → InvMem 0 d st.mmioLog)
    (hInvSrc : ∀ i d l, i < nWords → InvMem i d l →
      Bao1xMmioMemLayout d ∧ ∃ f', ((CryptoRegionV2.word src nWords srcW).asSep ⋆ f') d)
    (hInvSp : ∀ d l, InvMem nWords d l → Bao1xMmioMemLayout d ∧ ∃ f',
      ((CryptoRegionV2.word spBase 4
        (fun j => if j == 3 then st.mach.data.regs.get .s0 else stackW j)).asSep ⋆ f') d)
    (hStepSw : ∀ i s, i < nWords → InvMem i s.mach.data.dmem s.mmioLog →
      s.mach.pc = pc64 0x60013eb6#32 → s.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * i) →
      s.mach.data.regs.get .a5 = srcW i →
      ∃ s', Boot0Step env s s' ∧ s'.mach.pc = pc64 0x60013eba#32 ∧
        s'.mach.data.regs = s.mach.data.regs ∧ InvMem (i + 1) s'.mach.data.dmem s'.mmioLog) :
    ∃ (k : Nat) (st' : MmioState 32), Boot0Steps env k st st' ∧
      InvMem nWords st'.mach.data.dmem st'.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .a0 = dst ∧ st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) := by
  have hT := chk_mc_all; have hB := chk_mc_br
  have hN4Lt : 4 * nWords < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hDstNW
  have hSpV : (CryptoRegionV2.word spBase 4 stackW).Valid :=
    ⟨hSpAl, Nat.le_of_lt (Nat.lt_of_le_of_lt hSpSram.2 sram_top_lt_pow32_ch)⟩
  let rf0 := st.mach.data.regs; let cal0 := rfCalleeRegs rf0
  let sw1 := fun j => if j == 3 then rf0.X8 else stackW j
  obtain ⟨_, s1, hB1, hL1, hP1, hR1, hM1, hLy1, _, hEq1⟩ :=
    mk1_run env tr_mc_p1 hT.1 (r1 := .word spBase 4 sw1)
      (fun cs => (cs.pc, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval, (cs.regs.get .a2).eval,
        (cs.regs.get .a3).eval, (cs.regs.get .ra).eval, (cs.regs.get .sp).eval,
        getCalleeRegs cs.regs))
      (0x60013e6e#32, rf0.X10, rf0.X11, rf0.X12, 16#32, rf0.X1, spBase + 0#32, cal0)
      hPc (agrees_ptr1 Reg.noConfusion hSp) hSpV hMem hSpSram hLayout rfl
  simp only [Prod.mk.injEq] at hEq1; rcases hEq1 with ⟨e1P, e1A0, e1A1, e1A2, e1A3, e1Ra, e1Sp, e1C⟩
  obtain ⟨s2, hS2, hL2, hP2, hR2, hD2⟩ :=
    boot0Step_bltu env (hP1.trans (congrArg pc64 e1P)) hB.1 (by decide)
  rw [show (s1.mach.data.regs.get .a2).ult (s1.mach.data.regs.get .a3) = false by
    rw [(hR1 .a2).1, e1A2, (hR1 .a3).1, e1A3, show rf0.X12 = BitVec.ofNat 32 (4 * nWords) from hA2,
        BitVec.ult, bv32_ofNat_toNat_lt _ hN4Lt]
    change decide (4 * nWords < 16) = false
    exact decide_eq_false (Nat.not_lt.mpr (Nat.mul_le_mul_left 4 hNGe))] at hP2
  simp only [Bool.false_eq_true, ↓reduceIte] at hP2
  let rf2 := s2.mach.data.regs
  have h2A0 : rf2.X10 = dst := (congrArg (·.get .a0) hR2).trans ((hR1 .a0).1.trans (e1A0.trans hA0))
  have h2A1 : rf2.X11 = src := (congrArg (·.get .a1) hR2).trans ((hR1 .a1).1.trans (e1A1.trans hA1))
  have h2A2 : rf2.X12 = BitVec.ofNat 32 (4 * nWords) :=
    (congrArg (·.get .a2) hR2).trans ((hR1 .a2).1.trans (e1A2.trans hA2))
  have h2Ra : rf2.X1 = ra := (congrArg (·.get .ra) hR2).trans ((hR1 .ra).1.trans (e1Ra.trans hRa))
  have h2Sp : rf2.X2 = spBase :=
    (congrArg (·.get .sp) hR2).trans ((hR1 .sp).1.trans (e1Sp.trans (BitVec.add_zero spBase)))
  have h2Cal : rfCalleeRegs rf2 = cal0 :=
    (congrArg rfCalleeRegs hR2).trans (calleeRegs_rf_eq hR1 e1C)
  obtain ⟨s3, hB3, hL3, hP3, hD3, h3A0, h3A1, h3A2, _, _, h3A6, _, h3T6, _, h3Ra, h3Sp, h3Cal⟩ :=
    mc_alu_seg env tr_mc_p2 hT.2.1 hP2 0x60013e7e#32 rf2.X10 rf2.X11 rf2.X12 (0#32 - rf2.X10)
      rf2.X14 ((0#32 - rf2.X10) &&& 3#32) rf2.X17 (rf2.X10 + ((0#32 - rf2.X10) &&& 3#32))
      rf2.X8 rf2.X1 rf2.X2 (rfCalleeRegs rf2) rfl
  obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ := boot0Step_bgeu env hP3 hB.2.1 (by decide)
  rw [h2A0] at h3A0; rw [h2A0, bv32_neg_and3_of_mod4 dst hDstAl] at h3A6
  rw [h2A0, bv32_neg_and3_of_mod4 dst hDstAl, BitVec.add_zero] at h3T6
  rw [show (s3.mach.data.regs.get .a0).ult (s3.mach.data.regs.get .t6) = false by
    rw [h3A0, h3T6]; simp [BitVec.ult]] at hP4
  simp only [Bool.not_false, ↓reduceIte] at hP4
  let rf4 := s4.mach.data.regs
  have h4A0 : rf4.X10 = dst := (congrArg (·.get .a0) hR4).trans h3A0
  have h4A1 : rf4.X11 = src := (congrArg (·.get .a1) hR4).trans (h3A1.trans h2A1)
  have h4A2 : rf4.X12 = BitVec.ofNat 32 (4 * nWords) :=
    (congrArg (·.get .a2) hR4).trans (h3A2.trans h2A2)
  have h4A6 : rf4.X16 = 0#32 := (congrArg (·.get .a6) hR4).trans h3A6
  have h4T6 : rf4.X31 = dst := (congrArg (·.get .t6) hR4).trans h3T6
  have h4Ra : rf4.X1 = ra := (congrArg (·.get .ra) hR4).trans (h3Ra.trans h2Ra)
  have h4Sp : rf4.X2 = spBase := (congrArg (·.get .sp) hR4).trans (h3Sp.trans h2Sp)
  have h4Cal : rfCalleeRegs rf4 = cal0 := (congrArg rfCalleeRegs hR4).trans (h3Cal.trans h2Cal)
  obtain ⟨s5, hB5, hL5, hP5, hD5, h5A0, _, h5A2, h5A3, _, _, h5A7, h5T6, h5S0, h5Ra, h5Sp, h5Cal⟩ :=
    mc_alu_seg env tr_mc_p3 hT.2.2.1 hP4 0x60013eac#32 rf4.X10 rf4.X11 ((rf4.X11 +
        rf4.X16) &&& 3#32)
      (rf4.X31 + ((rf4.X12 - rf4.X16) &&& (-4 : Int64).toBitVec.setWidth 32))
      ((rf4.X12 - rf4.X16) &&& (-4 : Int64).toBitVec.setWidth 32) rf4.X16 (rf4.X12 - rf4.X16)
      rf4.X31 (rf4.X11 + rf4.X16) rf4.X1 rf4.X2 { rfCalleeRegs rf4 with s0 :=
        rf4.X11 + rf4.X16 } rfl
  obtain ⟨s6, hS6, hP6, hR6, hD6, hL6⟩ :=
    boot0Step_br_ex (env := env) .bne hP5 hB.2.2.1 (fun _ => by decide)
  rw [h4A1, h4A6, BitVec.add_zero, bv32_and3_of_mod4 src hSrcAl] at h5A2
  rw [show BrKind.bne.eval (s5.mach.data.regs.get .a2) (s5.mach.data.regs.get .x0) = false by
    rw [h5A2, regFile_get_x0]; rfl] at hP6
  simp only [Bool.false_eq_true, ↓reduceIte] at hP6
  rw [h4T6, h4A2, h4A6, BitVec.sub_zero,
      bv32_and_neg4_of_mod4 _ (by rw [bv32_ofNat_toNat_lt _ hN4Lt, Nat.mul_mod_right])] at h5A3
  rw [h4T6] at h5T6; rw [h4A1, h4A6, BitVec.add_zero] at h5S0
  rw [h4A2, h4A6, BitVec.sub_zero] at h5A7
  obtain ⟨s7, hS7, hL7, hP7, hR7, hD7⟩ := boot0Step_bgeu env hP6 hB.2.2.2.1 (by decide)
  rw [show (s6.mach.data.regs.get .t6).ult (s6.mach.data.regs.get .a3) = true by
    rw [hR6, h5T6, h5A3]
    have h := bv32_ult_add dst 0 (4 * nWords) (Nat.add_zero dst.toNat ▸ dst.isLt) hDstNW
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero] at h; rw [h]
    exact decide_eq_true
      (Nat.lt_of_lt_of_le (by decide : 0 < 4 * 4) (Nat.mul_le_mul_left 4 hNGe))] at hP7
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hP7
  obtain ⟨s8, hB8, hL8, hP8, hD8, h8A0, _, h8A2, h8A3, _, _, h8A7, h8T6, h8S0, h8Ra, h8Sp, h8Cal⟩ :=
    mc_alu_seg env [(0x60013eb2#32, 2, .ADD .a2 .x0 .s0)] hT.2.2.2.2.2.1 hP7 0x60013eb4#32
      s7.mach.data.regs.X10 s7.mach.data.regs.X11 (0#32 +
          s7.mach.data.regs.X8) s7.mach.data.regs.X13
      s7.mach.data.regs.X14 s7.mach.data.regs.X16 s7.mach.data.regs.X17 s7.mach.data.regs.X31
      s7.mach.data.regs.X8 s7.mach.data.regs.X1 s7.mach.data.regs.X2
        (rfCalleeRegs s7.mach.data.regs) rfl
  let Inv : Nat → MmioState 32 → Prop := fun i s =>
    i ≤ nWords ∧ s.mach.pc = pc64 (if i < nWords then 0x60013eb4#32 else 0x60013ec2#32) ∧
    InvMem i s.mach.data.dmem s.mmioLog ∧ s.mach.data.regs.get .ra = ra ∧
    s.mach.data.regs.get .sp = spBase ∧ s.mach.data.regs.get .a0 = dst ∧
    s.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nWords) ∧
    s.mach.data.regs.get .a7 = BitVec.ofNat 32 (4 * nWords) ∧
    s.mach.data.regs.get .s0 = src ∧ rfCalleeRegs s.mach.data.regs = { cal0 with s0 := src }
  have hLoopStep : ∀ i s, Inv i s → i < nWords → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' :=
    by
    intro i s ⟨_, hPcs, hMems, hRas, hSps, hA0s, hA2s, hT6s, hA3s, hA7s, hS0s, hCals⟩ hi
    simp only [hi, ↓reduceIte] at hPcs
    obtain ⟨_, _, hSrcMem⟩ := hInvSrc i s.mach.data.dmem s.mmioLog hi hMems
    let ms : CryptoMemV2 := ⟨.word src nWords srcW, .empty, .empty, .empty, .empty, .empty⟩
    let off := BitVec.ofNat 32 (4 * i)
    let rs := mkCryptoRegsV2 s.mach.data.regs [(.a2, .ptr 0 src off)]
    have h4iLe : 4 * i + 4 ≤ 4 * nWords := Nat.mul_succ 4 i ▸ Nat.mul_le_mul_left 4 hi
    have hOffN : off.toNat = 4 * i :=
      bv32_ofNat_toNat_lt _ (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hi (by decide)) hN4Lt)
    have hRunLw : cryptoSymTraceV2 [(0x60013eb4#32, 2, .LW .a5 ⟨.a2, .int64 0⟩)] ⟨0x60013eb4#32, rs,
        ms⟩ =
        some ⟨0x60013eb6#32, rs.set .a5 (.val (srcW i)), ms⟩ := by
      have h1 := symV2_lw0_word 2 .a5 .a2 0x60013eb4#32 src 0 nWords srcW off rs ms rfl rfl
        (by rw [hOffN, Nat.mul_mod_right]) (by rw [hOffN]; exact h4iLe)
      rw [hOffN, Nat.mul_div_right _ (by decide)] at h1; exact symV2_cons rfl h1 rfl
    obtain ⟨sa, hBa, hLa, ⟨hPa, hRa', _⟩⟩ :=
      cryptoSymTraceV2_sound env _ (cs := ⟨0x60013eb4#32, rs, ms⟩) hT.2.2.2.2.2.2.1
        ⟨hPcs, agrees_ptr1 (r := .word src nWords srcW) Reg.noConfusion hA2s,
         cryptoMemV2_mk1_matches ⟨hSrcAl, Nat.le_of_lt hSrcNW⟩ hSrcMem⟩ hRunLw
    have hDa : sa.mach.data.dmem = s.mach.data.dmem := by
      rcases mmioByteStep_execDecoded_eq hPcs
        (stepB_of_boot0FetchDecode hT.2.2.2.2.2.2.1.1) (mmioByteSteps_one_inv hBa) with ⟨_, hEv⟩
      have h := evalEffectsMmio_noStore_dmem hEv trivial; exact h
    obtain ⟨sb, hSw, hPcb, hRb, hMemb⟩ := hStepSw i sa hi (hDa ▸ hLa ▸ hMems) hPa
      ((hRa' .t6).1.trans hT6s) (hRa' .a5).1
    obtain ⟨sd, hBd, hLd, hPd, hDd, hdA0, _, hdA2, hdA3, _, _, hdA7, hdT6, hdS0, hdRa, hdSp,
        hdCal⟩ :=
      mc_alu_seg env [(0x60013eba#32, 2, .ADDI .t6 .t6 (.int64 4)), (0x60013ebc#32, 2,
          .ADDI .a2 .a2 (.int64 4))]
        hT.2.2.2.2.2.2.2.2 hPcb 0x60013ebe#32 sb.mach.data.regs.X10 sb.mach.data.regs.X11
        (sb.mach.data.regs.X12 +
            4#32) sb.mach.data.regs.X13 sb.mach.data.regs.X14 sb.mach.data.regs.X16
        sb.mach.data.regs.X17 (sb.mach.data.regs.X31 +
            4#32) sb.mach.data.regs.X8 sb.mach.data.regs.X1
        sb.mach.data.regs.X2 (rfCalleeRegs sb.mach.data.regs) rfl
    have hStep4 : BitVec.ofNat 32 (4 * i) + 4#32 = BitVec.ofNat 32 (4 * (i + 1)) := by
      rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add, ← Nat.mul_succ]
    rw [show sb.mach.data.regs.X31 =
        dst + BitVec.ofNat 32 (4 * i) from hRb ▸ (hRa' .t6).1.trans hT6s,
        BitVec.add_assoc, hStep4] at hdT6
    rw [show sb.mach.data.regs.X12 = src + BitVec.ofNat 32 (4 * i) from hRb ▸ (hRa' .a2).1,
        BitVec.add_assoc, hStep4] at hdA2
    rw [show sb.mach.data.regs.X13 =
        dst + BitVec.ofNat 32 (4 * nWords) from hRb ▸ (hRa' .a3).1.trans hA3s] at hdA3
    obtain ⟨se, hBe, hLe, hPce, hRe, hDe⟩ := boot0Step_bltu env hPd hB.2.2.2.2.2.1 (by decide)
    rw [hdT6, hdA3, bv32_ult_add dst _ _
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hi) _) hDstNW) hDstNW] at hPce
    refine ⟨_, se, (hBa.trans (boot0Steps_one hSw)).trans (hBd.trans (boot0Steps_one hBe)), hi,
      by by_cases hlt : i + 1 < nWords
         · simp only [hlt, Nat.mul_lt_mul_left (by decide : 0 < 4), decide_true,
             ↓reduceIte] at hPce ⊢
           exact hPce
         · simp only [hlt, Nat.mul_lt_mul_left (by decide : 0 < 4), decide_false,
             Bool.false_eq_true, ↓reduceIte] at hPce ⊢; exact hPce,
      by rw [hDe, hDd, hLe, hLd]; exact hMemb,
      hRe ▸ hdRa.trans (hRb ▸ (hRa' .ra).1.trans hRas),
        hRe ▸ hdSp.trans (hRb ▸ (hRa' .sp).1.trans hSps),
      hRe ▸ hdA0.trans (hRb ▸ (hRa' .a0).1.trans hA0s), hRe ▸ hdA2, hRe ▸ hdT6, hRe ▸ hdA3,
      hRe ▸ hdA7.trans (hRb ▸ (hRa' .a7).1.trans hA7s),
        hRe ▸ hdS0.trans (hRb ▸ (hRa' .s0).1.trans hS0s),
      hRe ▸ hdCal.trans (hRb ▸ (calleeRegs_rf_eq hRa' rfl).trans hCals)⟩
  have hD8Eq : s8.mach.data.dmem = s1.mach.data.dmem :=
    hD8.trans (hD7.trans (hD6.trans (hD5.trans (hD4.trans (hD3.trans hD2)))))
  have hL8Eq : s8.mmioLog = st.mmioLog := by rw [hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL1]
  have hNPos : 0 < nWords := Nat.lt_of_lt_of_le (by decide) hNGe
  have hInvInit : Inv 0 s8 := ⟨Nat.zero_le _, by simp only [hNPos, ↓reduceIte]; exact hP8,
    hD8Eq ▸ hL8Eq ▸ hInv0 s1.mach.data.dmem hLy1 hM1,
    h8Ra.trans (hR7 ▸ hR6 ▸ h5Ra.trans h4Ra), h8Sp.trans (hR7 ▸ hR6 ▸ h5Sp.trans h4Sp),
    h8A0.trans (hR7 ▸ hR6 ▸ h5A0.trans h4A0),
    h8A2.trans (by rw [BitVec.zero_add, show s7.mach.data.regs.X8 = src from hR7 ▸ hR6 ▸ h5S0,
        show 4 * 0 = 0 from rfl, BitVec.add_zero]),
    h8T6.trans (hR7 ▸ hR6 ▸ by change s5.mach.data.regs.get .t6 = _; rw [h5T6,
        show 4 * 0 = 0 from rfl, BitVec.add_zero]),
    h8A3.trans (hR7 ▸ hR6 ▸ h5A3), h8A7.trans (hR7 ▸ hR6 ▸ h5A7), h8S0.trans (hR7 ▸ hR6 ▸ h5S0),
    h8Cal.trans (by rw [hR7, hR6, h5Cal, h4Cal, h4A1, h4A6, BitVec.add_zero])⟩
  obtain ⟨_, sL, hBL, _, hPcL, hMemL, hLRa, hLSp, hLA0, _, _, _, hLA7, _, hLCal⟩ :=
    boot0Loop_iter hLoopStep nWords 0 s8 (by rw [Nat.zero_add]; exact Nat.le_refl nWords) hInvInit
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hPcL; simp only [Nat.zero_add] at hMemL
  let rfL := sL.mach.data.regs
  obtain ⟨e1, hBe1, hLe1, hPe1, hDe1, he1A0, _, _, he1A3, he1A4, _, _, _, _, he1Ra, he1Sp,
      he1Cal⟩ :=
    mc_alu_seg env tr_mc_ep1 hT.2.2.2.1 hPcL 0x60013ece#32 rfL.X10 (rfL.X8 + rfL.X14)
      (rfL.X17 &&& 3#32) rfL.X13 (rfL.X13 + (rfL.X17 &&& 3#32)) rfL.X16 rfL.X17 rfL.X31 rfL.X8
      rfL.X1 rfL.X2 (rfCalleeRegs rfL) rfl
  obtain ⟨e2, hSe1, hLe2, hPe2, hRe2, hDe2⟩ := boot0Step_bltu env hPe1 hB.2.2.2.2.2.2.1 (by decide)
  rw [show (e1.mach.data.regs.get .a3).ult (e1.mach.data.regs.get .a4) = false by
    rw [he1A3, he1A4, show rfL.X17 = BitVec.ofNat 32 (4 * nWords) from hLA7,
        bv32_and3_of_mod4 _ (by rw [bv32_ofNat_toNat_lt _ hN4Lt, Nat.mul_mod_right]),
        BitVec.add_zero]
    simp [BitVec.ult]] at hPe2
  simp only [Bool.false_eq_true, ↓reduceIte] at hPe2
  obtain ⟨hLyL, _, hSpMemL⟩ := hInvSp sL.mach.data.dmem sL.mmioLog hMemL
  let rfE2 := e2.mach.data.regs
  have hDe2Eq : e2.mach.data.dmem = sL.mach.data.dmem := hDe2.trans hDe1
  obtain ⟨_, e3, hBe3, hLe3, hPe3, hRe3, _, _, hDe3Fn, hEq3⟩ :=
    mk1_run env tr_mc_ep2 hT.2.2.2.2.1 (r0 := .word spBase 4 sw1) (r1 := .word spBase 4 sw1)
      (fun cs => (cs.pc, (cs.regs.get .a0).eval, (cs.regs.get .ra).eval, (cs.regs.get .sp).eval,
        getCalleeRegs cs.regs))
      (0x60013ef2#32, rfE2.X10, rfE2.X1, spBase + 16#32, { rfCalleeRegs rfE2 with s0 := rf0.X8 })
      hPe2 (agrees_ptr1 (r := .word spBase 4 sw1) Reg.noConfusion (by
        rw [BitVec.add_zero]; exact (congrArg (·.get .sp) hRe2).trans (he1Sp.trans hLSp)))
      ⟨hSpAl, hSpV.2⟩ (hDe2Eq ▸ hSpMemL) hSpSram (hDe2Eq ▸ hLyL) rfl
  simp only [Prod.mk.injEq] at hEq3; rcases hEq3 with ⟨e3P, e3A0, e3Ra, e3Sp, e3Cal⟩
  obtain ⟨e4, hRet, hLe4, hPe4, hRe4, hDe4⟩ :=
    boot0Step_ret env (hPe3.trans (congrArg pc64 e3P))
      ((hRe3 .ra).1.trans (e3Ra.trans ((congrArg (·.get .ra) hRe2).trans (he1Ra.trans hLRa)))) hRaAl
        hB.2.2.2.2.2.2.2
  refine ⟨_, e4,
    (((((((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4)).trans hB5).trans
      (boot0Steps_one hS6)).trans (boot0Steps_one hS7)).trans hB8).trans
      (hBL.trans (((hBe1.trans (boot0Steps_one hSe1)).trans hBe3).trans (boot0Steps_one hRet))),
    by rw [hDe4, hDe3Fn (by decide), hDe2Eq, hLe4, hLe3, hLe2, hLe1]; exact hMemL,
    hPe4, hRe4 ▸ (hRe3 .a0).1.trans
      (e3A0.trans ((congrArg (·.get .a0) hRe2).trans (he1A0.trans hLA0))),
    hRe4 ▸ (hRe3 .sp).1.trans e3Sp,
    calleeRegs_to_forall (hRe4 ▸ (calleeRegs_rf_eq hRe3 e3Cal).trans
      (by rw [show rfCalleeRegs rfE2 =
          { cal0 with s0 := src } from (congrArg rfCalleeRegs hRe2).trans (he1Cal.trans hLCal)]
          rfl))⟩

theorem bao1xBoot0_memcpy_m2_to_m0_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop) (spBase dst src ra : BitVec 32) (nWords : Nat)
    (stackW srcW : Nat → BitVec 32) (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_MEMCPY) (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = src)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 (4 * nWords))
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0) (hNGe : 4 ≤ nWords)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 16)
    (hDstAl : dst.toNat % 4 = 0) (hDstNoWrap : dst.toNat + 4 * nWords < 2 ^ 32)
    (hDstM0 : ∀ j < nWords, boot0Aperture (dst + BitVec.ofNat 32 (4 * j)) = .m0)
    (hSrcAl : src.toNat % 4 = 0) (hSrcNoWrap : src.toNat + 4 * nWords < 2 ^ 32)
    (hMem : ((CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.word src nWords srcW).asSep ⋆ frame) st.mach.data.dmem) :
    let evs := (List.range nWords).map fun j =>
      MmioEvent.write (dst + BitVec.ofNat 32 (4 * j)) (srcW j) 32
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = evs.reverse ++ st.mmioLog ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .a0 = dst ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      ((CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.word src nWords srcW).asSep ⋆ frame) st'.mach.data.dmem := by
  intro evs; let sw1 := fun j => if j == 3 then st.mach.data.regs.get .s0 else stackW j
  let evP : Nat → List (MmioEvent 32) := fun i =>
    ((List.range i).map fun j => MmioEvent.write (dst +
        BitVec.ofNat 32 (4 * j)) (srcW j) 32).reverse
  let InvM : Nat → Mem 32 → List (MmioEvent 32) → Prop := fun i d l =>
    Bao1xMmioMemLayout d ∧ ((CryptoRegionV2.word spBase 4 sw1).asSep ⋆
      ((CryptoRegionV2.word src nWords srcW).asSep ⋆ frame)) d ∧ l = evP i ++ st.mmioLog
  obtain ⟨k, st', hB, ⟨hLay', hMem', hLog'⟩, hPc', hA0', hSp', hCal'⟩ :=
    bao1xBoot0_memcpy_gen env st ((CryptoRegionV2.word src nWords srcW).asSep ⋆ frame)
      spBase dst src ra nWords stackW srcW InvM hLayout hPc hSp hA0 hA1 hA2 hRa hRaAl hNGe
      hSpAl hSpSram hDstAl hDstNoWrap hSrcAl hSrcNoWrap (chSep hMem)
      (fun _ hL hM => ⟨hL, hM, rfl⟩)
      (fun _ _ _ _ ⟨hL, hM, _⟩ => ⟨hL, _, chSep (Q := (CryptoRegionV2.word src nWords srcW).asSep ⋆
        ((CryptoRegionV2.word spBase 4 sw1).asSep ⋆ frame)) hM⟩)
      (fun _ _ ⟨hL, hM, _⟩ => ⟨hL, _, hM⟩)
      (fun i s hi ⟨hL, hM, hLog⟩ hPcs hT6 hA5 => by
        have h4iLt : 4 * i < 4 * nWords := Nat.mul_lt_mul_of_pos_left hi (by decide)
        have hSumLt : dst.toNat + 4 * i < 2 ^ 32 :=
          Nat.lt_trans (Nat.add_lt_add_left h4iLt _) hDstNoWrap
        have hAlI : isAligned .W32 (dst + BitVec.ofNat 32 (4 * i)) = true :=
          isAligned_w32_of_mod4 (by
            have h4i32 : 4 * i < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSumLt
            rw [bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ h4i32]; exact hSumLt),
                bv32_ofNat_toNat_lt _ h4i32, Nat.add_mod, hDstAl, Nat.mul_mod_right])
        have hSw := chMmioSw (env := env) (addr := dst + BitVec.ofNat 32 (4 * i)) hL hPcs
          chk_mc_br.2.2.2.2.1 (by rw [hT6, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
              BitVec.add_zero])
          hAlI (Or.inl (hDstM0 i hi))
        refine ⟨_, hSw, rfl, rfl, hL, hM, ?_⟩
        dsimp only [mkNextState]; rw [hA5, hLog]; simp [evP, List.range_succ])
  exact ⟨k, st', sw1, hB, hLog', hPc', hA0', hSp', hCal', hLay', ch_sep_assoc.symm ▸ hMem'⟩

theorem bao1xBoot0_memcpy_sram_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop) (spBase dst src ra : BitVec 32) (nWords : Nat)
    (stackW dstW srcW : Nat → BitVec 32) (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_MEMCPY) (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = src)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 (4 * nWords))
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0) (hNGe : 4 ≤ nWords)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 16)
    (hDstAl : dst.toNat % 4 = 0) (hDstSram : InSramSpan dst (4 * nWords))
    (hSrcAl : src.toNat % 4 = 0) (hSrcNoWrap : src.toNat + 4 * nWords < 2 ^ 32)
    (hMem : ((CryptoRegionV2.word spBase 4 stackW).asSep ⋆
        (CryptoRegionV2.word dst nWords dstW).asSep ⋆
      (CryptoRegionV2.word src nWords srcW).asSep ⋆ frame) st.mach.data.dmem) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .a0 = dst ∧ st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      ((CryptoRegionV2.word spBase 4 stackW').asSep ⋆ (CryptoRegionV2.word dst nWords srcW).asSep ⋆
        (CryptoRegionV2.word src nWords srcW).asSep ⋆ frame) st'.mach.data.dmem := by
  have hDstNW : dst.toNat + 4 * nWords < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hDstSram.2 sram_top_lt_pow32_ch
  let sw1 := fun j => if j == 3 then st.mach.data.regs.get .s0 else stackW j
  let curW : Nat → Nat → BitVec 32 := fun i j => if j < i then srcW j else dstW j
  let InvM : Nat → Mem 32 → List (MmioEvent 32) → Prop := fun i d l =>
    Bao1xMmioMemLayout d ∧ ((CryptoRegionV2.word spBase 4 sw1).asSep ⋆
      (CryptoRegionV2.word dst nWords (curW i)).asSep ⋆
      (CryptoRegionV2.word src nWords srcW).asSep ⋆ frame) d ∧ l = st.mmioLog
  obtain ⟨k, st', hB, ⟨hLay', hMem', hLog'⟩, hPc', hA0', hSp', hCal'⟩ :=
    bao1xBoot0_memcpy_gen env st ((CryptoRegionV2.word dst nWords dstW).asSep ⋆
        ((CryptoRegionV2.word src nWords srcW).asSep ⋆ frame)) spBase dst src ra nWords stackW srcW
      InvM hLayout hPc hSp hA0 hA1 hA2 hRa hRaAl hNGe hSpAl hSpSram hDstAl hDstNW hSrcAl hSrcNoWrap
      (by simp only [Std.ExtHashMap.sep_assoc] at hMem ⊢; exact hMem)
      (fun _ hL hM => ⟨hL,
          by rw [wordRegionV2_congr dst nWords (curW 0) dstW (fun _ _ => rfl)]
             simp only [Std.ExtHashMap.sep_assoc] at hM ⊢; exact hM, rfl⟩)
      (fun i _ _ _ ⟨hL, hM, _⟩ => ⟨hL, _, by
        simp only [Std.ExtHashMap.sep_assoc] at hM ⊢
        rw [Std.ExtHashMap.sep_comm_l ((CryptoRegionV2.word dst nWords (curW i)).asSep),
            Std.ExtHashMap.sep_comm_l] at hM; exact hM⟩)
      (fun _ _ ⟨hL, hM, _⟩ => ⟨hL, _, by
        simp only [Std.ExtHashMap.sep_assoc] at hM ⊢; exact hM⟩)
      (fun i s hi ⟨hL, hM, hLog⟩ hPcs hT6 hA5 => by
        let ms : CryptoMemV2 := ⟨.word dst nWords (curW i), .empty, .empty, .empty, .empty, .empty⟩
        let off := BitVec.ofNat 32 (4 * i)
        let rs := mkCryptoRegsV2 s.mach.data.regs [(.t6, .ptr 0 dst off), (.a5, .val (srcW i))]
        have hAgs : rs.agrees ms s.mach.data.regs := mkCryptoRegsV2_agrees ms _ _ fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl; exact ⟨Reg.noConfusion, hT6, rfl⟩
          exact ⟨Reg.noConfusion, hA5, trivial⟩
        have h4iLe : 4 * i + 4 ≤ 4 * nWords := Nat.mul_succ 4 i ▸ Nat.mul_le_mul_left 4 hi
        have h4i32 : 4 * i < 2 ^ 32 :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hi (by decide))
            (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt hDstNW))
        have hOffN : off.toNat = 4 * i := bv32_ofNat_toNat_lt _ h4i32
        have hRunSw : cryptoSymTraceV2 [(0x60013eb6#32, 4, .SW .a5 ⟨.t6, .int64 0⟩)] ⟨0x60013eb6#32,
            rs, ms⟩ =
            some ⟨0x60013eba#32, rs, ms.set 0 (.word dst nWords (curW (i + 1)))⟩ := by
          have h1 := symV2_sw0_word 4 .a5 .t6 0x60013eb6#32 dst (srcW i) 0 nWords (curW i) off rs ms
            rfl rfl rfl (by rw [hOffN, Nat.mul_mod_right]) (by rw [hOffN]; exact h4iLe)
          rw [show (fun j => if j == off.toNat / 4 then srcW i else curW i j) = curW (i + 1) by
            funext j; rw [hOffN, Nat.mul_div_right _ (by decide)]; dsimp only [curW]
            by_cases hj : j = i
            · subst hj; simp only [beq_self_eq_true, Nat.lt_succ_self, ↓reduceIte]
            · have hIff : (j < i + 1) ↔ (j < i) :=
                ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hj, Nat.lt_succ_of_lt⟩
              simp only [beq_eq_false_iff_ne.mpr hj, Bool.false_eq_true, ↓reduceIte, hIff]] at h1
          exact symV2_cons rfl h1 rfl
        obtain ⟨sb, hSw, hLb, ⟨hPcb, hRb, hMb⟩, _, hLayb, _⟩ :=
          cryptoSymTraceV2_sound_layout env _ (cs := ⟨0x60013eb6#32, rs, ms⟩)
            chk_mc_all.2.2.2.2.2.2.2.1
            ⟨hPcs, hAgs, cryptoMemV2_mk1_matches ⟨hDstAl, Nat.le_of_lt hDstNW⟩
              (by simp only [Std.ExtHashMap.sep_assoc] at hM ⊢
                  rw [Std.ExtHashMap.sep_comm_l] at hM; exact hM)⟩
            ⟨hDstSram, trivial, trivial, trivial, trivial, trivial⟩ hL hRunSw
        exact ⟨sb, mmioByteSteps_one_inv hSw, hPcb,
          RegFile.ext fun r => (hRb r).1.trans (hAgs r).1.symm, hLayb,
          by have hU := (cryptoMemV2_mk1_unmatch hMb).2
             simp only [Std.ExtHashMap.sep_assoc] at hU ⊢
             rw [Std.ExtHashMap.sep_comm_l] at hU; exact hU, hLb.trans hLog⟩)
  rw [wordRegionV2_congr dst nWords (curW nWords) srcW (fun _ hj => by simp [curW, hj])] at hMem'
  exact ⟨k, st', sw1, hB, hLog', hPc', hA0', hSp', hCal', hLay', hMem'⟩

/-! ## 3. Headline 1: `combohash_sha256_compress_block` (`0x6001_3ccc`, `30` insns) -/

private noncomputable def tr_s256_pre : List (BitVec 32 × Nat × Operation) :=
  [(0x60013ccc#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x60013cce#32, 2, .SW .ra ⟨.sp, .int64 12⟩),
   (0x60013cd0#32, 2, .SW .s0 ⟨.sp, .int64 8⟩), (0x60013cd2#32, 2, .ADD .s0 .x0 .a0),
   (0x60013cd4#32, 4, .LUI .a0 (.int64 262176)), (0x60013cd8#32, 4, .ADDI .a0 .a0 (.int64 1024)),
   (0x60013cdc#32, 4, .ADDI .a2 .x0 (.int64 64)), (0x60013ce0#32, 4, .AUIPC .ra (.int64 0)),
   (0x60013ce4#32, 4, .JALR .ra .ra (.int64 276))]
private noncomputable def tr_s256_trig : List MmioStepSpec :=
  [.sw 0x60013ce8#32 4 .x0 48 COMBOHASH_SFR_MSG, .sw 0x60013cec#32 4 .x0 52 COMBOHASH_SFR_HOUT,
   .sw 0x60013cf0#32 4 .x0 16 COMBOHASH_SFR_OPT1, .sw 0x60013cf4#32 4 .x0 0 COMBOHASH_SFR_CRFUNC,
   .alu 0x60013cf8#32 4 (.ADDI .a0 .x0 (.int64 176)), .sw 0x60013cfc#32 2 .a0 24 COMBOHASH_SFR_OPT3,
   .alu 0x60013cfe#32 2 (.ADDI .a0 .x0 (.int64 15)), .sw 0x60013d00#32 2 .a0 12 COMBOHASH_SFR_FR,
   .alu 0x60013d02#32 4 (.ADDI .a0 .x0 (.int64 90)), .sw 0x60013d06#32 2 .a0 4 COMBOHASH_SFR_AR]
private noncomputable def tr_s256_cln : List MmioStepSpec :=
  [.alu 0x60013d10#32 4 (.ORI .a0 .a0 (.int64 1)), .sw 0x60013d14#32 2 .a0 12 COMBOHASH_SFR_FR,
   .sw 0x60013d16#32 4 .x0 20 COMBOHASH_SFR_OPT2]
private noncomputable def tr_s256_ep : List (BitVec 32 × Nat × Operation) :=
  [(0x60013d1a#32, 2, .LW .ra ⟨.sp, .int64 12⟩), (0x60013d1c#32, 2, .LW .s0 ⟨.sp, .int64 8⟩),
   (0x60013d1e#32, 2, .ADDI .sp .sp (.int64 16))]

private theorem chk_s256_all :
    boot0CheckTrace tr_s256_pre ∧ boot0CheckTrace tr_s256_ep ∧
    mmioStepCheck .s0 0x60013ce8#32 0x60013d08#32 tr_s256_trig = true ∧
    mmioStepCheck .s0 0x60013d10#32 0x60013d1a#32 tr_s256_cln = true ∧
    boot0FetchDecode 0x60013d08#32 = some (2, ⟨.LW .a0 ⟨.s0, .int64 12⟩⟩) ∧
    boot0FetchDecode 0x60013d0a#32 = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x60013d0c#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 (-4))⟩) ∧
    boot0FetchDecode 0x60013d0e#32 = some (2, ⟨.LW .a0 ⟨.s0, .int64 12⟩⟩) ∧
    boot0FetchDecode 0x60013d20#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

/-- **HEADLINE 1 — `combohash_sha256_compress_block` (`0x6001_3ccc`, `30` insns, `<= std3`):** -/
theorem bao1xBoot0_combohash_sha256_compress_block_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase blkPtr ra : BitVec 32) (stackW : Nat → BitVec 32) (blk : List UInt8)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : CombohashDoneLiveness env)
    (hPc : st.mach.pc = pc64 PC_SHA256_COMPRESS_BLOCK)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = HW_COMBOHASH_BASE) (hA1 : st.mach.data.regs.get .a1 = blkPtr)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 32)
    (hBlkAl : blkPtr.toNat % 4 = 0) (hBlkNoWrap : blkPtr.toNat + 64 < 2 ^ 32)
    (hBlkLen : blk.length = 64)
    (hMem : ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆ Eq (blk.At blkPtr) ⋆ frame)
      st.mach.data.dmem) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32)
      (pfx : List (MmioEvent 32)) (vDone : BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = pfx ++ st.mmioLog ∧
      HasOrderedMmio pfx (combohashSha256BlockWrites blk) ∧
      vDone &&& 1#32 = 1#32 ∧ HasMmioEvent pfx (.read COMBOHASH_SFR_FR vDone 32) ∧
      HasMmioEvent pfx (.write COMBOHASH_SFR_OPT2 0#32 32) ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      ((CryptoRegionV2.word spBase 8 stackW').asSep ⋆ Eq (blk.At blkPtr) ⋆ frame)
        st'.mach.data.dmem := by
  have hC := chk_s256_all
  let blkW : Nat → BitVec 32 := fun j => bytesU32LEAt blk (4 * j)
  rw [(wordRegionV2_bytesU32LEAt blkPtr 16 blk hBlkLen).symm] at hMem ⊢
  rw [wordRegionV2_split_at spBase 4 4 stackW (by decide),
      show BitVec.ofNat 32 (4 * 4) = 16#32 by decide] at hMem
  let rf0 := st.mach.data.regs
  let ownW1 : Nat → BitVec 32 := fun j =>
    if j == 2 then rf0.X8 else if j == 3 then rf0.X1 else stackW (4 + j)
  let m0 : CryptoMemV2 :=
    ⟨.word (spBase + 16#32) 4 (fun i => stackW (4 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let m1 : CryptoMemV2 := ⟨.word (spBase + 16#32) 4 ownW1, .empty, .empty, .empty, .empty, .empty⟩
  have hOwnAl := bv32_al_sram hSpSram (by decide : 16 ≤ 32) hSpAl (by decide)
  have hOwnSr := chSramSub hSpSram (by decide : 16 + 16 ≤ 32)
  have hOwnV : (CryptoRegionV2.word (spBase + 16#32) 4 (fun i => stackW (4 + i))).Valid :=
    ⟨hOwnAl, Nat.le_of_lt (bv32_nw_sram hSpSram (by decide : 16 + 16 ≤ 32))⟩
  let r0 := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 (spBase + 16#32) 16#32)]
  have hAg0 : r0.agrees m0 rf0 := mkCryptoRegsV2_agrees m0 rf0 _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by dsimp only [RVal.eval]; rw [hSp, BitVec.add_assoc]; rfl, rfl⟩
  have hMem0 : ((CryptoRegionV2.word (spBase + 16#32) 4 (fun i => stackW (4 + i))).asSep ⋆
      ((CryptoRegionV2.word spBase 4 stackW).asSep ⋆ ((CryptoRegionV2.word blkPtr 16 blkW).asSep ⋆
          frame)))
      st.mach.data.dmem := by
    dsimp only [blkW]; simp only [Std.ExtHashMap.sep_assoc] at hMem ⊢
    rw [Std.ExtHashMap.sep_comm_l] at hMem; exact hMem
  obtain ⟨s1, hB1, hL1, hP1, hM1, _, hLy1, _, h1A0, h1A1, h1A2, _, _, _, _, _, h1S0, h1Ra, h1Sp,
      h1Cal⟩ :=
    mc_seg_layout env tr_s256_pre hC.1 hPc hAg0 (cryptoMemV2_mk1_matches hOwnV hMem0)
      ⟨hOwnSr, trivial, trivial, trivial, trivial, trivial⟩ hLayout PC_MEMCPY
      (HW_SEG_LKEY_MEM + 0x400#32) rf0.X11 64#32 rf0.X13 rf0.X14 rf0.X16 rf0.X17 rf0.X31
      (0#32 + rf0.X10) 0x60013ce8#32 (spBase + 16#32 + 0#32)
      { rfCalleeRegs rf0 with s0 := 0#32 + rf0.X10 } m1 rfl
  obtain ⟨_, s2, stackWLo', hBMc, hLogMc, hP2, _, hSp2, hCalMc, hLy2, hM2⟩ :=
    bao1xBoot0_memcpy_m2_to_m0_correct env s1
      ((CryptoRegionV2.word (spBase + 16#32) 4 ownW1).asSep ⋆ frame)
      spBase (HW_SEG_LKEY_MEM + 0x400#32) blkPtr 0x60013ce8#32 16 stackW blkW hLy1 hP1
      (h1Sp.trans (BitVec.add_zero _)) h1A0 (h1A1.trans hA1) h1A2 h1Ra (by decide) (by decide) hSpAl
      ⟨hSpSram.1, Nat.le_trans (Nat.add_le_add_left (by decide : 16 ≤ 32) _) hSpSram.2⟩
      (by decide) (by decide) (fun j hj => m0_dma_aperture j 16 hj (by decide)) hBlkAl hBlkNoWrap
      (by have hU := (cryptoMemV2_mk1_unmatch hM1).2
          simp only [Std.ExtHashMap.sep_assoc] at hU ⊢
          let rOwn := (CryptoRegionV2.word (spBase + 16#32) 4 ownW1).asSep
          change (rOwn ⋆ _) _ at hU
          rw [Std.ExtHashMap.sep_comm_l, Std.ExtHashMap.sep_comm_l rOwn] at hU
          exact hU)
  have hS0_2 : s2.mach.data.regs.get .s0 = HW_COMBOHASH_BASE :=
    (hCalMc .s0 (List.mem_cons_self ..)).trans (h1S0.trans (by rw [BitVec.zero_add]; exact hA0))
  obtain ⟨s3, hBTrig, hP3, hD3, hR3, hLog3⟩ :=
    mmioStepList_sound env .s0 tr_s256_trig s2 0x60013ce8#32 0x60013d08#32 hC.2.2.1 hLy2 hP2 hS0_2
  let trigEvs : List (MmioEvent 32) :=
    [.write COMBOHASH_SFR_MSG 0#32 32, .write COMBOHASH_SFR_HOUT 0#32 32,
     .write COMBOHASH_SFR_OPT1 0#32 32, .write COMBOHASH_SFR_CRFUNC 0#32 32,
     .write COMBOHASH_SFR_OPT3 COMBOHASH_OPT3_HASH_SWAP 32,
     .write COMBOHASH_SFR_FR COMBOHASH_FR_CLEAR_ALL 32,
       .write COMBOHASH_SFR_AR COMBOHASH_AR_START 32]
  have hLog3Eq : s3.mmioLog = trigEvs.reverse ++ s2.mmioLog := by
    rw [hLog3]; rfl
  have hReg3 : ∀ r, r ≠ .a0 → s3.mach.data.regs.get r = s2.mach.data.regs.get r := fun r hr => by
    rw [hR3]
    exact mmioStepExec_preserves tr_s256_trig _ _ r (by
      cases r <;> first | exact absurd rfl hr | decide)
  obtain ⟨_, s4, pfxPoll, vDone, hBPoll, hP4, hD4, hR4, hLog4, hVDone, hEvDone⟩ :=
    combohash_poll_live .s0 (by decide) 0x60013d08#32 0x60013d0a#32 0x60013d0c#32 0x60013d0e#32
      hC.2.2.2.2.1 hC.2.2.2.2.2.1 hC.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
      (by decide) hLive s3 (hD3 ▸ hLy2) hP3 ((hReg3 .s0 (by decide)).trans hS0_2)
  have hS0_4 : s4.mach.data.regs.get .s0 = HW_COMBOHASH_BASE :=
    (hR4 .s0 (by decide)).trans ((hReg3 .s0 (by decide)).trans hS0_2)
  obtain ⟨s4b, hS4b, hP4b, hR4b, hD4b, hLog4b⟩ := chMmioLwEx (env := env)
    COMBOHASH_SFR_FR (hD4 ▸ hD3 ▸ hLy2) hP4 hC.2.2.2.2.2.2.2.1
    (by rw [hS0_4]; decide) (by decide) (Or.inl (by decide))
  let rvFr := env.mmioRead s4.tick COMBOHASH_SFR_FR 32
  obtain ⟨s5, hBCln, hP5, hD5, hR5, hLog5⟩ := mmioStepList_sound env .s0 tr_s256_cln s4b
    0x60013d10#32 0x60013d1a#32 hC.2.2.2.1 (hD4b ▸ hD4 ▸ hD3 ▸ hLy2) hP4b
    (by rw [hR4b, regFile_get_set_of_ne _ (by decide), hS0_4])
  let pfxCln : List (MmioEvent 32) :=
    [.write COMBOHASH_SFR_OPT2 0#32 32, .write COMBOHASH_SFR_FR (rvFr ||| 1#32) 32,
     .read COMBOHASH_SFR_FR rvFr 32]
  have hLog5Eq : s5.mmioLog = pfxCln ++ s4.mmioLog := by
    rw [hLog5, hLog4b, hR4b]; rfl
  have hReg5 : ∀ r, r ≠ .a0 → s5.mach.data.regs.get r = s2.mach.data.regs.get r := fun r hr => by
    rw [hR5, mmioStepExec_preserves tr_s256_cln _ _ r (by
      cases r <;> first | exact absurd rfl hr | decide),
      hR4b, regFile_get_set_of_ne _ hr.symm, hR4 r hr, hReg3 r hr]
  have hCal5 : rfCalleeRegs s5.mach.data.regs = { rfCalleeRegs rf0 with s0 := HW_COMBOHASH_BASE } :=
    by
    have hEq2 := rfCalleeRegs_of_forall fun r hr => hReg5 r (by
      simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    rw [hEq2, rfCalleeRegs_of_forall hCalMc, h1Cal, BitVec.zero_add,
        show rf0.X10 = HW_COMBOHASH_BASE from hA0]
  let r5 := mkCryptoRegsV2 s5.mach.data.regs [(.sp, .ptr 0 (spBase + 16#32) 0#32)]
  have hAg5 : r5.agrees m1 s5.mach.data.regs := mkCryptoRegsV2_agrees m1 _ _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by dsimp only [RVal.eval]; rw [hReg5 .sp (by decide), hSp2,
        BitVec.add_zero], rfl⟩
  have hD5Eq : s5.mach.data.dmem = s2.mach.data.dmem := by rw [hD5, hD4b, hD4, hD3]
  obtain ⟨s6, hB6, hL6, hP6, _, _, hLy6, hD6Fn, _, _, _, _, _, _, _, _, _, h6Ra, h6Sp, h6Cal⟩ :=
    mc_seg_layout env tr_s256_ep hC.2.1 (frame := (CryptoRegionV2.word spBase 4 stackWLo').asSep ⋆
      (CryptoRegionV2.word blkPtr 16 blkW).asSep ⋆ frame) hP5 hAg5
      (cryptoMemV2_mk1_matches ⟨hOwnAl, hOwnV.2⟩ (by
        rw [hD5Eq]; simp only [Std.ExtHashMap.sep_assoc] at hM2 ⊢
        rw [Std.ExtHashMap.sep_comm_l ((CryptoRegionV2.word blkPtr 16 blkW).asSep),
            Std.ExtHashMap.sep_comm_l] at hM2; exact hM2))
      ⟨hOwnSr, trivial, trivial, trivial, trivial, trivial⟩ (hD5Eq ▸ hLy2) 0x60013d20#32
      s5.mach.data.regs.X10 s5.mach.data.regs.X11 s5.mach.data.regs.X12 s5.mach.data.regs.X13
      s5.mach.data.regs.X14 s5.mach.data.regs.X16 s5.mach.data.regs.X17 s5.mach.data.regs.X31
      rf0.X8 rf0.X1 (spBase + 16#32 + 16#32) { rfCalleeRegs s5.mach.data.regs with s0 :=
        rf0.X8 } m1 rfl
  obtain ⟨s7, hRet, hL7, hP7, hR7, hD7⟩ :=
    boot0Step_ret env hP6 (h6Ra.trans hRa) hRaAl hC.2.2.2.2.2.2.2.2
  let dmaEvs := (List.range 16).map fun j =>
    MmioEvent.write (HW_SEG_LKEY_MEM + 0x400#32 + BitVec.ofNat 32 (4 * j)) (blkW j) 32
  let pfxAll := pfxCln ++ pfxPoll ++ trigEvs.reverse ++ dmaEvs.reverse
  let stackW' : Nat → BitVec 32 := fun i => if i < 4 then stackWLo' i else ownW1 (i - 4)
  have hOrd256 : HasOrderedMmio pfxAll (combohashSha256BlockWrites blk) := by
    have hJ := hasOrderedMmio_append_pfx (a := pfxCln ++ pfxPoll)
      (hasOrderedMmio_join (hasOrderedMmio_rev_self dmaEvs) (hasOrderedMmio_rev_self trigEvs))
    have hEqP : (pfxCln ++ pfxPoll) ++ (trigEvs.reverse ++ dmaEvs.reverse) = pfxAll := by
      simp only [pfxAll, List.append_assoc]
    have hEqE : dmaEvs ++ trigEvs = combohashSha256BlockWrites blk := rfl
    rw [hEqP, hEqE] at hJ; exact hJ
  refine ⟨_, s7, stackW', pfxAll, vDone,
    ((((hB1.trans hBMc).trans hBTrig).trans hBPoll).trans (((boot0Steps_one hS4b).trans hBCln).trans
      (hB6.trans (boot0Steps_one hRet)))),
    by rw [hL7, hL6, hLog5Eq, hLog4, hLog3Eq, hLogMc, hL1]; simp only [pfxAll,
        List.append_assoc]; rfl,
    hOrd256, hVDone,
    by simp only [pfxAll, HasMmioEvent, List.mem_append]; exact Or.inl (Or.inl (Or.inr hEvDone)),
    by simp only [pfxAll, HasMmioEvent,
        List.mem_append]; exact Or.inl (Or.inl (Or.inl (List.mem_cons_self ..))),
    hP7, by rw [hR7, h6Sp, BitVec.add_assoc]; rfl,
    calleeRegs_to_forall ((congrArg rfCalleeRegs hR7).trans (h6Cal.trans (by rw [hCal5]; rfl))),
    hD7 ▸ hLy6,
    by rw [hD7, hD6Fn (by decide), hD5Eq, wordRegionV2_split_at spBase 4 4 stackW' (by decide),
           show BitVec.ofNat 32 (4 * 4) = 16#32 by decide,
           wordRegionV2_congr spBase 4 stackW' stackWLo' (fun i hi => by simp [stackW', hi]),
           wordRegionV2_congr (spBase + 16#32) 4 (fun i => stackW' (4 + i)) ownW1
             (fun i _ => by simp only [stackW', Nat.not_lt.mpr (Nat.le_add_right 4 i), ↓reduceIte,
               Nat.add_sub_cancel_left])]
       dsimp only [blkW] at hM2; simp only [Std.ExtHashMap.sep_assoc] at hM2 ⊢
       rw [Std.ExtHashMap.sep_comm_l ((CryptoRegionV2.word blkPtr 16 blkW).asSep)] at hM2
       exact hM2⟩

/-! ## 3b. Byte/Word Helpers & Bitvector `bswap32` Math -/

theorem symV2_addi_val (sz : Nat) (rd rs1 : Reg) (imm : Int64) (cpc v : BitVec 32)
    (regs : CryptoRegsV2) (mem : CryptoMemV2) (hR : regs.get rs1 = .val v) :
    cryptoSymOpV2 sz (.ADDI rd rs1 (.int64 imm)) ⟨cpc, regs, mem⟩ =
      some ⟨cpc + BitVec.ofNat 32 sz, regs.set rd (.val (v + imm.toBitVec.setWidth 32)), mem⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2; simp only [hR, CryptoRegsV2.withSet_eq]

theorem byte_eq_word_bytesU32LEAt (base : BitVec 32) (k : Nat) (f : Nat → UInt8) :
    (CryptoRegionV2.byte base (4 * k) f).asSep =
      (CryptoRegionV2.word base k
        (fun j => bytesU32LEAt ((List.range (4 * k)).map f) (4 * j))).asSep := by
  rw [wordRegionV2_bytesU32LEAt base k _ (by simp), ← byteRegionV2_eq_list]
  simp only [List.length_map, List.length_range]
  exact byteRegionV2_congr _ _ _ _ fun i hi => by simp [List.getD_eq_getElem?_getD, hi]

theorem word_zero_eq_byte_zero (base : BitVec 32) (k : Nat) :
    (CryptoRegionV2.word base k (fun _ => 0#32)).asSep =
      (CryptoRegionV2.byte base (4 * k) (fun _ => 0)).asSep := by
  rw [byte_eq_word_bytesU32LEAt]
  have hG : ∀ i, ((List.range (4 * k)).map fun _ => (0 : UInt8)).getD i 0 = 0 := fun i => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases h : i < 4 * k
    · rw [List.getElem?_range h]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt h)]; rfl
  exact wordRegionV2_congr base k _ _ fun j _ => by unfold bytesU32LEAt; rw [hG, hG, hG, hG]; decide

private theorem ch_div256_mod (a q : Nat) (ha : a < 256) :
    (a + 256 * q) % 256 = a ∧ (a + 256 * q) / 256 = q :=
  ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
   by rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]⟩

private theorem ch_nat_lt4_cases {n : Nat} (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  match n with
  | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 _))

theorem u8_le_of_bytesU32LEAt (bs : List UInt8) (off k : Nat) (hk : k < 4) :
    UInt8.ofBitVec (((bytesU32LEAt bs off) >>> (8 * k)).setWidth 8) = bs.getD (off + k) 0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; unfold bytesU32LEAt
  dsimp only
  let b0 := (bs.getD off 0).toNat
  let b1 := (bs.getD (off + 1) 0).toNat
  let b2 := (bs.getD (off + 2) 0).toNat
  let b3 := (bs.getD (off + 3) 0).toNat
  have h0 : b0 < 256 := (bs.getD off 0).toBitVec.isLt
  have h1 : b1 < 256 := (bs.getD (off + 1) 0).toBitVec.isLt
  have h2 : b2 < 256 := (bs.getD (off + 2) 0).toBitVec.isLt
  have h3 : b3 < 256 := (bs.getD (off + 3) 0).toBitVec.isLt
  have hHorner : b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24) =
      b0 + 256 * (b1 + 256 * (b2 + 256 * b3)) := by
    simp only [Nat.shiftLeft_eq]; exact ch_byte4_horner ..
  have hSum : b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24) < 2 ^ 32 := by
    rw [hHorner, ← ch_pow2_32_eq]
    exact ch_nat_mul_add_lt h0 (ch_nat_mul_add_lt h1 (ch_nat_mul_add_lt h2 h3))
  have h28 : (2 : Nat) ^ 8 = 256 := by decide
  have h216 : (2 : Nat) ^ (8 * 2) = 256 * 256 := by
    rw [show 8 * 2 = 8 + 8 from rfl, Nat.pow_add, h28]
  have h224 : (2 : Nat) ^ (8 * 3) = 256 * 256 * 256 := by
    rw [show 8 * 3 = 8 + 8 + 8 from rfl, Nat.pow_add, Nat.pow_add, h28]
  change (((BitVec.ofNat 32 _ >>> (8 * k)).setWidth 8)).toNat = (bs.getD (off + k) 0).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, bv32_ofNat_toNat_lt _ hSum,
      Nat.shiftRight_eq_div_pow, hHorner, h28]
  rcases ch_nat_lt4_cases hk with rfl | rfl | rfl | rfl
  · rw [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one]; exact (ch_div256_mod _ _ h0).1
  · rw [Nat.mul_one, h28, (ch_div256_mod _ _ h0).2]; exact (ch_div256_mod _ _ h1).1
  · rw [h216, ← Nat.div_div_eq_div_mul, (ch_div256_mod _ _ h0).2, (ch_div256_mod _ _ h1).2]
    exact (ch_div256_mod _ _ h2).1
  · rw [h224, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, (ch_div256_mod _ _ h0).2,
        (ch_div256_mod _ _ h1).2, (ch_div256_mod _ _ h2).2, Nat.mod_eq_of_lt h3]

@[expose] noncomputable def bswap32 (x : BitVec 32) : BitVec 32 :=
  ((x &&& 0xff#32) <<< 24) ||| ((x &&& 0xff00#32) <<< 8) ||| ((x >>> 8) &&& 0xff00#32) |||
    (x >>> 24)

theorem bv32_getLsbD_ge (x : BitVec 32) {j : Nat} (hj : 32 ≤ j) : x.getLsbD j = false := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt
    (Nat.pow_le_pow_right (by decide) hj))]; rfl

private theorem getLsbD_0xff00 (j : Nat) :
    (0xff00#32 : BitVec 32).getLsbD j = decide (8 ≤ j ∧ j < 16) := by
  by_cases hj : j < 32
  · exact (by decide : ∀ k : Fin 32, (0xff00#32 : BitVec 32).getLsbD k.val = decide (8 ≤ k.val ∧
        k.val < 16)) ⟨j, hj⟩
  · have hGe : 32 ≤ j := Nat.le_of_not_lt hj
    rw [bv32_getLsbD_ge _ hGe, decide_eq_false (fun h => Nat.not_lt.mpr
      (Nat.le_trans (by decide : 16 ≤ 32) hGe) h.2)]

private theorem getLsbD_0xff (j : Nat) : (0xff#32 : BitVec 32).getLsbD j = decide (j < 8) := by
  by_cases hj : j < 32
  · exact (by decide : ∀ k : Fin 32, (0xff#32 : BitVec 32).getLsbD k.val = decide (k.val < 8)) ⟨j,
        hj⟩
  · have hGe : 32 ≤ j := Nat.le_of_not_lt hj
    rw [bv32_getLsbD_ge _ hGe, decide_eq_false (Nat.not_lt.mpr (Nat.le_trans (by decide) hGe))]

private theorem ch_add8_sub10 {i : Nat} (h : 8 ≤ i) : 8 + i - 10 = i - 2 := by
  have h2 : 2 ≤ i := Nat.le_trans (by decide) h
  rw [Nat.add_comm 8 i, ← Nat.sub_add_cancel h2, Nat.add_assoc, show 2 + 8 = 10 from rfl,
      Nat.add_sub_cancel, Nat.add_sub_cancel]

theorem bswap32_shift10_eq (hi lo : BitVec 32) :
    let m : BitVec 32 := 0xff00#32; let x := (hi <<< 10) ||| (lo >>> 22)
    (((lo >>> 22) <<< 24) ||| (((hi <<< 2) &&& m) ||| ((hi <<< 10) >>> 24))) ||| ((x &&& m) <<< 8) =
      bswap32 x := by
  intro m x; apply BitVec.eq_of_getLsbD_eq; intro i hi32; dsimp only [bswap32, x, m]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi32, decide_true, Bool.true_and, getLsbD_0xff00, getLsbD_0xff]
  have hLo24 : lo.getLsbD (22 + (24 + i)) = false :=
    bv32_getLsbD_ge lo (Nat.le_trans (by decide : 32 ≤ 22 + 24) (Nat.add_assoc 22 24 i ▸
      Nat.le_add_right _ _))
  by_cases h8 : i < 8
  · have h24sub : 24 + i - 10 = 14 + i := by
      rw [show (24 : Nat) = 14 + 10 from rfl, Nat.add_right_comm, Nat.add_sub_cancel]
    simp [h8, Nat.lt_trans h8 (by decide : 8 < 24), Nat.not_le.mpr h8,
      Nat.add_lt_add_left h8 24,
      Nat.not_lt.mpr (Nat.le_trans (by decide : 10 ≤ 24) (Nat.le_add_right 24 i)),
      h24sub, hLo24]
  · have hGe8 : 8 ≤ i := Nat.le_of_not_lt h8
    by_cases h16 : i < 16
    · have hLo8 : lo.getLsbD (22 + (8 + i)) = false := bv32_getLsbD_ge lo
        (Nat.le_trans (by decide : 32 ≤ 22 + (8 + 8))
          (Nat.add_le_add_left (Nat.add_le_add_left hGe8 8) 22))
      simp [h8, h16, Nat.lt_trans h16 (by decide : 16 < 24), hGe8,
        Nat.not_lt.mpr (Nat.le_trans (by decide : 2 ≤ 8) hGe8),
        Nat.lt_trans (Nat.add_lt_add_left h16 8) (by decide : 8 + 16 < 32),
        Nat.not_lt.mpr (Nat.le_trans (by decide : 10 ≤ 8 + 8) (Nat.add_le_add_left hGe8 8)),
        ch_add8_sub10 hGe8, hLo8, hLo24,
        Nat.not_lt.mpr (Nat.le_trans (by decide : 32 ≤ 24 + 8) (Nat.add_le_add_left hGe8 24)),
        Nat.not_le.mpr (Nat.sub_lt_left_of_lt_add hGe8 (show i < 8 + 8 from h16))]
    · have hGe16 : 16 ≤ i := Nat.le_of_not_lt h16
      have hN24 : ¬ (24 + i < 32) :=
        Nat.not_lt.mpr (Nat.le_trans (by decide : 32 ≤ 24 + 16) (Nat.add_le_add_left hGe16 24))
      by_cases h24 : i < 24
      · simp [h8, h16, h24, hGe8, hN24, Nat.le_sub_of_add_le' (show 8 + 8 ≤ i from hGe16),
          Nat.sub_lt_left_of_lt_add hGe8 (show i < 8 + 16 from h24),
          Nat.lt_of_le_of_lt (Nat.sub_le i 8) hi32, hLo24]
      · have hGe24 : 24 ≤ i := Nat.le_of_not_lt h24
        have hSub8 : i - 24 < 8 := Nat.sub_lt_left_of_lt_add hGe24 hi32
        simp [h8, h16, h24, hN24,
          Nat.not_lt.mpr (Nat.le_sub_of_add_le (show 16 + 8 ≤ i from hGe24)),
          hSub8, Nat.lt_trans hSub8 (by decide : 8 < 10), Nat.lt_trans hSub8 (by decide : 8 < 32),
          hLo24]

theorem bswap32_shift10_low_eq (b0 pos : BitVec 32) (hPos : pos.toNat < 128) :
    let m : BitVec 32 := 0xff00#32; let x := (b0 <<< 10) ||| (pos <<< 3)
    (((pos <<< 27) ||| (((b0 <<< 2) &&& m) ||| ((b0 <<< 10) >>> 24))) ||| ((x &&& m) <<< 8)) =
      bswap32 x := by
  intro m x; apply BitVec.eq_of_getLsbD_eq; intro i hi32
  have hPosHi : ∀ j ≥ 7, pos.getLsbD j = false := fun j hj => by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le
      (show pos.toNat < 2 ^ 7 from hPos) (Nat.pow_le_pow_right (by decide) hj))]; rfl
  dsimp only [bswap32, x, m]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi32, decide_true, Bool.true_and, getLsbD_0xff00, getLsbD_0xff]
  by_cases h8 : i < 8
  · simp [h8, Nat.lt_trans h8 (by decide : 8 < 24), Nat.lt_trans h8 (by decide : 8 < 27),
      Nat.not_le.mpr h8, Nat.add_lt_add_left h8 24,
      Nat.not_lt.mpr (Nat.le_trans (by decide : 10 ≤ 24) (Nat.le_add_right 24 i)),
      Nat.not_lt.mpr (Nat.le_trans (by decide : 3 ≤ 24) (Nat.le_add_right 24 i)),
      hPosHi (24 + i - 3)
        (Nat.le_sub_of_add_le' (Nat.le_trans (by decide : 7 + 3 ≤ 24) (Nat.le_add_right 24 i)))]
  · have hGe8 : 8 ≤ i := Nat.le_of_not_lt h8
    by_cases h16 : i < 16
    · simp [h8, h16, Nat.lt_trans h16 (by decide : 16 < 24),
        Nat.lt_trans h16 (by decide : 16 < 27), hGe8,
        Nat.not_lt.mpr (Nat.le_trans (by decide : 2 ≤ 8) hGe8),
        Nat.not_lt.mpr (Nat.le_trans (by decide : 32 ≤ 24 + 8) (Nat.add_le_add_left hGe8 24)),
        Nat.lt_trans (Nat.add_lt_add_left h16 8) (by decide : 8 + 16 < 32),
        Nat.not_lt.mpr (Nat.le_trans (by decide : 10 ≤ 8 + 8) (Nat.add_le_add_left hGe8 8)),
        Nat.not_lt.mpr (Nat.le_trans (by decide : 3 ≤ 8) (Nat.le_add_right 8 i)),
        ch_add8_sub10 hGe8,
        Nat.not_le.mpr (Nat.sub_lt_left_of_lt_add hGe8 (show i < 8 + 8 from h16)),
        hPosHi (8 + i - 3) (Nat.le_sub_of_add_le'
          (Nat.le_trans (by decide : 7 + 3 ≤ 8 + 8) (Nat.add_le_add_left hGe8 8)))]
    · have hGe16 : 16 ≤ i := Nat.le_of_not_lt h16
      have hN24 : ¬ (24 + i < 32) :=
        Nat.not_lt.mpr (Nat.le_trans (by decide : 32 ≤ 24 + 16) (Nat.add_le_add_left hGe16 24))
      by_cases h24 : i < 24
      · simp [h8, h16, h24, Nat.lt_trans h24 (by decide : 24 < 27), hN24,
          Nat.le_sub_of_add_le' (show 8 + 8 ≤ i from hGe16),
          Nat.sub_lt_left_of_lt_add hGe8 (show i < 8 + 16 from h24),
          Nat.lt_of_le_of_lt (Nat.sub_le i 8) hi32]
      · have hGe24 : 24 ≤ i := Nat.le_of_not_lt h24
        have hSub8 : i - 24 < 8 := Nat.sub_lt_left_of_lt_add hGe24 hi32
        by_cases h27 : i < 27
        · simp [h8, h16, h24, h27, hN24,
            Nat.not_lt.mpr (Nat.le_sub_of_add_le (show 16 + 8 ≤ i from hGe24)),
            hSub8, Nat.lt_trans hSub8 (by decide : 8 < 10),
            Nat.sub_lt_left_of_lt_add hGe24 (show i < 24 + 3 from h27),
            Nat.lt_trans hSub8 (by decide : 8 < 32)]
        · have hGe27 : 27 ≤ i := Nat.le_of_not_lt h27
          simp [h8, h16, h24, h27, hN24,
            Nat.not_lt.mpr (Nat.le_sub_of_add_le (show 16 + 8 ≤ i from hGe24)),
            hSub8, Nat.lt_trans hSub8 (by decide : 8 < 10),
            Nat.not_lt.mpr (Nat.le_sub_of_add_le (show 3 + 24 ≤ i from hGe27)),
            Nat.lt_trans hSub8 (by decide : 8 < 32), Nat.sub_sub]

private theorem nat_div_pow_mod2_split (a b c d i : Nat) (ha : a < 256) (hb : b < 256)
    (hc : c < 256) :
    ((a + b * 2 ^ 8 + c * 2 ^ 16 + d * 2 ^ 24) / 2 ^ i) % 2 =
      if i < 8 then (a / 2 ^ i) % 2 else if i < 16 then (b / 2 ^ (i - 8)) % 2
      else if i < 24 then (c / 2 ^ (i - 16)) % 2 else (d / 2 ^ (i - 24)) % 2 := by
  have hLo : ∀ x y k, x < 2 ^ 8 → k < 8 → ((x + y * 2 ^ 8) / 2 ^ k) % 2 = (x / 2 ^ k) % 2 :=
    fun x y k _ hk => by
    have hP : 2 ^ 8 = 2 ^ k * 2 ^ (8 - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk)]
    have hSub : 8 - k = (7 - k) + 1 := by
      rw [show (8 : Nat) = 7 + 1 from rfl, Nat.sub_add_comm (Nat.le_of_lt_succ hk)]
    rw [hP, ← Nat.mul_assoc, Nat.mul_comm y (2 ^ k), Nat.mul_assoc, Nat.add_comm x,
        Nat.mul_add_div (Nat.two_pow_pos k), hSub, Nat.pow_succ, ← Nat.mul_assoc,
        Nat.mul_comm _ 2, Nat.mul_add_mod]
  have hDr : ∀ x y, x < 2 ^ 8 → (x + y * 2 ^ 8) / 2 ^ 8 = y := fun x y hx => by
    rw [Nat.add_comm, Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2 ^ 8), Nat.div_eq_of_lt hx,
        Nat.add_zero]
  have hP16 : (2 : Nat) ^ 16 = 2 ^ 8 * 2 ^ 8 := by rw [← Nat.pow_add]
  have hP24 : (2 : Nat) ^ 24 = 2 ^ 16 * 2 ^ 8 := by rw [← Nat.pow_add]
  have hF1 : a + b * 2 ^ 8 + c * 2 ^ 16 + d * 2 ^ 24 =
      a + (b + c * 2 ^ 8 + d * 2 ^ 16) * 2 ^ 8 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, ← hP16, ← hP24,
        Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  have hF2 : b + c * 2 ^ 8 + d * 2 ^ 16 = b + (c + d * 2 ^ 8) * 2 ^ 8 := by
    rw [Nat.add_mul, Nat.mul_assoc, ← hP16, Nat.add_assoc]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte]; rw [hF1]; exact hLo a _ i ha h8
  · have hGe8 : 8 ≤ i := Nat.le_of_not_lt h8
    rw [show 2 ^ i = 2 ^ 8 * 2 ^ (i - 8) by rw [← Nat.pow_add, Nat.add_sub_of_le hGe8],
        ← Nat.div_div_eq_div_mul, hF1, hDr a _ ha]
    by_cases h16 : i < 16
    · simp only [h8, h16, ↓reduceIte]; rw [hF2]
      exact hLo b _ (i - 8) hb (Nat.sub_lt_left_of_lt_add hGe8 h16)
    · have hGe16 : 16 ≤ i := Nat.le_of_not_lt h16
      have hSub16 : 8 + (i - 16) = i - 8 := by
        rw [← Nat.add_sub_assoc hGe16, show (16 : Nat) = 8 + 8 from rfl, ← Nat.sub_sub,
            Nat.add_sub_cancel_left]
      rw [show 2 ^ (i - 8) = 2 ^ 8 * 2 ^ (i - 16) by rw [← Nat.pow_add, hSub16],
          ← Nat.div_div_eq_div_mul, hF2, hDr b _ hb]
      by_cases h24 : i < 24
      · simp only [h8, h16, h24, ↓reduceIte]
        exact hLo c d (i - 16) hc (Nat.sub_lt_left_of_lt_add hGe16 h24)
      · have hGe24 : 24 ≤ i := Nat.le_of_not_lt h24
        have hSub24 : 8 + (i - 24) = i - 16 := by
          rw [← Nat.add_sub_assoc hGe24, show (24 : Nat) = 8 + 16 from rfl, ← Nat.sub_sub,
              Nat.add_sub_cancel_left]
        simp only [h8, h16, h24, ↓reduceIte]
        rw [show 2 ^ (i - 16) = 2 ^ 8 * 2 ^ (i - 24) by rw [← Nat.pow_add, hSub24],
            ← Nat.div_div_eq_div_mul, hDr c d hc]

theorem bytesU32LEAt_of_u32 (w : BitVec 32) :
    bytesU32LEAt [UInt8.ofBitVec (w.setWidth 8), UInt8.ofBitVec ((w >>> 8).setWidth 8),
      UInt8.ofBitVec ((w >>> 16).setWidth 8), UInt8.ofBitVec ((w >>> 24).setWidth 8)] 0 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hU : ∀ s k,
    k < 8 → decide ((((w >>> (8 * s)).setWidth 8).toNat / 2 ^ k) % 2 = 1) = w.getLsbD (8 * s + k) :=
      fun s k hk => by
    have h1 : ((w >>> (8 * s)).setWidth 8).getLsbD k = w.getLsbD (8 * s + k) := by
      simp [BitVec.getLsbD_ushiftRight, hk]
    rw [← h1, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  unfold bytesU32LEAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq, Nat.shiftLeft_eq]
  rw [nat_div_pow_mod2_split (UInt8.ofBitVec (w.setWidth 8)).toNat
    (UInt8.ofBitVec ((w >>> 8).setWidth 8)).toNat (UInt8.ofBitVec ((w >>> 16).setWidth 8)).toNat
    (UInt8.ofBitVec ((w >>> 24).setWidth 8)).toNat i
    (UInt8.ofBitVec _).toBitVec.isLt (UInt8.ofBitVec _).toBitVec.isLt
      (UInt8.ofBitVec _).toBitVec.isLt]
  have hB0 : (UInt8.ofBitVec (w.setWidth 8)).toNat = ((w >>> (8 * 0)).setWidth 8).toNat := by simp
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte, hB0]; simpa using hU 0 i h8
  · have hGe8 : 8 ≤ i := Nat.le_of_not_lt h8
    by_cases h16 : i < 16
    · simp only [h8, h16, ↓reduceIte]; have h := hU 1 (i - 8) (Nat.sub_lt_left_of_lt_add hGe8 h16)
      rw [Nat.mul_one, Nat.add_sub_of_le hGe8] at h; exact h
    · have hGe16 : 16 ≤ i := Nat.le_of_not_lt h16
      by_cases h24 : i < 24
      · simp only [h8, h16, h24, ↓reduceIte]
        have h := hU 2 (i - 16) (Nat.sub_lt_left_of_lt_add hGe16 h24)
        rw [Nat.add_sub_of_le hGe16] at h; exact h
      · have hGe24 : 24 ≤ i := Nat.le_of_not_lt h24
        simp only [h8, h16, h24, ↓reduceIte]
        have h := hU 3 (i - 24) (Nat.sub_lt_left_of_lt_add hGe24 hi)
        rw [Nat.add_sub_of_le hGe24] at h; exact h

theorem int_toBytes4_eq_u32 (v : BitVec 32) :
    Int.toBytes 4 v.toInt = [UInt8.ofBitVec (v.setWidth 8), UInt8.ofBitVec ((v >>> 8).setWidth 8),
      UInt8.ofBitVec ((v >>> 16).setWidth 8), UInt8.ofBitVec ((v >>> 24).setWidth 8)] := by
  conv => lhs; rw [← bytesU32LEAt_of_u32 v]
  rw [int_toBytes4_bytesU32LEAt]; rfl

theorem int_toBytes4_bswap32 (x : BitVec 32) :
    Int.toBytes 4 (bswap32 x).toInt =
      [UInt8.ofBitVec ((x >>> 24).setWidth 8), UInt8.ofBitVec ((x >>> 16).setWidth 8),
       UInt8.ofBitVec ((x >>> 8).setWidth 8), UInt8.ofBitVec (x.setWidth 8)] := by
  rw [int_toBytes4_eq_u32]
  have hS : ∀ k < 4,
    ((bswap32 x >>> (8 * k)).setWidth 8 : BitVec 8) = ((x >>> (8 * (3 - k))).setWidth 8) :=
      fun k hk => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    unfold bswap32; simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, getLsbD_0xff00, getLsbD_0xff]
    rcases ch_nat_lt4_cases hk with rfl | rfl | rfl | rfl
    · simp [hi, Nat.lt_trans hi (by decide : 8 < 24), Nat.not_le.mpr hi, Nat.add_lt_add_left hi 24]
    · simp [Nat.lt_trans (Nat.add_lt_add_left hi 8) (by decide : 16 < 24), Nat.le_add_right 8 i,
        Nat.add_lt_add_left hi 8, Nat.not_le.mpr hi,
        show 8 + (8 + i) = 16 + i by rw [← Nat.add_assoc],
        bv32_getLsbD_ge x (Nat.le_trans (by decide : 32 ≤ 24 + 8) (Nat.add_assoc 24 8 i ▸
          Nat.le_add_right _ _))]
    · simp [Nat.add_lt_add_left hi 16,
        Nat.lt_trans (Nat.add_lt_add_left hi 16) (by decide : 24 < 32),
        Nat.le_trans (by decide : 8 ≤ 16) (Nat.le_add_right 16 i), Nat.le_add_right 8 i,
        Nat.add_lt_add_left hi 8, Nat.not_lt.mpr (Nat.le_add_right 16 i),
        show 16 + i - 8 = 8 + i by rw [show (16 : Nat) = 8 + 8 from rfl, Nat.add_right_comm,
          Nat.add_sub_cancel],
        bv32_getLsbD_ge x (Nat.le_trans (by decide : 32 ≤ 24 + 16) (Nat.add_assoc 24 16 i ▸
          Nat.le_add_right _ _))]
    · simp [Nat.add_lt_add_left hi 24, Nat.not_lt.mpr (Nat.le_add_right 24 i),
        Nat.not_lt.mpr (Nat.le_sub_of_add_le (show 16 + 8 ≤ 24 + i from Nat.le_add_right 24 i)),
        Nat.not_lt.mpr (Nat.le_trans (by decide : 16 ≤ 24) (Nat.le_add_right 24 i)),
        Nat.add_sub_cancel_left, hi,
        bv32_getLsbD_ge x (Nat.le_trans (by decide : 32 ≤ 24 + 24) (Nat.add_assoc 24 24 i ▸
          Nat.le_add_right _ _))]
  have h0 : (bswap32 x).setWidth 8 = (x >>> 24).setWidth 8 := by simpa using hS 0 (by decide)
  have h1 : (bswap32 x >>> 8).setWidth 8 = (x >>> 16).setWidth 8 := hS 1 (by decide)
  have h2 : (bswap32 x >>> 16).setWidth 8 = (x >>> 8).setWidth 8 := hS 2 (by decide)
  have h3 : (bswap32 x >>> 24).setWidth 8 = x.setWidth 8 := by simpa using hS 3 (by decide)
  rw [h0, h1, h2, h3]

theorem nat_mod_mul_div (m a b : Nat) (ha : 0 < a) (hb : 0 < b) : (m % (a * b)) / a = (m / a) % b :=
  by
  have h1 : m = a * ((m / (a * b)) * b) + m % (a * b) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (a * (m / (a * b))) b, ← Nat.mul_assoc, Nat.mul_comm b a]
    exact (Nat.div_add_mod m (a * b)).symm
  have h2 : m / a = (m / (a * b)) * b + (m % (a * b)) / a := by
    conv => lhs; rw [h1, Nat.mul_add_div ha]
  rw [h2, Nat.mul_comm (m / (a * b)) b, Nat.mul_add_mod,
      Nat.mod_eq_of_lt
        (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt m (Nat.mul_pos hb ha)))]


end -- public section
end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
