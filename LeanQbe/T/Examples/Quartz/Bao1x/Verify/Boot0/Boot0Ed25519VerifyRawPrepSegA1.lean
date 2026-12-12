/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMemcpy

/-!
# `VerifyingKey::verify_raw` Segment A1: Prologue, COMBOHASH Init, Domain/R/pk Buffering
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepSegA1`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proof of `VerifyingKey::verify_raw` Segment A1
(`0x6001_2cfe..0x6001_2e06`, insns `0..84`) directly over `Boot0Steps` on `bao1x-boot0.img`:
1. `Sha512CompressBlocksContract`: exact 1:1 contract matching
   `Boot0Ed25519CombohashDrivers.bao1xBoot0_combohash_sha512_compress_blocks_correct`.
2. Pure streaming SHA-512 MMIO write specs (`vrSha512Challenge`, `vrSha512UpdWrites`,
   `vrSha512FinWrites`, `vrSha512StreamWrites`) and structured 168-byte hasher predicate
   `vrSha512StateSep`.
3. `vr_seg_a1_init` (`0x6001_2cfe..0x6001_2e06`, 85 insns + `memset(129)` + 5/6× `memcpy`): saves
   `ra, s0..s11` to `spF + 4140..4192`, emits M0 reset write `OPT2 := 4`, buffers
   `(dom ++ [1, 0])? ++ R ++ pk`, clones the 168-byte `Sha512` struct to `spF + 8..176`, and
   copies `vk → spF + 176..368` and `sig → spF + 368..432`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

/-! ## 1. `Sha512CompressBlocksContract`, Streaming MMIO Spec, & Shared Helpers -/

/-- Exact 1:1 contract matching `bao1xBoot0_combohash_sha512_compress_blocks_correct`. -/
structure Sha512CompressBlocksContract (env : MmioEnv 32) where
  run : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase srcPtr ra : BitVec 32) (nBlocks : Nat)
      (stackW : Nat → BitVec 32) (srcBytes : List UInt8),
    Bao1xMmioMemLayout st.mach.data.dmem → vrCombohashDoneLiveness env →
    st.mach.pc = pc64 PC_COMBOHASH_SHA512_COMPRESS_BLOCKS →
    st.mach.data.regs.get .sp = spBase + 64#32 →
    st.mach.data.regs.get .a0 = HW_COMBOHASH_BASE →
    st.mach.data.regs.get .a1 = srcPtr →
    st.mach.data.regs.get .a2 = BitVec.ofNat 32 nBlocks →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 → 0 < nBlocks →
    spBase.toNat % 4 = 0 → InSramSpan spBase 64 →
    srcPtr.toNat % 4 = 0 → srcPtr.toNat + 128 * nBlocks < 2 ^ 32 →
    srcBytes.length = 128 * nBlocks →
    ((CryptoRegionV2.word spBase 16 stackW).asSep ⋆ Eq (srcBytes.At srcPtr) ⋆ frame)
      st.mach.data.dmem →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (pfx : List (MmioEvent 32)),
      Boot0Steps env k st st' ∧ st'.mmioLog = pfx ++ st.mmioLog ∧
      HasOrderedMmio pfx (vrCombohashPrefixWrites srcBytes) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfx → a = 0x4002_b00c#32) ∧
      MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ∉ pfx ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 64#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      ((CryptoRegionV2.word spBase 16 stackW').asSep ⋆ Eq (srcBytes.At srcPtr) ⋆ frame)
        st'.mach.data.dmem

/-- Challenge prefix buffered before `msg` (`dom ++ [1, 0] ++ R ++ pk` or `R ++ pk`). -/
@[expose] def vrSha512Prefix (prehashed : Bool) (R pk : List UInt8) : List UInt8 :=
  (if prehashed then ed25519phDomStr ++ [1, 0] else []) ++ R ++ pk

/-- Full SHA-512 challenge byte stream hashed by `VerifyingKey::verify_raw`. -/
@[expose] def vrSha512Challenge (prehashed : Bool) (R pk msg : List UInt8) : List UInt8 :=
  vrSha512Prefix prehashed R pk ++ msg

/-- Ordered M0 `COMBOHASH` writes emitted by `verify_raw`'s streaming `update(msg)` phase. -/
@[expose] def vrSha512UpdWrites (prehashed : Bool) (R pk msg : List UInt8) : List (MmioEvent 32) :=
  let challenge := vrSha512Challenge prehashed R pk msg
  let space := if prehashed then 30 else 64
  if msg.length < space then []
  else
    let remBlocks := (msg.length - space) / 128
    vrCombohashPrefixWrites (challenge.take 128) ++
      if remBlocks = 0 then []
      else vrCombohashPrefixWrites ((challenge.drop 128).take (128 * remBlocks))

/-- Ordered M0 `COMBOHASH` writes emitted by `verify_raw`'s `finalize` phase. -/
@[expose] def vrSha512FinWrites (prehashed : Bool) (R pk msg : List UInt8) : List (MmioEvent 32) :=
  let challenge := vrSha512Challenge prehashed R pk msg
  let padTail := (sha512Pad challenge).drop (128 * (challenge.length / 128))
  if challenge.length % 128 < 112 then vrCombohashPrefixWrites padTail
  else vrCombohashPrefixWrites (padTail.take 128) ++ vrCombohashPrefixWrites (padTail.drop 128)

/-- Complete ordered M0 `COMBOHASH` write sequence emitted by `verify_raw` Segment A. -/
@[expose] def vrSha512StreamWrites (prehashed : Bool) (R pk msg : List UInt8) :
    List (MmioEvent 32) :=
  [MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32] ++
    vrSha512UpdWrites prehashed R pk msg ++ vrSha512FinWrites prehashed R pk msg

/-- 8-word header of the `Sha512` struct for `blocks < 2^32`. -/
@[expose] def vrSha512HdrW (blocks : Nat) (pad7 : BitVec 32) : Nat → BitVec 32
  | 0 => 0x4002_0600#32
  | 1 => 16#32
  | 2 => BitVec.ofNat 32 blocks
  | 3 => 0#32
  | 4 => 0#32
  | 5 => 0#32
  | 6 => HW_COMBOHASH_BASE
  | _ => pad7

/-- Byte-level representation of the 168-byte `Sha512` struct (`hdr 32B + buf 128B + pos + 7B`). -/
@[expose] def vrSha512Bytes (blocks : Nat) (pad7 : BitVec 32) (buf : Nat → UInt8)
    (pos : Nat) (tail7 : Nat → UInt8) (i : Nat) : UInt8 :=
  if i < 32 then wordBytes (vrSha512HdrW blocks pad7) i
  else if i < 160 then buf (i - 32)
  else if i = 160 then UInt8.ofNat pos
  else tail7 (i - 161)

/-- Structured separation predicate for the 168-byte `Sha512` struct. -/
@[expose] def vrSha512StateSep (base : BitVec 32) (blocks : Nat) (pad7 : BitVec 32)
    (buf : Nat → UInt8) (pos : Nat) (tail7 : Nat → UInt8) : Mem 32 → Prop :=
  (CryptoRegionV2.word base 8 (vrSha512HdrW blocks pad7)).asSep ⋆
  (CryptoRegionV2.byte (base + 32#32) 128 buf).asSep ⋆
  (CryptoRegionV2.byte (base + 160#32) 1 (fun _ => UInt8.ofNat pos)).asSep ⋆
  (CryptoRegionV2.byte (base + 161#32) 7 tail7).asSep

theorem vrSha512StateSep_eq_byte168 (base : BitVec 32) (blocks : Nat) (pad7 : BitVec 32)
    (buf : Nat → UInt8) (pos : Nat) (tail7 : Nat → UInt8) :
    vrSha512StateSep base blocks pad7 buf pos tail7 =
      (CryptoRegionV2.byte base 168 (vrSha512Bytes blocks pad7 buf pos tail7)).asSep := by
  let f := vrSha512Bytes blocks pad7 buf pos tail7
  have h1 := byteRegionV2_split_at base 32 136 f (by decide)
  have h2 := byteRegionV2_split_at (base + 32#32) 128 8 (fun i => f (32 + i)) (by decide)
  have h3 := byteRegionV2_split_at (base + 160#32) 1 7 (fun i => f (160 + i)) (by decide)
  rw [BitVec.add_assoc, show (32#32 : BitVec 32) + 128#32 = 160#32 from rfl] at h2
  rw [BitVec.add_assoc, show (160#32 : BitVec 32) + 1#32 = 161#32 from rfl] at h3
  have hc0 : (CryptoRegionV2.byte base 32 f).asSep =
      (CryptoRegionV2.word base 8 (vrSha512HdrW blocks pad7)).asSep := by
    rw [wordRegionV2_eq_byteRegionV2 base 8 _]
    exact byteRegionV2_congr base 32 f _ (fun i hi => by dsimp only [f, vrSha512Bytes]; simp [hi])
  have hc1 : (CryptoRegionV2.byte (base + 32#32) 128 (fun i => f (32 + i))).asSep =
      (CryptoRegionV2.byte (base + 32#32) 128 buf).asSep :=
    byteRegionV2_congr _ 128 _ buf (fun i hi => by
      dsimp only [f, vrSha512Bytes]
      simp [show ¬(32 + i < 32) by omega, show 32 + i < 160 by omega])
  have hc2 : (CryptoRegionV2.byte (base + 160#32) 1 (fun i => f (160 + i))).asSep =
      (CryptoRegionV2.byte (base + 160#32) 1 (fun _ => UInt8.ofNat pos)).asSep :=
    byteRegionV2_congr _ 1 _ _ (fun i hi => by
      have h0 : i = 0 := by omega
      subst h0; dsimp only [f, vrSha512Bytes]; rfl)
  have hc3 : (CryptoRegionV2.byte (base + 161#32) 7 (fun i => f (160 + (1 + i)))).asSep =
      (CryptoRegionV2.byte (base + 161#32) 7 tail7).asSep :=
    byteRegionV2_congr _ 7 _ tail7 (fun i _ => by
      dsimp only [f, vrSha512Bytes]
      simp only [show ¬(160 + (1 + i) < 32) by omega, show ¬(160 + (1 + i) < 160) by omega,
        show 160 + (1 + i) ≠ 160 by omega, ↓reduceIte]
      exact congrArg tail7 (by omega))
  have hcS : (CryptoRegionV2.byte (base + 160#32) 8 (fun i => f (32 + (128 + i)))).asSep =
      (CryptoRegionV2.byte (base + 160#32) 8 (fun i => f (160 + i))).asSep :=
    byteRegionV2_congr _ 8 _ _ (fun _ _ => congrArg f (by omega))
  change vrSha512StateSep base blocks pad7 buf pos tail7 = (CryptoRegionV2.byte base 168 f).asSep
  rw [show (168 : Nat) = 32 + 136 from rfl, h1, show BitVec.ofNat 32 32 = 32#32 from rfl,
      show (136 : Nat) = 128 + 8 from rfl, h2, hcS, show (8 : Nat) = 1 + 7 from rfl, h3,
      hc0, hc1, hc2, hc3]
  unfold vrSha512StateSep; ac_rfl

theorem byteRegionV2_eq_at_list (base : BitVec 32) (n : Nat) (b : Nat → UInt8) :
    (CryptoRegionV2.byte base n b).asSep = Eq (((List.range n).map b).At base) := rfl

theorem list_eq_range_map_getD (l : List UInt8) :
    (List.range l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem (by simp)
  intro i _ h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem vrSha512Prefix_len (prehashed : Bool) (R pk : List UInt8)
    (hR : R.length = 32) (hPk : pk.length = 32) :
    (vrSha512Prefix prehashed R pk).length = if prehashed then 98 else 64 := by
  unfold vrSha512Prefix; cases prehashed <;> simp [ed25519phDomStr, hR, hPk]

theorem vrSha512Challenge_len (prehashed : Bool) (R pk msg : List UInt8)
    (hR : R.length = 32) (hPk : pk.length = 32) :
    (vrSha512Challenge prehashed R pk msg).length =
      (if prehashed then 98 else 64) + msg.length := by
  unfold vrSha512Challenge; rw [List.length_append, vrSha512Prefix_len prehashed R pk hR hPk]

theorem calS0' {rf : RegFile 32} {c : CalleeRegs} (h : rfCalleeRegs rf = c) :
    rf.get .s0 = c.s0 := congrArg CalleeRegs.s0 h
theorem calS1' {rf : RegFile 32} {c : CalleeRegs} (h : rfCalleeRegs rf = c) :
    rf.get .s1 = c.s1 := congrArg CalleeRegs.s1 h
theorem calS2' {rf : RegFile 32} {c : CalleeRegs} (h : rfCalleeRegs rf = c) :
    rf.get .s2 = c.s2 := congrArg CalleeRegs.s2 h
theorem calS3' {rf : RegFile 32} {c : CalleeRegs} (h : rfCalleeRegs rf = c) :
    rf.get .s3 = c.s3 := congrArg CalleeRegs.s3 h
theorem calS4' {rf : RegFile 32} {c : CalleeRegs} (h : rfCalleeRegs rf = c) :
    rf.get .s4 = c.s4 := congrArg CalleeRegs.s4 h
theorem calS5' {rf : RegFile 32} {c : CalleeRegs} (h : rfCalleeRegs rf = c) :
    rf.get .s5 = c.s5 := congrArg CalleeRegs.s5 h
theorem calS6' {rf : RegFile 32} {c : CalleeRegs} (h : rfCalleeRegs rf = c) :
    rf.get .s6 = c.s6 := congrArg CalleeRegs.s6 h
theorem calS7' {rf : RegFile 32} {c : CalleeRegs} (h : rfCalleeRegs rf = c) :
    rf.get .s7 = c.s7 := congrArg CalleeRegs.s7 h
theorem calS8' {rf : RegFile 32} {c : CalleeRegs} (h : rfCalleeRegs rf = c) :
    rf.get .s8 = c.s8 := congrArg CalleeRegs.s8 h

theorem calleeRegs_of_forall {rf1 rf2 : RegFile 32}
    (h : ∀ r ∈ rvCalleeSaved, rf1.get r = rf2.get r) :
    rfCalleeRegs rf1 = rfCalleeRegs rf2 := by
  have g0 := h .s0 (by simp [rvCalleeSaved]); have g1 := h .s1 (by simp [rvCalleeSaved])
  have g2 := h .s2 (by simp [rvCalleeSaved]); have g3 := h .s3 (by simp [rvCalleeSaved])
  have g4 := h .s4 (by simp [rvCalleeSaved]); have g5 := h .s5 (by simp [rvCalleeSaved])
  have g6 := h .s6 (by simp [rvCalleeSaved]); have g7 := h .s7 (by simp [rvCalleeSaved])
  have g8 := h .s8 (by simp [rvCalleeSaved]); have g9 := h .s9 (by simp [rvCalleeSaved])
  have g10 := h .s10 (by simp [rvCalleeSaved]); have g11 := h .s11 (by simp [rvCalleeSaved])
  unfold rfCalleeRegs
  change CalleeRegs.mk (rf1.get .s0) (rf1.get .s1) (rf1.get .s2) (rf1.get .s3)
    (rf1.get .s4) (rf1.get .s5) (rf1.get .s6) (rf1.get .s7) (rf1.get .s8)
    (rf1.get .s9) (rf1.get .s10) (rf1.get .s11) = _
  rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11]; rfl

theorem bv32_al_off_vr {p : BitVec 32} {off len : Nat}
    (hSr : InSramSpan p len) (hAl : p.toNat % 4 = 0) (hOff : off ≤ len) (hO4 : off % 4 = 0) :
    (p + BitVec.ofNat 32 off).toNat % 4 = 0 := by
  have hNW := inSramSpan_noWrap hSr
  rw [bv32_add_ofNat_toNat_vr (by omega)]; omega

/-! ## 2. Certified Segment A1 Traces (`0x6001_2cfe..0x6001_2e06`) -/

private abbrev SegA1Trace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_a_pro : SegA1Trace := [
  (0x60012cfe#32, 2, .ADDI .sp .sp (.int64 (-256))),
  (0x60012d00#32, 2, .SW .ra ⟨.sp, (.int64 252)⟩), (0x60012d02#32, 2, .SW .s0 ⟨.sp, (.int64 248)⟩),
  (0x60012d04#32, 2, .SW .s1 ⟨.sp, (.int64 244)⟩), (0x60012d06#32, 2, .SW .s2 ⟨.sp, (.int64 240)⟩),
  (0x60012d08#32, 2, .SW .s3 ⟨.sp, (.int64 236)⟩), (0x60012d0a#32, 2, .SW .s4 ⟨.sp, (.int64 232)⟩),
  (0x60012d0c#32, 2, .SW .s5 ⟨.sp, (.int64 228)⟩), (0x60012d0e#32, 2, .SW .s6 ⟨.sp, (.int64 224)⟩),
  (0x60012d10#32, 2, .SW .s7 ⟨.sp, (.int64 220)⟩), (0x60012d12#32, 2, .SW .s8 ⟨.sp, (.int64 216)⟩),
  (0x60012d14#32, 2, .SW .s9 ⟨.sp, (.int64 212)⟩), (0x60012d16#32, 2, .SW .s10 ⟨.sp, (.int64 208)⟩),
  (0x60012d18#32, 2, .SW .s11 ⟨.sp, (.int64 204)⟩),
  (0x60012d1a#32, 4, .ADDI .sp .sp (.int64 (-2048))),
  (0x60012d1e#32, 4, .ADDI .sp .sp (.int64 (-1888))), (0x60012d22#32, 2, .ADD .s6 .x0 .a5),
  (0x60012d24#32, 2, .ADD .s4 .x0 .a4), (0x60012d26#32, 2, .ADD .s0 .x0 .a3),
  (0x60012d28#32, 2, .ADD .s5 .x0 .a2), (0x60012d2a#32, 2, .ADD .s8 .x0 .a1),
  (0x60012d2c#32, 2, .ADD .s2 .x0 .a0), (0x60012d2e#32, 4, .ADDI .s7 .sp (.int64 2047)),
  (0x60012d32#32, 4, .ADDI .s7 .s7 (.int64 369)), (0x60012d36#32, 4, .LUI .s1 (.int64 262187)),
  (0x60012d3a#32, 2, .ADDI .a0 .x0 (.int64 4))]
private noncomputable def tr_a_ms129 : SegA1Trace := [
  (0x60012d3e#32, 4, .ADDI .s3 .sp (.int64 2047)), (0x60012d42#32, 4, .ADDI .s3 .s3 (.int64 401)),
  (0x60012d46#32, 4, .ADDI .a2 .x0 (.int64 129)), (0x60012d4a#32, 2, .ADD .a0 .x0 .s3),
  (0x60012d4c#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x60012d4e#32, 4, .AUIPC .ra (.int64 1)),
  (0x60012d52#32, 4, .JALR .ra .ra (.int64 174))]
private noncomputable def tr_a_hdr : SegA1Trace := [
  (0x60012d56#32, 4, .LUI .a0 (.int64 262176)), (0x60012d5a#32, 2, .ADDI .a1 .x0 (.int64 16)),
  (0x60012d5c#32, 4, .ADDI .a0 .a0 (.int64 1536)), (0x60012d60#32, 4, .SW .a0 ⟨.s7, (.int64 0)⟩),
  (0x60012d64#32, 4, .SW .a1 ⟨.s7, (.int64 4)⟩), (0x60012d68#32, 4, .SW .x0 ⟨.s7, (.int64 8)⟩),
  (0x60012d6c#32, 4, .SW .x0 ⟨.s7, (.int64 12)⟩), (0x60012d70#32, 4, .SW .x0 ⟨.s7, (.int64 16)⟩),
  (0x60012d74#32, 4, .SW .x0 ⟨.s7, (.int64 20)⟩), (0x60012d78#32, 4, .SW .s1 ⟨.s7, (.int64 24)⟩)]
private noncomputable def tr_a_dom1 : SegA1Trace := [
  (0x60012d7e#32, 4, .LUI .a1 (.int64 393236)), (0x60012d82#32, 4, .ADDI .a1 .a1 (.int64 1572)),
  (0x60012d86#32, 4, .ADDI .a2 .x0 (.int64 32)), (0x60012d8a#32, 2, .ADD .a0 .x0 .s3),
  (0x60012d8c#32, 4, .AUIPC .ra (.int64 1)), (0x60012d90#32, 4, .JALR .ra .ra (.int64 104))]
private noncomputable def tr_a_dom2 : SegA1Trace := [
  (0x60012d94#32, 2, .ADDI .a0 .x0 (.int64 1)), (0x60012d96#32, 4, .SB .a0 ⟨.s7, (.int64 64)⟩),
  (0x60012d9a#32, 4, .ADDI .s1 .x0 (.int64 34)), (0x60012d9e#32, 2, .JAL .x0 (.int64 4))]
private noncomputable def tr_a_nodom : SegA1Trace := [
  (0x60012da0#32, 2, .ADDI .s1 .x0 (.int64 0))]
private noncomputable def tr_a_cpR : SegA1Trace := [
  (0x60012da2#32, 4, .ADD .s0 .s3 .s1), (0x60012da6#32, 4, .ADDI .a2 .x0 (.int64 32)),
  (0x60012daa#32, 2, .ADD .a0 .x0 .s0), (0x60012dac#32, 2, .ADD .a1 .x0 .s5),
  (0x60012dae#32, 4, .AUIPC .ra (.int64 1)), (0x60012db2#32, 4, .JALR .ra .ra (.int64 70))]
private noncomputable def tr_a_cpPk : SegA1Trace := [
  (0x60012db6#32, 4, .ADDI .a0 .s0 (.int64 32)), (0x60012dba#32, 4, .ADDI .a2 .x0 (.int64 32)),
  (0x60012dbe#32, 2, .ADD .a1 .x0 .s8), (0x60012dc0#32, 4, .AUIPC .ra (.int64 1)),
  (0x60012dc4#32, 4, .JALR .ra .ra (.int64 52))]
private noncomputable def tr_a_cpSt1 : SegA1Trace := [
  (0x60012dc8#32, 4, .ADDI .a0 .s1 (.int64 64)), (0x60012dcc#32, 4, .SB .a0 ⟨.s7, (.int64 160)⟩),
  (0x60012dd0#32, 2, .ADDI .a0 .sp (.int64 8)), (0x60012dd2#32, 4, .ADDI .a1 .sp (.int64 2047)),
  (0x60012dd6#32, 4, .ADDI .a1 .a1 (.int64 369)), (0x60012dda#32, 4, .ADDI .a2 .x0 (.int64 168)),
  (0x60012dde#32, 4, .AUIPC .ra (.int64 1)), (0x60012de2#32, 4, .JALR .ra .ra (.int64 22))]
private noncomputable def tr_a_cpVk : SegA1Trace := [
  (0x60012de6#32, 2, .ADDI .a0 .sp (.int64 176)), (0x60012de8#32, 4, .ADDI .a2 .x0 (.int64 192)),
  (0x60012dec#32, 2, .ADD .a1 .x0 .s8), (0x60012dee#32, 4, .AUIPC .ra (.int64 1)),
  (0x60012df2#32, 4, .JALR .ra .ra (.int64 6))]
private noncomputable def tr_a_cpSig : SegA1Trace := [
  (0x60012df6#32, 2, .ADDI .a0 .sp (.int64 368)), (0x60012df8#32, 4, .ADDI .a2 .x0 (.int64 64)),
  (0x60012dfc#32, 2, .ADD .a1 .x0 .s5), (0x60012dfe#32, 4, .AUIPC .ra (.int64 1)),
  (0x60012e02#32, 4, .JALR .ra .ra (.int64 (-10)))]

private theorem chk_a1 :
    boot0CheckTrace tr_a_pro ∧ boot0CheckTrace tr_a_ms129 ∧ boot0CheckTrace tr_a_hdr ∧
    boot0CheckTrace tr_a_dom1 ∧ boot0CheckTrace tr_a_dom2 ∧ boot0CheckTrace tr_a_nodom ∧
    boot0CheckTrace tr_a_cpR ∧ boot0CheckTrace tr_a_cpPk ∧ boot0CheckTrace tr_a_cpSt1 ∧
    boot0CheckTrace tr_a_cpVk ∧ boot0CheckTrace tr_a_cpSig ∧
    boot0FetchDecode 0x60012d3c#32 = some (2, ⟨.SW .a0 ⟨.s1, (.int64 20)⟩⟩) ∧
    boot0FetchDecode 0x60012d7c#32 = some (2, ⟨.BEQ .s0 .x0 (.int64 36)⟩) := by decide

/-! ## 3. Segment A1 Part 1 (`0x6001_2cfe..0x6001_2da2`): Prologue, Init, & Domain Prefix -/

private theorem vr_seg_a1_part1 (env : MmioEnv 32) {st : MmioState 32} {frame : Mem 32 → Prop}
    {spF pOut vkPtr sigPtr msgPtr ra : BitVec 32} {prehashed : Bool}
    {cal4W s2416W sv0W : Nat → BitVec 32} {msg : List UInt8}
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_VERIFY_RAW)
    (hSp : st.mach.data.regs.get .sp = spF + 4192#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = vkPtr)
    (hA2 : st.mach.data.regs.get .a2 = sigPtr)
    (hA3 : st.mach.data.regs.get .a3 = if prehashed then 1#32 else 0#32)
    (hA4 : st.mach.data.regs.get .a4 = msgPtr)
    (hA5 : st.mach.data.regs.get .a5 = BitVec.ofNat 32 msg.length)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spF.toNat % 4 = 0) (hSpSr : InSramSpan spF 4192)
    (hCalAl : (spF + (-16#32)).toNat % 4 = 0) (hCalSr : InSramSpan (spF + (-16#32)) 16)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + (-16#32)) 4 cal4W).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 42 s2416W).asSep ⋆
      (CryptoRegionV2.word (spF + 4140#32) 13 sv0W).asSep ⋆
      (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame) :
    let domLen := if prehashed then 34 else 0
    let bufDom : Nat → UInt8 := fun i =>
      if prehashed then if i < 32 then roDomB i else if i = 32 then 1 else 0 else 0
    let pad7 := s2416W 7
    let tail7 : Nat → UInt8 := fun i => wordBytes s2416W (161 + i)
    let rf0 := st.mach.data.regs
    let svW : Nat → BitVec 32 := fun i =>
      match i with
      | 0 => rf0.get .s11 | 1 => rf0.get .s10 | 2 => rf0.get .s9 | 3 => rf0.get .s8
      | 4 => rf0.get .s7 | 5 => rf0.get .s6 | 6 => rf0.get .s5 | 7 => rf0.get .s4
      | 8 => rf0.get .s3 | 9 => rf0.get .s2 | 10 => rf0.get .s1 | 11 => rf0.get .s0
      | 12 => ra | _ => sv0W i
    ∃ (k : Nat) (sD : MmioState 32) (calD : Nat → BitVec 32),
      Boot0Steps env k st sD ∧
      sD.mmioLog = .write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 :: st.mmioLog ∧
      sD.mach.pc = pc64 0x60012da2#32 ∧ sD.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs sD.mach.data.regs =
        { rfCalleeRegs rf0 with
          s0 := if prehashed then 1#32 else 0#32, s1 := BitVec.ofNat 32 domLen, s2 := pOut,
          s3 := spF + 2448#32, s4 := msgPtr, s5 := sigPtr, s6 := BitVec.ofNat 32 msg.length,
          s7 := spF + 2416#32, s8 := vkPtr } ∧
      Bao1xMmioMemLayout sD.mach.data.dmem ∧
      (sD.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-16#32)) 4 calD).asSep ⋆
        (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
        (CryptoRegionV2.byte (spF + 2448#32) 128 bufDom).asSep ⋆
        (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => 0)).asSep ⋆
        (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
        (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
        (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame) := by
  intro domLen bufDom pad7 tail7 rf0 svW
  have hT := chk_a1
  have hCalSp : (spF + (-16#32)) + 16#32 = spF := by rw [BitVec.add_assoc]; simp
  let svW1 : Nat → BitVec 32 := fun i =>
    if i == 0 then rf0.X27 else if i == 1 then rf0.X26 else if i == 2 then rf0.X25
    else if i == 3 then rf0.X24 else if i == 4 then rf0.X23 else if i == 5 then rf0.X22
    else if i == 6 then rf0.X21 else if i == 7 then rf0.X20 else if i == 8 then rf0.X19
    else if i == 9 then rf0.X18 else if i == 10 then rf0.X9 else if i == 11 then rf0.X8
    else if i == 12 then rf0.X1 else sv0W i
  have hSvEq : ∀ i < 13, svW1 i = svW i := fun i hi => by
    dsimp only [svW1, svW]; match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
    | 12 => exact hRa
    | _ + 13 => omega
  let frPro := (CryptoRegionV2.word (spF + (-16#32)) 4 cal4W).asSep ⋆
    (CryptoRegionV2.word (spF + 2416#32) 42 s2416W).asSep ⋆
    (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame
  let rPro := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 (spF + 4140#32) 52#32)]
  have hAgPro : rPro.agrees ⟨.word (spF + 4140#32) 13 sv0W, .empty, .empty, .empty, .empty,
      .empty⟩ rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [hSp, BitVec.add_assoc]; rfl, rfl⟩
  have hSvSr := inSramSpan_sub_vr hSpSr (off := 4140) (len := 52) (by decide)
  have hSvV : (CryptoRegionV2.word (spF + 4140#32) 13 sv0W).Valid :=
    ⟨bv32_al_off_vr hSpSr hSpAl (by decide) (by decide), Nat.le_of_lt (inSramSpan_noWrap hSvSr)⟩
  obtain ⟨s1, hB1, hL1, hP1, hM1, hLy1, hA0_1, _, _, _, _, _, _, _, _, _, hSp1, hCal1⟩ :=
    symV2W_mk1_snap env tr_a_pro hT.1
      (r0 := .word (spF + 4140#32) 13 sv0W) (r1 := .word (spF + 4140#32) 13 svW1) (frame := frPro)
      0x60012d3c#32
      { rfAluSnap rf0 with
        a0 := 4#32, sp := (spF + 4140#32) + (-4140#32),
        cal := { rfCalleeRegs rf0 with
          s0 := 0#32 + rf0.X13, s1 := HW_COMBOHASH_BASE, s2 := 0#32 + rf0.X10,
          s4 := 0#32 + rf0.X14, s5 := 0#32 + rf0.X12, s6 := 0#32 + rf0.X15,
          s7 := (spF + 4140#32) + (-1724#32), s8 := 0#32 + rf0.X11 } }
      hPc hAgPro hSvV (sep_rw (by dsimp only [frPro]; ac_rfl) hMem) hSvSr hLay rfl
  have hSp1' : s1.mach.data.regs.get .sp = spF := by rw [hSp1, BitVec.add_assoc]; simp
  have hCal1' : rfCalleeRegs s1.mach.data.regs =
      { rfCalleeRegs rf0 with
        s0 := if prehashed then 1#32 else 0#32, s1 := HW_COMBOHASH_BASE, s2 := pOut,
        s4 := msgPtr, s5 := sigPtr, s6 := BitVec.ofNat 32 msg.length, s7 := spF + 2416#32,
        s8 := vkPtr } := by
    have e0 : 0#32 + rf0.X13 = if prehashed then 1#32 else 0#32 := by
      change 0#32 + rf0.get .a3 = _; rw [BitVec.zero_add, hA3]
    have e2 : 0#32 + rf0.X10 = pOut := by
      change 0#32 + rf0.get .a0 = _; rw [BitVec.zero_add, hA0]
    have e4 : 0#32 + rf0.X14 = msgPtr := by
      change 0#32 + rf0.get .a4 = _; rw [BitVec.zero_add, hA4]
    have e5 : 0#32 + rf0.X12 = sigPtr := by
      change 0#32 + rf0.get .a2 = _; rw [BitVec.zero_add, hA2]
    have e6 : 0#32 + rf0.X15 = BitVec.ofNat 32 msg.length := by
      change 0#32 + rf0.get .a5 = _; rw [BitVec.zero_add, hA5]
    have e7 : (spF + 4140#32) + (-1724#32) = spF + 2416#32 := by
      rw [BitVec.add_assoc spF, show (4140#32 : BitVec 32) + (-1724#32) = 2416#32 by decide]
    have e8 : 0#32 + rf0.X11 = vkPtr := by
      change 0#32 + rf0.get .a1 = _; rw [BitVec.zero_add, hA1]
    rw [hCal1, e0, e2, e4, e5, e6, e7, e8]
  rw [wordRegionV2_congr (spF + 4140#32) 13 svW1 svW hSvEq] at hM1
  -- M0 MMIO write `SW a0, 20(s1)` (`OPT2 := 4`)
  have hSw2 := boot0Step_m0_sw (env := env) (addr := HW_COMBOHASH_BASE + 0x14#32) (val := 4#32)
    hLy1 hP1 hT.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [calS1' hCal1']; rfl) hA0_1 (by decide)
    (Or.inl (by decide))
  let s2 := mkNextState env s1 s1.mach.data.regs s1.mach.data.dmem (0x60012d3c#32 + 2#32)
    (.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 :: s1.mmioLog)
  have hP2 : s2.mach.pc = pc64 0x60012d3e#32 := by dsimp only [s2, mkNextState]; rfl
  have hL2 : s2.mmioLog = .write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 :: st.mmioLog := by
    dsimp only [s2, mkNextState]; rw [hL1]
  have hSp2416 : (CryptoRegionV2.word (spF + 2416#32) 42 s2416W).asSep =
      (CryptoRegionV2.word (spF + 2416#32) 8 s2416W).asSep ⋆
      (CryptoRegionV2.byte (spF + 2448#32) 129 (fun i => wordBytes s2416W (32 + i))).asSep ⋆
      (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep := by
    have hA := wordRegionV2_split_at (spF + 2416#32) 8 34 s2416W (by decide)
    rw [BitVec.add_assoc, show (2416#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 2448#32 by decide]
      at hA
    have hB := byteRegionV2_split_at (spF + 2448#32) 129 7
      (wordBytes (fun i => s2416W (8 + i))) (by decide)
    rw [BitVec.add_assoc, show (2448#32 : BitVec 32) + BitVec.ofNat 32 129 = 2577#32 by decide]
      at hB
    rw [show (42 : Nat) = 8 + 34 from rfl, hA, wordRegionV2_eq_byteRegionV2 (spF + 2448#32) 34 _,
        show 4 * 34 = 129 + 7 from rfl, hB,
        byteRegionV2_congr (spF + 2448#32) 129 _ (fun i => wordBytes s2416W (32 + i))
          (fun i _ => by
            unfold wordBytes; dsimp only
            rw [show 8 + i / 4 = (32 + i) / 4 by omega, show i % 4 = (32 + i) % 4 by omega]),
        byteRegionV2_congr (spF + 2577#32) 7 _ tail7 (fun i _ => by
          dsimp only [tail7]; unfold wordBytes; dsimp only
          rw [show 8 + (129 + i) / 4 = (161 + i) / 4 by omega,
              show (129 + i) % 4 = (161 + i) % 4 by omega])]
    ac_rfl
  -- `tr_a_ms129` + `memset(spF + 2448, 0, 129)`
  let rf2 := s2.mach.data.regs
  obtain ⟨s3, hB3, hL3, hP3, hD3, hLy3, hA0_3, hA1_3, hA2_3, _, _, _, _, _, _, hRa3, hSp3, hCal3⟩ :=
    symV2W_alu_snap env tr_a_ms129 hT.2.1 rfl PC_MEMSET
      { rfAluSnap rf2 with
        a0 := 0#32 + (rf2.X2 + 2047#32 + 401#32), a1 := 0#32, a2 := 129#32, ra := 0x60012d56#32,
        cal := { rfCalleeRegs rf2 with s3 := rf2.X2 + 2047#32 + 401#32 } } hP2 hLy1 rfl
  have hCal3' : rfCalleeRegs s3.mach.data.regs =
      { rfCalleeRegs rf0 with
        s0 := if prehashed then 1#32 else 0#32, s1 := HW_COMBOHASH_BASE, s2 := pOut,
        s3 := spF + 2448#32, s4 := msgPtr, s5 := sigPtr, s6 := BitVec.ofNat 32 msg.length,
        s7 := spF + 2416#32, s8 := vkPtr } := by
    have e3 : rf2.X2 + 2047#32 + 401#32 = spF + 2448#32 := by
      change s2.mach.data.regs.get .sp + 2047#32 + 401#32 = _
      rw [show s2.mach.data.regs.get .sp = spF from hSp1', BitVec.add_assoc]; rfl
    rw [hCal3, e3, show rfCalleeRegs rf2 = _ from hCal1']
  let frMs := (CryptoRegionV2.word (spF + (-16#32)) 4 cal4W).asSep ⋆
    (CryptoRegionV2.word (spF + 2416#32) 8 s2416W).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
    (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame
  obtain ⟨k4, s4, hB4, hL4, hP4, hSp4, hCal4f, hLy4, hM4⟩ :=
    bao1xBoot0_memset_zero_any env s3 frMs (spF + 2448#32) 0x60012d56#32 129
      (fun i => wordBytes s2416W (32 + i)) hLy3 hP3
      (by rw [hA0_3, BitVec.zero_add]; change s2.mach.data.regs.get .sp + 2047#32 + 401#32 = _
          rw [show s2.mach.data.regs.get .sp = spF from hSp1', BitVec.add_assoc]; rfl)
      hA1_3 hA2_3 hRa3 (by decide) (inSramSpan_sub_vr hSpSr (off := 2448) (len := 129) (by decide))
      (by rw [hD3]; dsimp only [s2, mkNextState]; dsimp only [frPro] at hM1; rw [hSp2416] at hM1
          exact sep_rw (by dsimp only [frMs]; ac_rfl) hM1)
  have hSp4' : s4.mach.data.regs.get .sp = spF := hSp4.trans (hSp3.trans hSp1')
  have hCal4 : rfCalleeRegs s4.mach.data.regs = rfCalleeRegs s3.mach.data.regs :=
    calleeRegs_of_forall hCal4f
  -- `tr_a_hdr` (writes 7 header words at `s7 = spF + 2416`)
  let rf4 := s4.mach.data.regs
  let hdrW1 : Nat → BitVec 32 := fun i =>
    if i == 6 then rf4.X9 else if i == 5 then 0#32 else if i == 4 then 0#32
    else if i == 3 then 0#32 else if i == 2 then 0#32 else if i == 1 then 16#32
    else if i == 0 then 0x4002_0600#32 else s2416W i
  have hHdrEq : ∀ i < 8, hdrW1 i = vrSha512HdrW 0 pad7 i := fun i hi => by
    dsimp only [hdrW1, vrSha512HdrW, pad7]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 7 => rfl
    | 6 => exact calS1' (hCal4.trans hCal3')
    | _ + 8 => omega
  let r4 := mkCryptoRegsV2 rf4 [(.s7, .ptr 0 (spF + 2416#32) 0#32)]
  have hAg4 : r4.agrees ⟨.word (spF + 2416#32) 8 s2416W, .empty, .empty, .empty, .empty,
      .empty⟩ rf4 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [calS7' (hCal4.trans hCal3'), BitVec.add_zero],
      rfl⟩
  let frHdr := (CryptoRegionV2.word (spF + (-16#32)) 4 cal4W).asSep ⋆
    (CryptoRegionV2.byte (spF + 2448#32) 129 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
    (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame
  have hHdrSr := inSramSpan_sub_vr hSpSr (off := 2416) (len := 32) (by decide)
  have hHdrV : (CryptoRegionV2.word (spF + 2416#32) 8 s2416W).Valid :=
    ⟨bv32_al_off_vr hSpSr hSpAl (by decide) (by decide), Nat.le_of_lt (inSramSpan_noWrap hHdrSr)⟩
  obtain ⟨s5, hB5, hL5, hP5, hM5, hLy5, _, _, _, _, _, _, _, _, _, _, hSp5, hCal5⟩ :=
    symV2W_mk1_snap env tr_a_hdr hT.2.2.1
      (r0 := .word (spF + 2416#32) 8 s2416W) (r1 := .word (spF + 2416#32) 8 hdrW1) (frame := frHdr)
      0x60012d7c#32
      { rfAluSnap rf4 with
        a0 := 0x4002_0600#32, a1 := 16#32,
        cal := { rfCalleeRegs rf4 with s7 := (spF + 2416#32) + 0#32 } }
      hP4 hAg4 hHdrV (sep_rw (by dsimp only [frMs, frHdr]; ac_rfl) hM4) hHdrSr hLy4 rfl
  rw [wordRegionV2_congr (spF + 2416#32) 8 hdrW1 (vrSha512HdrW 0 pad7) hHdrEq] at hM5
  have hSp5' : s5.mach.data.regs.get .sp = spF := hSp5.trans hSp4'
  have hCal5' : rfCalleeRegs s5.mach.data.regs = rfCalleeRegs s3.mach.data.regs := by
    rw [hCal5, hCal4, BitVec.add_zero, hCal3']
  -- `BEQ s0, x0, +36` (`prehashed` branch)
  obtain ⟨s6, hS6, hL6, hP6, hR6, hD6⟩ :=
    boot0Step_beq env hP5 hT.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
  have hB16 := (((hB1.trans (boot0Steps_one hSw2)).trans hB3).trans hB4).trans
    (hB5.trans (boot0Steps_one hS6))
  have hL16 : s6.mmioLog = .write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 :: st.mmioLog := by
    rw [hL6, hL5, hL4, hL3, hL2]
  have hSp6 : s6.mach.data.regs.get .sp = spF := get_eq_of_rf hR6 hSp5'
  have hCal6 : rfCalleeRegs s6.mach.data.regs = rfCalleeRegs s3.mach.data.regs :=
    cal_eq_of_rf hR6 hCal5'
  have hSp129 : (CryptoRegionV2.byte (spF + 2448#32) 129 (fun _ => 0)).asSep =
      (CryptoRegionV2.byte (spF + 2448#32) 128 (fun _ => 0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => 0)).asSep := by
    have h := byteRegionV2_split_at (spF + 2448#32) 128 1 (fun _ => 0) (by decide)
    rw [BitVec.add_assoc, show (2448#32 : BitVec 32) + BitVec.ofNat 32 128 = 2576#32 by decide] at h
    exact h
  cases prehashed
  · have hBr : (s5.mach.data.regs.get .s0 == s5.mach.data.regs.get .x0) = true := by
      rw [calS0' (hCal5'.trans hCal3')]; rfl
    simp only [hBr, ↓reduceIte] at hP6
    let rf6 := s6.mach.data.regs
    obtain ⟨s7, hB7, hL7, hP7, hD7, hLy7, _, _, _, _, _, _, _, _, _, _, hSp7, hCal7⟩ :=
      symV2W_alu_snap env tr_a_nodom hT.2.2.2.2.2.1 rfl 0x60012da2#32
        { rfAluSnap rf6 with cal := { rfCalleeRegs rf6 with s1 := 0#32 } } hP6 (hD6 ▸ hLy5) rfl
    refine ⟨_, s7, cal4W, hB16.trans hB7, hL7.trans hL16, hP7, hSp7.trans hSp6,
      by rw [hCal7, hCal6, hCal3']; rfl, hLy7, ?_⟩
    rw [hD7, hD6]; dsimp only [frHdr] at hM5; rw [hSp129] at hM5
    exact sep_rw (by dsimp only [bufDom]; ac_rfl) hM5
  · have hBr : (s5.mach.data.regs.get .s0 == s5.mach.data.regs.get .x0) = false := by
      rw [calS0' (hCal5'.trans hCal3')]; rfl
    simp only [hBr, Bool.false_eq_true, ↓reduceIte] at hP6
    let rf6 := s6.mach.data.regs
    obtain ⟨s7, hB7, hL7, hP7, hD7, hLy7, hA0_7, hA1_7, hA2_7, _, _, _, _, _, _, hRa7, hSp7,
      hCal7⟩ :=
      symV2W_alu_snap env tr_a_dom1 hT.2.2.2.1 rfl PC_MEMCPY
        { rfAluSnap rf6 with
          a0 := 0#32 + rf6.X19, a1 := 0x6001_4624#32, a2 := 32#32, ra := 0x60012d94#32 }
        hP6 (hD6 ▸ hLy5) rfl
    have hSpBuf0 := byteRegionV2_split_at (spF + 2448#32) 32 96 (fun _ => 0) (by decide)
    rw [BitVec.add_assoc, show (2448#32 : BitVec 32) + BitVec.ofNat 32 32 = 2480#32 by decide]
      at hSpBuf0
    let frDomMc := (CryptoRegionV2.byte (spF + 2480#32) 96 (fun _ => 0)).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => 0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
      (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆ frame
    obtain ⟨k8, s8, calD, hB8, hL8, hP8, hSp8, hCal8f, hLy8, hM8⟩ :=
      bao1xBoot0_memcpy_any env s7 frDomMc (spF + (-16#32)) (spF + 2448#32) 0x6001_4624#32
        0x60012d94#32 32 cal4W (fun _ => 0) roDomB hLy7 hP7
        (by rw [hSp7.trans hSp6, hCalSp])
        (by rw [hA0_7]; change 0#32 + rf6.get .s3 = _
            have h3 : s3.mach.data.regs.get .s3 = spF + 2448#32 := congrArg CalleeRegs.s3 hCal3'
            rw [BitVec.zero_add]; exact (calS3' hCal6).trans h3)
        hA1_7 hA2_7 hRa7 (by decide) hCalAl hCalSr
        (inSramSpan_sub_vr hSpSr (off := 2448) (len := 32) (by decide)) (by decide)
        (by rw [hD7, hD6]; dsimp only [frHdr] at hM5
            rw [hSp129, hSpBuf0, rodata_ed25519ph_dom_eq_byte] at hM5
            exact sep_rw (by dsimp only [frDomMc]; ac_rfl) hM5)
    let rf8 := s8.mach.data.regs
    have hCal8 : rfCalleeRegs rf8 = rfCalleeRegs s3.mach.data.regs :=
      (calleeRegs_of_forall hCal8f).trans (hCal7.trans hCal6)
    let b96 : Nat → UInt8 := fun j => if j == 0 then 1 else 0
    let r8 := mkCryptoRegsV2 rf8 [(.s7, .ptr 0 (spF + 2480#32) (-64#32))]
    have hAg8 : r8.agrees ⟨.byte (spF + 2480#32) 96 (fun _ => 0), .empty, .empty, .empty,
        .empty, .empty⟩ rf8 := by
      apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact ⟨by simp, by dsimp only [RVal.eval]; rw [calS7' (hCal8.trans hCal3'), BitVec.add_assoc]
                         simp, rfl⟩
    let frD2 := (CryptoRegionV2.word (spF + (-16#32)) 4 calD).asSep ⋆
      (CryptoRegionV2.byte (spF + 2448#32) 32 roDomB).asSep ⋆
      (CryptoRegionV2.byte 0x6001_4624#32 32 roDomB).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => 0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
      (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆ frame
    have hSr96 := inSramSpan_sub_vr hSpSr (off := 2480) (len := 96) (by decide)
    obtain ⟨s9, hB9, hL9, hP9, hM9, hLy9, _, _, _, _, _, _, _, _, _, _, hSp9, hCal9⟩ :=
      symV2W_mk1_snap env tr_a_dom2 hT.2.2.2.2.1
        (r0 := .byte (spF + 2480#32) 96 (fun _ => 0)) (r1 := .byte (spF + 2480#32) 96 b96)
        (frame := frD2) 0x60012da2#32
        { rfAluSnap rf8 with
          a0 := 1#32,
          cal := { rfCalleeRegs rf8 with s1 := 34#32, s7 := (spF + 2480#32) + (-64#32) } }
        hP8 hAg8 (Nat.le_of_lt (inSramSpan_noWrap hSr96))
        (sep_rw (by dsimp only [frDomMc, frD2]; ac_rfl) hM8) hSr96 hLy8 rfl
    have hGlueDom : (CryptoRegionV2.byte (spF + 2448#32) 32 roDomB).asSep ⋆
        (CryptoRegionV2.byte (spF + 2480#32) 96 b96).asSep =
        (CryptoRegionV2.byte (spF + 2448#32) 128 bufDom).asSep := by
      have h := byteRegionV2_split_at (spF + 2448#32) 32 96 bufDom (by decide)
      rw [BitVec.add_assoc, show (2448#32 : BitVec 32) + BitVec.ofNat 32 32 = 2480#32 by decide]
        at h
      rw [show (128 : Nat) = 32 + 96 from rfl, h,
          byteRegionV2_congr (spF + 2448#32) 32 roDomB bufDom
            (fun i hi => by dsimp only [bufDom]; simp [hi]),
          byteRegionV2_congr (spF + 2480#32) 96 b96 (fun i => bufDom (32 + i))
            (fun i _ => by
              dsimp only [b96, bufDom]
              by_cases hi0 : i = 0
              · subst hi0; simp
              · simp [hi0, show ¬(32 + i < 32) by omega])]
    refine ⟨_, s9, calD, ((hB16.trans hB7).trans hB8).trans hB9,
      hL9.trans (hL8.trans (hL7.trans hL16)), hP9, hSp9.trans (hSp8.trans hCalSp), ?_, hLy9, ?_⟩
    · have e7 : (spF + 2480#32) + (-64#32) = spF + 2416#32 := by
        rw [BitVec.add_assoc spF, show (2480#32 : BitVec 32) + (-64#32) = 2416#32 by decide]
      rw [hCal9, e7, hCal8, hCal3']; rfl
    · dsimp only [frD2] at hM9; rw [← rodata_ed25519ph_dom_eq_byte] at hM9
      have hM9' : s9.mach.data.dmem =⋆
          (CryptoRegionV2.word (spF + (-16#32)) 4 calD).asSep ⋆
          (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
          ((CryptoRegionV2.byte (spF + 2448#32) 32 roDomB).asSep ⋆
           (CryptoRegionV2.byte (spF + 2480#32) 96 b96).asSep) ⋆
          (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => 0)).asSep ⋆
          (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
          (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
          (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame :=
        sep_rw (by ac_rfl) hM9
      rw [hGlueDom] at hM9'; exact hM9'

/-! ## 4. Segment A1 Full (`0x6001_2cfe..0x6001_2e06`): `R`/`pk` Buffer & State/VK/Sig Copies -/

private theorem vk_byte192_eq (p : BitVec 32) (pkB : Nat → UInt8)
    (axW ayW azW atW : Nat → BitVec 32) :
    let vkBytes : Nat → UInt8 := fun i =>
      if i < 32 then pkB i else if i < 72 then wordBytes axW (i - 32)
      else if i < 112 then wordBytes ayW (i - 72) else if i < 152 then wordBytes azW (i - 112)
      else wordBytes atW (i - 152)
    (CryptoRegionV2.byte p 32 pkB).asSep ⋆ ExtPointRegion (p + 32#32) axW ayW azW atW =
      (CryptoRegionV2.byte p 192 vkBytes).asSep := by
  intro vkBytes
  have h1 := byteRegionV2_split_at p 32 160 vkBytes (by decide)
  have h2 := byteRegionV2_split_at (p + 32#32) 40 120 (fun i => vkBytes (32 + i)) (by decide)
  have h3 := byteRegionV2_split_at (p + 72#32) 40 80 (fun i => vkBytes (72 + i)) (by decide)
  have h4 := byteRegionV2_split_at (p + 112#32) 40 40 (fun i => vkBytes (112 + i)) (by decide)
  rw [BitVec.add_assoc, show (32#32 : BitVec 32) + 40#32 = 72#32 from rfl] at h2
  rw [BitVec.add_assoc, show (72#32 : BitVec 32) + 40#32 = 112#32 from rfl] at h3
  rw [BitVec.add_assoc, show (112#32 : BitVec 32) + 40#32 = 152#32 from rfl] at h4
  have hc0 : (CryptoRegionV2.byte p 32 vkBytes).asSep = (CryptoRegionV2.byte p 32 pkB).asSep :=
    byteRegionV2_congr p 32 vkBytes pkB (fun i hi => by dsimp only [vkBytes]; simp [hi])
  have hc1 : (CryptoRegionV2.byte (p + 32#32) 40 (fun i => vkBytes (32 + i))).asSep =
      (CryptoRegionV2.word (p + 32#32) 10 axW).asSep := by
    rw [wordRegionV2_eq_byteRegionV2 (p + 32#32) 10 axW]
    exact byteRegionV2_congr _ 40 _ _ (fun i hi => by
      dsimp only [vkBytes]; simp [show ¬(32 + i < 32) by omega, show 32 + i < 72 by omega])
  have hc2 : (CryptoRegionV2.byte (p + 72#32) 40 (fun i => vkBytes (72 + i))).asSep =
      (CryptoRegionV2.word (p + 72#32) 10 ayW).asSep := by
    rw [wordRegionV2_eq_byteRegionV2 (p + 72#32) 10 ayW]
    exact byteRegionV2_congr _ 40 _ _ (fun i hi => by
      dsimp only [vkBytes]
      simp [show ¬(72 + i < 32) by omega, show ¬(72 + i < 72) by omega, show 72 + i < 112 by omega])
  have hc3 : (CryptoRegionV2.byte (p + 112#32) 40 (fun i => vkBytes (112 + i))).asSep =
      (CryptoRegionV2.word (p + 112#32) 10 azW).asSep := by
    rw [wordRegionV2_eq_byteRegionV2 (p + 112#32) 10 azW]
    exact byteRegionV2_congr _ 40 _ _ (fun i hi => by
      dsimp only [vkBytes]
      simp [show ¬(112 + i < 32) by omega, show ¬(112 + i < 72) by omega,
            show ¬(112 + i < 112) by omega, show 112 + i < 152 by omega])
  have hc4 : (CryptoRegionV2.byte (p + 152#32) 40 (fun i => vkBytes (112 + (40 + i)))).asSep =
      (CryptoRegionV2.word (p + 152#32) 10 atW).asSep := by
    rw [wordRegionV2_eq_byteRegionV2 (p + 152#32) 10 atW]
    exact byteRegionV2_congr _ 40 _ _ (fun i _ => by
      dsimp only [vkBytes]
      simp only [show ¬(112 + (40 + i) < 32) by omega, show ¬(112 + (40 + i) < 72) by omega,
        show ¬(112 + (40 + i) < 112) by omega, show ¬(112 + (40 + i) < 152) by omega, ↓reduceIte]
      exact congrArg (wordBytes atW) (by omega))
  unfold ExtPointRegion
  rw [BitVec.add_assoc p 32#32 40#32, BitVec.add_assoc p 32#32 80#32,
      BitVec.add_assoc p 32#32 120#32,
      show (32#32 : BitVec 32) + 40#32 = 72#32 from rfl,
      show (32#32 : BitVec 32) + 80#32 = 112#32 from rfl,
      show (32#32 : BitVec 32) + 120#32 = 152#32 from rfl]
  rw [show (192 : Nat) = 32 + 160 from rfl, h1, show BitVec.ofNat 32 32 = 32#32 from rfl,
      show (160 : Nat) = 40 + 120 from rfl, h2,
      byteRegionV2_congr (p + 72#32) 120 (fun i => vkBytes (32 + (40 + i)))
        (fun i => vkBytes (72 + i)) (fun _ _ => congrArg vkBytes (by omega)),
      show (120 : Nat) = 40 + 80 from rfl, h3,
      byteRegionV2_congr (p + 112#32) 80 (fun i => vkBytes (72 + (40 + i)))
        (fun i => vkBytes (112 + i)) (fun _ _ => congrArg vkBytes (by omega)),
      show (80 : Nat) = 40 + 40 from rfl, h4, hc0, hc1, hc2, hc3, hc4]
  ac_rfl

/-- Segment A1 Part 2 (`0x6001_2da2..0x6001_2dc8`): copies `R` & `pk` (32B each) into `bufDom`. -/
private theorem vr_seg_a1_part2 (env : MmioEnv 32) {st : MmioState 32} {frame : Mem 32 → Prop}
    {spF vkPtr sigPtr : BitVec 32} {prehashed : Bool}
    {calD : Nat → BitVec 32} {pkB sigB : Nat → UInt8}
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x60012da2#32) (hSp : st.mach.data.regs.get .sp = spF)
    (hS1 : st.mach.data.regs.get .s1 = BitVec.ofNat 32 (if prehashed then 34 else 0))
    (hS3 : st.mach.data.regs.get .s3 = spF + 2448#32)
    (hS5 : st.mach.data.regs.get .s5 = sigPtr) (hS8 : st.mach.data.regs.get .s8 = vkPtr)
    (hSpSr : InSramSpan spF 4192)
    (hCalAl : (spF + (-16#32)).toNat % 4 = 0) (hCalSr : InSramSpan (spF + (-16#32)) 16)
    (hVkNW : vkPtr.toNat + 32 < 2 ^ 32) (hSigNW : sigPtr.toNat + 32 < 2 ^ 32)
    (hMem : let bufDom : Nat → UInt8 := fun i =>
        if prehashed then if i < 32 then roDomB i else if i = 32 then 1 else 0 else 0
      st.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-16#32)) 4 calD).asSep ⋆
        (CryptoRegionV2.byte (spF + 2448#32) 128 bufDom).asSep ⋆
        (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
        (CryptoRegionV2.byte sigPtr 32 sigB).asSep ⋆ frame) :
    let pos0 := if prehashed then 98 else 64
    let prefL := vrSha512Prefix prehashed ((List.range 32).map sigB) ((List.range 32).map pkB)
    let buf0 : Nat → UInt8 := fun i => if i < pos0 then prefL.getD i 0 else 0
    ∃ (k : Nat) (sP : MmioState 32) (calP : Nat → BitVec 32),
      Boot0Steps env k st sP ∧ sP.mmioLog = st.mmioLog ∧
      sP.mach.pc = pc64 0x60012dc8#32 ∧ sP.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs sP.mach.data.regs =
        { rfCalleeRegs st.mach.data.regs with
          s0 := (spF + 2448#32) + BitVec.ofNat 32 (if prehashed then 34 else 0) } ∧
      Bao1xMmioMemLayout sP.mach.data.dmem ∧
      (sP.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-16#32)) 4 calP).asSep ⋆
        (CryptoRegionV2.byte (spF + 2448#32) 128 buf0).asSep ⋆
        (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
        (CryptoRegionV2.byte sigPtr 32 sigB).asSep ⋆ frame) := by
  intro pos0 prefL buf0
  have hT := chk_a1
  have hCalSp : (spF + (-16#32)) + 16#32 = spF := by rw [BitVec.add_assoc]; simp
  let domLen : Nat := if prehashed then 34 else 0
  let bufDom : Nat → UInt8 := fun i =>
    if prehashed then if i < 32 then roDomB i else if i = 32 then 1 else 0 else 0
  have hPos0Eq : pos0 = domLen + 64 := by cases prehashed <;> rfl
  have hDomLe : domLen + 64 ≤ 128 := by cases prehashed <;> decide
  have hSpBufD : (CryptoRegionV2.byte (spF + 2448#32) 128 bufDom).asSep =
      (CryptoRegionV2.byte (spF + 2448#32) domLen bufDom).asSep ⋆
      (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 domLen) 32
        (fun i => bufDom (domLen + i))).asSep ⋆
      (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 (domLen + 32)) 32
        (fun i => bufDom (domLen + 32 + i))).asSep ⋆
      (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 pos0) (128 - pos0)
        (fun i => bufDom (pos0 + i))).asSep := by
    have h1 := byteRegionV2_split_at (spF + 2448#32) domLen (128 - domLen) bufDom (by omega)
    rw [show domLen + (128 - domLen) = 128 by omega] at h1
    have h2 := byteRegionV2_split_at ((spF + 2448#32) + BitVec.ofNat 32 domLen) 32
      (128 - domLen - 32) (fun i => bufDom (domLen + i)) (by omega)
    rw [show 32 + (128 - domLen - 32) = 128 - domLen by omega] at h2
    have h3 := byteRegionV2_split_at ((spF + 2448#32) + BitVec.ofNat 32 (domLen + 32)) 32
      (128 - pos0) (fun i => bufDom (domLen + 32 + i)) (by omega)
    rw [show 32 + (128 - pos0) = 128 - domLen - 32 by omega] at h3
    have hA1' : ((spF + 2448#32) + BitVec.ofNat 32 domLen) + BitVec.ofNat 32 32 =
        (spF + 2448#32) + BitVec.ofNat 32 (domLen + 32) := by
      rw [BitVec.add_assoc (spF + 2448#32) (BitVec.ofNat 32 domLen) (BitVec.ofNat 32 32),
          ← BitVec.ofNat_add]
    have hA2' : ((spF + 2448#32) + BitVec.ofNat 32 (domLen + 32)) + BitVec.ofNat 32 32 =
        (spF + 2448#32) + BitVec.ofNat 32 pos0 := by
      rw [BitVec.add_assoc (spF + 2448#32) (BitVec.ofNat 32 (domLen + 32)) (BitVec.ofNat 32 32),
          ← BitVec.ofNat_add, hPos0Eq, Nat.add_assoc]
    rw [h1, h2, hA1',
        byteRegionV2_congr _ (128 - domLen - 32) (fun i => bufDom (domLen + (32 + i)))
          (fun i => bufDom (domLen + 32 + i)) (fun _ _ => congrArg bufDom (by omega)),
        h3, hA2',
        byteRegionV2_congr _ (128 - pos0) (fun i => bufDom (domLen + 32 + (32 + i)))
          (fun i => bufDom (pos0 + i)) (fun _ _ => congrArg bufDom (by omega))]
    ac_rfl
  let rfD := st.mach.data.regs
  obtain ⟨sR0, hBR0, hLR0, hPR0, hDR0, hLyR0, hA0_R0, hA1_R0, hA2_R0, _, _, _, _, _, _, hRaR0,
    hSpR0, hCalR0⟩ :=
    symV2W_alu_snap env tr_a_cpR hT.2.2.2.2.2.2.1 rfl PC_MEMCPY
      { rfAluSnap rfD with
        a0 := 0#32 + (rfD.X19 + rfD.X9), a1 := 0#32 + rfD.X21, a2 := 32#32, ra := 0x60012db6#32,
        cal := { rfCalleeRegs rfD with s0 := rfD.X19 + rfD.X9 } } hPc hLay rfl
  have hS0R : rfD.X19 + rfD.X9 = (spF + 2448#32) + BitVec.ofNat 32 domLen := by
    change rfD.get .s3 + rfD.get .s1 = _; rw [hS3, hS1]
  let frR := (CryptoRegionV2.byte (spF + 2448#32) domLen bufDom).asSep ⋆
    (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 (domLen + 32)) 32
      (fun i => bufDom (domLen + 32 + i))).asSep ⋆
    (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 pos0) (128 - pos0)
      (fun i => bufDom (pos0 + i))).asSep ⋆
    (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆ frame
  obtain ⟨kR, sR, calR, hBR, hLR, hPR, hSpR, hCalRf, hLyR, hMR⟩ :=
    bao1xBoot0_memcpy_any env sR0 frR (spF + (-16#32))
      ((spF + 2448#32) + BitVec.ofNat 32 domLen) sigPtr 0x60012db6#32 32 calD
      (fun i => bufDom (domLen + i)) sigB hLyR0 hPR0
      (by rw [hSpR0.trans hSp, hCalSp])
      (by rw [hA0_R0, BitVec.zero_add]; exact hS0R)
      (by rw [hA1_R0]; change 0#32 + rfD.get .s5 = _; rw [BitVec.zero_add]; exact hS5)
      hA2_R0 hRaR0 (by decide) hCalAl hCalSr
      (by rw [BitVec.add_assoc, show (2448#32 : BitVec 32) = BitVec.ofNat 32 2448 from rfl,
              ← BitVec.ofNat_add]
          exact inSramSpan_sub_vr hSpSr (by omega))
      hSigNW
      (by rw [hDR0]; dsimp only at hMem; rw [hSpBufD] at hMem
          exact sep_rw (by dsimp only [frR]; ac_rfl) hMem)
  let rfR := sR.mach.data.regs
  have hCalR : rfCalleeRegs rfR =
      { rfCalleeRegs rfD with s0 := (spF + 2448#32) + BitVec.ofNat 32 domLen } := by
    rw [calleeRegs_of_forall hCalRf, hCalR0, hS0R]
  obtain ⟨sP0, hBP0, hLP0, hPP0, hDP0, hLyP0, hA0_P0, hA1_P0, hA2_P0, _, _, _, _, _, _, hRaP0,
    hSpP0, hCalP0⟩ :=
    symV2W_alu_snap env tr_a_cpPk hT.2.2.2.2.2.2.2.1 rfl PC_MEMCPY
      { rfAluSnap rfR with
        a0 := rfR.X8 + 32#32, a1 := 0#32 + rfR.X24, a2 := 32#32, ra := 0x60012dc8#32 }
      hPR hLyR rfl
  let frPk := (CryptoRegionV2.byte (spF + 2448#32) domLen bufDom).asSep ⋆
    (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 domLen) 32 sigB).asSep ⋆
    (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 pos0) (128 - pos0)
      (fun i => bufDom (pos0 + i))).asSep ⋆
    (CryptoRegionV2.byte sigPtr 32 sigB).asSep ⋆ frame
  obtain ⟨kP, sP, calP, hBP, hLP, hPP, hSpP, hCalPf, hLyP, hMP⟩ :=
    bao1xBoot0_memcpy_any env sP0 frPk (spF + (-16#32))
      ((spF + 2448#32) + BitVec.ofNat 32 (domLen + 32)) vkPtr 0x60012dc8#32 32 calR
      (fun i => bufDom (domLen + 32 + i)) pkB hLyP0 hPP0 (hSpP0.trans hSpR)
      (by rw [hA0_P0]; change rfR.get .s0 + 32#32 = _
          rw [calS0' hCalR, BitVec.add_assoc (spF + 2448#32),
              show (32#32 : BitVec 32) = BitVec.ofNat 32 32 from rfl, ← BitVec.ofNat_add])
      (by rw [hA1_P0]; change 0#32 + rfR.get .s8 = _
          rw [BitVec.zero_add]; exact (calS8' hCalR).trans hS8)
      hA2_P0 hRaP0 (by decide) hCalAl hCalSr
      (by rw [BitVec.add_assoc, show (2448#32 : BitVec 32) = BitVec.ofNat 32 2448 from rfl,
              ← BitVec.ofNat_add]
          exact inSramSpan_sub_vr hSpSr (by omega))
      hVkNW (by rw [hDP0]; exact sep_rw (by dsimp only [frR, frPk]; ac_rfl) hMR)
  have hBuf0Glue :
      (CryptoRegionV2.byte (spF + 2448#32) domLen bufDom).asSep ⋆
      (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 domLen) 32 sigB).asSep ⋆
      (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 (domLen + 32)) 32 pkB).asSep ⋆
      (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 pos0) (128 - pos0)
        (fun i => bufDom (pos0 + i))).asSep =
      (CryptoRegionV2.byte (spF + 2448#32) 128 buf0).asSep := by
    have h1 := byteRegionV2_split_at (spF + 2448#32) domLen (128 - domLen) buf0 (by omega)
    rw [show domLen + (128 - domLen) = 128 by omega] at h1
    have h2 := byteRegionV2_split_at ((spF + 2448#32) + BitVec.ofNat 32 domLen) 32
      (128 - domLen - 32) (fun i => buf0 (domLen + i)) (by omega)
    rw [show 32 + (128 - domLen - 32) = 128 - domLen by omega] at h2
    have h3 := byteRegionV2_split_at ((spF + 2448#32) + BitVec.ofNat 32 (domLen + 32)) 32
      (128 - pos0) (fun i => buf0 (domLen + 32 + i)) (by omega)
    rw [show 32 + (128 - pos0) = 128 - domLen - 32 by omega] at h3
    have hA1' : ((spF + 2448#32) + BitVec.ofNat 32 domLen) + BitVec.ofNat 32 32 =
        (spF + 2448#32) + BitVec.ofNat 32 (domLen + 32) := by
      rw [BitVec.add_assoc (spF + 2448#32) (BitVec.ofNat 32 domLen) (BitVec.ofNat 32 32),
          ← BitVec.ofNat_add]
    have hA2' : ((spF + 2448#32) + BitVec.ofNat 32 (domLen + 32)) + BitVec.ofNat 32 32 =
        (spF + 2448#32) + BitVec.ofNat 32 pos0 := by
      rw [BitVec.add_assoc (spF + 2448#32) (BitVec.ofNat 32 (domLen + 32)) (BitVec.ofNat 32 32),
          ← BitVec.ofNat_add, hPos0Eq, Nat.add_assoc]
    rw [h1, h2, hA1',
        byteRegionV2_congr _ (128 - domLen - 32) (fun i => buf0 (domLen + (32 + i)))
          (fun i => buf0 (domLen + 32 + i)) (fun _ _ => congrArg buf0 (by omega)),
        h3, hA2',
        byteRegionV2_congr _ (128 - pos0) (fun i => buf0 (domLen + 32 + (32 + i)))
          (fun i => buf0 (pos0 + i)) (fun _ _ => congrArg buf0 (by omega))]
    have hDom32 : ed25519phDomStr.length = 32 := rfl
    have hDom34 : (ed25519phDomStr ++ [1, 0]).length = 34 := rfl
    have hB1 : ∀ i < domLen, bufDom i = buf0 i := fun i hi => by
      dsimp only [domLen] at hi
      cases prehashed
      · simp at hi
      · simp only [↓reduceIte] at hi
        dsimp only [bufDom, buf0, prefL, vrSha512Prefix, pos0]
        simp only [↓reduceIte, show i < 98 by omega, List.getD_eq_getElem?_getD,
          List.append_assoc]
        by_cases h32 : i < 32
        · simp only [h32, ↓reduceIte, roDomB, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by rw [hDom32]; exact h32)]
        · have h32' : i = 32 ∨ i = 33 := by omega
          rw [List.getElem?_append_right (by rw [hDom32]; omega), hDom32]
          rcases h32' with rfl | rfl <;> rfl
    have hB2 : ∀ i < 32, sigB i = buf0 (domLen + i) := fun i hi => by
      dsimp only [buf0, prefL, vrSha512Prefix, domLen, pos0]
      cases prehashed
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, Nat.zero_add,
          show i < 64 by omega, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_range hi]
        rfl
      · simp only [↓reduceIte, show 34 + i < 98 by omega, List.getD_eq_getElem?_getD]
        rw [List.append_assoc, List.getElem?_append_right (by rw [hDom34]; omega), hDom34,
            show 34 + i - 34 = i by omega, List.getElem?_append_left (by simp [hi]),
            List.getElem?_map, List.getElem?_range hi]; rfl
    have hB3 : ∀ i < 32, pkB i = buf0 (domLen + 32 + i) := fun i hi => by
      dsimp only [buf0, prefL, vrSha512Prefix, domLen, pos0]
      cases prehashed
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, Nat.zero_add,
          show 32 + i < 64 by omega, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
            show 32 + i - 32 = i by omega, List.getElem?_map, List.getElem?_range hi]; rfl
      · simp only [↓reduceIte, show 34 + 32 + i < 98 by omega, List.getD_eq_getElem?_getD]
        have h66 : ((ed25519phDomStr ++ [1, 0]) ++ (List.range 32).map sigB).length = 66 := by
          rw [List.length_append, hDom34, List.length_map, List.length_range]
        rw [List.getElem?_append_right (by rw [h66]; omega), h66,
            show 34 + 32 + i - 66 = i by omega, List.getElem?_map, List.getElem?_range hi]; rfl
    have hB4 : ∀ i < 128 - pos0, bufDom (pos0 + i) = buf0 (pos0 + i) := fun i _ => by
      dsimp only [bufDom, buf0, pos0]
      cases prehashed <;> simp [show ¬(98 + i < 32) by omega, show 98 + i ≠ 32 by omega,
        show ¬(98 + i < 98) by omega, show ¬(64 + i < 64) by omega]
    rw [byteRegionV2_congr _ domLen bufDom buf0 hB1,
        byteRegionV2_congr _ 32 sigB (fun i => buf0 (domLen + i)) hB2,
        byteRegionV2_congr _ 32 pkB (fun i => buf0 (domLen + 32 + i)) hB3,
        byteRegionV2_congr _ (128 - pos0) (fun i => bufDom (pos0 + i)) (fun i => buf0 (pos0 + i))
          hB4]
    ac_rfl
  refine ⟨_, sP, calP, (hBR0.trans hBR).trans (hBP0.trans hBP),
    by rw [hLP, hLP0, hLR, hLR0], hPP, hSpP.trans hCalSp,
    ((calleeRegs_of_forall hCalPf).trans hCalP0).trans hCalR, hLyP, ?_⟩
  have hMP2 : sP.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + (-16#32)) 4 calP).asSep ⋆
      ((CryptoRegionV2.byte (spF + 2448#32) domLen bufDom).asSep ⋆
       (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 domLen) 32 sigB).asSep ⋆
       (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 (domLen + 32)) 32 pkB).asSep ⋆
       (CryptoRegionV2.byte ((spF + 2448#32) + BitVec.ofNat 32 pos0) (128 - pos0)
         (fun i => bufDom (pos0 + i))).asSep) ⋆
      (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
      (CryptoRegionV2.byte sigPtr 32 sigB).asSep ⋆ frame :=
    sep_rw (by dsimp only [frPk]; ac_rfl) hMP
  rw [hBuf0Glue] at hMP2; exact hMP2

private theorem sep_a1_1 (c s8 s176 s368 s24 sv vk1 vk2 sg ro fr : Mem 32 → Prop) :
    c ⋆ s8 ⋆ s176 ⋆ s368 ⋆ s24 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ ro ⋆ fr =
    c ⋆ s24 ⋆ sv ⋆ ro ⋆ (s8 ⋆ s176 ⋆ s368 ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ fr) := by ac_rfl

private theorem sep_a1_2 (c h b p t sv ro s8 s176 s368 vk1 vk2 sg1 sg2 fr : Mem 32 → Prop) :
    c ⋆ h ⋆ b ⋆ p ⋆ t ⋆ sv ⋆ ro ⋆ (s8 ⋆ s176 ⋆ s368 ⋆ vk1 ⋆ vk2 ⋆ (sg1 ⋆ sg2) ⋆ fr) =
    c ⋆ b ⋆ vk1 ⋆ sg1 ⋆ (h ⋆ p ⋆ t ⋆ s8 ⋆ s176 ⋆ s368 ⋆ vk2 ⋆ sg2 ⋆ (sv ⋆ ro ⋆ fr)) := by ac_rfl

private theorem sep_a1_3 (c b vk1 sg1 h p t s8 s176 s368 vk2 sg2 frK : Mem 32 → Prop) :
    c ⋆ b ⋆ vk1 ⋆ sg1 ⋆ (h ⋆ p ⋆ t ⋆ s8 ⋆ s176 ⋆ s368 ⋆ vk2 ⋆ sg2 ⋆ frK) =
    p ⋆ (vk1 ⋆ vk2) ⋆ (sg1 ⋆ sg2) ⋆ (c ⋆ s8 ⋆ s176 ⋆ s368 ⋆ h ⋆ b ⋆ t ⋆ frK) := by ac_rfl

private theorem sep_a1_4 (p vk sg c s8 s176 s368 h b t frK : Mem 32 → Prop) :
    p ⋆ vk ⋆ sg ⋆ (c ⋆ s8 ⋆ s176 ⋆ s368 ⋆ h ⋆ b ⋆ t ⋆ frK) =
    p ⋆ (c ⋆ s8 ⋆ s176 ⋆ s368 ⋆ h ⋆ b ⋆ t ⋆ vk ⋆ sg ⋆ frK) := by ac_rfl

private theorem sep_a1_5 (c r368 s400 sg s8 vk1 vk2 s24 vk1' vk2' sv ro fr : Mem 32 → Prop) :
    c ⋆ (r368 ⋆ s400) ⋆ sg ⋆ (s8 ⋆ (vk1 ⋆ vk2) ⋆ s24 ⋆ (vk1' ⋆ vk2') ⋆ (sv ⋆ ro ⋆ fr)) =
    c ⋆ s8 ⋆ vk1 ⋆ vk2 ⋆ r368 ⋆ s400 ⋆ s24 ⋆ sv ⋆ vk1' ⋆ vk2' ⋆ sg ⋆ ro ⋆ fr := by ac_rfl

/-- **Segment A1 (`0x6001_2cfe..0x6001_2e06`, 85 insns + `memset` + `memcpy`s):**
Saves `ra, s0..s11` to `spF + 4140..4192`, resets COMBOHASH (`OPT2 := 4`), initializes the
168-byte `Sha512` struct with `(dom ++ [1, 0])? ++ R ++ pk`, clones it to `spF + 8..176`, and
copies `vk → spF + 176..368` and `sig → spF + 368..432`. -/
theorem vr_seg_a1_init (env : MmioEnv 32) {st : MmioState 32} {frame : Mem 32 → Prop}
    {spF pOut vkPtr sigPtr msgPtr ra : BitVec 32} {prehashed : Bool}
    {cal4W s8W s176W s368W s2416W sv0W axW ayW azW atW : Nat → BitVec 32}
    {pkB sigB : Nat → UInt8} {msg : List UInt8}
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_VERIFY_RAW)
    (hSp : st.mach.data.regs.get .sp = spF + 4192#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = vkPtr)
    (hA2 : st.mach.data.regs.get .a2 = sigPtr)
    (hA3 : st.mach.data.regs.get .a3 = if prehashed then 1#32 else 0#32)
    (hA4 : st.mach.data.regs.get .a4 = msgPtr)
    (hA5 : st.mach.data.regs.get .a5 = BitVec.ofNat 32 msg.length)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spF.toNat % 4 = 0) (hSpSr : InSramSpan spF 4192)
    (hCalAl : (spF + (-16#32)).toNat % 4 = 0) (hCalSr : InSramSpan (spF + (-16#32)) 16)
    (hVkNW : vkPtr.toNat + 192 < 2 ^ 32) (hSigNW : sigPtr.toNat + 64 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + (-16#32)) 4 cal4W).asSep ⋆
      (CryptoRegionV2.word (spF + 8#32) 42 s8W).asSep ⋆
      (CryptoRegionV2.word (spF + 176#32) 48 s176W).asSep ⋆
      (CryptoRegionV2.word (spF + 368#32) 16 s368W).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 42 s2416W).asSep ⋆
      (CryptoRegionV2.word (spF + 4140#32) 13 sv0W).asSep ⋆
      (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
      ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame) :
    let pos0 := if prehashed then 98 else 64
    let prefL := vrSha512Prefix prehashed ((List.range 32).map sigB) ((List.range 32).map pkB)
    let buf0 : Nat → UInt8 := fun i => if i < pos0 then prefL.getD i 0 else 0
    let pad7 := s2416W 7
    let tail7 : Nat → UInt8 := fun i => wordBytes s2416W (161 + i)
    let rf0 := st.mach.data.regs
    let svW : Nat → BitVec 32 := fun i =>
      match i with
      | 0 => rf0.get .s11 | 1 => rf0.get .s10 | 2 => rf0.get .s9 | 3 => rf0.get .s8
      | 4 => rf0.get .s7 | 5 => rf0.get .s6 | 6 => rf0.get .s5 | 7 => rf0.get .s4
      | 8 => rf0.get .s3 | 9 => rf0.get .s2 | 10 => rf0.get .s1 | 11 => rf0.get .s0
      | 12 => ra | _ => sv0W i
    ∃ (k : Nat) (s1 : MmioState 32) (cal4W' : Nat → BitVec 32),
      Boot0Steps env k st s1 ∧
      s1.mmioLog = .write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 :: st.mmioLog ∧
      s1.mach.pc = pc64 0x60012e06#32 ∧ s1.mach.data.regs.get .sp = spF ∧
      s1.mach.data.regs.get .s2 = pOut ∧ s1.mach.data.regs.get .s3 = spF + 2448#32 ∧
      s1.mach.data.regs.get .s4 = msgPtr ∧
      s1.mach.data.regs.get .s6 = BitVec.ofNat 32 msg.length ∧
      s1.mach.data.regs.get .s7 = spF + 2416#32 ∧
      Bao1xMmioMemLayout s1.mach.data.dmem ∧
      (s1.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-16#32)) 4 cal4W').asSep ⋆
        vrSha512StateSep (spF + 8#32) 0 pad7 buf0 pos0 tail7 ⋆
        (CryptoRegionV2.byte (spF + 176#32) 32 pkB).asSep ⋆
        ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
        (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
        (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
        vrSha512StateSep (spF + 2416#32) 0 pad7 buf0 pos0 tail7 ⋆
        (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
        (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
        ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame) := by
  intro pos0 prefL buf0 pad7 tail7 rf0 svW
  have hT := chk_a1; have hSpNW := inSramSpan_noWrap hSpSr
  have hCalSp : (spF + (-16#32)) + 16#32 = spF := by rw [BitVec.add_assoc]; simp
  let fr1 := (CryptoRegionV2.word (spF + 8#32) 42 s8W).asSep ⋆
    (CryptoRegionV2.word (spF + 176#32) 48 s176W).asSep ⋆
    (CryptoRegionV2.word (spF + 368#32) 16 s368W).asSep ⋆
    (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
    ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
    (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame
  obtain ⟨kD, sD, calD, hBD, hLD, hPD, hSpD, hCalD, hLyD, hMD⟩ :=
    vr_seg_a1_part1 env (frame := fr1) hLay hPc hSp hA0 hA1 hA2 hA3 hA4 hA5 hRa hSpAl hSpSr hCalAl
      hCalSr (sep_rw (sep_a1_1 _ _ _ _ _ _ _ _ _ _ _) hMem)
  have hDS1 : sD.mach.data.regs.get .s1 = BitVec.ofNat 32 (if prehashed then 34 else 0) :=
    congrArg CalleeRegs.s1 hCalD
  have hDS2 : sD.mach.data.regs.get .s2 = pOut := congrArg CalleeRegs.s2 hCalD
  have hDS3 : sD.mach.data.regs.get .s3 = spF + 2448#32 := congrArg CalleeRegs.s3 hCalD
  have hDS4 : sD.mach.data.regs.get .s4 = msgPtr := congrArg CalleeRegs.s4 hCalD
  have hDS5 : sD.mach.data.regs.get .s5 = sigPtr := congrArg CalleeRegs.s5 hCalD
  have hDS6 : sD.mach.data.regs.get .s6 = BitVec.ofNat 32 msg.length := congrArg CalleeRegs.s6 hCalD
  have hDS7 : sD.mach.data.regs.get .s7 = spF + 2416#32 := congrArg CalleeRegs.s7 hCalD
  have hDS8 : sD.mach.data.regs.get .s8 = vkPtr := congrArg CalleeRegs.s8 hCalD
  have hSigSp := byteRegionV2_split_at sigPtr 32 32 sigB (by decide)
  let frKeep := (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
    (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame
  let frP2 := (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.word (spF + 8#32) 42 s8W).asSep ⋆
    (CryptoRegionV2.word (spF + 176#32) 48 s176W).asSep ⋆
    (CryptoRegionV2.word (spF + 368#32) 16 s368W).asSep ⋆
    ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
    (CryptoRegionV2.byte (sigPtr + 32#32) 32 (fun i => sigB (32 + i))).asSep ⋆ frKeep
  obtain ⟨kP, sP, calP, hBP, hLP, hPP, hSpP, hCalP, hLyP, hMP⟩ :=
    vr_seg_a1_part2 env (frame := frP2) hLyD hPD hSpD hDS1 hDS3 hDS5 hDS8 hSpSr hCalAl hCalSr
      (by omega) (by omega)
      (by dsimp only [fr1] at hMD; rw [hSigSp] at hMD
          exact sep_rw (sep_a1_2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hMD)
  -- Store `pos0` at `s7 + 160` + clone hasher (`2416 → 8`, 168B) + copy `vk` (192B) & `sig` (64B)
  let rfP := sP.mach.data.regs
  have hPS1 : rfP.get .s1 = BitVec.ofNat 32 (if prehashed then 34 else 0) :=
    (calS1' hCalP).trans hDS1
  have hPS7 : rfP.get .s7 = spF + 2416#32 := (calS7' hCalP).trans hDS7
  let rP := mkCryptoRegsV2 rfP [(.s7, .ptr 0 (spF + 2576#32) (-160#32))]
  have hAgP : rP.agrees ⟨.byte (spF + 2576#32) 1 (fun _ => 0), .empty, .empty, .empty, .empty,
      .empty⟩ rfP := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [hPS7, BitVec.add_assoc]; simp, rfl⟩
  let pos1B : Nat → UInt8 := fun j =>
    if j == 0 then UInt8.ofBitVec ((rfP.X9 + 64#32).setWidth 8) else 0
  have hPos1Eq : ∀ i < 1, pos1B i = UInt8.ofNat pos0 := fun i hi => by
    have hi0 : i = 0 := by omega
    subst hi0; dsimp only [pos1B]; rw [show rfP.X9 = _ from hPS1]; cases prehashed <;> decide
  let vkBytes : Nat → UInt8 := fun i =>
    if i < 32 then pkB i else if i < 72 then wordBytes axW (i - 32)
    else if i < 112 then wordBytes ayW (i - 72) else if i < 152 then wordBytes azW (i - 112)
    else wordBytes atW (i - 152)
  let frSt1 := (CryptoRegionV2.word (spF + (-16#32)) 4 calP).asSep ⋆
    (CryptoRegionV2.word (spF + 8#32) 42 s8W).asSep ⋆
    (CryptoRegionV2.word (spF + 176#32) 48 s176W).asSep ⋆
    (CryptoRegionV2.word (spF + 368#32) 16 s368W).asSep ⋆
    (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2448#32) 128 buf0).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.byte vkPtr 192 vkBytes).asSep ⋆
    (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frKeep
  have hSr2576 := inSramSpan_sub_vr hSpSr (off := 2576) (len := 1) (by decide)
  obtain ⟨sC0, hBC0, hLC0, hPC0, hMC0, hLyC0, hA0_C0, hA1_C0, hA2_C0, _, _, _, _, _, _, hRaC0,
    hSpC0, hCalC0⟩ :=
    symV2W_mk1_snap env tr_a_cpSt1 hT.2.2.2.2.2.2.2.2.1
      (r0 := .byte (spF + 2576#32) 1 (fun _ => 0)) (r1 := .byte (spF + 2576#32) 1 pos1B)
      (frame := frSt1) PC_MEMCPY
      { rfAluSnap rfP with
        a0 := rfP.X2 + 8#32, a1 := rfP.X2 + 2047#32 + 369#32, a2 := 168#32, ra := 0x60012de6#32,
        cal := { rfCalleeRegs rfP with s7 := (spF + 2576#32) + (-160#32) } }
      hPP hAgP (Nat.le_of_lt (inSramSpan_noWrap hSr2576))
      (by have hMP2 : sP.mach.data.dmem =⋆
              (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => 0)).asSep ⋆
              ((CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
               ExtPointRegion (vkPtr + 32#32) axW ayW azW atW) ⋆
              ((CryptoRegionV2.byte sigPtr 32 sigB).asSep ⋆
               (CryptoRegionV2.byte (sigPtr + 32#32) 32 (fun i => sigB (32 + i))).asSep) ⋆
              ((CryptoRegionV2.word (spF + (-16#32)) 4 calP).asSep ⋆
               (CryptoRegionV2.word (spF + 8#32) 42 s8W).asSep ⋆
               (CryptoRegionV2.word (spF + 176#32) 48 s176W).asSep ⋆
               (CryptoRegionV2.word (spF + 368#32) 16 s368W).asSep ⋆
               (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
               (CryptoRegionV2.byte (spF + 2448#32) 128 buf0).asSep ⋆
               (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆ frKeep) :=
            sep_rw (sep_a1_3 _ _ _ _ _ _ _ _ _ _ _ _ _) hMP
          rw [vk_byte192_eq vkPtr pkB axW ayW azW atW, ← hSigSp] at hMP2
          exact sep_rw (sep_a1_4 _ _ _ _ _ _ _ _ _ _ _) hMP2)
      hSr2576 hLyP rfl
  rw [byteRegionV2_congr (spF + 2576#32) 1 pos1B (fun _ => UInt8.ofNat pos0) hPos1Eq] at hMC0
  let frMc1 := (CryptoRegionV2.word (spF + 176#32) 48 s176W).asSep ⋆
    (CryptoRegionV2.word (spF + 368#32) 16 s368W).asSep ⋆
    (CryptoRegionV2.byte vkPtr 192 vkBytes).asSep ⋆
    (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frKeep
  have hSha2416 :
      (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW 0 pad7)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2448#32) 128 buf0).asSep ⋆
      (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat pos0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep =
      vrSha512StateSep (spF + 2416#32) 0 pad7 buf0 pos0 tail7 := by
    unfold vrSha512StateSep
    rw [BitVec.add_assoc spF 2416#32 32#32, BitVec.add_assoc spF 2416#32 160#32,
        BitVec.add_assoc spF 2416#32 161#32]; rfl
  have hMSt1 : sC0.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + (-16#32)) 4 calP).asSep ⋆
      (CryptoRegionV2.byte (spF + 8#32) 168 (wordBytes s8W)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2416#32) 168 (vrSha512Bytes 0 pad7 buf0 pos0 tail7)).asSep ⋆
      frMc1 := by
    rw [← vrSha512StateSep_eq_byte168, ← hSha2416, ← wordRegionV2_eq_byteRegionV2 (spF + 8#32) 42]
    exact sep_rw (by dsimp only [frSt1, frMc1]; ac_rfl) hMC0
  obtain ⟨kC1, sC1, calC1, hBC1, hLC1, hPC1, hSpC1, hCalC1f, hLyC1, hMC1⟩ :=
    bao1xBoot0_memcpy_any env sC0 frMc1 (spF + (-16#32)) (spF + 8#32) (spF + 2416#32)
      0x60012de6#32 168 calP (wordBytes s8W) (vrSha512Bytes 0 pad7 buf0 pos0 tail7) hLyC0 hPC0
      (by rw [hSpC0.trans hSpP, hCalSp])
      (by rw [hA0_C0]; change rfP.get .sp + 8#32 = _; rw [hSpP])
      (by rw [hA1_C0]; change rfP.get .sp + 2047#32 + 369#32 = _
          rw [hSpP, BitVec.add_assoc]; rfl)
      hA2_C0 hRaC0 (by decide) hCalAl hCalSr
      (inSramSpan_sub_vr hSpSr (off := 8) (len := 168) (by decide))
      (by rw [bv32_add_ofNat_toNat_vr (k := 2416) (by omega)]; omega) hMSt1
  let rfC1 := sC1.mach.data.regs
  have hCalC1 : rfCalleeRegs rfC1 = rfCalleeRegs rfP := by
    rw [calleeRegs_of_forall hCalC1f, hCalC0]
    have h7 : (spF + 2576#32) + (-160#32) = (rfCalleeRegs rfP).s7 := by
      change _ = rfP.get .s7; rw [hPS7, BitVec.add_assoc]; simp
    rw [h7]
  obtain ⟨sV0, hBV0, hLV0, hPV0, hDV0, hLyV0, hA0_V0, hA1_V0, hA2_V0, _, _, _, _, _, _, hRaV0,
    hSpV0, hCalV0⟩ :=
    symV2W_alu_snap env tr_a_cpVk hT.2.2.2.2.2.2.2.2.2.1 rfl PC_MEMCPY
      { rfAluSnap rfC1 with
        a0 := rfC1.X2 + 176#32, a1 := 0#32 + rfC1.X24, a2 := 192#32, ra := 0x60012df6#32 }
      hPC1 hLyC1 rfl
  let frMcVk :=
    (CryptoRegionV2.byte (spF + 8#32) 168 (vrSha512Bytes 0 pad7 buf0 pos0 tail7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2416#32) 168 (vrSha512Bytes 0 pad7 buf0 pos0 tail7)).asSep ⋆
    (CryptoRegionV2.word (spF + 368#32) 16 s368W).asSep ⋆
    (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frKeep
  obtain ⟨kV, sV, calV, hBV, hLV, hPV, hSpV, hCalVf, hLyV, hMV⟩ :=
    bao1xBoot0_memcpy_any env sV0 frMcVk (spF + (-16#32)) (spF + 176#32) vkPtr 0x60012df6#32 192
      calC1 (wordBytes s176W) vkBytes hLyV0 hPV0 (hSpV0.trans hSpC1)
      (by rw [hA0_V0]; change rfC1.get .sp + 176#32 = _; rw [hSpC1, hCalSp])
      (by rw [hA1_V0]; change 0#32 + rfC1.get .s8 = _; rw [BitVec.zero_add]
          exact (calS8' hCalC1).trans ((calS8' hCalP).trans hDS8))
      hA2_V0 hRaV0 (by decide) hCalAl hCalSr
      (inSramSpan_sub_vr hSpSr (off := 176) (len := 192) (by decide)) hVkNW
      (by rw [hDV0]; dsimp only [frMc1] at hMC1
          rw [wordRegionV2_eq_byteRegionV2 (spF + 176#32) 48 s176W] at hMC1
          exact sep_rw (by dsimp only [frMcVk]; ac_rfl) hMC1)
  let rfV := sV.mach.data.regs
  have hCalV : rfCalleeRegs rfV = rfCalleeRegs rfP :=
    (calleeRegs_of_forall hCalVf).trans (hCalV0.trans hCalC1)
  obtain ⟨sG0, hBG0, hLG0, hPG0, hDG0, hLyG0, hA0_G0, hA1_G0, hA2_G0, _, _, _, _, _, _, hRaG0,
    hSpG0, hCalG0⟩ :=
    symV2W_alu_snap env tr_a_cpSig hT.2.2.2.2.2.2.2.2.2.2.1 rfl PC_MEMCPY
      { rfAluSnap rfV with
        a0 := rfV.X2 + 368#32, a1 := 0#32 + rfV.X21, a2 := 64#32, ra := 0x60012e06#32 }
      hPV hLyV rfl
  let frMcSig :=
    (CryptoRegionV2.byte (spF + 8#32) 168 (vrSha512Bytes 0 pad7 buf0 pos0 tail7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 176#32) 192 vkBytes).asSep ⋆
    (CryptoRegionV2.byte (spF + 2416#32) 168 (vrSha512Bytes 0 pad7 buf0 pos0 tail7)).asSep ⋆
    (CryptoRegionV2.byte vkPtr 192 vkBytes).asSep ⋆ frKeep
  obtain ⟨kG, sG, calG, hBG, hLG, hPG, hSpG, hCalGf, hLyG, hMG⟩ :=
    bao1xBoot0_memcpy_any env sG0 frMcSig (spF + (-16#32)) (spF + 368#32) sigPtr 0x60012e06#32 64
      calV (wordBytes s368W) sigB hLyG0 hPG0 (hSpG0.trans hSpV)
      (by rw [hA0_G0]; change rfV.get .sp + 368#32 = _; rw [hSpV, hCalSp])
      (by rw [hA1_G0]; change 0#32 + rfV.get .s5 = _; rw [BitVec.zero_add]
          exact (calS5' hCalV).trans ((calS5' hCalP).trans hDS5))
      hA2_G0 hRaG0 (by decide) hCalAl hCalSr
      (inSramSpan_sub_vr hSpSr (off := 368) (len := 64) (by decide)) hSigNW
      (by rw [hDG0]; dsimp only [frMcVk] at hMV
          rw [wordRegionV2_eq_byteRegionV2 (spF + 368#32) 16 s368W] at hMV
          exact sep_rw (by dsimp only [frMcSig]; ac_rfl) hMV)
  have hCalG : rfCalleeRegs sG.mach.data.regs = rfCalleeRegs rfP :=
    (calleeRegs_of_forall hCalGf).trans (hCalG0.trans hCalV)
  have hSp368 : (CryptoRegionV2.byte (spF + 368#32) 64 sigB).asSep =
      (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
      (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep := by
    have h := byteRegionV2_split_at (spF + 368#32) 32 32 sigB (by decide)
    rw [BitVec.add_assoc, show (368#32 : BitVec 32) + 32#32 = 400#32 from rfl] at h
    rw [show (64 : Nat) = 32 + 32 from rfl, h, wordRegionV2_leBytesToWord_eq_byte (spF + 368#32) 8]
  refine ⟨_, sG, calG,
    ((((hBD.trans hBP).trans (hBC0.trans hBC1)).trans (hBV0.trans hBV)).trans (hBG0.trans hBG)),
    by rw [hLG, hLG0, hLV, hLV0, hLC1, hLC0, hLP, hLD],
    hPG, hSpG.trans hCalSp,
    (calS2' hCalG).trans ((calS2' hCalP).trans hDS2),
    (calS3' hCalG).trans ((calS3' hCalP).trans hDS3),
    (calS4' hCalG).trans ((calS4' hCalP).trans hDS4),
    (calS6' hCalG).trans ((calS6' hCalP).trans hDS6),
    (calS7' hCalG).trans hPS7, hLyG, ?_⟩
  rw [hSp368] at hMG; dsimp only [frMcSig, frKeep] at hMG
  rw [← vrSha512StateSep_eq_byte168, ← vrSha512StateSep_eq_byte168,
      ← vk_byte192_eq (spF + 176#32) pkB axW ayW azW atW,
      ← vk_byte192_eq vkPtr pkB axW ayW azW atW,
      BitVec.add_assoc spF 176#32 32#32, show (176#32 : BitVec 32) + 32#32 = 208#32 from rfl]
    at hMG
  exact sep_rw (sep_a1_5 _ _ _ _ _ _ _ _ _ _ _ _ _) hMG

end -- public section

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.vr_seg_a1_init'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vr_seg_a1_init

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
