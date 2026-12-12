/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepSegA3a

/-!
# `VerifyingKey::verify_raw` Segments A3–A4 & Full Segment A (`0x6001_2cfe..0x6001_311a`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepSegA3`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proof of the second half and full composition of
`VerifyingKey::verify_raw` Segment A (`0x6001_2cfe..0x6001_311a`, ALL 323 instructions) directly
over `Boot0Steps` on `bao1x-boot0.img`:
1. `vr_seg_a3_finalize` (`0x6001_2eee..0x6001_30ca`, insns `163..298`): 3× `memset(64)`, 53-insn
   `sha512BitLenBswap`, `0x80` delimiter + conditional zero-pad, 1-block (`pos < 112`) vs 2-block
   (`112 ≤ pos`) `COMBOHASH` padding compression matching `Sha512.Spec.sha512Pad`.
2. `vr_seg_a4_digest` (`0x6001_30ca..0x6001_311a`, insns `299..322`): calls
   `bao1xBoot0_memcpy_m0_to_sram_64` reading the 64-byte digest from `0x4002_0600..0x4002_063c`
   in strictly ascending `+0, +4, ..., +60` word order, then copies `spF+880 → spF+624 → spF+3976`
   with `s1 = spF+3976`.
3. `bao1xBoot0_verify_raw_seg_a_correct` (`0x6001_2cfe..0x6001_311a`, ALL 323 insns): end-to-end
   Segment A theorem emitting exact ordered M0 MMIO events (`OPT2 := 4`, `sha512Pad challenge`
   compress writes, and 16 ascending digest reads `hW`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

/-! ## 1. Certified Segment A3–A4 Traces & Pure SHA-512 Padding Helpers -/

private abbrev SegA3Trace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_a_fin2C1 : SegA3Trace := [
  (0x6001300c#32, 4, .LW .s5 ⟨.s7, (.int64 24)⟩), (0x60013010#32, 2, .ADDI .a2 .x0 (.int64 1)),
  (0x60013012#32, 2, .ADD .a0 .x0 .s5), (0x60013014#32, 2, .ADD .a1 .x0 .s3),
  (0x60013016#32, 4, .AUIPC .ra (.int64 1)), (0x6001301a#32, 4, .JALR .ra .ra (.int64 (-756)))]
private noncomputable def tr_a_fin2Ms : SegA3Trace := [
  (0x6001301e#32, 4, .ADDI .a0 .sp (.int64 1136)), (0x60013022#32, 4, .ADDI .a2 .x0 (.int64 112)),
  (0x60013026#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x60013028#32, 4, .AUIPC .ra (.int64 1)),
  (0x6001302c#32, 4, .JALR .ra .ra (.int64 (-556)))]
private noncomputable def tr_a_fin2LenA : SegA3Trace := [
  (0x60013030#32, 4, .SRLI .a6 .s8 24), (0x60013034#32, 4, .SRLI .a1 .s8 16),
  (0x60013038#32, 4, .SRLI .a2 .s8 8), (0x6001303c#32, 4, .SRLI .a7 .s0 24),
  (0x60013040#32, 4, .SRLI .a4 .s0 16), (0x60013044#32, 4, .SRLI .a5 .s0 8),
  (0x60013048#32, 4, .SRLI .t0 .s6 24), (0x6001304c#32, 4, .SRLI .a0 .s6 16),
  (0x60013050#32, 4, .SRLI .a3 .s6 8), (0x60013054#32, 4, .SRLI .s1 .s4 24)]
private noncomputable def tr_a_fin2LenB1 : SegA3Trace := [
  (0x60013058#32, 4, .SB .s8 ⟨.sp, .int64 1260⟩), (0x6001305c#32, 4, .SB .a2 ⟨.sp, .int64 1261⟩),
  (0x60013060#32, 4, .SB .a1 ⟨.sp, .int64 1262⟩), (0x60013064#32, 4, .SB .a6 ⟨.sp, .int64 1263⟩),
  (0x60013068#32, 4, .SRLI .a1 .s4 16), (0x6001306c#32, 4, .SB .s0 ⟨.sp, .int64 1256⟩),
  (0x60013070#32, 4, .SB .a5 ⟨.sp, .int64 1257⟩), (0x60013074#32, 4, .SB .a4 ⟨.sp, .int64 1258⟩),
  (0x60013078#32, 4, .SB .a7 ⟨.sp, .int64 1259⟩), (0x6001307c#32, 4, .SRLI .a2 .s4 8)]
private noncomputable def tr_a_fin2LenB2 : SegA3Trace := [
  (0x60013080#32, 4, .SB .s6 ⟨.sp, .int64 1252⟩), (0x60013084#32, 4, .SB .a3 ⟨.sp, .int64 1253⟩),
  (0x60013088#32, 4, .SB .a0 ⟨.sp, .int64 1254⟩), (0x6001308c#32, 4, .SB .t0 ⟨.sp, .int64 1255⟩),
  (0x60013090#32, 4, .SB .s4 ⟨.sp, .int64 1248⟩), (0x60013094#32, 4, .SB .a2 ⟨.sp, .int64 1249⟩),
  (0x60013098#32, 4, .SB .a1 ⟨.sp, .int64 1250⟩), (0x6001309c#32, 4, .SB .s1 ⟨.sp, .int64 1251⟩),
  (0x600130a0#32, 4, .ADDI .a1 .sp (.int64 1136)), (0x600130a4#32, 2, .ADDI .a2 .x0 (.int64 1)),
  (0x600130a6#32, 2, .ADD .a0 .x0 .s5), (0x600130a8#32, 2, .JAL .x0 (.int64 26))]
private noncomputable def tr_a_fin1Lw : SegA3Trace := [
  (0x600130aa#32, 4, .LW .a0 ⟨.s7, (.int64 24)⟩)]
private noncomputable def tr_a_fin1Sw : SegA3Trace := [
  (0x600130ae#32, 4, .SW .s4 ⟨.s7, (.int64 144)⟩), (0x600130b2#32, 4, .SW .s6 ⟨.s7, (.int64 148)⟩),
  (0x600130b6#32, 4, .SW .s0 ⟨.s7, (.int64 152)⟩), (0x600130ba#32, 4, .SW .s8 ⟨.s7, (.int64 156)⟩),
  (0x600130be#32, 2, .ADDI .a2 .x0 (.int64 1)), (0x600130c0#32, 2, .ADD .a1 .x0 .s3)]
private noncomputable def tr_a_finCall : SegA3Trace := [
  (0x600130c2#32, 4, .AUIPC .ra (.int64 1)), (0x600130c6#32, 4, .JALR .ra .ra (.int64 (-928)))]
private noncomputable def tr_a_digLw : SegA3Trace := [
  (0x600130ca#32, 4, .LW .a2 ⟨.s7, (.int64 4)⟩)]
private noncomputable def tr_a_digSb : SegA3Trace := [
  (0x600130ce#32, 4, .SB .x0 ⟨.s7, (.int64 160)⟩)]
private noncomputable def tr_a_dig1 : SegA3Trace := [
  (0x600130d4#32, 2, .ADDI .a0 .x0 (.int64 8))]
private noncomputable def tr_a_digCp0 : SegA3Trace := [
  (0x600130da#32, 2, .ADDI .a2 .x0 (.int64 8)), (0x600130dc#32, 4, .LW .a1 ⟨.s7, (.int64 0)⟩),
  (0x600130e0#32, 2, .SLLI .a2 .a2 3), (0x600130e2#32, 2, .ADDI .a0 .sp (.int64 880)),
  (0x600130e4#32, 4, .AUIPC .ra (.int64 1)), (0x600130e8#32, 4, .JALR .ra .ra (.int64 (-752)))]
private noncomputable def tr_a_digCp1 : SegA3Trace := [
  (0x600130ec#32, 2, .ADDI .a0 .sp (.int64 624)), (0x600130ee#32, 2, .ADDI .a1 .sp (.int64 880)),
  (0x600130f0#32, 4, .ADDI .a2 .x0 (.int64 64)), (0x600130f4#32, 4, .AUIPC .ra (.int64 1)),
  (0x600130f8#32, 4, .JALR .ra .ra (.int64 (-768)))]
private noncomputable def tr_a_digCp2 : SegA3Trace := [
  (0x600130fc#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x60013100#32, 4, .ADDI .a0 .a0 (.int64 1929)),
  (0x60013104#32, 2, .ADDI .a1 .sp (.int64 624)), (0x60013106#32, 4, .ADDI .a2 .x0 (.int64 64)),
  (0x6001310a#32, 4, .ADDI .s1 .sp (.int64 2047)), (0x6001310e#32, 4, .ADDI .s1 .s1 (.int64 1929)),
  (0x60013112#32, 4, .AUIPC .ra (.int64 1)), (0x60013116#32, 4, .JALR .ra .ra (.int64 (-798)))]

private theorem chk_a3b :
    boot0CheckTrace tr_a_fin2C1 ∧ boot0CheckTrace tr_a_fin2Ms ∧ boot0CheckTrace tr_a_fin2LenA ∧
    boot0CheckTrace tr_a_fin2LenB1 ∧ boot0CheckTrace tr_a_fin2LenB2 ∧
    boot0CheckTrace tr_a_fin1Lw ∧ boot0CheckTrace tr_a_fin1Sw ∧
    boot0CheckTrace tr_a_finCall := by decide

private theorem chk_a4 :
    boot0CheckTrace tr_a_digLw ∧ boot0CheckTrace tr_a_digSb ∧ boot0CheckTrace tr_a_dig1 ∧
    boot0CheckTrace tr_a_digCp0 ∧ boot0CheckTrace tr_a_digCp1 ∧ boot0CheckTrace tr_a_digCp2 ∧
    boot0FetchDecode 0x600130d2#32 = some (2, ⟨.BEQ .a2 .x0 (.int64 26)⟩) ∧
    boot0FetchDecode 0x600130d6#32 = some (4, ⟨.BLTU .a2 .a0 (.int64 6)⟩) := by decide

/-! ## 2. Segment A3 Two-Block Finalize Path (`0x6001_300c..0x6001_30ca`) -/

private theorem vr_seg_a3_two_block (env : MmioEnv 32) (cc : Sha512CompressBlocksContract env)
    {sZ : MmioState 32} {frKeep : Mem 32 → Prop}
    {spF pOut : BitVec 32} {blocks posF : Nat} {pad7 s4v s6v s0v s8v : BitVec 32}
    {cal16W : Nat → BitVec 32} {bufPad tail7 s1136B : Nat → UInt8}
    {pad1 pad2 len16 : List UInt8}
    (hLyZ : Bao1xMmioMemLayout sZ.mach.data.dmem) (hLive : vrCombohashDoneLiveness env)
    (hPZ : sZ.mach.pc = pc64 0x6001300c#32)
    (hSpZ : sZ.mach.data.regs.get .sp = spF) (hS0Z : sZ.mach.data.regs.get .s0 = s0v)
    (hS2Z : sZ.mach.data.regs.get .s2 = pOut) (hS3Z : sZ.mach.data.regs.get .s3 = spF + 2448#32)
    (hS4Z : sZ.mach.data.regs.get .s4 = s4v) (hS6Z : sZ.mach.data.regs.get .s6 = s6v)
    (hS7Z : sZ.mach.data.regs.get .s7 = spF + 2416#32) (hS8Z : sZ.mach.data.regs.get .s8 = s8v)
    (hSpAl : spF.toNat % 4 = 0) (hSpSr : InSramSpan spF 4192)
    (hCalAl : (spF + (-64#32)).toNat % 4 = 0) (hCalSr : InSramSpan (spF + (-64#32)) 64)
    (hLen16Eq : u32ToBytesLE s4v ++ u32ToBytesLE s6v ++ u32ToBytesLE s0v ++ u32ToBytesLE s8v =
      len16)
    (hP1Len : pad1.length = 128) (hP2Len : pad2.length = 128)
    (hPad2 : pad2 = List.replicate 112 0 ++ len16)
    (hBufPadEq : (CryptoRegionV2.byte (spF + 2448#32) 128 bufPad).asSep =
      Eq (pad1.At (spF + 2448#32)))
    (hMZ : sZ.mach.data.dmem =⋆
      vrSha512StateSep (spF + 2416#32) blocks pad7 bufPad posF tail7 ⋆
      (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
      (CryptoRegionV2.byte (spF + 1136#32) 128 s1136B).asSep ⋆ frKeep) :
    ∃ (k : Nat) (sE : MmioState 32) (cal16E : Nat → BitVec 32)
      (pfx1 pfx2 : List (MmioEvent 32)),
      Boot0Steps env k sZ sE ∧ sE.mmioLog = (pfx2 ++ pfx1) ++ sZ.mmioLog ∧
      HasOrderedMmio pfx1 (vrCombohashPrefixWrites pad1) ∧
      HasOrderedMmio pfx2 (vrCombohashPrefixWrites pad2) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfx1 → a = 0x4002_b00c#32) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfx2 → a = 0x4002_b00c#32) ∧
      MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ∉ pfx1 ∧
      MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ∉ pfx2 ∧
      sE.mach.pc = pc64 0x600130ca#32 ∧ sE.mach.data.regs.get .sp = spF ∧
      sE.mach.data.regs.get .s2 = pOut ∧ sE.mach.data.regs.get .s7 = spF + 2416#32 ∧
      Bao1xMmioMemLayout sE.mach.data.dmem ∧
      (sE.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 cal16E).asSep ⋆
        vrSha512StateSep (spF + 2416#32) blocks pad7 bufPad posF tail7 ⋆
        (CryptoRegionV2.byte (spF + 1136#32) 128 (fun i => pad2.getD i 0)).asSep ⋆ frKeep) := by
  have hT := chk_a3b; have hSpNW := inSramSpan_noWrap hSpSr
  have hCal16Sp : (spF + (-64#32)) + 64#32 = spF := by rw [BitVec.add_assoc]; simp
  have hSha2416 :
      vrSha512StateSep (spF + 2416#32) blocks pad7 bufPad posF tail7 =
      (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2448#32) 128 bufPad).asSep ⋆
      (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep := by
    unfold vrSha512StateSep
    rw [BitVec.add_assoc spF 2416#32 32#32, BitVec.add_assoc spF 2416#32 160#32,
        BitVec.add_assoc spF 2416#32 161#32]; rfl
  have hHdrSr := inSramSpan_sub_vr hSpSr (off := 2416) (len := 32) (by decide)
  have hHdrV : (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).Valid :=
    ⟨bv32_al_off_vr hSpSr hSpAl (by decide) (by decide), Nat.le_of_lt (inSramSpan_noWrap hHdrSr)⟩
  -- Block 1: `tr_a_fin2C1` + `cc.run(pad1)`
  let rfZ := sZ.mach.data.regs
  let rZ := mkCryptoRegsV2 rfZ [(.s7, .ptr 0 (spF + 2416#32) 0#32)]
  have hAgZ : rZ.agrees ⟨.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7), .empty, .empty,
      .empty, .empty, .empty⟩ rfZ := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [hS7Z, BitVec.add_zero], rfl⟩
  let fr2C1 := Eq (pad1.At (spF + 2448#32)) ⋆
    (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
    (CryptoRegionV2.byte (spF + 1136#32) 128 s1136B).asSep ⋆ frKeep
  obtain ⟨sA, hBA, hLA, hPA, hMA, hLyA, hA0A, hA1A, hA2A, _, _, _, _, _, _, hRaA, hSpA,
    hCalA⟩ :=
    symV2W_mk1_snap env tr_a_fin2C1 hT.1
      (r0 := .word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7))
      (r1 := .word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)) (frame := fr2C1)
      PC_COMBOHASH_SHA512_COMPRESS_BLOCKS
      { rfAluSnap rfZ with
        a0 := 0#32 + HW_COMBOHASH_BASE, a1 := 0#32 + rfZ.X19, a2 := 1#32, ra := 0x6001301e#32,
        cal := { rfCalleeRegs rfZ with s5 := HW_COMBOHASH_BASE, s7 := (spF + 2416#32) + 0#32 } }
      hPZ hAgZ hHdrV
      (by rw [hSha2416, hBufPadEq] at hMZ; exact sep_rw (by dsimp only [fr2C1]; ac_rfl) hMZ)
      hHdrSr hLyZ rfl
  let frCC1 := (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.byte (spF + 1136#32) 128 s1136B).asSep ⋆ frKeep
  obtain ⟨kB, sB, cal16B, pfx1, hBB, hLB, hOrd1, hRds1, hNoO1, hPB, hSpB, hCalBf, hLyB, hMB⟩ :=
    cc.run sA frCC1 (spF + (-64#32)) (spF + 2448#32) 0x6001301e#32 1 cal16W pad1 hLyA hLive hPA
      (by rw [hSpA]; change rfZ.get .sp = _; rw [hSpZ, hCal16Sp]) (by rw [hA0A, BitVec.zero_add])
      (by rw [hA1A]; change 0#32 + rfZ.get .s3 = _; rw [BitVec.zero_add]; exact hS3Z)
      hA2A hRaA (by decide) (by decide) hCalAl hCalSr
      (bv32_al_off_vr hSpSr hSpAl (by decide) (by decide))
      (by rw [bv32_add_ofNat_toNat_vr (k := 2448) (by omega)]; omega) hP1Len
      (sep_rw (by dsimp only [fr2C1, frCC1]; ac_rfl) hMA)
  -- `tr_a_fin2Ms` + `memset(spF + 1136, 0, 112)`
  let rfB := sB.mach.data.regs
  have hCalB := (calleeRegs_of_forall hCalBf).trans hCalA
  obtain ⟨sC0, hBC0, hLC0, hPC0, hDC0, hLyC0, hA0C0, hA1C0, hA2C0, _, _, _, _, _, _, hRaC0,
    hSpC0, hCalC0⟩ :=
    symV2W_alu_snap env tr_a_fin2Ms hT.2.1 rfl PC_MEMSET
      { rfAluSnap rfB with a0 := rfB.X2 + 1136#32, a1 := 0#32, a2 := 112#32, ra := 0x60013030#32 }
      hPB hLyB rfl
  have hSp1136 := byteRegionV2_split_at (spF + 1136#32) 112 16 s1136B (by decide)
  rw [show (112 + 16 : Nat) = 128 from rfl, BitVec.add_assoc,
      show (1136#32 : BitVec 32) + 112#32 = 1248#32 from rfl] at hSp1136
  let frMs2 := (CryptoRegionV2.word (spF + (-64#32)) 16 cal16B).asSep ⋆
    Eq (pad1.At (spF + 2448#32)) ⋆
    (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.byte (spF + 1248#32) 16 (fun i => s1136B (112 + i))).asSep ⋆ frKeep
  obtain ⟨kC, sC, hBC, hLC, hPC, hSpC, hCalCf, hLyC, hMC⟩ :=
    bao1xBoot0_memset_zero_any env sC0 frMs2 (spF + 1136#32) 0x60013030#32 112 s1136B hLyC0 hPC0
      (by rw [hA0C0]; change rfB.get .sp + 1136#32 = _; rw [hSpB, hCal16Sp])
      hA1C0 hA2C0 hRaC0 (by decide)
      (inSramSpan_sub_vr hSpSr (off := 1136) (len := 112) (by decide))
      (by rw [hDC0]; dsimp only [frCC1] at hMB; rw [hSp1136] at hMB
          exact sep_rw (by dsimp only [frMs2]; ac_rfl) hMB)
  -- `tr_a_fin2LenA` (10 pure ALU `SRLI`) + `tr_a_fin2LenB1`/`B2` (16 `SB` at `spF+1248..1263`)
  let rfC := sC.mach.data.regs
  have hCalC := (calleeRegs_of_forall hCalCf).trans (hCalC0.trans hCalB)
  obtain ⟨_, sD0, hBD0, hLD0, hPD0, hRD0, hDD0, hLyD0, hEqD0⟩ :=
    symV2W_alu env tr_a_fin2LenA hT.2.2.1 rfl (pc0 := 0x60013030#32) (cr0 := mkCryptoRegsV2 rfC [])
      (fun cs => (cs.pc, (cs.regs.get .a6).eval, (cs.regs.get .a1).eval, (cs.regs.get .a2).eval,
                  (cs.regs.get .a7).eval, (cs.regs.get .a4).eval, (cs.regs.get .a5).eval,
                  (cs.regs.get .t0).eval, (cs.regs.get .a0).eval, (cs.regs.get .a3).eval,
                  (cs.regs.get .sp).eval, getCalleeRegs cs.regs))
      (0x60013058#32, rfC.X24 >>> 24, rfC.X24 >>> 16, rfC.X24 >>> 8, rfC.X8 >>> 24,
        rfC.X8 >>> 16, rfC.X8 >>> 8, rfC.X22 >>> 24, rfC.X22 >>> 16, rfC.X22 >>> 8, rfC.X2,
        { rfCalleeRegs rfC with s1 := rfC.X20 >>> 24 })
      hPC (mkCryptoRegsV2_agrees _ _ _ (by simp)) hLyC rfl
  simp only [Prod.mk.injEq] at hEqD0
  rcases hEqD0 with ⟨eDP, eDa6, eDa1, eDa2, eDa7, eDa4, eDa5, eDt0, eDa0, eDa3, eDsp, eDcal⟩
  let rfD0 := sD0.mach.data.regs
  let rD0 := mkCryptoRegsV2 rfD0 [(.sp, .ptr 0 (spF + 1248#32) (-1248#32))]
  have hSpD0 : rfD0.get .sp = spF :=
    ((hRD0 .sp).1.trans eDsp).trans (hSpC.trans (hSpC0.trans (hSpB.trans hCal16Sp)))
  have hAgD0 : rD0.agrees ⟨.byte (spF + 1248#32) 16 (fun i => s1136B (112 + i)), .empty, .empty,
      .empty, .empty, .empty⟩ rfD0 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [hSpD0, BitVec.add_assoc]; simp, rfl⟩
  let b16Half : Nat → UInt8 := fun j =>
    if j == 11 then UInt8.ofBitVec (rfD0.X17.setWidth 8)
    else if j == 10 then UInt8.ofBitVec (rfD0.X14.setWidth 8)
    else if j == 9 then UInt8.ofBitVec (rfD0.X15.setWidth 8)
    else if j == 8 then UInt8.ofBitVec (rfD0.X8.setWidth 8)
    else if j == 15 then UInt8.ofBitVec (rfD0.X16.setWidth 8)
    else if j == 14 then UInt8.ofBitVec (rfD0.X11.setWidth 8)
    else if j == 13 then UInt8.ofBitVec (rfD0.X12.setWidth 8)
    else if j == 12 then UInt8.ofBitVec (rfD0.X24.setWidth 8)
    else s1136B (112 + j)
  let frLenB := (CryptoRegionV2.byte (spF + 1136#32) 112 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.word (spF + (-64#32)) 16 cal16B).asSep ⋆
    Eq (pad1.At (spF + 2448#32)) ⋆
    (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆ frKeep
  have hSr1248 := inSramSpan_sub_vr hSpSr (off := 1248) (len := 16) (by decide)
  let mB1_0 : CryptoMemV2 :=
    ⟨.byte (spF + 1248#32) 16 (fun i => s1136B (112 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let mB1_1 : CryptoMemV2 :=
    ⟨.byte (spF + 1248#32) 16 b16Half, .empty, .empty, .empty, .empty, .empty⟩
  obtain ⟨_, sD1a, hBD1a, hLD1a, ⟨hPD1a, hRD1a, hMD1a⟩, _, hLyD1a, _, hEqB1⟩ :=
    symV2W_ckpt env (fun t => t == 0) tr_a_fin2LenB1 hT.2.2.2.1
      (cs0 := ⟨0x60013058#32, rD0, mB1_0⟩) (frame := frLenB)
      (fun cs => (cs.pc, cs.mem, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
                  (cs.regs.get .a2).eval, (cs.regs.get .a3).eval, (cs.regs.get .t0).eval,
                  (cs.regs.get .sp).eval, getCalleeRegs cs.regs))
      (0x60013080#32, mB1_1, rfD0.X10, rfD0.X20 >>> 16, rfD0.X20 >>> 8, rfD0.X13, rfD0.X5,
        (spF + 1248#32) + (-1248#32), rfCalleeRegs rfD0)
      ⟨hPD0.trans (congrArg pc64 eDP), hAgD0,
        cryptoMemV2_mk1_matches (Nat.le_of_lt (inSramSpan_noWrap hSr1248))
          (by rw [hDD0]; exact sep_rw (by dsimp only [frMs2, frLenB]; ac_rfl) hMC)⟩
      (inSramMask_mk0 hSr1248) hLyD0 rfl
  simp only [Prod.mk.injEq] at hEqB1
  rcases hEqB1 with ⟨eB1P, eB1M, eB1a0, eB1a1, eB1a2, eB1a3, eB1t0, eB1sp, eB1cal⟩
  have hA0D1a : sD1a.mach.data.regs.get .a0 = rfD0.X10 := (hRD1a .a0).1.trans eB1a0
  have hA1D1a : sD1a.mach.data.regs.get .a1 = rfD0.X20 >>> 16 := (hRD1a .a1).1.trans eB1a1
  have hA2D1a : sD1a.mach.data.regs.get .a2 = rfD0.X20 >>> 8 := (hRD1a .a2).1.trans eB1a2
  have hA3D1a : sD1a.mach.data.regs.get .a3 = rfD0.X13 := (hRD1a .a3).1.trans eB1a3
  have hD1aT0 : sD1a.mach.data.regs.get .t0 = rfD0.X5 := (hRD1a .t0).1.trans eB1t0
  have hSpD1a : sD1a.mach.data.regs.get .sp = (spF + 1248#32) + (-1248#32) :=
    (hRD1a .sp).1.trans eB1sp
  have hCalD1a : rfCalleeRegs sD1a.mach.data.regs = rfCalleeRegs rfD0 :=
    calleeRegs_rf_eq hRD1a eB1cal
  let rfD1a := sD1a.mach.data.regs
  let rD1a := mkCryptoRegsV2 rfD1a [(.sp, .ptr 0 (spF + 1248#32) (-1248#32))]
  have hAgD1a : rD1a.agrees ⟨.byte (spF + 1248#32) 16 b16Half, .empty, .empty, .empty, .empty,
      .empty⟩ rfD1a := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; exact hSpD1a, rfl⟩
  let b16Raw : Nat → UInt8 := fun j =>
    if j == 3 then UInt8.ofBitVec (rfD1a.X9.setWidth 8)
    else if j == 2 then UInt8.ofBitVec (rfD1a.X11.setWidth 8)
    else if j == 1 then UInt8.ofBitVec (rfD1a.X12.setWidth 8)
    else if j == 0 then UInt8.ofBitVec (rfD1a.X20.setWidth 8)
    else if j == 7 then UInt8.ofBitVec (rfD1a.X5.setWidth 8)
    else if j == 6 then UInt8.ofBitVec (rfD1a.X10.setWidth 8)
    else if j == 5 then UInt8.ofBitVec (rfD1a.X13.setWidth 8)
    else if j == 4 then UInt8.ofBitVec (rfD1a.X22.setWidth 8)
    else b16Half j
  obtain ⟨sD1, hBD1b, hLD1b, hPD1, hMD1, hLyD1, hA0D1, hA1D1, hA2D1, _, _, _, _, _, _, _, hSpD1,
    hCalD1b⟩ :=
    symV2W_mk1_snap env tr_a_fin2LenB2 hT.2.2.2.2.1
      (r0 := .byte (spF + 1248#32) 16 b16Half)
      (r1 := .byte (spF + 1248#32) 16 b16Raw) (frame := frLenB) 0x600130c2#32
      { rfAluSnap rfD1a with
        a0 := 0#32 + rfD1a.X21, a1 := (spF + 1248#32) + (-112#32), a2 := 1#32,
        sp := (spF + 1248#32) + (-1248#32) }
      (hPD1a.trans (congrArg pc64 eB1P)) hAgD1a (Nat.le_of_lt (inSramSpan_noWrap hSr1248))
      (by rw [eB1M] at hMD1a; exact (cryptoMemV2_mk1_unmatch hMD1a).2) hSr1248 hLyD1a rfl
  have hCalD1 : rfCalleeRegs sD1.mach.data.regs = rfCalleeRegs rfD0 := hCalD1b.trans hCalD1a
  have hCalD0 := calleeRegs_rf_eq hRD0 eDcal
  have hB16Eq : ∀ j < 16, b16Raw j = len16.getD j 0 := fun j hj => by
    have h4C : rfC.X20 = s4v := (calS4' hCalC).trans hS4Z
    have h6C : rfC.X22 = s6v := (calS6' hCalC).trans hS6Z
    have h0C : rfC.X8 = s0v := (calS0' hCalC).trans hS0Z
    have h8C : rfC.X24 = s8v := (calS8' hCalC).trans hS8Z
    have h4 : rfD0.X20 = s4v := (calS4' hCalD0).trans h4C
    have h6 : rfD0.X22 = s6v := (calS6' hCalD0).trans h6C
    have h0 : rfD0.X8 = s0v := (calS0' hCalD0).trans h0C
    have h8 : rfD0.X24 = s8v := (calS8' hCalD0).trans h8C
    have hs1 : rfD0.X9 = s4v >>> 24 := by
      change sD0.mach.data.regs.get .s1 = _; rw [calS1' hCalD0, h4C]
    have ht0 : rfD0.X5 = s6v >>> 24 := by
      change sD0.mach.data.regs.get .t0 = _; rw [(hRD0 .t0).1.trans eDt0, h6C]
    have ha0 : rfD0.X10 = s6v >>> 16 := by
      change sD0.mach.data.regs.get .a0 = _; rw [(hRD0 .a0).1.trans eDa0, h6C]
    have ha3 : rfD0.X13 = s6v >>> 8 := by
      change sD0.mach.data.regs.get .a3 = _; rw [(hRD0 .a3).1.trans eDa3, h6C]
    have ha7 : rfD0.X17 = s0v >>> 24 := by
      change sD0.mach.data.regs.get .a7 = _; rw [(hRD0 .a7).1.trans eDa7, h0C]
    have ha4 : rfD0.X14 = s0v >>> 16 := by
      change sD0.mach.data.regs.get .a4 = _; rw [(hRD0 .a4).1.trans eDa4, h0C]
    have ha5 : rfD0.X15 = s0v >>> 8 := by
      change sD0.mach.data.regs.get .a5 = _; rw [(hRD0 .a5).1.trans eDa5, h0C]
    have ha6 : rfD0.X16 = s8v >>> 24 := by
      change sD0.mach.data.regs.get .a6 = _; rw [(hRD0 .a6).1.trans eDa6, h8C]
    have ha1 : rfD0.X11 = s8v >>> 16 := by
      change sD0.mach.data.regs.get .a1 = _; rw [(hRD0 .a1).1.trans eDa1, h8C]
    have ha2 : rfD0.X12 = s8v >>> 8 := by
      change sD0.mach.data.regs.get .a2 = _; rw [(hRD0 .a2).1.trans eDa2, h8C]
    rw [← hLen16Eq]; dsimp only [b16Raw, b16Half]
    match j with
    | 0 => simp [show rfD1a.X20 = s4v from (calS4' hCalD1a).trans h4, u32ToBytesLE]
    | 1 =>
      simp [show rfD1a.X12 = s4v >>> 8 from
              hA2D1a.trans (congrArg (fun x : BitVec 32 => x >>> 8) h4), u32ToBytesLE]
    | 2 =>
      simp [show rfD1a.X11 = s4v >>> 16 from
              hA1D1a.trans (congrArg (fun x : BitVec 32 => x >>> 16) h4), u32ToBytesLE]
    | 3 => simp [show rfD1a.X9 = s4v >>> 24 from (calS1' hCalD1a).trans hs1, u32ToBytesLE]
    | 4 => simp [show rfD1a.X22 = s6v from (calS6' hCalD1a).trans h6, u32ToBytesLE]
    | 5 => simp [show rfD1a.X13 = s6v >>> 8 from hA3D1a.trans ha3, u32ToBytesLE]
    | 6 => simp [show rfD1a.X10 = s6v >>> 16 from hA0D1a.trans ha0, u32ToBytesLE]
    | 7 => simp [show rfD1a.X5 = s6v >>> 24 from hD1aT0.trans ht0, u32ToBytesLE]
    | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp [h0, h8, ha7, ha4, ha5, ha6, ha1, ha2, u32ToBytesLE]
    | _ + 16 => omega
  have hGlue2 : (CryptoRegionV2.byte (spF + 1136#32) 112 (fun _ => 0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 1248#32) 16 b16Raw).asSep = Eq (pad2.At (spF + 1136#32)) := by
    have h := byteRegionV2_split_at (spF + 1136#32) 112 16 (fun i => pad2.getD i 0) (by decide)
    rw [show (112 + 16 : Nat) = 128 from rfl, BitVec.add_assoc,
        show (1136#32 : BitVec 32) + 112#32 = 1248#32 from rfl] at h
    conv => rhs; rw [← list_eq_range_map_getD pad2, ← byteRegionV2_eq_at_list, hP2Len, h]
    rw [byteRegionV2_congr _ 112 (fun _ => 0) (fun i => pad2.getD i 0) (fun i hi => by
          rw [hPad2, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hi]), List.getElem?_replicate]; simp [hi]),
        byteRegionV2_congr _ 16 b16Raw (fun i => pad2.getD (112 + i) 0) (fun i hi => by
          rw [hB16Eq i hi, hPad2, List.getD_eq_getElem?_getD,
            List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
            List.length_replicate, Nat.add_sub_cancel_left])]
  -- Block 2: `tr_a_finCall` + `cc.run(pad2)`
  let rfD1 := sD1.mach.data.regs
  obtain ⟨sE0, hBE0, hLE0, hPE0, hDE0, hLyE0, hA0E, hA1E, hA2E, _, _, _, _, _, _, hRaE, hSpE,
    hCalE0⟩ :=
    symV2W_alu_snap env tr_a_finCall hT.2.2.2.2.2.2.2 rfl PC_COMBOHASH_SHA512_COMPRESS_BLOCKS
      { rfAluSnap rfD1 with ra := 0x600130ca#32 } hPD1 hLyD1 rfl
  let frCC2 := Eq (pad1.At (spF + 2448#32)) ⋆
    (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆ frKeep
  obtain ⟨kE, sE, cal16E, pfx2, hBE, hLE, hOrd2, hRds2, hNoO2, hPE, hSpE', hCalEf, hLyE, hME⟩ :=
    cc.run sE0 frCC2 (spF + (-64#32)) (spF + 1136#32) 0x600130ca#32 1 cal16B pad2 hLyE0 hLive hPE0
      (by rw [hSpE]; change rfD1.get .sp = _
          rw [hSpD1, BitVec.add_assoc spF 1248#32 (-1248#32),
              BitVec.add_assoc spF (-64#32) 64#32]; simp)
      (by rw [hA0E]; change rfD1.get .a0 = _; rw [hA0D1]; change 0#32 + rfD1a.get .s5 = _
          rw [BitVec.zero_add, (calS5' hCalD1a).trans ((calS5' hCalD0).trans (calS5' hCalC))])
      (by rw [hA1E]; change rfD1.get .a1 = _; rw [hA1D1, BitVec.add_assoc spF,
              show (1248#32 : BitVec 32) + (-112#32) = 1136#32 by decide])
      (hA2E.trans hA2D1) hRaE (by decide) (by decide) hCalAl hCalSr
      (bv32_al_off_vr hSpSr hSpAl (by decide) (by decide))
      (by rw [bv32_add_ofNat_toNat_vr (k := 1136) (by omega)]; omega) hP2Len
      (by rw [hDE0]; dsimp only [frLenB] at hMD1
          have hM' : sD1.mach.data.dmem =⋆
              (CryptoRegionV2.word (spF + (-64#32)) 16 cal16B).asSep ⋆
              ((CryptoRegionV2.byte (spF + 1136#32) 112 (fun _ => 0)).asSep ⋆
               (CryptoRegionV2.byte (spF + 1248#32) 16 b16Raw).asSep) ⋆ frCC2 :=
            sep_rw (by dsimp only [frCC2]; ac_rfl) hMD1
          rw [hGlue2] at hM'; exact hM')
  have hCalE := (calleeRegs_of_forall hCalEf).trans (hCalE0.trans (hCalD1.trans hCalD0))
  refine ⟨_, sE, cal16E, pfx1, pfx2,
    (((((hBA.trans hBB).trans (hBC0.trans hBC)).trans hBD0).trans (hBD1a.trans hBD1b)).trans
      hBE0).trans hBE,
    by rw [hLE, hLE0, hLD1b, hLD1a, hLD0, hLC, hLC0, hLB, hLA, List.append_assoc],
    hOrd1, hOrd2, hRds1, hRds2, hNoO1, hNoO2, hPE, hSpE'.trans hCal16Sp,
    (calS2' hCalE).trans ((calS2' hCalC).trans hS2Z),
    by rw [(calS7' hCalE).trans (calS7' hCalC), BitVec.add_zero], hLyE, ?_⟩
  have hAt2 : Eq (pad2.At (spF + 1136#32)) =
      (CryptoRegionV2.byte (spF + 1136#32) 128 (fun i => pad2.getD i 0)).asSep := by
    conv => lhs; rw [← list_eq_range_map_getD pad2, ← byteRegionV2_eq_at_list, hP2Len]
  rw [hAt2] at hME; rw [hSha2416, hBufPadEq]; exact sep_rw (by dsimp only [frCC2]; ac_rfl) hME

/-! ## 3. Segment A3 Full (`0x6001_2eee..0x6001_30ca`): Finalize Compression -/

/-- **Segment A3 (`0x6001_2eee..0x6001_30ca`, 136 insns + `1/2× compress_blocks`):**
Pads and compresses the final 1 or 2 SHA-512 blocks of `challenge`, emitting exact ordered M0
`COMBOHASH` writes `vrSha512FinWrites prehashed R pk msg`. -/
theorem vr_seg_a3_finalize (env : MmioEnv 32) (cc : Sha512CompressBlocksContract env)
    {st : MmioState 32} {frame : Mem 32 → Prop}
    {spF pOut : BitVec 32} {prehashed : Bool}
    {cal16W : Nat → BitVec 32} {pad7 : BitVec 32}
    {bufF tail7 s624B s880B s1136B s3976B : Nat → UInt8}
    {R pk msg : List UInt8}
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : vrCombohashDoneLiveness env)
    (hRLen : R.length = 32) (hPkLen : pk.length = 32) (hMsgLt : msg.length < 2 ^ 32)
    (hPc : st.mach.pc = pc64 0x60012eee#32)
    (hSp : st.mach.data.regs.get .sp = spF)
    (hS2 : st.mach.data.regs.get .s2 = pOut) (hS3 : st.mach.data.regs.get .s3 = spF + 2448#32)
    (hS7 : st.mach.data.regs.get .s7 = spF + 2416#32)
    (hSpAl : spF.toNat % 4 = 0) (hSpSr : InSramSpan spF 4192)
    (hCalAl : (spF + (-64#32)).toNat % 4 = 0) (hCalSr : InSramSpan (spF + (-64#32)) 64)
    (hBufF : let ch := vrSha512Challenge prehashed R pk msg
      ∀ i < ch.length % 128, bufF i = (ch.drop (128 * (ch.length / 128))).getD i 0)
    (hMem : let ch := vrSha512Challenge prehashed R pk msg
      st.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
        vrSha512StateSep (spF + 2416#32) (ch.length / 128) pad7 bufF (ch.length % 128) tail7 ⋆
        (CryptoRegionV2.byte (spF + 624#32) 64 s624B).asSep ⋆
        (CryptoRegionV2.byte (spF + 880#32) 64 s880B).asSep ⋆
        (CryptoRegionV2.byte (spF + 1136#32) 128 s1136B).asSep ⋆
        (CryptoRegionV2.byte (spF + 3976#32) 64 s3976B).asSep ⋆ frame) :
    let ch := vrSha512Challenge prehashed R pk msg
    ∃ (k : Nat) (s1 : MmioState 32) (cal16W' : Nat → BitVec 32)
      (buf1 s1136' : Nat → UInt8) (pfx : List (MmioEvent 32)),
      Boot0Steps env k st s1 ∧ s1.mmioLog = pfx ++ st.mmioLog ∧
      HasOrderedMmio pfx (vrSha512FinWrites prehashed R pk msg) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfx → a = 0x4002_b00c#32) ∧
      MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ∉ pfx ∧
      s1.mach.pc = pc64 0x600130ca#32 ∧ s1.mach.data.regs.get .sp = spF ∧
      s1.mach.data.regs.get .s2 = pOut ∧ s1.mach.data.regs.get .s7 = spF + 2416#32 ∧
      Bao1xMmioMemLayout s1.mach.data.dmem ∧
      (s1.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W').asSep ⋆
        vrSha512StateSep (spF + 2416#32) (ch.length / 128) pad7 buf1 (ch.length % 128) tail7 ⋆
        (CryptoRegionV2.byte (spF + 624#32) 64 (fun _ => 0)).asSep ⋆
        (CryptoRegionV2.byte (spF + 880#32) 64 (fun _ => 0)).asSep ⋆
        (CryptoRegionV2.byte (spF + 1136#32) 128 s1136').asSep ⋆
        (CryptoRegionV2.byte (spF + 3976#32) 64 (fun _ => 0)).asSep ⋆ frame) := by
  intro ch
  have hT := chk_a3b; have hSpNW := inSramSpan_noWrap hSpSr
  let blocks := ch.length / 128
  let posF := ch.length % 128
  let tailL := ch.drop (128 * blocks)
  have hChLen : ch.length = (if prehashed then 98 else 64) + msg.length :=
    vrSha512Challenge_len prehashed R pk msg hRLen hPkLen
  have hBlkLe : blocks ≤ 2 ^ 25 := by
    dsimp only [blocks]; rw [hChLen]
    cases prehashed <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hPosLt : posF < 128 := Nat.mod_lt _ (by decide)
  have hTailLen : tailL.length = posF := by
    dsimp only [tailL, blocks, posF]; rw [List.length_drop]; omega
  have hCal16Sp : (spF + (-64#32)) + 64#32 = spF := by rw [BitVec.add_assoc]; simp
  let frP := (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
    (CryptoRegionV2.byte (spF + 1136#32) 128 s1136B).asSep ⋆ frame
  obtain ⟨kZ, sZ, hBZ, hLZ, hPZ, hSpZ, hS0Z, hS2Z, hS3Z, hS4Z, hS6Z, hS7Z, hS8Z, hLyZ, hMZ⟩ :=
    vr_seg_a3_bitlen_pad env (frame := frP) hLay hPosLt hPc hSp hS2 hS3 hS7 hSpAl hSpSr
      (sep_rw (by dsimp only [frP]; ac_rfl) hMem)
  let blTuple := sha512BitLenBswap (BitVec.ofNat 32 blocks) 0#32 0#32 0#32 (BitVec.ofNat 32 posF)
  let s4v := blTuple.1; let s6v := blTuple.2.1; let s0v := blTuple.2.2.1; let s8v := blTuple.2.2.2
  let bufPad : Nat → UInt8 := fun i => if i < posF then bufF i else if i = posF then 0x80 else 0
  let len16 := u128ToBytesBE (8 * (128 * blocks + posF))
  have hLen16Eq : u32ToBytesLE s4v ++ u32ToBytesLE s6v ++ u32ToBytesLE s0v ++ u32ToBytesLE s8v =
      len16 := sha512BitLenBswap_bytes_eq_le25 blocks posF hBlkLe hPosLt
  have hLen16L : len16.length = 16 := by rw [← hLen16Eq]; rfl
  have hPadTailEq : (sha512Pad ch).drop (128 * blocks) =
      if posF < 112 then tailL ++ [0x80] ++ List.replicate (111 - posF) 0 ++ len16
      else (tailL ++ [0x80] ++ List.replicate (127 - posF) 0) ++
           (List.replicate 112 0 ++ len16) := by
    have hP := sha512Pad_of_blocks_tail ch
    dsimp only at hP
    rw [hP]
    have hFullL : (ch.take (128 * blocks)).length = 128 * blocks := by
      rw [List.length_take]; dsimp only [blocks]; omega
    by_cases hlt : posF < 112
    · have hlt' : ch.length % 128 < 112 := hlt
      simp only [hlt, hlt', ↓reduceIte]
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_eq hFullL), List.nil_append,
          hFullL, Nat.sub_self, List.drop_zero]
    · have hlt' : ¬(ch.length % 128 < 112) := hlt
      simp only [hlt, hlt', ↓reduceIte, List.append_assoc]
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_eq hFullL), List.nil_append,
          hFullL, Nat.sub_self, List.drop_zero]
  have hSha2416 : ∀ bf : Nat → UInt8,
      vrSha512StateSep (spF + 2416#32) blocks pad7 bf posF tail7 =
      (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2448#32) 128 bf).asSep ⋆
      (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep := fun bf => by
    unfold vrSha512StateSep
    rw [BitVec.add_assoc spF 2416#32 32#32, BitVec.add_assoc spF 2416#32 160#32,
        BitVec.add_assoc spF 2416#32 161#32]; rfl
  let frKeep := (CryptoRegionV2.byte (spF + 624#32) 64 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 880#32) 64 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 3976#32) 64 (fun _ => 0)).asSep ⋆ frame
  have hHdrSr := inSramSpan_sub_vr hSpSr (off := 2416) (len := 32) (by decide)
  have hHdrV : (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).Valid :=
    ⟨bv32_al_off_vr hSpSr hSpAl (by decide) (by decide), Nat.le_of_lt (inSramSpan_noWrap hHdrSr)⟩
  by_cases hLt112 : posF < 112
  · -- 1-block finalize path (`0x6001_30aa..0x6001_30ca`)
    simp only [hLt112, ↓reduceIte] at hPZ hPadTailEq
    let rfZ := sZ.mach.data.regs
    let rZ := mkCryptoRegsV2 rfZ [(.s7, .ptr 0 (spF + 2416#32) 0#32)]
    have hAgZ : rZ.agrees ⟨.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7), .empty, .empty,
        .empty, .empty, .empty⟩ rfZ := by
      apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact ⟨by simp, by dsimp only [RVal.eval]; rw [hS7Z, BitVec.add_zero], rfl⟩
    let frLw := (CryptoRegionV2.byte (spF + 2448#32) 128 bufPad).asSep ⋆
      (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
      (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
      (CryptoRegionV2.byte (spF + 1136#32) 128 s1136B).asSep ⋆ frKeep
    obtain ⟨sA, hBA, hLA, hPA, hMA, hLyA, hA0A, _, _, _, _, _, _, _, _, _, hSpA, hCalA⟩ :=
      symV2W_mk1_snap env tr_a_fin1Lw hT.2.2.2.2.2.1
        (r0 := .word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7))
        (r1 := .word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)) (frame := frLw) 0x600130ae#32
        { rfAluSnap rfZ with
          a0 := HW_COMBOHASH_BASE, cal := { rfCalleeRegs rfZ with s7 := (spF + 2416#32) + 0#32 } }
        hPZ hAgZ hHdrV
        (by rw [hSha2416 bufPad] at hMZ
            exact sep_rw (by dsimp only [frP, frLw, frKeep]; ac_rfl) hMZ)
        hHdrSr hLyZ rfl
    -- Split `bufPad` (128B) into `112B + 16B (4 words)` at `spF + 2560`, store `(s4, s6, s0, s8)`
    have hSp112 := byteRegionV2_split_at (spF + 2448#32) 112 16 bufPad (by decide)
    rw [show (112 + 16 : Nat) = 128 from rfl, BitVec.add_assoc,
        show (2448#32 : BitVec 32) + 112#32 = 2560#32 from rfl] at hSp112
    let w16_0 := leBytesToWord (fun i => bufPad (112 + i))
    let rfA := sA.mach.data.regs
    let w16_1 : Nat → BitVec 32 := fun i =>
      if i == 3 then rfA.X24 else if i == 2 then rfA.X8
      else if i == 1 then rfA.X22 else if i == 0 then rfA.X20 else w16_0 i
    let rA := mkCryptoRegsV2 rfA [(.s7, .ptr 0 (spF + 2560#32) (-144#32))]
    have hAgA : rA.agrees ⟨.word (spF + 2560#32) 4 w16_0, .empty, .empty, .empty, .empty,
        .empty⟩ rfA := by
      apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact ⟨by simp, by dsimp only [RVal.eval]
                         rw [calS7' hCalA, BitVec.add_zero, BitVec.add_assoc]; simp, rfl⟩
    let frSw := (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2448#32) 112 bufPad).asSep ⋆
      (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
      (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
      (CryptoRegionV2.byte (spF + 1136#32) 128 s1136B).asSep ⋆ frKeep
    have hSr2560 := inSramSpan_sub_vr hSpSr (off := 2560) (len := 16) (by decide)
    have hV2560 : (CryptoRegionV2.word (spF + 2560#32) 4 w16_0).Valid :=
      ⟨bv32_al_off_vr hSpSr hSpAl (by decide) (by decide), Nat.le_of_lt (inSramSpan_noWrap hSr2560)⟩
    obtain ⟨sB, hBB, hLB, hPB, hMB, hLyB, hA0B, hA1B, hA2B, _, _, _, _, _, _, _, hSpB, hCalB⟩ :=
      symV2W_mk1_snap env tr_a_fin1Sw hT.2.2.2.2.2.2.1
        (r0 := .word (spF + 2560#32) 4 w16_0) (r1 := .word (spF + 2560#32) 4 w16_1) (frame := frSw)
        0x600130c2#32
        { rfAluSnap rfA with
          a1 := 0#32 + rfA.X19, a2 := 1#32,
          cal := { rfCalleeRegs rfA with s7 := (spF + 2560#32) + (-144#32) } }
        hPA hAgA hV2560
        (by dsimp only [frLw] at hMA
            rw [hSp112, ← wordRegionV2_leBytesToWord_eq_byte (spF + 2560#32) 4] at hMA
            exact sep_rw (by dsimp only [frSw, w16_0]; ac_rfl) hMA)
        hSr2560 hLyA rfl
    let rfB := sB.mach.data.regs
    obtain ⟨sC, hBC, hLC, hPC, hDC, hLyC, hA0C, hA1C, hA2C, _, _, _, _, _, _, hRaC, hSpC,
      hCalC⟩ :=
      symV2W_alu_snap env tr_a_finCall hT.2.2.2.2.2.2.2 rfl
        PC_COMBOHASH_SHA512_COMPRESS_BLOCKS
        { rfAluSnap rfB with ra := 0x600130ca#32 } hPB hLyB rfl
    -- Reassemble 128-byte final block = `padTail`
    let padTail := (sha512Pad ch).drop (128 * blocks)
    have hPTLen : padTail.length = 128 := by
      dsimp only [padTail]; rw [hPadTailEq]; simp [hTailLen, hLen16L]; omega
    let buf1 : Nat → UInt8 := fun i => padTail.getD i 0
    have hW1Eq : (CryptoRegionV2.word (spF + 2560#32) 4 w16_1).asSep =
        (CryptoRegionV2.byte (spF + 2560#32) 16 (fun i => len16.getD i 0)).asSep := by
      rw [wordRegionV2_congr (spF + 2560#32) 4 w16_1
        (fun i => if i == 3 then s8v else if i == 2 then s0v else if i == 1 then s6v else s4v)
        (fun i hi => by
          dsimp only [w16_1]
          match i with
          | 0 => exact (calS4' hCalA).trans hS4Z
          | 1 => exact (calS6' hCalA).trans hS6Z
          | 2 => exact (calS0' hCalA).trans hS0Z
          | 3 => exact (calS8' hCalA).trans hS8Z
          | _ + 4 => omega),
        u32ToBytesLE_word4_eq (spF + 2560#32) s4v s6v s0v s8v, hLen16Eq]
    have hGlue1 : (CryptoRegionV2.byte (spF + 2448#32) 112 bufPad).asSep ⋆
        (CryptoRegionV2.byte (spF + 2560#32) 16 (fun i => len16.getD i 0)).asSep =
        Eq (padTail.At (spF + 2448#32)) := by
      have h := byteRegionV2_split_at (spF + 2448#32) 112 16 buf1 (by decide)
      rw [show (112 + 16 : Nat) = 128 from rfl, BitVec.add_assoc,
          show (2448#32 : BitVec 32) + 112#32 = 2560#32 from rfl] at h
      conv => rhs; rw [← list_eq_range_map_getD padTail, ← byteRegionV2_eq_at_list, hPTLen, h]
      have hT1Len : (tailL ++ [0x80]).length = posF + 1 := by simp [hTailLen]
      have hT2Len : (tailL ++ [0x80] ++ List.replicate (111 - posF) 0).length = 112 := by
        simp [hTailLen]; omega
      have hLo : ∀ i < 112, bufPad i = buf1 i := fun i hi => by
        dsimp only [bufPad, buf1, padTail]; rw [hPadTailEq, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [hT2Len]; exact hi)]
        by_cases h1 : i < posF
        · simp only [h1, ↓reduceIte]
          rw [List.getElem?_append_left (by rw [hT1Len]; omega),
              List.getElem?_append_left (by rw [hTailLen]; exact h1),
              ← List.getD_eq_getElem?_getD]; exact hBufF i h1
        · by_cases h2 : i = posF
          · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
            rw [List.getElem?_append_left (by rw [hT1Len]; omega),
                List.getElem?_append_right (by rw [hTailLen]; omega), hTailLen, Nat.sub_self]; rfl
          · simp only [h1, h2, ↓reduceIte]
            rw [List.getElem?_append_right (by rw [hT1Len]; omega), hT1Len,
                List.getElem?_replicate]; simp [show i - (posF + 1) < 111 - posF by omega]
      have hHi : ∀ i < 16, len16.getD i 0 = buf1 (112 + i) := fun i _ => by
        dsimp only [buf1, padTail]; rw [hPadTailEq, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hT2Len]; omega),
          hT2Len, Nat.add_sub_cancel_left]
      rw [byteRegionV2_congr _ 112 bufPad buf1 hLo,
          byteRegionV2_congr _ 16 _ (fun i => buf1 (112 + i)) hHi]
    let frCC := (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
      (CryptoRegionV2.byte (spF + 1136#32) 128 s1136B).asSep ⋆ frKeep
    obtain ⟨kD, sD, cal16', pfx, hBD, hLD, hOrd, hRds, hNoO, hPD, hSpD, hCalDf, hLyD, hMD⟩ :=
      cc.run sC frCC (spF + (-64#32)) (spF + 2448#32) 0x600130ca#32 1 cal16W padTail hLyC hLive hPC
        (by rw [hSpC]; change rfB.get .sp = _; rw [hSpB]; change rfA.get .sp = _
            rw [hSpA]; change rfZ.get .sp = _; rw [hSpZ, hCal16Sp])
        (hA0C.trans (hA0B.trans hA0A))
        (by rw [hA1C]; change rfB.get .a1 = _; rw [hA1B]; change 0#32 + rfA.get .s3 = _
            rw [BitVec.zero_add]; exact (calS3' hCalA).trans hS3Z)
        (hA2C.trans hA2B) hRaC (by decide) (by decide) hCalAl hCalSr
        (bv32_al_off_vr hSpSr hSpAl (by decide) (by decide))
        (by rw [bv32_add_ofNat_toNat_vr (k := 2448) (by omega)]; omega) hPTLen
        (by rw [hDC]; rw [hW1Eq] at hMB; dsimp only [frSw] at hMB
            have hM' : sB.mach.data.dmem =⋆
                (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
                ((CryptoRegionV2.byte (spF + 2448#32) 112 bufPad).asSep ⋆
                 (CryptoRegionV2.byte (spF + 2560#32) 16 (fun i => len16.getD i 0)).asSep) ⋆
                frCC := sep_rw (by dsimp only [frCC]; ac_rfl) hMB
            rw [hGlue1] at hM'; exact hM')
    have hCalD := (calleeRegs_of_forall hCalDf).trans (hCalC.trans hCalB)
    refine ⟨_, sD, cal16', buf1, s1136B, pfx,
      (((hBZ.trans hBA).trans hBB).trans hBC).trans hBD,
      by rw [hLD, hLC, hLB, hLA, hLZ],
      by unfold vrSha512FinWrites; dsimp only
         simp only [show (vrSha512Challenge prehashed R pk msg).length % 128 < 112 from hLt112,
           ↓reduceIte]
         exact hOrd, hRds, hNoO,
      hPD, hSpD.trans hCal16Sp,
      (calS2' hCalD).trans ((calS2' hCalA).trans hS2Z),
      by rw [calS7' hCalD, BitVec.add_assoc]; simp, hLyD, ?_⟩
    have hAt1 : Eq (padTail.At (spF + 2448#32)) =
        (CryptoRegionV2.byte (spF + 2448#32) 128 buf1).asSep := by
      conv => lhs; rw [← list_eq_range_map_getD padTail, ← byteRegionV2_eq_at_list, hPTLen]
    rw [hAt1] at hMD; rw [hSha2416 buf1]; exact sep_rw (by dsimp only [frCC, frKeep]; ac_rfl) hMD
  · -- 2-block finalize path (`0x6001_300c..0x6001_30ca`, `112 ≤ posF < 128`)
    simp only [hLt112, ↓reduceIte] at hPZ hPadTailEq
    let padTail := (sha512Pad ch).drop (128 * blocks)
    let pad1 := tailL ++ [0x80] ++ List.replicate (127 - posF) 0
    let pad2 := List.replicate 112 0 ++ len16
    have hP1Len : pad1.length = 128 := by simp [pad1, hTailLen]; omega
    have hP2Len : pad2.length = 128 := by simp [pad2, hLen16L]
    have hTakeP : padTail.take 128 = pad1 := by
      dsimp only [padTail]; rw [hPadTailEq, ← hP1Len, List.take_left]
    have hDropP : padTail.drop 128 = pad2 := by
      dsimp only [padTail]; rw [hPadTailEq, ← hP1Len, List.drop_left]
    have hBufPadEq : (CryptoRegionV2.byte (spF + 2448#32) 128 bufPad).asSep =
        Eq (pad1.At (spF + 2448#32)) := by
      have hT1Len : (tailL ++ [0x80]).length = posF + 1 := by simp [hTailLen]
      conv => rhs; rw [← list_eq_range_map_getD pad1, ← byteRegionV2_eq_at_list, hP1Len]
      apply byteRegionV2_congr; intro i hi
      dsimp only [bufPad, pad1]; rw [List.getD_eq_getElem?_getD]
      by_cases h1 : i < posF
      · simp only [h1, ↓reduceIte]
        rw [List.getElem?_append_left (by rw [hT1Len]; omega),
            List.getElem?_append_left (by rw [hTailLen]; exact h1),
            ← List.getD_eq_getElem?_getD]; exact hBufF i h1
      · by_cases h2 : i = posF
        · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
          rw [List.getElem?_append_left (by rw [hT1Len]; omega),
              List.getElem?_append_right (by rw [hTailLen]; omega), hTailLen, Nat.sub_self]; rfl
        · simp only [h1, h2, ↓reduceIte]
          rw [List.getElem?_append_right (by rw [hT1Len]; omega), hT1Len,
              List.getElem?_replicate]; simp [show i - (posF + 1) < 127 - posF by omega]
    obtain ⟨kE, sE, cal16E, pfx1, pfx2, hBE, hLE, hOrd1, hOrd2, hRds1, hRds2, hNoO1, hNoO2, hPE,
      hSpE, hS2E, hS7E, hLyE, hME⟩ :=
      vr_seg_a3_two_block env cc (frKeep := frKeep) (s1136B := s1136B) (pad1 := pad1)
        (pad2 := pad2) (len16 := len16) hLyZ hLive hPZ hSpZ hS0Z hS2Z hS3Z hS4Z hS6Z hS7Z hS8Z
        hSpAl hSpSr hCalAl hCalSr hLen16Eq hP1Len hP2Len rfl hBufPadEq
        (sep_rw (by dsimp only [frP, frKeep]; ac_rfl) hMZ)
    refine ⟨_, sE, cal16E, bufPad, (fun i => pad2.getD i 0), pfx2 ++ pfx1,
      hBZ.trans hBE, by rw [hLE, hLZ],
      by dsimp only [padTail, blocks, ch] at hTakeP hDropP
         unfold vrSha512FinWrites; dsimp only
         simp only [show ¬((vrSha512Challenge prehashed R pk msg).length % 128 < 112) from hLt112,
           ↓reduceIte]
         rw [hTakeP, hDropP]; exact hasOrderedMmio_join_vr hOrd1 hOrd2,
      fun a v w hm => (List.mem_append.mp hm).elim (hRds2 a v w) (hRds1 a v w),
      fun hm => (List.mem_append.mp hm).elim hNoO2 hNoO1,
      hPE, hSpE, hS2E, hS7E, hLyE, sep_rw (by dsimp only [frKeep]; ac_rfl) hME⟩

/-! ## 4. Segment A4 (`0x6001_30ca..0x6001_311a`) & Complete Segment A -/

/-- **Segment A4 (`0x6001_30ca..0x6001_311a`, 24 insns + M0 digest read + 2× `memcpy(64)`):**
Reads 16 words `hW` from `0x4002_0600..0x4002_063c` in strictly ascending `+0..+60` order into
`spF + 880`, copies `spF + 880 → spF + 624 → spF + 3976`, and sets `s1 = spF + 3976`. -/
theorem vr_seg_a4_digest (env : MmioEnv 32) {st : MmioState 32} {frame : Mem 32 → Prop}
    {spF pOut : BitVec 32} {blocks posF : Nat} {pad7 : BitVec 32}
    {cal16W : Nat → BitVec 32} {buf1 tail7 s624B s880B s3976B : Nat → UInt8}
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x600130ca#32)
    (hSp : st.mach.data.regs.get .sp = spF)
    (hS2 : st.mach.data.regs.get .s2 = pOut) (hS7 : st.mach.data.regs.get .s7 = spF + 2416#32)
    (hSpAl : spF.toNat % 4 = 0) (hSpSr : InSramSpan spF 4192)
    (hCalAl : (spF + (-64#32)).toNat % 4 = 0) (hCalSr : InSramSpan (spF + (-64#32)) 64)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
      vrSha512StateSep (spF + 2416#32) blocks pad7 buf1 posF tail7 ⋆
      (CryptoRegionV2.byte (spF + 624#32) 64 s624B).asSep ⋆
      (CryptoRegionV2.byte (spF + 880#32) 64 s880B).asSep ⋆
      (CryptoRegionV2.byte (spF + 3976#32) 64 s3976B).asSep ⋆ frame) :
    ∃ (k : Nat) (s1 : MmioState 32) (cal16W' hW : Nat → BitVec 32) (pfxR : List (MmioEvent 32)),
      Boot0Steps env k st s1 ∧ s1.mmioLog = pfxR ++ st.mmioLog ∧
      pfxR = ((List.range 16).map fun j =>
        MmioEvent.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) (hW j) 32).reverse ∧
      HasOrderedMmio pfxR ((List.range 16).map fun j =>
        MmioEvent.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) (hW j) 32) ∧
      s1.mach.pc = pc64 0x6001311a#32 ∧ s1.mach.data.regs.get .sp = spF ∧
      s1.mach.data.regs.get .s1 = spF + 3976#32 ∧ s1.mach.data.regs.get .s2 = pOut ∧
      s1.mach.data.regs.get .s7 = spF + 2416#32 ∧ Bao1xMmioMemLayout s1.mach.data.dmem ∧
      (s1.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W').asSep ⋆
        vrSha512StateSep (spF + 2416#32) blocks pad7 buf1 0 tail7 ⋆
        (CryptoRegionV2.byte (spF + 624#32) 64 (wordBytes hW)).asSep ⋆
        (CryptoRegionV2.byte (spF + 880#32) 64 (wordBytes hW)).asSep ⋆
        (CryptoRegionV2.byte (spF + 3976#32) 64 (wordBytes hW)).asSep ⋆ frame) := by
  have hT := chk_a4; have hSpNW := inSramSpan_noWrap hSpSr
  have hCal4Off : (spF + (-64#32)) + 48#32 = spF + (-16#32) := by rw [BitVec.add_assoc]; rfl
  have hCal4Sp : (spF + (-16#32)) + 16#32 = spF := by rw [BitVec.add_assoc]; simp
  have hCal4Al : (spF + (-16#32)).toNat % 4 = 0 := by
    rw [← hCal4Off]; exact bv32_al_off_vr hCalSr hCalAl (by decide) (by decide)
  have hCal4Sr : InSramSpan (spF + (-16#32)) 16 := by
    rw [← hCal4Off]; exact inSramSpan_sub_vr hCalSr (off := 48) (len := 16) (by decide)
  have hSha2416 : ∀ p : Nat,
      vrSha512StateSep (spF + 2416#32) blocks pad7 buf1 p tail7 =
      (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2448#32) 128 buf1).asSep ⋆
      (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat p)).asSep ⋆
      (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep := fun p => by
    unfold vrSha512StateSep
    rw [BitVec.add_assoc spF 2416#32 32#32, BitVec.add_assoc spF 2416#32 160#32,
        BitVec.add_assoc spF 2416#32 161#32]; rfl
  have hHdrSr := inSramSpan_sub_vr hSpSr (off := 2416) (len := 32) (by decide)
  have hHdrV : (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).Valid :=
    ⟨bv32_al_off_vr hSpSr hSpAl (by decide) (by decide), Nat.le_of_lt (inSramSpan_noWrap hHdrSr)⟩
  -- `tr_a_digLw` (`a2 := 16`) + `tr_a_digSb` (`pos := 0`) + 2 non-taken branches
  let rf0 := st.mach.data.regs
  let r0 := mkCryptoRegsV2 rf0 [(.s7, .ptr 0 (spF + 2416#32) 0#32)]
  have hAg0 : r0.agrees ⟨.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7), .empty, .empty,
      .empty, .empty, .empty⟩ rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [hS7, BitVec.add_zero], rfl⟩
  let fr0 := (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
    (CryptoRegionV2.byte (spF + 2448#32) 128 buf1).asSep ⋆
    (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.byte (spF + 624#32) 64 s624B).asSep ⋆
    (CryptoRegionV2.byte (spF + 880#32) 64 s880B).asSep ⋆
    (CryptoRegionV2.byte (spF + 3976#32) 64 s3976B).asSep ⋆ frame
  obtain ⟨s1, hB1, hL1, hP1, hM1, hLy1, _, _, hA2_1, _, _, _, _, _, _, _, hSp1, hCal1⟩ :=
    symV2W_mk1_snap env tr_a_digLw hT.1
      (r0 := .word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7))
      (r1 := .word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)) (frame := fr0) 0x600130ce#32
      { rfAluSnap rf0 with
        a2 := 16#32, cal := { rfCalleeRegs rf0 with s7 := (spF + 2416#32) + 0#32 } }
      hPc hAg0 hHdrV
      (by rw [hSha2416 posF] at hMem; exact sep_rw (by dsimp only [fr0]; ac_rfl) hMem)
      hHdrSr hLay rfl
  let rf1 := s1.mach.data.regs
  let r1 := mkCryptoRegsV2 rf1 [(.s7, .ptr 0 (spF + 2576#32) (-160#32))]
  have hAg1 : r1.agrees ⟨.byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF), .empty, .empty,
      .empty, .empty, .empty⟩ rf1 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]
                       rw [calS7' hCal1, BitVec.add_zero, BitVec.add_assoc]; simp, rfl⟩
  let z1B : Nat → UInt8 := fun j => if j == 0 then 0 else UInt8.ofNat posF
  let fr1 := (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
    (CryptoRegionV2.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2448#32) 128 buf1).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.byte (spF + 624#32) 64 s624B).asSep ⋆
    (CryptoRegionV2.byte (spF + 880#32) 64 s880B).asSep ⋆
    (CryptoRegionV2.byte (spF + 3976#32) 64 s3976B).asSep ⋆ frame
  have hSr2576 := inSramSpan_sub_vr hSpSr (off := 2576) (len := 1) (by decide)
  obtain ⟨s2, hB2, hL2, hP2, hM2, hLy2, _, _, hA2_2, _, _, _, _, _, _, _, hSp2, hCal2⟩ :=
    symV2W_mk1_snap env tr_a_digSb hT.2.1
      (r0 := .byte (spF + 2576#32) 1 (fun _ => UInt8.ofNat posF))
      (r1 := .byte (spF + 2576#32) 1 z1B) (frame := fr1) 0x600130d2#32
      { rfAluSnap rf1 with cal := { rfCalleeRegs rf1 with s7 := (spF + 2576#32) + (-160#32) } }
      hP1 hAg1 (Nat.le_of_lt (inSramSpan_noWrap hSr2576))
      (sep_rw (by dsimp only [fr0, fr1]; ac_rfl) hM1) hSr2576 hLy1 rfl
  rw [byteRegionV2_congr (spF + 2576#32) 1 z1B (fun _ => 0) (fun i hi => by
    have hi0 : i = 0 := by omega
    subst hi0; dsimp only [z1B]; rfl)] at hM2
  obtain ⟨s3, hS3, hL3, hP3, hR3, hD3⟩ := boot0Step_beq env hP2 hT.2.2.2.2.2.2.1 (by decide)
  have hBr3 : (s2.mach.data.regs.get .a2 == s2.mach.data.regs.get .x0) = false := by
    rw [hA2_2.trans hA2_1]; rfl
  simp only [hBr3, Bool.false_eq_true, ↓reduceIte] at hP3
  let rf3 := s3.mach.data.regs
  obtain ⟨s4, hB4, hL4, hP4, hD4, hLy4, hA0_4, _, hA2_4, _, _, _, _, _, _, _, hSp4, hCal4⟩ :=
    symV2W_alu_snap env tr_a_dig1 hT.2.2.1 rfl 0x600130d6#32
      { rfAluSnap rf3 with a0 := 8#32 } hP3 (hD3 ▸ hLy2) rfl
  obtain ⟨s5, hS5, hL5, hP5, hR5, hD5⟩ := boot0Step_bltu env hP4 hT.2.2.2.2.2.2.2 (by decide)
  have hBr5 : (s4.mach.data.regs.get .a2).ult (s4.mach.data.regs.get .a0) = false := by
    rw [hA2_4.trans (get_eq_of_rf hR3 (hA2_2.trans hA2_1)), hA0_4]; rfl
  simp only [hBr5, Bool.false_eq_true, ↓reduceIte] at hP5
  -- `tr_a_digCp0` + `bao1xBoot0_memcpy_m0_to_sram_64` (`0x4002_0600 → spF + 880`)
  have hSp5 : s5.mach.data.regs.get .sp = spF :=
    get_eq_of_rf hR5 (hSp4.trans (get_eq_of_rf hR3 (hSp2.trans (hSp1.trans hSp))))
  have hS7_5 : s5.mach.data.regs.get .s7 = spF + 2416#32 := by
    rw [get_eq_of_rf hR5 ((calS7' hCal4).trans (get_eq_of_rf hR3 (calS7' hCal2))), BitVec.add_assoc]
    simp
  have hS2_5 : s5.mach.data.regs.get .s2 = pOut :=
    get_eq_of_rf hR5 ((calS2' hCal4).trans (get_eq_of_rf hR3 ((calS2' hCal2).trans
      ((calS2' hCal1).trans hS2))))
  let rf5 := s5.mach.data.regs
  let r5 := mkCryptoRegsV2 rf5 [(.s7, .ptr 0 (spF + 2416#32) 0#32)]
  have hAg5 : r5.agrees ⟨.word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7), .empty, .empty,
      .empty, .empty, .empty⟩ rf5 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [hS7_5, BitVec.add_zero], rfl⟩
  let fr5 := (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
    (CryptoRegionV2.byte (spF + 2448#32) 128 buf1).asSep ⋆
    (CryptoRegionV2.byte (spF + 2576#32) 1 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.byte (spF + 2577#32) 7 tail7).asSep ⋆
    (CryptoRegionV2.byte (spF + 624#32) 64 s624B).asSep ⋆
    (CryptoRegionV2.byte (spF + 880#32) 64 s880B).asSep ⋆
    (CryptoRegionV2.byte (spF + 3976#32) 64 s3976B).asSep ⋆ frame
  obtain ⟨s6, hB6, hL6, hP6, hM6, hLy6, hA0_6, hA1_6, hA2_6, _, _, _, _, _, _, hRa6, hSp6,
    hCal6⟩ :=
    symV2W_mk1_snap env tr_a_digCp0 hT.2.2.2.1
      (r0 := .word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7))
      (r1 := .word (spF + 2416#32) 8 (vrSha512HdrW blocks pad7)) (frame := fr5) PC_MEMCPY
      { rfAluSnap rf5 with
        a0 := rf5.X2 + 880#32, a1 := 0x4002_0600#32, a2 := 64#32, ra := 0x600130ec#32,
        cal := { rfCalleeRegs rf5 with s7 := (spF + 2416#32) + 0#32 } }
      hP5 hAg5 hHdrV (by rw [hD5, hD4, hD3]; exact sep_rw (by dsimp only [fr1, fr5]; ac_rfl) hM2)
      hHdrSr (hD5 ▸ hLy4) rfl
  let frM0 := (CryptoRegionV2.word (spF + (-64#32)) 12 cal16W).asSep ⋆
    vrSha512StateSep (spF + 2416#32) blocks pad7 buf1 0 tail7 ⋆
    (CryptoRegionV2.byte (spF + 624#32) 64 s624B).asSep ⋆
    (CryptoRegionV2.byte (spF + 3976#32) 64 s3976B).asSep ⋆ frame
  obtain ⟨k7, s7, cal4_7, hW, pfxR, hB7, hL7, hPfxREq, hOrdR, hP7, hSp7, hCal7f, hLy7, hM7⟩ :=
    bao1xBoot0_memcpy_m0_to_sram_64 env s6 frM0 (spF + (-16#32)) (spF + 880#32) 0x600130ec#32
      (fun i => cal16W (12 + i)) (leBytesToWord s880B) hLy6 hP6
      (by rw [hSp6]; change rf5.get .sp = _; rw [hSp5, hCal4Sp])
      (by rw [hA0_6]; change rf5.get .sp + 880#32 = _; rw [hSp5])
      hA1_6 hA2_6 hRa6 (by decide) hCal4Al hCal4Sr
      (bv32_al_off_vr hSpSr hSpAl (by decide) (by decide))
      (inSramSpan_sub_vr hSpSr (off := 880) (len := 64) (by decide))
      (by dsimp only [fr5] at hM6
          rw [cal16_split_a3 spF cal16W, ← wordRegionV2_leBytesToWord_eq_byte (spF + 880#32) 16]
            at hM6
          dsimp only [frM0]; rw [hSha2416 0]; exact sep_rw (by ac_rfl) hM6)
  -- `tr_a_digCp1` (`memcpy(sp+624, sp+880, 64)`) + `tr_a_digCp2` (`memcpy(sp+3976, sp+624, 64)`)
  let rf7 := s7.mach.data.regs
  have hCal7 := (calleeRegs_of_forall hCal7f).trans hCal6
  obtain ⟨s8, hB8, hL8, hP8, hD8, hLy8, hA0_8, hA1_8, hA2_8, _, _, _, _, _, _, hRa8, hSp8,
    hCal8⟩ :=
    symV2W_alu_snap env tr_a_digCp1 hT.2.2.2.2.1 rfl PC_MEMCPY
      { rfAluSnap rf7 with
        a0 := rf7.X2 + 624#32, a1 := rf7.X2 + 880#32, a2 := 64#32, ra := 0x600130fc#32 }
      hP7 hLy7 rfl
  let frCp1 := (CryptoRegionV2.word (spF + (-64#32)) 12 cal16W).asSep ⋆
    vrSha512StateSep (spF + 2416#32) blocks pad7 buf1 0 tail7 ⋆
    (CryptoRegionV2.byte (spF + 3976#32) 64 s3976B).asSep ⋆ frame
  obtain ⟨k9, s9, cal4_9, hB9, hL9, hP9, hSp9, hCal9f, hLy9, hM9⟩ :=
    bao1xBoot0_memcpy_any env s8 frCp1 (spF + (-16#32)) (spF + 624#32) (spF + 880#32)
      0x600130fc#32 64 cal4_7 s624B (wordBytes hW) hLy8 hP8 (hSp8.trans hSp7)
      (by rw [hA0_8]; change rf7.get .sp + 624#32 = _; rw [hSp7, hCal4Sp])
      (by rw [hA1_8]; change rf7.get .sp + 880#32 = _; rw [hSp7, hCal4Sp])
      hA2_8 hRa8 (by decide) hCal4Al hCal4Sr
      (inSramSpan_sub_vr hSpSr (off := 624) (len := 64) (by decide))
      (by rw [bv32_add_ofNat_toNat_vr (k := 880) (by omega)]; omega)
      (by rw [hD8]; rw [wordRegionV2_eq_byteRegionV2 (spF + 880#32) 16 hW] at hM7
          exact sep_rw (by dsimp only [frM0, frCp1]; ac_rfl) hM7)
  let rf9 := s9.mach.data.regs
  have hCal9 := (calleeRegs_of_forall hCal9f).trans (hCal8.trans hCal7)
  obtain ⟨s10, hB10, hL10, hP10, hD10, hLy10, hA0_10, hA1_10, hA2_10, _, _, _, _, _, _, hRa10,
    hSp10, hCal10⟩ :=
    symV2W_alu_snap env tr_a_digCp2 hT.2.2.2.2.2.1 rfl PC_MEMCPY
      { rfAluSnap rf9 with
        a0 := rf9.X2 + 2047#32 + 1929#32, a1 := rf9.X2 + 624#32, a2 := 64#32, ra := 0x6001311a#32,
        cal := { rfCalleeRegs rf9 with s1 := rf9.X2 + 2047#32 + 1929#32 } } hP9 hLy9 rfl
  let frCp2 := (CryptoRegionV2.word (spF + (-64#32)) 12 cal16W).asSep ⋆
    vrSha512StateSep (spF + 2416#32) blocks pad7 buf1 0 tail7 ⋆
    (CryptoRegionV2.byte (spF + 880#32) 64 (wordBytes hW)).asSep ⋆ frame
  obtain ⟨k11, s11, cal4_11, hB11, hL11, hP11, hSp11, hCal11f, hLy11, hM11⟩ :=
    bao1xBoot0_memcpy_any env s10 frCp2 (spF + (-16#32)) (spF + 3976#32) (spF + 624#32)
      0x6001311a#32 64 cal4_9 s3976B (wordBytes hW) hLy10 hP10 (hSp10.trans hSp9)
      (by rw [hA0_10]; change rf9.get .sp + 2047#32 + 1929#32 = _
          rw [hSp9, hCal4Sp, BitVec.add_assoc]; rfl)
      (by rw [hA1_10]; change rf9.get .sp + 624#32 = _; rw [hSp9, hCal4Sp])
      hA2_10 hRa10 (by decide) hCal4Al hCal4Sr
      (inSramSpan_sub_vr hSpSr (off := 3976) (len := 64) (by decide))
      (by rw [bv32_add_ofNat_toNat_vr (k := 624) (by omega)]; omega)
      (by rw [hD10]; exact sep_rw (by dsimp only [frCp1, frCp2]; ac_rfl) hM9)
  obtain ⟨cal16', hC16⟩ := cal16_merge_a3 spF cal16W cal4_11
  have hCal11 := (calleeRegs_of_forall hCal11f).trans hCal10
  refine ⟨_, s11, cal16', hW, pfxR,
    (((((((hB1.trans hB2).trans (boot0Steps_one hS3)).trans hB4).trans (boot0Steps_one hS5)).trans
      hB6).trans hB7).trans (hB8.trans hB9)).trans (hB10.trans hB11),
    by rw [hL11, hL10, hL9, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL1], hPfxREq, hOrdR, hP11,
    hSp11.trans hCal4Sp,
    by rw [calS1' hCal11]; change rf9.get .sp + 2047#32 + 1929#32 = _
       rw [hSp9, hCal4Sp, BitVec.add_assoc]; rfl,
    (calS2' hCal11).trans ((calS2' hCal9).trans hS2_5),
    by rw [(calS7' hCal11).trans (calS7' hCal9), BitVec.add_zero], hLy11, ?_⟩
  dsimp only [frCp2] at hM11
  have hM11' : s11.mach.data.dmem =⋆
      ((CryptoRegionV2.word (spF + (-64#32)) 12 cal16W).asSep ⋆
       (CryptoRegionV2.word (spF + (-16#32)) 4 cal4_11).asSep) ⋆
      vrSha512StateSep (spF + 2416#32) blocks pad7 buf1 0 tail7 ⋆
      (CryptoRegionV2.byte (spF + 624#32) 64 (wordBytes hW)).asSep ⋆
      (CryptoRegionV2.byte (spF + 880#32) 64 (wordBytes hW)).asSep ⋆
      (CryptoRegionV2.byte (spF + 3976#32) 64 (wordBytes hW)).asSep ⋆ frame :=
    sep_rw (by ac_rfl) hM11
  rw [hC16] at hM11'; exact hM11'

private theorem sep_sega_1 (c12 c4 s8 s176 s368 s624 s880 s1136 s2416 s3976 sv vk1 vk2 sg mg ro
    fr : Mem 32 → Prop) :
    (c12 ⋆ c4) ⋆ s8 ⋆ s176 ⋆ s368 ⋆ s624 ⋆ s880 ⋆ s1136 ⋆ s2416 ⋆ s3976 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆
      mg ⋆ ro ⋆ fr =
    c4 ⋆ s8 ⋆ s176 ⋆ s368 ⋆ s2416 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ ro ⋆
      (c12 ⋆ s624 ⋆ s880 ⋆ s1136 ⋆ s3976 ⋆ mg ⋆ fr) := by ac_rfl

private theorem sep_sega_2 (c4 s8 pk ex r368 s400 s24 sv vk1 vk2 sg ro c12 s624 s880 s1136 s3976
    mg fr : Mem 32 → Prop) :
    c4 ⋆ s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s24 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ ro ⋆
      (c12 ⋆ s624 ⋆ s880 ⋆ s1136 ⋆ s3976 ⋆ mg ⋆ fr) =
    (c12 ⋆ c4) ⋆ s8 ⋆ s24 ⋆ mg ⋆
      (pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s624 ⋆ s880 ⋆ s1136 ⋆ s3976 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ ro ⋆ fr) := by
  ac_rfl

private theorem sep_sega_3 (c16 s8 s24 mg pk ex r368 s400 s624 s880 s1136 s3976 sv vk1 vk2 sg ro
    fr : Mem 32 → Prop) :
    c16 ⋆ s8 ⋆ s24 ⋆ mg ⋆
      (pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s624 ⋆ s880 ⋆ s1136 ⋆ s3976 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ ro ⋆ fr) =
    c16 ⋆ s24 ⋆ s624 ⋆ s880 ⋆ s1136 ⋆ s3976 ⋆
      (s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ mg ⋆ ro ⋆ fr) := by ac_rfl

private theorem sep_sega_4 (c16 s24 s624 s880 s3976 s1136 s8 pk ex r368 s400 sv vk1 vk2 sg mg ro
    fr : Mem 32 → Prop) :
    c16 ⋆ s24 ⋆ s624 ⋆ s880 ⋆ s3976 ⋆ (s1136 ⋆ (s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆
      mg ⋆ ro ⋆ fr)) =
    c16 ⋆ s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s624 ⋆ s880 ⋆ s1136 ⋆ s24 ⋆ s3976 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆
      mg ⋆ ro ⋆ fr := by ac_rfl

/-- **Complete Segment A (`0x6001_2cfe..0x6001_311a`, ALL 323 insns + `COMBOHASH`):**
Executes prologue, COMBOHASH reset (`OPT2 := 4`), streaming SHA-512 over
`vrSha512Challenge prehashed R pk msg`, and ascending `+0..+60` digest readout into `spF + 3976`,
arriving at `0x6001_311a#32` ready for `bao1xBoot0_verify_raw_scalar_naf_correct`! -/
theorem bao1xBoot0_verify_raw_seg_a_correct (env : MmioEnv 32)
    (cc : Sha512CompressBlocksContract env) {st : MmioState 32} {frame : Mem 32 → Prop}
    {spF pOut vkPtr sigPtr msgPtr ra : BitVec 32} {prehashed : Bool}
    {cal16W s8W s176W s368W s624W s880W s1136W s2416W s3976W sv0W axW ayW azW atW : Nat → BitVec 32}
    {pkB sigB : Nat → UInt8} {msg : List UInt8}
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : vrCombohashDoneLiveness env)
    (hPc : st.mach.pc = pc64 PC_VERIFY_RAW)
    (hSp : st.mach.data.regs.get .sp = spF + 4192#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = vkPtr)
    (hA2 : st.mach.data.regs.get .a2 = sigPtr)
    (hA3 : st.mach.data.regs.get .a3 = if prehashed then 1#32 else 0#32)
    (hA4 : st.mach.data.regs.get .a4 = msgPtr)
    (hA5 : st.mach.data.regs.get .a5 = BitVec.ofNat 32 msg.length)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spF.toNat % 4 = 0) (hSpSr : InSramSpan spF 4192)
    (hCalAl : (spF + (-64#32)).toNat % 4 = 0) (hCalSr : InSramSpan (spF + (-64#32)) 64)
    (hVkNW : vkPtr.toNat + 192 < 2 ^ 32) (hSigNW : sigPtr.toNat + 64 < 2 ^ 32)
    (hMsgLt : msg.length < 2 ^ 32) (hMsgNW : msgPtr.toNat + msg.length < 2 ^ 32)
    (hRemAl : 128 ≤ msg.length - (if prehashed then 30 else 64) →
      (msgPtr + BitVec.ofNat 32 (if prehashed then 30 else 64)).toNat % 4 = 0)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W).asSep ⋆
      (CryptoRegionV2.word (spF + 8#32) 42 s8W).asSep ⋆
      (CryptoRegionV2.word (spF + 176#32) 48 s176W).asSep ⋆
      (CryptoRegionV2.word (spF + 368#32) 16 s368W).asSep ⋆
      (CryptoRegionV2.word (spF + 624#32) 16 s624W).asSep ⋆
      (CryptoRegionV2.word (spF + 880#32) 16 s880W).asSep ⋆
      (CryptoRegionV2.word (spF + 1136#32) 32 s1136W).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 42 s2416W).asSep ⋆
      (CryptoRegionV2.word (spF + 3976#32) 16 s3976W).asSep ⋆
      (CryptoRegionV2.word (spF + 4140#32) 13 sv0W).asSep ⋆
      (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
      ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆
      (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame) :
    let rf0 := st.mach.data.regs
    let svW : Nat → BitVec 32 := fun i =>
      match i with
      | 0 => rf0.get .s11 | 1 => rf0.get .s10 | 2 => rf0.get .s9 | 3 => rf0.get .s8
      | 4 => rf0.get .s7 | 5 => rf0.get .s6 | 6 => rf0.get .s5 | 7 => rf0.get .s4
      | 8 => rf0.get .s3 | 9 => rf0.get .s2 | 10 => rf0.get .s1 | 11 => rf0.get .s0
      | 12 => ra | _ => sv0W i
    ∃ (k : Nat) (sA : MmioState 32)
      (cal16W' s8W' s1136W' s2416W' hW : Nat → BitVec 32) (pfxRd pfxWr : List (MmioEvent 32)),
      Boot0Steps env k st sA ∧ sA.mmioLog = (pfxRd ++ pfxWr) ++ st.mmioLog ∧
      pfxRd = ((List.range 16).map fun j =>
        MmioEvent.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) (hW j) 32).reverse ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxWr → a = 0x4002_b00c#32) ∧
      HasOrderedMmio (pfxRd ++ pfxWr)
        (vrSha512StreamWrites prehashed ((List.range 32).map sigB) ((List.range 32).map pkB) msg ++
         (List.range 16).map fun j =>
           MmioEvent.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) (hW j) 32) ∧
      sA.mach.pc = pc64 0x6001311a#32 ∧ sA.mach.data.regs.get .sp = spF ∧
      sA.mach.data.regs.get .s1 = spF + 3976#32 ∧ sA.mach.data.regs.get .s2 = pOut ∧
      sA.mach.data.regs.get .s7 = spF + 2416#32 ∧ Bao1xMmioMemLayout sA.mach.data.dmem ∧
      (sA.mach.data.dmem =⋆
        (CryptoRegionV2.word (spF + (-64#32)) 16 cal16W').asSep ⋆
        (CryptoRegionV2.word (spF + 8#32) 42 s8W').asSep ⋆
        (CryptoRegionV2.byte (spF + 176#32) 32 pkB).asSep ⋆
        ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
        (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
        (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
        (CryptoRegionV2.byte (spF + 624#32) 64 (wordBytes hW)).asSep ⋆
        (CryptoRegionV2.byte (spF + 880#32) 64 (wordBytes hW)).asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 32 s1136W').asSep ⋆
        (CryptoRegionV2.word (spF + 2416#32) 42 s2416W').asSep ⋆
        (CryptoRegionV2.byte (spF + 3976#32) 64 (wordBytes hW)).asSep ⋆
        (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
        (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
        ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆
        (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame) := by
  intro rf0 svW
  have hCal4Off : (spF + (-64#32)) + 48#32 = spF + (-16#32) := by rw [BitVec.add_assoc]; rfl
  have hCal4Al : (spF + (-16#32)).toNat % 4 = 0 := by
    rw [← hCal4Off]; exact bv32_al_off_vr hCalSr hCalAl (by decide) (by decide)
  have hCal4Sr : InSramSpan (spF + (-16#32)) 16 := by
    rw [← hCal4Off]; exact inSramSpan_sub_vr hCalSr (off := 48) (len := 16) (by decide)
  -- A1: Prologue + Init (`0x6001_2cfe..0x6001_2e06`)
  let frA1 := (CryptoRegionV2.word (spF + (-64#32)) 12 cal16W).asSep ⋆
    (CryptoRegionV2.word (spF + 624#32) 16 s624W).asSep ⋆
    (CryptoRegionV2.word (spF + 880#32) 16 s880W).asSep ⋆
    (CryptoRegionV2.word (spF + 1136#32) 32 s1136W).asSep ⋆
    (CryptoRegionV2.word (spF + 3976#32) 16 s3976W).asSep ⋆
    (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frame
  obtain ⟨k1, s1, cal4_1, hB1, hL1, hP1, hSp1, hS2_1, hS3_1, hS4_1, hS6_1, hS7_1, hLy1, hM1⟩ :=
    vr_seg_a1_init env (frame := frA1) hLay hPc hSp hA0 hA1 hA2 hA3 hA4 hA5 hRa hSpAl hSpSr
      hCal4Al hCal4Sr hVkNW hSigNW
      (by rw [cal16_split_a3 spF cal16W] at hMem
          exact sep_rw (sep_sega_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hMem)
  obtain ⟨cal16_1, hC16_1⟩ := cal16_merge_a3 spF cal16W cal4_1
  -- A2: Streaming `update(msg)` (`0x6001_2e06..0x6001_2eee`)
  let RL := (List.range 32).map sigB
  let pkL := (List.range 32).map pkB
  let frA2 := (CryptoRegionV2.byte (spF + 176#32) 32 pkB).asSep ⋆
    ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
    (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
    (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 624#32) 16 s624W).asSep ⋆
    (CryptoRegionV2.word (spF + 880#32) 16 s880W).asSep ⋆
    (CryptoRegionV2.word (spF + 1136#32) 32 s1136W).asSep ⋆
    (CryptoRegionV2.word (spF + 3976#32) 16 s3976W).asSep ⋆
    (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
    (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
    ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
    (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
    (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame
  obtain ⟨k2, s2, cal16_2, bufF, pfxU, hB2, hL2, hOrdU, hRdsU, _, hP2, hSp2, hS2_2, hS3_2, hS7_2,
    hLy2, hBufF, hM2⟩ :=
    vr_seg_a2_update env cc (frame := frA2) (R := RL) (pk := pkL) (msg := msg)
      hLy1 hLive (by simp [RL]) (by simp [pkL]) hMsgLt hMsgNW hRemAl hP1 hSp1 hS2_1 hS3_1 hS4_1
      hS6_1 hS7_1 hSpAl hSpSr hCalAl hCalSr
      (by dsimp only [frA1] at hM1
          have hM1' : s1.mach.data.dmem =⋆
              ((CryptoRegionV2.word (spF + (-64#32)) 12 cal16W).asSep ⋆
               (CryptoRegionV2.word (spF + (-16#32)) 4 cal4_1).asSep) ⋆
              vrSha512StateSep (spF + 8#32) 0 (s2416W 7)
                (fun i => if i < (if prehashed then 98 else 64)
                  then (vrSha512Prefix prehashed RL pkL).getD i 0 else 0)
                (if prehashed then 98 else 64) (fun i => wordBytes s2416W (161 + i)) ⋆
              vrSha512StateSep (spF + 2416#32) 0 (s2416W 7)
                (fun i => if i < (if prehashed then 98 else 64)
                  then (vrSha512Prefix prehashed RL pkL).getD i 0 else 0)
                (if prehashed then 98 else 64) (fun i => wordBytes s2416W (161 + i)) ⋆
              (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ frA2 :=
            sep_rw (sep_sega_2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hM1
          rw [hC16_1] at hM1'; exact hM1')
  -- A3: Finalize (`0x6001_2eee..0x6001_30ca`)
  let ch := vrSha512Challenge prehashed RL pkL msg
  let frA3 :=
    vrSha512StateSep (spF + 8#32) (ch.length / 128) (s2416W 7) bufF (ch.length % 128)
      (fun i => wordBytes s2416W (161 + i)) ⋆
    (CryptoRegionV2.byte (spF + 176#32) 32 pkB).asSep ⋆
    ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
    (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
    (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
    (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
    ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
    (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
    (CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆
    (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frame
  obtain ⟨k3, s3, cal16_3, buf1, s1136', pfxF, hB3, hL3, hOrdF, hRdsF, _, hP3, hSp3, hS2_3, hS7_3,
    hLy3, hM3⟩ :=
    vr_seg_a3_finalize env cc (frame := frA3) (R := RL) (pk := pkL) (msg := msg)
      hLy2 hLive (by simp [RL]) (by simp [pkL]) hMsgLt hP2 hSp2 hS2_2 hS3_2 hS7_2 hSpAl hSpSr
      hCalAl hCalSr hBufF
      (by dsimp only [frA2] at hM2
          rw [wordRegionV2_eq_byteRegionV2 (spF + 624#32) 16 s624W,
              wordRegionV2_eq_byteRegionV2 (spF + 880#32) 16 s880W,
              wordRegionV2_eq_byteRegionV2 (spF + 1136#32) 32 s1136W,
              wordRegionV2_eq_byteRegionV2 (spF + 3976#32) 16 s3976W] at hM2
          exact sep_rw (sep_sega_3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hM2)
  -- A4: Digest readout (`0x6001_30ca..0x6001_311a`)
  let frA4 := (CryptoRegionV2.byte (spF + 1136#32) 128 s1136').asSep ⋆ frA3
  obtain ⟨k4, s4, cal16_4, hW, pfxR, hB4, hL4, hPfxREq, hOrdR, hP4, hSp4, hS1_4, hS2_4, hS7_4,
    hLy4, hM4⟩ :=
    vr_seg_a4_digest env (frame := frA4) hLy3 hP3 hSp3 hS2_3 hS7_3 hSpAl hSpSr hCalAl hCalSr
      (sep_rw (by dsimp only [frA4]; ac_rfl) hM3)
  let pfxWr := pfxF ++ pfxU ++ [.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32]
  have hLogAll : s4.mmioLog = (pfxR ++ pfxWr) ++ st.mmioLog := by
    rw [hL4, hL3, hL2, hL1]; dsimp only [pfxWr]; simp [List.append_assoc]
  have hRdsWr : ∀ a v w, MmioEvent.read a v w ∈ pfxWr → a = 0x4002_b00c#32 := by
    intro a v w hm; dsimp only [pfxWr] at hm
    rcases List.mem_append.mp hm with hFU | hW0
    · exact (List.mem_append.mp hFU).elim (hRdsF a v w) (hRdsU a v w)
    · simp only [List.mem_singleton] at hW0; cases hW0
  have hOrdAll : HasOrderedMmio (pfxR ++ pfxWr)
      (vrSha512StreamWrites prehashed RL pkL msg ++
       (List.range 16).map fun j =>
         MmioEvent.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) (hW j) 32) := by
    have h1 := hasOrderedMmio_join_vr (hasOrderedMmio_singleton_vr
      (.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32)) hOrdU
    have h2 := hasOrderedMmio_join_vr h1 hOrdF
    have h3 := hasOrderedMmio_join_vr h2 hOrdR
    unfold vrSha512StreamWrites; dsimp only [pfxWr]
    simpa only [List.append_assoc] using h3
  dsimp only [frA4, frA3] at hM4
  have hB168 : ∀ (p : BitVec 32) (b : Nat → UInt8),
      (CryptoRegionV2.byte p 168 b).asSep = (CryptoRegionV2.word p 42 (leBytesToWord b)).asSep :=
    fun p b => (wordRegionV2_leBytesToWord_eq_byte p 42 b).symm
  have hW1136 : (CryptoRegionV2.byte (spF + 1136#32) 128 s1136').asSep =
      (CryptoRegionV2.word (spF + 1136#32) 32 (leBytesToWord s1136')).asSep :=
    (wordRegionV2_leBytesToWord_eq_byte (spF + 1136#32) 32 s1136').symm
  rw [vrSha512StateSep_eq_byte168 (spF + 8#32), vrSha512StateSep_eq_byte168 (spF + 2416#32),
      hB168 (spF + 8#32), hB168 (spF + 2416#32), hW1136] at hM4
  have hM4' := sep_rw (sep_sega_4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hM4
  exact ⟨_, s4, cal16_4, _, _, _, hW, pfxR, pfxWr,
    ((hB1.trans hB2).trans hB3).trans hB4, hLogAll, hPfxREq, hRdsWr, hOrdAll,
    hP4, hSp4, hS1_4, hS2_4, hS7_4, hLy4, hM4'⟩

end -- public section

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_raw_seg_a_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_raw_seg_a_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
