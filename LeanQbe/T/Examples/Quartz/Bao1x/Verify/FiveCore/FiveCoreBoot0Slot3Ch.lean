/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0ValCommon
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyPrehashedProof
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Finale
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Slot 3 Two-Stage `CombohashPrehashedConsistent` Bridge (`FiveCoreBoot0Slot3Ch`)

Upgrades `fiveCore_verify_ph_exec`'s `PrehashedMmioConsistent` into `Boot0ValidateSound`'s full
two-stage `CombohashPrehashedConsistent` (`CombohashDigestSegment` + `CombohashDigestSegmentAsc`)
directly on `bao1x-boot0.img` for Slot 3 (`dev.key`, `vexStage1SignedPayloadBytes`, `vexSlotChalMsg
3`),
composing `bao1xBoot0_internalSignature_tryFrom_correct`, `bao1xBoot0_memcpy_unaligned_64_from1`,
`bao1xBoot0_memcpy_aligned_correct`, `bao1xBoot0_sha512_finalize_framed_withPad`,
`bao1xBoot0_verify_raw_correct`, `bao1xBoot0_memcmp_correct`, and
`prehashedMmioConsistent_split_reads`!

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero overrides).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

private noncomputable def s3ch_tr_pro : PhTrace := [
  (0x60006c72#32, 2, .ADDI .sp .sp (.int64 (-320))),
  (0x60006c74#32, 4, .SW .ra ⟨.sp, (.int64 316)⟩), (0x60006c78#32, 4, .SW .s0 ⟨.sp, (.int64 312)⟩),
  (0x60006c7c#32, 4, .SW .s1 ⟨.sp, (.int64 308)⟩), (0x60006c80#32, 2, .ADD .s1 .x0 .a1),
  (0x60006c82#32, 2, .ADD .s0 .x0 .a0), (0x60006c84#32, 2, .ADDI .a0 .sp (.int64 136)),
  (0x60006c86#32, 2, .ADD .a1 .x0 .a2), (0x60006c88#32, 4, .AUIPC .ra (.int64 0xb)),
  (0x60006c8c#32, 4, .JALR .ra .ra (.int64 (-70)))]
private noncomputable def s3ch_tr_chk : PhTrace :=
  [(0x60006c90#32, 4, .LBU .a0 ⟨.sp, (.int64 136)⟩)]
private noncomputable def s3ch_tr_c1 : PhTrace := [
  (0x60006c9a#32, 4, .ADDI .a1 .sp (.int64 137)), (0x60006c9e#32, 2, .ADDI .a0 .sp (.int64 8)),
  (0x60006ca0#32, 4, .ADDI .a2 .x0 (.int64 64)), (0x60006ca4#32, 4, .AUIPC .ra (.int64 0xd)),
  (0x60006ca8#32, 4, .JALR .ra .ra (.int64 336))]
private noncomputable def s3ch_tr_c2 : PhTrace := [
  (0x60006cac#32, 2, .ADDI .a0 .sp (.int64 136)), (0x60006cae#32, 4, .ADDI .a2 .x0 (.int64 168)),
  (0x60006cb2#32, 2, .ADD .a1 .x0 .s1), (0x60006cb4#32, 4, .AUIPC .ra (.int64 0xd)),
  (0x60006cb8#32, 4, .JALR .ra .ra (.int64 320))]
private noncomputable def s3ch_tr_c3 : PhTrace := [
  (0x60006cbc#32, 2, .ADDI .a0 .sp (.int64 72)), (0x60006cbe#32, 2, .ADDI .a1 .sp (.int64 136)),
  (0x60006cc0#32, 4, .AUIPC .ra (.int64 0x0)), (0x60006cc4#32, 4, .JALR .ra .ra (.int64 66))]
private noncomputable def s3ch_tr_c4 : PhTrace := [
  (0x60006cc8#32, 2, .ADDI .a0 .sp (.int64 136)), (0x60006cca#32, 2, .ADDI .a2 .sp (.int64 8)),
  (0x60006ccc#32, 2, .ADDI .a3 .x0 (.int64 1)), (0x60006cce#32, 2, .ADDI .a4 .sp (.int64 72)),
  (0x60006cd0#32, 4, .ADDI .a5 .x0 (.int64 64)), (0x60006cd4#32, 2, .ADD .a1 .x0 .s0),
  (0x60006cd6#32, 4, .AUIPC .ra (.int64 0xc)), (0x60006cda#32, 4, .JALR .ra .ra (.int64 40))]
private noncomputable def s3ch_tr_c5 : PhTrace := [
  (0x60006cde#32, 2, .ADDI .a0 .sp (.int64 136)), (0x60006ce0#32, 2, .ADDI .a1 .sp (.int64 8)),
  (0x60006ce2#32, 4, .ADDI .a2 .x0 (.int64 32)), (0x60006ce6#32, 4, .AUIPC .ra (.int64 0xd)),
  (0x60006cea#32, 4, .JALR .ra .ra (.int64 238))]
private noncomputable def s3ch_tr_sltu : PhTrace := [(0x60006cee#32, 4, .SLTU .a0 .x0 .a0)]
private noncomputable def s3ch_tr_epi : PhTrace := [
  (0x60006cf2#32, 4, .LW .ra ⟨.sp, (.int64 316)⟩), (0x60006cf6#32, 4, .LW .s0 ⟨.sp, (.int64 312)⟩),
  (0x60006cfa#32, 4, .LW .s1 ⟨.sp, (.int64 308)⟩), (0x60006cfe#32, 2, .ADDI .sp .sp (.int64 320))]

private theorem s3ch_chk_all :
    boot0CheckTrace s3ch_tr_pro ∧ boot0CheckTrace s3ch_tr_chk ∧
    boot0CheckTrace s3ch_tr_c1 ∧ boot0CheckTrace s3ch_tr_c2 ∧ boot0CheckTrace s3ch_tr_c3 ∧
    boot0CheckTrace s3ch_tr_c4 ∧ boot0CheckTrace s3ch_tr_c5 ∧ boot0CheckTrace s3ch_tr_sltu ∧
    boot0CheckTrace s3ch_tr_epi ∧
    boot0FetchDecode 0x60006c94#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 6)⟩) ∧
    boot0FetchDecode 0x60006d00#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem s3ch_split80 (spF : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word spF 80 w).asSep =
      (CryptoRegionV2.word spF 2 w).asSep ⋆
      (CryptoRegionV2.byte (spF + 8#32) 64 (wordBytes (fun i => w (2 + i)))).asSep ⋆
      (CryptoRegionV2.word (spF + 72#32) 16 (fun i => w (18 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 136#32) 42 (fun i => w (34 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 304#32) 1 (fun i => w (76 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 308#32) 3 (fun i => w (77 + i))).asSep := by
  rw [wordRegionV2_split_at spF 2 78 w (by decide),
      show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
      wordRegionV2_split_at (spF + 8#32) 16 62 (fun i => w (2 + i)) (by decide),
      show (spF + 8#32) + BitVec.ofNat 32 (4 * 16) = spF + 72#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_eq_byteRegionV2 (spF + 8#32) 16 (fun i => w (2 + i)),
      wordRegionV2_congr (spF + 72#32) 62 (fun i => w (2 + (16 + i))) (fun i => w (18 + i))
        (fun i _ => by congr 1; omega),
      wordRegionV2_split_at (spF + 72#32) 16 46 (fun i => w (18 + i)) (by decide),
      show (spF + 72#32) + BitVec.ofNat 32 (4 * 16) = spF + 136#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_congr (spF + 136#32) 46 (fun i => w (18 + (16 + i))) (fun i => w (34 + i))
        (fun i _ => by congr 1; omega),
      wordRegionV2_split_at (spF + 136#32) 42 4 (fun i => w (34 + i)) (by decide),
      show (spF + 136#32) + BitVec.ofNat 32 (4 * 42) = spF + 304#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_congr (spF + 304#32) 4 (fun i => w (34 + (42 + i))) (fun i => w (76 + i))
        (fun i _ => by congr 1; omega),
      wordRegionV2_split_at (spF + 304#32) 1 3 (fun i => w (76 + i)) (by decide),
      show (spF + 304#32) + BitVec.ofNat 32 (4 * 1) = spF + 308#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_congr (spF + 308#32) 3 (fun i => w (76 + (1 + i))) (fun i => w (77 + i))
        (fun i _ => by congr 1; omega)]
  sep_perm

private theorem s3ch_glue80 (spF : BitVec 32)
    (w0 : Nat → BitVec 32) (bSig : Nat → UInt8)
    (wDig wScr wPad wSv : Nat → BitVec 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word spF 2 w0).asSep ⋆
      (CryptoRegionV2.byte (spF + 8#32) 64 bSig).asSep ⋆
      (CryptoRegionV2.word (spF + 72#32) 16 wDig).asSep ⋆
      (CryptoRegionV2.word (spF + 136#32) 42 wScr).asSep ⋆
      (CryptoRegionV2.word (spF + 304#32) 1 wPad).asSep ⋆
      (CryptoRegionV2.word (spF + 308#32) 3 wSv).asSep =
      (CryptoRegionV2.word spF 80 w).asSep := by
  rw [byteRegionV2_eq_wordRegionV2 (spF + 8#32) 16 bSig]
  obtain ⟨u1, h1⟩ := wordRegionV2_glue2 (spF + 304#32) 1 3 wPad wSv (by decide)
  rw [show (spF + 304#32) + BitVec.ofNat 32 (4 * 1) =
    spF + 308#32 by rw [BitVec.add_assoc]; rfl] at h1
  obtain ⟨u2, h2⟩ := wordRegionV2_glue2 (spF + 136#32) 42 4 wScr u1 (by decide)
  rw [show (spF + 136#32) + BitVec.ofNat 32 (4 * 42) =
    spF + 304#32 by rw [BitVec.add_assoc]; rfl] at h2
  obtain ⟨u3, h3⟩ := wordRegionV2_glue2 (spF + 72#32) 16 46 wDig u2 (by decide)
  rw [show (spF + 72#32) + BitVec.ofNat 32 (4 * 16) =
    spF + 136#32 by rw [BitVec.add_assoc]; rfl] at h3
  obtain ⟨u4, h4⟩ := wordRegionV2_glue2 (spF + 8#32) 16 62 (bytesWord bSig) u3 (by decide)
  rw [show (spF + 8#32) + BitVec.ofNat 32 (4 * 16) =
    spF + 72#32 by rw [BitVec.add_assoc]; rfl] at h4
  obtain ⟨u5, h5⟩ := wordRegionV2_glue2 spF 2 78 w0 u4 (by decide)
  rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl] at h5
  exact ⟨u5, by rw [← h5, ← h4, ← h3, ← h2, ← h1]; sep_perm⟩

private theorem s3ch_hasOrderedMmio_rev_append :
    ∀ (l rest : List (MmioEvent 32)), HasOrderedMmio (l.reverse ++ rest) l
  | [], _ => trivial
  | [e], rest => by simp [HasOrderedMmio]
  | e :: e' :: es, rest => by
    unfold HasOrderedMmio
    refine ⟨(e' :: es).reverse, rest, ?_,
      s3ch_hasOrderedMmio_rev_append (e' :: es) [] |> fun h => ?_⟩
    · simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    · simpa only [List.append_nil] using h

private theorem s3ch_hasOrderedMmio_append_left {full : List (MmioEvent 32)} :
    ∀ (a b : List (MmioEvent 32)), HasOrderedMmio full (a ++ b) → HasOrderedMmio full a
  | [], _, _ => trivial
  | [e], [], h => h
  | [e], _ :: _, ⟨pfx, sfx, hEq, _⟩ => by rw [hEq]; simp [HasOrderedMmio]
  | e :: e' :: as, b, ⟨pfx, sfx, hEq, hRest⟩ =>
    ⟨pfx, sfx, hEq, s3ch_hasOrderedMmio_append_left (e' :: as) b hRest⟩

private theorem s3ch_hasOrderedMmio_cons_tail {full : List (MmioEvent 32)} {x : MmioEvent 32} :
    ∀ {xs : List (MmioEvent 32)}, HasOrderedMmio full (x :: xs) → HasOrderedMmio full xs
  | [], _ => trivial
  | y :: ys, ⟨pfx, sfx, hEq, hRest⟩ => by
    rw [hEq]
    have hApp : ∀ (l1 l2 req : List (MmioEvent 32)),
      HasOrderedMmio l1 req → HasOrderedMmio (l1 ++ l2) req := by
      intro l1 l2 req; induction req generalizing l1 l2 with
      | nil => intro _; trivial
      | cons a as ih =>
        cases as with
        | nil => intro h; exact List.mem_append_left l2 h
        | cons b bs =>
            rintro ⟨p, s, hp, hr⟩; exact ⟨p, s ++ l2,
            by rw [hp, List.append_assoc, List.cons_append], hr⟩
    exact hApp pfx (x :: sfx) (y :: ys) hRest

private theorem s3ch_prefixWrites_128 (b : List UInt8) (h : b.length = 128) :
    CombohashDriver.combohashPrefixWrites b = combohashSha512ChunkWrites b 1 := by
  unfold CombohashDriver.combohashPrefixWrites
  rw [h, show (128 / 128 : Nat) = 1 by decide]
  unfold CombohashDriver.combohashPrefixWritesAux
  dsimp only
  rw [h, show (128 / 128 : Nat) = 1 by decide, ite_eq_right (by decide : ¬(1 = 0)),
      show min 1 4 = 1 by decide, show 128 * 1 = 128 by decide,
      List.take_of_length_le (Nat.le_of_eq h)]
  unfold CombohashDriver.combohashPrefixWritesAux
  simp only [List.append_nil]; rfl

private theorem s3ch_vrStream_eq (R pk msg : List UInt8)
    (hR : R.length = 32) (hPk : pk.length = 32) (hMsg : msg.length = 64) :
    let chal := ed25519phDom2 1 [] ++ R ++ pk ++ msg
    vrSha512StreamWrites true R pk msg =
      MmioEvent.write (HW_COMBOHASH_BASE +
        0x14#32) 4#32 32 :: combohashBlockStreamWrites (sha512Pad chal) := by
  intro chal
  have hChalEq : vrSha512Challenge true R pk msg = chal := by
    unfold vrSha512Challenge vrSha512Prefix chal ed25519phDom2
    simp only [↓reduceIte, List.length_nil, List.append_nil, List.append_assoc]; rfl
  have hChalLen : chal.length = 162 := by
    dsimp only [chal, ed25519phDom2]; simp [List.length_append, hR, hPk, hMsg]; rfl
  have hPadLen : (sha512Pad chal).length = 256 := by
    unfold sha512Pad; simp [List.length_append, hChalLen]; decide
  have hTake128 : (sha512Pad chal).take 128 = chal.take 128 := by
    unfold sha512Pad
    rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by omega)]
  have hLenT : (chal.take 128).length = 128 := by simp [hChalLen]
  have hLenD : ((sha512Pad chal).drop 128).length = 128 := by simp [hPadLen]
  unfold vrSha512StreamWrites vrSha512UpdWrites vrSha512FinWrites
  dsimp only [vrCombohashPrefixWrites]
  rw [hChalEq, hMsg, hChalLen]
  simp only [show ¬(64 < 30) by decide, show (64 - 30) / 128 = 0 by decide,
    show 162 / 128 = 1 by decide, show 128 * 1 = 128 by decide, show 162 % 128 < 112 by decide,
    ↓reduceIte, List.append_nil, List.singleton_append]
  rw [s3ch_prefixWrites_128 _ hLenT, s3ch_prefixWrites_128 _ hLenD]
  unfold combohashBlockStreamWrites
  rw [hPadLen, show 256 / 128 = 2 by decide]
  unfold combohashBlockStreamWritesAux; rw [hTake128]
  unfold combohashBlockStreamWritesAux
  rw [List.take_of_length_le (Nat.le_of_eq hLenD)]
  unfold combohashBlockStreamWritesAux
  simp only [List.append_nil, List.cons_append]

private theorem s3ch_step_beq_x0_taken (env : MmioEnv 32) {st : MmioState 32}
    (hPc : st.mach.pc = pc64 0x60006c94#32) (hA0 : st.mach.data.regs.get .a0 = 0#32)
    (hDec : boot0FetchDecode 0x60006c94#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 6)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 0x60006c9a#32 ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 0x60006c9a#32⟩
      mmioLog := st.mmioLog
      tick := st.tick + 1 }
  refine ⟨st', boot0Step_of_eval hPc hDec (fun uCause => ?_), rfl, rfl, rfl, rfl⟩
  unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
  dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st']
  rw [hA0, regFile_get_x0]; rfl

private theorem s3ch_vexR_len : vexRBytes.length = 32 := rfl
private theorem s3ch_vexS_len : vexSBytes.length = 32 := rfl
private theorem s3ch_map_r :
    (List.range 32).map (fun i => (vexRBytes ++ vexSBytes).getD i 0) = vexRBytes := by
  apply List.ext_getElem (by simp [s3ch_vexR_len])
  intro i hi _; simp only [List.getElem_map, List.getElem_range]
  have hi' : i < vexRBytes.length := by rw [s3ch_vexR_len]; simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', List.getElem?_eq_getElem hi']; rfl
private theorem s3ch_map_s :
    (List.range 32).map (fun i => (vexRBytes ++ vexSBytes).getD (32 + i) 0) = vexSBytes := by
  apply List.ext_getElem (by simp [s3ch_vexS_len])
  intro i hi _; simp only [List.getElem_map, List.getElem_range]
  have hi' : i < vexSBytes.length := by rw [s3ch_vexS_len]; simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [s3ch_vexR_len]; omega),
      show 32 + i - vexRBytes.length = i by rw [s3ch_vexR_len]; omega,
        List.getElem?_eq_getElem hi']; rfl

private theorem s3ch_carve_st {x : BitVec 32} {st : MmioState 32}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hVk : MemHasVerifyingKey st.mach.data.dmem 0x611f_f5c4#32 (bao1xBoot0Pubkeys ⟨3,
      by decide⟩).pk)
    (hHasher : ∀ (i : Nat)
      (hi : i < (sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2).length),
      st.mach.data.dmem.get? (0x611f_f754#32 + BitVec.ofNat 32 i) =
        some ((sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2)[i]))
    (hSig : ∀ i < 64, st.mach.data.dmem.get? (0x611f_f714#32 + BitVec.ofNat 32 i) =
      some ((vexRBytes ++ vexSBytes).getD i 0)) :
    let spCal : BitVec 32 := 0x611f_d5ec#32
    let calWords : Nat := 1856
    let pkB : Nat → UInt8 :=
      fun i => UInt8.ofBitVec ((bao1xBoot0Pubkeys ⟨3, by decide⟩).pk.extractLsb' (8 * i) 8)
    let sigB : Nat → UInt8 := fun i => (vexRBytes ++ vexSBytes).getD i 0
    let hasherBs :=
      CombohashDriver.sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2
    let hasherW : Nat → BitVec 32 := fun j => CombohashDriver.bytesU32LEAt hasherBs (4 * j)
    ∃ (stTotW axW ayW azW atW : Nat → BitVec 32) (P : ExtPoint) (r5 : Mem 32),
      Fe2625Bnd (2 ^ 26) axW ∧ Fe2625Bnd (2 ^ 26) ayW ∧ Fe2625Bnd (2 ^ 26) azW ∧
        Fe2625Bnd (2 ^ 26) atW ∧
      feVal axW % p25519 = P.X % p25519 ∧ feVal ayW % p25519 = P.Y % p25519 ∧
      feVal azW % p25519 = P.Z % p25519 ∧ feVal atW % p25519 = P.T % p25519 ∧
      LayoutPreservingFrame spCal (calWords + 80)
        (VerifyingKeyRegion 0x611f_f5c4#32 pkB axW ayW azW atW ⋆
         (CryptoRegionV2.word 0x611f_f754#32 42 hasherW).asSep ⋆
         (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r5) ∧
      (st.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords stTotW).asSep ⋆
        (CryptoRegionV2.word (spCal +
          BitVec.ofNat 32 (4 * calWords)) 80 (fun i => stTotW (calWords + i))).asSep ⋆
        VerifyingKeyRegion 0x611f_f5c4#32 pkB axW ayW azW atW ⋆
        (CryptoRegionV2.word 0x611f_f754#32 42 hasherW).asSep ⋆
        (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r5) := by
  intro spCal calWords pkB sigB hasherBs hasherW
  have hSpCalSram : InSramSpan spCal (4 * (calWords + 80)) := ⟨by decide, by decide⟩
  obtain ⟨stTotW, r1, hS1, hOut1, _⟩ :=
    cw_mem_carve_sram_words st.mach.data.dmem st.mach.data.dmem spCal (calWords + 80)
      hInv.2.1 hSpCalSram (fun _ _ => rfl)
  obtain ⟨A0, P, axW, ayW, azW, atW, r2, hDecA0, hPV, hPEqA, hBX, hBY, hBZ, hBT, hAX, hAY, hAZ, hAT,
    hSVk, hOut2, _⟩ :=
    cw_verifyingKey_carve (dmem := r1) (vkPtr := 0x611f_f5c4#32) (by decide)
      (cw_memHasVerifyingKey_of_agree (fun i hi =>
        hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi)) hVk)
  have hHLen : hasherBs.length = 4 * 42 :=
    CombohashDriver.sha512HasherStateBytesWithPad_length vexStage1SignedPayloadBytes valPad1 valPad2
      rfl rfl
  obtain ⟨r3, hSH, hOut3, _⟩ :=
    cw_mem_carve_at r2 0x611f_f754#32 hasherBs (by omega) (fun i hi => by
      have hi168 : i < 168 := by omega
      rw [hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi168),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi168)]
      exact hHasher i hi)
  rw [← wordRegionV2_bytesU32LEAt 0x611f_f754#32 42 hasherBs hHLen] at hSH
  obtain ⟨r4, hSSig, hOut4, _⟩ :=
    cw_mem_carve_byte r3 0x611f_f714#32 64 sigB (by decide) (fun i hi => by
    rw [hOut3 _ (by have := disjointSpan_sub_ge (a1 := 0x611f_f754#32) (n1 := 168)
                      (a2 := 0x611f_f714#32) (n2 := 64) (by decide) (by decide)
                        (Or.inr (by decide)) hi
                    omega),
        hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
        hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi)]
    exact hSig i hi)
  obtain ⟨r5, hSRoL, _, _⟩ := cw_mem_carve_rodata st.mach.data.dmem r4 RODATA_BASEPOINT_L_OFF 36
    hInv.1 (by decide) (fun i hi => by
      rw [hOut4 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut3 _ (by have := disjointSpan_sub_ge (a1 := 0x611f_f754#32) (n1 := 168)
                        (a2 := BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) (n2 := 36)
                        (by decide) (by decide) (Or.inr (by decide)) hi; omega),
          hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi)])
  have hChRest :=
    cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2 hSVk hSH) hSSig) hSRoL
  have hLayF : LayoutPreservingFrame spCal (calWords + 80)
      (VerifyingKeyRegion 0x611f_f5c4#32 pkB axW ayW azW atW ⋆
       (CryptoRegionV2.word 0x611f_f754#32 42 hasherW).asSep ⋆
       (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r5) :=
    cw_layoutPreservingFrame hInv.1 hSpCalSram fun m hm a ha => by
      have hEqM : m = r1 :=
        cw_sep_det_pair (cw_sep_det_pair (cw_sep_det_pair (cw_sep_det_pair
          (cw_sep_det_vk _ _ _ _ _ _) (cw_sep_det_region _))
          (cw_sep_det_region _)) (cw_sep_det_region _)) (cw_sep_det_eq _) m r1 hm hChRest
      rw [hEqM]; exact hOut1 a ha
  have hAll := cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2
    (cw_carve_sep_chain2 hS1 hSVk) hSH) hSSig) hSRoL
  rw [wordRegionV2_split_at spCal calWords 80 stTotW (by decide)] at hAll
  exact ⟨stTotW, axW, ayW, azW, atW, P, r5, hBX, hBY, hBZ, hBT, hAX, hAY, hAZ, hAT, hLayF, hAll⟩

private theorem s3ch_epilogue_ret (env : MmioEnv 32) {st12 : MmioState 32}
    {vrW' svW1 : Nat → BitVec 32} {rCalcB sigB : Nat → UInt8}
    {pRest : Mem 32 → Prop}
    (hPc12 : st12.mach.pc = pc64 0x60006cde#32)
    (hSp12 : st12.mach.data.regs.get .sp =
      (0x611f_d5ec#32 : BitVec 32) + BitVec.ofNat 32 (4 * 1856))
    (hSv2 : svW1 2 = 0x6000_b66a#32)
    (hM12 : st12.mach.data.dmem =⋆
      (CryptoRegionV2.word 0x611f_d5ec#32 1856 vrW').asSep ⋆
      (CryptoRegionV2.byte (0x611f_f2ec#32 + 136#32) 32 rCalcB).asSep ⋆
      (CryptoRegionV2.byte (0x611f_f2ec#32 + 8#32) 64 sigB).asSep ⋆
      (CryptoRegionV2.word (0x611f_f2ec#32 + 308#32) 3 svW1).asSep ⋆ pRest) :
    ∃ k stF, Boot0Steps env k st12 stF ∧ stF.mmioLog = st12.mmioLog ∧
      stF.mach.pc = pc64 0x6000_b66a#32 := by
  let spCal : BitVec 32 := 0x611f_d5ec#32
  let spF : BitVec 32 := 0x611f_f2ec#32
  obtain ⟨_, _, _, _, _, _, hcC5, hcSltu, hcEpi, _, hRet⟩ := s3ch_chk_all
  have hSp12' : st12.mach.data.regs.get .sp = spF := hSp12.trans (by decide)
  let r12 := mkCryptoRegsV2 st12.mach.data.regs [(.sp, .val spF)]
  have hAg12 : r12.agrees mEmpPh st12.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_singleton] at hp; subst hp; exact ⟨by simp, hSp12', trivial⟩
  obtain ⟨cs13, st13, hT13, hB13, hL13, hPc13, hR13, hD13⟩ :=
    run_ph_alu s3ch_tr_c5 hcC5 hPc12 hAg12 (pc1 := PC_MEMCMP) rfl
  have hEq13 := Option.some.inj hT13
  let pSv1 := (CryptoRegionV2.word (spF + 308#32) 3 svW1).asSep
  let frCmp := (CryptoRegionV2.word spCal 1856 vrW').asSep ⋆
    (CryptoRegionV2.byte (spF + 40#32) 32 (fun i => sigB (32 + i))).asSep ⋆
    pSv1 ⋆ pRest
  have hMCmp : st13.mach.data.dmem =⋆
      (CryptoRegionV2.byte (spF + 136#32) 32 rCalcB).asSep ⋆
      (CryptoRegionV2.byte (spF + 8#32) 32 sigB).asSep ⋆ frCmp := by
    rw [hD13]
    rw [byteRegionV2_split_at (spF + 8#32) 32 32 sigB (by decide),
      show (spF + 8#32) + BitVec.ofNat 32 32 = spF + 40#32 by decide] at hM12
    dsimp only [frCmp, pSv1] at hM12 ⊢; fperm hM12
  obtain ⟨kCmp, st14, hBCmp, hLCmp, hPc14, hSp14', hM14Sep, _⟩ :=
    stepMemcmp32_v2 env st13 frCmp (spF + 136#32) (spF + 8#32) 0x60006cee#32 rCalcB sigB
      hPc13 (evPh hR13 .a0 (v := spF + 136#32) (by rw [← hEq13]; rfl))
      (evPh hR13 .a1 (v := spF + 8#32) (by rw [← hEq13]; rfl))
      (evPh hR13 .a2 (v := 32#32) (by rw [← hEq13]; rfl))
      (evPh hR13 .ra (v := 0x60006cee#32) (by rw [← hEq13]; rfl))
      (by decide) (by decide) (by decide) hMCmp
  have hSp14 : st14.mach.data.regs.get .sp = spF :=
    hSp14'.trans (evPh hR13 .sp (v := spF) (by rw [← hEq13]; rfl))
  let r14 := mkCryptoRegsV2 st14.mach.data.regs [(.a0, .val (st14.mach.data.regs.get .a0))]
  have hAg14 : r14.agrees mEmpPh st14.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_singleton] at hp; subst hp; exact ⟨by simp, rfl, trivial⟩
  obtain ⟨cs15, st15, hT15, hB15, hL15, hPc15, hR15, hD15⟩ :=
    run_ph_alu s3ch_tr_sltu hcSltu hPc14 hAg14 (pc1 := 0x60006cf2#32) rfl
  have hEq15 := Option.some.inj hT15
  let mEpi : CryptoMemV2 :=
    ⟨.word (spF + 308#32) 3 svW1, .empty, .empty, .empty, .empty, .empty⟩
  let rEpi := mkCryptoRegsV2 st15.mach.data.regs [(.sp, .ptr 0 (spF + 308#32) (-308#32))]
  have hAgEpi : rEpi.agrees mEpi st15.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp,
      ((evPh hR15 .sp (v := st14.mach.data.regs.get .sp) (by rw [← hEq15]; rfl)).trans
        hSp14).trans (by decide), rfl⟩
  let frEpi := (CryptoRegionV2.byte (spF + 136#32) 32 rCalcB).asSep ⋆
    (CryptoRegionV2.byte (spF + 8#32) 32 sigB).asSep ⋆
    (CryptoRegionV2.word spCal 1856 vrW').asSep ⋆
    (CryptoRegionV2.byte (spF + 40#32) 32 (fun i => sigB (32 + i))).asSep ⋆ pRest
  have hMEpi : mEpi.Matches frEpi st15.mach.data.dmem := by
    rw [hD15]; exact cryptoMemV2_mk1_matches
      ⟨show (0x611f_f2ec#32 + 308#32 : BitVec 32).toNat % 4 = 0 by decide,
       show (0x611f_f2ec#32 + 308#32 : BitVec 32).toNat + 12 ≤ 2 ^ 32 by decide⟩
      (by dsimp only [frCmp, frEpi, pSv1] at hM14Sep ⊢; fperm hM14Sep)
  obtain ⟨cs16, st16, hT16, hB16, hL16, hPc16, hR16, _⟩ :=
    run_ph_mem s3ch_tr_epi hcEpi hPc15 hAgEpi hMEpi (pc1 := 0x60006d00#32) (m1 := mEpi) rfl
  have hEq16 := Option.some.inj hT16
  obtain ⟨stF, hSF, hLF, hPcF, _, _⟩ := boot0Step_ret env hPc16
    (evPh hR16 .ra (v := svW1 2) (by rw [← hEq16]; rfl))
    (by rw [hSv2]; decide) hRet
  exact ⟨_, stF,
    boot0Steps_trans hB13 (boot0Steps_trans hBCmp
      (boot0Steps_trans hB15 (boot0Steps_trans hB16 (boot0Steps_one hSF)))),
    by rw [hLF, hL16, hL15, hLCmp, hL13], by rwa [hSv2] at hPcF⟩

private theorem s3ch_finish_combohash (env : MmioEnv 32) {nSig kAll : Nat}
    {st stRet stF : MmioState 32}
    {pfxFinR pfxFinPad pfxVRd pfxVWr : List (MmioEvent 32)}
    {rHi rLo rWords : Nat → BitVec 32} {dBytes : List UInt8}
    {finW : List (MmioEvent 32)}
    (hAv : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) nSig st stRet)
    (hNoRev : ∀ m ≥ 1, ∀ s2, Boot0Steps env m stRet s2 → s2.mach.pc ≠ pc64 0x6000_b66a#32)
    (hBAll : Boot0Steps env kAll st stF)
    (hPcF : stF.mach.pc = pc64 0x6000_b66a#32)
    (hLogF : stF.mmioLog = (pfxVRd ++ pfxVWr) ++ (pfxFinR ++ pfxFinPad) ++ st.mmioLog)
    (hFinWrites : HasOrderedMmio (pfxFinR ++ pfxFinPad) finW)
    (hFinWEq : finW = CombohashDriver.combohashBlockStreamWrites
      ((sha512Pad vexStage1SignedPayloadBytes).drop
        (128 * (vexStage1SignedPayloadBytes.length / 128))))
    (hFinREq : pfxFinR = ((List.range 8).map fun w =>
      [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
       MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w))
         (rLo w) 32]).flatten.reverse)
    (hFinPadRds : ∀ a v w, MmioEvent.read a v w ∈ pfxFinPad →
      a = CombohashDriver.COMBOHASH_SFR_FR)
    (hFinDig :
      CombohashReadsMatch (pfxFinR ++ pfxFinPad) vexStage1SignedPayloadBytes →
      dBytes = sha512 vexStage1SignedPayloadBytes)
    (hVRdEq : pfxVRd = ((List.range 16).map fun j =>
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
        (rWords j) 32).reverse)
    (hVWrRds : ∀ a v w, MmioEvent.read a v w ∈ pfxVWr →
      a = CombohashDriver.COMBOHASH_SFR_FR)
    (hVRWrites : HasOrderedMmio (pfxVRd ++ pfxVWr)
      (vrSha512StreamWrites true
        ((List.range 32).map (fun i => (vexRBytes ++ vexSBytes).getD i 0))
        ((List.range 32).map (fun i =>
          UInt8.ofBitVec ((bao1xBoot0Pubkeys ⟨3, by decide⟩).pk.extractLsb' (8 * i) 8)))
        dBytes ++
        (List.range 16).map fun j =>
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
            (rWords j) 32))
    (hPhCon : PrehashedMmioConsistent st stRet vexStage1SignedPayloadBytes
      (vexSlotChalMsg ⟨3, by decide⟩)) :
    CombohashPrehashedConsistent env nSig st stRet vexStage1SignedPayloadBytes
      (ed25519phDom2 1 [] ++ (bv512ToLEBytes vexStage1SigHeader.signature).take 32 ++
        bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk ++
        sha512 vexStage1SignedPayloadBytes) := by
  have hLe : nSig ≤ kAll := Classical.byContradiction fun hGt => by
    have hAvK := hAv.2 kAll (by omega) stF hBAll
    have hP : pc32 stF = 0x6000_b66a#32 := by unfold pc32; rw [hPcF, pc32_pc64]
    rw [hP] at hAvK; revert hAvK; decide
  have hEqN : nSig = kAll := Classical.byContradiction fun hNe =>
    hNoRev (kAll - nSig) (by omega) stF (boot0Steps_suffix_of_le hAv.1 hBAll hLe) hPcF
  have hEqS : stRet = stF := MmioByteSteps.deterministic (hEqN ▸ hAv.1) hBAll
  have hLogAll : stRet.mmioLog = (pfxVRd ++ pfxVWr) ++ (pfxFinR ++ pfxFinPad) ++ st.mmioLog :=
    hEqS ▸ hLogF
  have hChalEq : ed25519phDom2 1 [] ++ (bv512ToLEBytes vexStage1SigHeader.signature).take 32 ++
      bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk ++ sha512 vexStage1SignedPayloadBytes =
      vexSlotChalMsg ⟨3, by decide⟩ := by
    unfold vexSlotChalMsg
    rw [show (bv512ToLEBytes vexStage1SigHeader.signature).take 32 = vexRBytes by decide,
        vexStage1_prehash_sha512_exact]
  rw [hChalEq]
  have hBytesEq : ∀ (bs : List UInt8) (off : Nat),
      CombohashDriver.bytesU32LEAt bs off = bytesU32LEAt bs off := fun _ _ => rfl
  have hBswEq : ∀ bs,
      CombohashDriver.combohashBlockStreamWrites bs = combohashBlockStreamWrites bs := fun bs => by
    have aux : ∀ n l,
        CombohashDriver.combohashBlockStreamWritesAux n l = combohashBlockStreamWritesAux n l := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro l
        unfold CombohashDriver.combohashBlockStreamWritesAux combohashBlockStreamWritesAux
        rw [ih]; rfl
    exact aux _ _
  obtain ⟨hMatchFin, hMatchVR⟩ :=
    prehashedMmioConsistent_split_reads hLogAll hFinREq hFinPadRds hVRdEq hVWrRds hPhCon
  have hDEq : dBytes = vexStage1PhDigest := by
    have h1 := hFinDig hMatchFin; rwa [vexStage1_prehash_sha512_exact] at h1
  have hFinREqExact :
      pfxFinR = (combohashDigestReadEvents (sha512 vexStage1SignedPayloadBytes)).reverse := by
    rw [hFinREq]; unfold combohashDigestReadEvents
    apply congrArg List.reverse; apply congrArg List.flatten
    apply List.map_congr_left; intro w hw; simp only [List.mem_range] at hw
    have hHiMem : MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4))
        (rHi w) 32 ∈ pfxFinR ++ pfxFinPad := by
      apply List.mem_append_left; rw [hFinREq, List.mem_reverse, List.mem_flatten]
      exact ⟨_, List.mem_map_of_mem (List.mem_range.mpr hw), by simp⟩
    have hLoMem : MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w))
        (rLo w) 32 ∈ pfxFinR ++ pfxFinPad := by
      apply List.mem_append_left; rw [hFinREq, List.mem_reverse, List.mem_flatten]
      exact ⟨_, List.mem_map_of_mem (List.mem_range.mpr hw), by simp⟩
    have hHiEq := hMatchFin (2 * w + 1) (by omega) (rHi w)
      (by simpa [show 4 * (2 * w + 1) = 8 * w + 4 by omega] using hHiMem)
    have hLoEq := hMatchFin (2 * w) (by omega) (rLo w)
      (by simpa [show 4 * (2 * w) = 8 * w by omega] using hLoMem)
    rw [hHiEq, hLoEq, hBytesEq, hBytesEq, show 4 * (2 * w + 1) = 8 * w + 4 by omega,
        show 4 * (2 * w) = 8 * w by omega]
  have hVRdEqExact :
      pfxVRd = (combohashDigestReadEventsAsc (sha512 (vexSlotChalMsg ⟨3, by decide⟩))).reverse := by
    rw [hVRdEq]; unfold combohashDigestReadEventsAsc; apply congrArg List.reverse
    apply List.map_congr_left; intro j hj; simp only [List.mem_range] at hj
    have hJMem : MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
        (rWords j) 32 ∈ pfxVRd ++ pfxVWr := by
      apply List.mem_append_left; rw [hVRdEq, List.mem_reverse]
      exact List.mem_map_of_mem (List.mem_range.mpr hj)
    rw [hMatchVR j hj (rWords j) hJMem, hBytesEq]
  rw [hFinWEq, hBswEq] at hFinWrites
  unfold CombohashPrehashedConsistent CombohashDigestSegment CombohashDigestSegmentAsc
  refine ⟨hAv.1, pfxFinR ++ pfxFinPad, pfxVRd ++ pfxVWr, hLogAll, ?_, ?_⟩
  · refine ⟨?_, ?_, fun j v hv => (hMatchFin j.val j.isLt v hv).trans (hBytesEq _ _)⟩
    · revert hFinWrites
      generalize combohashBlockStreamWrites
        ((sha512Pad vexStage1SignedPayloadBytes).drop
          (128 * (vexStage1SignedPayloadBytes.length / 128))) = W
      exact id
    · rw [hFinREqExact]; exact s3ch_hasOrderedMmio_rev_append _ _
  · refine ⟨?_, ?_, fun j v hv => (hMatchVR j.val j.isLt v hv).trans (hBytesEq _ _)⟩
    · have hOrdVr := s3ch_hasOrderedMmio_append_left _ _ hVRWrites
      rw [s3ch_map_r, cw_bv256ToLEBytes_eq_map, hDEq] at hOrdVr
      have hPkLen : (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk).length = 32 := by decide
      have hDigLen : vexStage1PhDigest.length = 64 := rfl
      rw [s3ch_vrStream_eq vexRBytes (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk)
        vexStage1PhDigest s3ch_vexR_len hPkLen hDigLen] at hOrdVr
      have hC3 : ed25519phDom2 1 [] ++ vexRBytes ++
          bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3, by decide⟩).pk ++ vexStage1PhDigest =
          vexSlotChalMsg ⟨3, by decide⟩ := by
        unfold vexSlotChalMsg; rw [vexStage1_prehash_sha512_exact]
      rw [hC3] at hOrdVr
      revert hOrdVr
      generalize combohashBlockStreamWrites (sha512Pad (vexSlotChalMsg ⟨3, by decide⟩)) = W
      exact s3ch_hasOrderedMmio_cons_tail
    · rw [hVRdEqExact]; exact s3ch_hasOrderedMmio_rev_append _ _

public section

/-- **Slot 3 `CombohashPrehashedConsistent` Certificate (`<= std3`):**
Executes all 47 instructions of `VerifyingKey::verify_prehashed` (`0x6000_6c72..0x6000_6d02`)
composing `bao1xBoot0_sha512_finalize_framed_withPad` + `bao1xBoot0_verify_raw_correct` +
`prehashedMmioConsistent_split_reads` to upgrade `PrehashedMmioConsistent` to full two-stage
`CombohashPrehashedConsistent`! -/
theorem fiveCore_slot3_combohash_consistent (env : MmioEnv 32) {x : BitVec 32} {nSig : Nat}
    {st stRet : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_VERIFY_PREHASHED)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hRa : st.mach.data.regs.get .ra = 0x6000_b66a#32)
    (hA0 : st.mach.data.regs.get .a0 = 0x611f_f5c4#32)
    (hA1 : st.mach.data.regs.get .a1 = 0x611f_f754#32)
    (hA2 : st.mach.data.regs.get .a2 = 0x611f_f714#32)
    (hVk : MemHasVerifyingKey st.mach.data.dmem 0x611f_f5c4#32 (bao1xBoot0Pubkeys ⟨3,
      by decide⟩).pk)
    (hHasher : ∀ (i : Nat)
      (hi : i < (sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2).length),
      st.mach.data.dmem.get? (0x611f_f754#32 + BitVec.ofNat 32 i) =
        some ((sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2)[i]))
    (hSig : ∀ i < 64, st.mach.data.dmem.get? (0x611f_f714#32 + BitVec.ofNat 32 i) =
      some ((vexRBytes ++ vexSBytes).getD i 0))
    (hAv : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) nSig st stRet)
    (_hPcRet : stRet.mach.pc = pc64 0x6000_b66a#32)
    (hPhCon : PrehashedMmioConsistent st stRet vexStage1SignedPayloadBytes (vexSlotChalMsg ⟨3,
      by decide⟩))
    (hNoRev : ∀ m ≥ 1, ∀ s2, Boot0Steps env m stRet s2 → s2.mach.pc ≠ pc64 0x6000_b66a#32) :
    CombohashPrehashedConsistent env nSig st stRet vexStage1SignedPayloadBytes
      (ed25519phDom2 1 [] ++ (bv512ToLEBytes vexStage1SigHeader.signature).take 32 ++
        bv256ToLEBytes (bao1xBoot0Pubkeys ⟨3,
          by decide⟩).pk ++ sha512 vexStage1SignedPayloadBytes) := by
  let spCal : BitVec 32 := 0x611f_d5ec#32
  let spF : BitVec 32 := 0x611f_f2ec#32
  let calWords : Nat := 1856
  let pkB : Nat → UInt8 :=
    fun i => UInt8.ofBitVec ((bao1xBoot0Pubkeys ⟨3, by decide⟩).pk.extractLsb' (8 * i) 8)
  let sigB : Nat → UInt8 := fun i => (vexRBytes ++ vexSBytes).getD i 0
  let hasherBs :=
    CombohashDriver.sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2
  let hasherW : Nat → BitVec 32 := fun j => CombohashDriver.bytesU32LEAt hasherBs (4 * j)
  obtain ⟨stTotW, axW, ayW, azW, atW, P, r5, hBX, hBY, hBZ, hBT, hAX, hAY, hAZ, hAT, hLayF, hMem⟩ :=
    s3ch_carve_st hInv hVk hHasher hSig
  obtain ⟨hcPro, hcChk, hcC1, hcC2, hcC3, hcC4, hcC5, hcSltu, hcEpi, hBeq, hRet⟩ := s3ch_chk_all
  let frmW : Nat → BitVec 32 := fun i => stTotW (calWords + i)
  let pRest := VerifyingKeyRegion 0x611f_f5c4#32 pkB axW ayW azW atW ⋆
    (CryptoRegionV2.word 0x611f_f754#32 42 hasherW).asSep ⋆
    (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r5
  let pPad0 := (CryptoRegionV2.word spF 2 frmW).asSep
  let pSigInit := (CryptoRegionV2.byte (spF + 8#32) 64 (wordBytes (fun i => frmW (2 + i)))).asSep
  let pDigInit := (CryptoRegionV2.word (spF + 72#32) 16 (fun i => frmW (18 + i))).asSep
  let pScrInit := (CryptoRegionV2.word (spF + 136#32) 42 (fun i => frmW (34 + i))).asSep
  let pPad1 := (CryptoRegionV2.word (spF + 304#32) 1 (fun i => frmW (76 + i))).asSep
  -- 1. Prologue (`6c72 -> 11c42`)
  let m0 : CryptoMemV2 :=
    ⟨.word (spF + 308#32) 3 (fun i => frmW (77 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let svW1 : Nat → BitVec 32 := fun i =>
    if i == 0 then st.mach.data.regs.get .s1 else if i == 1 then st.mach.data.regs.get .s0
    else if i == 2 then 0x6000_b66a#32 else frmW (77 + i)
  let m1 : CryptoMemV2 := ⟨.word (spF + 308#32) 3 svW1, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 (spF + 308#32) 12#32), (.ra, .val 0x6000_b66a#32), (.a0, .val 0x611f_f5c4#32),
     (.a1, .val 0x611f_f754#32), (.a2, .val 0x611f_f714#32),
     (.s0, .val (st.mach.data.regs.get .s0)), (.s1, .val (st.mach.data.regs.get .s1))]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp.trans (by decide), rfl⟩
    · exact ⟨by simp, hRa, trivial⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hA1, trivial⟩
    · exact ⟨by simp, hA2, trivial⟩
    · exact ⟨by simp, rfl, trivial⟩
    · exact ⟨by simp, rfl, trivial⟩
  let frPro :=
    (CryptoRegionV2.word spCal calWords stTotW).asSep ⋆ pPad0 ⋆ pSigInit ⋆ pDigInit ⋆ pScrInit ⋆
    pPad1 ⋆ pRest
  have hM0 : m0.Matches frPro st.mach.data.dmem := by
    rw [show spCal + BitVec.ofNat 32 (4 * calWords) = spF by decide, s3ch_split80 spF frmW] at hMem
    exact cryptoMemV2_mk1_matches ⟨by decide,
      by decide⟩ (by
      dsimp only [frPro, pPad0, pSigInit, pDigInit, pScrInit, pPad1,
      pRest] at hMem ⊢; fperm hMem)
  obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hM1⟩ :=
    run_ph_mem s3ch_tr_pro hcPro hPc hAg0 hM0 (pc1 := PC_SIG_TRY_FROM) (m1 := m1) rfl
  have hEq1 := Option.some.inj hT1
  -- 2. `InternalSignature::try_from` (`11c42 -> 6c90`)
  let scrW0 := fun i => frmW (34 + i)
  let tail3B : Nat → UInt8 := fun i => wordBytes scrW0 (65 + i)
  have hScrSplit : pScrInit =
      (CryptoRegionV2.byte (spF + 136#32) 65 (wordBytes scrW0)).asSep ⋆
      (CryptoRegionV2.byte (spF + 201#32) 3 tail3B).asSep ⋆
      (CryptoRegionV2.word (spF + 204#32) 25 (fun i => frmW (51 + i))).asSep := by
    dsimp only [pScrInit, scrW0, tail3B]
    rw [wordRegionV2_split_at (spF + 136#32) 17 25 (fun i => frmW (34 + i)) (by decide),
        show (spF + 136#32) + BitVec.ofNat 32 (4 * 17) = spF + 204#32 by decide,
        wordRegionV2_eq_byteRegionV2 (spF + 136#32) 17 (fun i => frmW (34 + i)),
        byteRegionV2_split_at (spF + 136#32) 65 3 (wordBytes (fun i => frmW (34 + i))) (by decide),
        show (spF + 136#32) + BitVec.ofNat 32 65 = spF + 201#32 by decide,
        wordRegionV2_congr (spF +
          204#32) 25 (fun i => frmW (34 + (17 + i))) (fun i => frmW (51 + i))
          (fun i _ => congrArg frmW (by omega))]
  have hVCal : (CryptoRegionV2.word spCal calWords stTotW).Valid := ⟨by decide, by decide⟩
  obtain ⟨_, hVHiTF, hSpTF, hCalTF⟩ :=
    carve_top_stack (by decide : 0 < 168) (calW := stTotW) (by decide : 168 ≤ calWords) hVCal
  let spTF := spCal + BitVec.ofNat 32 (4 * (calWords - 168))
  let pTail3 := (CryptoRegionV2.byte (spF + 201#32) 3 tail3B).asSep
  let pScrHi25 := (CryptoRegionV2.word (spF + 204#32) 25 (fun i => frmW (51 + i))).asSep
  let pSv1 := (CryptoRegionV2.word (spF + 308#32) 3 svW1).asSep
  let frTF := (CryptoRegionV2.word spCal (calWords - 168) stTotW).asSep ⋆
    pPad0 ⋆ pSigInit ⋆ pDigInit ⋆ pTail3 ⋆ pScrHi25 ⋆ pPad1 ⋆ pSv1 ⋆
    VerifyingKeyRegion 0x611f_f5c4#32 pkB axW ayW azW atW ⋆
    (CryptoRegionV2.word 0x611f_f754#32 42 hasherW).asSep ⋆ Eq r5
  have hMTF : st1.mach.data.dmem =⋆
      (CryptoRegionV2.word spTF 168 (fun i => stTotW (calWords - 168 + i))).asSep ⋆
      (CryptoRegionV2.byte (spF + 136#32) 65 (wordBytes scrW0)).asSep ⋆
      (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frTF := by
    have hm := (cryptoMemV2_mk1_unmatch hM1).2
    change st1.mach.data.dmem =⋆ pSv1 ⋆ frPro at hm
    dsimp only [frPro, frTF, pRest] at hm ⊢; rw [hCalTF, hScrSplit] at hm; fperm hm
  obtain ⟨kTF, st2, tfW', sretOut, hBTF, hLTF, hPc2, hSp2, hCal2, hM2, hDisc, hCopyOk⟩ :=
    bao1xBoot0_internalSignature_tryFrom_correct env st1 frTF spTF (spF + 136#32) 0x611f_f714#32
      0x60006c90#32 (fun i => stTotW (calWords - 168 + i)) (wordBytes scrW0) sigB hPc1
      ((evPh hR1 .sp (v := (spF + 308#32) +
        (12#32 + (-320#32))) (by rw [← hEq1]; rfl)).trans (by decide))
      ((evPh hR1 .a0 (v := (spF + 308#32) +
        (12#32 + (-320#32) + 136#32)) (by rw [← hEq1]; rfl)).trans (by decide))
      ((evPh hR1 .a1 (v := 0#32 + 0x611f_f714#32) (by rw [← hEq1]; rfl)).trans (by decide))
      (evPh hR1 .ra (v := 0x60006c90#32) (by rw [← hEq1]; rfl))
      (by decide) hVHiTF (by decide) (by decide) (by decide) (by decide) (by decide) hMTF
  have hSLt : leBytesToNat ((List.range 32).map (fun i => sigB (32 + i))) < edL :=
    s3ch_map_s ▸ vexSBytes_lt_edL
  have hTag0 : sretOut 0 = 0 := by rw [hDisc, ite_eq_left hSLt]
  let calW2 : Nat → BitVec 32 :=
    fun i => if i < calWords - 168 then stTotW i else tfW' (i - (calWords - 168))
  have hCalG2 :=
    glue_top_stack (spCal := spCal) stTotW tfW' (by decide : 168 ≤ calWords) (by decide)
  have hSp2' : st2.mach.data.regs.get .sp = spF := hSp2.trans (by decide)
  have hS0_2 : st2.mach.data.regs.get .s0 = 0x611f_f5c4#32 :=
    (hCal2 .s0 (by simp [rvCalleeSaved])).trans
      ((evPh hR1 .s0 (v := 0#32 + 0x611f_f5c4#32) (by rw [← hEq1]; rfl)).trans (by decide))
  have hS1_2 : st2.mach.data.regs.get .s1 = 0x611f_f754#32 :=
    (hCal2 .s1 (by simp [rvCalleeSaved])).trans
      ((evPh hR1 .s1 (v := 0#32 + 0x611f_f754#32) (by rw [← hEq1]; rfl)).trans (by decide))
  -- 3. `LBU a0, 136(sp)` + `BEQ a0, x0, +6` (`6c90 -> 6c9a`)
  let mChk : CryptoMemV2 :=
    ⟨.byte (spF + 136#32) 65 sretOut, .empty, .empty, .empty, .empty, .empty⟩
  let rChk := mkCryptoRegsV2 st2.mach.data.regs [(.sp, .ptr 0 (spF + 136#32) (-136#32))]
  have hAgChk : rChk.agrees mChk st2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, hSp2'.trans (by decide), rfl⟩
  let frChk := (CryptoRegionV2.word spCal calWords calW2).asSep ⋆
    pPad0 ⋆ pSigInit ⋆ pDigInit ⋆ pTail3 ⋆ pScrHi25 ⋆ pPad1 ⋆ pSv1 ⋆ pRest
  have hMChk : mChk.Matches frChk st2.mach.data.dmem := by
    have hM2' : st2.mach.data.dmem =⋆
        (CryptoRegionV2.byte (spF + 136#32) 65 sretOut).asSep ⋆
        ((CryptoRegionV2.word spCal (calWords - 168) stTotW).asSep ⋆
          (CryptoRegionV2.word spTF 168 tfW').asSep) ⋆
        (pPad0 ⋆ pSigInit ⋆ pDigInit ⋆ pTail3 ⋆ pScrHi25 ⋆ pPad1 ⋆ pSv1 ⋆ pRest) := by
      dsimp only [frTF, pRest] at hM2 ⊢; fperm hM2
    rw [hCalG2] at hM2'
    exact cryptoMemV2_mk1_matches (show (spF + 136#32).toNat +
      65 ≤ 2 ^ 32 by decide) (by dsimp only [frChk]; fperm hM2')
  obtain ⟨cs3, st3, hT3, hB3, hL3, hPc3, hR3, hM3⟩ :=
    run_ph_mem s3ch_tr_chk hcChk hPc2 hAgChk hMChk (pc1 := 0x60006c94#32) (m1 := mChk) rfl
  have hEq3 := Option.some.inj hT3
  obtain ⟨st4, hS4, hL4, hPc4, hR4, hD4⟩ := s3ch_step_beq_x0_taken env hPc3
    ((evPh hR3 .a0 (v := (sretOut 0).toBitVec.zeroExtend 32) (by rw [← hEq3]; rfl)).trans
      (by rw [hTag0]; rfl)) hBeq
  -- 4. `c1` + `memcpy_unaligned_64_from1` (`6c9a -> 6cac`)
  let sret68 : Nat → UInt8 := fun i => if i < 65 then sretOut i else tail3B (i - 65)
  have hSret68 : (CryptoRegionV2.byte (spF + 136#32) 65 sretOut).asSep ⋆ pTail3 =
      (CryptoRegionV2.byte (spF + 136#32) 68 sret68).asSep := by
    dsimp only [pTail3]
    rw [byteRegionV2_split_at (spF + 136#32) 65 3 sret68 (by decide),
        show (spF + 136#32) + BitVec.ofNat 32 65 = spF + 201#32 by decide]
    rw [byteRegionV2_congr (spF +
      136#32) 65 sretOut (fun i => sret68 i) (fun i hi => by simp [sret68, hi]),
        byteRegionV2_congr (spF +
          201#32) 3 tail3B (fun i => sret68 (65 + i)) (fun i _ => by simp [sret68,
          show ¬(65 + i < 65) by omega])]
  have hSp4 : st4.mach.data.regs.get .sp = spF := by
    rw [hR4]
    exact (evPh hR3 .sp (v := (spF + 136#32) + (-136#32)) (by rw [← hEq3]; rfl)).trans (by decide)
  have hS0_4 : st4.mach.data.regs.get .s0 = 0x611f_f5c4#32 := by
    rw [hR4]
    exact (evPh hR3 .s0 (v := st2.mach.data.regs.get .s0) (by rw [← hEq3]; rfl)).trans hS0_2
  have hS1_4 : st4.mach.data.regs.get .s1 = 0x611f_f754#32 := by
    rw [hR4]
    exact (evPh hR3 .s1 (v := st2.mach.data.regs.get .s1) (by rw [← hEq3]; rfl)).trans hS1_2
  let r4 := mkCryptoRegsV2 st4.mach.data.regs [(.sp, .val spF)]
  have hAg4 : r4.agrees mEmpPh st4.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, hSp4, trivial⟩
  obtain ⟨cs5, st5, hT5, hB5, hL5, hPc5, hR5, hD5⟩ :=
    run_ph_alu s3ch_tr_c1 hcC1 hPc4 hAg4 (pc1 := PC_MEMCPY) rfl
  have hEq5 := Option.some.inj hT5
  have hVCal2 : (CryptoRegionV2.word spCal calWords calW2).Valid := ⟨by decide, by decide⟩
  obtain ⟨_, hVHiM1, hSpM1, hCalM1⟩ :=
    carve_top_stack (by decide : 0 < 4) (calW := calW2) (by decide : 4 ≤ calWords) hVCal2
  let spM1 := spCal + BitVec.ofNat 32 (4 * (calWords - 4))
  let frM1 :=
    (CryptoRegionV2.word spCal (calWords - 4) calW2).asSep ⋆ pPad0 ⋆ pDigInit ⋆ pScrHi25 ⋆ pPad1 ⋆
    pSv1 ⋆ pRest
  have hMM1 : st5.mach.data.dmem =⋆
      (CryptoRegionV2.word spM1 4 (fun i => calW2 (calWords - 4 + i))).asSep ⋆
      (CryptoRegionV2.byte (spF + 8#32) 64 (wordBytes (fun i => frmW (2 + i)))).asSep ⋆
      (CryptoRegionV2.byte (spF + 136#32) 68 sret68).asSep ⋆ frM1 := by
    have hm := (cryptoMemV2_mk1_unmatch hM3).2
    rw [hD5, hD4]; dsimp only [frChk] at hm; rw [hCalM1] at hm
    have hm' : st3.mach.data.dmem =⋆
        (CryptoRegionV2.word spM1 4 (fun i => calW2 (calWords - 4 + i))).asSep ⋆ pSigInit ⋆
        ((CryptoRegionV2.byte (spF + 136#32) 65 sretOut).asSep ⋆ pTail3) ⋆ frM1 := by
      dsimp only [frM1]; fperm hm
    rw [hSret68] at hm'; exact hm'
  obtain ⟨kM1, st6, m1W', hBM1, hLM1, hPc6, hSp6, hCal6, hM6⟩ :=
    bao1xBoot0_memcpy_unaligned_64_from1 env st5 frM1 spM1 (spF + 8#32) (spF + 136#32) 0x60006cac#32
      (fun i => calW2 (calWords - 4 + i)) (wordBytes (fun i => frmW (2 + i))) sret68 hPc5
      ((evPh hR5 .sp (v := spF) (by rw [← hEq5]; rfl)).trans (by decide))
      (evPh hR5 .a0 (v := spF + 8#32) (by rw [← hEq5]; rfl))
      ((evPh hR5 .a1 (v := spF + 137#32) (by rw [← hEq5]; rfl)).trans (by decide))
      (evPh hR5 .a2 (v := 64#32) (by rw [← hEq5]; rfl))
      (evPh hR5 .ra (v := 0x60006cac#32) (by rw [← hEq5]; rfl))
      (by decide) hVHiM1.1 (by decide) (by decide) (by decide) (by decide) (by decide) hMM1
  have hSigCopyEq : (CryptoRegionV2.byte (spF + 8#32) 64 (fun j => sret68 (j + 1))).asSep =
      (CryptoRegionV2.byte (spF + 8#32) 64 sigB).asSep :=
    byteRegionV2_congr (spF + 8#32) 64 _ sigB (fun j hj => by simp [sret68,
      show j + 1 < 65 by omega, hCopyOk hSLt j hj])
  have hSp6' : st6.mach.data.regs.get .sp = spF := hSp6.trans (by decide)
  have hS0_6 : st6.mach.data.regs.get .s0 = 0x611f_f5c4#32 :=
    (hCal6 .s0 (by simp [rvCalleeSaved])).trans
      ((evPh hR5 .s0 (v := st4.mach.data.regs.get .s0) (by rw [← hEq5]; rfl)).trans hS0_4)
  have hS1_6 : st6.mach.data.regs.get .s1 = 0x611f_f754#32 :=
    (hCal6 .s1 (by simp [rvCalleeSaved])).trans
      ((evPh hR5 .s1 (v := st4.mach.data.regs.get .s1) (by rw [← hEq5]; rfl)).trans hS1_4)
  -- 5. `c2` + `memcpy_aligned` (`6cac -> 6cbc`)
  obtain ⟨scrW2, hScrGlue2⟩ :=
    wordRegionV2_glue2 (spF + 136#32) 17 25 (bytesWord sret68) (fun i => frmW (51 + i)) (by decide)
  rw [show (spF + 136#32) + BitVec.ofNat 32 (4 * 17) = spF + 204#32 by decide] at hScrGlue2
  let r6 := mkCryptoRegsV2 st6.mach.data.regs [(.sp, .val spF), (.s1, .val 0x611f_f754#32)]
  have hAg6 : r6.agrees mEmpPh st6.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSp6', trivial⟩
    · exact ⟨by simp, hS1_6, trivial⟩
  obtain ⟨cs7, st7, hT7, hB7, hL7, hPc7, hR7, hD7⟩ :=
    run_ph_alu s3ch_tr_c2 hcC2 hPc6 hAg6 (pc1 := PC_MEMCPY) rfl
  have hEq7 := Option.some.inj hT7
  let pSigCopy := (CryptoRegionV2.byte (spF + 8#32) 64 sigB).asSep
  let frM2 := (CryptoRegionV2.word spCal (calWords - 4) calW2).asSep ⋆
    pPad0 ⋆ pSigCopy ⋆ pDigInit ⋆ pPad1 ⋆ pSv1 ⋆
    VerifyingKeyRegion 0x611f_f5c4#32 pkB axW ayW azW atW ⋆
    (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r5
  have hMM2 : st7.mach.data.dmem =⋆
      (CryptoRegionV2.word spM1 4 m1W').asSep ⋆
      (CryptoRegionV2.word (spF + 136#32) 42 scrW2).asSep ⋆
      (CryptoRegionV2.word 0x611f_f754#32 42 hasherW).asSep ⋆ frM2 := by
    rw [hD7]; rw [hSigCopyEq, byteRegionV2_eq_wordRegionV2 (spF + 136#32) 17 sret68] at hM6
    have hM6' : st6.mach.data.dmem =⋆
        (CryptoRegionV2.word spM1 4 m1W').asSep ⋆
        ((CryptoRegionV2.word (spF + 136#32) 17 (bytesWord sret68)).asSep ⋆ pScrHi25) ⋆
        (CryptoRegionV2.word 0x611f_f754#32 42 hasherW).asSep ⋆ frM2 := by
      dsimp only [frM1, frM2, pRest, pSigCopy] at hM6 ⊢; fperm hM6
    rw [hScrGlue2] at hM6'; exact hM6'
  obtain ⟨kM2, st8, m2W', hBM2, hLM2, hPc8, _, hSp8, hCal8, hM8⟩ :=
    bao1xBoot0_memcpy_aligned_correct env st7 frM2 spM1 (spF + 136#32) 0x611f_f754#32 0x60006cbc#32
      42 m1W' scrW2 hasherW hPc7
      ((evPh hR7 .sp (v := spF) (by rw [← hEq7]; rfl)).trans (by decide))
      (evPh hR7 .a0 (v := spF + 136#32) (by rw [← hEq7]; rfl))
      ((evPh hR7 .a1 (v := 0#32 + 0x611f_f754#32) (by rw [← hEq7]; rfl)).trans (by decide))
      (evPh hR7 .a2 (v := 168#32) (by rw [← hEq7]; rfl))
      (evPh hR7 .ra (v := 0x60006cbc#32) (by rw [← hEq7]; rfl))
      (by decide) (by decide) hVHiM1.1 (by decide) (by decide) (by decide) (by decide)
        (by decide) hMM2
  let calW8 : Nat → BitVec 32 :=
    fun i => if i < calWords - 4 then calW2 i else m2W' (i - (calWords - 4))
  have hCalG8 := glue_top_stack (spCal := spCal) calW2 m2W' (by decide : 4 ≤ calWords) (by decide)
  have hSp8' : st8.mach.data.regs.get .sp = spF := hSp8.trans (by decide)
  have hS0_8 : st8.mach.data.regs.get .s0 = 0x611f_f5c4#32 :=
    (hCal8 .s0 (by simp [rvCalleeSaved])).trans
      ((evPh hR7 .s0 (v := st6.mach.data.regs.get .s0) (by rw [← hEq7]; rfl)).trans hS0_6)
  -- 6. `c3` + `Sha512::finalize` (`6cbc -> 6cc8`)
  let r8 := mkCryptoRegsV2 st8.mach.data.regs [(.sp, .val spF)]
  have hAg8 : r8.agrees mEmpPh st8.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, hSp8', trivial⟩
  obtain ⟨cs9, st9, hT9, hB9, hL9, hPc9, hR9, hD9⟩ :=
    run_ph_alu s3ch_tr_c3 hcC3 hPc8 hAg8 (pc1 := 0x6000_6d02#32) rfl
  have hEq9 := Option.some.inj hT9
  have hLay9 : Bao1xMmioMemLayout st9.mach.data.dmem := by
    obtain ⟨f8W, hf8W⟩ :=
      s3ch_glue80 spF frmW sigB (fun i => frmW (18 + i)) hasherW (fun i => frmW (76 + i)) svW1
    obtain ⟨totW, hTotW⟩ := wordRegionV2_glue2 spCal calWords 80 calW8 f8W (by decide)
    apply hLayF totW st9.mach.data.dmem
    rw [hD9, ← hTotW]
    change st8.mach.data.dmem =⋆
      ((CryptoRegionV2.word spCal calWords calW8).asSep ⋆ (CryptoRegionV2.word spF 80 f8W).asSep) ⋆
      pRest
    rw [← hf8W, ← hCalG8]
    dsimp only [frM2, pRest, pPad0, pSigCopy, pDigInit, pPad1, pSv1] at hM8 ⊢; fperm hM8
  have hVCal8 : (CryptoRegionV2.word spCal calWords calW8).Valid := ⟨by decide, by decide⟩
  obtain ⟨_, hVHiFin, hSpFin, hCalFin⟩ :=
    carve_top_stack (by decide : 0 < 76) (calW := calW8) (by decide : 76 ≤ calWords) hVCal8
  let spFin := spCal + BitVec.ofNat 32 (4 * (calWords - 76))
  let frFin :=
    (CryptoRegionV2.word spCal (calWords - 76) calW8).asSep ⋆ pPad0 ⋆ pSigCopy ⋆ pPad1 ⋆ pSv1 ⋆
    pRest
  have hHLen : hasherBs.length = 168 :=
    CombohashDriver.sha512HasherStateBytesWithPad_length vexStage1SignedPayloadBytes valPad1 valPad2
      rfl rfl
  have hMFin : ((CryptoRegionV2.word spFin 76 (fun i => calW8 (calWords - 76 + i))).asSep ⋆
      Eq (hasherBs.At (spF + 136#32)) ⋆
        (CryptoRegionV2.word (spF + 72#32) 16 (fun i => frmW (18 + i))).asSep ⋆ frFin)
      st9.mach.data.dmem := by
    rw [hD9]
    have hHAt : (CryptoRegionV2.word (spF + 136#32) 42 hasherW).asSep =
      Eq (hasherBs.At (spF + 136#32)) :=
      wordRegionV2_bytesU32LEAt (spF + 136#32) 42 hasherBs hHLen
    have hM8' : st8.mach.data.dmem =⋆
        ((CryptoRegionV2.word spCal (calWords - 4) calW2).asSep ⋆
          (CryptoRegionV2.word spM1 4 m2W').asSep) ⋆
        (CryptoRegionV2.word (spF + 136#32) 42 hasherW).asSep ⋆ pDigInit ⋆
          (pPad0 ⋆ pSigCopy ⋆ pPad1 ⋆ pSv1 ⋆ pRest) := by
      dsimp only [frM2, pRest] at hM8 ⊢; fperm hM8
    rw [hCalG8, hCalFin, hHAt] at hM8'
    dsimp only [frFin, spFin, pDigInit] at hM8' ⊢; fperm hM8'
  obtain ⟨kFin, st10, pfxFinR, pfxFinPad, finW', hCopyW', rHi, rLo, dBytes, hBFin, hLFin,
    hDBytesLen,
      hM10, hFinWrites, hFinREq, hFinPadRds, _, hFinDig, hPc10, hSp10, hCal10, hLay10⟩ :=
    bao1xBoot0_sha512_finalize_framed_withPad env st9 frFin spFin (spF + 136#32) (spF + 72#32)
      0x60006cc8#32 (fun i => calW8 (calWords - 76 + i)) (fun i => frmW (18 + i))
      vexStage1SignedPayloadBytes valPad1 valPad2 rfl rfl hLay9
        (fiveCoreEnv_combohashDoneDriver hNd) hPc9
      ((evPh hR9 .sp (v := spF) (by rw [← hEq9]; rfl)).trans (by decide))
      (evPh hR9 .a0 (v := spF + 72#32) (by rw [← hEq9]; rfl))
      (evPh hR9 .a1 (v := spF + 136#32) (by rw [← hEq9]; rfl))
      (evPh hR9 .ra (v := 0x60006cc8#32) (by rw [← hEq9]; rfl))
      (by decide) hVHiFin.1 ⟨by decide, by decide⟩ (by decide) ⟨by decide,
        by decide⟩ (by decide) ⟨by decide, by decide⟩ hMFin
  let calW10 : Nat → BitVec 32 :=
    fun i => if i < calWords - 76 then calW8 i else finW' (i - (calWords - 76))
  have hCalG10 :=
    glue_top_stack (spCal := spCal) calW8 finW' (by decide : 76 ≤ calWords) (by decide)
  have hSp10' : st10.mach.data.regs.get .sp = spF := hSp10.trans (by decide)
  have hS0_10 : st10.mach.data.regs.get .s0 = 0x611f_f5c4#32 :=
    (hCal10 .s0 (by simp [rvCalleeSaved])).trans
      ((evPh hR9 .s0 (v := st8.mach.data.regs.get .s0) (by rw [← hEq9]; rfl)).trans hS0_8)
  -- 7. `c4` + `bao1xBoot0_verify_raw_correct` (`6cc8 -> 6cde`)
  let r10 := mkCryptoRegsV2 st10.mach.data.regs [(.sp, .val spF), (.s0, .val 0x611f_f5c4#32)]
  have hAg10 : r10.agrees mEmpPh st10.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSp10', trivial⟩
    · exact ⟨by simp, hS0_10, trivial⟩
  obtain ⟨cs11, st11, hT11, hB11, hL11, hPc11, hR11, hD11⟩ :=
    run_ph_alu s3ch_tr_c4 hcC4 hPc10 hAg10 (pc1 := PC_VERIFY_RAW) rfl
  have hEq11 := Option.some.inj hT11
  let pHCopyHi34 := (CryptoRegionV2.word (spF + 168#32) 34 (fun i => hCopyW' (8 + i))).asSep
  let frVR := pPad0 ⋆ (CryptoRegionV2.byte (spF + 72#32) 64 (fun i => dBytes.getD i 0)).asSep ⋆
    pHCopyHi34 ⋆ pPad1 ⋆ pSv1 ⋆
    (CryptoRegionV2.word 0x611f_f754#32 42 hasherW).asSep ⋆
    (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r5
  have hMVR : st11.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal 1856 calW10).asSep ⋆
      (CryptoRegionV2.word (spF + 136#32) 8 hCopyW').asSep ⋆
      VerifyingKeyRegion 0x611f_f5c4#32 pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte (spF + 8#32) 64 sigB).asSep ⋆ frVR := by
    rw [hD11]
    rw [wordRegionV2_split_at (spF + 136#32) 8 34 hCopyW' (by decide),
        show (spF + 136#32) + BitVec.ofNat 32 (4 * 8) = spF + 168#32 by decide] at hM10
    have hM10' : st10.mach.data.dmem =⋆
        ((CryptoRegionV2.word spCal (calWords - 76) calW8).asSep ⋆
          (CryptoRegionV2.word spFin 76 finW').asSep) ⋆
        (CryptoRegionV2.word (spF + 136#32) 8 hCopyW').asSep ⋆
        VerifyingKeyRegion 0x611f_f5c4#32 pkB axW ayW azW atW ⋆ pSigCopy ⋆ frVR := by
      dsimp only [frFin, frVR, pRest, pHCopyHi34] at hM10 ⊢; fperm hM10
    rw [hCalG10] at hM10'; exact hM10'
  have hMsg11 : MemReadsBytes st11.mach.data.dmem (spF + 72#32) dBytes := by
    have hBL : (CryptoRegionV2.byte (spF + 72#32) 64 (fun i => dBytes.getD i 0)).asSep =
      Eq (dBytes.At (spF + 72#32)) := by
      rw [← hDBytesLen]; exact byteRegionV2_eq_list (spF + 72#32) dBytes
    have hSepD : (Eq (dBytes.At (spF + 72#32)) ⋆
        ((CryptoRegionV2.word spCal 1856 calW10).asSep ⋆
          (CryptoRegionV2.word (spF + 136#32) 8 hCopyW').asSep ⋆
         VerifyingKeyRegion 0x611f_f5c4#32 pkB axW ayW azW atW ⋆
           (CryptoRegionV2.byte (spF + 8#32) 64 sigB).asSep ⋆
         pPad0 ⋆ pHCopyHi34 ⋆ pPad1 ⋆ pSv1 ⋆ (CryptoRegionV2.word 0x611f_f754#32 42 hasherW).asSep ⋆
         (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r5)) st11.mach.data.dmem := by
      dsimp only [frVR] at hMVR; rw [hBL] at hMVR; fperm hMVR
    exact memBytesAt_of_sep (spF + 72#32) dBytes _ _ (by omega) hSepD
  obtain ⟨kVR, st12, pfxVRd, pfxVWr, rWords, vrW', rCalcB, hBVR, hLVR, hVRdEq, hVWrRds, _,
    hVRWrites,
      hPc12, hSp12, _, _, hM12, _⟩ :=
    bao1xBoot0_verify_raw_correct env (fiveCoreEnv_combohashDoneDriver hNd) st11 frVR spCal
      (spF + 136#32) 0x611f_f5c4#32 (spF + 8#32) (spF + 72#32) 0x60006cde#32 true calW10
      hCopyW' axW ayW azW atW pkB sigB dBytes P (by rw [hD11]; exact hLay10) hMsg11 hPc11
      ((evPh hR11 .sp (v := spF) (by rw [← hEq11]; rfl)).trans (by decide))
      (evPh hR11 .a0 (v := spF + 136#32) (by rw [← hEq11]; rfl))
      ((evPh hR11 .a1 (v := 0#32 + 0x611f_f5c4#32) (by rw [← hEq11]; rfl)).trans (by decide))
      (evPh hR11 .a2 (v := spF + 8#32) (by rw [← hEq11]; rfl))
      (evPh hR11 .a3 (v := 1#32) (by rw [← hEq11]; rfl))
      (evPh hR11 .a4 (v := spF + 72#32) (by rw [← hEq11]; rfl))
      (by rw [hDBytesLen]; exact evPh hR11 .a5 (v := 64#32) (by rw [← hEq11]; rfl))
      (evPh hR11 .ra (v := 0x60006cde#32) (by rw [← hEq11]; rfl))
      (by decide) (by decide) ⟨by decide, by decide⟩ (by decide) ⟨by decide, by decide⟩
      (by decide) (Or.inr (by decide)) ⟨by decide,
        by decide⟩ (by omega) (by rw [hDBytesLen]; decide)
      (Or.inr (Or.inl (by decide))) (by intro h; omega)
      hBX hBY hBZ hBT hAX hAY hAZ hAT (s3ch_map_s ▸ vexSBytes_lt_edL) hMVR
  -- 8. `c5` + `memcmp` + `SLTU` + epilogue (`6cde -> b66a`) + match `stF = stRet`
  have hM12' : st12.mach.data.dmem =⋆
      (CryptoRegionV2.word 0x611f_d5ec#32 1856 vrW').asSep ⋆
      (CryptoRegionV2.byte (0x611f_f2ec#32 + 136#32) 32 rCalcB).asSep ⋆
      (CryptoRegionV2.byte (0x611f_f2ec#32 + 8#32) 64 sigB).asSep ⋆
      (CryptoRegionV2.word (0x611f_f2ec#32 + 308#32) 3 svW1).asSep ⋆
      (pPad0 ⋆ (CryptoRegionV2.byte (spF + 72#32) 64 (fun i => dBytes.getD i 0)).asSep ⋆
        pHCopyHi34 ⋆ pPad1 ⋆ pRest) := by
    dsimp only [frVR, pRest, pSv1, spCal, spF] at hM12 ⊢; fperm hM12
  obtain ⟨k8, stF, hB8, hL8, hPcF⟩ := s3ch_epilogue_ret env hPc12 hSp12 rfl hM12'
  have hBAll : Boot0Steps env _ st stF :=
    boot0Steps_trans hB1
      (boot0Steps_trans hBTF (boot0Steps_trans hB3 (boot0Steps_trans (boot0Steps_one hS4)
      (boot0Steps_trans hB5 (boot0Steps_trans hBM1 (boot0Steps_trans hB7 (boot0Steps_trans hBM2
      (boot0Steps_trans hB9
        (boot0Steps_trans hBFin (boot0Steps_trans hB11 (boot0Steps_trans hBVR hB8)))))))))))
  have hLogF : stF.mmioLog = (pfxVRd ++ pfxVWr) ++ (pfxFinR ++ pfxFinPad) ++ st.mmioLog := by
    rw [hL8, hLVR, hL11, hLFin, hL9, hLM2, hL7, hLM1, hL5, hL4, hL3, hLTF, hL1]
    simp only [List.append_assoc]
  generalize hFinWEq : CombohashDriver.combohashBlockStreamWrites
    ((sha512Pad vexStage1SignedPayloadBytes).drop
      (128 * (vexStage1SignedPayloadBytes.length / 128))) = finW at hFinWrites
  exact s3ch_finish_combohash env hAv hNoRev hBAll hPcF hLogF
    hFinWrites hFinWEq.symm hFinREq hFinPadRds (fun h => (hFinDig h).1)
    hVRdEq hVWrRds hVRWrites hPhCon

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_slot3_combohash_consistent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_slot3_combohash_consistent

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
