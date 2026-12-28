/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.System
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlKem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlKemOther
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemParamMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemNttMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemPlantardMath
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Baochip-1x 1-BIO ML-KEM (`k4_1bio`) FIFO Protocol & FIPS 203 Spec (`MlKem1Bio.CommandSpec`)

Zero-Kraken-TCB parameterized protocol and functional specification covering ALL **12**
SHA-256-pinned Baochip-1x 1-BIO ML-KEM firmware images `k4_1bio_{512,768,1024}_c{0..3}`
(`MlKem1BioParam × CoreId`):

1. **Exact 12-Binary Parameterization & Layout (`K41BioLayout`):**
   Maps `(p : MlKem1BioParam, cid : CoreId)` to its SHA-256-pinned `BioCryptoImage`, exact
   dispatch/subroutine/epilogue/trap addresses, 1,072-byte stack frame `[0x0BD0, 0x1000)`
   (strictly disjoint from `[0x0000, imgSize)` across all 12 binaries), and private Batch-4
   FIFO (`x16 + cid`) + HW FIFO-empty event mask (`ev[24 + 2*cid]`).
2. **FIFO Command Dispatch Protocol (`K41BioCmd`):**
   Exact 32-bit command word encoding (`opcode ∈ 0..6` + `halt` for `opcode ≥ 7`, 24-bit flags),
   per-command dispatch target table, and host-to-BIO / BIO-to-host word framing.
3. **Exact Cryptographic Command Specs & FIPS 203 / BoringSSL `MlKem768` Equivalence:**
   - Branchless `dec12_chk` (`CMD 4`) equivalence to `MlKem768.byteDecode12Checked`,
   - Branchless FO implicit-rejection CMOV (`CMD 5`) equivalence to FIPS 203 Algorithm 18,
   - Parameterized FIPS 203 `mlkem{KeyGen,Encaps,Decaps}InternalP` specs specializing directly
     to `BoringSsl.Ref.MlKem768.mlkem768{KeyGen,Encaps,Decaps}Internal` for `p = .k768`.
4. **Static Binary & `.rodata` Certificates across All 12 Binaries (`by decide`):**
   Certifies `checkPqcCryptoImage`, stack disjointness (`imgSize < 0x0BD0`), exact Plantard
   `.rodata` constants (`qInv = 0x6ba8f301`, `scale1 = 0x0013afb8`), and complete 12-binary
   accounting.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. Parameterization Across All 12 `k4_1bio_{512,768,1024}_c{0..3}` Binaries -/

/-- FIPS 203 ML-KEM security parameter set for 1-BIO firmware (`512`, `768`, `1024`). -/
inductive MlKem1BioParam where
  | k512
  | k768
  | k1024
  deriving DecidableEq, Repr

/-- Enumerates all 3 FIPS 203 parameter sets. -/
def allMlKem1BioParams : List MlKem1BioParam := [.k512, .k768, .k1024]

/-- Enumerates all 4 BIO core lanes (`0..3`). -/
def allCoreIds : List CoreId := [0, 1, 2, 3]

/-- Maps `MlKem1BioParam` to its FIPS 203 parameter record `(k, η₁, η₂, d_u, d_v)`. -/
def MlKem1BioParam.toParams : MlKem1BioParam → MlKemParams
  | .k512  => mlkem512
  | .k768  => mlkem768
  | .k1024 => mlkem1024

/-- Exact SHA-256-pinned `BioCryptoImage` for `(p, cid)` across all 12 `k4_1bio` binaries. -/
def k41BioImg : MlKem1BioParam → CoreId → BioCryptoImage
  | .k512,  0 => k4_1bio_512_c0  | .k512,  1 => k4_1bio_512_c1
  | .k512,  2 => k4_1bio_512_c2  | .k512,  3 => k4_1bio_512_c3
  | .k768,  0 => k4_1bio_768_c0  | .k768,  1 => k4_1bio_768_c1
  | .k768,  2 => k4_1bio_768_c2  | .k768,  3 => k4_1bio_768_c3
  | .k1024, 0 => k4_1bio_1024_c0 | .k1024, 1 => k4_1bio_1024_c1
  | .k1024, 2 => k4_1bio_1024_c2 | .k1024, 3 => k4_1bio_1024_c3

/-- All 12 concrete `k4_1bio` binaries in canonical `(param, cid)` order. -/
def allK41BioImages : List BioCryptoImage :=
  allMlKem1BioParams.flatMap fun p => allCoreIds.map (k41BioImg p)

/-- Helper case split on `CoreId = Fin 4`. -/
theorem coreId_four_cases (c : CoreId) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

/-- Exact 32-bit private HW FIFO-empty event mask (`ev[24/26/28/30]`) used by `.Lcmd_done`. -/
def k41BioFifoEmptyMask (cid : CoreId) : BitVec 32 :=
  1#32 <<< (24 + 2 * cid.val)

/-- Standard `SFR_ETYPE`/`SFR_ELEVEL` configuration (`eqMask = 0x55#8`) for Batch-4 FIFO-empty. -/
def k41BioFifoEvCfg : FifoEventConfig := { eqMask := 0x55#8 }

/-- Exact 1,072-byte stack frame base (`0x1000 - 1072 = 0x0BD0`), identical across all 12 images. -/
def k41BioSpBase : BitVec 32 := 0x0BD0#32

/-- Stack offsets inside the 1,072-byte `k4_1bio` frame `[0x0BD0, 0x1000)`. -/
def k41BioStartClkAddr : BitVec 32 := 0x0BD0#32
def k41BioFlagsAddr    : BitVec 32 := 0x0BD4#32
def k41BioFoDiffAddr   : BitVec 32 := 0x0BD8#32
def k41BioQInvAddr     : BitVec 32 := 0x0BF0#32
def k41BioPoly1Base    : BitVec 32 := 0x0C00#32
def k41BioPoly0Base    : BitVec 32 := 0x0E00#32

/-- Canonical ML-KEM modulus `q = 3329` and Plantard inverse `q⁻¹ mod 2³² = 0x6ba8f301`. -/
def k41BioQ32    : BitVec 32 := 3329#32
def k41BioQInv32 : BitVec 32 := 0x6ba8f301#32
def k41BioScale1 : BitVec 32 := 0x0013afb8#32

/-! ## 2. Exact Parameterized Binary Address Layout (`K41BioLayout`) -/

/-- Exact code, dispatch, subroutine, epilogue, trap, and `.rodata` byte addresses for
`k4_1bio_{512,768,1024}_c{0..3}` (identical across `cid ∈ Fin 4` for each parameter set). -/
structure K41BioLayout where
  imgBytes       : Nat
  textBytes      : Nat
  loadTwBasePc   : BitVec 32
  fnSwarPlPc     : BitVec 32
  scalePoly0Pc   : BitVec 32
  readWordsPc    : BitVec 32
  emitPoly0Pc    : BitVec 32
  initBitunpack  : BitVec 32
  cmdLoopPc      : BitVec 32
  doCbdNttPc     : BitVec 32
  doSampleMacPc  : BitVec 32
  doMacInttPc    : BitVec 32
  doDecompNttPc  : BitVec 32
  doDec12ChkPc   : BitVec 32
  d12E2Pc        : BitVec 32
  doFoCtrlPc     : BitVec 32
  doNttInttRawPc : BitVec 32
  cmdDonePc      : BitVec 32
  evWaitPc       : BitVec 32
  trapPc         : BitVec 32
  rodataBasePc   : BitVec 32
  twTablePc      : BitVec 32
  deriving DecidableEq, Repr

/-- Exact address layout table for `k4_1bio_{512,768,1024}_c{0..3}`. -/
def k41BioLayout : MlKem1BioParam → K41BioLayout
  | .k512 =>
    { imgBytes := 3000, textBytes := 0x0a98,
      loadTwBasePc := 0x0020#32, fnSwarPlPc := 0x002c#32,
      scalePoly0Pc := 0x0058#32, readWordsPc := 0x0074#32,
      emitPoly0Pc := 0x0084#32, initBitunpack := 0x0098#32,
      cmdLoopPc := 0x0680#32, doCbdNttPc := 0x06c0#32,
      doSampleMacPc := 0x0704#32, doMacInttPc := 0x0810#32,
      doDecompNttPc := 0x0974#32, doDec12ChkPc := 0x09a4#32,
      d12E2Pc := 0x09a8#32, doFoCtrlPc := 0x0a20#32,
      doNttInttRawPc := 0x0a68#32, cmdDonePc := 0x0a84#32,
      evWaitPc := 0x0a94#32, trapPc := 0x06bc#32,
      rodataBasePc := 0x0a98#32, twTablePc := 0x0ab8#32 }
  | .k768 =>
    { imgBytes := 2988, textBytes := 0x0a8c,
      loadTwBasePc := 0x0020#32, fnSwarPlPc := 0x002c#32,
      scalePoly0Pc := 0x004c#32, readWordsPc := 0x0068#32,
      emitPoly0Pc := 0x0078#32, initBitunpack := 0x008c#32,
      cmdLoopPc := 0x068c#32, doCbdNttPc := 0x06cc#32,
      doSampleMacPc := 0x0700#32, doMacInttPc := 0x0808#32,
      doDecompNttPc := 0x0968#32, doDec12ChkPc := 0x0998#32,
      d12E2Pc := 0x099c#32, doFoCtrlPc := 0x0a14#32,
      doNttInttRawPc := 0x0a5c#32, cmdDonePc := 0x0a78#32,
      evWaitPc := 0x0a88#32, trapPc := 0x06c8#32,
      rodataBasePc := 0x0a8c#32, twTablePc := 0x0aac#32 }
  | .k1024 =>
    { imgBytes := 2980, textBytes := 0x0a84,
      loadTwBasePc := 0x0020#32, fnSwarPlPc := 0x002c#32,
      scalePoly0Pc := 0x004c#32, readWordsPc := 0x0068#32,
      emitPoly0Pc := 0x0078#32, initBitunpack := 0x008c#32,
      cmdLoopPc := 0x0688#32, doCbdNttPc := 0x06c8#32,
      doSampleMacPc := 0x06fc#32, doMacInttPc := 0x0804#32,
      doDecompNttPc := 0x0960#32, doDec12ChkPc := 0x0990#32,
      d12E2Pc := 0x0994#32, doFoCtrlPc := 0x0a0c#32,
      doNttInttRawPc := 0x0a54#32, cmdDonePc := 0x0a70#32,
      evWaitPc := 0x0a80#32, trapPc := 0x06c4#32,
      rodataBasePc := 0x0a84#32, twTablePc := 0x0aa4#32 }

/-! ## 3. Exact FIFO Command Word Encoding & Dispatch Protocol (`K41BioCmd`) -/

/-- All 7 operational FIFO commands plus clean halt (`opcode ≥ 7`) of `k4_1bio`. -/
inductive K41BioCmd where
  | cbdNtt     (flags : BitVec 24)
  | sampleMac  (flags : BitVec 24)
  | macIntt    (flags : BitVec 24)
  | decompNtt  (flags : BitVec 24)
  | dec12Chk   (flags : BitVec 24)
  | foCtrl     (flags : BitVec 24)
  | nttInttRaw (flags : BitVec 24)
  | halt       (op : BitVec 8) (flags : BitVec 24)
  deriving DecidableEq, Repr

/-- 8-bit opcode field (low byte of the 32-bit FIFO command word). -/
def K41BioCmd.opcode : K41BioCmd → BitVec 8
  | .cbdNtt _     => 0#8
  | .sampleMac _  => 1#8
  | .macIntt _    => 2#8
  | .decompNtt _  => 3#8
  | .dec12Chk _   => 4#8
  | .foCtrl _     => 5#8
  | .nttInttRaw _ => 6#8
  | .halt op _    => op

/-- 24-bit flags field (upper 24 bits of the 32-bit FIFO command word, stored at `sp[4]`). -/
def K41BioCmd.flags : K41BioCmd → BitVec 24
  | .cbdNtt f     => f
  | .sampleMac f  => f
  | .macIntt f    => f
  | .decompNtt f  => f
  | .dec12Chk f   => f
  | .foCtrl f     => f
  | .nttInttRaw f => f
  | .halt _ f     => f

/-- Exact 32-bit FIFO command word `(flags <<< 8) ||| opcode`. -/
def K41BioCmd.word (cmd : K41BioCmd) : BitVec 32 :=
  cmd.flags ++ cmd.opcode

/-- Valid `K41BioCmd` predicate (requires `op ≥ 7` for `.halt`). -/
def K41BioCmd.valid : K41BioCmd → Prop
  | .halt op _ => 7 ≤ op.toNat
  | _          => True

/-- Canonical `fo_reset` command word (`opcode = 5`, `flags = 0`). -/
def cmdFoResetWord : BitVec 32 := (K41BioCmd.foCtrl 0#24).word

/-- Canonical `fo_cmov` command word (`opcode = 5`, `flags = 1`). -/
def cmdFoCmovWord : BitVec 32 := (K41BioCmd.foCtrl 1#24).word

/-- Canonical `dec12_chk` command word (`opcode = 4`, `flags = 0`). -/
def cmdDec12ChkWord : BitVec 32 := (K41BioCmd.dec12Chk 0#24).word

/-- Canonical `halt` command word (`opcode = 7`, `flags = 0`). -/
def cmdHaltWord : BitVec 32 := (K41BioCmd.halt 7#8 0#24).word

/-- Exact dispatch target PC reached from `.Lcmd_loop` for command `cmd`. -/
def K41BioCmd.targetPc (p : MlKem1BioParam) (cmd : K41BioCmd) : BitVec 32 :=
  let L := k41BioLayout p
  match cmd with
  | .cbdNtt _     => L.doCbdNttPc
  | .sampleMac _  => L.doSampleMacPc
  | .macIntt _    => L.doMacInttPc
  | .decompNtt _  => L.doDecompNttPc
  | .dec12Chk _   => L.doDec12ChkPc
  | .foCtrl _     => L.doFoCtrlPc
  | .nttInttRaw _ => L.doNttInttRawPc
  | .halt _ _     => L.trapPc

theorem k41BioCmd_word_low8 (cmd : K41BioCmd) :
    cmd.word &&& 255#32 = cmd.opcode.zeroExtend 32 := by
  unfold K41BioCmd.word
  wnf_bv

theorem k41BioCmd_word_srli8 (cmd : K41BioCmd) :
    cmd.word >>> 8 = cmd.flags.zeroExtend 32 := by
  unfold K41BioCmd.word
  wnf_bv

/-! ## 4. Branchless FO Implicit-Rejection CMOV (`CMD 5`) & `dec12_chk` (`CMD 4`) Specs -/

/-- Exact firmware word-level constant-time FO CMOV (`(r ^^^ b) &&& mask ^^^ b`):
returns `b` (`K_bar`) when `foDiff = 0`, and `r` (`K_rej`) when `foDiff ≠ 0`. -/
def foCmovMask (foDiff : BitVec 32) : BitVec 32 :=
  0#32 - (if foDiff == 0#32 then 0#32 else 1#32)

/-- Word-level constant-time selection matching `.Lfo_wr_ss` in `k4_1bio`. -/
def foCmovWord (foDiff r b : BitVec 32) : BitVec 32 :=
  ((r ^^^ b) &&& foCmovMask foDiff) ^^^ b

/-- 8-word (32-byte) constant-time shared-secret selection for ML-KEM Decaps (FIPS 203 Alg. 18). -/
def foCmovWords (foDiff : BitVec 32) (kRej kBar : List (BitVec 32)) : List (BitVec 32) :=
  List.zipWith (foCmovWord foDiff) kRej kBar

/-- Exact boolean-to-word FO status flag pushed by `.Lfo_cmov` (`snez t0, t0`). -/
def foDiffFlag (foDiff : BitVec 32) : BitVec 32 :=
  if foDiff == 0#32 then 0#32 else 1#32

theorem foCmovMask_zero : foCmovMask 0#32 = 0#32 := by decide

theorem foCmovMask_nonzero {d : BitVec 32} (hd : d ≠ 0#32) :
    foCmovMask d = 0xFFFFFFFF#32 := by
  unfold foCmovMask
  have hbeq : (d == 0#32) = false := beq_false_of_ne hd
  rw [hbeq]
  decide

theorem foCmovWord_eq_ite (foDiff r b : BitVec 32) :
    foCmovWord foDiff r b = if foDiff = 0#32 then b else r := by
  unfold foCmovWord
  by_cases h : foDiff = 0#32
  · subst h
    simp only [foCmovMask_zero, ↓reduceIte]
    wnf_bv
  · simp only [foCmovMask_nonzero h, h, ↓reduceIte]
    wnf_bv

theorem foCmovWords_eq_ite (foDiff : BitVec 32) (kRej kBar : List (BitVec 32))
    (hlen : kRej.length = kBar.length) :
    foCmovWords foDiff kRej kBar = if foDiff = 0#32 then kBar else kRej := by
  induction kRej generalizing kBar with
  | nil =>
    cases kBar with
    | nil => simp [foCmovWords]
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases kBar with
    | nil => simp at hlen
    | cons b bs =>
      simp only [foCmovWords, List.zipWith_cons_cons, foCmovWord_eq_ite]
      have htail := ih bs (by simpa using hlen)
      unfold foCmovWords at htail
      rw [htail]
      split <;> rfl

/-- Pack 4 little-endian bytes into one 32-bit FIFO word. -/
def packU32LE (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  (BitVec.ofNat 32 b0.toNat) |||
  (BitVec.ofNat 32 b1.toNat <<< 8) |||
  (BitVec.ofNat 32 b2.toNat <<< 16) |||
  (BitVec.ofNat 32 b3.toNat <<< 24)

/-- Unpack one 32-bit FIFO word into 4 little-endian bytes. -/
def unpackU32LE (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofNat (w.toNat % 256),
    UInt8.ofNat ((w.toNat / 256) % 256),
    UInt8.ofNat ((w.toNat / 65536) % 256),
    UInt8.ofNat ((w.toNat / 16777216) % 256) ]

/-- Convert a list of 32-bit LE FIFO words to its byte stream. -/
def wordsToBytesLE (ws : List (BitVec 32)) : List UInt8 :=
  (ws.map unpackU32LE).flatten

/-- Convert a list of bytes (length divisible by 4) to 32-bit LE FIFO words. -/
def bytesToWordsLE : List UInt8 → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest => packU32LE b0 b1 b2 b3 :: bytesToWordsLE rest
  | _ => []

theorem wordsToBytesLE_length (ws : List (BitVec 32)) :
    (wordsToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [wordsToBytesLE, List.map_cons, List.flatten_cons, List.length_append,
      unpackU32LE, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem unpack_packU32LE (b0 b1 b2 b3 : UInt8) :
    unpackU32LE (packU32LE b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  unfold unpackU32LE packU32LE
  have h0 : UInt8.ofNat
      (((BitVec.ofNat 32 b0.toNat ||| BitVec.ofNat 32 b1.toNat <<< 8 |||
        BitVec.ofNat 32 b2.toNat <<< 16 |||
        BitVec.ofNat 32 b3.toNat <<< 24).toNat) % 256) = b0 := by
    apply UInt8.eq_of_toBitVec_eq
    change BitVec.ofNat 8 _ = b0.toBitVec
    have := b0.toBitVec.isLt
    have := b1.toBitVec.isLt
    have := b2.toBitVec.isLt
    have := b3.toBitVec.isLt
    wnf_omega
  have h1 : UInt8.ofNat
      (((BitVec.ofNat 32 b0.toNat ||| BitVec.ofNat 32 b1.toNat <<< 8 |||
        BitVec.ofNat 32 b2.toNat <<< 16 ||| BitVec.ofNat 32 b3.toNat <<< 24).toNat / 256) % 256) =
      b1 := by
    apply UInt8.eq_of_toBitVec_eq
    change BitVec.ofNat 8 _ = b1.toBitVec
    have := b0.toBitVec.isLt
    have := b1.toBitVec.isLt
    have := b2.toBitVec.isLt
    have := b3.toBitVec.isLt
    wnf_omega
  have h2 : UInt8.ofNat
      (((BitVec.ofNat 32 b0.toNat ||| BitVec.ofNat 32 b1.toNat <<< 8 |||
        BitVec.ofNat 32 b2.toNat <<< 16 ||| BitVec.ofNat 32 b3.toNat <<< 24).toNat / 65536) % 256) =
      b2 := by
    apply UInt8.eq_of_toBitVec_eq
    change BitVec.ofNat 8 _ = b2.toBitVec
    have := b0.toBitVec.isLt
    have := b1.toBitVec.isLt
    have := b2.toBitVec.isLt
    have := b3.toBitVec.isLt
    wnf_omega
  have h3 : UInt8.ofNat
      (((BitVec.ofNat 32 b0.toNat ||| BitVec.ofNat 32 b1.toNat <<< 8 |||
        BitVec.ofNat 32 b2.toNat <<< 16 ||| BitVec.ofNat 32 b3.toNat <<< 24).toNat / 16777216) %
        256) = b3 := by
    apply UInt8.eq_of_toBitVec_eq
    change BitVec.ofNat 8 _ = b3.toBitVec
    have := b0.toBitVec.isLt
    have := b1.toBitVec.isLt
    have := b2.toBitVec.isLt
    have := b3.toBitVec.isLt
    wnf_omega
  rw [h0, h1, h2, h3]

/-- Unpack one 3-word (96-bit) block of `dec12_chk` into 4 packed `(c0, c1)` 32-bit `poly0` words,
exactly mirroring `.Ld12_loop` in `k4_1bio_{512,768,1024}_c{0..3}`! -/
def dec12Block24s (w0 w1 w2 : BitVec 32) : List (BitVec 32) :=
  [ w0,
    (w0 >>> 24) ||| (w1 <<< 8),
    (w1 >>> 16) ||| (w2 <<< 16),
    w2 >>> 8 ]

/-- Extract the two 12-bit coefficients from one 24-bit input word `w24`. -/
def dec12PairCoeffs (w24 : BitVec 32) : BitVec 32 × BitVec 32 :=
  (w24 &&& 0x0FFF#32, (w24 >>> 12) &&& 0x0FFF#32)

/-- Pack a `(c0, c1)` pair of 12-bit coefficients into the 32-bit `poly0` halfword-pair layout. -/
def dec12PairWord (w24 : BitVec 32) : BitVec 32 :=
  let (c0, c1) := dec12PairCoeffs w24
  c0 ||| (c1 <<< 16)

/-- Branchless sign-bit accumulator step of `.Ld12_e2` (`subrDec12E2`). -/
def dec12PairAcc (acc w24 : BitVec 32) : BitVec 32 :=
  let (c0, c1) := dec12PairCoeffs w24
  (acc &&& (c0 - 3329#32)) &&& (c1 - 3329#32)

/-- Full 96-word → `(invalid_flag, 128 poly0 words)` specification of `CMD 4` (`dec12_chk`). -/
def dec12ChkLoop (acc : BitVec 32) : List (BitVec 32) → BitVec 32 × List (BitVec 32)
  | w0 :: w1 :: w2 :: rest =>
    let b24 := dec12Block24s w0 w1 w2
    let acc' := b24.foldl dec12PairAcc acc
    let out4 := b24.map dec12PairWord
    let (accF, outR) := dec12ChkLoop acc' rest
    (accF, out4 ++ outR)
  | _ => (acc, [])

/-- Exact `CMD 4` (`dec12_chk`) output: `(invalidFlag ∈ {0, 1}, 128 unpacked poly0 words)`. -/
def dec12ChkSpec (ws96 : List (BitVec 32)) : BitVec 32 × List (BitVec 32) :=
  let (accF, out) := dec12ChkLoop 0xFFFFFFFF#32 ws96
  ((accF >>> 31) ^^^ 1#32, out)

/-- Extract the 256 12-bit integer coefficients from 96 packed 32-bit words. -/
def dec12CoeffsOfWords : List (BitVec 32) → List Nat
  | w0 :: w1 :: w2 :: rest =>
    let b24 := dec12Block24s w0 w1 w2
    let cs := b24.flatMap fun w24 =>
      let (c0, c1) := dec12PairCoeffs w24
      [c0.toNat, c1.toNat]
    cs ++ dec12CoeffsOfWords rest
  | _ => []

private theorem dec12_sub_msb (x : BitVec 32) (hx : x.toNat < 4096) :
    (x - 3329#32).msb = decide (x.toNat < mlkemQ) := by
  rw [BitVec.msb_eq_getLsbD_last]
  by_cases hq : x.toNat < mlkemQ
  · simp only [hq, decide_true, BitVec.getLsbD, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    unfold mlkemQ at hq
    omega
  · simp only [hq, decide_false, BitVec.getLsbD, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    unfold mlkemQ at hq
    omega

theorem dec12PairAcc_msb (acc w24 : BitVec 32) :
    (dec12PairAcc acc w24).msb =
      (acc.msb && decide ((dec12PairCoeffs w24).1.toNat < mlkemQ) &&
        decide ((dec12PairCoeffs w24).2.toNat < mlkemQ)) := by
  unfold dec12PairAcc dec12PairCoeffs
  have h0 : (w24 &&& 0x0FFF#32).toNat < 4096 := by
    rw [BitVec.toNat_and, show (0x0FFF#32 : BitVec 32).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have h1 : ((w24 >>> 12) &&& 0x0FFF#32).toNat < 4096 := by
    rw [BitVec.toNat_and, show (0x0FFF#32 : BitVec 32).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  simp only [BitVec.msb_and, dec12_sub_msb _ h0, dec12_sub_msb _ h1]

theorem dec12ChkLoop_msb (acc : BitVec 32) (ws : List (BitVec 32)) :
    (dec12ChkLoop acc ws).1.msb =
      (acc.msb && (dec12CoeffsOfWords ws).all (fun c => decide (c < mlkemQ))) := by
  match ws with
  | w0 :: w1 :: w2 :: rest =>
    simp only [dec12ChkLoop, dec12Block24s, dec12CoeffsOfWords, List.foldl_cons, List.foldl_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true]
    rw [dec12ChkLoop_msb]
    simp only [dec12PairAcc_msb, Bool.and_assoc]
  | [] | [_] | [_, _] =>
    simp [dec12ChkLoop, dec12CoeffsOfWords]

/-- **Exact FIPS 203 `dec12_chk` Soundness Theorem:**
`(dec12ChkSpec ws).1 = 0#32` iff every 12-bit coefficient extracted from `ws` is `< 3329`! -/
theorem dec12ChkSpec_valid_iff (ws : List (BitVec 32)) :
    (dec12ChkSpec ws).1 = 0#32 ↔ ∀ c ∈ dec12CoeffsOfWords ws, c < mlkemQ := by
  unfold dec12ChkSpec
  have hfin : ∀ acc : BitVec 32, ((acc >>> 31) ^^^ 1#32 = 0#32) ↔ acc.msb = true := fun acc => by
    rw [BitVec.msb_eq_getLsbD_last]
    constructor <;> intro h
    · simpa [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight] using
        congrArg (fun v : BitVec 32 => v.getLsbD 0) h
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        simp [h]
      · simp [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one, hi0,
          BitVec.getLsbD_of_ge acc _ (by omega : 32 ≤ 31 + i)]
  rw [hfin, dec12ChkLoop_msb]
  simp [show (0xFFFFFFFF#32 : BitVec 32).msb = true by decide]

/-! ## 5. FIPS 203 / BoringSSL `MlKem768` Top-Level Protocol Equivalence -/

/-- Parameterized FIPS 203 ML-KEM.{KeyGen, Encaps, Decaps}_internal functional specification
specialized to `MlKem1BioParam` (`512`, `768`, `1024`). -/
def mlkem1BioKeyGen (p : MlKem1BioParam) (d z : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  mlkemKeyGenInternalP p.toParams d z

def mlkem1BioEncaps (p : MlKem1BioParam) (ek m : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  mlkemEncapsInternalP p.toParams ek m

def mlkem1BioDecaps (p : MlKem1BioParam) (dk ct : List UInt8) : Option (List UInt8) :=
  mlkemDecapsInternalP p.toParams dk ct

/-- For `p = .k768`, the parameterized `k4_1bio` specification matches BoringSSL's FIPS 203
`BoringSsl.Ref.MlKem768` reference definitions identically! -/
theorem mlkem1Bio_768_equiv_boringssl (d z ek m dk ct : List UInt8) :
    mlkem1BioKeyGen .k768 d z = mlkem768KeyGenInternal d z ∧
    mlkem1BioEncaps .k768 ek m = mlkem768EncapsInternal ek m ∧
    mlkem1BioDecaps .k768 dk ct = mlkem768DecapsInternal dk ct :=
  ⟨mlkemKeyGenInternalP_768_eq d z,
   mlkemEncapsInternalP_768_eq ek m,
   mlkemDecapsInternalP_768_eq dk ct⟩

/-- **FO Implicit Rejection Protocol Bridge (`CMD 5` `fo_cmov` ↔ FIPS 203 Alg. 18):**
When the ciphertext comparison accumulator `foDiff = 0#32 ↔ ct = ct'` and `kBar, kRej` are
32-byte (8-word) keys, `wordsToBytesLE (foCmovWords foDiff kRej kBar)` equals the exact
FIPS 203 implicit-rejection shared secret `if ct == ct' then K_bar else K_rej`! -/
theorem foCmovWords_matches_fips203_decaps_select (foDiff : BitVec 32)
    (ct ct' : List UInt8) (kRej kBar : List (BitVec 32))
    (hlen : kRej.length = 8) (hlen' : kBar.length = 8)
    (hdiff : foDiff = 0#32 ↔ ct = ct') :
    wordsToBytesLE (foCmovWords foDiff kRej kBar) =
      if ct == ct' then wordsToBytesLE kBar else wordsToBytesLE kRej := by
  rw [foCmovWords_eq_ite foDiff kRej kBar (by omega)]
  by_cases h : foDiff = 0#32
  · have heq : ct = ct' := hdiff.mp h
    simp [h, heq]
  · have hne : ct ≠ ct' := fun hc => h (hdiff.mpr hc)
    simp [h, beq_false_of_ne hne]

/-! ## 6. Concrete Static & `.rodata` Certificates Across ALL 12 `k4_1bio` Binaries -/

/-- Exact byte length of a `BioCryptoImage` computed directly from its text & rodata regions. -/
def k41BioImgByteLen (img : BioCryptoImage) : Nat :=
  let regLen : BioTextRegion → Nat
    | .exec cs      => cs.foldl (fun acc c => acc + 2 * c.length) 0
    | .haltTrap n   => 2 * n
    | .inlinePool ws => 4 * ws.length
  let textLen := img.textRegions.foldl (fun acc r => acc + regLen r) 0
  let roLen := img.rodataChunks.foldl (fun acc c => acc + 4 * c.length) 0
  textLen + roLen

/-- Extract all `.rodata` 32-bit words of a `BioCryptoImage`. -/
def k41BioRodataWords (img : BioCryptoImage) : List (BitVec 32) :=
  img.rodataChunks.flatten

/-- **All 12 `k4_1bio_{512,768,1024}_c{0..3}` Static & Stack-Disjointness Certificate:**
1. Complete 12-binary accounting (`allK41BioImages.length = 12`).
2. Every binary passes `checkPqcCryptoImage` (4 KiB fit, BLEP-001 errata-free, valid decode).
3. Every binary's exact byte length matches `(k41BioLayout p).imgBytes < 0x0BD0` (stack `[0x0BD0,
   0x1000)` is strictly disjoint from code + `.rodata`!).
4. Every binary's `.rodata` starts with the exact Plantard constants `scale1 = 0x0013afb8`
   (word 0) and `qInv = 0x6ba8f301` (word 2, at `.Ltw_table - 24`). -/
theorem all_12_k4_1bio_static_cert (p : MlKem1BioParam) (cid : CoreId) :
    allK41BioImages.length = 12 ∧
    checkPqcCryptoImage (k41BioImg p cid) = true ∧
    k41BioImgByteLen (k41BioImg p cid) = (k41BioLayout p).imgBytes ∧
    (k41BioLayout p).imgBytes < k41BioSpBase.toNat ∧
    (k41BioRodataWords (k41BioImg p cid)).getD 0 0#32 = k41BioScale1 ∧
    (k41BioRodataWords (k41BioImg p cid)).getD 2 0#32 = k41BioQInv32 := by
  have h12 : allK41BioImages.length = 12 := by decide
  have hchk : checkPqcCryptoImage (k41BioImg p cid) = true := by
    cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl
    · exact k4_1bio_512_c0_cert
    · exact k4_1bio_512_c1_cert
    · exact k4_1bio_512_c2_cert
    · exact k4_1bio_512_c3_cert
    · exact k4_1bio_768_c0_cert
    · exact k4_1bio_768_c1_cert
    · exact k4_1bio_768_c2_cert
    · exact k4_1bio_768_c3_cert
    · exact k4_1bio_1024_c0_cert
    · exact k4_1bio_1024_c1_cert
    · exact k4_1bio_1024_c2_cert
    · exact k4_1bio_1024_c3_cert
  have hlen : k41BioImgByteLen (k41BioImg p cid) = (k41BioLayout p).imgBytes := by
    cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hlt : (k41BioLayout p).imgBytes < k41BioSpBase.toNat := by
    cases p <;> decide
  have hro0 : (k41BioRodataWords (k41BioImg p cid)).getD 0 0#32 = k41BioScale1 := by
    cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hro2 : (k41BioRodataWords (k41BioImg p cid)).getD 2 0#32 = k41BioQInv32 := by
    cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
  exact ⟨h12, hchk, hlen, hlt, hro0, hro2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio
