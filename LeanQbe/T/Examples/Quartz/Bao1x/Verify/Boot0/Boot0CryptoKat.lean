/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0RomGmp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ProofKit
public import LeanQbe.T.Examples.Crypto.Sha512.Spec
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec

/-!
# Phase 2A: FIPS 180-4 Hash-Engine Constant & KAT Verification + `boot1` Handoff ABI
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoKat`)

Strictly `<= std3`, zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom
kernel-checked cryptographic and ABI verification directly on the exact `93,296`-byte
`bao1x-boot0.img` binary (`v0.10.0`, commit `5397e1b4`, load address `0x6000_0000`,
SHA-256 `c16498abcbbdd4d5eadc9cfb9bc2db4087b54bdc98bb3d10a29bd1b30f6ab97f`):

1. **FIPS 180-4 SHA-256 Constants (`bao1xBoot0_sha256_constants_match_fips180_4`):**
   Every one of the `8` words of `SHA256_H` (`0x145c4`) and every one of the `64` words of
   `SHA256_K` (`0x14664`) in `bao1x-boot0.img` `.rodata` matches
   `LeanQbe.T.Examples.Crypto.HmacHkdf.{H0, K, KList}`, and `BLK2S_H` / `BLK3_H` share `SHA256_H`.
2. **FIPS 180-4 SHA-512 Constants (`bao1xBoot0_sha512_constants_match_fips180_4`):**
   Every one of the `16` 32-bit words (`8` 64-bit words in big-endian HI/LO word order) of
   `SHA512_H` (`0x14764`) and every one of the `160` 32-bit words (`80` 64-bit words) of
   `SHA512_K` (`0x147a4`) matches `LeanQbe.T.Examples.Crypto.Sha512.Spec.{initState512, K512}`,
   and `BLK2B_H` shares `SHA512_H`.
3. **FIPS 180-4 SHA-512 Known Answer Test (`bao1xBoot0_sha512_kat_matches_fips180_4`):**
   Applying the pure FIPS 180-4 specification `Sha512.Spec.sha512` directly to the 37-byte KAT
   message `"0NlY  TH3   50Urce   c@n 5et You fr3e"` read from `bao1x-boot0.img` at `0x14544`
   produces the exact 64-byte expected digest stored at `0x14569..0x145a8`
   (`sha512KatDigestLo256`, `sha512KatDigestHi256`), plus exact RFC 8032 Ed25519ph domain string
   at `0x14624`.
4. **All 13 `COMBOHASH` Constant Tables (`bao1xBoot0_all_13_combohash_tables_exact`):**
   Exact first/last words of all `13` tables in `bao1x-boot0.img` `.rodata` matching
   `bao1x_api::sce::combohash`, exact contiguous non-overlapping `HW_SEG_LKEY_MEM` destination
   layout `[0x000, 0x6b0)`, and total `428`-word / `1,712`-byte footprint (also verifying all
   words of `RIPMD_H` and `RIPMD_K`).
5. **`boot0 → boot1` Handoff Header & ABI (`bao1xBoot0_boot1_handoff_abi`):**
   Pinned header & entry trampoline verification of the official `v0.10.0` `bao1x-boot1.img`
   (`195,584` bytes, SHA-256 `b847c946c43eda01910384b08d1b8c562a0c4cd40416191195096da0b57dd703`,
   MD5 `9d221ff8b4d7c177c466c3ddbacada3a`, FIDO2 Ed25519 signed under burned-in slot `0` `"bao1"`),
   `ValidTargetFunctionCode BOOT1_START 2#32`, RRAM partition containment (`[BOOT1_START,
   LOADER_START)`), RV32 instruction decoding of `boot1` entry trampolines & `_start`,
   `ImageAcceptedUnderKey` bridge, and machine-code execution of `boot0::jump_to`
   (`0x6000_6a54..0x6000_6a68`) via `Boot0VerifierCore.symExecSteps_sound` landing in
   `JumpedToBoot1 st' target` (`a0 = KERNEL_START`, `a1 = 0`).
6. **Hardware `COMBOHASH` Driver MMIO Verification (`bao1xBoot0_combohash_driver_mmio`):**
   Machine-code verification via `Boot0ProofKit.{symExecSteps_run, boot0_mmio_masked_poll_loop}`
   of `bao1x-boot0.img`'s `COMBOHASH` MMIO programming blocks (`init_hash` `Init`,
   `Sha512::new`/`Sha256::new` `CR_OPT_IFSTART`, `Sha256` 1-block compression trigger, `Sha512`
   setup & 1..4-block trigger, post-poll `CR_OPT_IFSTART` clear, and `SFR_FR.MFSM_DONE` polls).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto

@[expose] public section

/-! ## 1. Binary Slice Helpers & FIPS 180-4 SHA-256 Constant Verification -/

/-- Pure kernel-reducible ASCII string-to-byte conversion (`c.toNat` per `Char`). -/
def asciiToBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Read a 64-bit constant stored in `bao1x-boot0.img` as two consecutive 32-bit words in
big-endian word order (`HI` at `off`, `LO` at `off + 4`, matching `bao1x_api::sce::combohash`
loaded with `SFR_OPT3 = 0`). -/
def boot0U64HiLoAt (off : Nat) : BitVec 64 :=
  ((boot0U32At off).zeroExtend 64 <<< 32) ||| (boot0U32At (off + 4)).zeroExtend 64

/-- Read `n` consecutive 64-bit HI/LO word-pairs from `bao1x-boot0.img` starting at `off`. -/
def boot0ReadU64HiLos (off n : Nat) : List (BitVec 64) :=
  (List.range n).map (fun i => boot0U64HiLoAt (off + 8 * i))

/-- **Theorem 1 (`bao1xBoot0_sha256_constants_match_fips180_4`):**
Every one of the `8` words of `SHA256_H` (`0x145c4`) and every one of the `64` words of
`SHA256_K` (`0x14664`) stored in `bao1x-boot0.img` `.rodata` (and copied by `init_hash` into
`HW_SEG_LKEY_MEM`) equals the exact FIPS 180-4 SHA-256 `H0` and `K` round constants in
`LeanQbe.T.Examples.Crypto.HmacHkdf`. Furthermore, `BLK2S_H` and `BLK3_H` in
`combohashConstTables` share the exact same `SHA256_H` `.rodata` array at `0x145c4`. -/
theorem bao1xBoot0_sha256_constants_match_fips180_4 :
    boot0ReadU32s 0x145c4 8 = HmacHkdf.H0.toWords ∧
    boot0ReadU32s 0x14664 64 = HmacHkdf.KList ∧
    (∀ i : Fin 8,
      boot0U32At (0x145c4 + 4 * i.val) = HmacHkdf.H0.toWords.getD i.val 0#32) ∧
    (∀ i : Fin 64,
      boot0U32At (0x14664 + 4 * i.val) = HmacHkdf.K i.val) ∧
    (∀ t ∈ combohashConstTables,
      (t.name = "SHA256_H" ∨ t.name = "BLK2S_H" ∨ t.name = "BLK3_H") →
      t.rodataOff = 0x145c4 ∧ t.wordCount = 8 ∧
      (∀ i : Fin 8,
        boot0U32At (t.rodataOff + 4 * i.val) = HmacHkdf.H0.toWords.getD i.val 0#32)) := by
  decide

/-! ## 2. FIPS 180-4 SHA-512 Constant Verification -/

/-- Helper: combining the upper and lower 32-bit halves of any 64-bit word reconstructs `w`. -/
private theorem u64_of_hi_lo (w : BitVec 64) (hi lo : BitVec 32)
    (hHi : hi = (w >>> 32).setWidth 32) (hLo : lo = w.setWidth 32) :
    ((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64) = w := by
  subst hHi; subst hLo
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi64, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
      show 32 + (i - 32) = i by omega]

private theorem sha512_h_words_exact :
    ∀ i : Fin 8,
      let w := Sha512.Spec.initState512.toList.getD i.val 0#64
      boot0U32At (0x14764 + 8 * i.val) = (w >>> 32).setWidth 32 ∧
      boot0U32At (0x14764 + 8 * i.val + 4) = w.setWidth 32 := by
  decide

private theorem sha512_k_words_exact :
    ∀ i : Fin 80,
      let k := Sha512.Spec.k512 i.val
      boot0U32At (0x147a4 + 8 * i.val) = (k >>> 32).setWidth 32 ∧
      boot0U32At (0x147a4 + 8 * i.val + 4) = k.setWidth 32 := by
  decide

private theorem list_eq_of_getD_eq {α : Type} (xs ys : List α) (d : α)
    (hlen : xs.length = ys.length)
    (hget : ∀ i < xs.length, xs.getD i d = ys.getD i d) : xs = ys := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have h := hget i h1
  simp only [List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at h
  exact h

/-- **Theorem 2 (`bao1xBoot0_sha512_constants_match_fips180_4`):**
Every one of the `16` 32-bit words (`8` 64-bit words, HI word first then LO word) of `SHA512_H`
(`0x14764`) and every one of the `160` 32-bit words (`80` 64-bit words, HI word first then LO word)
of `SHA512_K` (`0x147a4`) stored in `bao1x-boot0.img` `.rodata` (and loaded into `COMBOHASH`
`SCERAM` by `init_hash`) matches the exact FIPS 180-4 SHA-512 `initState512` and `K512` in
`LeanQbe.T.Examples.Crypto.Sha512.Spec`. Furthermore, `BLK2B_H` shares `SHA512_H` at `0x14764`. -/
theorem bao1xBoot0_sha512_constants_match_fips180_4 :
    boot0ReadU64HiLos 0x14764 8 = Sha512.Spec.initState512.toList ∧
    boot0ReadU64HiLos 0x147a4 80 = Sha512.Spec.K512 ∧
    (∀ i : Fin 8,
      let w := Sha512.Spec.initState512.toList.getD i.val 0#64
      boot0U32At (0x14764 + 8 * i.val) = (w >>> 32).setWidth 32 ∧
      boot0U32At (0x14764 + 8 * i.val + 4) = w.setWidth 32 ∧
      boot0U64HiLoAt (0x14764 + 8 * i.val) = w) ∧
    (∀ i : Fin 80,
      let k := Sha512.Spec.k512 i.val
      boot0U32At (0x147a4 + 8 * i.val) = (k >>> 32).setWidth 32 ∧
      boot0U32At (0x147a4 + 8 * i.val + 4) = k.setWidth 32 ∧
      boot0U64HiLoAt (0x147a4 + 8 * i.val) = k) ∧
    (∀ t ∈ combohashConstTables,
      (t.name = "SHA512_H" ∨ t.name = "BLK2B_H") →
      t.rodataOff = 0x14764 ∧ t.wordCount = 16 ∧
      boot0ReadU64HiLos t.rodataOff 8 = Sha512.Spec.initState512.toList) := by
  have hHAll : ∀ i : Fin 8,
      let w := Sha512.Spec.initState512.toList.getD i.val 0#64
      boot0U32At (0x14764 + 8 * i.val) = (w >>> 32).setWidth 32 ∧
      boot0U32At (0x14764 + 8 * i.val + 4) = w.setWidth 32 ∧
      boot0U64HiLoAt (0x14764 + 8 * i.val) = w := fun i => by
    obtain ⟨hHi, hLo⟩ := sha512_h_words_exact i
    exact ⟨hHi, hLo, u64_of_hi_lo _ _ _ hHi hLo⟩
  have hKAll : ∀ i : Fin 80,
      let k := Sha512.Spec.k512 i.val
      boot0U32At (0x147a4 + 8 * i.val) = (k >>> 32).setWidth 32 ∧
      boot0U32At (0x147a4 + 8 * i.val + 4) = k.setWidth 32 ∧
      boot0U64HiLoAt (0x147a4 + 8 * i.val) = k := fun i => by
    obtain ⟨hHi, hLo⟩ := sha512_k_words_exact i
    exact ⟨hHi, hLo, u64_of_hi_lo _ _ _ hHi hLo⟩
  have hHList : boot0ReadU64HiLos 0x14764 8 = Sha512.Spec.initState512.toList := by
    apply list_eq_of_getD_eq _ _ 0#64 (by decide)
    intro i hi
    have hi8 : i < 8 := by simp [boot0ReadU64HiLos] at hi; exact hi
    have hGet : (boot0ReadU64HiLos 0x14764 8).getD i 0#64 = boot0U64HiLoAt (0x14764 + 8 * i) := by
      simp [boot0ReadU64HiLos, List.getD, hi8]
    rw [hGet]; exact (hHAll ⟨i, hi8⟩).2.2
  have hKList : boot0ReadU64HiLos 0x147a4 80 = Sha512.Spec.K512 := by
    apply list_eq_of_getD_eq _ _ 0#64 (by decide)
    intro i hi
    have hi80 : i < 80 := by simp [boot0ReadU64HiLos] at hi; exact hi
    have hGet : (boot0ReadU64HiLos 0x147a4 80).getD i 0#64 = boot0U64HiLoAt (0x147a4 + 8 * i) := by
      simp [boot0ReadU64HiLos, List.getD, hi80]
    rw [hGet]; exact (hKAll ⟨i, hi80⟩).2.2
  have hShared : ∀ t ∈ combohashConstTables,
      (t.name = "SHA512_H" ∨ t.name = "BLK2B_H") →
      t.rodataOff = 0x14764 ∧ t.wordCount = 16 := by decide
  refine ⟨hHList, hKList, hHAll, hKAll, fun t ht hName => ?_⟩
  obtain ⟨hOff, hWc⟩ := hShared t ht hName
  exact ⟨hOff, hWc, by rw [hOff]; exact hHList⟩

/-! ## 3. FIPS 180-4 SHA-512 Known Answer Test (KAT) Directly on `bao1x-boot0.img` -/

/-- The 37-byte SHA-512 KAT input string read directly from `bao1x-boot0.img` at `0x14544`. -/
def boot0Sha512KatInput : List UInt8 :=
  boot0ReadBytes 0x14544 37

/-- The 64-byte expected SHA-512 KAT digest read directly from `bao1x-boot0.img` at `0x14569`. -/
def boot0Sha512KatExpected : List UInt8 :=
  boot0ReadBytes 0x14569 64

/-- Explicit 64-byte literal for the expected SHA-512 KAT digest (for fast kernel reduction). -/
def sha512KatExpectedBytes : List UInt8 :=
  Sha512.Spec.hexToBytes
    ("00000007a8d4c9f11f6ad8a8d71aa73a53c7ac392098f7a731b159d50586d7d0" ++
     "8e5174218dbb2eaa7c9599165e6746e199410b9a86e74840052afa23e4976189")

/-- The 32-byte RFC 8032 Ed25519ph domain separator read from `bao1x-boot0.img` at `0x14624`. -/
def boot0Ed25519phDomain : List UInt8 :=
  boot0ReadBytes 0x14624 32

/-- Direct `State512` state at round `t` represented by sliding 4-word windows in `A` (`d,c,b,a`)
and `E` (`h,g,f,e`), enabling O(80) linear-time kernel verification of SHA-512 compression. -/
private def sha512TraceStateFn (A E : Nat → Sha512.Spec.Word64) (t : Nat) :
    Sha512.Spec.State512 where
  h0 := A (t + 3)
  h1 := A (t + 2)
  h2 := A (t + 1)
  h3 := A t
  h4 := E (t + 3)
  h5 := E (t + 2)
  h6 := E (t + 1)
  h7 := E t

private theorem expandSchedule_getD_eq_fn (blk : Sha512.Spec.Block512)
    (W : Nat → Sha512.Spec.Word64)
    (hInit : ∀ i : Fin 16, W i.val = blk.get i.val)
    (hRec : ∀ i < 64,
      W (i + 16) =
        Sha512.Spec.smallSigma1 (W (i + 14)) +
        W (i + 9) +
        Sha512.Spec.smallSigma0 (W (i + 1)) +
        W i) :
    ∀ t < 80, (Sha512.Spec.expandSchedule blk).getD t 0#64 = W t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases h16 : t < 16
    · rw [Sha512.Spec.expandSchedule_get_lt16 blk t h16]
      exact (hInit ⟨t, h16⟩).symm
    · rw [Sha512.Spec.expandSchedule_get_ge16 blk t (by omega) ht]
      rw [ih (t - 2) (by omega) (by omega),
          ih (t - 7) (by omega) (by omega),
          ih (t - 15) (by omega) (by omega),
          ih (t - 16) (by omega) (by omega)]
      have hR := hRec (t - 16) (by omega)
      rw [show t - 16 + 16 = t by omega,
          show t - 16 + 14 = t - 2 by omega,
          show t - 16 + 9 = t - 7 by omega,
          show t - 16 + 1 = t - 15 by omega] at hR
      exact hR.symm

private theorem sha512Rounds_eq_fn (W : List Sha512.Spec.Word64)
    (Wfn Afn Efn : Nat → Sha512.Spec.Word64)
    (hW : ∀ t < 80, W.getD t 0#64 = Wfn t)
    (hStep : ∀ t < 80,
      let a := Afn (t + 3)
      let b := Afn (t + 2)
      let c := Afn (t + 1)
      let d := Afn t
      let e := Efn (t + 3)
      let f := Efn (t + 2)
      let g := Efn (t + 1)
      let h := Efn t
      let t1 := h + Sha512.Spec.bigSigma1 e + Sha512.Spec.ch e f g +
                Sha512.Spec.k512 t + Wfn t
      let t2 := Sha512.Spec.bigSigma0 a + Sha512.Spec.maj a b c
      t1 + t2 = Afn (t + 4) ∧ d + t1 = Efn (t + 4)) :
    ∀ (n t : Nat), t + n ≤ 80 →
      Sha512.Spec.sha512Rounds n t (sha512TraceStateFn Afn Efn t) W =
        sha512TraceStateFn Afn Efn (t + n)
  | 0, _, _ => rfl
  | n + 1, t, htn => by
    dsimp only [Sha512.Spec.sha512Rounds]
    rw [hW t (by omega)]
    have hOne :
        Sha512.Spec.sha512Round (Sha512.Spec.k512 t) (Wfn t) (sha512TraceStateFn Afn Efn t) =
          sha512TraceStateFn Afn Efn (t + 1) := by
      obtain ⟨hA', hE'⟩ := hStep t (by omega)
      unfold Sha512.Spec.sha512Round sha512TraceStateFn
      dsimp only
      rw [hA', hE']
    rw [hOne, sha512Rounds_eq_fn W Wfn Afn Efn hW hStep n (t + 1) (by omega),
        show t + 1 + n = t + (n + 1) by omega]

private abbrev w4 (a b c d : Sha512.Spec.Word64) : RadixTree4 Sha512.Spec.Word64 :=
  .node4 (.leaf a) (.leaf b) (.leaf c) (.leaf d)

private def katWTree : RadixTree4 Sha512.Spec.Word64 :=
  (.node4
    (.node4
      (.node4
        (w4 0x304e6c5920205448#64 0x3320202035305572#64
          0x636520202063406e#64 0x2035657420596f75#64)
        (.node4 (.leaf 0x2066723365800000#64) .empty .empty .empty)
        .empty
        (.node4 .empty .empty .empty (.leaf 0x0000000000000128#64)))
      (.node4
        (w4 0x9c13dcc99ae7ce8e#64 0x925c5f90a58164ad#64
          0x641f87f3377c748b#64 0xecc738b4ed3723c3#64)
        (w4 0xd0639f38ed403366#64 0x81f2a4dd5d1b5f36#64
          0x8631adb7fa53877b#64 0x02881911641d0df9#64)
        (w4 0xd5d73b5fde44ef38#64 0x1a1550b19dd6ac07#64
          0x1cd0d55e576cb575#64 0xd5a5d2c570143c98#64)
        (w4 0xf24def1b35af32c6#64 0xb01cc98c298ca1b1#64
          0xa286aa3de0695ad9#64 0xad951ea65c1479ae#64))
      (.node4
        (w4 0x59a677bb3d797c3b#64 0xc9fc8d5b65dd300b#64
          0x51ee7f001d06dd2d#64 0xd91974df3553c894#64)
        (w4 0x4d8d9a0a07da494f#64 0x90c92b525b7cde71#64
          0xd07d708b7d9706b7#64 0xcf88c1d568b8907b#64)
        (w4 0x8a74ebfacfce5350#64 0xd4c83fdf8c8a4521#64
          0x857aee8a8c8d9a42#64 0xcf1a73264d13dfa6#64)
        (w4 0x86802b4b25788c5d#64 0x8a5a42161d063ad5#64
          0x92dc86a81048d023#64 0x66e5a4da77e5107e#64))
      (.node4
        (w4 0xabbe2fd6dc176106#64 0x69360583637b898c#64
          0xce6fd797e4425b19#64 0x81cf75014f936d97#64)
        (w4 0xcbe1e52187a59ba8#64 0xe3c257b62617f1dc#64
          0xc44dc6f348f8149e#64 0x73920305505882c0#64)
        (w4 0xe1b111360c57c6f6#64 0x31716e432285d9cc#64
          0xbef70c54c1298cb2#64 0x6b3f1fae59fa085e#64)
        (w4 0x40cc3c183bf6f0e0#64 0x53e0fc54eb5562c1#64
          0x2dc75e55eee755b1#64 0xcccad6d5b0393f7f#64)))
    (.node4
      (.node4
        (w4 0x198bc157fe011031#64 0x6a1cd1fafc86aaa3#64
          0x7e52e8f1ba2fe0fc#64 0x136313acc2dc9210#64)
        (w4 0xdbf9d27e86e64e8a#64 0x180afe838e3ec492#64
          0x9fe6851398743ab4#64 0x2dbdbceccab75c66#64)
        (w4 0x9ad62938ba664a65#64 0x2354ca95cb9b1eaa#64
          0x5b139135571a0642#64 0x81de8063a93bdaa1#64)
        (w4 0x5a1426567277f521#64 0x9304b157a4806fdc#64
          0x232298bcaf283fa5#64 0xbd22870f5e5da0d7#64))
      .empty
      .empty
      .empty)
    .empty
    .empty)

private def katATree : RadixTree4 Sha512.Spec.Word64 :=
  (.node4
    (.node4
      (.node4
        (w4 0xa54ff53a5f1d36f1#64 0x3c6ef372fe94f82b#64
          0xbb67ae8584caa73b#64 0x6a09e667f3bcc908#64)
        (w4 0xc59bd791dd1d323d#64 0xe27b9a3029a3bc75#64
          0x7d4341cfdcb0005b#64 0xda1efdc1f3fb0064#64)
        (w4 0xb614bbcf2fb1de1b#64 0xe7c5eb6cd8251702#64
          0x3dce1a5499f2b8c4#64 0x35b8568df788edfb#64)
        (w4 0xe68a04f04d1c932b#64 0x303baf4aa9893322#64
          0x91c03e75a6fd819c#64 0x051e4e75ab6f5f4e#64))
      (.node4
        (w4 0xf8353726bc277f69#64 0xa2fb8e075e326b8a#64
          0x55317fa885b34571#64 0xc133ea451fcf1e06#64)
        (w4 0x32759b0b83d0a0ea#64 0x58330f15d959fe32#64
          0xc99a1b9fcfd28bfe#64 0xe542a6dd5a8860e3#64)
        (w4 0x7b165cfddf6b0c21#64 0x9dec5cafacf22962#64
          0xacb0f10294983782#64 0x44196c3ac71ef507#64)
        (w4 0x9c4ce284764a977f#64 0x98b309f87ac6db7e#64
          0x28b64d31a56cf751#64 0x92dffe971cd6d00c#64))
      (.node4
        (w4 0x948e8849e2b1e28e#64 0xc5b4160dcbcf0a8d#64
          0x69db2208b309077e#64 0xe3a152b0cc36dad8#64)
        (w4 0x8ec8e7df2b5d28bd#64 0x0abae037bf724b07#64
          0xba529a46f9c2fc8d#64 0xa1e206478c43bb16#64)
        (w4 0xcfc53e3658c67e0a#64 0xb739ff43885e243e#64
          0xd225bdf82738d733#64 0xcd99e8a54637763b#64)
        (w4 0xb7787c27d70a78dc#64 0x58116429ac8b66e0#64
          0xf9f96c32cc0044f3#64 0x622f0a086465a40e#64))
      (.node4
        (w4 0xda89acf413e89a0f#64 0x529c758983ee797f#64
          0x50b012e975f05553#64 0x1739336b73816c41#64)
        (w4 0x9728867f7365f42e#64 0x11468116b967ebfb#64
          0x7fdaed474b495883#64 0xaee5028f062b5219#64)
        (w4 0x992e515be591de7b#64 0xf6cbf47e01785f49#64
          0x8485dbdf96da869e#64 0x4fe0ce5282610f59#64)
        (w4 0xebd4f8bb0477bbed#64 0xeb260e6d2a4f74a0#64
          0x597960acad937773#64 0x7c0ae6e0e0e0cd73#64)))
    (.node4
      (.node4
        (w4 0xf0b3d811269f8bc0#64 0x55fe81ed27abb28d#64
          0xa1da8dc108f14a49#64 0xb99fd5480ea11950#64)
        (w4 0x9662ec2c1cb41c44#64 0x2278cd944d1792ea#64
          0xee907ec08b4f45ab#64 0x1adfe554c71f69cc#64)
        (w4 0x1730376b301a81e8#64 0x45eeed046bb64e68#64
          0x5dfd495b32419cee#64 0x053b7683eec4ed37#64)
        (w4 0x455679a666ef7d17#64 0x050273f1ab03ff77#64
          0xa8d907220f4fa7c1#64 0x6256d07ab50319d8#64))
      (.node4
        (w4 0x8c61649aa669a0df#64 0x1758b8c62203ff7c#64
          0x64032a23524fffff#64 0x95f6199fb51800e9#64)
        .empty
        .empty
        .empty)
      .empty
      .empty)
    .empty
    .empty)

private def katETree : RadixTree4 Sha512.Spec.Word64 :=
  (.node4
    (.node4
      (.node4
        (w4 0x5be0cd19137e2179#64 0x1f83d9abfb41bd6b#64
          0x9b05688c2b3e6c1f#64 0x510e527fade682d1#64)
        (w4 0x27b70b0d9ad573d9#64 0xaeb051e5ff4b5611#64
          0x668eaae7b2d93c9f#64 0xbb37aaf64c684ee2#64)
        (w4 0xc0ab894ab43fb14f#64 0x1d7b964b467517a6#64
          0x5713e095ba915b5d#64 0x47add1fff5e89075#64)
        (w4 0x484e715c42ada5b3#64 0xc063548fdd45b608#64
          0xf331e57387931f0f#64 0x9d21f3e5f40a5164#64))
      (.node4
        (w4 0x962c101410adb72b#64 0x221c97212a9de994#64
          0x0c9c6956dc4552db#64 0xaacd18d04a19464e#64)
        (w4 0x38392a5b7154983d#64 0xdf031a3b3019280e#64
          0x061ce0ed481fbec7#64 0x1cffbdfdd832c8c3#64)
        (w4 0x9fe8e1a41cb280ea#64 0x923875dff92baa56#64
          0xfdbcb780c8fb95b5#64 0x821b70c31f32db3d#64)
        (w4 0xd503f2783302c424#64 0x38af3f9c74b8c4b6#64
          0xf72448faf3891b6a#64 0xe1648ff90a8ec0c8#64))
      (.node4
        (w4 0x73c303b30bc7fd88#64 0x0d512064b0beb863#64
          0x285ddcc25bf72ed0#64 0xa3af2b060a6d4a09#64)
        (w4 0xafade7928fc5c36a#64 0x23521805ec0274ce#64
          0x21fe1370963feab8#64 0x4afb849ecc5e8597#64)
        (w4 0x0b67caf42bc589db#64 0x9f4acd6214d04aa3#64
          0x03b1a34af5759d8c#64 0x0e48f81b18a5bf90#64)
        (w4 0x378ceb9ecc2ebcff#64 0x6d465fba0a77e757#64
          0xfe381c94d58b6bd6#64 0x1fb327ff58774a61#64))
      (.node4
        (w4 0xca3cda45583271f9#64 0xddb05638aa8ba52b#64
          0xab007d3c3a3e6526#64 0x563d67bf4a726ce8#64)
        (w4 0xece861b05efb08df#64 0x3849f02a3f08d9d3#64
          0xa40cf21927b8853f#64 0xc60263fcd99eeab0#64)
        (w4 0x335cb31b96d7d5b8#64 0x307180a9f03a13df#64
          0xd99864d45a0a53b1#64 0x3302823f2e3dc25e#64)
        (w4 0x9ab4f75c482673ef#64 0x21be68bd88e7279d#64
          0xbdea6441788794d3#64 0x356ec07e8f6fc4cb#64)))
    (.node4
      (.node4
        (w4 0x6b6943ed88ff0fbf#64 0xc6d64dd0f6774714#64
          0x9d7a9a797f9cf251#64 0xf4771dcae228917f#64)
        (w4 0x5b93ad071dc8ef43#64 0x3246d6d89d777125#64
          0xf3495a380c355bfa#64 0x16ddb8b9832a9aed#64)
        (w4 0x98fabd614a33486f#64 0x2e08b75f8ecd8463#64
          0x8b30c954bb53e1d4#64 0x6b31c3a5efc18ca4#64)
        (w4 0x0664e2262f516f1e#64 0x49f016a7053ba7ac#64
          0xc81acd85d35ba077#64 0x2f08c8b70f8085d2#64))
      (.node4
        (w4 0xa94a2d0ad1194010#64 0x79bd31ee8ba58ad5#64
          0xe190308a3328dac2#64 0x3d4321a1dfd4abd9#64)
        .empty
        .empty
        .empty)
      .empty
      .empty)
    .empty
    .empty)

private def katWFn (i : Nat) : Sha512.Spec.Word64 := RadixTree4.getFast 0#64 4 katWTree i
private def katAFn (i : Nat) : Sha512.Spec.Word64 := RadixTree4.getFast 0#64 4 katATree i
private def katEFn (i : Nat) : Sha512.Spec.Word64 := RadixTree4.getFast 0#64 4 katETree i

private abbrev katSchedProp (i : Nat) : Prop :=
  katWFn (i + 16) =
    Sha512.Spec.smallSigma1 (katWFn (i + 14)) +
    katWFn (i + 9) +
    Sha512.Spec.smallSigma0 (katWFn (i + 1)) +
    katWFn i

private abbrev katRoundProp (t : Nat) : Prop :=
  let a := katAFn (t + 3)
  let b := katAFn (t + 2)
  let c := katAFn (t + 1)
  let d := katAFn t
  let e := katEFn (t + 3)
  let f := katEFn (t + 2)
  let g := katEFn (t + 1)
  let h := katEFn t
  let t1 := h + Sha512.Spec.bigSigma1 e + Sha512.Spec.ch e f g +
            Sha512.Spec.k512 t + katWFn t
  let t2 := Sha512.Spec.bigSigma0 a + Sha512.Spec.maj a b c
  t1 + t2 = katAFn (t + 4) ∧ d + t1 = katEFn (t + 4)

private theorem katSched_chunk0 : ∀ i : Fin 16, katSchedProp i.val := by decide
private theorem katSched_chunk1 : ∀ i : Fin 16, katSchedProp (16 + i.val) := by decide
private theorem katSched_chunk2 : ∀ i : Fin 16, katSchedProp (32 + i.val) := by decide
private theorem katSched_chunk3 : ∀ i : Fin 16, katSchedProp (48 + i.val) := by decide

private theorem katSched_all : ∀ i < 64, katSchedProp i := by
  intro i hi
  by_cases h0 : i < 16
  · exact katSched_chunk0 ⟨i, h0⟩
  · by_cases h1 : i < 32
    · simpa [show 16 + (i - 16) = i by omega] using katSched_chunk1 ⟨i - 16, by omega⟩
    · by_cases h2 : i < 48
      · simpa [show 32 + (i - 32) = i by omega] using katSched_chunk2 ⟨i - 32, by omega⟩
      · simpa [show 48 + (i - 48) = i by omega] using katSched_chunk3 ⟨i - 48, by omega⟩

private theorem katRound_chunk0 : ∀ i : Fin 10, katRoundProp i.val := by decide
private theorem katRound_chunk1 : ∀ i : Fin 10, katRoundProp (10 + i.val) := by decide
private theorem katRound_chunk2 : ∀ i : Fin 10, katRoundProp (20 + i.val) := by decide
private theorem katRound_chunk3 : ∀ i : Fin 10, katRoundProp (30 + i.val) := by decide
private theorem katRound_chunk4 : ∀ i : Fin 10, katRoundProp (40 + i.val) := by decide
private theorem katRound_chunk5 : ∀ i : Fin 10, katRoundProp (50 + i.val) := by decide
private theorem katRound_chunk6 : ∀ i : Fin 10, katRoundProp (60 + i.val) := by decide
private theorem katRound_chunk7 : ∀ i : Fin 10, katRoundProp (70 + i.val) := by decide

private theorem katRound_all : ∀ t < 80, katRoundProp t := by
  intro t ht
  by_cases h0 : t < 10
  · exact katRound_chunk0 ⟨t, h0⟩
  · by_cases h1 : t < 20
    · simpa [show 10 + (t - 10) = t by omega] using katRound_chunk1 ⟨t - 10, by omega⟩
    · by_cases h2 : t < 30
      · simpa [show 20 + (t - 20) = t by omega] using katRound_chunk2 ⟨t - 20, by omega⟩
      · by_cases h3 : t < 40
        · simpa [show 30 + (t - 30) = t by omega] using katRound_chunk3 ⟨t - 30, by omega⟩
        · by_cases h4 : t < 50
          · simpa [show 40 + (t - 40) = t by omega] using katRound_chunk4 ⟨t - 40, by omega⟩
          · by_cases h5 : t < 60
            · simpa [show 50 + (t - 50) = t by omega] using katRound_chunk5 ⟨t - 50, by omega⟩
            · by_cases h6 : t < 70
              · simpa [show 60 + (t - 60) = t by omega] using katRound_chunk6 ⟨t - 60, by omega⟩
              · simpa [show 70 + (t - 70) = t by omega] using katRound_chunk7 ⟨t - 70, by omega⟩

/-- Generic single-block SHA-512 trace theorem avoiding `rw`/`kabstract` on `sha512Rounds 80`
(which would otherwise unfold 80 rounds in `isDefEq`). -/
private theorem sha512_singleBlock_of_trace (msg : List UInt8) (blk : Sha512.Spec.Block512)
    (Wfn Afn Efn : Nat → Sha512.Spec.Word64)
    (hLen : (Sha512.Spec.sha512Pad msg).length / 128 = 1)
    (hBlk : Sha512.Spec.Block512.ofBytesBE (Sha512.Spec.sha512Pad msg) 0 = blk)
    (hS0 : Sha512.Spec.initState512 = sha512TraceStateFn Afn Efn 0)
    (hInit : ∀ i : Fin 16, Wfn i.val = blk.get i.val)
    (hRec : ∀ i < 64,
      Wfn (i + 16) =
        Sha512.Spec.smallSigma1 (Wfn (i + 14)) +
        Wfn (i + 9) +
        Sha512.Spec.smallSigma0 (Wfn (i + 1)) +
        Wfn i)
    (hStep : ∀ t < 80,
      let a := Afn (t + 3)
      let b := Afn (t + 2)
      let c := Afn (t + 1)
      let d := Afn t
      let e := Efn (t + 3)
      let f := Efn (t + 2)
      let g := Efn (t + 1)
      let h := Efn t
      let t1 := h + Sha512.Spec.bigSigma1 e + Sha512.Spec.ch e f g +
                Sha512.Spec.k512 t + Wfn t
      let t2 := Sha512.Spec.bigSigma0 a + Sha512.Spec.maj a b c
      t1 + t2 = Afn (t + 4) ∧ d + t1 = Efn (t + 4)) :
    Sha512.Spec.sha512 msg =
      (Sha512.Spec.initState512.add (sha512TraceStateFn Afn Efn 80)).toBytesBE := by
  dsimp only [Sha512.Spec.sha512]
  rw [hLen]
  dsimp only [Sha512.Spec.sha512CompressBlocks, Sha512.Spec.sha512Compress]
  have hW := expandSchedule_getD_eq_fn blk Wfn hInit hRec
  have hR :=
    sha512Rounds_eq_fn (Sha512.Spec.expandSchedule blk) Wfn Afn Efn hW hStep 80 0 (Nat.le_refl 80)
  have hR' :
      Sha512.Spec.sha512Rounds 80 0 Sha512.Spec.initState512 (Sha512.Spec.expandSchedule blk) =
        sha512TraceStateFn Afn Efn 80 :=
    (congrArg (fun s =>
      Sha512.Spec.sha512Rounds 80 0 s (Sha512.Spec.expandSchedule blk)) hS0).trans hR
  have hC :
      Sha512.Spec.sha512Rounds 80 0 Sha512.Spec.initState512
          (Sha512.Spec.expandSchedule
            (Sha512.Spec.Block512.ofBytesBE (Sha512.Spec.sha512Pad msg) 0)) =
        sha512TraceStateFn Afn Efn 80 :=
    (congrArg (fun b =>
      Sha512.Spec.sha512Rounds 80 0 Sha512.Spec.initState512 (Sha512.Spec.expandSchedule b))
      hBlk).trans hR'
  exact congrArg (fun s => (Sha512.Spec.initState512.add s).toBytesBE) hC

private theorem boot0_kat_input_eq : boot0Sha512KatInput = sha512KatInput := by
  decide

private theorem boot0_kat_expected_eq : boot0Sha512KatExpected = sha512KatExpectedBytes := by
  decide

private theorem boot0_kat_sha512_eq :
    Sha512.Spec.sha512 boot0Sha512KatInput = boot0Sha512KatExpected := by
  rw [boot0_kat_input_eq, boot0_kat_expected_eq]
  have hLen : (Sha512.Spec.sha512Pad sha512KatInput).length / 128 = 1 := by
    have hm : sha512KatInput.length = 37 := rfl
    simp only [Sha512.Spec.sha512Pad, List.length_append, List.length_singleton,
      List.length_replicate, Sha512.Spec.sha512ZeroPadCount, hm]
    decide
  let b0 : Sha512.Spec.Block512 :=
    ⟨0x304e6c5920205448#64, 0x3320202035305572#64, 0x636520202063406e#64, 0x2035657420596f75#64,
     0x2066723365800000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
     0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64,
     0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000128#64⟩
  have hBlk : Sha512.Spec.Block512.ofBytesBE (Sha512.Spec.sha512Pad sha512KatInput) 0 = b0 := by
    have hz : Sha512.Spec.sha512ZeroPadCount sha512KatInput.length = 74 := rfl
    have hPad : Sha512.Spec.sha512Pad sha512KatInput =
        (sha512KatInput ++ [0x80] ++ List.replicate 74 0) ++
          Sha512.Spec.u128ToBytesBE 296 := by
      unfold Sha512.Spec.sha512Pad; rw [hz]; rfl
    rw [hPad]; rfl
  exact (sha512_singleBlock_of_trace sha512KatInput b0 katWFn katAFn katEFn
    hLen hBlk rfl (by decide) katSched_all katRound_all).trans (by decide)

/-- **Theorem 3 (`bao1xBoot0_sha512_kat_matches_fips180_4`):**
Kernel-checked FIPS 180-4 SHA-512 KAT verification directly on `bao1x-boot0.img`:
1. The 37-byte message at `0x14544` equals `"0NlY  TH3   50Urce   c@n 5et You fr3e"`
   (`sha512KatInput`),
2. Applying the pure FIPS 180-4 specification `Sha512.Spec.sha512` to `boot0Sha512KatInput`
   produces the EXACT 64-byte expected digest stored in `bao1x-boot0.img` at `0x14569..0x145a8`,
3. That 64-byte digest matches `sha512KatDigestLo256` and `sha512KatDigestHi256`,
4. The 32-byte string at `0x14624` (loaded by `ed25519_dalek` prehash verification at `0x6001_2d7e`)
   equals the RFC 8032 Ed25519ph domain separator `"SigEd25519 no Ed25519 collisions"`. -/
theorem bao1xBoot0_sha512_kat_matches_fips180_4 :
    boot0Sha512KatInput = sha512KatInput ∧
    boot0Sha512KatInput = asciiToBytes "0NlY  TH3   50Urce   c@n 5et You fr3e" ∧
    Sha512.Spec.sha512 boot0Sha512KatInput = boot0Sha512KatExpected ∧
    BitVec.ofNat 256 (bytesToNatLE (boot0Sha512KatExpected.take 32)) = sha512KatDigestLo256 ∧
    BitVec.ofNat 256 (bytesToNatLE (boot0Sha512KatExpected.drop 32)) = sha512KatDigestHi256 ∧
    boot0Ed25519phDomain = asciiToBytes "SigEd25519 no Ed25519 collisions" :=
  ⟨boot0_kat_input_eq, by decide, boot0_kat_sha512_eq, by decide, by decide, by decide⟩

/-! ## 4. Exact Footprint, Non-Overlap, & Boundary Words of All 13 `COMBOHASH` Tables -/

/-- Exact `(name, rodataOff, wordCount, dstOff, firstWord, lastWord)` specification of all `13`
`COMBOHASH` constant tables in `bao1x-boot0.img` `.rodata` (verified word-for-word against
`bao1x_api::sce::combohash`). Note that `SHA512_K`'s true last word (index `159`) is `0x4a475817`
(the low 32 bits of `K512[79] = 0x6c44198c4a475817`), and `BLK2_X`, `BLK3_X`, `RIPMD_X`, and
`RAMSEG_SHA3` have exact hardware-packed lookup/round tables. -/
def combohashExactTables : List HashConstTableDesc :=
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

/-- Check that a list of `HashConstTableDesc` entries forms a strictly contiguous, non-overlapping
partition starting at byte offset `startOff` and ending at `endOff`. -/
def isContiguousDstLayout : Nat → List HashConstTableDesc → Nat → Bool
  | cur, [], endOff => cur == endOff
  | cur, t :: ts, endOff =>
    t.wordCount > 0 && t.dstOff == cur &&
    isContiguousDstLayout (cur + 4 * t.wordCount) ts endOff

/-- **Theorem 4 (`bao1xBoot0_all_13_combohash_tables_exact`):**
Verifies across ALL `13` `COMBOHASH` constant tables in `bao1x-boot0.img`:
1. `combohashConstTables` and `combohashExactTables` both have `13` entries with identical
   `(name, rodataOff, wordCount, dstOff)` layout,
2. Total footprint is `428` 32-bit words = `1,712` (`0x6b0`) bytes, strictly inside `SCERAM`
   (`10,240` bytes),
3. Destination offsets in `HW_SEG_LKEY_MEM` (`0x4002_0000..0x4002_06b0`) form a strictly
   contiguous, pairwise non-overlapping partition `[0x000, 0x6b0)`,
4. Every table lies within `bao1x-boot0.img` `.rodata` (`rodataOff + 4 * wordCount ≤ 93296`) and
   its EXACT first and last 32-bit words in `bao1x-boot0.img` match `combohashExactTables`,
5. All `6` words of `RIPMD_H` (`0x14aac`) and all `10` words of `RIPMD_K` (`0x14ac4`) match
   standard RIPEMD-160 / `bao1x_api::sce::combohash`. -/
theorem bao1xBoot0_all_13_combohash_tables_exact :
    combohashConstTables.length = 13 ∧
    combohashExactTables.length = 13 ∧
    (combohashConstTables.map (fun t => (t.name, t.rodataOff, t.wordCount, t.dstOff))) =
      (combohashExactTables.map (fun t => (t.name, t.rodataOff, t.wordCount, t.dstOff))) ∧
    combohashConstTables.foldl (fun acc t => acc + t.wordCount) 0 = 428 ∧
    4 * (combohashConstTables.foldl (fun acc t => acc + t.wordCount) 0) = 1712 ∧
    isContiguousDstLayout 0x000 combohashConstTables 0x6b0 = true ∧
    (∀ i j : Fin 13, i ≠ j →
      let ti := combohashConstTables[i.val]'(i.isLt)
      let tj := combohashConstTables[j.val]'(j.isLt)
      ti.dstOff + 4 * ti.wordCount ≤ tj.dstOff ∨
      tj.dstOff + 4 * tj.wordCount ≤ ti.dstOff) ∧
    (∀ t ∈ combohashExactTables,
      t.wordCount > 0 ∧
      t.rodataOff + 4 * t.wordCount ≤ bao1xBoot0Size ∧
      t.dstOff + 4 * t.wordCount ≤ 0x6b0 ∧
      boot0U32At t.rodataOff = t.firstWord ∧
      boot0U32At (t.rodataOff + 4 * (t.wordCount - 1)) = t.lastWord) ∧
    boot0ReadU32s 0x14aac 6 =
      [0x67452301#32, 0xefcdab89#32, 0x98badcfe#32, 0x10325476#32, 0xc3d2e1f0#32, 0x00000000#32] ∧
    boot0ReadU32s 0x14ac4 10 =
      [0x00000000#32, 0x50a28be6#32, 0x5a827999#32, 0x5c4dd124#32, 0x6ed9eba1#32,
       0x6d703ef3#32, 0x8f1bbcdc#32, 0x7a6d76e9#32, 0xa953fd4e#32, 0x00000000#32] := by
  decide


/-! ## 5. Upstream `bao1x-boot1.img` Header & `boot0 → boot1` Handoff ABI -/

/-- Exact byte length of the official `v0.10.0` `bao1x-boot1.img` (`195,584` = `0x2fc00` bytes,
commit `5397e1b4`, load address `BOOT1_START = 0x6002_0000`). -/
def bao1xBoot1Size : Nat := 195584

/-- Pinned SHA-256 hex digest of official `v0.10.0` `bao1x-boot1.img`. -/
abbrev sha256HexBao1xBoot1 : String :=
  "b847c946c43eda01910384b08d1b8c562a0c4cd40416191195096da0b57dd703"

/-- Pinned MD5 hex digest of official `v0.10.0` `bao1x-boot1.img` (matching `sums.txt`). -/
abbrev md5HexBao1xBoot1 : String :=
  "9d221ff8b4d7c177c466c3ddbacada3a"

/-- Total RRAM storage length (`4` MiB = `0x40_0000` bytes, `bao1x_api::RRAM_STORAGE_LEN`). -/
def RRAM_STORAGE_LEN : Nat := 0x40_0000

/-- Maximum FIDO2/WebAuthn `aad` length (`bao1x_api::signatures::AAD_LENGTH`). -/
def SIG_AAD_MAX_LEN : Nat := 60

/-- Pinned `SignatureInFlash` header extracted verbatim from official `v0.10.0` `bao1x-boot1.img`
(FIDO2/WebAuthn Ed25519 signed under burned-in slot `0` `"bao1"` with `aad_len = 37`). -/
def bao1xBoot1Header : SigBlockHeader where
  signature    :=
    0x04ab43658a1027a805514b5942d164ecbde7c56d43d733b068fd9bd6b116104d#256 ++
    0xcf6d239b4d0c036d4ac2d0c587e6de927583a8e0864e5dc74a3de6f0f1bc20d7#256
  aadLen       := 37#32
  version      := BAOCHIP_SIG_VER
  magic0       := MAGIC_WORD0
  magic1       := MAGIC_WORD1
  signedLen    := 195452#32
  functionCode := 2#32          -- `FunctionCode::Boot1`
  antiRollback := 1#32

/-- Pinned entry trampolines, `StaticsInRom` fields, commit tag, and `_start` prologue words
extracted verbatim from official `v0.10.0` `bao1x-boot1.img` (`0x6002_0000`, `0x6002_0300`,
`0x6002_0400..0x6002_0417`). -/
structure Boot1EntrySnapshot where
  jalSigBlock    : BitVec 32 -- offset 0x000: `jal x0, +0x300` -> 0x6002_0300
  jalStatics     : BitVec 32 -- offset 0x300: `jal x0, +0x100` -> 0x6002_0400
  staticsVersion : BitVec 16 -- offset 0x304: `1`
  validPokes     : BitVec 16 -- offset 0x306: `5`
  dataOrigin     : BitVec 32 -- offset 0x308: `SRAM_BASE` (`0x6100_0000`)
  dataSizeBytes  : BitVec 32 -- offset 0x30c: `0x6000`
  commitHash     : BitVec 32 -- offset 0x0b4: `0x5397e1b4` (`v0.10.0`)
  startInsn0     : BitVec 32 -- 0x6002_0400: `lui a0, 0x61200`
  startInsn1     : BitVec 16 -- 0x6002_0404: `c.mv sp, a0`
  startInsn2     : BitVec 16 -- 0x6002_0406: `c.addi sp, -4`
  startInsn3     : BitVec 32 -- 0x6002_0408: `auipc t0, 0`
  startInsn4     : BitVec 32 -- 0x6002_040c: `addi t0, t0, 18`
  startInsn5     : BitVec 32 -- 0x6002_0410: `csrrw zero, mtvec, t0`
  startInsn6     : BitVec 32 -- 0x6002_0414: `jal x0, +0xd66c` -> `0x6002_da80` (`rust_entry`)
  deriving DecidableEq, Repr

def bao1xBoot1Entry : Boot1EntrySnapshot where
  jalSigBlock    := 0x3000_006f#32
  jalStatics     := 0x1000_006f#32
  staticsVersion := 1#16
  validPokes     := 5#16
  dataOrigin     := SRAM_BASE
  dataSizeBytes  := 0x6000#32
  commitHash     := 0x5397_e1b4#32
  startInsn0     := 0x6120_0537#32
  startInsn1     := 0x812a#16
  startInsn2     := 0x1171#16
  startInsn3     := 0x0000_0297#32
  startInsn4     := 0x0122_8293#32
  startInsn5     := 0x3052_9073#32
  startInsn6     := 0x66c0_d06f#32

/-- Symbolic initial state at `PC_JUMP_TO_ENTRY` (`0x6000_6a54`) with masked target `s3` and
unmasking key tag `s4`. -/
def symJumpToInit (maskedTarget tag : BitVec 32) : SymBlockState where
  pc   := PC_JUMP_TO_ENTRY
  regs := (SymRegs.empty.set .s3 (some maskedTarget)).set .s4 (some tag)

/-- Exact 8-step symbolic trace of `boot0::jump_to` (`0x6000_6a54..0x6000_6a68`) for ANY
aligned jump target `target` and ANY 32-bit XOR mask `tag`! -/
private theorem symExecSteps_jumpTo_exact (target tag : BitVec 32) (hAl : target.toNat % 2 = 0) :
    ∃ sym',
      symExecSteps 8 (symJumpToInit (target ^^^ tag) tag) = some sym' ∧
      sym'.pc = target ∧
      sym'.regs.get .a0 = some KERNEL_START ∧
      sym'.regs.get .a1 = some 0#32 := by
  have hd0 : boot0FetchDecode 0x6000_6a54#32 = some (4, ⟨.LUI .a0 (.int64 0x600a0)⟩) := by decide
  have hd1 : boot0FetchDecode 0x6000_6a58#32 = some (4, ⟨.ADDI .a0 .a0 (.int64 (-768))⟩) := by
    decide
  have hd2 : boot0FetchDecode 0x6000_6a5c#32 = some (2, ⟨.ADD .t0 .x0 .s3⟩) := by decide
  have hd3 : boot0FetchDecode 0x6000_6a5e#32 = some (2, ⟨.ADD .t1 .x0 .s4⟩) := by decide
  have hd4 : boot0FetchDecode 0x6000_6a60#32 = some (2, ⟨.ADD .a0 .x0 .a0⟩) := by decide
  have hd5 : boot0FetchDecode 0x6000_6a62#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 0)⟩) := by decide
  have hd6 : boot0FetchDecode 0x6000_6a64#32 = some (4, ⟨.XOR .t0 .t1 .t0⟩) := by decide
  have hd7 : boot0FetchDecode 0x6000_6a68#32 = some (2, ⟨.JALR .x0 .t0 (.int64 0)⟩) := by decide
  have hXor : tag ^^^ (target ^^^ tag) = target := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases tag.getLsbD i <;> cases target.getLsbD i <;> rfl
  have hMask : (target + 0#32) &&& ~~~1#32 = target := by
    rw [BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases i with
    | zero =>
      have h0 : target.getLsbD 0 = false := by
        change Nat.testBit target.toNat 0 = false
        rw [Nat.testBit_zero, hAl]; rfl
      rw [h0]; rfl
    | succ k =>
      have h1 : (1#32).getLsbD (k + 1) = false := by
        change Nat.testBit (1#32).toNat (k + 1) = false
        have h1nat : (1#32).toNat = 1 := rfl
        rw [h1nat, Nat.testBit_succ]
        change Nat.testBit 0 k = false
        exact Nat.zero_testBit k
      rw [h1]; simp
  have hHi : (Int64.toBitVec 0x600a0).setWidth 32 <<< 12 = 0x600a_0000#32 := by decide
  have hK : 0x600a_0000#32 + (Int64.toBitVec (-768)).setWidth 32 = KERNEL_START := by decide
  have hZ : 0#32 + (Int64.toBitVec 0).setWidth 32 = 0#32 := by decide
  let r0 : SymRegs := (SymRegs.empty.set .s3 (some (target ^^^ tag))).set .s4 (some tag)
  let r1 : SymRegs := r0.set .a0 (some 0x600a_0000#32)
  let r2 : SymRegs := r1.set .a0 (some KERNEL_START)
  let r3 : SymRegs := r2.set .t0 (some (target ^^^ tag))
  let r4 : SymRegs := r3.set .t1 (some tag)
  let r5 : SymRegs := r4.set .a0 (some KERNEL_START)
  let r6 : SymRegs := r5.set .a1 (some 0#32)
  let r7 : SymRegs := r6.set .t0 (some target)
  have hr1_a0 : r1.get .a0 = some 0x600a_0000#32 := symRegs_get_set_same _ _ _ (by decide)
  have hr2_s3 : r2.get .s3 = some (target ^^^ tag) := by
    rw [symRegs_get_set_ne _ _ _ _ (by decide), symRegs_get_set_ne _ _ _ _ (by decide),
        symRegs_get_set_ne _ _ _ _ (by decide), symRegs_get_set_same _ _ _ (by decide)]
  have hr3_s4 : r3.get .s4 = some tag := by
    rw [symRegs_get_set_ne _ _ _ _ (by decide), symRegs_get_set_ne _ _ _ _ (by decide),
        symRegs_get_set_ne _ _ _ _ (by decide), symRegs_get_set_same _ _ _ (by decide)]
  have hr4_a0 : r4.get .a0 = some KERNEL_START := by
    rw [symRegs_get_set_ne _ _ _ _ (by decide), symRegs_get_set_ne _ _ _ _ (by decide),
        symRegs_get_set_same _ _ _ (by decide)]
  have hr6_t1 : r6.get .t1 = some tag := by
    rw [symRegs_get_set_ne _ _ _ _ (by decide), symRegs_get_set_ne _ _ _ _ (by decide),
        symRegs_get_set_same _ _ _ (by decide)]
  have hr6_t0 : r6.get .t0 = some (target ^^^ tag) := by
    rw [symRegs_get_set_ne _ _ _ _ (by decide), symRegs_get_set_ne _ _ _ _ (by decide),
        symRegs_get_set_ne _ _ _ _ (by decide), symRegs_get_set_same _ _ _ (by decide)]
  have hr7_t0 : r7.get .t0 = some target := symRegs_get_set_same _ _ _ (by decide)
  have hr7_a0 : r7.get .a0 = some KERNEL_START := by
    rw [symRegs_get_set_ne _ _ _ _ (by decide), symRegs_get_set_ne _ _ _ _ (by decide),
        symRegs_get_set_same _ _ _ (by decide)]
  have hr7_a1 : r7.get .a1 = some 0#32 := by
    rw [symRegs_get_set_ne _ _ _ _ (by decide), symRegs_get_set_same _ _ _ (by decide)]
  have hs1 : symExecStep { pc := 0x6000_6a54#32, regs := r0 } =
      some { pc := 0x6000_6a58#32, regs := r1 } :=
    symExecStep_of_alu hd0 (by unfold symExecAlu; dsimp only; rw [hHi]; rfl)
  have hs2 : symExecStep { pc := 0x6000_6a58#32, regs := r1 } =
      some { pc := 0x6000_6a5c#32, regs := r2 } :=
    symExecStep_of_alu hd1 (by
      unfold symExecAlu; dsimp only; rw [hr1_a0]; dsimp only [Option.map]; rw [hK]; rfl)
  have hs3 : symExecStep { pc := 0x6000_6a5c#32, regs := r2 } =
      some { pc := 0x6000_6a5e#32, regs := r3 } :=
    symExecStep_of_alu hd2 (by
      unfold symExecAlu; dsimp only; rw [symRegs_get_x0, hr2_s3]
      dsimp only [optBin]; rw [BitVec.zero_add]; rfl)
  have hs4 : symExecStep { pc := 0x6000_6a5e#32, regs := r3 } =
      some { pc := 0x6000_6a60#32, regs := r4 } :=
    symExecStep_of_alu hd3 (by
      unfold symExecAlu; dsimp only; rw [symRegs_get_x0, hr3_s4]
      dsimp only [optBin]; rw [BitVec.zero_add]; rfl)
  have hs5 : symExecStep { pc := 0x6000_6a60#32, regs := r4 } =
      some { pc := 0x6000_6a62#32, regs := r5 } :=
    symExecStep_of_alu hd4 (by
      unfold symExecAlu; dsimp only; rw [symRegs_get_x0, hr4_a0]
      dsimp only [optBin]; rw [BitVec.zero_add]; rfl)
  have hs6 : symExecStep { pc := 0x6000_6a62#32, regs := r5 } =
      some { pc := 0x6000_6a64#32, regs := r6 } :=
    symExecStep_of_alu hd5 (by
      unfold symExecAlu; dsimp only; rw [symRegs_get_x0]; dsimp only [Option.map]; rw [hZ]; rfl)
  have hs7 : symExecStep { pc := 0x6000_6a64#32, regs := r6 } =
      some { pc := 0x6000_6a68#32, regs := r7 } :=
    symExecStep_of_alu hd6 (by
      unfold symExecAlu; dsimp only; rw [hr6_t1, hr6_t0]; dsimp only [optBin]; rw [hXor]; rfl)
  have hs8 : symExecStep { pc := 0x6000_6a68#32, regs := r7 } =
      some { pc := target, regs := r7 } :=
    symExecStep_of_alu hd7 (by
      unfold symExecAlu; dsimp only; rw [hr7_t0, symRegs_set_x0]
      change (if ((target + 0#32) &&& ~~~1#32).toNat % 2 = 0 then
          some ({ pc := (target + 0#32) &&& ~~~1#32, regs := r7 } : SymBlockState) else none) = _
      rw [hMask]; simp only [hAl, ↓reduceIte])
  have hRun : symExecSteps 8 (symJumpToInit (target ^^^ tag) tag) =
      some { pc := target, regs := r7 } :=
    symExecSteps_succ hs1 (symExecSteps_succ hs2 (symExecSteps_succ hs3
      (symExecSteps_succ hs4 (symExecSteps_succ hs5 (symExecSteps_succ hs6
        (symExecSteps_succ hs7 (symExecSteps_succ hs8 rfl)))))))
  exact ⟨{ pc := target, regs := r7 }, hRun, rfl, hr7_a0, hr7_a1⟩

/-- Machine-code execution of `bao1x-boot0.img`'s `jump_to` (`0x6000_6a54..0x6000_6a68`) directly
under `Kraken.RISCV.MmioByteSteps .rv32imacM` for ANY valid boot target `target ∈ {BOOT1_START,
LOADER_START}` and ANY 32-bit XOR mask `tag`: unmasks `t0 = tag ^^^ (target ^^^ tag) = target`,
sets `a0 = KERNEL_START`, `a1 = 0`, and jumps directly into `JumpedToBoot1 st' target`! -/
theorem bao1xBoot0_jumpTo_exec (env : MmioEnv 32) (st : MmioState 32)
    (target tag : BitVec 32)
    (hTgt : target = BOOT1_START ∨ target = LOADER_START)
    (hPc : st.mach.pc = pc64 PC_JUMP_TO_ENTRY)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hS3 : st.mach.data.regs.get .s3 = target ^^^ tag)
    (hS4 : st.mach.data.regs.get .s4 = tag) :
    ∃ st', Boot0Steps env 8 st st' ∧
      JumpedToBoot1 st' target ∧
      MmioLogExtends st.mmioLog st'.mmioLog := by
  have hAl : target.toNat % 2 = 0 := by
    rcases hTgt with rfl | rfl <;> decide
  obtain ⟨sym', hSym, hPc', hA0, hA1⟩ := symExecSteps_jumpTo_exact target tag hAl
  have hAgrees : (symJumpToInit (target ^^^ tag) tag).regs.agrees st.mach.data.regs :=
    symRegs_set_agrees_val
      (symRegs_set_agrees_val (SymRegs.empty_agrees _) .s3 (target ^^^ tag) hS3)
      .s4 tag hS4
  obtain ⟨_, st', hSteps, _, hMatch', hExt, _⟩ :=
    symExecSteps_sound env 8 hLayout (fun _ hp => by cases hp)
      ⟨hPc, hAgrees, fun _ hp => by cases hp⟩ trivial hSym
  rcases hMatch' with ⟨hStPc, hStRegs, _⟩
  refine ⟨st', hSteps, ⟨hTgt, ?_, hStRegs .a0 KERNEL_START hA0, hStRegs .a1 0#32 hA1⟩, hExt⟩
  unfold pc32; rw [hStPc, hPc', pc32_pc64]

/-- **Theorem 5 (`bao1xBoot0_boot1_handoff_abi`):**
Complete `boot0 → boot1` header validity, partition containment, entry-trampoline decoding,
`ImageAcceptedUnderKey` bridge, and `jump_to` machine-code ABI compatibility theorem for the
official `v0.10.0` `bao1x-boot1.img` (`195,584` B, `0x5397e1b4`, load address `BOOT1_START`):
1. `bao1xBoot1Header` satisfies every non-cryptographic `SignatureInFlash` requirement:
   `magic0 = MAGIC_WORD0`, `magic1 = MAGIC_WORD1`, `version = BAOCHIP_SIG_VER`,
   `ValidTargetFunctionCode BOOT1_START 2#32`, `aadLen = 37 ≤ 60`, `antiRollback = 1`,
   `UNSIGNED_LEN + signedLen = bao1xBoot1Size = 195584`, fits strictly inside
   `[BOOT1_START, LOADER_START)` and within `RRAM_STORAGE_LEN`, and `FunctionCode::Boot1`
   (`2`) dispatches through `validateImageJumpTable[2] = 0x6000_b858` (`OWC_BOOT1_ARB = 59`).
2. `bao1x-boot1.img`'s entry trampolines and `_start` prologue decode directly under
   `Kraken.RISCV.{decode32, decode16}`:
   - `0x6002_0000`: `jal x0, +0x300` (`0x6002_0300`, matching `boot0` header trampoline),
   - `0x6002_0300`: `jal x0, +0x100` (`0x6002_0400`, `StaticsInRom` version `1`, `SRAM_BASE`),
   - `0x6002_0400`: sets `sp := SRAM_TOP - 4 = 0x611f_fffc`, `mtvec := 0x6002_041a`, and jumps
     to `boot1::rust_entry` (`0x6002_da80`),
   - commit tag `0x5397e1b4` matches `bao1x-boot0.img` word `0x00b4`.
3. Under any `SigCheckOracle`, `dmem`, and unrevoked burned-in key slot `k : Fin 4` accepting
   `bao1xBoot1Header`, `ImageAcceptedUnderKey oracle dmem BOOT1_START bao1xBoot1Header k` holds.
4. Executing `boot0::jump_to` (`0x6000_6a54..0x6000_6a68`) in `bao1x-boot0.img` with ANY
   burned-in key tag `tag = (bao1xBoot0Pubkeys k).tag` and masked target `s3 = BOOT1_START ^^^ tag`
   executes `8` `Boot0Steps` and enters `JumpedToBoot1 st' BOOT1_START` (`pc32 = BOOT1_START`,
   `a0 = KERNEL_START`, `a1 = 0`). -/
theorem bao1xBoot0_boot1_handoff_abi :
    (bao1xBoot1Header.magic0 = MAGIC_WORD0 ∧
     bao1xBoot1Header.magic1 = MAGIC_WORD1 ∧
     bao1xBoot1Header.version = BAOCHIP_SIG_VER ∧
     ValidTargetFunctionCode BOOT1_START bao1xBoot1Header.functionCode ∧
     bao1xBoot1Header.aadLen.toNat ≤ SIG_AAD_MAX_LEN ∧
     UNSIGNED_LEN + bao1xBoot1Header.signedLen.toNat = bao1xBoot1Size ∧
     BOOT1_START.toNat + bao1xBoot1Size ≤ LOADER_START.toNat ∧
     bao1xBoot1Header.signedLen.toNat ≤
       RRAM_STORAGE_LEN - ((BOOT1_START.toNat - BOOT0_START.toNat) + UNSIGNED_LEN) ∧
     validateImageJumpTable ⟨2, by decide⟩ = 0x6000_b858#32 ∧
     bao1xBoot1Entry.commitHash = boot0U32At 0x00b4 ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.jalSigBlock = some ⟨.JAL .x0 (.int64 0x300)⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.jalStatics = some ⟨.JAL .x0 (.int64 0x100)⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.startInsn0 = some ⟨.LUI .a0 (.int64 0x61200)⟩ ∧
     Kraken.RISCV.decode16 .RV32 bao1xBoot1Entry.startInsn1 = some ⟨.ADD .sp .x0 .a0⟩ ∧
     Kraken.RISCV.decode16 .RV32 bao1xBoot1Entry.startInsn2 = some ⟨.ADDI .sp .sp (.int64 (-4))⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.startInsn3 = some ⟨.AUIPC .t0 (.int64 0)⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.startInsn4 = some ⟨.ADDI .t0 .t0 (.int64 18)⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.startInsn5 = some ⟨.CSRRW .x0 .t0 0x305#12⟩ ∧
     Kraken.RISCV.decode32 .RV32 bao1xBoot1Entry.startInsn6 = some ⟨.JAL .x0 (.int64 0xd66c)⟩) ∧
    (∀ (oracle : SigCheckOracle) (dmem : Mem 32) (k : Fin 4),
      KeyNotRevoked dmem k →
      oracle.validPubkey (bao1xBoot0Pubkeys k).pk →
      oracle.sigAccepted (bao1xBoot0Pubkeys k).pk bao1xBoot1Header.signature
        BOOT1_START bao1xBoot1Header.signedLen bao1xBoot1Header.aadLen dmem →
      ImageAcceptedUnderKey oracle dmem BOOT1_START bao1xBoot1Header k) ∧
    (∀ (env : MmioEnv 32) (st : MmioState 32) (k : Fin 4),
      st.mach.pc = pc64 PC_JUMP_TO_ENTRY →
      Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .s3 = BOOT1_START ^^^ (bao1xBoot0Pubkeys k).tag →
      st.mach.data.regs.get .s4 = (bao1xBoot0Pubkeys k).tag →
      ∃ st', Boot0Steps env 8 st st' ∧ JumpedToBoot1 st' BOOT1_START) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
            by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
            by decide⟩
    unfold ValidTargetFunctionCode bao1xBoot1Header
    have hne : BOOT1_START ≠ BOOT0_START := by decide
    simp [hne]
  · intro oracle dmem k hNotRev hValidPk hSigAcc
    refine ⟨rfl, rfl, rfl, ?_, ?_, hNotRev, hValidPk, hSigAcc⟩
    · unfold ValidTargetFunctionCode bao1xBoot1Header
      have hne : BOOT1_START ≠ BOOT0_START := by decide
      simp [hne]
    · exact bao1xBoot0_header_and_pubkeys_exact.2.2.2.2.2.2.2.2.2.1 k
  · intro env st k hPc hLayout hS3 hS4
    obtain ⟨st', hSteps, hJmp, _⟩ :=
      bao1xBoot0_jumpTo_exec env st BOOT1_START (bao1xBoot0Pubkeys k).tag
        (Or.inl rfl) hPc hLayout hS3 hS4
    exact ⟨st', hSteps, hJmp⟩

/-! ## 6. Bonus: Hardware `COMBOHASH` Driver MMIO Verification via `Boot0ProofKit` -/

/-- Exact `COMBOHASH` register addresses (`utra_bao1x::combohash`, base `0x4002_b000`). -/
def COMBOHASH_SFR_CRFUNC : BitVec 32 := HW_COMBOHASH_BASE + 0x00#32
def COMBOHASH_SFR_AR     : BitVec 32 := HW_COMBOHASH_BASE + 0x04#32
def COMBOHASH_SFR_FR     : BitVec 32 := HW_COMBOHASH_BASE + 0x0c#32
def COMBOHASH_SFR_OPT1   : BitVec 32 := HW_COMBOHASH_BASE + 0x10#32
def COMBOHASH_SFR_OPT2   : BitVec 32 := HW_COMBOHASH_BASE + 0x14#32
def COMBOHASH_SFR_OPT3   : BitVec 32 := HW_COMBOHASH_BASE + 0x18#32
def COMBOHASH_SFR_MSG    : BitVec 32 := HW_COMBOHASH_BASE + 0x30#32
def COMBOHASH_SFR_HOUT   : BitVec 32 := HW_COMBOHASH_BASE + 0x34#32

/-- `Opt3SwapEndian`: `seg_msg (bit 4) | seg_hout (bit 5) | seg_result (bit 7) = 0xb0 = 176`. -/
def COMBOHASH_OPT3_HASH_SWAP : BitVec 32 := 0xb0#32

/-- `SFR_OPT2.CR_OPT_IFSTART` (bit 2 = `4`), set on `Sha256::new()` / `Sha512::new()`. -/
def COMBOHASH_OPT2_IFSTART : BitVec 32 := 0x04#32

/-- `SFR_AR` trigger value (`0x5a = 90`). -/
def COMBOHASH_AR_START : BitVec 32 := 0x5a#32

/-- `SFR_FR` clear-all completion flags mask (`0xf = 15`). -/
def COMBOHASH_FR_CLEAR_ALL : BitVec 32 := 0x0f#32

/-- **`init_hash` COMBOHASH `Init` Sequence (`0x6000_3e6c..0x6000_3ea6`, `9` steps):**
Directly verifies on `bao1x-boot0.img` via `symExecSteps_run_empty` that starting at `0x6000_3e6c`
(with ZERO register assumptions!), execution jumps over the 4-bollard trap, emits the exact 4-write
`COMBOHASH` `Init` MMIO sequence required by `Boot0Specs.HashEngineInit`
(`SFR_OPT3 := 0`, `SFR_CRFUNC := 0xff`, `SFR_FR := 0xf`, `SFR_AR := 0x5a`), and enters the
`SFR_FR.MFSM_DONE` polling loop at `0x6000_3ea6` with `a0 = HW_COMBOHASH_BASE`. -/
theorem bao1xBoot0_combohash_init_mmio (env : MmioEnv 32) (st : MmioState 32)
    (hPc : st.mach.pc = pc64 0x6000_3e6c#32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) :
    ∃ st', Boot0Steps env 9 st st' ∧
      pc32 st' = 0x6000_3ea6#32 ∧
      st'.mach.data.regs.get .a0 = HW_COMBOHASH_BASE ∧
      HasOrderedMmio st'.mmioLog
        [ .write COMBOHASH_SFR_OPT3   0#32                   32
        , .write COMBOHASH_SFR_CRFUNC 0xff#32                32
        , .write COMBOHASH_SFR_FR     COMBOHASH_FR_CLEAR_ALL 32
        , .write COMBOHASH_SFR_AR     COMBOHASH_AR_START     32 ] := by
  let expEm : List (MmioEvent 32) :=
    [ .write COMBOHASH_SFR_OPT3   0#32                   32
    , .write COMBOHASH_SFR_CRFUNC 0xff#32                32
    , .write COMBOHASH_SFR_FR     COMBOHASH_FR_CLEAR_ALL 32
    , .write COMBOHASH_SFR_AR     COMBOHASH_AR_START     32 ]
  obtain ⟨_, st', hObs, hSteps, _, ⟨hStPc, hStRegs, _⟩, _, hOrd⟩ :=
    symExecSteps_run_empty env 9 0x6000_3e6c#32 (fun s => (s.pc, s.regs.get .a0, s.emitted))
      (0x6000_3ea6#32, some HW_COMBOHASH_BASE, expEm) hPc hLayout (by decide)
  simp only [Prod.mk.injEq] at hObs; obtain ⟨hEndPc, hA0, hEm⟩ := hObs
  rw [hEm] at hOrd
  exact ⟨st', hSteps, by unfold pc32; rw [hStPc, hEndPc, pc32_pc64], hStRegs .a0 _ hA0, hOrd⟩

/-- **All Three `Sha512::new` / `Sha256::new` `CR_OPT_IFSTART` Sites (`3` steps each):**
Directly verifies via `symExecSteps_run_empty` that:
- `0x6000_af70` (`validate_image` `Sha512::new`),
- `0x6000_b1d4` (`validate_image` FIDO2 `Sha256::new`), and
- `0x6001_2d36` (`ed25519_dalek` `Sha512::new`)
each write `COMBOHASH_SFR_OPT2 := 4#32` (`CR_OPT_IFSTART = 1`) with zero register assumptions! -/
theorem bao1xBoot0_combohash_ifstart_mmio (env : MmioEnv 32)
    (site : Fin 3) (st : MmioState 32)
    (hPc : st.mach.pc = pc64 (match site with
      | ⟨0, _⟩ => 0x6000_af70#32
      | ⟨1, _⟩ => 0x6000_b1d4#32
      | ⟨2, _⟩ => 0x6001_2d36#32))
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) :
    ∃ st', Boot0Steps env 3 st st' ∧
      HasMmioEvent st'.mmioLog (.write COMBOHASH_SFR_OPT2 COMBOHASH_OPT2_IFSTART 32) := by
  let expEv : MmioEvent 32 := .write COMBOHASH_SFR_OPT2 COMBOHASH_OPT2_IFSTART 32
  have hRun : ∀ (pc : BitVec 32), st.mach.pc = pc64 pc →
      (symExecSteps 3 { pc := pc, regs := SymRegs.empty }).map SymBlockState.emitted =
        some [expEv] →
      ∃ st', Boot0Steps env 3 st st' ∧ HasMmioEvent st'.mmioLog expEv := by
    intro pc hP hChk
    obtain ⟨_, st', hEm, hSteps, _, _, _, hOrd⟩ :=
      symExecSteps_run_empty env 3 pc SymBlockState.emitted [expEv] hP hLayout hChk
    rw [hEm] at hOrd; exact ⟨st', hSteps, hOrd⟩
  rcases site with ⟨idx, hlt⟩
  have hCases : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
  rcases hCases with rfl | rfl | rfl
  · exact hRun 0x6000_af70#32 hPc (by decide)
  · exact hRun 0x6000_b1d4#32 hPc (by decide)
  · exact hRun 0x6001_2d36#32 hPc (by decide)

/-- **Hardware `Sha256` 1-Block Compression Trigger (`0x6001_3ce8..0x6001_3d08`, `10` steps):**
Directly verifies on `bao1x-boot0.img` via `symExecSteps_run` that given `s0 = HW_COMBOHASH_BASE`,
the `Sha256` driver emits the exact 7-write M0 MMIO trigger sequence (`SEGID_MSG = 0`,
`SEGID_HOUT = 0`, `OPT1 = 0`, `CRFUNC = 0` (`Sha256`), `OPT3 = 0xb0`, `FR = 0xf`, `AR = 0x5a`)
and enters the `MFSM_DONE` poll loop at `0x6001_3d08`. -/
theorem bao1xBoot0_combohash_sha256_trigger_mmio (env : MmioEnv 32) (st : MmioState 32)
    (hPc : st.mach.pc = pc64 0x6001_3ce8#32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hS0 : st.mach.data.regs.get .s0 = HW_COMBOHASH_BASE) :
    ∃ st', Boot0Steps env 10 st st' ∧
      pc32 st' = 0x6001_3d08#32 ∧
      st'.mach.data.regs.get .s0 = HW_COMBOHASH_BASE ∧
      HasOrderedMmio st'.mmioLog
        [ .write COMBOHASH_SFR_MSG    0#32                     32
        , .write COMBOHASH_SFR_HOUT   0#32                     32
        , .write COMBOHASH_SFR_OPT1   0#32                     32
        , .write COMBOHASH_SFR_CRFUNC 0#32                     32
        , .write COMBOHASH_SFR_OPT3   COMBOHASH_OPT3_HASH_SWAP 32
        , .write COMBOHASH_SFR_FR     COMBOHASH_FR_CLEAR_ALL   32
        , .write COMBOHASH_SFR_AR     COMBOHASH_AR_START       32 ] := by
  let expEm : List (MmioEvent 32) :=
    [ .write COMBOHASH_SFR_MSG    0#32                     32
    , .write COMBOHASH_SFR_HOUT   0#32                     32
    , .write COMBOHASH_SFR_OPT1   0#32                     32
    , .write COMBOHASH_SFR_CRFUNC 0#32                     32
    , .write COMBOHASH_SFR_OPT3   COMBOHASH_OPT3_HASH_SWAP 32
    , .write COMBOHASH_SFR_FR     COMBOHASH_FR_CLEAR_ALL   32
    , .write COMBOHASH_SFR_AR     COMBOHASH_AR_START       32 ]
  let sym0 : SymBlockState :=
    { pc := 0x6001_3ce8#32, regs := SymRegs.empty.set .s0 (some HW_COMBOHASH_BASE) }
  obtain ⟨_, st', _, hObs, hSteps, _, ⟨hStPc, hStRegs, _⟩, _, hOrd⟩ :=
    symExecSteps_run env 10 sym0 (fun s => (s.pc, s.regs.get .s0, s.emitted))
      (0x6001_3d08#32, some HW_COMBOHASH_BASE, expEm) hLayout (fun _ h => by cases h)
      ⟨hPc, symRegs_set_agrees_val (SymRegs.empty_agrees _) .s0 HW_COMBOHASH_BASE hS0,
       fun _ h => by cases h⟩ trivial (by decide)
  simp only [Prod.mk.injEq] at hObs; obtain ⟨hEndPc, hEndS0, hEm⟩ := hObs
  rw [hEm] at hOrd
  exact ⟨st', hSteps, by unfold pc32; rw [hStPc, hEndPc, pc32_pc64], hStRegs .s0 _ hEndS0, hOrd⟩

/-- **Hardware `Sha512` Driver Constant Setup (`0x6001_3d40..0x6001_3d54`, `6` steps):**
Directly verifies via `symExecSteps_run_empty` that the `Sha512` multi-block driver prologue
loads the exact hardware parameters: `s3 = HW_SEG_LKEY_MEM + 0x400` (`0x4002_0400` DMA message
buffer), `s5 = 1` (`HashFunction::Sha512`), `s6 = 0xb0` (`Opt3SwapEndian`), `s7 = 0xf`
(`SFR_FR` clear), and `s8 = 0x5a` (`SFR_AR` start). -/
theorem bao1xBoot0_combohash_sha512_setup (env : MmioEnv 32) (st : MmioState 32)
    (hPc : st.mach.pc = pc64 0x6001_3d40#32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) :
    ∃ st', Boot0Steps env 6 st st' ∧
      pc32 st' = 0x6001_3d54#32 ∧
      st'.mach.data.regs.get .s3 = HW_SEG_LKEY_MEM + 0x400#32 ∧
      st'.mach.data.regs.get .s5 = 1#32 ∧
      st'.mach.data.regs.get .s6 = COMBOHASH_OPT3_HASH_SWAP ∧
      st'.mach.data.regs.get .s7 = COMBOHASH_FR_CLEAR_ALL ∧
      st'.mach.data.regs.get .s8 = COMBOHASH_AR_START := by
  obtain ⟨_, st', hObs, hSteps, _, ⟨hStPc, hStRegs, _⟩, _, _⟩ :=
    symExecSteps_run_empty env 6 0x6001_3d40#32
      (fun s => [some s.pc, s.regs.get .s3, s.regs.get .s5, s.regs.get .s6,
        s.regs.get .s7, s.regs.get .s8])
      [some 0x6001_3d54#32, some (HW_SEG_LKEY_MEM + 0x400#32), some 1#32,
       some COMBOHASH_OPT3_HASH_SWAP, some COMBOHASH_FR_CLEAR_ALL, some COMBOHASH_AR_START]
      hPc hLayout (by decide)
  simp only [List.cons.injEq, Option.some.injEq, and_true] at hObs
  obtain ⟨hEndPc, hS3, hS5, hS6, hS7, hS8⟩ := hObs
  exact ⟨st', hSteps, by unfold pc32; rw [hStPc, hEndPc, pc32_pc64],
    hStRegs .s3 _ hS3, hStRegs .s5 _ hS5, hStRegs .s6 _ hS6,
    hStRegs .s7 _ hS7, hStRegs .s8 _ hS8⟩

/-- Symbolic initial state for `Sha512` multi-block hardware trigger at `0x6001_3d70` with
chunk block count `k.val + 1 ∈ {1, 2, 3, 4}`. -/
def symSha512TriggerInit (k : Fin 4) : SymBlockState where
  pc := 0x6001_3d70#32
  regs :=
    (((((SymRegs.empty.set .s1 (some HW_COMBOHASH_BASE)).set .s5 (some 1#32)).set
        .s6 (some COMBOHASH_OPT3_HASH_SWAP)).set
        .s7 (some COMBOHASH_FR_CLEAR_ALL)).set
        .s8 (some COMBOHASH_AR_START)).set
        .s9 (some (BitVec.ofNat 32 (k.val + 1)))

/-- **Hardware `Sha512` 1..4-Block Compression Trigger (`0x6001_3d70..0x6001_3d8e`, `8` steps):**
Directly verifies on `bao1x-boot0.img` via `symExecSteps_run` that for EVERY hardware DMA chunk
size `nBlocks = k.val + 1 ∈ {1, 2, 3, 4}` (128..512 bytes), the `Sha512` driver emits the exact
7-write M0 MMIO trigger sequence (`SEGID_MSG = 0`, `SEGID_HOUT = 0`, `OPT1 = nBlocks - 1`,
`CRFUNC = 1` (`Sha512`), `OPT3 = 0xb0`, `FR = 0xf`, `AR = 0x5a`) and enters the `MFSM_DONE` poll
loop at `0x6001_3d8e`. -/
theorem bao1xBoot0_combohash_sha512_trigger_mmio (env : MmioEnv 32) (st : MmioState 32)
    (k : Fin 4)
    (hPc : st.mach.pc = pc64 0x6001_3d70#32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hS1 : st.mach.data.regs.get .s1 = HW_COMBOHASH_BASE)
    (hS5 : st.mach.data.regs.get .s5 = 1#32)
    (hS6 : st.mach.data.regs.get .s6 = COMBOHASH_OPT3_HASH_SWAP)
    (hS7 : st.mach.data.regs.get .s7 = COMBOHASH_FR_CLEAR_ALL)
    (hS8 : st.mach.data.regs.get .s8 = COMBOHASH_AR_START)
    (hS9 : st.mach.data.regs.get .s9 = BitVec.ofNat 32 (k.val + 1)) :
    ∃ st', Boot0Steps env 8 st st' ∧
      pc32 st' = 0x6001_3d8e#32 ∧
      st'.mach.data.regs.get .s1 = HW_COMBOHASH_BASE ∧
      HasOrderedMmio st'.mmioLog
        [ .write COMBOHASH_SFR_MSG    0#32                     32
        , .write COMBOHASH_SFR_HOUT   0#32                     32
        , .write COMBOHASH_SFR_OPT1   (BitVec.ofNat 32 k.val)  32
        , .write COMBOHASH_SFR_CRFUNC 1#32                     32
        , .write COMBOHASH_SFR_OPT3   COMBOHASH_OPT3_HASH_SWAP 32
        , .write COMBOHASH_SFR_FR     COMBOHASH_FR_CLEAR_ALL   32
        , .write COMBOHASH_SFR_AR     COMBOHASH_AR_START       32 ] := by
  let expEm (j : Fin 4) : List (MmioEvent 32) :=
    [ .write COMBOHASH_SFR_MSG    0#32                     32
    , .write COMBOHASH_SFR_HOUT   0#32                     32
    , .write COMBOHASH_SFR_OPT1   (BitVec.ofNat 32 j.val)  32
    , .write COMBOHASH_SFR_CRFUNC 1#32                     32
    , .write COMBOHASH_SFR_OPT3   COMBOHASH_OPT3_HASH_SWAP 32
    , .write COMBOHASH_SFR_FR     COMBOHASH_FR_CLEAR_ALL   32
    , .write COMBOHASH_SFR_AR     COMBOHASH_AR_START       32 ]
  have hCheck : ∀ j : Fin 4,
      (symExecSteps 8 (symSha512TriggerInit j)).map (fun s => (s.pc, s.regs.get .s1, s.emitted)) =
        some (0x6001_3d8e#32, some HW_COMBOHASH_BASE, expEm j) := by decide
  have hAgrees : (symSha512TriggerInit k).regs.agrees st.mach.data.regs :=
    symRegs_set_agrees_val (symRegs_set_agrees_val (symRegs_set_agrees_val
      (symRegs_set_agrees_val (symRegs_set_agrees_val
        (symRegs_set_agrees_val (SymRegs.empty_agrees _) .s1 HW_COMBOHASH_BASE hS1)
        .s5 1#32 hS5) .s6 COMBOHASH_OPT3_HASH_SWAP hS6)
      .s7 COMBOHASH_FR_CLEAR_ALL hS7) .s8 COMBOHASH_AR_START hS8)
      .s9 (BitVec.ofNat 32 (k.val + 1)) hS9
  obtain ⟨_, st', _, hObs, hSteps, _, ⟨hStPc, hStRegs, _⟩, _, hOrd⟩ :=
    symExecSteps_run env 8 (symSha512TriggerInit k) (fun s => (s.pc, s.regs.get .s1, s.emitted))
      (0x6001_3d8e#32, some HW_COMBOHASH_BASE, expEm k) hLayout (fun _ h => by cases h)
      ⟨hPc, hAgrees, fun _ h => by cases h⟩ trivial (hCheck k)
  simp only [Prod.mk.injEq] at hObs; obtain ⟨hEndPc, hEndS1, hEm⟩ := hObs
  rw [hEm] at hOrd
  exact ⟨st', hSteps, by unfold pc32; rw [hStPc, hEndPc, pc32_pc64], hStRegs .s1 _ hEndS1, hOrd⟩

/-- **Post-Poll `CR_OPT_IFSTART` Cleanup for `Sha256` (`0x6001_3d0e`, `4` steps) and `Sha512`
(`0x6001_3d94`, `6` steps):**
After `MFSM_DONE` completes, both hash drivers clear `SFR_OPT2 := 0#32` (`CR_OPT_IFSTART = 0`)
so subsequent compression calls chain from the hardware's intermediate digest state! -/
theorem bao1xBoot0_combohash_post_poll_clear_ifstart (env : MmioEnv 32) :
    (∀ st : MmioState 32,
      st.mach.pc = pc64 0x6001_3d0e#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .s0 = HW_COMBOHASH_BASE →
      ∃ st', Boot0Steps env 4 st st' ∧
        pc32 st' = 0x6001_3d1a#32 ∧
        HasMmioEvent st'.mmioLog (.write COMBOHASH_SFR_OPT2 0#32 32)) ∧
    (∀ st : MmioState 32,
      st.mach.pc = pc64 0x6001_3d94#32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get .s1 = HW_COMBOHASH_BASE →
      ∃ st', Boot0Steps env 6 st st' ∧
        pc32 st' = 0x6001_3da6#32 ∧
        HasMmioEvent st'.mmioLog (.write COMBOHASH_SFR_OPT2 0#32 32)) := by
  let expEv : MmioEvent 32 := .write COMBOHASH_SFR_OPT2 0#32 32
  have hRun : ∀ (n : Nat) (pc0 pc1 : BitVec 32) (r : Reg) (st : MmioState 32),
      st.mach.pc = pc64 pc0 → Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.data.regs.get r = HW_COMBOHASH_BASE →
      (symExecSteps n { pc := pc0, regs := SymRegs.empty.set r (some HW_COMBOHASH_BASE) }).map
        (fun s => (s.pc, s.emitted)) = some (pc1, [expEv]) →
      ∃ st', Boot0Steps env n st st' ∧ pc32 st' = pc1 ∧ HasMmioEvent st'.mmioLog expEv := by
    intro n pc0 pc1 r st hPc hL hR hChk
    obtain ⟨_, st', _, hObs, hSteps, _, ⟨hStPc, _, _⟩, _, hOrd⟩ :=
      symExecSteps_run env n { pc := pc0, regs := SymRegs.empty.set r (some HW_COMBOHASH_BASE) }
        (fun s => (s.pc, s.emitted)) (pc1, [expEv]) hL (fun _ h => by cases h)
        ⟨hPc, symRegs_set_agrees_val (SymRegs.empty_agrees _) r HW_COMBOHASH_BASE hR,
         fun _ h => by cases h⟩ trivial hChk
    simp only [Prod.mk.injEq] at hObs; obtain ⟨hEndPc, hEm⟩ := hObs
    rw [hEm] at hOrd
    exact ⟨st', hSteps, by unfold pc32; rw [hStPc, hEndPc, pc32_pc64], hOrd⟩
  exact ⟨fun st hPc hL hS0 => hRun 4 0x6001_3d0e#32 0x6001_3d1a#32 .s0 st hPc hL hS0 (by decide),
         fun st hPc hL hS1 => hRun 6 0x6001_3d94#32 0x6001_3da6#32 .s1 st hPc hL hS1 (by decide)⟩

/-- **Exact `SFR_FR.MFSM_DONE` Poll Loops (`bao1xBoot0_combohash_poll_loops_exact`):**
All three hardware `COMBOHASH` busy-wait loops in `bao1x-boot0.img` (`init_hash` `0x6000_3ea6`,
`Sha256` `0x6001_3d08`, `Sha512` `0x6001_3d8e`) decode directly via `boot0FetchDecode` to the exact
3-instruction `SFR_FR` bit-0 (`MFSM_DONE`) poll pattern: `LW reg, 12(base); ANDI reg, reg, 1;
BEQ reg, x0, -4`. -/
theorem bao1xBoot0_combohash_poll_loops_exact :
    -- 1. `init_hash` MFSM_DONE poll loop (`0x6000_3ea6..0x6000_3eaa`)
    boot0FetchDecode 0x6000_3ea6#32 = some (2, ⟨.LW .a1 { base := .a0, offset := .int64 12 }⟩) ∧
    boot0FetchDecode 0x6000_3ea8#32 = some (2, ⟨.ANDI .a1 .a1 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_3eaa#32 = some (2, ⟨.BEQ .a1 .x0 (.int64 (-4))⟩) ∧
    -- 2. `Sha256` MFSM_DONE poll loop (`0x6001_3d08..0x6001_3d0c`)
    boot0FetchDecode 0x6001_3d08#32 = some (2, ⟨.LW .a0 { base := .s0, offset := .int64 12 }⟩) ∧
    boot0FetchDecode 0x6001_3d0a#32 = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6001_3d0c#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 (-4))⟩) ∧
    -- 3. `Sha512` MFSM_DONE poll loop (`0x6001_3d8e..0x6001_3d92`)
    boot0FetchDecode 0x6001_3d8e#32 = some (2, ⟨.LW .a0 { base := .s1, offset := .int64 12 }⟩) ∧
    boot0FetchDecode 0x6001_3d90#32 = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6001_3d92#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 (-4))⟩) := by
  decide

/-- **Parametric `SFR_FR.MFSM_DONE` Poll-Loop Execution (`bao1xBoot0_combohash_poll_loops_exec`):**
Instantiates `Boot0ProofKit.boot0_mmio_masked_poll_loop` on all three `COMBOHASH` `MFSM_DONE`
loops (`init_hash` `0x6000_3ea6`, `Sha256` `0x6001_3d08`, `Sha512` `0x6001_3d8e`): for ANY `k`
busy reads with bit `0 = 0` followed by a ready read with bit `0 ≠ 0`, each loop runs `3 * (k + 1)`
steps, preserves `dmem` and all non-scratch registers, records the final `SFR_FR` MMIO read, and
exits directly into the post-poll PC (`0x6000_3eac`, `0x6001_3d0e`, `0x6001_3d94`). -/
theorem bao1xBoot0_combohash_poll_loops_exec (env : MmioEnv 32) (site : Fin 3)
    (k : Nat) (st : MmioState 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 (match site with
      | ⟨0, _⟩ => 0x6000_3ea6#32
      | ⟨1, _⟩ => 0x6001_3d08#32
      | ⟨2, _⟩ => 0x6001_3d8e#32))
    (hBase : st.mach.data.regs.get (match site with
      | ⟨0, _⟩ => .a0 | ⟨1, _⟩ => .s0 | ⟨2, _⟩ => .s1) = HW_COMBOHASH_BASE)
    (hBusy : ∀ i < k, (env.mmioRead (st.tick + 3 * i) COMBOHASH_SFR_FR 32 &&& 1#32) = 0#32)
    (hDone : (env.mmioRead (st.tick + 3 * k) COMBOHASH_SFR_FR 32 &&& 1#32) ≠ 0#32) :
    ∃ st', Boot0Steps env (3 * (k + 1)) st st' ∧
      pc32 st' = (match site with
        | ⟨0, _⟩ => 0x6000_3eac#32
        | ⟨1, _⟩ => 0x6001_3d0e#32
        | ⟨2, _⟩ => 0x6001_3d94#32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      HasMmioEvent st'.mmioLog
        (.read COMBOHASH_SFR_FR (env.mmioRead (st.tick + 3 * k) COMBOHASH_SFR_FR 32) 32) := by
  have hD := bao1xBoot0_combohash_poll_loops_exact
  have hMask : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have hAddr : HW_COMBOHASH_BASE + (12 : Int64).toBitVec.setWidth 32 = COMBOHASH_SFR_FR := by decide
  have hAlA : isAligned .W32 COMBOHASH_SFR_FR = true := by decide
  have hAp : boot0Aperture COMBOHASH_SFR_FR = .m0 ∨ boot0Aperture COMBOHASH_SFR_FR = .m1 :=
    Or.inl (by decide)
  rcases site with ⟨idx, hlt⟩
  have hCases : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
  rcases hCases with rfl | rfl | rfl
  · obtain ⟨st', hS, hP, hM, _, _, hEv⟩ := boot0_mmio_masked_poll_loop .a0 .a1
      (by decide) (by decide) 0x6000_3ea6#32 0x6000_3ea8#32 0x6000_3eaa#32 0x6000_3eac#32
      2 2 2 12 1 (-4) COMBOHASH_SFR_FR hD.1 hD.2.1 hD.2.2.1
      (by decide) (by decide) (by decide) (by decide) (by decide) hAlA hAp
      k st hLayout hPc (by rw [hBase, hAddr]) (by simpa [hMask] using hBusy)
      (by simpa [hMask] using hDone)
    exact ⟨st', hS, by unfold pc32; rw [hP, pc32_pc64], hM, hEv⟩
  · obtain ⟨st', hS, hP, hM, _, _, hEv⟩ := boot0_mmio_masked_poll_loop .s0 .a0
      (by decide) (by decide) 0x6001_3d08#32 0x6001_3d0a#32 0x6001_3d0c#32 0x6001_3d0e#32
      2 2 2 12 1 (-4) COMBOHASH_SFR_FR hD.2.2.2.1 hD.2.2.2.2.1 hD.2.2.2.2.2.1
      (by decide) (by decide) (by decide) (by decide) (by decide) hAlA hAp
      k st hLayout hPc (by rw [hBase, hAddr]) (by simpa [hMask] using hBusy)
      (by simpa [hMask] using hDone)
    exact ⟨st', hS, by unfold pc32; rw [hP, pc32_pc64], hM, hEv⟩
  · obtain ⟨st', hS, hP, hM, _, _, hEv⟩ := boot0_mmio_masked_poll_loop .s1 .a0
      (by decide) (by decide) 0x6001_3d8e#32 0x6001_3d90#32 0x6001_3d92#32 0x6001_3d94#32
      2 2 2 12 1 (-4) COMBOHASH_SFR_FR hD.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2
      (by decide) (by decide) (by decide) (by decide) (by decide) hAlA hAp
      k st hLayout hPc (by rw [hBase, hAddr]) (by simpa [hMask] using hBusy)
      (by simpa [hMask] using hDone)
    exact ⟨st', hS, by unfold pc32; rw [hP, pc32_pc64], hM, hEv⟩

/-! ## 7. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_sha256_constants_match_fips180_4'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_sha256_constants_match_fips180_4

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_sha512_constants_match_fips180_4'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_sha512_constants_match_fips180_4

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_sha512_kat_matches_fips180_4'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_sha512_kat_matches_fips180_4

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_all_13_combohash_tables_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_all_13_combohash_tables_exact

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_jumpTo_exec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_jumpTo_exec

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_boot1_handoff_abi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_boot1_handoff_abi

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_combohash_init_mmio'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_combohash_init_mmio

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_combohash_ifstart_mmio'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_combohash_ifstart_mmio

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_combohash_sha256_trigger_mmio'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_combohash_sha256_trigger_mmio

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_combohash_sha512_setup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_combohash_sha512_setup

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_combohash_sha512_trigger_mmio'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_combohash_sha512_trigger_mmio

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_combohash_post_poll_clear_ifstart'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_combohash_post_poll_clear_ifstart

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_combohash_poll_loops_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_combohash_poll_loops_exact

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_combohash_poll_loops_exec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_combohash_poll_loops_exec

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
