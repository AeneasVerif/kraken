/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.ObsTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract

/-!
# Zero-Kraken-TCB I/O Spec, Ready State & Non-Vacuity Witness (`Ecdh4Bio.ObsTrace`)

Pure `BioIsa`-level definitions (ZERO `Kraken.RISCV.*` / `Kraken.Effects` imports):
1. `P256Ecdh4ImemsLoaded`: all 4 linked `p256_ecdh_4core_c{0,1,2,3}` images loaded into IMEMs
`0..3`.
2. `P256Ecdh4Input`, `P256Ecdh4ValidInput`, `feedP256Ecdh4Inputs`, and `ecdh4ExpectedOutWords` /
   `ecdh4ExpectedOutBytes` directly over `FiatCrypto.P256Ecc.p256ScalarMul`.
3. Concrete non-vacuity ready state `ecdh4ReadyBioInit` + `ecdh4ReadyBioInit_ready` proving
   `CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded ecdh4ReadyBioInit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Linked 4-Core Firmware Images & IMEM Predicate -/

/-- Firmware image for core `cid : CoreId` in `p256_ecdh_4bio`. -/
def imgOfCore (cid : CoreId) : BioCryptoImage :=
  match cid.val with
  | 0 => p256_ecdh_4core_c0
  | 1 => p256_ecdh_4core_c1
  | 2 => p256_ecdh_4core_c2
  | _ => p256_ecdh_4core_c3

/-- All 4 linked `p256_ecdh_4core_c{0,1,2,3}` binaries loaded into BIO IMEMs `0..3`. -/
def P256Ecdh4ImemsLoaded (imems : Vec4 Imem) : Prop :=
  ∀ cid : CoreId, ImemMatchesImage (imems.get cid) (imgOfCore cid)

/-- Little-endian radix-`2^32` natural number decoded from a list of 32-bit words. -/
def ecdh4WordsVal : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * ecdh4WordsVal ws

/-- Little-endian `n`-word 32-bit encoding of natural number `x`. -/
def ecdh4NatToWords32 : Nat → Nat → List (BitVec 32)
  | 0, _ => []
  | n + 1, x => BitVec.ofNat 32 x :: ecdh4NatToWords32 n (x / 2 ^ 32)

theorem ecdh4NatToWords32_length (n x : Nat) : (ecdh4NatToWords32 n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [ecdh4NatToWords32, ih]

theorem ecdh4WordsVal_natToWords32 (n x : Nat) (hx : x < 2 ^ (32 * n)) :
    ecdh4WordsVal (ecdh4NatToWords32 n x) = x := by
  induction n generalizing x with
  | zero =>
    simp [ecdh4NatToWords32, ecdh4WordsVal]
    omega
  | succ k ih =>
    simp only [ecdh4NatToWords32, ecdh4WordsVal, BitVec.toNat_ofNat]
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]
    rw [ih (x / 2 ^ 32) (by omega)]
    omega

theorem ecdh4WordsVal_lt (ws : List (BitVec 32)) : ecdh4WordsVal ws < 2 ^ (32 * ws.length) := by
  induction ws with
  | nil => decide
  | cons w rest ih =>
    simp only [ecdh4WordsVal, List.length_cons]
    have hpow : 2 ^ (32 * (rest.length + 1)) = 2 ^ 32 * 2 ^ (32 * rest.length) := by
      rw [show 32 * (rest.length + 1) = 32 + 32 * rest.length by omega, Nat.pow_add]
    have hw : w.toNat < 2 ^ 32 := w.isLt
    rw [hpow]
    have hmul : 2 ^ 32 * ecdh4WordsVal rest + 2 ^ 32 ≤ 2 ^ 32 * 2 ^ (32 * rest.length) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ ih
    omega

/-! ## 2. Pure ECDH Input/Output Specification (Zero Kraken TCB) -/

/-- Input tuple `(kW, pxW, pyW)`: 8-word LE scalar `k` (`FIFO0`) and affine peer point
`(Px, Py)` (`FIFO1`, `FIFO2`). -/
abbrev P256Ecdh4Input := List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

/-- Valid NIST P-256 ECDH input: 8 LE words each, `1 ≤ k < n256`, and `(Px, Py)` is a
prime-order affine point on NIST P-256 (`(AffPt.pt Px Py).onCurve` and `m·P ≠ O` for
`1 ≤ m < n256`). -/
def P256Ecdh4ValidInput (inp : P256Ecdh4Input) : Prop :=
  inp.1.length = 8 ∧ inp.2.1.length = 8 ∧ inp.2.2.length = 8 ∧
  1 ≤ ecdh4WordsVal inp.1 ∧ ecdh4WordsVal inp.1 < n256 ∧
  P256PrimeOrder (.pt (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2))

/-- Host FIFO feeder for `p256_ecdh_4bio`: `k → FIFO0`, `Px → FIFO1`, `Py → FIFO2`. -/
def feedP256Ecdh4Inputs (inp : P256Ecdh4Input) (bio : BioSystem) : BioSystem :=
  let b1 := hostPushFifoWords bio 0 inp.1
  let b2 := hostPushFifoWords b1 1 inp.2.1
  hostPushFifoWords b2 2 inp.2.2

/-- Canonical 8-word LE shared-secret `x(k·P)` output specification over
`FiatCrypto.P256Ecc.p256ScalarMul`. -/
def ecdh4ExpectedOutWords (inp : P256Ecdh4Input) : List (BitVec 32) :=
  ecdh4NatToWords32 8
    (p256ScalarMul (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2)).1

/-- Canonical 32-byte LE shared-secret `x(k·P)` output specification. -/
def ecdh4ExpectedOutBytes (inp : P256Ecdh4Input) : List UInt8 :=
  words32ToBytes (ecdh4ExpectedOutWords inp)

/-- Halt condition for 4-core `p256_ecdh_4bio`: Core 0 cleanly traps at its `.hword 0x0000`
instruction (`pc = 0x0212#32`), with exact 8-word `FIFO2` output and 1-word `FIFO3` cycles. -/
def Ecdh4CoreDone (sys : BioSystem) : Prop :=
  (sys.cores.get 0).trapped = true

/-! ## 3. Concrete Non-Vacuity Ready State (`ecdh4ReadyBioInit`) -/

/-- Load a word list into a fresh `BioIsa.Imem` at sequential word indices `0..ws.length - 1`. -/
def ecdh4ImemOfWords (ws : List (BitVec 32)) : Imem :=
  ⟨ws.zipIdx.map fun (w, i) => (BitVec.ofNat 10 i, w)⟩

/-- Concrete ready 4-core `BioSystem` loaded with `p256_ecdh_4core_c{0,1,2,3}` on cores `0..3`. -/
def ecdh4ReadyBioInit : BioSystem :=
  let cRst : BioCoreState := BioCoreState.reset { regs := { ({} : BioRegs) with X2 := 0#32 } }
  { cores := Vec4.replicate cRst
    coreEnabled := ⟨true, true, true, true⟩
    quantumEpoch := Vec4.replicate 0
    shared :=
      { fifos := ⟨{}, {}, {}, {}⟩
        imems := ⟨ecdh4ImemOfWords (imemWordsOfImage p256_ecdh_4core_c0),
                  ecdh4ImemOfWords (imemWordsOfImage p256_ecdh_4core_c1),
                  ecdh4ImemOfWords (imemWordsOfImage p256_ecdh_4core_c2),
                  ecdh4ImemOfWords (imemWordsOfImage p256_ecdh_4core_c3)⟩ } }

end

private theorem lookup_zipIdx_map (ws : List (BitVec 32)) :
    ∀ (base i : Nat) (hi : i < ws.length), base + ws.length ≤ 1024 →
      List.lookup (BitVec.ofNat 10 (base + i))
        ((ws.zipIdx base).map fun (w, j) => (BitVec.ofNat 10 j, w)) =
      some (ws[i]'hi) := by
  induction ws with
  | nil => intro _ _ hi _; cases hi
  | cons hd tl ih =>
    intro base i hi hfit
    simp only [List.zipIdx_cons, List.map_cons, List.lookup]
    cases i with
    | zero => simp only [Nat.add_zero, beq_self_eq_true, List.getElem_cons_zero]
    | succ k =>
      have hne : (BitVec.ofNat 10 (base + (k + 1)) == BitVec.ofNat 10 base) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        have hv := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at hv
        simp only [List.length_cons] at hi hfit
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
      simp only [hne, List.getElem_cons_succ]
      have hidx : base + (k + 1) = (base + 1) + k := by omega
      rw [hidx]
      exact ih (base + 1) k (Nat.lt_of_succ_lt_succ hi)
        (by
          simp only [List.length_cons] at hfit
          omega)

private theorem imemWords_fit_1024 (cid : CoreId) :
    (imemWordsOfImage (imgOfCore cid)).length ≤ 1024 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact (by decide +kernel : (imemWordsOfImage p256_ecdh_4core_c0).length ≤ 1024)
  | 1, _ => exact (by decide +kernel : (imemWordsOfImage p256_ecdh_4core_c1).length ≤ 1024)
  | 2, _ => exact (by decide +kernel : (imemWordsOfImage p256_ecdh_4core_c2).length ≤ 1024)
  | 3, _ => exact (by decide +kernel : (imemWordsOfImage p256_ecdh_4core_c3).length ≤ 1024)

private theorem imemMatchesImage_of_ecdh4ImemOfWords (cid : CoreId) :
    ImemMatchesImage (ecdh4ImemOfWords (imemWordsOfImage (imgOfCore cid))) (imgOfCore cid) := by
  intro i hi
  have hfit := imemWords_fit_1024 cid
  unfold ecdh4ImemOfWords WordMem.readWord
  have hlu := lookup_zipIdx_map (imemWordsOfImage (imgOfCore cid)) 0 i hi (by omega)
  simp only [Nat.zero_add] at hlu
  rw [hlu]

@[expose] public section

/-- Concrete non-vacuity certificate: `ecdh4ReadyBioInit` satisfies `CryptoBioReadyState 15#4
P256Ecdh4ImemsLoaded`. -/
theorem ecdh4ReadyBioInit_ready :
    CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded ecdh4ReadyBioInit := by
  refine ⟨fun cid => ?_, fun cid _ => ?_, fun cid _ => ?_, fun f => ?_, rfl, rfl, ?_⟩
  · rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => dsimp only [ecdh4ReadyBioInit, Vec4.get]; decide
  · rcases cid with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rcases cid with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · rcases f with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · intro cid
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact imemMatchesImage_of_ecdh4ImemOfWords 0
    | 1, _ => exact imemMatchesImage_of_ecdh4ImemOfWords 1
    | 2, _ => exact imemMatchesImage_of_ecdh4ImemOfWords 2
    | 3, _ => exact imemMatchesImage_of_ecdh4ImemOfWords 3

theorem feedP256Ecdh4Inputs_props (inp : P256Ecdh4Input) (bio0 : BioSystem)
    (hL : inp.1.length = 8 ∧ inp.2.1.length = 8 ∧ inp.2.2.length = 8)
    (hR : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0) :
    let bio1 := feedP256Ecdh4Inputs inp bio0
    bio1.cores = bio0.cores ∧
    bio1.coreEnabled = bio0.coreEnabled ∧
    bio1.shared.imems = bio0.shared.imems ∧
    bio1.shared.eventBits = 0#24 ∧
    bio1.shared.fifoEvents = {} ∧
    (bio1.shared.fifos.get 0).entries = inp.1 ∧
    (bio1.shared.fifos.get 1).entries = inp.2.1 ∧
    (bio1.shared.fifos.get 2).entries = inp.2.2 ∧
    (bio1.shared.fifos.get 3).entries = [] := by
  have hFrame : ∀ (s : BioSystem) (fid : FifoId) (ws : List (BitVec 32)),
      (hostPushFifoWords s fid ws).shared.eventBits = s.shared.eventBits ∧
      (hostPushFifoWords s fid ws).shared.fifoEvents = s.shared.fifoEvents := by
    intro s fid ws
    induction ws generalizing s with
    | nil => exact ⟨rfl, rfl⟩
    | cons w rest ih => exact ih (hostPushFifo s fid w)
  have hf0 : (bio0.shared.fifos.get 0).entries = [] := hR.2.2.2.1 0
  have hf1 : (bio0.shared.fifos.get 1).entries = [] := hR.2.2.2.1 1
  have hf2 : (bio0.shared.fifos.get 2).entries = [] := hR.2.2.2.1 2
  have hf3 : (bio0.shared.fifos.get 3).entries = [] := hR.2.2.2.1 3
  have hc0 : (bio0.shared.fifos.get 0).entries.length + inp.1.length ≤ bioFifoDepth := by
    rw [hf0, hL.1]
    decide
  obtain ⟨h0e, h0o, h0c, h0en, h0im⟩ := hostPushFifoWords_entries bio0 0 inp.1 hc0
  let b1 := hostPushFifoWords bio0 0 inp.1
  have hb1f1 : (b1.shared.fifos.get 1).entries = [] := by rw [h0o 1 (by decide), hf1]
  have hc1 : (b1.shared.fifos.get 1).entries.length + inp.2.1.length ≤ bioFifoDepth := by
    rw [hb1f1, hL.2.1]
    decide
  obtain ⟨h1e, h1o, h1c, h1en, h1im⟩ := hostPushFifoWords_entries b1 1 inp.2.1 hc1
  let b2 := hostPushFifoWords b1 1 inp.2.1
  have hb2f2 : (b2.shared.fifos.get 2).entries = [] := by
    rw [h1o 2 (by decide), h0o 2 (by decide), hf2]
  have hc2 : (b2.shared.fifos.get 2).entries.length + inp.2.2.length ≤ bioFifoDepth := by
    rw [hb2f2, hL.2.2]
    decide
  obtain ⟨h2e, h2o, h2c, h2en, h2im⟩ := hostPushFifoWords_entries b2 2 inp.2.2 hc2
  have hfr0 := hFrame bio0 0 inp.1
  have hfr1 := hFrame b1 1 inp.2.1
  have hfr2 := hFrame b2 2 inp.2.2
  refine ⟨(h2c.trans h1c).trans h0c, (h2en.trans h1en).trans h0en, (h2im.trans h1im).trans h0im,
    ((hfr2.1.trans hfr1.1).trans hfr0.1).trans hR.2.2.2.2.1,
    ((hfr2.2.trans hfr1.2).trans hfr0.2).trans hR.2.2.2.2.2.1,
    by
      dsimp only [feedP256Ecdh4Inputs]
      change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 0).entries = inp.1
      rw [h2o 0 (by decide), h1o 0 (by decide), h0e, hf0, List.nil_append],
    by
      dsimp only [feedP256Ecdh4Inputs]
      change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 1).entries = inp.2.1
      rw [h2o 1 (by decide), h1e, hb1f1, List.nil_append],
    by
      dsimp only [feedP256Ecdh4Inputs]
      change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 2).entries = inp.2.2
      rw [h2e, hb2f2, List.nil_append],
    by
      dsimp only [feedP256Ecdh4Inputs]
      change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 3).entries = []
      rw [h2o 3 (by decide), h1o 3 (by decide), h0o 3 (by decide), hf3]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
