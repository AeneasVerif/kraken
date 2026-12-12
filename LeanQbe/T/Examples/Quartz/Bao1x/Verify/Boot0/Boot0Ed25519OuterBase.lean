/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519StrausProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMemcpy
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CombohashProof
import LeanQbe.T.Logic.MemLemmas

/-!
# Outer-Wrapper Specs, Trace-Scoped Callee Contracts, & Separation Bridges
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519OuterBase`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` shared public specifications and bridges for `VerifyingKey::verify_prehashed`
(`0x6000_6c72..0x6000_6d02`) and `VerifyingKey::verify_strict` (`0x6001_3816..0x6001_38cc`):
1. `VerifyingKeyRegion` (192-byte `VerifyingKey` layout = 32 B compressed key + 160 B `ExtPoint`).
2. `FirstReturnSteps` & `firstReturnSteps_unique` (deterministic return matching
   `Boot0ValidateSound.NormalReturnSteps`).
3. `VerifyRawRCalcSpec` (exact RFC 8032 / Straus dual-scalar spec matching `StrausProof`).
4. **Non-vacuous trace-scoped `COMBOHASH` contracts (`CombohashReadsMatch`,
   `PrehashedMmioConsistent`, `StrictMmioConsistent`, `Sha512FinalizeContract`,
   `VerifyRawContract`, `OuterWrapperContracts`)** closing Audit R92 `P0-2`, `P1-7`, and `P1-8`:
   - `InternalSignature::try_from` and `Sha512::finalize` are discharged directly with ZERO
     uninstantiated contract fields via `Boot0Ed25519SigTryFromProof` and
     `Boot0Ed25519CombohashProof` (`sha512FinalizeContract_concrete`).
   - `VerifyRawContract` is trace-scoped over the emitted M0 `COMBOHASH` MMIO segment
     (`CombohashReadsMatch`) and treats `msgPtr` as read-only (`MemReadsBytes`), avoiding both
     write-blind `MmioEnv` vacuity and unnecessary `⋆`-separation of read-only messages.
5. Zero-assumption `stepMemcmp32_v2`, `extPack40`, `LayoutPreservingFrame`, `MsgPreservingFrame`,
   and dual suffix/prefix MMIO-segment readback soundness (`prehashedMmioConsistent_split_reads`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

/-! ## 1. Public Specifications & Determinism Helpers -/

/-- Exact 192-byte layout of `ed25519_dalek::VerifyingKey`:
32-byte compressed public key `pkB` at `vkPtr`, followed by the 160-byte `EdwardsPoint`
(`ExtPointRegion`) `(axW, ayW, azW, atW)` at `vkPtr + 32`. -/
@[expose] def VerifyingKeyRegion (vkPtr : BitVec 32) (pkB : Nat → UInt8)
    (axW ayW azW atW : Nat → BitVec 32) : Mem 32 → Prop :=
  (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆ ExtPointRegion (vkPtr + 32#32) axW ayW azW atW

/-- `FirstReturnSteps env n retPc stCall stRet`: `stRet` is the FIRST state along `stCall`'s
deterministic `Boot0Steps` trace with `pc = pc64 retPc`. Directly implied by
`Boot0ValidateSound.NormalReturnSteps`. -/
@[expose] def FirstReturnSteps (env : MmioEnv 32) (n : Nat) (retPc : BitVec 32)
    (stCall stRet : MmioState 32) : Prop :=
  Boot0Steps env n stCall stRet ∧
  stRet.mach.pc = pc64 retPc ∧
  ∀ j < n, ∀ sj, Boot0Steps env j stCall sj → sj.mach.pc ≠ pc64 retPc

theorem firstReturnSteps_unique {env : MmioEnv 32} {n1 n2 : Nat} {retPc : BitVec 32}
    {stCall st1 st2 : MmioState 32}
    (h1 : FirstReturnSteps env n1 retPc stCall st1)
    (h2 : FirstReturnSteps env n2 retPc stCall st2) :
    n1 = n2 ∧ st1 = st2 := by
  by_cases hLt : n1 < n2
  · exact absurd h1.2.1 (h2.2.2 n1 hLt st1 h1.1)
  · by_cases hGt : n2 < n1
    · exact absurd h2.2.1 (h1.2.2 n2 hGt st2 h2.1)
    · have hEq : n1 = n2 := by omega
      subst hEq
      exact ⟨rfl, MmioByteSteps.deterministic h1.1 h2.1⟩

/-- Pure functional RFC 8032 / Straus specification of the 32-byte compressed point `rCalc`
written by `VerifyingKey::verify_raw(outPtr, vkPtr, sigPtr, prehashed, msgPtr, msgLen)`:
there exist valid width-5 NAF representations `hNaf` of the challenge scalar
`h = leBytesToNat (sha512 (domPrefix ++ rBytes ++ pkBytes ++ msg)) % edL` and `sNaf` of
`s = leBytesToNat sBytes`, and start index `i0 < 256` (skipping leading zero digit pairs),
such that `rCalc = edPointEncode (projAsExt (strausLoopSpec hNaf sNaf (-A) B i0 neutral))`. -/
@[expose] def VerifyRawRCalcSpec (prehashed : Bool)
    (pkBytes rBytes sBytes msg : List UInt8) (A : ExtPoint) (rCalc : List UInt8) : Prop :=
  let domPrefix : List UInt8 := if prehashed then ed25519phDom2 1 [] else []
  let h : Nat := leBytesToNat (sha512 (domPrefix ++ rBytes ++ pkBytes ++ msg)) % edL
  let s : Nat := leBytesToNat sBytes
  ∃ (hNaf sNaf : Nat → UInt8) (i0 : Nat),
    i0 < 256 ∧
    (∀ j < 256, naf5ValidDigit (hNaf j)) ∧ nafSum hNaf = (h : Int) ∧
    (∀ j < 256, naf5ValidDigit (sNaf j)) ∧ nafSum sNaf = (s : Int) ∧
    (∀ j, i0 < j → j < 256 → hNaf j = 0 ∧ sNaf j = 0) ∧
    rCalc = edPointEncode
      (projAsExt (strausLoopSpec hNaf sNaf (edPointNeg A) edPointBase i0 edPointNeutral))

/-- Complement memory predicate `F` preserves `Bao1xMmioMemLayout` across arbitrary updates of
the SRAM stack `[spCal, spCal + 4 * totalWords)`. Automatically satisfied whenever `F` holds the
unchanged ROM + non-stack memory of a valid `Bao1xMmioMemLayout` state. -/
@[expose] def LayoutPreservingFrame (spCal : BitVec 32) (totalWords : Nat)
    (F : Mem 32 → Prop) : Prop :=
  ∀ (w : Nat → BitVec 32) (d : Mem 32),
    ((CryptoRegionV2.word spCal totalWords w).asSep ⋆ F) d → Bao1xMmioMemLayout d

/-- Complement memory predicate `F` preserves read-only `MemReadsBytes d msgPtr msg` across
arbitrary updates of the SRAM stack `[spCal, spCal + 4 * totalWords)` — permitting `msgPtr` to
alias read-only `vkPtr`, `sigPtr`, or `.rodata`. -/
@[expose] def MsgPreservingFrame (spCal : BitVec 32) (totalWords : Nat)
    (msgPtr : BitVec 32) (msg : List UInt8) (F : Mem 32 → Prop) : Prop :=
  ∀ (w : Nat → BitVec 32) (d : Mem 32),
    ((CryptoRegionV2.word spCal totalWords w).asSep ⋆ F) d → MemReadsBytes d msgPtr msg

/-- Count of `COMBOHASH_SFR_OPT2 := 4` (`IFSTART` hash-engine reset) 32-bit writes in `pfx`.
Inside a single `verify_prehashed` or `verify_strict` call, the sole `OPT2 := 4` write occurs at
`0x6001_2d3c` inside `verify_raw` (giving count `0` on reject and `1` on accept/compare), whereas
every subsequent visit to `0x6000_b66a` / `0x6000_b5c4` (intra-`validate_image` 4-key loop,
`boot_order` fallback, `self_check 1 → 2`, or `boot1 → paranoid_recheck`) must first execute
`validate_image`'s `OPT2 := 4` write (`0x6000_af70` / `0x6000_b1d4`), strictly separating Visit #1
from Visit #2 (`[R96 P0-1]`). -/
@[expose] def countOpt2Ifstart (pfx : List (MmioEvent 32)) : Nat :=
  pfx.countP fun e => match e with
    | .write a v 32 => a == CombohashDriver.COMBOHASH_SFR_OPT2 && v == 4#32
    | _ => false

/-- Count of 32-bit reads from the 64-byte `COMBOHASH` digest window `[0x4002_0600, 0x4002_0640)`
in `pfx`. A single `verify_prehashed` call emits `0` (reject) or `32` (`16` finalize + `16`
`verify_raw`), while `verify_strict` emits `0` (reject) or `16` (`verify_raw`) (`[R96 P0-1]`). -/
@[expose] def countDigestReads (pfx : List (MmioEvent 32)) : Nat :=
  pfx.countP fun e => match e with
    | .read a _ 32 => 0x4002_0600 ≤ a.toNat && a.toNat < 0x4002_0640
    | _ => false

theorem countOpt2Ifstart_append (p1 p2 : List (MmioEvent 32)) :
    countOpt2Ifstart (p1 ++ p2) = countOpt2Ifstart p1 + countOpt2Ifstart p2 :=
  List.countP_append

theorem countDigestReads_append (p1 p2 : List (MmioEvent 32)) :
    countDigestReads (p1 ++ p2) = countDigestReads p1 + countDigestReads p2 :=
  List.countP_append

theorem countOpt2Ifstart_eq_zero_of_not_mem {p : List (MmioEvent 32)}
    (h : MmioEvent.write CombohashDriver.COMBOHASH_SFR_OPT2 4#32 32 ∉ p) :
    countOpt2Ifstart p = 0 := by
  unfold countOpt2Ifstart; rw [List.countP_eq_zero]
  intro e he; cases e with
  | read _ _ _ => simp
  | write a v w =>
    match w with
    | 32 =>
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      intro ha hv; subst ha; subst hv; exact h he
    | w =>
      by_cases hw : w = 32
      · subst hw; simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro ha hv; subst ha; subst hv; exact h he
      · cases w with
        | zero => simp
        | succ n =>
          have hne : n + 1 ≠ 32 := hw
          match n, hne with
          | 31, hne => exact absurd rfl hne
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
          | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
          | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
          | 30, _ | _ + 32, _ => simp

theorem countDigestReads_eq_zero_of_sfr {p : List (MmioEvent 32)}
    (h : ∀ a v w, MmioEvent.read a v w ∈ p → a = CombohashDriver.COMBOHASH_SFR_FR) :
    countDigestReads p = 0 := by
  unfold countDigestReads; rw [List.countP_eq_zero]
  intro e he; cases e with
  | write _ _ _ => simp
  | read a v w =>
    have ha := h a v w he
    have hFr : CombohashDriver.COMBOHASH_SFR_FR.toNat = 0x4002_b00c := by decide
    subst ha
    by_cases hw : w = 32
    · subst hw; simp [hFr]
    · cases w with
      | zero => simp
      | succ n =>
        match n, hw with
        | 31, hne => exact absurd rfl hne
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
        | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
        | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
        | 30, _ | _ + 32, _ => simp

theorem countOpt2Ifstart_finR {rHi rLo : Nat → BitVec 32} :
    countOpt2Ifstart ((((List.range 8).map fun w =>
      [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
       MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rLo w)
         32]).flatten).reverse) = 0 := by
  apply countOpt2Ifstart_eq_zero_of_not_mem; intro hm
  rw [List.mem_reverse, List.mem_flatten] at hm
  rcases hm with ⟨l, hl, hal⟩; rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hal
  rcases hal with h1 | h2
  · cases h1
  · cases h2

theorem countOpt2Ifstart_vRd {rWords : Nat → BitVec 32} :
    countOpt2Ifstart (((List.range 16).map fun j =>
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
        (rWords j) 32).reverse) = 0 := by
  apply countOpt2Ifstart_eq_zero_of_not_mem; intro hm
  rw [List.mem_reverse, List.mem_map] at hm
  rcases hm with ⟨_, _, hEq⟩; cases hEq

theorem countDigestReads_finR {rHi rLo : Nat → BitVec 32} :
    countDigestReads ((((List.range 8).map fun w =>
      [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
       MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rLo w)
         32]).flatten).reverse) = 16 := by
  unfold countDigestReads
  rw [List.countP_reverse]
  have hB : (HW_SEG_LKEY_MEM + 0x600#32).toNat = 0x4002_0600 := by decide
  have hAux : ∀ n ≤ 8,
      ((((List.range n).map fun w =>
        [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
         MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rLo w)
           32]).flatten).countP fun e => match e with
        | .read a _ 32 => 0x4002_0600 ≤ a.toNat && a.toNat < 0x4002_0640
        | _ => false) = 2 * n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.countP_append, ih (by omega)]
      have h1 : 0x4002_0600 ≤ (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * k + 4)).toNat ∧
          (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * k + 4)).toNat < 0x4002_0640 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hB]; omega
      have h2 : 0x4002_0600 ≤ (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * k)).toNat ∧
          (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * k)).toNat < 0x4002_0640 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hB]; omega
      simp only [List.countP_cons, List.countP_nil, h1.1, h1.2, h2.1, h2.2, decide_true,
        Bool.and_self, ↓reduceIte]; omega
  exact hAux 8 (Nat.le_refl 8)

theorem countDigestReads_vRd {rWords : Nat → BitVec 32} :
    countDigestReads (((List.range 16).map fun j =>
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
        (rWords j) 32).reverse) = 16 := by
  unfold countDigestReads
  rw [List.countP_reverse]
  have hB : (HW_SEG_LKEY_MEM + 0x600#32).toNat = 0x4002_0600 := by decide
  have hAux : ∀ n ≤ 16,
      (((List.range n).map fun j =>
        MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) (rWords j) 32).countP
        fun e => match e with
        | .read a _ 32 => 0x4002_0600 ≤ a.toNat && a.toNat < 0x4002_0640
        | _ => false) = n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton, List.countP_append, ih (by omega)]
      have h1 : 0x4002_0600 ≤ (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * k)).toNat ∧
          (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * k)).toNat < 0x4002_0640 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hB]; omega
      simp only [List.countP_cons, List.countP_nil, h1.1, h1.2, decide_true, Bool.and_self,
        ↓reduceIte]
  exact hAux 16 (Nat.le_refl 16)

/-- **Multi-Call Event-Count Separation (`[R96 P0-1]` & `[R96 P2-2]`):**
Whenever any later visit to `0x6000_b66a` or `0x6000_b5c4` passes through `validate_image`'s
mandatory `OPT2 := 4` hash reset (`0x6000_af70` / `0x6000_b1d4`), the resulting log delta
`pfx2 = pfxAfter ++ [.write COMBOHASH_SFR_OPT2 4#32 32] ++ pfx1` NEVER matches the single-call
`verify_prehashed` (`pfx = [] ∨ (1, 32)`) or `verify_strict` (`pfx = [] ∨ (1, 16)`) count
predicate across ALL 4 multi-call scenarios (paranoid recheck, `self_check 1 → 2`, `boot_order`
fallback, and the intra-`validate_image` 4-key loop):
- If Visit #1 or Visit #2 entered `verify_raw` (`countOpt2Ifstart ≥ 1`), then
  `2 ≤ countOpt2Ifstart pfx2`, strictly excluding `countOpt2Ifstart = 1`;
- If both visits rejected before `verify_raw` (`countOpt2Ifstart = 0`, `countDigestReads pfx1 = 0`,
  and `countDigestReads pfxAfter ∈ {0, 8}`), then `countDigestReads pfx2 ∈ {0, 8}`, strictly
  excluding `32` and `16`. -/
theorem multiCall_countOpt2_separation (pfxAfter pfx1 : List (MmioEvent 32)) :
    let pfx2 := pfxAfter ++ [MmioEvent.write CombohashDriver.COMBOHASH_SFR_OPT2 4#32 32] ++ pfx1
    pfx2 ≠ [] ∧
    countOpt2Ifstart pfx2 = countOpt2Ifstart pfxAfter + 1 + countOpt2Ifstart pfx1 ∧
    countDigestReads pfx2 = countDigestReads pfxAfter + countDigestReads pfx1 ∧
    ((1 ≤ countOpt2Ifstart pfx1 ∨ 1 ≤ countOpt2Ifstart pfxAfter) →
      2 ≤ countOpt2Ifstart pfx2 ∧
      ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 32)) ∧
      ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 16))) ∧
    ((countDigestReads pfx1 = 0 ∧
      (countDigestReads pfxAfter = 0 ∨ countDigestReads pfxAfter = 8)) →
      ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 32)) ∧
      ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 16))) := by
  intro pfx2
  have hNe : pfx2 ≠ [] := fun h => by
    have hL := congrArg List.length h
    simp only [pfx2, List.length_append, List.length_singleton, List.length_nil] at hL; omega
  have hOpt : countOpt2Ifstart pfx2 = countOpt2Ifstart pfxAfter + 1 + countOpt2Ifstart pfx1 := by
    dsimp only [pfx2]
    rw [countOpt2Ifstart_append, countOpt2Ifstart_append]
    have h1 : countOpt2Ifstart [MmioEvent.write CombohashDriver.COMBOHASH_SFR_OPT2 4#32 32] = 1 :=
      by unfold countOpt2Ifstart; simp
    rw [h1]
  have hDig : countDigestReads pfx2 = countDigestReads pfxAfter + countDigestReads pfx1 := by
    dsimp only [pfx2]
    rw [countDigestReads_append, countDigestReads_append]
    have h0 : countDigestReads [MmioEvent.write CombohashDriver.COMBOHASH_SFR_OPT2 4#32 32] = 0 :=
      rfl
    rw [h0, Nat.add_zero]
  refine ⟨hNe, hOpt, hDig, fun hGe => ?_, fun hRej => ?_⟩
  · refine ⟨by omega, ?_, ?_⟩
    · rintro (hE | ⟨h1, _⟩); exact hNe hE; omega
    · rintro (hE | ⟨h1, _⟩); exact hNe hE; omega
  · refine ⟨?_, ?_⟩
    · rintro (hE | ⟨_, h32⟩); exact hNe hE; omega
    · rintro (hE | ⟨_, h16⟩); exact hNe hE; omega

/-- M0 `COMBOHASH` digest-window read consistency over a single MMIO segment `pfx`: every 32-bit
read of `HW_SEG_LKEY_MEM + 0x600 + 4 * j` (`j < 16`) in `pfx` returns
`bytesU32LEAt (sha512 digestMsg) (4 * j)`. -/
@[expose] def CombohashReadsMatch (pfx : List (MmioEvent 32)) (digestMsg : List UInt8) : Prop :=
  ∀ j < 16, ∀ v : BitVec 32,
    MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) v 32 ∈ pfx →
    v = CombohashDriver.bytesU32LEAt (sha512 digestMsg) (4 * j)

/-- Two-stage trace-scoped M0 `COMBOHASH` read consistency for `VerifyingKey::verify_prehashed`
(`stCall → stObs`), directly implied by `Boot0ValidateSound.CombohashPrehashedConsistent`. -/
@[expose] def PrehashedMmioConsistent (stCall stObs : MmioState 32)
    (payload hMsg : List UInt8) : Prop :=
  ∃ pfxPre pfxChal : List (MmioEvent 32),
    stObs.mmioLog = pfxChal ++ pfxPre ++ stCall.mmioLog ∧
    MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32)
      (CombohashDriver.bytesU32LEAt (sha512 payload) 56) 32 ∈ pfxPre ∧
    CombohashReadsMatch pfxPre payload ∧
    MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32)
      (CombohashDriver.bytesU32LEAt (sha512 hMsg) 0) 32 ∈ pfxChal ∧
    MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32)
      (CombohashDriver.bytesU32LEAt (sha512 hMsg) 56) 32 ∈ pfxChal ∧
    CombohashReadsMatch pfxChal hMsg

/-- Single-stage trace-scoped M0 `COMBOHASH` read consistency for `VerifyingKey::verify_strict`
(`stCall → stObs`), directly implied by `Boot0ValidateSound.CombohashStrictConsistent`. -/
@[expose] def StrictMmioConsistent (stCall stObs : MmioState 32) (hMsg : List UInt8) : Prop :=
  ∃ pfxChal : List (MmioEvent 32),
    stObs.mmioLog = pfxChal ++ stCall.mmioLog ∧
    CombohashReadsMatch pfxChal hMsg

theorem edIsSmallOrder_mod_congr {P Q : ExtPoint}
    (hX : P.X % p25519 = Q.X % p25519) (hY : P.Y % p25519 = Q.Y % p25519)
    (hZ : P.Z % p25519 = Q.Z % p25519) : edIsSmallOrder P ↔ edIsSmallOrder Q := by
  unfold edIsSmallOrder edPointMul8
  rw [edPointDouble_mod_congr P Q hX hY hZ]

theorem fe2625Bnd26_of_tight {w : Nat → BitVec 32}
    (h : Fe2625TightBound (fun i : Fin 10 => w i.val)) : Fe2625Bnd (2 ^ 26) w := by
  intro i hi
  have hT := h ⟨i, hi⟩
  dsimp only [Fe2625TightBound] at hT
  split at hT <;> omega

/-! ## 2. Trace-Scoped Non-Vacuous Callee Contracts (`Sha512::finalize`, `verify_raw`) -/

/-- Trace-scoped non-vacuous contract for `Sha512::finalize` (`0x6000_6d02`), concretely inhabited
for EVERY `env` satisfying `CombohashDoneLiveness env` via `sha512FinalizeContract_concrete`. -/
structure Sha512FinalizeContract (env : MmioEnv 32) where
  stackWords  : Nat
  hStackPos   : 0 < stackWords
  hasherValid : (Nat → BitVec 32) → List UInt8 → Prop
  run : ∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase hasherPtr outPtr ra : BitVec 32)
      (stackW hasherW outW : Nat → BitVec 32) (payload : List UInt8),
    Bao1xMmioMemLayout st.mach.data.dmem →
    hasherValid hasherW payload →
    st.mach.pc = pc64 0x6000_6d02#32 →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) →
    st.mach.data.regs.get .a0 = outPtr → st.mach.data.regs.get .a1 = hasherPtr →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    spBase.toNat % 4 = 0 → InSramSpan spBase (4 * stackWords) →
    hasherPtr.toNat % 4 = 0 → InSramSpan hasherPtr 168 →
    outPtr.toNat % 4 = 0 → InSramSpan outPtr 64 →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase stackWords stackW).asSep ⋆
      (CryptoRegionV2.word hasherPtr 42 hasherW).asSep ⋆
      (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (pfx : List (MmioEvent 32))
      (stackW' hasherW' : Nat → BitVec 32) (dBytes : List UInt8),
      Boot0Steps env k st st' ∧ st'.mmioLog = pfx ++ st.mmioLog ∧
      dBytes.length = 64 ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase stackWords stackW').asSep ⋆
        (CryptoRegionV2.word hasherPtr 42 hasherW').asSep ⋆
        (CryptoRegionV2.byte outPtr 64 (fun i => dBytes.getD i 0)).asSep ⋆ frame) ∧
      (CombohashReadsMatch pfx payload → dBytes = sha512 payload)

/-- Zero-assumption concrete instantiation of `Sha512FinalizeContract env` for EVERY `env`
satisfying `CombohashDoneLiveness env`, directly from `bao1xBoot0_sha512_finalize_framed`! -/
noncomputable def sha512FinalizeContract_concrete (env : MmioEnv 32)
    (hLive : CombohashDriver.CombohashDoneLiveness env) : Sha512FinalizeContract env where
  stackWords := 76
  hStackPos := by decide
  hasherValid hasherW payload :=
    ∀ j < 42, hasherW j =
      CombohashDriver.bytesU32LEAt (CombohashDriver.sha512HasherStateBytes payload) (4 * j)
  run := fun st frame spBase hasherPtr outPtr ra stackW hasherW outW payload
      hLay hHW hPc hSp hA0 hA1 hRa hRaAl hSpAl hSpSram hHAl hHSram hOAl hOSram hMem => by
    have hHLen : (CombohashDriver.sha512HasherStateBytes payload).length = 168 := by
      unfold CombohashDriver.sha512HasherStateBytes
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, List.length_replicate, List.length_drop]; omega
    have hHAt : (CryptoRegionV2.word hasherPtr 42 hasherW).asSep =
        Eq ((CombohashDriver.sha512HasherStateBytes payload).At hasherPtr) := by
      rw [wordRegionV2_congr hasherPtr 42 hasherW _ (fun j hj => hHW j hj)]
      exact wordRegionV2_bytesU32LEAt hasherPtr 42 _ hHLen
    rw [hHAt] at hMem
    obtain ⟨k, st', pfxR, pfxPad, sw', hw', _, _, dBytes, hB, hL, hDL, hSep', _, _, _, _, hDig,
      hPc', hSp', hCal, hLay'⟩ :=
      bao1xBoot0_sha512_finalize_framed env st frame spBase hasherPtr outPtr ra stackW outW payload
        hLay hLive hPc hSp hA0 hA1 hRa hRaAl hSpAl hSpSram hHAl hHSram hOAl hOSram hMem
    exact ⟨k, st', pfxR ++ pfxPad, sw', hw', dBytes, hB, hL, hDL, hPc', hSp', hCal, hLay', hSep',
      fun hMatch => (hDig hMatch).1⟩

/-- Trace-scoped, non-vacuous contract for `VerifyingKey::verify_raw` (`0x6001_2cfe`, composing
top-half SHA-512/Scalar/NAF prep with `bao1xBoot0_verify_raw_straus_compress_zeroAssump`):
1. Treats `msgPtr` as read-only (`MemReadsBytes st.mach.data.dmem msgPtr msg`), requiring NO
   `⋆`-separation of `msgPtr` from read-only `vkPtr`, `sigPtr`, or `.rodata`.
2. Emits `pfxRd ++ pfxWr` where `pfxRd` is the ascending `+0, +4, ..., +60` digest readout
   (`0x6001_30e8`) and `pfxWr` only polls `COMBOHASH_SFR_FR`.
3. Establishes `VerifyRawRCalcSpec` conditionally on `CombohashReadsMatch (pfxRd ++ pfxWr) hMsg`,
   eliminating write-blind `MmioEnv` vacuity (`[R92 P0-2]`). -/
structure VerifyRawContract (env : MmioEnv 32) where
  stackWords : Nat
  hStackPos  : 0 < stackWords
  run : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut vkPtr sigPtr msgPtr ra : BitVec 32) (prehashed : Bool)
      (stackW outInit axW ayW azW atW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
      (msg : List UInt8) (A : ExtPoint),
    Bao1xMmioMemLayout st.mach.data.dmem →
    MemReadsBytes st.mach.data.dmem msgPtr msg →
    st.mach.pc = pc64 PC_VERIFY_RAW →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) →
    st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = vkPtr →
    st.mach.data.regs.get .a2 = sigPtr →
    st.mach.data.regs.get .a3 = (if prehashed then 1#32 else 0#32) →
    st.mach.data.regs.get .a4 = msgPtr →
    st.mach.data.regs.get .a5 = BitVec.ofNat 32 msg.length →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    spBase.toNat % 4 = 0 → InSramSpan spBase (4 * stackWords) →
    pOut.toNat % 4 = 0 → InSramSpan pOut 32 →
    vkPtr.toNat % 4 = 0 → vkPtr.toNat + 192 < 2 ^ 32 →
    (vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat) →
    sigPtr.toNat % 4 = 0 → InSramSpan sigPtr 64 →
    msg.length < 2 ^ 32 → msgPtr.toNat + msg.length < 2 ^ 32 →
    (msg.length = 0 ∨ spBase.toNat + 4 * stackWords ≤ msgPtr.toNat ∨
      msgPtr.toNat + msg.length ≤ spBase.toNat) →
    (128 ≤ msg.length - (if prehashed then 30 else 64) →
      (msgPtr + BitVec.ofNat 32 (if prehashed then 30 else 64)).toNat % 4 = 0) →
    Fe2625Bnd (2 ^ 26) axW → Fe2625Bnd (2 ^ 26) ayW →
    Fe2625Bnd (2 ^ 26) azW → Fe2625Bnd (2 ^ 26) atW →
    feVal axW % p25519 = A.X % p25519 → feVal ayW % p25519 = A.Y % p25519 →
    feVal azW % p25519 = A.Z % p25519 → feVal atW % p25519 = A.T % p25519 →
    let pkL : List UInt8 := (List.range 32).map pkB
    let rL : List UInt8 := (List.range 32).map sigB
    let sL : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    let domPrefix : List UInt8 := if prehashed then ed25519phDom2 1 [] else []
    let hMsg : List UInt8 := domPrefix ++ rL ++ pkL ++ msg
    leBytesToNat sL < edL →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase stackWords stackW).asSep ⋆
      (CryptoRegionV2.word pOut 8 outInit).asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (pfxRd pfxWr : List (MmioEvent 32))
      (rWords stackW' : Nat → BitVec 32) (rCalcB : Nat → UInt8),
      Boot0Steps env k st st' ∧ st'.mmioLog = (pfxRd ++ pfxWr) ++ st.mmioLog ∧
      pfxRd = ((List.range 16).map fun j =>
        MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
          (rWords j) 32).reverse ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxWr → a = CombohashDriver.COMBOHASH_SFR_FR) ∧
      countOpt2Ifstart pfxWr = 1 ∧
      st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase stackWords stackW').asSep ⋆
        (CryptoRegionV2.byte pOut 32 rCalcB).asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame) ∧
      (CombohashReadsMatch (pfxRd ++ pfxWr) hMsg →
        VerifyRawRCalcSpec prehashed pkL rL sL msg A ((List.range 32).map rCalcB))

/-- Minimal remaining contract bundle for `VerifyingKey::verify_prehashed` and
`VerifyingKey::verify_strict`: `InternalSignature::try_from`, `Sha512::finalize`, `memcpy`
(aligned & unaligned 64 B), `memcmp` (32 B), `decompress`, and `is_small_order` are ALL discharged
directly with ZERO uninstantiated contract fields! Only `COMBOHASH` liveness (`hLive`) and
`verifyRaw` remain. -/
structure OuterWrapperContracts (env : MmioEnv 32) where
  hLive     : CombohashDriver.CombohashDoneLiveness env
  verifyRaw : VerifyRawContract env

/-! ### Dual Suffix/Prefix MMIO-Segment Consistency Split (`PrehashedMmioConsistent`) -/

private def isDigAddr (off : BitVec 32) (e : MmioEvent 32) : Bool :=
  match e with
  | .read addr _ w => (w == 32) && (addr == HW_SEG_LKEY_MEM + 0x600#32 + off)
  | _ => false

private theorem countP_pos_of_mem_ow {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hp : p x = true) : 1 ≤ l.countP p := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hIn
    · simp [hp]
    · have := ih hIn; simp only [List.countP_cons]; split <;> omega

private theorem countP_zero_of_forall_ow {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = false) : l.countP p = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_cancel_right_ow {α : Type} {a b c : List α} (h : a ++ c = b ++ c) : a = b := by
  have hr := congrArg List.reverse h
  rw [List.reverse_append, List.reverse_append] at hr
  exact List.reverse_inj.mp (List.append_cancel_left hr)

private theorem list_suffix_of_append_eq_ow {α : Type} {a b c d : List α}
    (hEq : a ++ b = c ++ d) (hLen : b.length ≤ d.length) :
    ∃ p, d = p ++ b := by
  have hL := congrArg List.length hEq; simp only [List.length_append] at hL
  have hDrop : (a ++ b).drop (a.length + b.length - d.length) =
      (c ++ d).drop (c.length + d.length - d.length) := by rw [hEq, hL]
  rw [show c.length + d.length - d.length = c.length by omega, List.drop_left,
      List.drop_append, show a.length + b.length - d.length - a.length = 0 by omega,
      List.drop_zero] at hDrop
  exact ⟨a.drop (a.length + b.length - d.length), hDrop.symm⟩

private theorem list_prefix_of_append_eq_ow {α : Type} {a b c d : List α}
    (hEq : a ++ b = c ++ d) (hLen : a.length ≤ c.length) :
    ∃ s, c = a ++ s := by
  have hTake : (a ++ b).take c.length = (c ++ d).take c.length := by rw [hEq]
  rw [List.take_left, List.take_append] at hTake
  rw [List.take_of_length_le hLen] at hTake
  exact ⟨b.take (c.length - a.length), hTake.symm⟩

/-- **Dual Suffix/Prefix Zero-Assumption MMIO Split:**
Given `stRet.mmioLog = (pfxVRd ++ pfxVWr) ++ (pfxFinR ++ pfxFinPad) ++ stCall.mmioLog` and
`PrehashedMmioConsistent stCall stRet payload hMsg`, proves BOTH:
1. `CombohashReadsMatch (pfxFinR ++ pfxFinPad) payload` (via suffix containment in `pfxPre`), and
2. `CombohashReadsMatch (pfxVRd ++ pfxVWr) hMsg` (`pfxVRd` prefix containment in `pfxChal`). -/
theorem prehashedMmioConsistent_split_reads {stCall stRet : MmioState 32}
    {pfxFinR pfxFinPad pfxVRd pfxVWr : List (MmioEvent 32)}
    {rHi rLo rWords : Nat → BitVec 32} {payload hMsg : List UInt8}
    (hLog : stRet.mmioLog = (pfxVRd ++ pfxVWr) ++ (pfxFinR ++ pfxFinPad) ++ stCall.mmioLog)
    (hFinR : pfxFinR = (((List.range 8).map fun w =>
      [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
       MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rLo w)
         32]).flatten).reverse)
    (hFinPad : ∀ a v w, MmioEvent.read a v w ∈ pfxFinPad → a = CombohashDriver.COMBOHASH_SFR_FR)
    (hVRd : pfxVRd = ((List.range 16).map fun j =>
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
        (rWords j) 32).reverse)
    (hVWr : ∀ a v w, MmioEvent.read a v w ∈ pfxVWr → a = CombohashDriver.COMBOHASH_SFR_FR)
    (hCh : PrehashedMmioConsistent stCall stRet payload hMsg) :
    CombohashReadsMatch (pfxFinR ++ pfxFinPad) payload ∧
    CombohashReadsMatch (pfxVRd ++ pfxVWr) hMsg := by
  rcases hCh with ⟨pfxPre, pfxChal, hChLog, h56Pre, hMatchPre, h0Chal, _, hMatchChal⟩
  have hAppEq : (pfxVRd ++ pfxVWr) ++ (pfxFinR ++ pfxFinPad) = pfxChal ++ pfxPre :=
    list_cancel_right_ow (hLog.symm.trans hChLog)
  -- Part 1: `pfxFinR ++ pfxFinPad` is a suffix of `pfxPre`
  have hFinSplit : ∃ tailR, pfxFinR =
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32) (rLo 7) 32 :: tailR ∧
      (∀ e ∈ tailR, isDigAddr 56#32 e = false) := by
    have hExp : (((List.range 8).map fun w =>
        [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
         MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rLo w)
           32]).flatten).reverse =
        [ MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32) (rLo 7) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 60#32) (rHi 7) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 48#32) (rLo 6) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 52#32) (rHi 6) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 40#32) (rLo 5) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 44#32) (rHi 5) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 32#32) (rLo 4) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 36#32) (rHi 4) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 24#32) (rLo 3) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 28#32) (rHi 3) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 16#32) (rLo 2) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 20#32) (rHi 2) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 8#32) (rLo 1) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 12#32) (rHi 1) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32) (rLo 0) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 4#32) (rHi 0) 32 ] := rfl
    rw [hFinR, hExp]; refine ⟨_, rfl, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [isDigAddr]; decide)
  obtain ⟨tailR, hFinRCons, hTailRNo⟩ := hFinSplit
  have hPadNo : ∀ e ∈ pfxFinPad, isDigAddr 56#32 e = false := fun e he => by
    cases e with
    | write _ _ _ => rfl
    | read addr v w =>
      have hFr := hFinPad addr v w he; subst hFr
      simp only [isDigAddr, show (CombohashDriver.COMBOHASH_SFR_FR ==
        HW_SEG_LKEY_MEM + 0x600#32 + 56#32) = false by decide, Bool.and_false]
  have hTailFinNo : ∀ e ∈ tailR ++ pfxFinPad, isDigAddr 56#32 e = false := fun e he =>
    (List.mem_append.mp he).elim (hTailRNo e) (hPadNo e)
  have hCntPre : 1 ≤ pfxPre.countP (isDigAddr 56#32) :=
    countP_pos_of_mem_ow h56Pre (by simp only [isDigAddr]; decide)
  have hFinLenLe : (pfxFinR ++ pfxFinPad).length ≤ pfxPre.length := by
    by_cases hOk : (pfxFinR ++ pfxFinPad).length ≤ pfxPre.length
    · exact hOk
    · exfalso
      obtain ⟨p, hP⟩ := list_suffix_of_append_eq_ow hAppEq.symm (by omega)
      have hEqTail : p.tail ++ pfxPre = tailR ++ pfxFinPad := by
        rw [hFinRCons, List.cons_append] at hP
        cases p with
        | nil =>
          have hL := congrArg List.length hP
          simp only [List.nil_append, List.length_cons] at hL
          have : (pfxFinR ++ pfxFinPad).length = (tailR ++ pfxFinPad).length + 1 := by
            rw [hFinRCons, List.cons_append, List.length_cons]
          omega
        | cons _ _ => simp only [List.cons_append, List.cons.injEq] at hP; exact hP.2.symm
      have hC := congrArg (List.countP (isDigAddr 56#32)) hEqTail
      rw [List.countP_append, countP_zero_of_forall_ow hTailFinNo] at hC; omega
  obtain ⟨pPre, hPreSuf⟩ := list_suffix_of_append_eq_ow hAppEq hFinLenLe
  -- Part 2: `pfxVRd` is a prefix of `pfxChal`
  have hVRdSplit : ∃ initR, pfxVRd = initR ++
      [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32) (rWords 0) 32] ∧
      (∀ e ∈ initR, isDigAddr 0#32 e = false) := by
    have hExp : ((List.range 16).map fun j =>
        MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
          (rWords j) 32).reverse =
        [ MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 60#32) (rWords 15) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32) (rWords 14) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 52#32) (rWords 13) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 48#32) (rWords 12) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 44#32) (rWords 11) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 40#32) (rWords 10) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 36#32) (rWords 9) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 32#32) (rWords 8) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 28#32) (rWords 7) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 24#32) (rWords 6) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 20#32) (rWords 5) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 16#32) (rWords 4) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 12#32) (rWords 3) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 8#32) (rWords 2) 32,
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 4#32) (rWords 1) 32 ] ++
        [ MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32) (rWords 0) 32 ] := rfl
    rw [hVRd, hExp]; refine ⟨_, rfl, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [isDigAddr]; decide)
  obtain ⟨initR, hVRdApp, hInitNo⟩ := hVRdSplit
  have hAppEq2 : pfxVRd ++ (pfxVWr ++ (pfxFinR ++ pfxFinPad)) = pfxChal ++ pfxPre := by
    simpa [List.append_assoc] using hAppEq
  have hVRdLenLe : pfxVRd.length ≤ pfxChal.length := by
    by_cases hOk : pfxVRd.length ≤ pfxChal.length
    · exact hOk
    · exfalso
      have hCntChal0 : 1 ≤ pfxChal.countP (isDigAddr 0#32) :=
        countP_pos_of_mem_ow h0Chal (by simp only [isDigAddr]; decide)
      obtain ⟨s, hS⟩ := list_prefix_of_append_eq_ow hAppEq2.symm (by omega)
      have hLenInit : pfxChal.length ≤ initR.length := by
        have hL : pfxVRd.length = initR.length + 1 := by rw [hVRdApp, List.length_append]; rfl
        omega
      have hTake : initR.take pfxChal.length = pfxChal := by
        have h1 : (initR ++
            [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32) (rWords 0) 32]).take
            pfxChal.length = (pfxChal ++ s).take pfxChal.length := by rw [← hVRdApp, hS]
        rw [List.take_left, List.take_append_of_le_length hLenInit] at h1
        exact h1
      have hSub : ∀ e ∈ pfxChal, isDigAddr 0#32 e = false := fun e he =>
        hInitNo e (List.mem_of_mem_take (hTake ▸ he))
      have hCnt0 := countP_zero_of_forall_ow hSub
      omega
  obtain ⟨sChal, hChalPfx⟩ := list_prefix_of_append_eq_ow hAppEq2 hVRdLenLe
  refine ⟨fun j hj v hv => hMatchPre j hj v (by rw [hPreSuf]; exact List.mem_append_right pPre hv),
    fun j hj v hv => ?_⟩
  rcases List.mem_append.mp hv with hInRd | hInWr
  · exact hMatchChal j hj v (by rw [hChalPfx]; exact List.mem_append_left sChal hInRd)
  · have hEqFr := hVWr _ _ _ hInWr
    have hN := congrArg BitVec.toNat hEqFr
    have hB1 : (HW_SEG_LKEY_MEM + 0x600#32).toNat = 0x4002_0600 := by decide
    have hB2 : CombohashDriver.COMBOHASH_SFR_FR.toNat = 0x4002_b00c := by decide
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hB1, hB2] at hN; omega

/-! ## 3. Separation, Address, & `memcmp` Bridges -/

theorem bv32_add_ofNat_toNat_ow {a : BitVec 32} {i : Nat} (hNW : a.toNat + i < 2 ^ 32) :
    (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),
      Nat.mod_eq_of_lt hNW]

private theorem word_toBytes_len_ow (base : BitVec 32) (n : Nat) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word base n w).toBytes.length = 4 * n := by
  have h1 : ∀ l : List Nat,
      (l.flatMap (fun i => Int.toBytes 4 (w i).toInt)).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ tl ih => simp [List.flatMap_cons, Int.toBytes_length, ih]; omega
  simpa [CryptoRegionV2.toBytes] using h1 (List.range n)

private theorem sep_replace_word_ow {base : BitVec 32} {n : Nat} {w0 w1 : Nat → BitVec 32}
    {F : Mem 32 → Prop} {d0 : Mem 32} (hLen : 4 * n ≤ 2 ^ 32)
    (h0 : ((CryptoRegionV2.word base n w0).asSep ⋆ F) d0) :
    ∃ d1 : Mem 32, ((CryptoRegionV2.word base n w1).asSep ⋆ F) d1 := by
  rw [LeanQbe.T.sep_iff] at h0
  rcases h0 with ⟨m0, mF, _, hInter0, hm0, hF⟩
  let bs0 := (CryptoRegionV2.word base n w0).toBytes
  let bs1 := (CryptoRegionV2.word base n w1).toBytes
  have hL0 : bs0.length = 4 * n := word_toBytes_len_ow base n w0
  have hL1 : bs1.length = 4 * n := word_toBytes_len_ow base n w1
  have hm0' : m0 = bs0.At base := hm0.symm
  refine ⟨(bs1.At base).union mF, ?_⟩
  rw [LeanQbe.T.sep_iff]
  refine ⟨bs1.At base, mF, rfl, ?_, rfl, hF⟩
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
  have hS1 : (bs1.At base)[k]?.isSome = true := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hk.1
  rw [get?_At bs1 base k (by omega)] at hS1
  have hLt : (k - base).toNat < 4 * n := by
    by_cases h : (k - base).toNat < 4 * n
    · exact h
    · rw [List.getElem?_eq_none (by omega)] at hS1; cases hS1
  have hMem0 : k ∈ m0 := by
    rw [hm0', Std.ExtHashMap.mem_iff_isSome_getElem?, get?_At bs0 base k (by omega),
        List.getElem?_eq_getElem (by omega)]; rfl
  have hIn := Std.ExtHashMap.mem_inter_iff.mpr ⟨hMem0, hk.2⟩
  rw [← Std.ExtHashMap.inter_eq, hInter0] at hIn
  exact (Std.ExtHashMap.not_mem_empty (a := k)) hIn

/-- Any read-only `MsgPreservingFrame spCal totalWords msgPtr msg F` that is inhabited on some
state `d0` automatically proves `[msgPtr, msgPtr + msg.length)` is disjoint from
`[spCal, spCal + 4 * totalWords)` (otherwise overwriting the stack words with `0` vs `0xffffffff`
would change the byte read at the overlap address!). -/
theorem msgPreservingFrame_disjoint_span {spCal msgPtr : BitVec 32} {totalWords : Nat}
    {msg : List UInt8} {F : Mem 32 → Prop} {w0 : Nat → BitVec 32} {d0 : Mem 32}
    (hMsgF : MsgPreservingFrame spCal totalWords msgPtr msg F)
    (hSpan : InSramSpan spCal (4 * totalWords)) (hPos : 0 < totalWords)
    (hMsgNW : msgPtr.toNat + msg.length < 2 ^ 32)
    (hInhab : ((CryptoRegionV2.word spCal totalWords w0).asSep ⋆ F) d0) :
    msg.length = 0 ∨ spCal.toNat + 4 * totalWords ≤ msgPtr.toNat ∨
      msgPtr.toNat + msg.length ≤ spCal.toNat := by
  by_cases hM0 : msg.length = 0
  · exact Or.inl hM0
  · by_cases hDisj1 : spCal.toNat + 4 * totalWords ≤ msgPtr.toNat
    · exact Or.inr (Or.inl hDisj1)
    · by_cases hDisj2 : msgPtr.toNat + msg.length ≤ spCal.toNat
      · exact Or.inr (Or.inr hDisj2)
      · exfalso
        have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
        have hSpNW : spCal.toNat + 4 * totalWords < 2 ^ 32 := by have := hSpan.2; omega
        let i : Nat := if spCal.toNat ≤ msgPtr.toNat then 0 else spCal.toNat - msgPtr.toNat
        have hi : i < msg.length := by dsimp only [i]; split <;> omega
        let off : Nat := msgPtr.toNat + i - spCal.toNat
        have hOff : off < 4 * totalWords := by dsimp only [off, i]; split <;> omega
        have hAddr : msgPtr + BitVec.ofNat 32 i = spCal + BitVec.ofNat 32 off := by
          apply BitVec.eq_of_toNat_eq
          rw [bv32_add_ofNat_toNat_ow (by omega), bv32_add_ofNat_toNat_ow (by omega)]
          dsimp only [off, i]; split <;> omega
        obtain ⟨dZ, hDZ⟩ := sep_replace_word_ow (w1 := fun _ => 0#32) (by omega) hInhab
        obtain ⟨dO, hDO⟩ := sep_replace_word_ow (w1 := fun _ => 0xffff_ffff#32) (by omega) hInhab
        have hLoadVal : ∀ (v : BitVec 32) (b : UInt8) (d : Mem 32),
            (∀ idx < 4 * totalWords, wordBytes (fun _ => v) idx = b) →
            ((CryptoRegionV2.word spCal totalWords (fun _ => v)).asSep ⋆ F) d →
            Mem.loadInt d (spCal + BitVec.ofNat 32 off) 1 = some (b.toNat : Int) := by
          intro v b d hWB hD
          rw [wordRegionV2_eq_byteRegionV2,
              byteRegionV2_congr spCal (4 * totalWords) _ (fun _ => b) hWB] at hD
          have hSp1 := byteRegionV2_split_at spCal off (4 * totalWords - off) (fun _ => b)
            (by omega)
          rw [show off + (4 * totalWords - off) = 4 * totalWords by omega] at hSp1
          have hSp2 := byteRegionV2_split_at (spCal + BitVec.ofNat 32 off) 1
            (4 * totalWords - off - 1) (fun _ => b) (by omega)
          rw [show 1 + (4 * totalWords - off - 1) = 4 * totalWords - off by omega] at hSp2
          rw [hSp1, hSp2] at hD
          have hOne : (CryptoRegionV2.byte (spCal + BitVec.ofNat 32 off) 1 (fun _ => b)).asSep =
              Eq ([b].At (spCal + BitVec.ofNat 32 off)) := rfl
          rw [hOne] at hD
          have hL := Mem.loadInt_sep [b] (spCal + BitVec.ofNat 32 off) 1
            ((CryptoRegionV2.byte spCal off (fun _ => b)).asSep ⋆
             (CryptoRegionV2.byte (spCal + BitVec.ofNat 32 off + BitVec.ofNat 32 1)
               (4 * totalWords - off - 1) (fun _ => b)).asSep ⋆ F)
            d (sep_ac (by ac_rfl) hD) rfl (by decide)
          simpa [Int.ofBytes] using hL
        have hZ : Mem.loadInt dZ (spCal + BitVec.ofNat 32 off) 1 = some 0 :=
          hLoadVal 0#32 0 dZ (fun idx _ => by
            dsimp only [wordBytes]; rw [int_toBytes4_eq_u32]
            have hc : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
            rcases hc with h | h | h | h <;> simp [h]) hDZ
        have hO : Mem.loadInt dO (spCal + BitVec.ofNat 32 off) 1 = some 255 :=
          hLoadVal 0xffff_ffff#32 255 dO (fun idx _ => by
            dsimp only [wordBytes]; rw [int_toBytes4_eq_u32]
            have hc : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
            rcases hc with h | h | h | h <;> simp [h]) hDO
        have hMZ := hMsgF (fun _ => 0#32) dZ hDZ i hi
        have hMO := hMsgF (fun _ => 0xffff_ffff#32) dO hDO i hi
        rw [hAddr, hZ] at hMZ; rw [hAddr, hO] at hMO
        have hEq := Option.some.inj (hMZ.trans hMO.symm); omega

/-- Pack four 10-word field-element limb arrays into one 40-word array matching `ExtPointRegion`. -/
@[expose] def extPack40 (xW yW zW tW : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  if i < 10 then xW i else if i < 20 then yW (i - 10)
  else if i < 30 then zW (i - 20) else tW (i - 30)

theorem extPointRegion_eq_pack40 (base : BitVec 32) (xW yW zW tW : Nat → BitVec 32) :
    ExtPointRegion base xW yW zW tW =
      (CryptoRegionV2.word base 40 (extPack40 xW yW zW tW)).asSep := by
  unfold ExtPointRegion
  rw [wordRegionV2_split_at base 10 30 _ (by decide),
      wordRegionV2_split_at (base + BitVec.ofNat 32 (4 * 10)) 10 20 _ (by decide),
      wordRegionV2_split_at
        ((base + BitVec.ofNat 32 (4 * 10)) + BitVec.ofNat 32 (4 * 10)) 10 10 _ (by decide)]
  have h1 : base + BitVec.ofNat 32 (4 * 10) = base + 40#32 := rfl
  have h2 : (base + 40#32) + BitVec.ofNat 32 (4 * 10) = base + 80#32 := by
    rw [BitVec.add_assoc]; rfl
  have h3 : (base + 80#32) + BitVec.ofNat 32 (4 * 10) = base + 120#32 := by
    rw [BitVec.add_assoc]; rfl
  rw [h1, h2, h3,
      wordRegionV2_congr base 10 (extPack40 xW yW zW tW) xW
        (fun i hi => by simp [extPack40, hi]),
      wordRegionV2_congr (base + 40#32) 10 (fun i => extPack40 xW yW zW tW (10 + i)) yW
        (fun i hi => by
          dsimp only [extPack40]
          simp [show ¬(10 + i < 10) by omega, show 10 + i < 20 by omega]),
      wordRegionV2_congr (base + 80#32) 10 (fun i => extPack40 xW yW zW tW (10 + (10 + i))) zW
        (fun i hi => by
          dsimp only [extPack40]
          simp [show ¬(10 + (10 + i) < 10) by omega, show ¬(10 + (10 + i) < 20) by omega,
                show 10 + (10 + i) < 30 by omega]; congr 1; omega),
      wordRegionV2_congr (base + 120#32) 10
        (fun i => extPack40 xW yW zW tW (10 + (10 + (10 + i)))) tW
        (fun i hi => by
          dsimp only [extPack40]
          simp [show ¬(10 + (10 + (10 + i)) < 10) by omega,
                show ¬(10 + (10 + (10 + i)) < 20) by omega,
                show ¬(10 + (10 + (10 + i)) < 30) by omega]; congr 1; omega)]
  ac_rfl

theorem list_range_map_eq_iff {α : Type} {n : Nat} {f g : Nat → α} :
    (List.range n).map f = (List.range n).map g ↔ ∀ i < n, f i = g i := by
  constructor
  · intro h i hi
    have hL := congrArg (fun l => l[i]?) h
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at hL
    exact hL
  · intro h; apply List.map_congr_left; intro i hi; exact h i (List.mem_range.mp hi)

theorem bv32_zero_ult_false_iff (x : BitVec 32) :
    ((0#32 : BitVec 32).ult x = false) ↔ x = 0#32 := by
  rw [BitVec.ult, show (0#32 : BitVec 32).toNat = 0 from rfl]
  constructor
  · intro h
    cases Nat.eq_zero_or_pos x.toNat with
    | inl h0 => exact BitVec.eq_of_toNat_eq h0
    | inr hPos => rw [decide_eq_true hPos] at h; cases h
  · intro h; subst h; rfl

theorem bv32_sltu_zero_cases (x : BitVec 32) :
    (if (0#32 : BitVec 32).ult x then 1#32 else 0#32) = 0#32 ∨
    (if (0#32 : BitVec 32).ult x then 1#32 else 0#32) = 1#32 := by
  cases (0#32 : BitVec 32).ult x <;> simp

theorem bv32_sltu_zero_eq_zero_iff (x : BitVec 32) :
    ((if (0#32 : BitVec 32).ult x then 1#32 else 0#32) = 0#32) ↔ x = 0#32 := by
  cases h : (0#32 : BitVec 32).ult x with
  | false => simp [(bv32_zero_ult_false_iff x).mp h]
  | true =>
    simp only [↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide, false_iff]
    intro hx; subst hx; exact Bool.noConfusion h

/-- Zero-assumption V2 wrapper for `Boot0Ed25519CodeProof.bao1xBoot0_memcmp_correct` (`n = 32`). -/
theorem stepMemcmp32_v2 (env : MmioEnv 32) (st : MmioState 32) (frame : Mem 32 → Prop)
    (p1 p2 ra : BitVec 32) (b1 b2 : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_MEMCMP)
    (hA0 : st.mach.data.regs.get .a0 = p1) (hA1 : st.mach.data.regs.get .a1 = p2)
    (hA2 : st.mach.data.regs.get .a2 = 32#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hP1W : p1.toNat + 32 ≤ 2 ^ 32) (hP2W : p2.toNat + 32 ≤ 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.byte p1 32 b1).asSep ⋆ (CryptoRegionV2.byte p2 32 b2).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.byte p1 32 b1).asSep ⋆ (CryptoRegionV2.byte p2 32 b2).asSep ⋆ frame) ∧
      (st'.mach.data.regs.get .a0 = 0#32 ↔ ∀ i < 32, b1 i = b2 i) := by
  let d0 : CryptoRegion := .byte p1 0 (fun _ => 0)
  have hD0Sep : d0.asSep ⋆ (CryptoRegion.byte p1 32 b1).asSep =
      (CryptoRegionV2.byte p1 32 b1).asSep := by
    have hSep := Mem.At_append_sep ([] : List UInt8) ((List.range 32).map b1) p1 (by simp)
    simp only [List.nil_append, List.length_nil, BitVec.add_zero] at hSep
    exact hSep.symm
  have hM1 : (CryptoMem.mk d0 (.byte p1 32 b1) (.byte p2 32 b2)).Matches frame
      st.mach.data.dmem := by
    refine ⟨by dsimp only [d0, CryptoRegion.Valid]; omega, hP1W, hP2W, ?_⟩
    change st.mach.data.dmem =⋆
      d0.asSep ⋆ (CryptoRegion.byte p1 32 b1).asSep ⋆ (CryptoRegion.byte p2 32 b2).asSep ⋆ frame
    rw [hD0Sep]; exact hMem
  obtain ⟨k, st', hB, hL, hPc', hSp', hM', hIff⟩ :=
    bao1xBoot0_memcmp_correct env st frame d0 p1 p2 32 b1 b2 ra (by decide)
      hPc hA0 hA1 hA2 hRa hRaAl hM1
  refine ⟨k, st', hB, hL, hPc', hSp', ?_, hIff⟩
  have hm := hM'.2.2.2
  change st'.mach.data.dmem =⋆
    d0.asSep ⋆ (CryptoRegion.byte p1 32 b1).asSep ⋆ (CryptoRegion.byte p2 32 b2).asSep ⋆ frame at hm
  rw [hD0Sep] at hm; exact hm

theorem inSramSpan_sub {p : BitVec 32} {n off len : Nat} (h : InSramSpan p n)
    (hFit : off + len ≤ n) : InSramSpan (p + BitVec.ofNat 32 off) len := by
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hTo : (p + BitVec.ofNat 32 off).toNat = p.toNat + off :=
    bv32_add_ofNat_toNat_ow (by have := h.2; omega)
  exact ⟨by have := h.1; omega, by have := h.2; omega⟩

theorem word_valid_of_sram {p : BitVec 32} {n : Nat} {w : Nat → BitVec 32}
    (hAl : p.toNat % 4 = 0) (hSram : InSramSpan p (4 * n)) :
    (CryptoRegionV2.word p n w).Valid := by
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  exact ⟨hAl, by have := hSram.2; omega⟩

theorem add_mod4_of_mod4 {p : BitVec 32} {off : Nat} (hAl : p.toNat % 4 = 0)
    (hOff4 : off % 4 = 0) (hNW : p.toNat + off < 2 ^ 32) :
    (p + BitVec.ofNat 32 off).toNat % 4 = 0 := by
  rw [bv32_add_ofNat_toNat_ow hNW]; omega

theorem sram_top_lt_pow32_ow : SRAM_TOP.toNat < 2 ^ 32 := by decide

theorem wordRegionV2_glue2 (base : BitVec 32) (n1 n2 : Nat) (w1 w2 : Nat → BitVec 32)
    (hWrap : 4 * (n1 + n2) ≤ 2 ^ 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word base n1 w1).asSep ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
      (CryptoRegionV2.word base (n1 + n2) w).asSep := by
  let w : Nat → BitVec 32 := fun i => if i < n1 then w1 i else w2 (i - n1)
  refine ⟨w, ?_⟩
  rw [wordRegionV2_split_at base n1 n2 w hWrap,
      wordRegionV2_congr base n1 w1 w (fun i hi => by simp [w, hi]),
      wordRegionV2_congr (base + BitVec.ofNat 32 (4 * n1)) n2 w2 (fun i => w (n1 + i))
        (fun i _ => by simp [w, show ¬(n1 + i < n1) by omega])]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
