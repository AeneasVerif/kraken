/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha384.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.FastInterp.Kit
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas

/-!
# Arch-Free Verification & Portable Native Certificates (`Sha384.Cert`)

Zero `Amd64` / `Arm64` imports, `<= std3`, `0` sorry, `0` warnings:
1. Fuel-free base-0 `FastInterp.Spec6At` & `Verified6.ofSpec` (`sha384Fi_spec6At`,
   `sha384Fi_verified6`) dispatching SHA-384 (`mode=0`), HMAC-SHA384 (`mode=1`), HKDF-Extract
   (`mode=2`), and HKDF-Expand (`mode=3`).
2. Portable `sha384Unit : QbeUnit`, `sha384Exports`, C-ABI descriptors, byte-buffer `QbeCallSpec`s,
   `NativeProc`s (`sha384HashProc`, `hmacSha384Proc`, `hkdfExtractSha384Proc`,
   `hkdfExpandSha384Proc`), and arch-parametric `Realization` theorems (`#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha384

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.FastInterp LeanQbe.T.Examples.FastInterp LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.Sha512 LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha384.Spec

/-! ## 1. Base-0 Fuel-Free `FastInterp.Spec6At` & `Verified6` Bundle (`sha384_fi_exec`) -/

/-- Canonical base-0 `FastInterp` precondition for `sha384_fi_exec` (`mode ∈ {0, 1, 2, 3}`). -/
@[expose] public def sha384FiPre (bs1 bs2 : List UInt8) (n : Nat) : Prop :=
  ∃ (hdr : FiHdr) (in1 : List UInt8), bs1 = hdr.encode ++ in1 ∧
    fiModeValid384 hdr.p0.toBitVec hdr.p1.toBitVec (BitVec.ofNat 64 bs1.length)
      (BitVec.ofNat 64 bs2.length) (BitVec.ofNat 64 n) = true ∧
    (hdr.p0.toBitVec = 0#64 ∨ hdr.p0.toBitVec = 1#64 ∨ hdr.p0.toBitVec = 2#64 ∨
      hdr.p0.toBitVec = 3#64)

/-- Canonical base-0 `FastInterp` postcondition certifying `rc = 1#64` and exact output written at
`po`. -/
@[expose] public def sha384FiPost
    (bs1 bs2 : List UInt8) (_n : Nat) (rc : BitVec 64) (m' : Mem 64) : Prop :=
  rc = 1#64 ∧ ∃ R, (bytes (FastInterp.po bs1.length bs2.length) (fiModeOut384
    (fiDecodeU64LE bs1 0).toBitVec (fiDecodeU64LE bs1 8).toBitVec (bs1.drop 16) bs2) ⋆ R) m'

/-- Verified `Spec6At` contract for `sha384_fi_exec` in `sha384Mod`. -/
public theorem sha384Fi_spec6At :
    Spec6At sha384Env sha384Mod sha384FiExecFn sha384FiPre sha384FiPost := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n ⟨hdr, in1, hbs1, hval, hmode⟩ hfit => ?_⟩
  subst hbs1
  have hHdr := FiHdr.encode_length hdr
  have h16 : 16 ≤ (BitVec.ofNat 64 (hdr.encode ++ in1).length).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [hHdr]
  have hlen1 : (BitVec.ofNat 64 (hdr.encode ++ in1).length).toNat = 16 + in1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [hHdr]
  have hlen2 : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := layout_sep (hdr.encode ++ in1) bs2 n (by omega)
  have hSplit : sha384Mod.fns = sha384Mod.fns.take 20 ++ sha384FiExecFn :: [] := rfl
  refine (sha384Mod_ok.ofModule.fnsOk _ sha384FiExecFn _ hSplit).2.2 _ _ _ _
    ⟨by decide, sha384Env_has_fiExec _ _ _ _ ?_⟩
  dsimp only [sha384FiExecSpec, canonArgs, FastInterp.p1, FastInterp.p2, FastInterp.po]
  rw [dite_eq_left_of_eq_true (eq_true h16)]
  refine ⟨hdr, in1, bs2, emp, by omega, hlen2.symm, by rw [sep_emp, hnNat]; exact hm, ?_⟩
  rw [hval, ite_eq_left (rfl : true = true)]; intro m' hm'
  have hdec0 : (fiDecodeU64LE (hdr.encode ++ in1) 0).toBitVec = hdr.p0.toBitVec := by
    have hd := FiHdr.decode?_encode hdr in1
    rw [FiHdr.decode?, ite_eq_right (by simp [hHdr, fiHdrSize])] at hd
    exact congrArg UInt64.toBitVec (congrArg FiHdr.p0 (Option.some.inj hd))
  have hdec1 : (fiDecodeU64LE (hdr.encode ++ in1) 8).toBitVec = hdr.p1.toBitVec := by
    have hd := FiHdr.decode?_encode hdr in1
    rw [FiHdr.decode?, ite_eq_right (by simp [hHdr, fiHdrSize])] at hd
    exact congrArg UInt64.toBitVec (congrArg FiHdr.p1 (Option.some.inj hd))
  have hpay : (hdr.encode ++ in1).drop 16 = in1 := FiHdr.payload_encode hdr in1
  have h3le : hdr.p0.toBitVec == 3#64 → hdr.p1.toNat ≤ hkdfMaxOkmBytes384 := by
    intro h3
    have h3eq : hdr.p0.toBitVec = 3#64 := eq_of_beq h3
    have hv := hval
    rw [h3eq] at hv
    simp only [fiModeValid384, show (3#64 == 0#64) = false by decide,
      show (3#64 == 1#64) = false by decide, show (3#64 == 2#64) = false by decide,
      beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_or,
      Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2.1.1.1
  have houtLen := fiModeOut384_length hdr.p0.toBitVec hdr.p1.toBitVec in1 bs2 hmode h3le
  have hfitO : (fiModeOut384 hdr.p0.toBitVec hdr.p1.toBitVec in1 bs2).length +
      (List.replicate (fiModeWorkLen384 hdr.p0.toBitVec) (0 : UInt8)).length ≤ 2 ^ 64 := by
    rw [houtLen, List.length_replicate]
    rcases hmode with hm0 | hm1 | hm2 | hm3
    · simp [hm0, fiModeWorkLen384, sha384HashWorkBytes]
    · simp [hm1, fiModeWorkLen384, hmacSha384WorkBytes]
    · simp [hm2, fiModeWorkLen384, hmacSha384WorkBytes]
    · have h3b := h3le (beq_iff_eq.mpr hm3)
      rw [hm3]
      simp only [beq_self_eq_true, ↓reduceIte, fiModeWorkLen384, hkdfExpandWorkBytes384,
        show (3#64 == 0#64) = false by decide, Bool.false_eq_true]
      unfold hkdfMaxOkmBytes384 at h3b
      have hto : hdr.p1.toBitVec.toNat = hdr.p1.toNat := rfl
      omega
  rw [bytes_append_sep (BitVec.ofNat 64 ((hdr.encode ++ in1).length + bs2.length)) _ _ hfitO] at hm'
  dsimp only [sha384FiPost, FastInterp.po]
  rw [hdec0, hdec1, hpay]
  exact ⟨rfl,
    bytes 0 (hdr.encode ++ in1) ⋆ bytes (BitVec.ofNat 64 (hdr.encode ++ in1).length) bs2 ⋆
      bytes (BitVec.ofNat 64 ((hdr.encode ++ in1).length + bs2.length) +
        BitVec.ofNat 64 (fiModeOut384 hdr.p0.toBitVec hdr.p1.toBitVec in1 bs2).length)
        (List.replicate (fiModeWorkLen384 hdr.p0.toBitVec) 0) ⋆
      region (BitVec.ofNat 64 ((hdr.encode ++ in1).length + bs2.length) +
        BitVec.ofNat 64 ((fiModeOut384 hdr.p0.toBitVec hdr.p1.toBitVec in1 bs2).length +
          fiModeWorkLen384 hdr.p0.toBitVec))
        ((BitVec.ofNat 64 n).toNat -
          ((fiModeOut384 hdr.p0.toBitVec hdr.p1.toBitVec in1 bs2).length +
            fiModeWorkLen384 hdr.p0.toBitVec)) ⋆ emp,
    sep_ac hm'⟩

/-- Build a fuel-free `Verified6` bundle for `sha384_fi_exec` from runtime compilation `hc`. -/
@[expose] public def sha384Fi_verified6 {P : Prog}
    (hc : FastInterp.compile sha384Mod = Except.ok P) : Verified6 :=
  Verified6.ofSpec sha384Mod_ok rfl (by simp [sha384Mod, sha384Fns]) sha384Fi_spec6At hc

/-! ## 2. Portable `QbeUnit`, Exports, Native ABIs, `QbeCallSpec`s, & `NativeProc`s -/

/-- Verified QBE unit containing all 21 SHA-384 / HMAC-SHA384 / HKDF-SHA384 functions. -/
@[expose] public def sha384Unit : QbeUnit := ⟨sha384Mod, sha384Env, sha384Mod_ok⟩

/-- Standard exported symbols realized on native x86-64 / AArch64 targets. -/
@[expose] public def sha384Exports : List Sym :=
  ["sha384_hash", "hmac_sha384", "hmac_sha384_verify",
    "hkdf_extract_sha384", "hkdf_expand_sha384"]

/-- C ABI for `sha384_hash(out48, msg, mlen, work960)` -> `rc`:
`ins = #[msg]`, scratch `#[48, sha384HashWorkBytes]`, read back `48`-byte digest. -/
@[expose] public def sha384HashAbi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .len 0, .scratchPtr 1]
    #[48, sha384HashWorkBytes] #[(0, 48)]

/-- C ABI for `hmac_sha384` & `hkdf_extract_sha384`:
`ins = #[in0, in1]`, scratch `#[48, hmacSha384WorkBytes]`, read back `48`-byte digest. -/
@[expose] public def hmacSha384Abi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 1]
    #[48, hmacSha384WorkBytes] #[(0, 48)]

/-- C ABI for `hmac_sha384_verify(tag48, key, key_len, msg, msg_len, work1200)` -> `rc`:
`ins = #[tag, key, msg]`, scratch `#[hmacSha384VerifyWorkBytes]`, returns `1` iff valid tag. -/
@[expose] public def hmacSha384VerifyAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .ptr 1, .len 1, .ptr 2, .len 2, .scratchPtr 0]
    #[hmacSha384VerifyWorkBytes] #[]

/-- C ABI for `hkdf_expand_sha384(out_ws, okm_len, prk, prk_len, info, info_len)`:
`ins = #[prk, info]`, scratch `#[okmLen + hkdfExpandWorkBytes384]`, read back `okmLen` OKM bytes. -/
@[expose] public def hkdfExpandSha384Abi (okmLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .imm (UInt64.ofNat okmLen), .ptr 0, .len 0, .ptr 1, .len 1]
    #[okmLen + hkdfExpandWorkBytes384] #[(0, okmLen)]

@[expose] public def sha384HashDom : NativeDom :=
  nativeArenaDom sha384HashAbi maxNativeArenaBytes
@[expose] public def hmacSha384Dom : NativeDom :=
  nativeArenaDom hmacSha384Abi maxNativeArenaBytes
@[expose] public def hmacSha384VerifyDom : NativeDom :=
  hmacSha384VerifyAbi.guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      hmacSha384VerifyAbi.scratch.toList.sum ≤ maxNativeArenaBytes ∧
      ins[0]!.length = 48)
@[expose] public def hkdfExpandSha384Dom (okmLen : Nat) : NativeDom :=
  (hkdfExpandSha384Abi okmLen).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (hkdfExpandSha384Abi okmLen).scratch.toList.sum ≤ maxNativeArenaBytes ∧
      okmLen ≤ hkdfMaxOkmBytes384)

@[expose] public def sha384HashPost : NativePost := fun ins obs =>
  obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = 48 ∧
  ((h : 0 < ins.size) → obs.outs[0]! = sha384 ins[0])

@[expose] public def hmacLike384Post (fn : List UInt8 → List UInt8 → List UInt8) : NativePost :=
  fun ins obs => obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = 48 ∧
    ((h : 1 < ins.size) → obs.outs[0]! = fn ins[0] ins[1])

@[expose] public def hmacSha384Post : NativePost := hmacLike384Post hmacSha384
@[expose] public def hmacSha384VerifyPost : NativePost := fun ins obs =>
  obs.outs.size = 0 ∧
  ((h : 2 < ins.size) →
    obs.rc = if ins[0] = hmacSha384 ins[1] ins[2] then 1#64 else 0#64)
@[expose] public def hkdfExtractSha384Post : NativePost := hmacLike384Post hkdfExtractSha384

@[expose] public def hkdfExpandSha384Post (okmLen : Nat) : NativePost := fun ins obs =>
  obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = okmLen ∧
  ((h : 1 < ins.size) → obs.outs[0]! = hkdfExpandSha384 ins[0] ins[1] okmLen)

private theorem list_len0_le_sum {xs : List (List UInt8)} (h : 1 ≤ xs.length) :
    xs[0].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, rest⟩
  · simp at h
  · simp

private theorem list_len0_add_len1_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem list_len1_add_len2_le_sum {xs : List (List UInt8)} (h : 3 ≤ xs.length) :
    xs[1].length + xs[2].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp; omega

private theorem maxArena_lt_maxMsg : maxNativeArenaBytes < maxMsgBytes := by decide
private theorem maxArena_lt_pow64 : maxNativeArenaBytes < 2 ^ 64 := by decide

private theorem sep_eq_rep_to_region {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate n 0).At a) ⋆ R) m) : (region a n ⋆ R) m :=
  sep_bytes_to_region (a := a) (bs := List.replicate n 0) List.length_replicate h

private theorem bv_len_of_le_arena (bs : List UInt8) (h : bs.length ≤ maxNativeArenaBytes) :
    (BitVec.ofNat 64 bs.length).toNat = bs.length ∧
      (BitVec.ofNat 64 bs.length).toNat < maxMsgBytes := by
  have hbv : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h maxArena_lt_pow64)]
  exact ⟨hbv, by rw [hbv]; exact Nat.lt_of_le_of_lt h maxArena_lt_maxMsg⟩

private theorem arena_unpack_1_2 {ins : NativeInputs} (hdom : sha384HashDom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[48,
      sha384HashWorkBytes]) {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 inRest pOut bOut pWk bWk, inBufs = (p0, b0) :: inRest ∧
      scrBufs = [(pOut, bOut), (pWk, bWk)] ∧ b0.length ≤ maxNativeArenaBytes ∧
      (∃ h : 0 < ins.size, b0 = ins[0]) ∧ bOut = List.replicate 48 0 ∧
      bWk = List.replicate sha384HashWorkBytes 0 ∧
      (Eq (b0.At p0) ⋆ region pOut 48 ⋆ region pWk sha384HashWorkBytes ⋆ arenaMem inRest) m := by
  have hdom' : sha384HashAbi.guardDom (fun ins => decide ((ins.toList.map List.length).sum +
      sha384HashAbi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + (48 + sha384HashWorkBytes) ≤ maxNativeArenaBytes
      := by simpa [sha384HashAbi, NativeAbi.ofArgs] using
        of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'; have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, sha384HashAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen2 : scrBufs.length = 2 := by simpa using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | ⟨⟨pWk, bWk⟩, _ | _⟩⟩
    · simp at hscrLen2
    · simp at hscrLen2
    · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hOut : bOut = List.replicate 48 0 := hscrEq 0 (by decide)
      have hWk : bWk = List.replicate sha384HashWorkBytes 0 := hscrEq 1 (by decide)
      have h1 := list_len0_le_sum (xs := ins.toList) (by rw [Array.length_toList]; omega)
      have hlen0 : b0.length ≤ maxNativeArenaBytes := by
        rw [hb0]; change (ins.toList[0]'(by rw [Array.length_toList]; omega)).length ≤ _; omega
      have hm0 : (Eq ((List.replicate 48 0).At pOut) ⋆ (Eq ((List.replicate sha384HashWorkBytes
          0).At pWk) ⋆ (Eq (b0.At p0) ⋆ arenaMem inRest))) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp, hOut, hWk] at hm; exact sep_ac hm
      have hr2 := sep_eq_rep_to_region (sep_ac (sep_eq_rep_to_region hm0) :
        (Eq ((List.replicate sha384HashWorkBytes 0).At pWk) ⋆ (region pOut 48 ⋆ Eq (b0.At p0) ⋆
          arenaMem inRest)) m)
      exact ⟨p0, b0, inRest, pOut, bOut, pWk, bWk, rfl, rfl, hlen0, ⟨by omega, hb0⟩, hOut, hWk,
        sep_ac hr2⟩
    · simp at hscrLen2

private theorem arena_unpack_2_2 {ins : NativeInputs} (hdom : hmacSha384Dom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[48,
      hmacSha384WorkBytes]) {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 inRest pOut bOut pWk bWk,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧ scrBufs = [(pOut, bOut), (pWk, bWk)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ b1.length ≤ maxNativeArenaBytes ∧
      (∃ h : 1 < ins.size, b0 = ins[0] ∧ b1 = ins[1]) ∧ bOut = List.replicate 48 0 ∧
      bWk = List.replicate hmacSha384WorkBytes 0 ∧ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ region pOut 48
        ⋆ region pWk hmacSha384WorkBytes ⋆ arenaMem inRest) m := by
  have hdom' : hmacSha384Abi.guardDom (fun ins => decide ((ins.toList.map List.length).sum +
      hmacSha384Abi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + (48 + hmacSha384WorkBytes) ≤ maxNativeArenaBytes
      := by simpa [hmacSha384Abi, NativeAbi.ofArgs] using
        of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'; have hins2 : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, hmacSha384Abi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen2 : scrBufs.length = 2 := by simpa using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | ⟨⟨pWk, bWk⟩, _ | _⟩⟩
    · simp at hscrLen2
    · simp at hscrLen2
    · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
      have hOut : bOut = List.replicate 48 0 := hscrEq 0 (by decide)
      have hWk : bWk = List.replicate hmacSha384WorkBytes 0 := hscrEq 1 (by decide)
      have h2 := list_len0_add_len1_le_sum (xs := ins.toList) (by rw [Array.length_toList]; omega)
      have hlen0 : b0.length ≤ maxNativeArenaBytes := by
        rw [hb0]; change (ins.toList[0]'(by rw [Array.length_toList]; omega)).length ≤ _; omega
      have hlen1 : b1.length ≤ maxNativeArenaBytes := by
        rw [hb1]; change (ins.toList[1]'(by rw [Array.length_toList]; omega)).length ≤ _; omega
      have hm0 : (Eq ((List.replicate 48 0).At pOut) ⋆ (Eq ((List.replicate hmacSha384WorkBytes
          0).At pWk) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest))) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp, hOut, hWk] at hm; exact sep_ac hm
      have hr2 := sep_eq_rep_to_region (sep_ac (sep_eq_rep_to_region hm0) :
        (Eq ((List.replicate hmacSha384WorkBytes 0).At pWk) ⋆ (region pOut 48 ⋆ Eq (b0.At p0) ⋆
          Eq (b1.At p1) ⋆ arenaMem inRest)) m)
      exact ⟨p0, b0, p1, b1, inRest, pOut, bOut, pWk, bWk, rfl, rfl, hlen0, hlen1,
        ⟨by omega, hb0, hb1⟩, hOut, hWk, sep_ac hr2⟩
    · simp at hscrLen2

private theorem arenaReadsOuts_first2 {m' : Mem 64} {pOut pWk : BitVec 64}
    {bOut bWk outBs : List UInt8} {R : Mem 64 → Prop} (hout : outBs.length = 48)
    (hm' : (bytes pOut outBs ⋆ R) m') :
    ArenaReadsOuts m' [(pOut, bOut), (pWk, bWk)] #[(0, 48)] #[outBs] :=
  ArenaReadsOuts.singleton (by
    simpa [List.getD, hout] using loadBytes_sep_At (by rw [hout]; decide) hm')

/-- Arch-free `QbeCallSpec` for `sha384_hash`. -/
public theorem sha384Hash_callSpec :
    QbeCallSpec sha384Unit "sha384_hash" sha384HashAbi sha384HashDom sha384HashPost := by
  refine ⟨sha384HashFn.body, by simp [sha384Unit, sha384Mod, sha384Fns, sha384HashFn, nativeSig,
    sha384HashAbi, NativeAbi.ofArgs], rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, inRest, pOut, bOut, pWk, bWk, rfl, rfl, hlen0, ⟨_, hb0⟩, _, _, hm'⟩ :=
    arena_unpack_1_2 hdom hin hscr hm
  obtain ⟨hbv, hok⟩ := bv_len_of_le_arena b0 hlen0
  refine (sha384Mod_ok.2 (sha384Mod.fns.take 13) sha384HashFn (sha384Mod.fns.drop 14) rfl).2.2
    _ m _ _ (sha384Env_has_hash _ m _ _ ?_)
  dsimp only [sha384HashAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, sha384HashSpec]
  rw [ite_eq_left hok]
  refine ⟨b0, arenaMem inRest, hbv.symm, sep_ac hm', fun m' hmOut => ?_⟩
  have hlen : (sha384 b0).length = 48 := sha384_length b0
  rw [sep_assoc, sep_assoc] at hmOut
  exact ⟨#[sha384 b0], arenaReadsOuts_first2 hlen hmOut, rfl, rfl, hlen, fun _ => by simp [hb0]⟩

private theorem hmacLike384_callSpec (fnNm : Sym)
    (body : Func [i64, i64, i64, i64, i64, i64] [i64])
    (specFn : List UInt8 → List UInt8 → List UInt8)
    (hspecLen : ∀ k bs, (specFn k bs).length = 48)
    (hmem : (⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ sha384Mod.fns)
    (hwpFn : ∀ xs m Q X, (fun (out, k, kl, msg, ml, work, ()) m Q _ =>
      if kl.toNat < maxMsgBytes ∧ ml.toNat < maxMsgBytes then
        ∃ kbs mbs R, kbs.length = kl.toNat ∧ mbs.length = ml.toNat ∧ (region out 48 ⋆ bytes k kbs ⋆
          bytes msg mbs ⋆ region work hmacSha384WorkBytes ⋆ R) m ∧ ∀ m', (bytes out (specFn kbs mbs)
          ⋆ bytes k kbs ⋆ bytes msg mbs ⋆ bytes work (List.replicate hmacSha384WorkBytes 0) ⋆ R) m'
          → Q (1#64, ()) m'
      else Q (0#64, ()) m) xs m Q X → Func.wp sha384Env body xs m Q X) :
    QbeCallSpec sha384Unit fnNm hmacSha384Abi hmacSha384Dom (hmacLike384Post specFn) := by
  have hmem' : (⟨fnNm, nativeSig hmacSha384Abi.args.toList, [i64], body⟩ : Fn) ∈
      sha384Unit.mod.fns := hmem
  refine ⟨body, hmem', rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, pOut, bOut, pWk, bWk, rfl, rfl, hlen0, hlen1,
    ⟨_, hb0, hb1⟩, _, _, hm'⟩ := arena_unpack_2_2 hdom hin hscr hm
  obtain ⟨hbv0, hok0⟩ := bv_len_of_le_arena b0 hlen0
  obtain ⟨hbv1, hok1⟩ := bv_len_of_le_arena b1 hlen1
  refine hwpFn _ m _ _ ?_
  dsimp only [hmacSha384Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [ite_eq_left ⟨hok0, hok1⟩]
  refine ⟨b0, b1, arenaMem inRest, hbv0.symm, hbv1.symm, sep_ac hm', fun m' hmOut => ?_⟩
  have hlen := hspecLen b0 b1; rw [sep_assoc, sep_assoc, sep_assoc] at hmOut
  exact ⟨#[specFn b0 b1], arenaReadsOuts_first2 hlen hmOut, rfl, rfl, hlen,
    fun _ => by simp [hb0, hb1]⟩

/-- Arch-free `QbeCallSpec` for `hmac_sha384`. -/
public theorem hmacSha384_callSpec :
    QbeCallSpec sha384Unit "hmac_sha384" hmacSha384Abi hmacSha384Dom hmacSha384Post :=
  hmacLike384_callSpec "hmac_sha384" hmacSha384Fn.body hmacSha384 hmacSha384_length
    (by simp [sha384Mod, sha384Fns, hmacSha384Fn])
    (fun xs m Q X h => (sha384Mod_ok.2 (sha384Mod.fns.take 16) hmacSha384Fn
      (sha384Mod.fns.drop 17) rfl).2.2 xs m Q X (sha384Env_has_hmac xs m Q X h))

/-- Arch-free `QbeCallSpec` for `hmac_sha384_verify`. -/
public theorem hmacSha384Verify_callSpec :
    QbeCallSpec sha384Unit "hmac_sha384_verify" hmacSha384VerifyAbi hmacSha384VerifyDom
      hmacSha384VerifyPost := by
  refine ⟨hmacSha384VerifyFn.body, by simp [sha384Unit, sha384Mod, sha384Fns, hmacSha384VerifyFn,
    nativeSig, hmacSha384VerifyAbi, NativeAbi.ofArgs], rfl, fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hsum : (ins.toList.map List.length).sum + hmacSha384VerifyWorkBytes ≤
        maxNativeArenaBytes := by
      simpa [hmacSha384VerifyAbi, NativeAbi.ofArgs] using hex.1
    have htagLen : ins[0]!.length = 48 := hex.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins3 : 3 ≤ ins.size := by
      simp [NativeAbi.wellFormed, hmacSha384VerifyAbi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
    have hscr1 : scrBufs.length = 1 := by
      simpa [hmacSha384VerifyAbi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
    · simp at hinLen; omega
    · simp at hinLen; omega
    · simp at hinLen; omega
    · rcases scrBufs with _ | ⟨⟨pWk, bWk⟩, _ | _⟩
      · simp at hscr1
      · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
        have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
        have hb2 : b2 = ins[2]'(by omega) := hinEq 2 (by omega)
        have hb0Len : b0.length = 48 := by
          have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
          rwa [hi0] at htagLen
        have hWk : bWk = List.replicate hmacSha384VerifyWorkBytes 0 := by
          simpa [hmacSha384VerifyAbi, NativeAbi.ofArgs] using
            hscrEq 0 (by simp [hmacSha384VerifyAbi, NativeAbi.ofArgs])
        have h3 := list_len1_add_len2_le_sum (xs := ins.toList) (by rw [Array.length_toList]; omega)
        obtain ⟨hbv1, hok1⟩ := bv_len_of_le_arena b1 (by
          rw [hb1]; change (ins.toList[1]'(by rw [Array.length_toList]; omega)).length ≤ _; omega)
        obtain ⟨hbv2, hok2⟩ := bv_len_of_le_arena b2 (by
          rw [hb2]; change (ins.toList[2]'(by rw [Array.length_toList]; omega)).length ≤ _; omega)
        have hm0 : (Eq ((List.replicate hmacSha384VerifyWorkBytes 0).At pWk) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp, hWk] at hm; exact sep_ac hm
        have hr1 := sep_eq_rep_to_region hm0
        dsimp only [sha384Unit, hmacSha384VerifyAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine (sha384Mod_ok.2 (sha384Mod.fns.take 17) hmacSha384VerifyFn
          (sha384Mod.fns.drop 18) rfl).2.2 _ m _ _ (sha384Env_has_verify _ m _ _ ?_)
        dsimp only [hmacSha384VerifySpec]; rw [ite_eq_left ⟨hok1, hok2⟩]
        refine ⟨b0, b1, b2, arenaMem inRest, hb0Len, hbv1, hbv2, sep_ac hr1, fun m' _ => ?_⟩
        exact ⟨#[], ArenaReadsOuts.empty, rfl, fun _ => by simp [hb0, hb1, hb2]⟩
      · simp at hscr1

/-- Arch-free `QbeCallSpec` for `hkdf_extract_sha384`. -/
public theorem hkdfExtractSha384_callSpec :
    QbeCallSpec sha384Unit "hkdf_extract_sha384" hmacSha384Abi hmacSha384Dom
      hkdfExtractSha384Post :=
  hmacLike384_callSpec "hkdf_extract_sha384" hkdfExtractSha384Fn.body hkdfExtractSha384
    hkdfExtractSha384_length (by simp [sha384Mod, sha384Fns, hkdfExtractSha384Fn])
    (fun xs m Q X h => (sha384Mod_ok.2 (sha384Mod.fns.take 18) hkdfExtractSha384Fn
      (sha384Mod.fns.drop 19) rfl).2.2 xs m Q X (sha384Env_has_extract xs m Q X h))

/-- Arch-free `QbeCallSpec` for `hkdf_expand_sha384`. -/
public theorem hkdfExpandSha384_callSpec (okmLen : Nat) :
    QbeCallSpec sha384Unit "hkdf_expand_sha384" (hkdfExpandSha384Abi okmLen)
      (hkdfExpandSha384Dom okmLen) (hkdfExpandSha384Post okmLen) := by
  refine ⟨hkdfExpandSha384Fn.body, by simp [sha384Unit, sha384Mod, sha384Fns, hkdfExpandSha384Fn,
    nativeSig, hkdfExpandSha384Abi, NativeAbi.ofArgs], by simp [NativeAbi.scratchWellFormed,
    NativeAbi.outsWellFormed, hkdfExpandSha384Abi, NativeAbi.ofArgs], fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hsum : (ins.toList.map List.length).sum + (okmLen + hkdfExpandWorkBytes384) ≤
        maxNativeArenaBytes := by simpa [hkdfExpandSha384Abi, NativeAbi.ofArgs] using hex.1
    have hokmMax : okmLen ≤ hkdfMaxOkmBytes384 := hex.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom; have hins2 : 2 ≤ ins.size := by
      simp [NativeAbi.wellFormed, hkdfExpandSha384Abi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
    have hscr1 : scrBufs.length = 1 := by
      simpa [hkdfExpandSha384Abi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
    · simp at hinLen; omega
    · simp at hinLen; omega
    · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | _⟩
      · simp at hscr1
      · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
        have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
        have hOut : bOut = List.replicate (okmLen + hkdfExpandWorkBytes384) 0 := by
          simpa [hkdfExpandSha384Abi, NativeAbi.ofArgs] using
            hscrEq 0 (by simp [hkdfExpandSha384Abi, NativeAbi.ofArgs])
        have h2 := list_len0_add_len1_le_sum (xs := ins.toList) (by rw [Array.length_toList]; omega)
        have hbvL : (UInt64.ofNat okmLen).toBitVec.toNat = okmLen := by
          change (BitVec.ofNat 64 okmLen).toNat = okmLen
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp [hkdfMaxOkmBytes384] at hokmMax; omega)]
        obtain ⟨hbv0, hok0⟩ := bv_len_of_le_arena b0 (by
          rw [hb0]; change (ins.toList[0]'(by rw [Array.length_toList]; omega)).length ≤ _; omega)
        obtain ⟨hbv1, hok1⟩ := bv_len_of_le_arena b1 (by
          rw [hb1]; change (ins.toList[1]'(by rw [Array.length_toList]; omega)).length ≤ _; omega)
        have hvExp : hkdfExpandValid384 (UInt64.ofNat okmLen).toBitVec
            (BitVec.ofNat 64 b0.length) (BitVec.ofNat 64 b1.length) :=
          ⟨hbvL.symm ▸ hokmMax, Nat.zero_le _, hok0, hok1⟩
        have hm0 : (Eq ((List.replicate (okmLen + hkdfExpandWorkBytes384) 0).At pOut) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp, hOut] at hm; exact sep_ac hm
        have hr1 := sep_eq_rep_to_region hm0
        dsimp only [sha384Unit, hkdfExpandSha384Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine (sha384Mod_ok.2 (sha384Mod.fns.take 19) hkdfExpandSha384Fn
          (sha384Mod.fns.drop 20) rfl).2.2 _ m _ _ (sha384Env_has_expand _ m _ _ ?_)
        dsimp only [hkdfExpandSha384Spec]; rw [ite_eq_left hvExp, hbvL]
        refine ⟨b0, b1, arenaMem inRest, hbv0.symm, hbv1.symm, sep_ac hr1, fun m' hmOut => ?_⟩
        have hlenO : (hkdfExpandSha384 b0 b1 okmLen).length = okmLen :=
          hkdfExpandSha384_length b0 b1 okmLen hokmMax
        rw [sep_assoc, sep_assoc, sep_assoc] at hmOut
        have hro : ArenaReadsOuts m' [(pOut, bOut)] #[(0, okmLen)]
            #[hkdfExpandSha384 b0 b1 okmLen] := ArenaReadsOuts.singleton (by
          have hle64 : (hkdfExpandSha384 b0 b1 okmLen).length ≤ 2 ^ 64 := by
            rw [hlenO]; dsimp [hkdfMaxOkmBytes384] at hokmMax; omega
          simpa [List.getD, hlenO] using loadBytes_sep_At hle64 hmOut)
        exact ⟨#[hkdfExpandSha384 b0 b1 okmLen], hro, rfl, rfl, hlenO,
          fun _ => by simp [hb0, hb1]⟩
      · simp at hscr1

@[expose] public def sha384HashProc : NativeProc :=
  ⟨sha384Unit, "sha384_hash", sha384HashAbi, sha384HashDom, sha384HashPost, sha384Hash_callSpec⟩
@[expose] public def hmacSha384Proc : NativeProc :=
  ⟨sha384Unit, "hmac_sha384", hmacSha384Abi, hmacSha384Dom, hmacSha384Post, hmacSha384_callSpec⟩
@[expose] public def hmacSha384VerifyProc : NativeProc :=
  ⟨sha384Unit, "hmac_sha384_verify", hmacSha384VerifyAbi, hmacSha384VerifyDom,
    hmacSha384VerifyPost, hmacSha384Verify_callSpec⟩
@[expose] public def hkdfExtractSha384Proc : NativeProc :=
  ⟨sha384Unit, "hkdf_extract_sha384", hmacSha384Abi, hmacSha384Dom, hkdfExtractSha384Post,
    hkdfExtractSha384_callSpec⟩
@[expose] public def hkdfExpandSha384Proc (okmLen : Nat) : NativeProc :=
  ⟨sha384Unit, "hkdf_expand_sha384", hkdfExpandSha384Abi okmLen, hkdfExpandSha384Dom okmLen,
    hkdfExpandSha384Post okmLen, hkdfExpandSha384_callSpec okmLen⟩

/-! ## 3. Arch-Parametric `Realization` Lifting & `DualArchRealization` -/

public theorem sha384HashDom_of_bytes (msg : List UInt8) (hm : msg.length ≤ 2 ^ 30) :
    sha384HashDom #[msg] = true := by
  dsimp only [sha384HashDom, nativeArenaDom, NativeAbi.guardDom]
  have hwf : sha384HashAbi.wellFormed 1 = true := by decide
  have hscr : sha384HashAbi.scratch.sum = 48 + sha384HashWorkBytes := by decide
  simp [hwf, hscr, sha384HashWorkBytes, maxNativeArenaBytes]; omega

public theorem hmacSha384Dom_of_bytes (key msg : List UInt8) (hk : key.length ≤ 2 ^ 30)
    (hm : msg.length ≤ 2 ^ 30) : hmacSha384Dom #[key, msg] = true := by
  dsimp only [hmacSha384Dom, nativeArenaDom, NativeAbi.guardDom]
  have hwf : hmacSha384Abi.wellFormed 2 = true := by decide
  have hscr : hmacSha384Abi.scratch.sum = 48 + hmacSha384WorkBytes := by decide
  simp [hwf, hscr, hmacSha384WorkBytes, maxNativeArenaBytes]; omega

public theorem hmacSha384VerifyDom_of_bytes (tag key msg : List UInt8) (ht : tag.length = 48)
    (hk : key.length ≤ 2 ^ 30) (hm : msg.length ≤ 2 ^ 30) :
    hmacSha384VerifyDom #[tag, key, msg] = true := by
  dsimp only [hmacSha384VerifyDom, NativeAbi.guardDom]
  have hwf : hmacSha384VerifyAbi.wellFormed 3 = true := by decide
  have hscr : hmacSha384VerifyAbi.scratch.toList.sum = hmacSha384VerifyWorkBytes := by decide
  simp [hwf, hscr, hmacSha384VerifyWorkBytes, maxNativeArenaBytes, ht]; omega

public theorem sha384Hash_realized {sem : NativeSem} (R : Realization sem sha384Unit)
    (hfn : "sha384_hash" ∈ R.exports) :
    R.image.Spec sem sha384HashDom "sha384_hash" sha384HashAbi sha384HashPost :=
  R.lift hfn sha384Hash_callSpec

public theorem hmacSha384_realized {sem : NativeSem} (R : Realization sem sha384Unit)
    (hfn : "hmac_sha384" ∈ R.exports) :
    R.image.Spec sem hmacSha384Dom "hmac_sha384" hmacSha384Abi hmacSha384Post :=
  R.lift hfn hmacSha384_callSpec

public theorem hmacSha384Verify_realized {sem : NativeSem} (R : Realization sem sha384Unit)
    (hfn : "hmac_sha384_verify" ∈ R.exports) :
    R.image.Spec sem hmacSha384VerifyDom "hmac_sha384_verify" hmacSha384VerifyAbi
      hmacSha384VerifyPost :=
  R.lift hfn hmacSha384Verify_callSpec

public theorem hkdfExtractSha384_realized {sem : NativeSem} (R : Realization sem sha384Unit)
    (hfn : "hkdf_extract_sha384" ∈ R.exports) :
    R.image.Spec sem hmacSha384Dom "hkdf_extract_sha384" hmacSha384Abi hkdfExtractSha384Post :=
  R.lift hfn hkdfExtractSha384_callSpec

public theorem hkdfExpandSha384_realized {sem : NativeSem} (R : Realization sem sha384Unit)
    (okmLen : Nat) (hfn : "hkdf_expand_sha384" ∈ R.exports) :
    R.image.Spec sem (hkdfExpandSha384Dom okmLen) "hkdf_expand_sha384"
      (hkdfExpandSha384Abi okmLen) (hkdfExpandSha384Post okmLen) :=
  R.lift hfn (hkdfExpandSha384_callSpec okmLen)

public theorem sha384Hash_realized_sound {sem : NativeSem} (R : Realization sem sha384Unit)
    (hfn : "sha384_hash" ∈ R.exports) {ins : NativeInputs} (hdom : sha384HashDom ins = true)
    {obs : NativeObs} (hrun : R.image.Returns sem "sha384_hash" sha384HashAbi ins obs) :
    sha384HashPost ins obs :=
  CodeImage.post_of_returns (sha384Hash_realized R hfn) hdom hrun

public theorem hmacSha384_realized_sound {sem : NativeSem} (R : Realization sem sha384Unit)
    (hfn : "hmac_sha384" ∈ R.exports) {ins : NativeInputs} (hdom : hmacSha384Dom ins = true)
    {obs : NativeObs} (hrun : R.image.Returns sem "hmac_sha384" hmacSha384Abi ins obs) :
    hmacSha384Post ins obs :=
  CodeImage.post_of_returns (hmacSha384_realized R hfn) hdom hrun

public theorem hmacSha384Verify_realized_sound {sem : NativeSem} (R : Realization sem sha384Unit)
    (hfn : "hmac_sha384_verify" ∈ R.exports) {ins : NativeInputs}
    (hdom : hmacSha384VerifyDom ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem "hmac_sha384_verify" hmacSha384VerifyAbi ins obs) :
    hmacSha384VerifyPost ins obs :=
  CodeImage.post_of_returns (hmacSha384Verify_realized R hfn) hdom hrun

public theorem hkdfExtractSha384_realized_sound {sem : NativeSem} (R : Realization sem sha384Unit)
    (hfn : "hkdf_extract_sha384" ∈ R.exports) {ins : NativeInputs}
    (hdom : hmacSha384Dom ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem "hkdf_extract_sha384" hmacSha384Abi ins obs) :
    hkdfExtractSha384Post ins obs :=
  CodeImage.post_of_returns (hkdfExtractSha384_realized R hfn) hdom hrun

public theorem hkdfExpandSha384_realized_sound {sem : NativeSem} (R : Realization sem sha384Unit)
    (okmLen : Nat) (hfn : "hkdf_expand_sha384" ∈ R.exports) {ins : NativeInputs}
    (hdom : hkdfExpandSha384Dom okmLen ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem "hkdf_expand_sha384" (hkdfExpandSha384Abi okmLen) ins obs) :
    hkdfExpandSha384Post okmLen ins obs :=
  CodeImage.post_of_returns (hkdfExpandSha384_realized R okmLen hfn) hdom hrun

public theorem sha384Hash_exists_returns {sem : NativeSem} (R : Realization sem sha384Unit)
    (hfn : "sha384_hash" ∈ R.exports) {msg : List UInt8} (hm : msg.length ≤ 2 ^ 30) :
    ∃ obs, R.image.Returns sem "sha384_hash" sha384HashAbi #[msg] obs ∧
      sha384HashProc.Returns #[msg] obs ∧ sha384HashPost #[msg] obs :=
  R.exists_returns (P := sha384HashProc) hfn (sha384HashDom_of_bytes msg hm)

public theorem hmacSha384_exists_returns {sem : NativeSem} (R : Realization sem sha384Unit)
    (hfn : "hmac_sha384" ∈ R.exports) {key msg : List UInt8}
    (hk : key.length ≤ 2 ^ 30) (hm : msg.length ≤ 2 ^ 30) :
    ∃ obs, R.image.Returns sem "hmac_sha384" hmacSha384Abi #[key, msg] obs ∧
      hmacSha384Proc.Returns #[key, msg] obs ∧ hmacSha384Post #[key, msg] obs :=
  R.exists_returns (P := hmacSha384Proc) hfn (hmacSha384Dom_of_bytes key msg hk hm)

public theorem hmacSha384Verify_exists_returns {sem : NativeSem} (R : Realization sem sha384Unit)
    (hfn : "hmac_sha384_verify" ∈ R.exports) {tag key msg : List UInt8} (ht : tag.length = 48)
    (hk : key.length ≤ 2 ^ 30) (hm : msg.length ≤ 2 ^ 30) :
    ∃ obs, R.image.Returns sem "hmac_sha384_verify" hmacSha384VerifyAbi #[tag, key, msg] obs ∧
      hmacSha384VerifyProc.Returns #[tag, key, msg] obs ∧
      hmacSha384VerifyPost #[tag, key, msg] obs := by
  have hdom : hmacSha384VerifyProc.dom #[tag, key, msg] = true := by
    dsimp only [hmacSha384VerifyProc]
    exact hmacSha384VerifyDom_of_bytes tag key msg ht hk hm
  exact R.exists_returns (P := hmacSha384VerifyProc) hfn hdom

public theorem hkdfExtractSha384_exists_returns {sem : NativeSem}
    (R : Realization sem sha384Unit) (hfn : "hkdf_extract_sha384" ∈ R.exports)
    {salt ikm : List UInt8} (hs : salt.length ≤ 2 ^ 30) (hi : ikm.length ≤ 2 ^ 30) :
    ∃ obs, R.image.Returns sem "hkdf_extract_sha384" hmacSha384Abi #[salt, ikm] obs ∧
      hkdfExtractSha384Proc.Returns #[salt, ikm] obs ∧ hkdfExtractSha384Post #[salt, ikm] obs :=
  R.exists_returns (P := hkdfExtractSha384Proc) hfn (hmacSha384Dom_of_bytes salt ikm hs hi)

public structure DualArchRealization (U : QbeUnit) where
  x64Sem : NativeSem
  arm64Sem : NativeSem
  x64 : Realization x64Sem U
  arm64 : Realization arm64Sem U
  x64_arch : x64.image.arch = .x86_64
  arm64_arch : arm64.image.arch = .aarch64
  x64_exports : sha384Exports ⊆ x64.exports
  arm64_exports : sha384Exports ⊆ arm64.exports

public theorem realization_hkdf_extract_expand384 {sem₁ sem₂ : NativeSem}
    (R₁ : Realization sem₁ sha384Unit) (R₂ : Realization sem₂ sha384Unit)
    (hExp₁ : "hkdf_extract_sha384" ∈ R₁.exports) (hExp₂ : "hkdf_expand_sha384" ∈ R₂.exports)
    {salt ikm info : List UInt8} {okmLen : Nat} {obsExt obsExp : NativeObs}
    (hdomExt : hmacSha384Dom #[salt, ikm] = true)
    (hrunExt : R₁.image.Returns sem₁ "hkdf_extract_sha384" hmacSha384Abi #[salt, ikm] obsExt)
    (hdomExp : hkdfExpandSha384Dom okmLen #[obsExt.outs[0]!, info] = true)
    (hrunExp : R₂.image.Returns sem₂ "hkdf_expand_sha384"
      (hkdfExpandSha384Abi okmLen) #[obsExt.outs[0]!, info] obsExp) :
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hkdfExtractSha384 salt ikm ∧
    obsExp.outs[0]! = hkdfSha384 salt ikm info okmLen := by
  have hpost1 := hkdfExtractSha384_realized_sound R₁ hExp₁ hdomExt hrunExt
  have hpost2 := hkdfExpandSha384_realized_sound R₂ okmLen hExp₂ hdomExp hrunExp
  dsimp only [hkdfExtractSha384Post, hmacLike384Post] at hpost1
  dsimp only [hkdfExpandSha384Post] at hpost2
  have ho1 : obsExt.outs[0]! = hkdfExtractSha384 salt ikm := hpost1.2.2.2 (by simp)
  have ho2 : obsExp.outs[0]! = hkdfSha384 salt ikm info okmLen := by
    rw [hpost2.2.2.2 (by simp), ho1]; rfl
  exact ⟨hpost1.1, hpost2.1, ho1, ho2⟩

public theorem realization_hmac384_verify_roundtrip {sem₁ sem₂ : NativeSem}
    (R₁ : Realization sem₁ sha384Unit) (R₂ : Realization sem₂ sha384Unit)
    (hExp₁ : "hmac_sha384" ∈ R₁.exports) (hExp₂ : "hmac_sha384_verify" ∈ R₂.exports)
    {key msg : List UInt8} {obsMac obsVer : NativeObs}
    (hdomMac : hmacSha384Dom #[key, msg] = true)
    (hrunMac : R₁.image.Returns sem₁ "hmac_sha384" hmacSha384Abi #[key, msg] obsMac)
    (hdomVer : hmacSha384VerifyDom #[obsMac.outs[0]!, key, msg] = true)
    (hrunVer : R₂.image.Returns sem₂ "hmac_sha384_verify" hmacSha384VerifyAbi
      #[obsMac.outs[0]!, key, msg] obsVer) :
    obsMac.rc = 1#64 ∧ obsVer.rc = 1#64 := by
  have hp1 := hmacSha384_realized_sound R₁ hExp₁ hdomMac hrunMac
  have hp2 := hmacSha384Verify_realized_sound R₂ hExp₂ hdomVer hrunVer
  have htag : obsMac.outs[0]! = hmacSha384 key msg := hp1.2.2.2 (by simp)
  have hrc : obsVer.rc = 1#64 := by simpa [htag] using hp2.2 (by simp)
  exact ⟨hp1.1, hrc⟩

public theorem realization_hmac384_verify_tamper_reject {sem : NativeSem}
    (R : Realization sem sha384Unit) (hExp : "hmac_sha384_verify" ∈ R.exports)
    {badTag key msg : List UInt8} {obsVer : NativeObs}
    (hne : badTag ≠ hmacSha384 key msg)
    (hdomVer : hmacSha384VerifyDom #[badTag, key, msg] = true)
    (hrunVer : R.image.Returns sem "hmac_sha384_verify" hmacSha384VerifyAbi
      #[badTag, key, msg] obsVer) :
    obsVer.rc = 0#64 := by
  have hp := hmacSha384Verify_realized_sound R hExp hdomVer hrunVer
  simpa [hne] using hp.2 (by simp)

#assert_std3 sha384Mod_ok
#assert_std3 sha384Mod_doitSafe
#assert_std3 sha384Hash_noninterference
#assert_std3 hmacSha384_noninterference
#assert_std3 hmacSha384Verify_noninterference
#assert_std3 hkdfExtractSha384_noninterference
#assert_std3 hkdfExpandSha384_noninterference
#assert_std3 sha384Hash_wp_and_ct
#assert_std3 hmacSha384_wp_and_ct
#assert_std3 hmacSha384Verify_wp_and_ct
#assert_std3 hkdfExtractSha384_wp_and_ct
#assert_std3 hkdfExpandSha384_wp_and_ct
#assert_std3 sha384Fi_spec6At
#assert_std3 sha384Unit
#assert_std3 sha384Hash_callSpec
#assert_std3 hmacSha384_callSpec
#assert_std3 hmacSha384Verify_callSpec
#assert_std3 hkdfExtractSha384_callSpec
#assert_std3 hkdfExpandSha384_callSpec
#assert_std3 sha384HashProc
#assert_std3 hmacSha384Proc
#assert_std3 hmacSha384VerifyProc
#assert_std3 hkdfExtractSha384Proc
#assert_std3 hkdfExpandSha384Proc
#assert_std3 sha384Hash_realized_sound
#assert_std3 hmacSha384_realized_sound
#assert_std3 hmacSha384Verify_realized_sound
#assert_std3 hmacSha384Verify_exists_returns
#assert_std3 hkdfExtractSha384_realized_sound
#assert_std3 hkdfExpandSha384_realized_sound
#assert_std3 realization_hkdf_extract_expand384
#assert_std3 realization_hmac384_verify_roundtrip
#assert_std3 realization_hmac384_verify_tamper_reject

end LeanQbe.T.Examples.Crypto.Sha384
