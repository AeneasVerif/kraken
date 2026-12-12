/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha384.BoringCtxProofs
public import LeanQbe.T.Examples.Crypto.Sha384.Cert
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# Arch-Free Portable Native Certificates for `BoringCtx` (`Sha384.BoringCtxCert`)

Zero `Amd64` / `Arm64` imports, `<= std3`, `0` sorry:
1. `boringSha384Unit : QbeUnit` and `boringSha384Exports`.
2. C-ABI descriptors, byte-buffer `QbeCallSpec`s, and `NativeProc`s for:
   - `bssl_sha384_oneshot` (live 208B `SHA512_CTX` + 976B `OPENSSL_cleanse`)
   - `bssl_hkdf_extract_sha384` (BoringSSL `(out_ws, out_len, secret, slen, salt, salt_len)` order)
   - `bssl_hkdf_expand_sha384` (permits `prk_len < 48`)
   - `hmac_sha384` & `hmac_sha384_verify`
3. Arch-parametric `Realization` soundness & extract-then-expand composition (`#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha384

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Sha512 LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha384.Spec

/-! ## 1. `QbeUnit`, Exports, & BoringSSL C-ABI Descriptors -/

/-- Verified QBE unit for the faithful BoringSSL 208B `SHA512_CTX` + `.rodata` `K512` module. -/
@[expose] public def boringSha384Unit : QbeUnit :=
  ⟨boringSha384Mod, boringSha384Env, boringSha384Mod_ok⟩

/-- Standard exported symbols for `boringSha384Unit`. -/
@[expose] public def boringSha384Exports : List Sym :=
  ["bssl_sha384_oneshot", "hmac_sha384", "hmac_sha384_verify",
    "bssl_hkdf_extract_sha384", "bssl_hkdf_expand_sha384"]

/-- C ABI for `bssl_sha384_oneshot(out48, msg, mlen, work976)` -> `rc`:
`ins = #[msg]`, scratch `#[48, bsslSha384OneshotWorkBytes]`, read back `48`-byte digest. -/
@[expose] public def bsslSha384OneshotAbi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .len 0, .scratchPtr 1]
    #[48, bsslSha384OneshotWorkBytes] #[(0, 48)]

/-- C ABI for BoringSSL `bssl_hkdf_extract_sha384(out_ws, out_len, secret, slen, salt, salt_len)`:
`ins = #[secret, salt]` (`secret` IKM BEFORE `salt`!), scratch `#[48 + hmacSha384WorkBytes, 8]`,
read back `48`-byte PRK (and `*out_len = 48` written to scratch 1). -/
@[expose] public def bsslHkdfExtractSha384Abi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .scratchPtr 1, .ptr 0, .len 0, .ptr 1, .len 1]
    #[48 + hmacSha384WorkBytes, 8] #[(0, 48)]

@[expose] public def bsslSha384OneshotDom : NativeDom :=
  nativeArenaDom bsslSha384OneshotAbi maxNativeArenaBytes

@[expose] public def bsslHkdfExtractSha384Dom : NativeDom :=
  nativeArenaDom bsslHkdfExtractSha384Abi maxNativeArenaBytes

/-- Postcondition for BoringSSL `bssl_hkdf_extract_sha384`: `ins = #[secret, salt]` produces
`hkdfExtractSha384 salt secret` (RFC 5869 `HKDF-Extract(salt, IKM)`). -/
@[expose] public def bsslHkdfExtractSha384Post : NativePost := fun ins obs =>
  obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = 48 ∧
  ((h : 1 < ins.size) → obs.outs[0]! = hkdfExtractSha384 ins[1] ins[0])

/-! ## 2. Byte-Buffer `QbeCallSpec`s & `NativeProc`s -/

private theorem blist_len0_le_sum {xs : List (List UInt8)} (h : 1 ≤ xs.length) :
    xs[0].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, rest⟩
  · simp at h
  · simp

private theorem blist_len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem bmaxArena_lt_maxMsg : maxNativeArenaBytes < maxMsgBytes := by decide
private theorem bmaxArena_lt_pow64 : maxNativeArenaBytes < 2 ^ 64 := by decide

private theorem bsep_rep_to_region {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate n 0).At a) ⋆ R) m) : (region a n ⋆ R) m :=
  sep_bytes_to_region (a := a) (bs := List.replicate n 0) List.length_replicate h

private theorem bbv_len_of_le_arena (bs : List UInt8) (h : bs.length ≤ maxNativeArenaBytes) :
    (BitVec.ofNat 64 bs.length).toNat = bs.length ∧
      (BitVec.ofNat 64 bs.length).toNat < maxMsgBytes := by
  have hbv : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h bmaxArena_lt_pow64)]
  exact ⟨hbv, by rw [hbv]; exact Nat.lt_of_le_of_lt h bmaxArena_lt_maxMsg⟩

private theorem barenaReads_first2 {m' : Mem 64} {pOut pWk : BitVec 64}
    {bOut bWk outBs : List UInt8} {R : Mem 64 → Prop} (hout : outBs.length = 48)
    (hm' : (bytes pOut outBs ⋆ R) m') :
    ArenaReadsOuts m' [(pOut, bOut), (pWk, bWk)] #[(0, 48)] #[outBs] :=
  ArenaReadsOuts.singleton (by
    simpa [List.getD, hout] using loadBytes_sep_At (by rw [hout]; decide) hm')

/-- Arch-free `QbeCallSpec` for `bssl_sha384_oneshot` (live 208B `SHA512_CTX`). -/
public theorem bsslSha384Oneshot_callSpec :
    QbeCallSpec boringSha384Unit "bssl_sha384_oneshot" bsslSha384OneshotAbi
      bsslSha384OneshotDom sha384HashPost := by
  refine ⟨bsslSha384OneshotFn.body, by simp [boringSha384Unit, boringSha384Mod, boringSha384Fns,
    bsslSha384OneshotFn, nativeSig, bsslSha384OneshotAbi, NativeAbi.ofArgs], rfl,
    fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : bsslSha384OneshotAbi.guardDom (fun ins => decide ((ins.toList.map List.length).sum +
      bsslSha384OneshotAbi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + (48 + bsslSha384OneshotWorkBytes) ≤
      maxNativeArenaBytes := by
    simpa [bsslSha384OneshotAbi, NativeAbi.ofArgs] using
      of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, bsslSha384OneshotAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen2 : scrBufs.length = 2 := by
    simpa [bsslSha384OneshotAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | ⟨⟨pWk, bWk⟩, _ | _⟩⟩
    · simp at hscrLen2
    · simp at hscrLen2
    · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hOut : bOut = List.replicate 48 0 := hscrEq 0 (by decide)
      have hWk : bWk = List.replicate bsslSha384OneshotWorkBytes 0 := hscrEq 1 (by decide)
      have h1 := blist_len0_le_sum (xs := ins.toList) (by rw [Array.length_toList]; omega)
      obtain ⟨hbv, hok⟩ := bbv_len_of_le_arena b0 (by
        rw [hb0]; change (ins.toList[0]'(by rw [Array.length_toList]; omega)).length ≤ _; omega)
      have hm0 : (Eq ((List.replicate 48 0).At pOut) ⋆ (Eq ((List.replicate
          bsslSha384OneshotWorkBytes 0).At pWk) ⋆ (Eq (b0.At p0) ⋆ arenaMem inRest))) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp, hOut, hWk] at hm; exact sep_ac hm
      have hr2 := bsep_rep_to_region (sep_ac (bsep_rep_to_region hm0) :
        (Eq ((List.replicate bsslSha384OneshotWorkBytes 0).At pWk) ⋆
          (region pOut 48 ⋆ Eq (b0.At p0) ⋆ arenaMem inRest)) m)
      refine (boringSha384Mod_ok.2 (boringSha384Mod.fns.take 21) bsslSha384OneshotFn
        (boringSha384Mod.fns.drop 22) rfl).2.2 _ m _ _ (boringSha384Env_has_oneshot _ m _ _ ?_)
      dsimp only [bsslSha384OneshotAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, bsslSha384OneshotSpec]
      rw [ite_eq_left hok]
      refine ⟨b0, arenaMem inRest, hbv.symm, sep_ac hr2, fun m' hmOut => ?_⟩
      have hlen : (sha384 b0).length = 48 := sha384_length b0
      rw [sep_assoc, sep_assoc] at hmOut
      exact ⟨#[sha384 b0], barenaReads_first2 hlen hmOut, rfl, rfl, hlen, fun _ => by simp [hb0]⟩
    · simp at hscrLen2

/-- Arch-free `QbeCallSpec` for BoringSSL `bssl_hkdf_extract_sha384` (`secret` before `salt`). -/
public theorem bsslHkdfExtractSha384_callSpec :
    QbeCallSpec boringSha384Unit "bssl_hkdf_extract_sha384" bsslHkdfExtractSha384Abi
      bsslHkdfExtractSha384Dom bsslHkdfExtractSha384Post := by
  refine ⟨bsslHkdfExtractSha384Fn.body, by simp [boringSha384Unit, boringSha384Mod, boringSha384Fns,
    bsslHkdfExtractSha384Fn, nativeSig, bsslHkdfExtractSha384Abi, NativeAbi.ofArgs], rfl,
    fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : bsslHkdfExtractSha384Abi.guardDom (fun ins => decide ((ins.toList.map
      List.length).sum + bsslHkdfExtractSha384Abi.scratch.toList.sum ≤ maxNativeArenaBytes))
      ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + (48 + hmacSha384WorkBytes + 8) ≤
      maxNativeArenaBytes := by
    simpa [bsslHkdfExtractSha384Abi, NativeAbi.ofArgs] using
      of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hins2 : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, bsslHkdfExtractSha384Abi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen2 : scrBufs.length = 2 := by
    simpa [bsslHkdfExtractSha384Abi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | ⟨⟨pLen, bLen⟩, _ | _⟩⟩
    · simp at hscrLen2
    · simp at hscrLen2
    · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
      have hOut : bOut = List.replicate (48 + hmacSha384WorkBytes) 0 := hscrEq 0 (by decide)
      have hLen : bLen = List.replicate 8 0 := hscrEq 1 (by decide)
      have h2 := blist_len01_le_sum (xs := ins.toList) (by rw [Array.length_toList]; omega)
      obtain ⟨hbv0, hok0⟩ := bbv_len_of_le_arena b0 (by
        rw [hb0]; change (ins.toList[0]'(by rw [Array.length_toList]; omega)).length ≤ _; omega)
      obtain ⟨hbv1, hok1⟩ := bbv_len_of_le_arena b1 (by
        rw [hb1]; change (ins.toList[1]'(by rw [Array.length_toList]; omega)).length ≤ _; omega)
      have hm0 : (Eq ((List.replicate (48 + hmacSha384WorkBytes) 0).At pOut) ⋆
          (Eq ((List.replicate 8 0).At pLen) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆
            arenaMem inRest))) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp, hOut, hLen] at hm; exact sep_ac hm
      have hr2 := bsep_rep_to_region (sep_ac (bsep_rep_to_region hm0) :
        (Eq ((List.replicate 8 0).At pLen) ⋆ (region pOut (48 + hmacSha384WorkBytes) ⋆
          Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m)
      refine (boringSha384Mod_ok.2 (boringSha384Mod.fns.take 22) bsslHkdfExtractSha384Fn
        (boringSha384Mod.fns.drop 23) rfl).2.2 _ m _ _ (boringSha384Env_has_extract _ m _ _ ?_)
      dsimp only [bsslHkdfExtractSha384Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        bsslHkdfExtractSha384Spec]
      rw [ite_eq_left ⟨hok1, hok0⟩]
      by_cases hpLen : pLen = 0#64
      · simp only [hpLen, ↓reduceIte]
        have hmEmp : (emp ⋆ (region pOut (48 + hmacSha384WorkBytes) ⋆ bytes p0 b0 ⋆
            bytes p1 b1 ⋆ (region pLen 8 ⋆ arenaMem inRest))) m := by
          rw [sep_comm, sep_emp]; exact sep_ac hr2
        refine ⟨b0, b1, region pLen 8 ⋆ arenaMem inRest, hbv0.symm, hbv1.symm, sep_ac hmEmp,
          fun m' hmOut => ?_⟩
        have hlen : (hkdfExtractSha384 b1 b0).length = 48 := hkdfExtractSha384_length b1 b0
        rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc] at hmOut
        exact ⟨#[hkdfExtractSha384 b1 b0], barenaReads_first2 hlen hmOut, rfl, rfl, hlen,
          fun _ => by simp [hb0, hb1]⟩
      · simp only [hpLen, ↓reduceIte]
        refine ⟨b0, b1, arenaMem inRest, hbv0.symm, hbv1.symm, sep_ac hr2, fun m' hmOut => ?_⟩
        have hlen : (hkdfExtractSha384 b1 b0).length = 48 := hkdfExtractSha384_length b1 b0
        rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc] at hmOut
        exact ⟨#[hkdfExtractSha384 b1 b0], barenaReads_first2 hlen hmOut, rfl, rfl, hlen,
          fun _ => by simp [hb0, hb1]⟩
    · simp at hscrLen2

/-- Arch-free `QbeCallSpec` for BoringSSL `bssl_hkdf_expand_sha384` (permits `prk_len < 48`). -/
public theorem bsslHkdfExpandSha384_callSpec (okmLen : Nat) :
    QbeCallSpec boringSha384Unit "bssl_hkdf_expand_sha384" (hkdfExpandSha384Abi okmLen)
      (hkdfExpandSha384Dom okmLen) (hkdfExpandSha384Post okmLen) := by
  refine ⟨bsslHkdfExpandSha384Fn.body, by simp [boringSha384Unit, boringSha384Mod, boringSha384Fns,
    bsslHkdfExpandSha384Fn, nativeSig, hkdfExpandSha384Abi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, hkdfExpandSha384Abi,
      NativeAbi.ofArgs], fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hsum : (ins.toList.map List.length).sum + (okmLen + hkdfExpandWorkBytes384) ≤
        maxNativeArenaBytes := by simpa [hkdfExpandSha384Abi, NativeAbi.ofArgs] using hex.1
    have hokmMax : okmLen ≤ hkdfMaxOkmBytes384 := hex.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins2 : 2 ≤ ins.size := by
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
        have h2 := blist_len01_le_sum (xs := ins.toList) (by rw [Array.length_toList]; omega)
        have hbvL : (UInt64.ofNat okmLen).toBitVec.toNat = okmLen := by
          change (BitVec.ofNat 64 okmLen).toNat = okmLen
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp [hkdfMaxOkmBytes384] at hokmMax; omega)]
        obtain ⟨hbv0, hok0⟩ := bbv_len_of_le_arena b0 (by
          rw [hb0]; change (ins.toList[0]'(by rw [Array.length_toList]; omega)).length ≤ _; omega)
        obtain ⟨hbv1, hok1⟩ := bbv_len_of_le_arena b1 (by
          rw [hb1]; change (ins.toList[1]'(by rw [Array.length_toList]; omega)).length ≤ _; omega)
        have hvExp : hkdfExpandValid384 (UInt64.ofNat okmLen).toBitVec
            (BitVec.ofNat 64 b0.length) (BitVec.ofNat 64 b1.length) :=
          ⟨hbvL.symm ▸ hokmMax, Nat.zero_le _, hok0, hok1⟩
        have hm0 : (Eq ((List.replicate (okmLen + hkdfExpandWorkBytes384) 0).At pOut) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp, hOut] at hm; exact sep_ac hm
        have hr1 := bsep_rep_to_region hm0
        dsimp only [boringSha384Unit, hkdfExpandSha384Abi, NativeAbi.ofArgs, nativeArgs,
          evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        refine (boringSha384Mod_ok.2 (boringSha384Mod.fns.take 23) bsslHkdfExpandSha384Fn
          (boringSha384Mod.fns.drop 24) rfl).2.2 _ m _ _ (boringSha384Env_has_expand _ m _ _ ?_)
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

@[expose] public def bsslSha384OneshotProc : NativeProc :=
  ⟨boringSha384Unit, "bssl_sha384_oneshot", bsslSha384OneshotAbi, bsslSha384OneshotDom,
    sha384HashPost, bsslSha384Oneshot_callSpec⟩

@[expose] public def bsslHkdfExtractSha384Proc : NativeProc :=
  ⟨boringSha384Unit, "bssl_hkdf_extract_sha384", bsslHkdfExtractSha384Abi,
    bsslHkdfExtractSha384Dom, bsslHkdfExtractSha384Post, bsslHkdfExtractSha384_callSpec⟩

@[expose] public def bsslHkdfExpandSha384Proc (okmLen : Nat) : NativeProc :=
  ⟨boringSha384Unit, "bssl_hkdf_expand_sha384", hkdfExpandSha384Abi okmLen,
    hkdfExpandSha384Dom okmLen, hkdfExpandSha384Post okmLen, bsslHkdfExpandSha384_callSpec okmLen⟩

/-! ## 3. Arch-Parametric `Realization` Soundness & Composition -/

public theorem bsslSha384Oneshot_realized_sound {sem : NativeSem}
    (R : Realization sem boringSha384Unit) (hfn : "bssl_sha384_oneshot" ∈ R.exports)
    {ins : NativeInputs} (hdom : bsslSha384OneshotDom ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem "bssl_sha384_oneshot" bsslSha384OneshotAbi ins obs) :
    sha384HashPost ins obs :=
  CodeImage.post_of_returns (R.lift hfn bsslSha384Oneshot_callSpec) hdom hrun

public theorem bsslHkdfExtractSha384_realized_sound {sem : NativeSem}
    (R : Realization sem boringSha384Unit) (hfn : "bssl_hkdf_extract_sha384" ∈ R.exports)
    {ins : NativeInputs} (hdom : bsslHkdfExtractSha384Dom ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem "bssl_hkdf_extract_sha384" bsslHkdfExtractSha384Abi ins obs) :
    bsslHkdfExtractSha384Post ins obs :=
  CodeImage.post_of_returns (R.lift hfn bsslHkdfExtractSha384_callSpec) hdom hrun

public theorem bsslHkdfExpandSha384_realized_sound {sem : NativeSem}
    (R : Realization sem boringSha384Unit) (okmLen : Nat)
    (hfn : "bssl_hkdf_expand_sha384" ∈ R.exports) {ins : NativeInputs}
    (hdom : hkdfExpandSha384Dom okmLen ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem "bssl_hkdf_expand_sha384" (hkdfExpandSha384Abi okmLen) ins obs) :
    hkdfExpandSha384Post okmLen ins obs :=
  CodeImage.post_of_returns (R.lift hfn (bsslHkdfExpandSha384_callSpec okmLen)) hdom hrun

/-- Arch-parametric BoringSSL `HKDF_extract(secret, salt)` -> `HKDF_expand(prk, info, okmLen)`
composition (note BoringSSL's `(secret, salt)` argument order!). -/
public theorem realization_bssl_hkdf_extract_expand384 {sem₁ sem₂ : NativeSem}
    (R₁ : Realization sem₁ boringSha384Unit) (R₂ : Realization sem₂ boringSha384Unit)
    (hExp₁ : "bssl_hkdf_extract_sha384" ∈ R₁.exports)
    (hExp₂ : "bssl_hkdf_expand_sha384" ∈ R₂.exports)
    {secret salt info : List UInt8} {okmLen : Nat} {obsExt obsExp : NativeObs}
    (hdomExt : bsslHkdfExtractSha384Dom #[secret, salt] = true)
    (hrunExt : R₁.image.Returns sem₁ "bssl_hkdf_extract_sha384" bsslHkdfExtractSha384Abi
      #[secret, salt] obsExt)
    (hdomExp : hkdfExpandSha384Dom okmLen #[obsExt.outs[0]!, info] = true)
    (hrunExp : R₂.image.Returns sem₂ "bssl_hkdf_expand_sha384"
      (hkdfExpandSha384Abi okmLen) #[obsExt.outs[0]!, info] obsExp) :
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hkdfExtractSha384 salt secret ∧
    obsExp.outs[0]! = hkdfSha384 salt secret info okmLen := by
  have hp1 := bsslHkdfExtractSha384_realized_sound R₁ hExp₁ hdomExt hrunExt
  have hp2 := bsslHkdfExpandSha384_realized_sound R₂ okmLen hExp₂ hdomExp hrunExp
  have ho1 : obsExt.outs[0]! = hkdfExtractSha384 salt secret := hp1.2.2.2 (by simp)
  have ho2 : obsExp.outs[0]! = hkdfSha384 salt secret info okmLen := by
    rw [hp2.2.2.2 (by simp), ho1]; rfl
  exact ⟨hp1.1, hp2.1, ho1, ho2⟩

#assert_std3 boringSha384Unit
#assert_std3 bsslSha384Oneshot_callSpec
#assert_std3 bsslHkdfExtractSha384_callSpec
#assert_std3 bsslHkdfExpandSha384_callSpec
#assert_std3 bsslSha384OneshotProc
#assert_std3 bsslHkdfExtractSha384Proc
#assert_std3 bsslHkdfExpandSha384Proc
#assert_std3 bsslSha384Oneshot_realized_sound
#assert_std3 bsslHkdfExtractSha384_realized_sound
#assert_std3 bsslHkdfExpandSha384_realized_sound
#assert_std3 realization_bssl_hkdf_extract_expand384

end LeanQbe.T.Examples.Crypto.Sha384
