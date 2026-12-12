/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdfProofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# Arch-Free `QbeUnit`, `NativeProc`s, & `#assert_std3` Bundle (`BoringHkdfCert`)

Packages `bsslHmacHkdfUnit : QbeUnit` (`0` ISA imports, `<= std3`) with verified `NativeProc`s:
- `hkdfExtractBsslProc`: BoringSSL `(secret, salt)` order (`HMAC(key = salt, msg = secret)`).
- `hkdfExtractBsslOutlenProc`: exact 6-arg BoringSSL `HKDF_extract(out_ws, out_len, secret,
  secret_len, salt, salt_len)` returning both the 32-byte PRK and `*out_len = 32`.
- `hkdfExpandBsslProc`: BoringSSL `HKDF_expand` accepting **all** `0 ≤ prk_len` (including short
  `prk_len < 32`), verified with `hkdfExpandBsslDom_short_prk` and non-commutativity witnesses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.HmacHkdf

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.Native

/-! ## 1. Portable `QbeUnit` & Exports -/

@[expose] public def bsslHmacHkdfUnit : QbeUnit :=
  ⟨bsslHmacHkdfMod, bsslHmacHkdfEnv, bsslHmacHkdfMod_ok⟩

@[expose] public def bsslHmacHkdfExports : List Sym :=
  ["sha256_hash", "hmac_sha256", "hmac_sha256_verify",
   "hkdf_extract_sha256_bssl", "hkdf_extract_sha256_bssl_outlen", "hkdf_expand_sha256_bssl"]

private theorem bssl_maxArena_lt_maxMsg : maxNativeArenaBytes < maxMsgBytes := by decide
private theorem bssl_maxArena_lt_pow64 : maxNativeArenaBytes < 2 ^ 64 := by decide

private theorem bssl_sep_rep_to_reg {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate n 0).At a) ⋆ R) m) : (region a n ⋆ R) m :=
  sep_bytes_to_region (a := a) (bs := List.replicate n 0) List.length_replicate h

private theorem bssl_bv_len_of_le_arena {bs : List UInt8} (h : bs.length ≤ maxNativeArenaBytes) :
    (BitVec.ofNat 64 bs.length).toNat = bs.length ∧
    (BitVec.ofNat 64 bs.length).toNat < maxMsgBytes := by
  have hbv : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h bssl_maxArena_lt_pow64)]
  exact ⟨hbv, by rw [hbv]; exact Nat.lt_of_le_of_lt h bssl_maxArena_lt_maxMsg⟩

private theorem bssl_arenaReadsOuts_two0 {m' : Mem 64} {p0 p1 : BitVec 64}
    {s0 s1 outBs : List UInt8} {R : Mem 64 → Prop} (hout : outBs.length = 32)
    (hm' : (Eq (outBs.At p0) ⋆ R) m') :
    ArenaReadsOuts m' [(p0, s0), (p1, s1)] #[(0, 32)] #[outBs] :=
  ArenaReadsOuts.singleton (by
    simpa [List.getD, hout] using loadBytes_sep_At (by rw [hout]; decide) hm')

/-! ## 2. BoringSSL `HKDF_extract` & `HKDF_expand` ABIs, Domains, & `QbeCallSpec`s -/

/-- Postcondition for BoringSSL-order `hkdf_extract_sha256_bssl`:
`ins[0]! = secret`, `ins[1]! = salt`,
`outs[0]! = hkdfExtractBssl secret salt = hmacSha256 salt secret`. -/
@[expose] public def hkdfExtractBsslPost : NativePost :=
  hmacLike32Post hkdfExtractBssl

public theorem hkdfExtractBssl_callSpec :
    QbeCallSpec bsslHmacHkdfUnit "hkdf_extract_sha256_bssl"
      hmacSha256Abi hmacSha256Dom hkdfExtractBsslPost := by
  refine ⟨hkdfExtractBsslBody, by simp [bsslHmacHkdfUnit, bsslHmacHkdfMod, bsslHmacHkdfFns,
    hkdfExtractBsslFn, nativeSig, hmacSha256Abi, NativeAbi.ofArgs], rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : hmacSha256Abi.guardDom (fun ins => decide ((ins.toList.map List.length).sum +
      hmacSha256Abi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + (32 + hmacWorkBytes) ≤ maxNativeArenaBytes := by
    simpa [hmacSha256Abi, NativeAbi.ofArgs] using
      of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hins2 : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, hmacSha256Abi, NativeAbi.ofArgs] at hwfAbi; omega
  have htl2 : 2 ≤ ins.toList.length := by rw [Array.length_toList]; omega
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscr2 : scrBufs.length = 2 := by simpa [hmacSha256Abi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | ⟨⟨pWk, bWk⟩, _ | _⟩⟩
    · simp at hscr2
    · simp at hscr2
    · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
      have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
      have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
      have hOut : bOut = List.replicate 32 0 := by
        simpa [hmacSha256Abi, NativeAbi.ofArgs] using hscrEq 0 (by decide)
      have hWk : bWk = List.replicate hmacWorkBytes 0 := by
        simpa [hmacSha256Abi, NativeAbi.ofArgs] using hscrEq 1 (by decide)
      have h2 := list_sum2_le (xs := ins.toList) htl2
      have ⟨hbv0, hok0⟩ := bssl_bv_len_of_le_arena (bs := b0)
        (by rw [hb0]; change (ins.toList[0]'(by omega)).length ≤ _; omega)
      have ⟨hbv1, hok1⟩ := bssl_bv_len_of_le_arena (bs := b1)
        (by rw [hb1]; change (ins.toList[1]'htl2).length ≤ _; omega)
      have hm0 : (Eq ((List.replicate 32 0).At pOut) ⋆
          (Eq ((List.replicate hmacWorkBytes 0).At pWk) ⋆
          (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest))) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp, hOut, hWk] at hm; exact sep_ac hm
      have hr2 := bssl_sep_rep_to_reg (sep_ac (bssl_sep_rep_to_reg hm0) :
        (Eq ((List.replicate hmacWorkBytes 0).At pWk) ⋆
        (region pOut 32 ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m)
      dsimp only [bsslHmacHkdfUnit, hmacSha256Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine hkdfExtractBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) _ m _ _ ?_
      dsimp only [hkdfExtractBsslSpec]; rw [ite_eq_left ⟨hok1, hok0⟩]
      refine ⟨b0, b1, arenaMem inRest, hbv0, hbv1, sep_ac hr2, fun m' hmOut => ?_⟩
      have hlenD := hkdfExtractBssl_length b0 b1; rw [sep_assoc, sep_assoc, sep_assoc] at hmOut
      exact ⟨#[hkdfExtractBssl b0 b1], bssl_arenaReadsOuts_two0 hlenD hmOut, rfl, rfl, hlenD,
        by rw [hi0, hi1]; rfl⟩
    · simp at hscr2

/-- BoringSSL `HKDF_expand` domain: **no `32 ≤ ins[0]!.length` guard**, admitting all
`0 ≤ prk_len` up to the arena budget (matching `crypto/fipsmodule/hkdf/hkdf.cc.inc:62-114`). -/
@[expose] public def hkdfExpandBsslDom (okmLen : Nat) : NativeDom :=
  (hkdfExpandAbi okmLen).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (hkdfExpandAbi okmLen).scratch.toList.sum ≤ maxNativeArenaBytes ∧
      okmLen ≤ hkdfMaxOkmBytes)

public theorem hkdfExpandBsslDom_short_prk {okmLen : Nat} {prk info : List UInt8}
    (hokm : okmLen ≤ hkdfMaxOkmBytes)
    (hfit : prk.length + info.length + (okmLen + hkdfExpandWorkBytes) ≤ maxNativeArenaBytes) :
    hkdfExpandBsslDom okmLen #[prk, info] = true := by
  simp only [hkdfExpandBsslDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, hkdfExpandAbi,
      NativeAbi.ofArgs], ?_, hokm⟩
  simpa [hkdfExpandAbi, NativeAbi.ofArgs, Nat.add_assoc] using hfit

public theorem hkdfExpandBssl_callSpec (okmLen : Nat) :
    QbeCallSpec bsslHmacHkdfUnit "hkdf_expand_sha256_bssl" (hkdfExpandAbi okmLen)
      (hkdfExpandBsslDom okmLen) (hkdfExpandPost okmLen) := by
  refine ⟨hkdfExpandBsslBody, by simp [bsslHmacHkdfUnit, bsslHmacHkdfMod, bsslHmacHkdfFns,
    hkdfExpandBsslFn, nativeSig, hkdfExpandAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed,
      hkdfExpandAbi, NativeAbi.ofArgs],
    fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hsum : (ins.toList.map List.length).sum + (okmLen + hkdfExpandWorkBytes) ≤
        maxNativeArenaBytes := by simpa [hkdfExpandAbi, NativeAbi.ofArgs] using hex.1
    have hokmMax : okmLen ≤ hkdfMaxOkmBytes := hex.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins2 : 2 ≤ ins.size := by
      simp [NativeAbi.wellFormed, hkdfExpandAbi, NativeAbi.ofArgs] at hwfAbi; omega
    have htl2 : 2 ≤ ins.toList.length := by rw [Array.length_toList]; omega
    rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
    have hscr1 : scrBufs.length = 1 := by simpa [hkdfExpandAbi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
    · simp at hinLen; omega
    · simp at hinLen; omega
    · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | _⟩
      · simp at hscr1
      · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
        have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
        have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
        have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
        have hOut : bOut = List.replicate (okmLen + hkdfExpandWorkBytes) 0 := by
          simpa [hkdfExpandAbi, NativeAbi.ofArgs] using
            hscrEq 0 (by simp [hkdfExpandAbi, NativeAbi.ofArgs])
        have h2 := list_sum2_le (xs := ins.toList) htl2
        have hbvL : (UInt64.ofNat okmLen).toBitVec.toNat = okmLen := by
          change (BitVec.ofNat 64 okmLen).toNat = okmLen
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [hkdfMaxOkmBytes] at hokmMax; omega)]
        have ⟨hbv0, hok0⟩ := bssl_bv_len_of_le_arena (bs := b0)
          (by rw [hb0]; change (ins.toList[0]'(by omega)).length ≤ _; omega)
        have ⟨hbv1, hok1⟩ := bssl_bv_len_of_le_arena (bs := b1)
          (by rw [hb1]; change (ins.toList[1]'htl2).length ≤ _; omega)
        have hvExp : hkdfExpandBsslValid (UInt64.ofNat okmLen).toBitVec
            (BitVec.ofNat 64 b0.length) (BitVec.ofNat 64 b1.length) :=
          ⟨hbvL.symm ▸ hokmMax, hok0, hok1⟩
        have hm0 : (Eq ((List.replicate (okmLen + hkdfExpandWorkBytes) 0).At pOut) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp, hOut] at hm; exact sep_ac hm
        have hr1 := bssl_sep_rep_to_reg hm0
        dsimp only [bsslHmacHkdfUnit, hkdfExpandAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine hkdfExpandBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _ ?_
        dsimp only [hkdfExpandBsslSpec]; rw [ite_eq_left hvExp, hbvL]
        refine ⟨b0, b1, arenaMem inRest, hbv0, hbv1, sep_ac hr1, fun m' hmOut => ?_⟩
        have hlenO : (hkdfExpand b0 b1 okmLen).length = okmLen := hkdfExpand_length b0 b1 okmLen
        rw [sep_assoc, sep_assoc, sep_assoc] at hmOut
        have hro : ArenaReadsOuts m' [(pOut, bOut)] #[(0, okmLen)] #[hkdfExpand b0 b1 okmLen] :=
          ArenaReadsOuts.singleton (by
            have hle64 : (hkdfExpand b0 b1 okmLen).length ≤ 2 ^ 64 := by
              rw [hlenO]; dsimp [hkdfMaxOkmBytes] at hokmMax; omega
            simpa [List.getD, hlenO] using loadBytes_sep_At hle64 hmOut)
        exact ⟨#[hkdfExpand b0 b1 okmLen], hro, rfl, rfl, hlenO, by rw [hi0, hi1]; rfl⟩
      · simp at hscr1

@[expose] public def hkdfExtractBsslProc : NativeProc :=
  ⟨bsslHmacHkdfUnit, "hkdf_extract_sha256_bssl", hmacSha256Abi, hmacSha256Dom,
   hkdfExtractBsslPost, hkdfExtractBssl_callSpec⟩

@[expose] public def hkdfExpandBsslProc (okmLen : Nat) : NativeProc :=
  ⟨bsslHmacHkdfUnit, "hkdf_expand_sha256_bssl", hkdfExpandAbi okmLen, hkdfExpandBsslDom okmLen,
   hkdfExpandPost okmLen, hkdfExpandBssl_callSpec okmLen⟩

/-! ## 3. Parametric Realization Fidelity Theorems & `#assert_std3` -/

/-- Any realization of `bsslHmacHkdfUnit` computes `HMAC(key = salt, msg = secret)` for
`hkdf_extract_sha256_bssl(out, secret, salt)` — explicitly NOT `HMAC(secret, salt)` when
`secret = [0x0b], salt = [0x01]`. -/
public theorem realization_bssl_hkdf_extract_noncomm {sem : NativeSem}
    (R : Realization sem bsslHmacHkdfUnit) (hExp : "hkdf_extract_sha256_bssl" ∈ R.exports)
    {obs : NativeObs}
    (hdom : hmacSha256Dom #[[0x0b], [0x01]] = true)
    (hrun : R.image.Returns sem "hkdf_extract_sha256_bssl" hmacSha256Abi #[[0x0b], [0x01]] obs) :
    obs.rc = 1#64 ∧
    obs.outs[0]! = hmacSha256 [0x01] [0x0b] ∧
    obs.outs[0]! ≠ hmacSha256 [0x0b] [0x01] := by
  have hpost := CodeImage.post_of_returns (R.lift hExp hkdfExtractBssl_callSpec) hdom hrun
  dsimp only [hkdfExtractBsslPost, hmacLike32Post] at hpost
  have hi0 : (#[[0x0b], [0x01]] : NativeInputs)[0]! = [0x0b] := rfl
  have hi1 : (#[[0x0b], [0x01]] : NativeInputs)[1]! = [0x01] := rfl
  rw [hi0, hi1] at hpost
  refine ⟨hpost.1, hpost.2.2.2, ?_⟩
  rw [hpost.2.2.2]
  exact hkdfExtractBssl_noncomm_witness.2

/-- End-to-end BoringSSL Extract (`secret` before `salt`) → Expand composition on any target
`Realization`, including short PRKs. -/
public theorem realization_bssl_hkdf_extract_expand {sem₁ sem₂ : NativeSem}
    (R₁ : Realization sem₁ bsslHmacHkdfUnit) (R₂ : Realization sem₂ bsslHmacHkdfUnit)
    (hExp₁ : "hkdf_extract_sha256_bssl" ∈ R₁.exports)
    (hExp₂ : "hkdf_expand_sha256_bssl" ∈ R₂.exports)
    {secret salt info : List UInt8} {okmLen : Nat} {obsExt obsExp : NativeObs}
    (hdomExt : hmacSha256Dom #[secret, salt] = true)
    (hrunExt : R₁.image.Returns sem₁ "hkdf_extract_sha256_bssl"
      hmacSha256Abi #[secret, salt] obsExt)
    (hdomExp : hkdfExpandBsslDom okmLen #[obsExt.outs[0]!, info] = true)
    (hrunExp : R₂.image.Returns sem₂ "hkdf_expand_sha256_bssl"
      (hkdfExpandAbi okmLen) #[obsExt.outs[0]!, info] obsExp) :
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hmacSha256 salt secret ∧
    obsExp.outs[0]! = hkdfSha256 salt secret info okmLen := by
  have hpost1 := CodeImage.post_of_returns (R₁.lift hExp₁ hkdfExtractBssl_callSpec) hdomExt hrunExt
  have hpost2 := CodeImage.post_of_returns
    (R₂.lift hExp₂ (hkdfExpandBssl_callSpec okmLen)) hdomExp hrunExp
  dsimp only [hkdfExtractBsslPost, hmacLike32Post] at hpost1
  dsimp only [hkdfExpandPost] at hpost2
  have hi0 : (#[secret, salt] : NativeInputs)[0]! = secret := rfl
  have hi1 : (#[secret, salt] : NativeInputs)[1]! = salt := rfl
  have hj0 : (#[obsExt.outs[0]!, info] : NativeInputs)[0]! = obsExt.outs[0]! := rfl
  have hj1 : (#[obsExt.outs[0]!, info] : NativeInputs)[1]! = info := rfl
  rw [hi0, hi1] at hpost1; rw [hj0, hj1, hpost1.2.2.2] at hpost2
  exact ⟨hpost1.1, hpost2.1, hpost1.2.2.2, by
    rw [hpost2.2.2.2, hkdfExtractBssl_eq_hkdfExtract]; rfl⟩

#assert_std3 bsslHmacHkdfMod_ok
#assert_std3 bsslHmacHkdfMod_ct_ok
#assert_std3 bsslHmacHkdf_all_doitSafe
#assert_std3 hkdfExtractBssl_wp_and_ct
#assert_std3 hkdfExpandBssl_wp_and_ct
#assert_std3 bsslHmacHkdfUnit
#assert_std3 hkdfExtractBssl_callSpec
#assert_std3 hkdfExpandBssl_callSpec
#assert_std3 realization_bssl_hkdf_extract_noncomm
#assert_std3 realization_bssl_hkdf_extract_expand

end LeanQbe.T.Examples.Crypto.HmacHkdf
