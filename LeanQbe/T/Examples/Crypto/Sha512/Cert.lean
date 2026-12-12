/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.ProofsExt
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas

/-!
# Arch-Free Verification & Portable Native Certificates (`Sha512.Cert`)

Zero `Amd64` / `Arm64` imports, `<= std3`, `0` sorry:
1. Closed 12-function `sha512Env` & `sha512Mod_ok : ModuleOk sha512Env sha512Mod`.
2. DOIT static safety (`sha512Mod.fns.all fnIsDoitSafe = true`) + conjunctive functional-WP &
   constant-time (`ObsSem.plain.prod ObsSem.ct`) certificates via `Func.wp_and_ct_conj`.
3. Fuel-free base-0 `FastInterp.Spec6At` & `Verified6.ofSpec` (`sha512Fi_verified6`) covering
   SHA-512 (`mode=0`), HMAC-SHA512 (`mode=1`), and HKDF-Extract (`mode=2`).
4. Portable `sha512Unit : QbeUnit`, C-ABI descriptors, byte-buffer `QbeCallSpec`s,
   `NativeProc`s (`sha512HashProc`, `hmacSha512Proc`, `hkdfExtractSha512Proc`), and arch-parametric
   `Realization` theorems (`#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.SemExt
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. Closed `sha512_fi_exec` Spec, `sha512Env`, & `ModuleOk` -/

/-- Reference digest selected by FastInterp header word `mode` (`0` = SHA-512, `1` = HMAC,
`2` = HKDF-Extract). -/
@[expose] public def fiModeDigest (mode : BitVec 64) (in1 in2 : List UInt8) : List UInt8 :=
  if mode = 0#64 then sha512 in1
  else if mode = 1#64 then hmacSha512 in1 in2
  else hkdfExtractSha512 in1 in2

public theorem fiModeDigest_length (mode : BitVec 64) (in1 in2 : List UInt8) :
    (fiModeDigest mode in1 in2).length = 64 := by
  dsimp only [fiModeDigest]
  split
  · exact sha512_length in1
  · split
    · exact sha512_length _
    · rw [hkdfExtractSha512_eq_hmacSha512]; exact sha512_length _

/-- Closed QBE specification for `sha512_fi_exec(p1, len1, p2, len2, po, n)`. -/
@[expose] public def sha512FiExecSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m Q _ =>
    ∃ (mode : BitVec 64) (in1 in2 : List UInt8) (R : Mem 64 → Prop),
      let hdr : FiHdr := ⟨UInt64.ofBitVec mode, 0⟩
      len1.toNat = 16 + in1.length ∧ len2.toNat = in2.length ∧
      16 + in1.length < 2 ^ 64 ∧ in1.length < maxMsgBytes ∧ in2.length < maxMsgBytes ∧
      fiMinOutBytes ≤ n.toNat ∧ (mode = 0#64 ∨ mode = 1#64 ∨ mode = 2#64) ∧
      (bytes p1 (hdr.encode ++ in1) ⋆ bytes p2 in2 ⋆ region po n.toNat ⋆ R) m ∧
      ∀ m', (bytes po (fiModeDigest mode in1 in2) ⋆ region (po + 64) (n.toNat - 64) ⋆
        bytes p1 (hdr.encode ++ in1) ⋆ bytes p2 in2 ⋆ R) m' → Q (1#64, ()) m'

private theorem fiExec_work_split (po : BitVec 64) (wSz nLen : Nat)
    (hw : 64 + wSz ≤ nLen) (hle : nLen ≤ 2 ^ 64) :
    region po nLen =
      (region po 64 ⋆ region (po + 64#64) wSz ⋆ region ((po + 64#64) + BitVec.ofNat 64 wSz)
        (nLen - 64 - wSz)) := by
  have h1 : region po (64 + (nLen - 64)) =
      region po 64 ⋆ region (po + 64#64) (nLen - 64) :=
    region_split (by omega)
  have h2 : region (po + 64#64) (wSz + (nLen - 64 - wSz)) =
      region (po + 64#64) wSz ⋆ region ((po + 64#64) + BitVec.ofNat 64 wSz)
        (nLen - 64 - wSz) :=
    region_split (by omega)
  rw [show 64 + (nLen - 64) = nLen by omega] at h1
  rw [show wSz + (nLen - 64 - wSz) = nLen - 64 by omega] at h2
  rw [h1, h2, ← sep_assoc]

private theorem fiExec_work_merge (po : BitVec 64) (wSz nLen : Nat) (R : Mem 64 → Prop)
    (m : Mem 64) (hw : 64 + wSz ≤ nLen) (hle : nLen ≤ 2 ^ 64)
    (hm : (region (po + 64#64) wSz ⋆ region ((po + 64#64) + BitVec.ofNat 64 wSz)
      (nLen - 64 - wSz) ⋆ R) m) :
    (region (po + 64) (nLen - 64) ⋆ R) m := by
  have hm' : ((region (po + 64#64) wSz ⋆ region ((po + 64#64) + BitVec.ofNat 64 wSz)
      (nLen - 64 - wSz)) ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  rw [← region_split (by omega), show wSz + (nLen - 64 - wSz) = nLen - 64 by omega] at hm'
  exact hm'

private theorem fiExec_call_hash {Γ : Env} (hHash : Γ.Has "sha512_hash" sha512HashSpec)
    (p1 p2 po : BitVec 64) (hdrBs in1 in2 : List UInt8) (nLen : Nat) (R : Mem 64 → Prop)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hHdr : hdrBs.length = 16)
    (h1 : in1.length < maxMsgBytes) (hn : fiMinOutBytes ≤ nLen) (hnle : nLen ≤ 2 ^ 64)
    (h1lt : in1.length < 2 ^ 64) (h1len : hdrBs.length + in1.length ≤ 2 ^ 64)
    (hm : (bytes p1 (hdrBs ++ in1) ⋆ bytes p2 in2 ⋆ region po nLen ⋆ R) m)
    (hQ : ∀ m', (bytes po (sha512 in1) ⋆ region (po + 64) (nLen - 64) ⋆
      bytes p1 (hdrBs ++ in1) ⋆ bytes p2 in2 ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (.call "sha512_hash" (as := [i64, i64, i64, i64]) (bs := [i64])
      (.var po, .var (p1 + 16#64), .var (BitVec.ofNat 64 in1.length), .var (po + 64#64), ())
      fun (r0, ()) => .ret (.var r0, ())) m := by
  have h1bv : (BitVec.ofNat 64 in1.length).toNat = in1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
  have hm_sp := hm
  rw [bytes_append_sep p1 hdrBs in1 h1len, hHdr, show BitVec.ofNat 64 16 = 16#64 from rfl,
    fiExec_work_split po hashWorkBytes nLen (by simp [hashWorkBytes, fiMinOutBytes] at *; omega)
      hnle] at hm_sp
  let Rcall := region ((po + 64#64) + BitVec.ofNat 64 hashWorkBytes)
    (nLen - 64 - hashWorkBytes) ⋆ bytes p1 hdrBs ⋆ bytes p2 in2 ⋆ R
  have hpre : sha512HashSpec (po, p1 + 16#64, BitVec.ofNat 64 in1.length, po + 64#64, ()) m
      (fun r m1 => r = (1#64, ()) ∧ (bytes po (sha512 in1) ⋆ bytes (p1 + 16#64) in1 ⋆
        region (po + 64#64) hashWorkBytes ⋆ Rcall) m1) (fun _ _ _ _ => False) := by
    dsimp only [sha512HashSpec]; rw [ite_eq_left (by rw [h1bv]; exact h1)]
    exact ⟨in1, Rcall, h1bv.symm, by dsimp only [Rcall]; exact sep_cast hm_sp (by ac_rfl),
      fun _ h => ⟨rfl, h⟩⟩
  refine wp_call_has hHash _ hpre ?_
  rintro _ m1 ⟨rfl, hm1⟩
  t_wp_unfold
  have hm1' : (region (po + 64#64) hashWorkBytes ⋆ region ((po + 64#64) + BitVec.ofNat 64
      hashWorkBytes) (nLen - 64 - hashWorkBytes) ⋆ (bytes po (sha512 in1) ⋆ bytes p1 hdrBs ⋆
      bytes (p1 + 16#64) in1 ⋆ bytes p2 in2 ⋆ R)) m1 := by
    dsimp only [Rcall] at hm1; exact sep_cast hm1 (by ac_rfl)
  have hm1_w := fiExec_work_merge po hashWorkBytes nLen
    (bytes po (sha512 in1) ⋆ bytes p1 hdrBs ⋆ bytes (p1 + 16#64) in1 ⋆ bytes p2 in2 ⋆ R) m1
    (by simp [hashWorkBytes, fiMinOutBytes] at *; omega) hnle hm1'
  have hm1_p : (bytes po (sha512 in1) ⋆ region (po + 64) (nLen - 64) ⋆
      (bytes p1 hdrBs ⋆ bytes (p1 + 16#64) in1) ⋆ bytes p2 in2 ⋆ R) m1 :=
    sep_cast hm1_w (by ac_rfl)
  rw [← hHdr, ← bytes_append_sep p1 hdrBs in1 h1len] at hm1_p
  exact hQ m1 (sep_cast hm1_p (by ac_rfl))

public abbrev hmacLikeSpec (fn : List UInt8 → List UInt8 → List UInt8) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, k, kl, msg, ml, wk, ()) m Q _ =>
    if kl.toNat < maxMsgBytes ∧ ml.toNat < maxMsgBytes then
      ∃ kbs mbs R, kbs.length = kl.toNat ∧ mbs.length = ml.toNat ∧
        (region out 64 ⋆ bytes k kbs ⋆ bytes msg mbs ⋆ region wk hmacWorkBytes ⋆ R) m ∧
        ∀ m', (bytes out (fn kbs mbs) ⋆ bytes k kbs ⋆ bytes msg mbs ⋆
          region wk hmacWorkBytes ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem fiExec_call_hmacLike {Γ : Env} {callee : Sym}
    {specFn : List UInt8 → List UInt8 → List UInt8}
    (hCallee : Γ.Has callee (hmacLikeSpec specFn))
    (p1 p2 po : BitVec 64) (hdrBs in1 in2 : List UInt8) (nLen : Nat) (R : Mem 64 → Prop)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hHdr : hdrBs.length = 16)
    (h1 : in1.length < maxMsgBytes) (h2 : in2.length < maxMsgBytes)
    (hn : fiMinOutBytes ≤ nLen) (hnle : nLen ≤ 2 ^ 64)
    (h1lt : in1.length < 2 ^ 64) (h2lt : in2.length < 2 ^ 64)
    (h1len : hdrBs.length + in1.length ≤ 2 ^ 64)
    (hm : (bytes p1 (hdrBs ++ in1) ⋆ bytes p2 in2 ⋆ region po nLen ⋆ R) m)
    (hQ : ∀ m', (bytes po (specFn in1 in2) ⋆ region (po + 64) (nLen - 64) ⋆
      bytes p1 (hdrBs ++ in1) ⋆ bytes p2 in2 ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (.call callee (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (.var po, .var (p1 + 16#64), .var (BitVec.ofNat 64 in1.length), .var p2,
        .var (BitVec.ofNat 64 in2.length), .var (po + 64#64), ())
      fun (r, ()) => .ret (.var r, ())) m := by
  have h1bv : (BitVec.ofNat 64 in1.length).toNat = in1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
  have h2bv : (BitVec.ofNat 64 in2.length).toNat = in2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt]
  have hm_sp := hm
  rw [bytes_append_sep p1 hdrBs in1 h1len, hHdr, show BitVec.ofNat 64 16 = 16#64 from rfl,
    fiExec_work_split po hmacWorkBytes nLen (by simp [hmacWorkBytes, fiMinOutBytes] at *; omega)
      hnle] at hm_sp
  let Rcall := region ((po + 64#64) + BitVec.ofNat 64 hmacWorkBytes)
    (nLen - 64 - hmacWorkBytes) ⋆ bytes p1 hdrBs ⋆ R
  have hpre : hmacLikeSpec specFn (po, p1 + 16#64, BitVec.ofNat 64 in1.length, p2,
        BitVec.ofNat 64 in2.length, po + 64#64, ()) m
      (fun r m1 => r = (1#64, ()) ∧ (bytes po (specFn in1 in2) ⋆ bytes (p1 + 16#64) in1 ⋆
        bytes p2 in2 ⋆ region (po + 64#64) hmacWorkBytes ⋆ Rcall) m1) (fun _ _ _ _ => False) := by
    dsimp only [hmacLikeSpec]
    rw [ite_eq_left ⟨by rw [h1bv]; exact h1, by rw [h2bv]; exact h2⟩]
    exact ⟨in1, in2, Rcall, h1bv.symm, h2bv.symm,
      by dsimp only [Rcall]; exact sep_cast hm_sp (by ac_rfl), fun _ h => ⟨rfl, h⟩⟩
  refine wp_call_has hCallee _ hpre ?_
  rintro _ m1 ⟨rfl, hm1⟩
  t_wp_unfold
  have hm1' : (region (po + 64#64) hmacWorkBytes ⋆ region ((po + 64#64) + BitVec.ofNat 64
      hmacWorkBytes) (nLen - 64 - hmacWorkBytes) ⋆ (bytes po (specFn in1 in2) ⋆ bytes p1 hdrBs ⋆
      bytes (p1 + 16#64) in1 ⋆ bytes p2 in2 ⋆ R)) m1 := by
    dsimp only [Rcall] at hm1; exact sep_cast hm1 (by ac_rfl)
  have hm1_w := fiExec_work_merge po hmacWorkBytes nLen
    (bytes po (specFn in1 in2) ⋆ bytes p1 hdrBs ⋆ bytes (p1 + 16#64) in1 ⋆ bytes p2 in2 ⋆ R) m1
    (by simp [hmacWorkBytes, fiMinOutBytes] at *; omega) hnle hm1'
  have hm1_p : (bytes po (specFn in1 in2) ⋆ region (po + 64) (nLen - 64) ⋆
      (bytes p1 hdrBs ⋆ bytes (p1 + 16#64) in1) ⋆ bytes p2 in2 ⋆ R) m1 :=
    sep_cast hm1_w (by ac_rfl)
  rw [← hHdr, ← bytes_append_sep p1 hdrBs in1 h1len] at hm1_p
  exact hQ m1 (sep_cast hm1_p (by ac_rfl))

public theorem sha512FiExec_wp {Γ : Env}
    (hHash : Γ.Has "sha512_hash" sha512HashSpec)
    (hHmac : Γ.Has "hmac_sha512" hmacSha512Spec)
    (hHkdf : Γ.Has "hkdf_extract_sha512" hkdfExtractSha512Spec) :
    ∀ xs m Q X, sha512FiExecSpec xs m Q X → Func.wp Γ sha512FiExecFn.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
    ⟨mode, in1, in2, R, hlen1, hlen2, hlen1_64, h1, h2, hn, hmode, hm, hQ⟩
  let hdr : FiHdr := ⟨UInt64.ofBitVec mode, 0⟩
  have hHdr : hdr.encode.length = 16 := FiHdr.encode_length hdr
  have h1lt : in1.length < 2 ^ 64 := by omega
  have h2lt : in2.length < 2 ^ 64 := by omega
  have h1len : hdr.encode.length + in1.length ≤ 2 ^ 64 := by rw [hHdr]; omega
  have hlen1_bytes : (hdr.encode ++ in1).length ≤ 2 ^ 64 := by
    rw [List.length_append, hHdr]; omega
  have hult1 : BitVec.ult len1 16 = false := by
    simp only [BitVec.ult, hlen1, show (16 : BitVec 64).toNat = 16 by decide,
      decide_eq_false_iff_not]; omega
  have hultN : BitVec.ult n (BitVec.ofNat 64 fiMinOutBytes) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : fiMinOutBytes < 2 ^ 64), decide_eq_false_iff_not]
    have : fiMinOutBytes ≤ n.toNat := hn; omega
  have hld : loadVal m i64 p1 = some mode := by
    have hl := loadVal_fiHdr_p0 (base := p1) (h := hdr) (xs := in1)
      (R := bytes p2 in2 ⋆ region po n.toNat ⋆ R) hlen1_bytes (sep_cast hm (by ac_rfl))
    simpa [hdr] using hl
  have hsub : len1 - 16 = BitVec.ofNat 64 in1.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, hlen1, show (16 : BitVec 64).toNat = 16 by decide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
    omega
  have hlen2_eq : len2 = BitVec.ofNat 64 in2.length := by
    apply BitVec.eq_of_toNat_eq; rw [hlen2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt]
  have hHmac' : Γ.Has "hmac_sha512" (hmacLikeSpec hmacSha512) := hHmac
  have hHkdf' : Γ.Has "hkdf_extract_sha512" (hmacLikeSpec hkdfExtractSha512) := hHkdf
  dsimp only [Func.wp, sha512FiExecFn]; t_wp_unfold
  rw [hult1]; refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
  rw [hultN]; refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
  refine ⟨mode, hld, ?_⟩
  rw [hsub, hlen2_eq]
  have hnle : n.toNat ≤ 2 ^ 64 := Nat.le_of_lt n.isLt
  rcases hmode with rfl | rfl | rfl
  · refine ⟨fun _ => ?_, fun hf => by contradiction⟩
    exact fiExec_call_hash hHash p1 p2 po hdr.encode in1 in2 n.toNat R m Q X hHdr h1 hn hnle h1lt
      h1len hm fun m' hm' => by simpa [fiModeDigest] using hQ m' hm'
  · refine ⟨fun ht => by contradiction, fun _ => ?_⟩
    refine ⟨fun _ => ?_, fun hf => by contradiction⟩
    exact fiExec_call_hmacLike hHmac' p1 p2 po hdr.encode in1 in2 n.toNat R m Q X hHdr h1 h2 hn
      hnle h1lt h2lt h1len hm fun m' hm' => by simpa [fiModeDigest] using hQ m' hm'
  · refine ⟨fun ht => by contradiction, fun _ => ?_⟩
    refine ⟨fun ht => by contradiction, fun _ => ?_⟩
    refine ⟨fun _ => ?_, fun hf => by contradiction⟩
    exact fiExec_call_hmacLike hHkdf' p1 p2 po hdr.encode in1 in2 n.toNat R m Q X hHdr h1 h2 hn
      hnle h1lt h2lt h1len hm fun m' hm' => by simpa [fiModeDigest] using hQ m' hm'

/-- Closed contract environment covering all 23 functions of `sha512Mod`. -/
@[expose] public def sha512Env : Env :=
  fun f as bs => match f, as, bs with
    | "sha512_init_k", [Ty.bits 64], [] => sha512InitKSpec
    | "sha512_init_iv", [Ty.bits 64], [] => sha512InitIvSpec
    | "sha512_store_be", [Ty.bits 64, Ty.bits 64], [] => sha512StoreBeSpec
    | "sha512_memzero", [Ty.bits 64, Ty.bits 64], [] => sha512MemzeroSpec
    | "sha512_copy_bytes", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha512CopyBytesSpec
    | "sha512_xor_pad128", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha512XorPad128Spec
    | "ct_eq64", [Ty.bits 64, Ty.bits 64], [Ty.bits 64] => ctEq64Spec
    | "sha512_compress_w", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressWSpec
    | "sha512_compress", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha512CompressSpec
    | "sha512_compress_blocks",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressBlocksSpec
    | "sha512_finalize_tail",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512FinalizeTailSpec
    | "sha512_ctx_update",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        sha512CtxUpdateSpec
    | "sha512_ctx_final", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CtxFinalSpec
    | "sha512_hash_k", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => sha512HashKSpec
    | "sha512_hash", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        sha512HashSpec
    | "hmac_norm_key512", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        hmacNormKey512Spec
    | "hmac_outer_hash512", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        hmacOuterHash512Spec
    | "hmac_sha512", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => hmacSha512Spec
    | "hmac_sha512_verify",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hmacSha512VerifySpec
    | "hkdf_extract_sha512",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hkdfExtractSha512Spec
    | "hkdf_extract_sha512_bssl",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hkdfExtractSha512BsslSpec
    | "hkdf_expand_sha512",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hkdfExpandSha512Spec
    | "sha512_fi_exec",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        sha512FiExecSpec
    | _, _, _ => fun _ _ _ _ => False

public theorem sha512InitK_wf : Fn.Wf sha512InitKFn := by t_wf_reify
public theorem sha512InitIv_wf : Fn.Wf sha512InitIvFn := by t_wf_reify
public theorem sha512StoreBe_wf : Fn.Wf sha512StoreBeFn := by t_wf_reify
public theorem sha512Memzero_wf : Fn.Wf sha512MemzeroFn := by t_wf_reify
public theorem sha512CopyBytes_wf : Fn.Wf sha512CopyBytesFn := by t_wf_reify
public theorem sha512XorPad128_wf : Fn.Wf sha512XorPad128Fn := by t_wf_reify
public theorem ctEq64_wf : Fn.Wf ctEq64Fn := by t_wf_reify
public theorem sha512CompressW_wf : Fn.Wf sha512CompressWFn := by t_wf_reify
public theorem sha512Compress_wf : Fn.Wf sha512CompressFn := by t_wf_reify
public theorem sha512CompressBlocks_wf : Fn.Wf sha512CompressBlocksFn := by t_wf_reify
public theorem sha512FinalizeTail_wf : Fn.Wf sha512FinalizeTailFn := by t_wf_reify
public theorem sha512CtxUpdate_wf : Fn.Wf sha512CtxUpdateFn := by t_wf_reify
public theorem sha512CtxFinal_wf : Fn.Wf sha512CtxFinalFn := by t_wf_reify
public theorem sha512HashK_wf : Fn.Wf sha512HashKFn := by t_wf_reify
public theorem sha512Hash_wf : Fn.Wf sha512HashFn := by t_wf_reify
public theorem hmacNormKey512_wf : Fn.Wf hmacNormKey512Fn := by t_wf_reify
public theorem hmacOuterHash512_wf : Fn.Wf hmacOuterHash512Fn := by t_wf_reify
public theorem hmacSha512_wf : Fn.Wf hmacSha512Fn := by t_wf_reify
public theorem hmacSha512Verify_wf : Fn.Wf hmacSha512VerifyFn := by t_wf_reify
public theorem hkdfExtractSha512_wf : Fn.Wf hkdfExtractSha512Fn := by t_wf_reify
public theorem hkdfExtractSha512Bssl_wf : Fn.Wf hkdfExtractSha512BsslFn := by t_wf_reify
public theorem hkdfExpandSha512_wf : Fn.Wf hkdfExpandSha512Fn := by t_wf_reify
public theorem sha512FiExec_wf : Fn.Wf sha512FiExecFn := by t_wf_reify

public theorem sha512Mod_acyclic : sha512Mod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate covering all 23 procedures of `sha512Mod` (`<= std3`). -/
public theorem sha512Mod_ok : ModuleOk sha512Env sha512Mod :=
  Module.moduleOk_of_checkAcyclic sha512Mod_acyclic sha512Mod_allWf
    (fun _ h xs m Q X hc => by
      simp only [sha512Mod, sha512Fns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sha512InitK_wp sha512Env xs m Q X hc
      · exact sha512InitIv_wp sha512Env xs m Q X hc
      · exact sha512StoreBe_wp sha512Env xs m Q X hc
      · exact sha512Memzero_wp sha512Env xs m Q X hc
      · exact sha512CopyBytes_wp sha512Env xs m Q X hc
      · exact sha512XorPad128_wp sha512Env xs m Q X hc
      · exact ctEq64_wp sha512Env xs m Q X hc
      · exact sha512CompressW_wp sha512Env xs m Q X hc
      · exact sha512Compress_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          xs m Q X hc
      · exact sha512CompressBlocks_wp (Γ := sha512Env) (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha512FinalizeTail_wp (Γ := sha512Env) (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha512CtxUpdate_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha512CtxFinal_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha512HashK_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha512Hash_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacNormKey512_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacOuterHash512_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacSha512_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacSha512Verify_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExtractSha512_wp (Γ := sha512Env) (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExtractSha512Bssl_wp (Γ := sha512Env) (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExpandSha512_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha512FiExec_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc)

/-! ## 2. DOIT Static Safety & Conjunctive WP + Constant-Time Certificates (`<= std3`) -/

/-- Every procedure in `sha512Mod` uses exclusively data-oblivious integer/memory opcodes. -/
public theorem sha512_doitSafe : sha512Mod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

private theorem wp_and_ct_conj_false {Γ_fn : Env} {Γ_ct : WpEnvG LeakTrace} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) {args : Tup Val as} {m : Mem 64} {tr₀ : LeakTrace}
    {Q : Post rs} {Q_ct : PostG LeakTrace rs}
    (hwp : f.wp Γ_fn args m Q (fun _ _ _ _ => False))
    (hct : f.wpGen ObsSem.ct Γ_ct args m tr₀ Q_ct (fun _ _ _ _ _ => False)) :
    f.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ_fn).Prod Γ_ct)
      args m ((), tr₀) (fun vs m' w => Q vs m' ∧ Q_ct vs m' w.2) (fun _ _ _ _ _ => False) :=
  Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) hf (fun _ _ _ h => h) (fun _ _ _ _ _ h => h.1)
    (Func.wp_and_ct_conj hf hwp hct)

/-- Conjunctive functional correctness + constant-time (`ObsSem.plain.prod ObsSem.ct`) for
`sha512_compress_w`. -/
public theorem sha512CompressW_wp_and_ct {st blk kptr wptr : BitVec 64} {s : State512}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace} (hbs : bs.length = 128)
    (hm : (array64 st s.toList ⋆ bytes blk bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m) :
    sha512CompressWFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha512Env).Prod sha512CtEnv) (st, blk, kptr, wptr, ()) m ((), tr₀)
      (fun _ m' w =>
        (∃ wws, wws.length = 16 ∧ (array64 st (sha512Compress s (Block512.ofBytesBE bs)).toList ⋆
          bytes blk bs ⋆ array64 kptr k512Words ⋆ array64 wptr wws ⋆ R) m') ∧
        w.2 = tr₀ ++ sha512CompressWLeak st blk kptr wptr)
      (fun _ _ _ _ _ => False) := by
  have hwp : Func.wp sha512Env sha512CompressWFn.body (st, blk, kptr, wptr, ()) m
      (fun _ m' => ∃ wws, wws.length = 16 ∧
        (array64 st (sha512Compress s (Block512.ofBytesBE bs)).toList ⋆ bytes blk bs ⋆
          array64 kptr k512Words ⋆ array64 wptr wws ⋆ R) m')
      (fun _ _ _ _ => False) :=
    sha512CompressW_wp sha512Env _ m _ _ ⟨s, bs, R, hbs, hm, fun wws hw m' hm' => ⟨wws, hw, hm'⟩⟩
  have hm_reg : (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R) m := by
    have h1 := sep_array64_to_region (a := st) (n := 8) (state512_toList_length s)
      (R := bytes blk bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (by decide)
      (sep_cast hm (by ac_rfl))
    have h2 := sep_bytes_to_region (a := blk) (bs := bs) (R := region st 64 ⋆
      array64 kptr k512Words ⋆ region wptr 128 ⋆ R) hbs (sep_cast h1 (by ac_rfl))
    have h3 := sep_array64_to_region (a := kptr) (xs := k512Words) (n := 80) k512Words_length
      (R := region blk 128 ⋆ region st 64 ⋆ region wptr 128 ⋆ R) (by decide)
      (sep_cast h2 (by ac_rfl))
    exact sep_cast h3 (by ac_rfl)
  have hct := sha512CompressW_ct sha512CtEnv (tr := tr₀)
    (Q := fun _ _ tr => tr = tr₀ ++ sha512CompressWLeak st blk kptr wptr)
    (X := fun _ _ _ _ _ => False) hm_reg fun _ _ => rfl
  have hres := wp_and_ct_conj_false sha512CompressW_wf hwp hct
  exact hres

/-- Conjunctive functional correctness + constant-time certificate for `sha512_hash`. -/
public theorem sha512Hash_wp_and_ct {out msg mlen wk : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace} (hlen : bs.length = mlen.toNat)
    (hok : mlen.toNat < maxMsgBytes)
    (hm : (region out 64 ⋆ bytes msg bs ⋆ region wk hashWorkBytes ⋆ R) m) :
    sha512HashFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha512Env).Prod sha512CtEnv) (out, msg, mlen, wk, ()) m ((), tr₀)
      (fun r m' w => (r = (1#64, ()) ∧
        (bytes out (sha512 bs) ⋆ bytes msg bs ⋆ region wk hashWorkBytes ⋆ R) m') ∧
        w.2 = tr₀ ++ sha512HashLeak out msg mlen wk)
      (fun _ _ _ _ _ => False) := by
  have hspec : sha512HashSpec (out, msg, mlen, wk, ()) m
      (fun r m' => r = (1#64, ()) ∧
        (bytes out (sha512 bs) ⋆ bytes msg bs ⋆ region wk hashWorkBytes ⋆ R) m')
      (fun _ _ _ _ => False) := by
    dsimp only [sha512HashSpec]; rw [ite_eq_left hok]
    exact ⟨bs, R, hlen, hm, fun _ hm' => ⟨rfl, hm'⟩⟩
  have hwp := sha512Hash_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) _ m _ _ hspec
  have hm_reg : (region out 64 ⋆ region msg mlen.toNat ⋆ region wk hashWorkBytes ⋆ R) m :=
    sep_cast (sep_bytes_to_region (a := msg) (bs := bs) (R := region out 64 ⋆
      region wk hashWorkBytes ⋆ R) hlen (sep_cast hm (by ac_rfl))) (by ac_rfl)
  have hctSpec : sha512HashCtSpec (out, msg, mlen, wk, ()) m tr₀
      (fun _ _ tr => tr = tr₀ ++ sha512HashLeak out msg mlen wk) (fun _ _ _ _ _ => False) := by
    dsimp only [sha512HashCtSpec, ctSpecCond]; rw [ite_eq_left hok]
    exact ⟨R, hm_reg, fun _ _ => rfl⟩
  have hct := sha512Hash_ct _ m tr₀ _ _ hctSpec
  exact wp_and_ct_conj_false sha512Hash_wf hwp hct

/-- Conjunctive functional correctness + constant-time certificate for `hmac_sha512`. -/
public theorem hmacSha512_wp_and_ct {out key klen msg mlen wk : BitVec 64} {kbs mbs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace} (hklen : kbs.length = klen.toNat)
    (hmlen : mbs.length = mlen.toNat) (hkok : klen.toNat < maxMsgBytes)
    (hmok : mlen.toNat < maxMsgBytes)
    (hm : (region out 64 ⋆ bytes key kbs ⋆ bytes msg mbs ⋆ region wk hmacWorkBytes ⋆ R) m) :
    hmacSha512Fn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha512Env).Prod sha512CtEnv) (out, key, klen, msg, mlen, wk, ()) m ((), tr₀)
      (fun r m' w => (r = (1#64, ()) ∧ (bytes out (hmacSha512 kbs mbs) ⋆ bytes key kbs ⋆
          bytes msg mbs ⋆ region wk hmacWorkBytes ⋆ R) m') ∧
        w.2 = tr₀ ++ hmacSha512Leak out key klen msg mlen wk)
      (fun _ _ _ _ _ => False) := by
  have hspec : hmacSha512Spec (out, key, klen, msg, mlen, wk, ()) m
      (fun r m' => r = (1#64, ()) ∧ (bytes out (hmacSha512 kbs mbs) ⋆ bytes key kbs ⋆
        bytes msg mbs ⋆ region wk hmacWorkBytes ⋆ R) m') (fun _ _ _ _ => False) := by
    dsimp only [hmacSha512Spec]; rw [ite_eq_left ⟨hkok, hmok⟩]
    exact ⟨kbs, mbs, R, hklen, hmlen, hm, fun _ hm' => ⟨rfl, hm'⟩⟩
  have hwp := hmacSha512_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _ hspec
  have hm_r1 := sep_bytes_to_region (a := key) (bs := kbs) (R := region out 64 ⋆ bytes msg mbs ⋆
    region wk hmacWorkBytes ⋆ R) hklen (sep_cast hm (by ac_rfl))
  have hm_r2 := sep_bytes_to_region (a := msg) (bs := mbs) (R := region key klen.toNat ⋆
    region out 64 ⋆ region wk hmacWorkBytes ⋆ R) hmlen (sep_cast hm_r1 (by ac_rfl))
  have hctSpec : hmacSha512CtSpec (out, key, klen, msg, mlen, wk, ()) m tr₀
      (fun _ _ tr => tr = tr₀ ++ hmacSha512Leak out key klen msg mlen wk)
      (fun _ _ _ _ _ => False) := by
    dsimp only [hmacSha512CtSpec, ctSpecCond]; rw [ite_eq_left ⟨hkok, hmok⟩]
    exact ⟨R, sep_cast hm_r2 (by ac_rfl), fun _ _ => rfl⟩
  have hct := hmacSha512_ct _ m tr₀ _ _ hctSpec
  exact wp_and_ct_conj_false hmacSha512_wf hwp hct

/-- Conjunctive functional correctness + constant-time certificate for `hkdf_extract_sha512`. -/
public theorem hkdfExtractSha512_wp_and_ct {prk salt slen ikm ilen wk : BitVec 64}
    {sbs ibs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (hslen : sbs.length = slen.toNat) (hilen : ibs.length = ilen.toNat)
    (hsok : slen.toNat < maxMsgBytes) (hiok : ilen.toNat < maxMsgBytes)
    (hm : (region prk 64 ⋆ bytes salt sbs ⋆ bytes ikm ibs ⋆ region wk hmacWorkBytes ⋆ R) m) :
    hkdfExtractSha512Fn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha512Env).Prod sha512CtEnv) (prk, salt, slen, ikm, ilen, wk, ()) m ((), tr₀)
      (fun r m' w => (r = (1#64, ()) ∧ (bytes prk (hkdfExtractSha512 sbs ibs) ⋆ bytes salt sbs ⋆
          bytes ikm ibs ⋆ region wk hmacWorkBytes ⋆ R) m') ∧
        w.2 = tr₀ ++ hkdfExtractSha512Leak prk salt slen ikm ilen wk)
      (fun _ _ _ _ _ => False) := by
  have hspec : hkdfExtractSha512Spec (prk, salt, slen, ikm, ilen, wk, ()) m
      (fun r m' => r = (1#64, ()) ∧ (bytes prk (hkdfExtractSha512 sbs ibs) ⋆ bytes salt sbs ⋆
        bytes ikm ibs ⋆ region wk hmacWorkBytes ⋆ R) m') (fun _ _ _ _ => False) := by
    dsimp only [hkdfExtractSha512Spec]; rw [ite_eq_left ⟨hsok, hiok⟩]
    exact ⟨sbs, ibs, R, hslen, hilen, hm, fun _ hm' => ⟨rfl, hm'⟩⟩
  have hwp := hkdfExtractSha512_wp (Γ := sha512Env) (fun _ _ _ _ h => h) _ m _ _ hspec
  have hm_r1 := sep_bytes_to_region (a := salt) (bs := sbs) (R := region prk 64 ⋆ bytes ikm ibs ⋆
    region wk hmacWorkBytes ⋆ R) hslen (sep_cast hm (by ac_rfl))
  have hm_r2 := sep_bytes_to_region (a := ikm) (bs := ibs) (R := region salt slen.toNat ⋆
    region prk 64 ⋆ region wk hmacWorkBytes ⋆ R) hilen (sep_cast hm_r1 (by ac_rfl))
  have hctSpec : hkdfExtractSha512CtSpec (prk, salt, slen, ikm, ilen, wk, ()) m tr₀
      (fun _ _ tr => tr = tr₀ ++ hkdfExtractSha512Leak prk salt slen ikm ilen wk)
      (fun _ _ _ _ _ => False) := by
    dsimp only [hkdfExtractSha512CtSpec, ctSpecCond]; rw [ite_eq_left ⟨hsok, hiok⟩]
    exact ⟨R, sep_cast hm_r2 (by ac_rfl), fun _ _ => rfl⟩
  have hct := hkdfExtractSha512_ct _ m tr₀ _ _ hctSpec
  exact wp_and_ct_conj_false hkdfExtractSha512_wf hwp hct

/-- Conjunctive functional correctness + constant-time certificate for `hmac_sha512_verify`. -/
public theorem hmacSha512Verify_wp_and_ct {tag key klen msg mlen wk : BitVec 64}
    {tbs kbs mbs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (htlen : tbs.length = 64) (hklen : klen.toNat = kbs.length) (hmlen : mlen.toNat = mbs.length)
    (hkok : klen.toNat < maxMsgBytes) (hmok : mlen.toNat < maxMsgBytes)
    (hm : (bytes tag tbs ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
      region wk hmacSha512VerifyWorkBytes ⋆ R) m) :
    hmacSha512VerifyFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha512Env).Prod sha512CtEnvFull) (tag, key, klen, msg, mlen, wk, ()) m
      ((), tr₀) (fun r m' w => (r = (if tbs = hmacSha512 kbs mbs then 1#64 else 0#64, ()) ∧
        (bytes tag tbs ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
          region wk hmacSha512VerifyWorkBytes ⋆ R) m') ∧
        w.2 = tr₀ ++ hmacSha512VerifyLeak tag key klen msg mlen wk)
      (fun _ _ _ _ _ => False) := by
  have hwp := hmacSha512Verify_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (tag, key, klen, msg, mlen, wk, ()) m
    (fun r m' => r = (if tbs = hmacSha512 kbs mbs then 1#64 else 0#64, ()) ∧
      (bytes tag tbs ⋆ bytes key kbs ⋆ bytes msg mbs ⋆
        region wk hmacSha512VerifyWorkBytes ⋆ R) m')
    (fun _ _ _ _ => False) (by
      dsimp only [hmacSha512VerifySpec]; rw [ite_eq_left ⟨hkok, hmok⟩]
      exact ⟨tbs, kbs, mbs, R, htlen, hklen, hmlen, hm, fun _ hm' => ⟨rfl, hm'⟩⟩)
  have hr1 := sep_bytes_to_region (a := tag) (n := 64) htlen
    (R := bytes key kbs ⋆ bytes msg mbs ⋆ region wk hmacSha512VerifyWorkBytes ⋆ R)
    (sep_cast hm (by ac_rfl))
  have hr2 := sep_bytes_to_region (a := key) (n := klen.toNat) hklen.symm
    (R := region tag 64 ⋆ bytes msg mbs ⋆ region wk hmacSha512VerifyWorkBytes ⋆ R)
    (sep_cast hr1 (by ac_rfl))
  have hr3 := sep_bytes_to_region (a := msg) (n := mlen.toNat) hmlen.symm
    (R := region tag 64 ⋆ region key klen.toNat ⋆ region wk hmacSha512VerifyWorkBytes ⋆ R)
    (sep_cast hr2 (by ac_rfl))
  have hct := hmacSha512Verify_ct (tag, key, klen, msg, mlen, wk, ()) m tr₀
    (fun _ _ tr => tr = tr₀ ++ hmacSha512VerifyLeak tag key klen msg mlen wk)
    (fun _ _ _ _ _ => False) (by
      dsimp only [hmacSha512VerifyCtSpec]; rw [ite_eq_left ⟨hkok, hmok⟩]
      exact ⟨R, sep_cast hr3 (by ac_rfl), fun _ _ _ => rfl⟩)
  exact wp_and_ct_conj_false hmacSha512Verify_wf hwp hct

/-- Conjunctive functional + constant-time certificate for `hkdf_extract_sha512_bssl`. -/
public theorem hkdfExtractSha512Bssl_wp_and_ct {prk secret seclen salt slen wk : BitVec 64}
    {secBs saltBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (hsec : secBs.length = seclen.toNat) (hsalt : saltBs.length = slen.toNat)
    (hsok : slen.toNat < maxMsgBytes) (hsecok : seclen.toNat < maxMsgBytes)
    (hm : (region prk 64 ⋆ bytes secret secBs ⋆ bytes salt saltBs ⋆
      region wk hmacWorkBytes ⋆ R) m) :
    hkdfExtractSha512BsslFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha512Env).Prod sha512CtEnvFull)
      (prk, secret, seclen, salt, slen, wk, ()) m ((), tr₀)
      (fun r m' w => (r = (1#64, ()) ∧ (bytes prk (hkdfExtractSha512Bssl secBs saltBs) ⋆
          bytes secret secBs ⋆ bytes salt saltBs ⋆ region wk hmacWorkBytes ⋆ R) m') ∧
        w.2 = tr₀ ++ hkdfExtractSha512BsslLeak prk secret seclen salt slen wk)
      (fun _ _ _ _ _ => False) := by
  have hwp := hkdfExtractSha512Bssl_wp (Γ := sha512Env) (fun _ _ _ _ h => h)
    (prk, secret, seclen, salt, slen, wk, ()) m
    (fun r m' => r = (1#64, ()) ∧ (bytes prk (hkdfExtractSha512Bssl secBs saltBs) ⋆
      bytes secret secBs ⋆ bytes salt saltBs ⋆ region wk hmacWorkBytes ⋆ R) m')
    (fun _ _ _ _ => False) (by
      dsimp only [hkdfExtractSha512BsslSpec]; rw [ite_eq_left ⟨hsok, hsecok⟩]
      exact ⟨secBs, saltBs, R, hsec, hsalt, hm, fun _ hm' => ⟨rfl, hm'⟩⟩)
  have hr1 := sep_bytes_to_region (a := secret) (n := seclen.toNat) hsec
    (R := region prk 64 ⋆ bytes salt saltBs ⋆ region wk hmacWorkBytes ⋆ R)
    (sep_cast hm (by ac_rfl))
  have hr2 := sep_bytes_to_region (a := salt) (n := slen.toNat) hsalt
    (R := region prk 64 ⋆ region secret seclen.toNat ⋆ region wk hmacWorkBytes ⋆ R)
    (sep_cast hr1 (by ac_rfl))
  have hct := hkdfExtractSha512Bssl_ct (prk, secret, seclen, salt, slen, wk, ()) m tr₀
    (fun _ _ tr => tr = tr₀ ++ hkdfExtractSha512BsslLeak prk secret seclen salt slen wk)
    (fun _ _ _ _ _ => False) (by
      dsimp only [hkdfExtractSha512BsslCtSpec, ctSpecCond]; rw [ite_eq_left ⟨hsok, hsecok⟩]
      exact ⟨R, sep_cast hr2 (by ac_rfl), fun _ _ => rfl⟩)
  exact wp_and_ct_conj_false hkdfExtractSha512Bssl_wf hwp hct

/-- Conjunctive functional correctness + constant-time certificate for `hkdf_expand_sha512`. -/
public theorem hkdfExpandSha512_wp_and_ct {outWs okmLen prk prkLen info infoLen : BitVec 64}
    {pbs ibs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (hpbs : pbs.length = prkLen.toNat) (hibs : ibs.length = infoLen.toNat)
    (hval : hkdfExpandValid512 okmLen prkLen infoLen)
    (hm : (region outWs (okmLen.toNat + hkdfExpandWorkBytes512) ⋆ bytes prk pbs ⋆
      bytes info ibs ⋆ R) m) :
    hkdfExpandSha512Fn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha512Env).Prod sha512CtEnvFull)
      (outWs, okmLen, prk, prkLen, info, infoLen, ()) m ((), tr₀)
      (fun r m' w => (r = (1#64, ()) ∧ (bytes outWs (hkdfExpandSha512 pbs ibs okmLen.toNat) ⋆
          bytes (outWs + okmLen) (List.replicate hkdfExpandWorkBytes512 0) ⋆ bytes prk pbs ⋆
          bytes info ibs ⋆ R) m') ∧
        w.2 = tr₀ ++ hkdfExpandSha512Leak outWs okmLen prk prkLen info infoLen)
      (fun _ _ _ _ _ => False) := by
  have hwp := hkdfExpandSha512_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (outWs, okmLen, prk, prkLen, info, infoLen, ()) m
    (fun r m' => r = (1#64, ()) ∧ (bytes outWs (hkdfExpandSha512 pbs ibs okmLen.toNat) ⋆
      bytes (outWs + okmLen) (List.replicate hkdfExpandWorkBytes512 0) ⋆ bytes prk pbs ⋆
      bytes info ibs ⋆ R) m')
    (fun _ _ _ _ => False) (by
      dsimp only [hkdfExpandSha512Spec]; rw [ite_eq_left hval]
      exact ⟨pbs, ibs, R, hpbs, hibs, hm, fun _ hm' => ⟨rfl, hm'⟩⟩)
  have hr1 := sep_bytes_to_region (a := prk) (n := prkLen.toNat) hpbs
    (R := region outWs (okmLen.toNat + hkdfExpandWorkBytes512) ⋆ bytes info ibs ⋆ R)
    (sep_cast hm (by ac_rfl))
  have hr2 := sep_bytes_to_region (a := info) (n := infoLen.toNat) hibs
    (R := region outWs (okmLen.toNat + hkdfExpandWorkBytes512) ⋆ region prk prkLen.toNat ⋆ R)
    (sep_cast hr1 (by ac_rfl))
  have hct := hkdfExpandSha512_ct (outWs, okmLen, prk, prkLen, info, infoLen, ()) m tr₀
    (fun _ _ tr => tr = tr₀ ++ hkdfExpandSha512Leak outWs okmLen prk prkLen info infoLen)
    (fun _ _ _ _ _ => False) (by
      dsimp only [hkdfExpandSha512CtSpec, ctSpecCond]; rw [ite_eq_left hval]
      exact ⟨R, sep_cast hr2 (by ac_rfl), fun _ _ => rfl⟩)
  exact wp_and_ct_conj_false hkdfExpandSha512_wf hwp hct

/-! ## 3. Base-0 Fuel-Free `FastInterp.Spec6At` & `Verified6` Bundle (`sha512_fi_exec`) -/

/-- Canonical base-0 `FastInterp` precondition for `sha512_fi_exec` (`mode ∈ {0, 1, 2}`). -/
@[expose] public def sha512FiPre (bs1 bs2 : List UInt8) (n : Nat) : Prop :=
  ∃ (mode : BitVec 64) (in1 : List UInt8),
    bs1 = (⟨UInt64.ofBitVec mode, 0⟩ : FiHdr).encode ++ in1 ∧
    in1.length < maxMsgBytes ∧ bs2.length < maxMsgBytes ∧
    fiMinOutBytes ≤ n ∧ (mode = 0#64 ∨ mode = 1#64 ∨ mode = 2#64)

/-- Canonical base-0 `FastInterp` postcondition certifying `rc = 1#64` and exact 64-byte digest
written at `po`. -/
@[expose] public def sha512FiPost
    (bs1 bs2 : List UInt8) (_n : Nat) (rc : BitVec 64) (m' : Mem 64) : Prop :=
  rc = 1#64 ∧ ∃ R, (bytes (FastInterp.po bs1.length bs2.length)
    (fiModeDigest (fiDecodeU64LE bs1 0).toBitVec (bs1.drop 16) bs2) ⋆ R) m'

/-- Verified `Spec6At` contract for `sha512_fi_exec` in `sha512Mod`. -/
public theorem sha512Fi_spec6At :
    Spec6At sha512Env sha512Mod sha512FiExecFn sha512FiPre sha512FiPost := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n ⟨mode, in1, hbs1, h1, h2, hn, hmode⟩ hfit => ?_⟩
  subst hbs1
  have hHdr := FiHdr.encode_length ⟨UInt64.ofBitVec mode, 0⟩
  have h1len_lt : 16 + in1.length < 2 ^ 64 := by
    simp only [List.length_append, hHdr] at hfit; omega
  have hlen1 : (BitVec.ofNat 64 ((⟨UInt64.ofBitVec mode, 0⟩ : FiHdr).encode ++ in1).length).toNat =
      16 + in1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [List.length_append, hHdr]; exact h1len_lt)]
    simp [hHdr]
  have hlen2 : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn_toNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := layout_sep ((⟨UInt64.ofBitVec mode, 0⟩ : FiHdr).encode ++ in1) bs2 n (by omega)
  have hModOf := sha512Mod_ok.ofModule
  have hSplit : sha512Mod.fns = sha512Mod.fns.take 22 ++ sha512FiExecFn :: [] := rfl
  refine (hModOf.fnsOk _ sha512FiExecFn _ hSplit).2.2 _ _ _ _ ⟨by decide, ?_⟩
  refine ⟨mode, in1, bs2, emp, hlen1, hlen2, h1len_lt, h1, h2, hn_toNat.symm ▸ hn, hmode,
    by rw [sep_emp, hn_toNat]; exact hm, fun m' hm' => ⟨rfl, ?_⟩⟩
  have hdec : (fiDecodeU64LE ((⟨UInt64.ofBitVec mode, 0⟩ : FiHdr).encode ++ in1) 0).toBitVec =
      mode := by
    have hd := FiHdr.decode?_encode ⟨UInt64.ofBitVec mode, 0⟩ in1
    rw [FiHdr.decode?, ite_eq_right (by simp [hHdr, fiHdrSize])] at hd
    have h0 := congrArg FiHdr.p0 (Option.some.inj hd)
    simpa [fiDecodeU64LE] using congrArg UInt64.toBitVec h0
  have hpay : ((⟨UInt64.ofBitVec mode, 0⟩ : FiHdr).encode ++ in1).drop 16 = in1 :=
    FiHdr.payload_encode ⟨UInt64.ofBitVec mode, 0⟩ in1
  rw [hn_toNat] at hm'
  rw [hdec, hpay]
  rw [sep_assoc, sep_assoc, sep_assoc] at hm'
  exact ⟨_, hm'⟩

/-- Build a fuel-free `Verified6` bundle for `sha512_fi_exec` from runtime compilation `hc`. -/
@[expose] public def sha512Fi_verified6 {P : Prog} (hc : FastInterp.compile sha512Mod = .ok P) :
    Verified6 :=
  Verified6.ofSpec sha512Mod_ok rfl (by simp [sha512Mod, sha512Fns]) sha512Fi_spec6At hc

/-! ## 4. Portable `QbeUnit`, Byte-Buffer `QbeCallSpec`s, `NativeProc`s, & `Realization`s -/

/-- Verified QBE unit containing all 23 SHA-512 / HMAC-SHA512 / HKDF-SHA512 functions. -/
@[expose] public def sha512Unit : QbeUnit :=
  ⟨sha512Mod, sha512Env, sha512Mod_ok⟩

/-- Standard exported symbols realized on native x86-64 / AArch64 targets. -/
@[expose] public def sha512Exports : List Sym :=
  [ "sha512_hash", "hmac_sha512", "hmac_sha512_verify",
    "hkdf_extract_sha512", "hkdf_extract_sha512_bssl", "hkdf_expand_sha512" ]

/-- C ABI for `sha512_hash(out, msg, mlen, work)` -> `rc`:
`ins = #[msg]`, scratch `#[64, hashWorkBytes]`, read back `64`-byte digest from scratch `0`. -/
@[expose] public def sha512HashAbi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .len 0, .scratchPtr 1] #[64, hashWorkBytes] #[(0, 64)]

/-- C ABI for `hmac_sha512` & `hkdf_extract_sha512`:
`ins = #[in0, in1]`, scratch `#[64, hmacWorkBytes]`, read back `64`-byte digest from scratch `0`. -/
@[expose] public def hmacSha512Abi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 1]
    #[64, hmacWorkBytes] #[(0, 64)]

/-- Arena domain guard for `sha512_hash`. -/
@[expose] public def sha512HashDom : NativeDom :=
  nativeArenaDom sha512HashAbi maxNativeArenaBytes

/-- Arena domain guard for `hmac_sha512` and `hkdf_extract_sha512`. -/
@[expose] public def hmacSha512Dom : NativeDom :=
  nativeArenaDom hmacSha512Abi maxNativeArenaBytes

/-- Postcondition for 1-input `sha512_hash`: always succeeds (`rc = 1#64`) on domain-admitted
inputs (`≤ 2^40 < maxMsgBytes`), returning exact 64-byte `sha512 ins[0]` in `outs[0]!`. -/
@[expose] public def sha512HashPost : NativePost := fun ins obs =>
  obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = 64 ∧
  ((h : 0 < ins.size) → obs.outs[0]! = sha512 ins[0])

/-- Shared postcondition shape for 2-input `hmac_sha512` and `hkdf_extract_sha512`. -/
@[expose] public def hmacLikePost (fn : List UInt8 → List UInt8 → List UInt8) : NativePost :=
  fun ins obs =>
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = 64 ∧
    ((h : 1 < ins.size) → obs.outs[0]! = fn ins[0] ins[1])

@[expose] public def hmacSha512Post : NativePost := hmacLikePost hmacSha512
@[expose] public def hkdfExtractSha512Post : NativePost := hmacLikePost hkdfExtractSha512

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

private theorem maxArena_lt_maxMsg : maxNativeArenaBytes < maxMsgBytes := by decide

private theorem sep_eq_rep_to_region {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate n 0).At a) ⋆ R) m) : (region a n ⋆ R) m :=
  sep_bytes_to_region (a := a) (bs := List.replicate n 0) List.length_replicate h

private theorem arena_unpack_1_2 {ins : NativeInputs} (hdom : sha512HashDom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[64, hashWorkBytes])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 inRest pOut bOut pWk bWk,
      inBufs = (p0, b0) :: inRest ∧ scrBufs = [(pOut, bOut), (pWk, bWk)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ (∃ h : 0 < ins.size, b0 = ins[0]) ∧
      bOut = List.replicate 64 0 ∧ bWk = List.replicate hashWorkBytes 0 ∧
      (Eq (b0.At p0) ⋆ region pOut 64 ⋆ region pWk hashWorkBytes ⋆ arenaMem inRest) m := by
  have hdom' : sha512HashAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        sha512HashAbi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + (64 + hashWorkBytes) ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [sha512HashAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, sha512HashAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen2 : scrBufs.length = 2 := by simpa using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | ⟨⟨pWk, bWk⟩, scrRest⟩⟩
    · simp at hscrLen2
    · simp at hscrLen2
    · rcases scrRest with _ | ⟨_, _⟩
      · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
        have hOut : bOut = List.replicate 64 0 := by simpa using hscrEq 0 (by simp)
        have hWk : bWk = List.replicate hashWorkBytes 0 := by simpa using hscrEq 1 (by simp)
        have hpair : (ins.toList[0]'(by rw [Array.length_toList]; omega)).length ≤
            (ins.toList.map List.length).sum :=
          list_len0_le_sum (by rw [Array.length_toList]; omega)
        have hlen0 : b0.length ≤ maxNativeArenaBytes := by
          rw [hb0]; change (ins.toList[0]'(by rw [Array.length_toList]; omega)).length ≤ _; omega
        have hm0 : (Eq ((List.replicate 64 0).At pOut) ⋆
            (Eq ((List.replicate hashWorkBytes 0).At pWk) ⋆
            (Eq (b0.At p0) ⋆ arenaMem inRest))) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp, hOut, hWk] at hm
          exact sep_cast hm (by ac_rfl)
        have hr1 := sep_eq_rep_to_region hm0
        have hr2 := sep_eq_rep_to_region (sep_cast hr1 (by ac_rfl) :
          (Eq ((List.replicate hashWorkBytes 0).At pWk) ⋆
          (region pOut 64 ⋆ Eq (b0.At p0) ⋆ arenaMem inRest)) m)
        exact ⟨p0, b0, inRest, pOut, bOut, pWk, bWk, rfl, rfl, hlen0, ⟨by omega, hb0⟩, hOut,
          hWk, sep_cast hr2 (by ac_rfl)⟩
      · simp at hscrLen2

private theorem arena_unpack_2_2 {ins : NativeInputs} (hdom : hmacSha512Dom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[64, hmacWorkBytes])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 inRest pOut bOut pWk bWk,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧ scrBufs = [(pOut, bOut), (pWk, bWk)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ b1.length ≤ maxNativeArenaBytes ∧
      (∃ h : 1 < ins.size, b0 = ins[0] ∧ b1 = ins[1]) ∧
      bOut = List.replicate 64 0 ∧ bWk = List.replicate hmacWorkBytes 0 ∧
      (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ region pOut 64 ⋆ region pWk hmacWorkBytes ⋆
        arenaMem inRest) m := by
  have hdom' : hmacSha512Abi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        hmacSha512Abi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + (64 + hmacWorkBytes) ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [hmacSha512Abi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, hmacSha512Abi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen2 : scrBufs.length = 2 := by simpa using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | ⟨⟨pWk, bWk⟩, scrRest⟩⟩
    · simp at hscrLen2
    · simp at hscrLen2
    · rcases scrRest with _ | ⟨_, _⟩
      · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
        have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
        have hOut : bOut = List.replicate 64 0 := by simpa using hscrEq 0 (by simp)
        have hWk : bWk = List.replicate hmacWorkBytes 0 := by simpa using hscrEq 1 (by simp)
        have hpair : (ins.toList[0]'(by rw [Array.length_toList]; omega)).length +
            (ins.toList[1]'(by rw [Array.length_toList]; omega)).length ≤
            (ins.toList.map List.length).sum :=
          list_len0_add_len1_le_sum (by rw [Array.length_toList]; omega)
        have hlen0 : b0.length ≤ maxNativeArenaBytes := by
          rw [hb0]; change (ins.toList[0]'(by rw [Array.length_toList]; omega)).length ≤ _; omega
        have hlen1 : b1.length ≤ maxNativeArenaBytes := by
          rw [hb1]; change (ins.toList[1]'(by rw [Array.length_toList]; omega)).length ≤ _; omega
        have hm0 : (Eq ((List.replicate 64 0).At pOut) ⋆
            (Eq ((List.replicate hmacWorkBytes 0).At pWk) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest))) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp, hOut, hWk] at hm
          exact sep_cast hm (by ac_rfl)
        have hr1 := sep_eq_rep_to_region hm0
        have hr2 := sep_eq_rep_to_region (sep_cast hr1 (by ac_rfl) :
          (Eq ((List.replicate hmacWorkBytes 0).At pWk) ⋆
          (region pOut 64 ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m)
        exact ⟨p0, b0, p1, b1, inRest, pOut, bOut, pWk, bWk, rfl, rfl, hlen0, hlen1,
          ⟨by omega, hb0, hb1⟩, hOut, hWk, sep_cast hr2 (by ac_rfl)⟩
      · simp at hscrLen2

private theorem arenaReadsOuts_first2 {m' : Mem 64} {pOut pWk : BitVec 64}
    {bOut bWk outBs : List UInt8} {R : Mem 64 → Prop} (hout : outBs.length = 64)
    (hm' : (bytes pOut outBs ⋆ R) m') :
    ArenaReadsOuts m' [(pOut, bOut), (pWk, bWk)] #[(0, 64)] #[outBs] :=
  ArenaReadsOuts.singleton (by
    simpa [List.getD, hout] using loadBytes_sep_At (by rw [hout]; decide) hm')

/-- Arch-free `QbeCallSpec` for `sha512_hash`. -/
public theorem sha512Hash_callSpec :
    QbeCallSpec sha512Unit "sha512_hash" sha512HashAbi sha512HashDom sha512HashPost := by
  refine ⟨sha512HashFn.body, by simp [sha512Unit, sha512Mod, sha512Fns, sha512HashFn,
    nativeSig, sha512HashAbi, NativeAbi.ofArgs], rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, inRest, pOut, bOut, pWk, bWk, rfl, rfl, hlen0, ⟨hinsLen, hb0⟩, _, _, hm'⟩ :=
    arena_unpack_1_2 hdom hin hscr hm
  have hlt64 : b0.length < 2 ^ 64 := Nat.lt_of_le_of_lt hlen0 (by decide)
  have hbv : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hok : (BitVec.ofNat 64 b0.length).toNat < maxMsgBytes := by
    rw [hbv]; exact Nat.lt_of_le_of_lt hlen0 maxArena_lt_maxMsg
  refine sha512Hash_wp (Γ := sha512Env)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _ ?_
  dsimp only [sha512HashAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, sha512HashSpec]
  rw [ite_eq_left hok]
  refine ⟨b0, arenaMem inRest, hbv.symm, sep_cast hm' (by ac_rfl), fun m' hmOut => ?_⟩
  have hlen : (sha512 b0).length = 64 := sha512_length b0
  rw [sep_assoc, sep_assoc] at hmOut
  refine ⟨#[sha512 b0], arenaReadsOuts_first2 hlen hmOut, rfl, rfl, hlen,
    fun _ => by simp [hb0]⟩

private theorem hmacLike_callSpec (fnNm : Sym) (body : Func [i64, i64, i64, i64, i64, i64] [i64])
    (specFn : List UInt8 → List UInt8 → List UInt8)
    (hspecLen : ∀ k bs, (specFn k bs).length = 64)
    (hmem : (⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ sha512Mod.fns)
    (hwpFn : ∀ (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (m : Mem 64) (Q : Post [i64])
      (X : XPost), hmacLikeSpec specFn xs m Q X → Func.wp sha512Env body xs m Q X) :
    QbeCallSpec sha512Unit fnNm hmacSha512Abi hmacSha512Dom (hmacLikePost specFn) := by
  have hmem' : (⟨fnNm, nativeSig hmacSha512Abi.args.toList, [i64], body⟩ : Fn) ∈
      sha512Unit.mod.fns := by
    change (⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ sha512Mod.fns
    exact hmem
  refine ⟨body, hmem', rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, pOut, bOut, pWk, bWk, rfl, rfl, hlen0, hlen1,
    ⟨hinsLen, hb0, hb1⟩, _, _, hm'⟩ := arena_unpack_2_2 hdom hin hscr hm
  have hb0_lt : b0.length < 2 ^ 64 := Nat.lt_of_le_of_lt hlen0 (by decide)
  have hb1_lt : b1.length < 2 ^ 64 := Nat.lt_of_le_of_lt hlen1 (by decide)
  have hbv0 : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb0_lt]
  have hbv1 : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1_lt]
  have hok0 : (BitVec.ofNat 64 b0.length).toNat < maxMsgBytes := by
    rw [hbv0]; exact Nat.lt_of_le_of_lt hlen0 maxArena_lt_maxMsg
  have hok1 : (BitVec.ofNat 64 b1.length).toNat < maxMsgBytes := by
    rw [hbv1]; exact Nat.lt_of_le_of_lt hlen1 maxArena_lt_maxMsg
  refine hwpFn _ m _ _ ?_
  dsimp only [hmacSha512Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hmacLikeSpec]
  rw [ite_eq_left ⟨hok0, hok1⟩]
  refine ⟨b0, b1, arenaMem inRest, hbv0.symm, hbv1.symm, sep_cast hm' (by ac_rfl),
    fun m' hmOut => ?_⟩
  have hlen := hspecLen b0 b1
  rw [sep_assoc, sep_assoc, sep_assoc] at hmOut
  refine ⟨#[specFn b0 b1], arenaReadsOuts_first2 hlen hmOut, rfl, rfl, hlen,
    fun _ => by simp [hb0, hb1]⟩

/-- Arch-free `QbeCallSpec` for `hmac_sha512`. -/
public theorem hmacSha512_callSpec :
    QbeCallSpec sha512Unit "hmac_sha512" hmacSha512Abi hmacSha512Dom hmacSha512Post :=
  hmacLike_callSpec "hmac_sha512" hmacSha512Fn.body hmacSha512 (fun _ _ => sha512_length _)
    (by simp [sha512Mod, sha512Fns, hmacSha512Fn])
    (fun xs m Q X h => hmacSha512_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X h)

/-- Arch-free `QbeCallSpec` for `hkdf_extract_sha512`. -/
public theorem hkdfExtractSha512_callSpec :
    QbeCallSpec sha512Unit "hkdf_extract_sha512" hmacSha512Abi hmacSha512Dom
      hkdfExtractSha512Post :=
  hmacLike_callSpec "hkdf_extract_sha512" hkdfExtractSha512Fn.body hkdfExtractSha512
    (fun k bs => by rw [hkdfExtractSha512_eq_hmacSha512]; exact sha512_length _)
    (by simp [sha512Mod, sha512Fns, hkdfExtractSha512Fn])
    (fun xs m Q X h => hkdfExtractSha512_wp (Γ := sha512Env) (fun _ _ _ _ h' => h') xs m Q X h)

/-- C ABI for `hmac_sha512_verify(tag64, key, klen, msg, mlen, work1216)` -> `rc`:
`ins = #[tag64, key, msg]`, scratch `#[hmacSha512VerifyWorkBytes]`, `outs = #[]`. -/
@[expose] public def hmacSha512VerifyAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .ptr 1, .len 1, .ptr 2, .len 2, .scratchPtr 0]
    #[hmacSha512VerifyWorkBytes] #[]

/-- Domain guard for `hmac_sha512_verify` (`tag.length = 64`). -/
@[expose] public def hmacSha512VerifyDom : NativeDom :=
  hmacSha512VerifyAbi.guardDom fun ins =>
    decide (ins[0]!.length = 64 ∧ (ins.toList.map List.length).sum +
      hmacSha512VerifyAbi.scratch.toList.sum ≤ maxNativeArenaBytes)

/-- Postcondition for `hmac_sha512_verify`: `rc = 1` iff `tag = hmacSha512 key msg`. -/
@[expose] public def hmacSha512VerifyPost : NativePost := fun ins obs =>
  obs.outs.size = 0 ∧
  ((h : 2 < ins.size) → obs.rc = if ins[0] = hmacSha512 ins[1] ins[2] then 1#64 else 0#64)

/-- C ABI for `hkdf_expand_sha512(out_ws, okm_len, prk, prk_len, info, info_len)`:
`ins = #[prk, info]`, scratch `#[okmLen + hkdfExpandWorkBytes512]`, read back `okmLen` OKM bytes. -/
@[expose] public def hkdfExpandSha512Abi (okmLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .imm (UInt64.ofNat okmLen), .ptr 0, .len 0, .ptr 1, .len 1]
    #[okmLen + hkdfExpandWorkBytes512] #[(0, okmLen)]

/-- Domain guard for `hkdf_expand_sha512` (permits ANY `prk.length`, including `< 64`!). -/
@[expose] public def hkdfExpandSha512Dom (okmLen : Nat) : NativeDom :=
  (hkdfExpandSha512Abi okmLen).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (hkdfExpandSha512Abi okmLen).scratch.toList.sum ≤ maxNativeArenaBytes ∧
      okmLen ≤ hkdfMaxOkmBytes512)

@[expose] public def hkdfExtractSha512BsslPost : NativePost := hmacLikePost hkdfExtractSha512Bssl

@[expose] public def hkdfExpandSha512Post (okmLen : Nat) : NativePost := fun ins obs =>
  obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = okmLen ∧
  ((h : 1 < ins.size) → obs.outs[0]! = hkdfExpandSha512 ins[0] ins[1] okmLen)

private theorem list_len012_le_sum {xs : List (List UInt8)} (h : 3 ≤ xs.length) :
    xs[0].length + xs[1].length + xs[2].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at h ⊢; omega

/-- Arch-free `QbeCallSpec` for `hmac_sha512_verify`. -/
public theorem hmacSha512Verify_callSpec :
    QbeCallSpec sha512Unit "hmac_sha512_verify" hmacSha512VerifyAbi hmacSha512VerifyDom
      hmacSha512VerifyPost := by
  refine ⟨hmacSha512VerifyFn.body, by simp [sha512Unit, sha512Mod, sha512Fns, hmacSha512VerifyFn,
    nativeSig, hmacSha512VerifyAbi, NativeAbi.ofArgs], rfl, fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.2
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have htag64 : ins[0]!.length = 64 := hex.1
    have hsum : (ins.toList.map List.length).sum + hmacSha512VerifyWorkBytes ≤
        maxNativeArenaBytes := by simpa [hmacSha512VerifyAbi, NativeAbi.ofArgs] using hex.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins3 : 3 ≤ ins.size := by
      simp [NativeAbi.wellFormed, hmacSha512VerifyAbi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
    have hscr1 : scrBufs.length = 1 := by
      simpa [hmacSha512VerifyAbi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩ <;>
      try (simp at hinLen; omega)
    rcases scrBufs with _ | ⟨⟨pWk, bWk⟩, _ | _⟩ <;> try (simp at hscr1)
    have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
    have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
    have hb2 : b2 = ins[2]'(by omega) := hinEq 2 (by omega)
    have hb0Len : b0.length = 64 := by rw [hb0, ← getElem!_pos ins 0 (by omega)]; exact htag64
    have hWk : bWk = List.replicate hmacSha512VerifyWorkBytes 0 := by
      simpa [hmacSha512VerifyAbi, NativeAbi.ofArgs] using
        hscrEq 0 (by simp [hmacSha512VerifyAbi, NativeAbi.ofArgs])
    have h3 := list_len012_le_sum (xs := ins.toList) (by rw [Array.length_toList]; omega)
    have hlen1 : b1.length ≤ maxNativeArenaBytes := by
      rw [hb1]; change (ins.toList[1]'(by rw [Array.length_toList]; omega)).length ≤ _; omega
    have hlen2 : b2.length ≤ maxNativeArenaBytes := by
      rw [hb2]; change (ins.toList[2]'(by rw [Array.length_toList]; omega)).length ≤ _; omega
    have hbv1 : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlen1 (by decide))]
    have hbv2 : (BitVec.ofNat 64 b2.length).toNat = b2.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlen2 (by decide))]
    have hok1 : (BitVec.ofNat 64 b1.length).toNat < maxMsgBytes := by
      rw [hbv1]; exact Nat.lt_of_le_of_lt hlen1 maxArena_lt_maxMsg
    have hok2 : (BitVec.ofNat 64 b2.length).toNat < maxMsgBytes := by
      rw [hbv2]; exact Nat.lt_of_le_of_lt hlen2 maxArena_lt_maxMsg
    have hm0 : (Eq ((List.replicate hmacSha512VerifyWorkBytes 0).At pWk) ⋆
        (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m := by
      dsimp only [arenaMem] at hm; rw [sep_emp, hWk] at hm; exact sep_cast hm (by ac_rfl)
    have hr1 := sep_eq_rep_to_region hm0
    refine hmacSha512Verify_wp (Γ := sha512Env)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _ ?_
    dsimp only [hmacSha512VerifyAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hmacSha512VerifySpec]
    rw [ite_eq_left ⟨hok1, hok2⟩]
    refine ⟨b0, b1, b2, arenaMem inRest, hb0Len, hbv1, hbv2, sep_cast hr1 (by ac_rfl),
      fun _ _ => ⟨#[], ArenaReadsOuts.empty, rfl, fun _ => by simp [hb0, hb1, hb2]⟩⟩

/-- Arch-free `QbeCallSpec` for `hkdf_extract_sha512_bssl` (`(secret, salt)` order). -/
public theorem hkdfExtractSha512Bssl_callSpec :
    QbeCallSpec sha512Unit "hkdf_extract_sha512_bssl" hmacSha512Abi hmacSha512Dom
      hkdfExtractSha512BsslPost :=
  hmacLike_callSpec "hkdf_extract_sha512_bssl" hkdfExtractSha512BsslFn.body hkdfExtractSha512Bssl
    hkdfExtractSha512Bssl_length (by simp [sha512Mod, sha512Fns, hkdfExtractSha512BsslFn])
    (fun xs m Q X h => hkdfExtractSha512Bssl_wp (Γ := sha512Env) (fun _ _ _ _ h' => h') xs m Q X
      (by rcases xs with ⟨prk, sec, sl, salt, sal, wk, ⟨⟩⟩
          dsimp only [hkdfExtractSha512BsslSpec, hmacLikeSpec] at h ⊢
          by_cases hok : sal.toNat < maxMsgBytes ∧ sl.toNat < maxMsgBytes
          · rw [ite_eq_left hok]; rw [ite_eq_left ⟨hok.2, hok.1⟩] at h; exact h
          · rw [ite_eq_right hok]; rw [ite_eq_right (fun hp => hok ⟨hp.2, hp.1⟩)] at h; exact h))

/-- Arch-free `QbeCallSpec` for `hkdf_expand_sha512` (permits `prk_len < 64`!). -/
public theorem hkdfExpandSha512_callSpec (okmLen : Nat) :
    QbeCallSpec sha512Unit "hkdf_expand_sha512" (hkdfExpandSha512Abi okmLen)
      (hkdfExpandSha512Dom okmLen) (hkdfExpandSha512Post okmLen) := by
  refine ⟨hkdfExpandSha512Fn.body, by simp [sha512Unit, sha512Mod, sha512Fns, hkdfExpandSha512Fn,
    nativeSig, hkdfExpandSha512Abi, NativeAbi.ofArgs], by simp [NativeAbi.scratchWellFormed,
    NativeAbi.outsWellFormed, hkdfExpandSha512Abi, NativeAbi.ofArgs], fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hsum : (ins.toList.map List.length).sum + (okmLen + hkdfExpandWorkBytes512) ≤
        maxNativeArenaBytes := by simpa [hkdfExpandSha512Abi, NativeAbi.ofArgs] using hex.1
    have hokmMax : okmLen ≤ hkdfMaxOkmBytes512 := hex.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins2 : 2 ≤ ins.size := by
      simp [NativeAbi.wellFormed, hkdfExpandSha512Abi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
    have hscr1 : scrBufs.length = 1 := by
      simpa [hkdfExpandSha512Abi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩ <;> try (simp at hinLen; omega)
    rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | _⟩ <;> try (simp at hscr1)
    have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
    have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
    have hOut : bOut = List.replicate (okmLen + hkdfExpandWorkBytes512) 0 := by
      simpa [hkdfExpandSha512Abi, NativeAbi.ofArgs] using
        hscrEq 0 (by simp [hkdfExpandSha512Abi, NativeAbi.ofArgs])
    have h2 := list_len0_add_len1_le_sum (xs := ins.toList) (by rw [Array.length_toList]; omega)
    have hbvL : (UInt64.ofNat okmLen).toBitVec.toNat = okmLen := by
      change (BitVec.ofNat 64 okmLen).toNat = okmLen
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [hkdfMaxOkmBytes512] at hokmMax; omega)]
    have hlen0 : b0.length ≤ maxNativeArenaBytes := by
      rw [hb0]; change (ins.toList[0]'(by rw [Array.length_toList]; omega)).length ≤ _; omega
    have hlen1 : b1.length ≤ maxNativeArenaBytes := by
      rw [hb1]; change (ins.toList[1]'(by rw [Array.length_toList]; omega)).length ≤ _; omega
    have hbv0 : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlen0 (by decide))]
    have hbv1 : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlen1 (by decide))]
    have hok0 : (BitVec.ofNat 64 b0.length).toNat < maxMsgBytes := by
      rw [hbv0]; exact Nat.lt_of_le_of_lt hlen0 maxArena_lt_maxMsg
    have hok1 : (BitVec.ofNat 64 b1.length).toNat < maxMsgBytes := by
      rw [hbv1]; exact Nat.lt_of_le_of_lt hlen1 maxArena_lt_maxMsg
    have hvExp : hkdfExpandValid512 (UInt64.ofNat okmLen).toBitVec
        (BitVec.ofNat 64 b0.length) (BitVec.ofNat 64 b1.length) :=
      ⟨hbvL.symm ▸ hokmMax, hok0, hok1⟩
    have hm0 : (Eq ((List.replicate (okmLen + hkdfExpandWorkBytes512) 0).At pOut) ⋆
        (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m := by
      dsimp only [arenaMem] at hm; rw [sep_emp, hOut] at hm; exact sep_cast hm (by ac_rfl)
    have hr1 := sep_eq_rep_to_region hm0
    refine hkdfExpandSha512_wp (Γ := sha512Env)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _ ?_
    dsimp only [hkdfExpandSha512Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hkdfExpandSha512Spec]
    rw [ite_eq_left hvExp, hbvL]
    refine ⟨b0, b1, arenaMem inRest, hbv0.symm, hbv1.symm, sep_cast hr1 (by ac_rfl),
      fun m' hmOut => ?_⟩
    have hlenO : (hkdfExpandSha512 b0 b1 okmLen).length = okmLen :=
      hkdfExpandSha512_length b0 b1 okmLen hokmMax
    rw [sep_assoc, sep_assoc, sep_assoc] at hmOut
    have hro : ArenaReadsOuts m' [(pOut, bOut)] #[(0, okmLen)]
        #[hkdfExpandSha512 b0 b1 okmLen] := ArenaReadsOuts.singleton (by
      have hle64 : (hkdfExpandSha512 b0 b1 okmLen).length ≤ 2 ^ 64 := by
        rw [hlenO]; dsimp [hkdfMaxOkmBytes512] at hokmMax; omega
      simpa [List.getD, hlenO] using loadBytes_sep_At hle64 hmOut)
    exact ⟨#[hkdfExpandSha512 b0 b1 okmLen], hro, rfl, rfl, hlenO,
      fun _ => by simp [hb0, hb1]⟩

/-- Arch-free `NativeProc` for FIPS 180-4 SHA-512. -/
@[expose] public def sha512HashProc : NativeProc where
  unit := sha512Unit
  fn := "sha512_hash"
  abi := sha512HashAbi
  dom := sha512HashDom
  post := sha512HashPost
  spec := sha512Hash_callSpec

/-- Arch-free `NativeProc` for RFC 2104 HMAC-SHA512. -/
@[expose] public def hmacSha512Proc : NativeProc where
  unit := sha512Unit
  fn := "hmac_sha512"
  abi := hmacSha512Abi
  dom := hmacSha512Dom
  post := hmacSha512Post
  spec := hmacSha512_callSpec

/-- Arch-free `NativeProc` for constant-time HMAC-SHA512 verification. -/
@[expose] public def hmacSha512VerifyProc : NativeProc where
  unit := sha512Unit
  fn := "hmac_sha512_verify"
  abi := hmacSha512VerifyAbi
  dom := hmacSha512VerifyDom
  post := hmacSha512VerifyPost
  spec := hmacSha512Verify_callSpec

/-- Arch-free `NativeProc` for RFC 5869 HKDF-Extract-SHA512 (legacy `(salt, ikm)` order). -/
@[expose] public def hkdfExtractSha512Proc : NativeProc where
  unit := sha512Unit
  fn := "hkdf_extract_sha512"
  abi := hmacSha512Abi
  dom := hmacSha512Dom
  post := hkdfExtractSha512Post
  spec := hkdfExtractSha512_callSpec

/-- Arch-free `NativeProc` for BoringSSL `(secret, salt)`-order HKDF-Extract-SHA512. -/
@[expose] public def hkdfExtractSha512BsslProc : NativeProc where
  unit := sha512Unit
  fn := "hkdf_extract_sha512_bssl"
  abi := hmacSha512Abi
  dom := hmacSha512Dom
  post := hkdfExtractSha512BsslPost
  spec := hkdfExtractSha512Bssl_callSpec

/-- Arch-free `NativeProc` for RFC 5869 HKDF-Expand-SHA512 (permitting `prk_len < 64`). -/
@[expose] public def hkdfExpandSha512Proc (okmLen : Nat) : NativeProc where
  unit := sha512Unit
  fn := "hkdf_expand_sha512"
  abi := hkdfExpandSha512Abi okmLen
  dom := hkdfExpandSha512Dom okmLen
  post := hkdfExpandSha512Post okmLen
  spec := hkdfExpandSha512_callSpec okmLen

/-- Domain admission helper for any single byte message (`msg.length ≤ 2^30`). -/
public theorem sha512HashDom_of_bytes (msg : List UInt8) (hm : msg.length ≤ 2 ^ 30) :
    sha512HashDom #[msg] = true := by
  dsimp only [sha512HashDom, nativeArenaDom, NativeAbi.guardDom]
  have hwf : sha512HashAbi.wellFormed 1 = true := by decide
  have hscr : sha512HashAbi.scratch.sum = 64 + hashWorkBytes := by decide
  simp [hwf, hscr, hashWorkBytes, maxNativeArenaBytes]; omega

/-- Domain admission helper for any two byte slices (`key.length ≤ 2^30`, `msg.length ≤ 2^30`). -/
public theorem hmacSha512Dom_of_bytes (key msg : List UInt8)
    (hk : key.length ≤ 2 ^ 30) (hm : msg.length ≤ 2 ^ 30) :
    hmacSha512Dom #[key, msg] = true := by
  dsimp only [hmacSha512Dom, nativeArenaDom, NativeAbi.guardDom]
  have hwf : hmacSha512Abi.wellFormed 2 = true := by decide
  have hscr : hmacSha512Abi.scratch.sum = 64 + hmacWorkBytes := by decide
  simp [hwf, hscr, hmacWorkBytes, maxNativeArenaBytes]; omega

/-- Arch-parametric `Realization` lift for `sha512_hash` (x86-64 or AArch64 `byteSem`). -/
public theorem sha512Hash_realized {sem : NativeSem} (R : Realization sem sha512Unit)
    (hfn : "sha512_hash" ∈ R.exports) :
    R.image.Spec sem sha512HashDom "sha512_hash" sha512HashAbi sha512HashPost :=
  R.lift hfn sha512Hash_callSpec

/-- Arch-parametric `Realization` lift for `hmac_sha512` (x86-64 or AArch64 `byteSem`). -/
public theorem hmacSha512_realized {sem : NativeSem} (R : Realization sem sha512Unit)
    (hfn : "hmac_sha512" ∈ R.exports) :
    R.image.Spec sem hmacSha512Dom "hmac_sha512" hmacSha512Abi hmacSha512Post :=
  R.lift hfn hmacSha512_callSpec

/-- Arch-parametric `Realization` lift for `hkdf_extract_sha512` (`byteSem`). -/
public theorem hkdfExtractSha512_realized {sem : NativeSem} (R : Realization sem sha512Unit)
    (hfn : "hkdf_extract_sha512" ∈ R.exports) :
    R.image.Spec sem hmacSha512Dom "hkdf_extract_sha512" hmacSha512Abi hkdfExtractSha512Post :=
  R.lift hfn hkdfExtractSha512_callSpec

/-- Arch-parametric totality for `sha512_hash` under any `Realization sem sha512Unit`. -/
public theorem sha512Hash_exists_returns {sem : NativeSem} (R : Realization sem sha512Unit)
    (hfn : "sha512_hash" ∈ R.exports) {msg : List UInt8} (hm : msg.length ≤ 2 ^ 30) :
    ∃ obs, R.image.Returns sem "sha512_hash" sha512HashAbi #[msg] obs ∧
      sha512HashProc.Returns #[msg] obs ∧ sha512HashPost #[msg] obs :=
  R.exists_returns (P := sha512HashProc) hfn (sha512HashDom_of_bytes msg hm)

/-- Arch-parametric totality for `hmac_sha512` under any `Realization sem sha512Unit`. -/
public theorem hmacSha512_exists_returns {sem : NativeSem} (R : Realization sem sha512Unit)
    (hfn : "hmac_sha512" ∈ R.exports) {key msg : List UInt8}
    (hk : key.length ≤ 2 ^ 30) (hm : msg.length ≤ 2 ^ 30) :
    ∃ obs, R.image.Returns sem "hmac_sha512" hmacSha512Abi #[key, msg] obs ∧
      hmacSha512Proc.Returns #[key, msg] obs ∧ hmacSha512Post #[key, msg] obs :=
  R.exists_returns (P := hmacSha512Proc) hfn (hmacSha512Dom_of_bytes key msg hk hm)

/-- Arch-parametric totality for `hkdf_extract_sha512` under any `Realization sem`. -/
public theorem hkdfExtractSha512_exists_returns {sem : NativeSem}
    (R : Realization sem sha512Unit) (hfn : "hkdf_extract_sha512" ∈ R.exports)
    {salt ikm : List UInt8} (hs : salt.length ≤ 2 ^ 30) (hi : ikm.length ≤ 2 ^ 30) :
    ∃ obs, R.image.Returns sem "hkdf_extract_sha512" hmacSha512Abi #[salt, ikm] obs ∧
      hkdfExtractSha512Proc.Returns #[salt, ikm] obs ∧ hkdfExtractSha512Post #[salt, ikm] obs :=
  R.exists_returns (P := hkdfExtractSha512Proc) hfn (hmacSha512Dom_of_bytes salt ikm hs hi)

/-- Domain admission helper for `hmac_sha512_verify`. -/
public theorem hmacSha512VerifyDom_of_bytes (tag key msg : List UInt8) (ht : tag.length = 64)
    (hk : key.length ≤ 2 ^ 30) (hm : msg.length ≤ 2 ^ 30) :
    hmacSha512VerifyDom #[tag, key, msg] = true := by
  dsimp only [hmacSha512VerifyDom, NativeAbi.guardDom]
  have hwf : hmacSha512VerifyAbi.wellFormed 3 = true := by decide
  have hscr : hmacSha512VerifyAbi.scratch.toList.sum = hmacSha512VerifyWorkBytes := by decide
  simp [hwf, hscr, ht, hmacSha512VerifyWorkBytes, maxNativeArenaBytes]; omega

/-- Domain admission helper for `hkdf_expand_sha512` (permits ANY `prk.length ≤ 2^30`,
including `prk.length < 64`!). -/
public theorem hkdfExpandSha512Dom_of_bytes (okmLen : Nat) (prk info : List UInt8)
    (hokm : okmLen ≤ hkdfMaxOkmBytes512) (hp : prk.length ≤ 2 ^ 30) (hi : info.length ≤ 2 ^ 30) :
    hkdfExpandSha512Dom okmLen #[prk, info] = true := by
  simp only [hkdfExpandSha512Dom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, hkdfExpandSha512Abi,
      NativeAbi.ofArgs], ?_, hokm⟩
  simp [hkdfExpandSha512Abi, NativeAbi.ofArgs, hkdfExpandWorkBytes512, hkdfMaxOkmBytes512,
    maxNativeArenaBytes] at hokm ⊢
  omega

/-- Arch-parametric `Realization` lift for `hmac_sha512_verify`. -/
public theorem hmacSha512Verify_realized {sem : NativeSem} (R : Realization sem sha512Unit)
    (hfn : "hmac_sha512_verify" ∈ R.exports) :
    R.image.Spec sem hmacSha512VerifyDom "hmac_sha512_verify" hmacSha512VerifyAbi
      hmacSha512VerifyPost :=
  R.lift hfn hmacSha512Verify_callSpec

/-- Arch-parametric `Realization` lift for `hkdf_extract_sha512_bssl`. -/
public theorem hkdfExtractSha512Bssl_realized {sem : NativeSem} (R : Realization sem sha512Unit)
    (hfn : "hkdf_extract_sha512_bssl" ∈ R.exports) :
    R.image.Spec sem hmacSha512Dom "hkdf_extract_sha512_bssl" hmacSha512Abi
      hkdfExtractSha512BsslPost :=
  R.lift hfn hkdfExtractSha512Bssl_callSpec

/-- Arch-parametric `Realization` lift for `hkdf_expand_sha512`. -/
public theorem hkdfExpandSha512_realized {sem : NativeSem} (R : Realization sem sha512Unit)
    (okmLen : Nat) (hfn : "hkdf_expand_sha512" ∈ R.exports) :
    R.image.Spec sem (hkdfExpandSha512Dom okmLen) "hkdf_expand_sha512"
      (hkdfExpandSha512Abi okmLen) (hkdfExpandSha512Post okmLen) :=
  R.lift hfn (hkdfExpandSha512_callSpec okmLen)

public theorem sha512Hash_realized_sound {sem : NativeSem} (R : Realization sem sha512Unit)
    (hfn : "sha512_hash" ∈ R.exports) {ins : NativeInputs} (hdom : sha512HashDom ins = true)
    {obs : NativeObs} (hrun : R.image.Returns sem "sha512_hash" sha512HashAbi ins obs) :
    sha512HashPost ins obs :=
  CodeImage.post_of_returns (sha512Hash_realized R hfn) hdom hrun

public theorem hmacSha512_realized_sound {sem : NativeSem} (R : Realization sem sha512Unit)
    (hfn : "hmac_sha512" ∈ R.exports) {ins : NativeInputs} (hdom : hmacSha512Dom ins = true)
    {obs : NativeObs} (hrun : R.image.Returns sem "hmac_sha512" hmacSha512Abi ins obs) :
    hmacSha512Post ins obs :=
  CodeImage.post_of_returns (hmacSha512_realized R hfn) hdom hrun

public theorem hmacSha512Verify_realized_sound {sem : NativeSem} (R : Realization sem sha512Unit)
    (hfn : "hmac_sha512_verify" ∈ R.exports) {ins : NativeInputs}
    (hdom : hmacSha512VerifyDom ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem "hmac_sha512_verify" hmacSha512VerifyAbi ins obs) :
    hmacSha512VerifyPost ins obs :=
  CodeImage.post_of_returns (hmacSha512Verify_realized R hfn) hdom hrun

public theorem hkdfExtractSha512Bssl_realized_sound {sem : NativeSem}
    (R : Realization sem sha512Unit) (hfn : "hkdf_extract_sha512_bssl" ∈ R.exports)
    {ins : NativeInputs} (hdom : hmacSha512Dom ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem "hkdf_extract_sha512_bssl" hmacSha512Abi ins obs) :
    hkdfExtractSha512BsslPost ins obs :=
  CodeImage.post_of_returns (hkdfExtractSha512Bssl_realized R hfn) hdom hrun

public theorem hkdfExpandSha512_realized_sound {sem : NativeSem} (R : Realization sem sha512Unit)
    (okmLen : Nat) (hfn : "hkdf_expand_sha512" ∈ R.exports) {ins : NativeInputs}
    (hdom : hkdfExpandSha512Dom okmLen ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem "hkdf_expand_sha512" (hkdfExpandSha512Abi okmLen) ins obs) :
    hkdfExpandSha512Post okmLen ins obs :=
  CodeImage.post_of_returns (hkdfExpandSha512_realized R okmLen hfn) hdom hrun

/-- Arch-parametric totality for `hmac_sha512_verify`. -/
public theorem hmacSha512Verify_exists_returns {sem : NativeSem}
    (R : Realization sem sha512Unit) (hfn : "hmac_sha512_verify" ∈ R.exports)
    {tag key msg : List UInt8} (ht : tag.length = 64) (hk : key.length ≤ 2 ^ 30)
    (hm : msg.length ≤ 2 ^ 30) :
    ∃ obs, R.image.Returns sem "hmac_sha512_verify" hmacSha512VerifyAbi #[tag, key, msg] obs ∧
      hmacSha512VerifyProc.Returns #[tag, key, msg] obs ∧
      hmacSha512VerifyPost #[tag, key, msg] obs :=
  R.exists_returns (P := hmacSha512VerifyProc) hfn
    (hmacSha512VerifyDom_of_bytes tag key msg ht hk hm)

/-- Arch-parametric totality for `hkdf_extract_sha512_bssl`. -/
public theorem hkdfExtractSha512Bssl_exists_returns {sem : NativeSem}
    (R : Realization sem sha512Unit) (hfn : "hkdf_extract_sha512_bssl" ∈ R.exports)
    {secret salt : List UInt8} (hsec : secret.length ≤ 2 ^ 30) (hs : salt.length ≤ 2 ^ 30) :
    ∃ obs, R.image.Returns sem "hkdf_extract_sha512_bssl" hmacSha512Abi #[secret, salt] obs ∧
      hkdfExtractSha512BsslProc.Returns #[secret, salt] obs ∧
      hkdfExtractSha512BsslPost #[secret, salt] obs :=
  R.exists_returns (P := hkdfExtractSha512BsslProc) hfn (hmacSha512Dom_of_bytes secret salt hsec hs)

/-- Arch-parametric totality for `hkdf_expand_sha512` (including short `prk.length < 64`!). -/
public theorem hkdfExpandSha512_exists_returns {sem : NativeSem}
    (R : Realization sem sha512Unit) (okmLen : Nat) (hfn : "hkdf_expand_sha512" ∈ R.exports)
    {prk info : List UInt8} (hokm : okmLen ≤ hkdfMaxOkmBytes512)
    (hp : prk.length ≤ 2 ^ 30) (hi : info.length ≤ 2 ^ 30) :
    ∃ obs, R.image.Returns sem "hkdf_expand_sha512" (hkdfExpandSha512Abi okmLen) #[prk, info] obs ∧
      (hkdfExpandSha512Proc okmLen).Returns #[prk, info] obs ∧
      hkdfExpandSha512Post okmLen #[prk, info] obs :=
  R.exists_returns (P := hkdfExpandSha512Proc okmLen) hfn
    (hkdfExpandSha512Dom_of_bytes okmLen prk info hokm hp hi)

/-- End-to-end BoringSSL `(secret, salt)` HKDF-SHA512 Extract-then-Expand composition theorem. -/
public theorem realization_hkdf_extract_expand512 {sem₁ sem₂ : NativeSem}
    (R₁ : Realization sem₁ sha512Unit) (R₂ : Realization sem₂ sha512Unit)
    (hExp₁ : "hkdf_extract_sha512_bssl" ∈ R₁.exports) (hExp₂ : "hkdf_expand_sha512" ∈ R₂.exports)
    {secret salt info : List UInt8} {okmLen : Nat} {obsExt obsExp : NativeObs}
    (hdomExt : hmacSha512Dom #[secret, salt] = true)
    (hrunExt : R₁.image.Returns sem₁ "hkdf_extract_sha512_bssl" hmacSha512Abi
      #[secret, salt] obsExt)
    (hdomExp : hkdfExpandSha512Dom okmLen #[obsExt.outs[0]!, info] = true)
    (hrunExp : R₂.image.Returns sem₂ "hkdf_expand_sha512"
      (hkdfExpandSha512Abi okmLen) #[obsExt.outs[0]!, info] obsExp) :
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hkdfExtractSha512Bssl secret salt ∧
    obsExp.outs[0]! = hkdfSha512 salt secret info okmLen := by
  have hpost1 := hkdfExtractSha512Bssl_realized_sound R₁ hExp₁ hdomExt hrunExt
  have hpost2 := hkdfExpandSha512_realized_sound R₂ okmLen hExp₂ hdomExp hrunExp
  dsimp only [hkdfExtractSha512BsslPost, hmacLikePost] at hpost1
  dsimp only [hkdfExpandSha512Post] at hpost2
  have ho1 : obsExt.outs[0]! = hkdfExtractSha512Bssl secret salt := hpost1.2.2.2 (by simp)
  have ho2 : obsExp.outs[0]! = hkdfSha512 salt secret info okmLen := by
    rw [hpost2.2.2.2 (by simp), ho1, hkdfExtractSha512Bssl_eq_hkdfExtractSha512]; rfl
  exact ⟨hpost1.1, hpost2.1, ho1, ho2⟩

#assert_std3 sha512Mod_ok
#assert_std3 sha512Mod_ct_ok
#assert_std3 sha512FiExec_ct
#assert_std3 sha512FiExec_isCT
#assert_std3 sha512FiExec_noninterference
#assert_std3 sha512FiExecCtSpec_nonvacuous
#assert_std3 sha512_doitSafe
#assert_std3 sha512CompressW_wp_and_ct
#assert_std3 sha512Hash_wp_and_ct
#assert_std3 hmacSha512_wp_and_ct
#assert_std3 hmacSha512Verify_wp_and_ct
#assert_std3 hkdfExtractSha512_wp_and_ct
#assert_std3 hkdfExtractSha512Bssl_wp_and_ct
#assert_std3 hkdfExpandSha512_wp_and_ct
#assert_std3 hmacSha512Verify_noninterference
#assert_std3 hkdfExpandSha512_noninterference
#assert_std3 sha512Fi_spec6At
#assert_std3 sha512HashProc
#assert_std3 hmacSha512Proc
#assert_std3 hmacSha512VerifyProc
#assert_std3 hkdfExtractSha512Proc
#assert_std3 hkdfExtractSha512BsslProc
#assert_std3 hkdfExpandSha512Proc
#assert_std3 sha512Hash_realized
#assert_std3 hmacSha512_realized
#assert_std3 hmacSha512Verify_realized
#assert_std3 hkdfExtractSha512_realized
#assert_std3 hkdfExtractSha512Bssl_realized
#assert_std3 hkdfExpandSha512_realized
#assert_std3 sha512Hash_exists_returns
#assert_std3 hmacSha512_exists_returns
#assert_std3 hmacSha512Verify_exists_returns
#assert_std3 hkdfExtractSha512_exists_returns
#assert_std3 hkdfExtractSha512Bssl_exists_returns
#assert_std3 hkdfExpandSha512_exists_returns
#assert_std3 realization_hkdf_extract_expand512

end LeanQbe.T.Examples.Crypto.Sha512
