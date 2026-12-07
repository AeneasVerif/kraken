/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.Proofs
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

/-- Closed contract environment covering all 12 functions of `sha512Mod`. -/
@[expose] public def sha512Env : Env :=
  fun f as bs => match f, as, bs with
    | "sha512_init_k", [Ty.bits 64], [] => sha512InitKSpec
    | "sha512_init_iv", [Ty.bits 64], [] => sha512InitIvSpec
    | "sha512_store_be", [Ty.bits 64, Ty.bits 64], [] => sha512StoreBeSpec
    | "sha512_compress_w", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressWSpec
    | "sha512_compress", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha512CompressSpec
    | "sha512_compress_blocks",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressBlocksSpec
    | "sha512_finalize_tail",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512FinalizeTailSpec
    | "sha512_hash_k", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => sha512HashKSpec
    | "sha512_hash", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        sha512HashSpec
    | "hmac_sha512", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => hmacSha512Spec
    | "hkdf_extract_sha512",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hkdfExtractSha512Spec
    | "sha512_fi_exec",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        sha512FiExecSpec
    | _, _, _ => fun _ _ _ _ => False

public theorem sha512InitK_wf : Fn.Wf sha512InitKFn := by t_wf_reify
public theorem sha512InitIv_wf : Fn.Wf sha512InitIvFn := by t_wf_reify
public theorem sha512StoreBe_wf : Fn.Wf sha512StoreBeFn := by t_wf_reify
public theorem sha512CompressW_wf : Fn.Wf sha512CompressWFn := by t_wf_reify
public theorem sha512Compress_wf : Fn.Wf sha512CompressFn := by t_wf_reify
public theorem sha512CompressBlocks_wf : Fn.Wf sha512CompressBlocksFn := by t_wf_reify
public theorem sha512FinalizeTail_wf : Fn.Wf sha512FinalizeTailFn := by t_wf_reify
public theorem sha512HashK_wf : Fn.Wf sha512HashKFn := by t_wf_reify
public theorem sha512Hash_wf : Fn.Wf sha512HashFn := by t_wf_reify
public theorem hmacSha512_wf : Fn.Wf hmacSha512Fn := by t_wf_reify
public theorem hkdfExtractSha512_wf : Fn.Wf hkdfExtractSha512Fn := by t_wf_reify
public theorem sha512FiExec_wf : Fn.Wf sha512FiExecFn := by t_wf_reify

public theorem sha512Mod_acyclic : sha512Mod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate covering all 12 procedures of `sha512Mod` (`<= std3`). -/
public theorem sha512Mod_ok : ModuleOk sha512Env sha512Mod :=
  Module.moduleOk_of_checkAcyclic sha512Mod_acyclic
    (fun _ h => by
      simp only [sha512Mod, sha512Fns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sha512InitK_wf
      · exact sha512InitIv_wf
      · exact sha512StoreBe_wf
      · exact sha512CompressW_wf
      · exact sha512Compress_wf
      · exact sha512CompressBlocks_wf
      · exact sha512FinalizeTail_wf
      · exact sha512HashK_wf
      · exact sha512Hash_wf
      · exact hmacSha512_wf
      · exact hkdfExtractSha512_wf
      · exact sha512FiExec_wf)
    (fun _ h xs m Q X hc => by
      simp only [sha512Mod, sha512Fns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sha512InitK_wp sha512Env xs m Q X hc
      · exact sha512InitIv_wp sha512Env xs m Q X hc
      · exact sha512StoreBe_wp sha512Env xs m Q X hc
      · exact sha512CompressW_wp sha512Env xs m Q X hc
      · exact sha512Compress_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          xs m Q X hc
      · exact sha512CompressBlocks_wp (Γ := sha512Env) (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha512FinalizeTail_wp (Γ := sha512Env) (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha512HashK_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha512Hash_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacSha512_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExtractSha512_wp (Γ := sha512Env) (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha512FiExec_wp (Γ := sha512Env) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc)

/-! ## 2. DOIT Static Safety & Conjunctive WP + Constant-Time Certificates (`<= std3`) -/

private theorem doit_initK : fnIsDoitSafe sha512InitKFn = true := by t_kernel_rfl
private theorem doit_initIv : fnIsDoitSafe sha512InitIvFn = true := by t_kernel_rfl
private theorem doit_storeBe : fnIsDoitSafe sha512StoreBeFn = true := by t_kernel_rfl
private theorem doit_compressW : fnIsDoitSafe sha512CompressWFn = true := by t_kernel_rfl
private theorem doit_compress : fnIsDoitSafe sha512CompressFn = true := by t_kernel_rfl
private theorem doit_compressBlocks : fnIsDoitSafe sha512CompressBlocksFn = true := by t_kernel_rfl
private theorem doit_finalizeTail : fnIsDoitSafe sha512FinalizeTailFn = true := by t_kernel_rfl
private theorem doit_hashK : fnIsDoitSafe sha512HashKFn = true := by t_kernel_rfl
private theorem doit_hash : fnIsDoitSafe sha512HashFn = true := by t_kernel_rfl
private theorem doit_hmac : fnIsDoitSafe hmacSha512Fn = true := by t_kernel_rfl
private theorem doit_hkdf : fnIsDoitSafe hkdfExtractSha512Fn = true := by t_kernel_rfl
private theorem doit_fiExec : fnIsDoitSafe sha512FiExecFn = true := by t_kernel_rfl

/-- Every procedure in `sha512Mod` uses exclusively data-oblivious integer/memory opcodes. -/
public theorem sha512_doitSafe : sha512Mod.fns.all fnIsDoitSafe = true := by
  simp only [sha512Mod, sha512Fns, List.all_cons, List.all_nil, Bool.and_true, doit_initK,
    doit_initIv, doit_storeBe, doit_compressW, doit_compress, doit_compressBlocks,
    doit_finalizeTail, doit_hashK, doit_hash, doit_hmac, doit_hkdf, doit_fiExec]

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
    _ m _ _ hspec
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
    (fun _ _ _ _ h => h) _ m _ _ hspec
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
  have hSplit : sha512Mod.fns =
      [sha512InitKFn, sha512InitIvFn, sha512StoreBeFn, sha512CompressWFn, sha512CompressFn,
        sha512CompressBlocksFn, sha512FinalizeTailFn, sha512HashKFn, sha512HashFn, hmacSha512Fn,
        hkdfExtractSha512Fn] ++ sha512FiExecFn :: [] := rfl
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

/-- Verified QBE unit containing all 12 SHA-512 / HMAC-SHA512 / HKDF-Extract functions. -/
@[expose] public def sha512Unit : QbeUnit :=
  ⟨sha512Mod, sha512Env, sha512Mod_ok⟩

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
  refine sha512Hash_wp (Γ := sha512Unit.env)
    (fun _ _ _ _ h => by simpa [sha512Unit, sha512Env] using h)
    (fun _ _ _ _ h => by simpa [sha512Unit, sha512Env] using h) _ m _ _ ?_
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
      (fun _ _ _ _ h => h) xs m Q X h)

/-- Arch-free `QbeCallSpec` for `hkdf_extract_sha512`. -/
public theorem hkdfExtractSha512_callSpec :
    QbeCallSpec sha512Unit "hkdf_extract_sha512" hmacSha512Abi hmacSha512Dom
      hkdfExtractSha512Post :=
  hmacLike_callSpec "hkdf_extract_sha512" hkdfExtractSha512Fn.body hkdfExtractSha512
    (fun k bs => by rw [hkdfExtractSha512_eq_hmacSha512]; exact sha512_length _)
    (by simp [sha512Mod, sha512Fns, hkdfExtractSha512Fn])
    (fun xs m Q X h => hkdfExtractSha512_wp (Γ := sha512Env) (fun _ _ _ _ h' => h') xs m Q X h)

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

/-- Arch-free `NativeProc` for RFC 5869 HKDF-Extract-SHA512. -/
@[expose] public def hkdfExtractSha512Proc : NativeProc where
  unit := sha512Unit
  fn := "hkdf_extract_sha512"
  abi := hmacSha512Abi
  dom := hmacSha512Dom
  post := hkdfExtractSha512Post
  spec := hkdfExtractSha512_callSpec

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

#assert_std3 sha512Mod_ok
#assert_std3 sha512_doitSafe
#assert_std3 sha512CompressW_wp_and_ct
#assert_std3 sha512Hash_wp_and_ct
#assert_std3 hmacSha512_wp_and_ct
#assert_std3 hkdfExtractSha512_wp_and_ct
#assert_std3 sha512Fi_spec6At
#assert_std3 sha512HashProc
#assert_std3 hmacSha512Proc
#assert_std3 hkdfExtractSha512Proc
#assert_std3 sha512Hash_realized
#assert_std3 hmacSha512_realized
#assert_std3 hkdfExtractSha512_realized
#assert_std3 sha512Hash_exists_returns
#assert_std3 hmacSha512_exists_returns
#assert_std3 hkdfExtractSha512_exists_returns

end LeanQbe.T.Examples.Crypto.Sha512
