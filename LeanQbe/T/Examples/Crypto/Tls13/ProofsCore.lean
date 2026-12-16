/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Crypto.Tls13.ProofsCoreBase
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.BytesWord
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
/-! # Core TLS 1.3 `KeySched256` & `RecordChaCha` WP / `ModuleOk` Proofs -/
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace LeanQbe.T.Examples.Crypto.Tls13
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.CtKit
open CoreAux
open scoped LeanQbe.T.FC
private theorem tls13DeriveSecret256_wf : Fn.Wf tls13DeriveSecret256Fn := by t_wf_reify
private theorem tls13DeriveKeyIv256_wf : Fn.Wf tls13DeriveKeyIv256Fn := by t_wf_reify
private theorem tls13KeySched256Entry_wf : Fn.Wf tls13KeySched256EntryFn := by t_wf_reify
private theorem tls13RecordSealChaCha20_wf : Fn.Wf tls13RecordSealChaCha20Fn := by t_wf_reify
private theorem tls13RecordOpenChaCha20_wf : Fn.Wf tls13RecordOpenChaCha20Fn := by t_wf_reify
/-! ### 3B. `tls13_key_schedule_sha256` Combinators, WP, & `tls13KeySched256Mod_ok` -/
/-- Exact 496-byte serialized output of `tls13_key_schedule_sha256` (`out_ws[0..496)`). -/
@[expose] public def tls13KeySched256Out (ecdhe32 chSh32 chSf32 : List UInt8) : List UInt8 :=
  let ks := computeKeySchedule .aes128GcmSha256 none ecdhe32 chSh32 chSf32
  ks.earlySecret ++ ks.derivedEarly ++ ks.handshakeSecret ++
  ks.clientHsTraffic ++ ks.serverHsTraffic ++
  (ks.clientHsKeys.key ++ ks.clientHsKeys.iv) ++ (ks.serverHsKeys.key ++ ks.serverHsKeys.iv) ++
  ks.clientFinishedKey ++ ks.serverFinishedKey ++ ks.derivedHs ++ ks.masterSecret ++
  ks.clientAppTraffic ++ ks.serverAppTraffic ++
  (ks.clientAppKeys.key ++ ks.clientAppKeys.iv) ++ (ks.serverAppKeys.key ++ ks.serverAppKeys.iv) ++
  tls13FinishedVerifyData .sha256 ks.clientFinishedKey chSf32
public theorem tls13KeySched256Out_length (ecdhe32 chSh32 chSf32 : List UInt8) :
    (tls13KeySched256Out ecdhe32 chSh32 chSf32).length = 496 := by
  rcases computeKeySchedule_lengths .aes128GcmSha256 none ecdhe32 chSh32 chSf32 with
    ⟨h0, h1, h2, h3, h4, h5k, h5i, h6k, h6i, h7, h8, h9, h10, h11, h12, h13k, h13i, h14k, h14i⟩
  have hv : (tls13FinishedVerifyData .sha256
      (computeKeySchedule .aes128GcmSha256 none ecdhe32 chSh32 chSf32).clientFinishedKey
      chSf32).length = 32 := Tls13Hash.hmac_length .sha256 _ _
  dsimp only [tls13KeySched256Out]
  simp only [List.length_append, h0, h1, h2, h3, h4, h5k, h5i, h6k, h6i, h7, h8, h9, h10, h11,
    h12, h13k, h13i, h14k, h14i, hv]; rfl
private theorem split_tmp1408_ext (tmpWork : BitVec 64) :
    region tmpWork 1408 = (region tmpWork 32 ⋆ region (tmpWork + 32#64) HmacHkdf.hmacWorkBytes ⋆
      region (tmpWork + 608#64) 800) := by
  rw [show (1408 : Nat) = 32 + (576 + 800) from rfl, region_split (by decide),
    region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; sep_perm
private theorem collapse_tmp1408_ext {tmpWork : BitVec 64} {prkBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : prkBs.length = 32)
    (hm : ((Eq (prkBs.At tmpWork) ⋆
      Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmpWork + 32#64)) ⋆
      region (tmpWork + 608#64) 800) ⋆ R) m) : (region tmpWork 1408 ⋆ R) m := by
  rw [split_tmp1408_ext tmpWork]; sep_frame hm using [bytes_to_reg hp, rep0_to_reg]
private theorem extractSlotK256_core_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hExt : HasSpec Γ "hkdf_extract_sha256" hkdfExtractAliasSpec)
    (hCopy : HasSpec Γ "hmac_copy_bytes" HmacHkdf.hmacCopyBytesSpec)
    {outBase tmpWork salt ikm : BitVec 64} {outOff : Nat} {prkBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (hprkLen : prkBs.length = 32)
    (hCall : ∀ R1, (region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region tmpWork 32 ⋆
        region (tmpWork + 32#64) HmacHkdf.hmacWorkBytes ⋆ region (tmpWork + 608#64) 800 ⋆ R) m →
      R1 = (region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region (tmpWork + 608#64) 800 ⋆ R) →
      hkdfExtractAliasSpec (tmpWork, salt, 32#64, ikm, 32#64, tmpWork + 32#64, ()) m
        (fun (r, ()) m1 => r = 1#64 ∧ (Eq (prkBs.At tmpWork) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmpWork + 32#64)) ⋆ R1) m1) X)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region tmpWork 1408 ⋆ R) m)
    (hk : ∀ m', (Eq (prkBs.At (outBase + BitVec.ofNat 64 outOff)) ⋆ region tmpWork 1408 ⋆ R) m' →
      wp Γ Q X (k 1#64) m') :
    wp Γ Q X (extractSlotK false outBase tmpWork salt ikm 1#64 outOff 32 k) m := by
  dsimp only [extractSlotK, callHkdfExtractK, callHashCopyK]
  simp only [Bool.false_eq_true, ↓reduceIte]; rw [split_tmp1408_ext tmpWork] at hm
  let R1 := region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region (tmpWork + 608#64) 800 ⋆ R
  refine wp_step_copy _ _ (wp_step_copy _ _ (wp_step_add _ _ _ ?_)); dsimp only [Arg.val]
  refine HmacHkdf.stepCall (fun (r, ()) m1 => r = 1#64 ∧ (Eq (prkBs.At tmpWork) ⋆
      Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmpWork + 32#64)) ⋆ R1) m1)
    (hExt _ m _ X (hCall R1 (by fperm hm) rfl)) fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_; subst hr
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine HmacHkdf.stepCopy_wp hCopy (n := 32) rfl (by rw [hprkLen]; exact Nat.le_refl _)
    (by rw [hprkLen]; decide) (by fperm [R1] hm1) fun m2 hm2 => ?_
  rw [List.take_of_length_le (by rw [hprkLen]; exact Nat.le_refl _)] at hm2
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, vals, Arg.val, lift2]
  rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]
  exact hk m2 (by fperm [bytes] (collapse_tmp1408_ext (tmpWork := tmpWork)
    (R := Eq (prkBs.At (outBase + BitVec.ofNat 64 outOff)) ⋆ R) hprkLen (by fperm [bytes] hm2)))
private theorem extractSlotK256_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hExt : HasSpec Γ "hkdf_extract_sha256" hkdfExtractAliasSpec)
    (hCopy : HasSpec Γ "hmac_copy_bytes" HmacHkdf.hmacCopyBytesSpec)
    {outBase tmpWork salt ikm : BitVec 64} {outOff : Nat} {sbs ibs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (hsLen : sbs.length = 32) (hiLen : ibs.length = 32)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region tmpWork 1408 ⋆
      Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R) m)
    (hk : ∀ m', (Eq ((HmacHkdf.hkdfExtract sbs ibs).At (outBase + BitVec.ofNat 64 outOff)) ⋆
      region tmpWork 1408 ⋆ Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R) m' → wp Γ Q X (k 1#64) m') :
    wp Γ Q X (extractSlotK false outBase tmpWork salt ikm 1#64 outOff 32 k) m :=
  extractSlotK256_core_wp (R := Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R) hExt hCopy
    (HmacHkdf.hkdfExtract_length sbs ibs)
    (fun R1 hm1 hR1 => Or.inl (by
      dsimp only [HmacHkdf.hkdfExtractSpec]; rw [ite_eq_left (by decide)]
      let Rext := region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region (tmpWork + 608#64) 800 ⋆ R
      exact ⟨sbs, ibs, Rext, hsLen.symm, hiLen.symm, by fperm [Rext] hm1,
        fun _ h => ⟨rfl, by rw [hR1]; fperm [Rext] h⟩⟩))
    (by fperm hm) (fun m' hm' => hk m' (by fperm hm'))
private theorem deriveSecretSlotK256_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDer : HasSpec Γ "tls13_derive_secret_sha256" tls13DeriveSecret256Spec)
    (hCopy : HasSpec Γ "hmac_copy_bytes" HmacHkdf.hmacCopyBytesSpec)
    {outBase tmpWork lblStr secret thash : BitVec 64} {outOff rem nextOff nextRem thashLen : Nat}
    {label secBs thBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (ho : outOff + 32 = nextOff) (hr : 32 + nextRem = rem) (hfit : rem ≤ 2 ^ 64)
    (hLblLe : label.length ≤ 64) (hSecLen : secBs.length = 32)
    (hThLen : thBs.length = thashLen) (hThLe : thashLen ≤ 255)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) rem ⋆ region tmpWork 1408 ⋆
      region lblStr 64 ⋆ Eq (secBs.At secret) ⋆ Eq (thBs.At thash) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((deriveSecret .sha256 secBs label thBs).At (outBase + BitVec.ofNat 64 outOff)) ⋆
        region (outBase + BitVec.ofNat 64 nextOff) nextRem ⋆ region tmpWork 1408 ⋆
        region lblStr 64 ⋆ Eq (secBs.At secret) ⋆ Eq (thBs.At thash) ⋆ R) m' →
        wp Γ Q X (k 1#64) m') :
    wp Γ Q X (deriveSecretSlotK false outBase tmpWork lblStr secret thash 1#64
      outOff label thashLen k) m := by
  dsimp only [deriveSecretSlotK, callDeriveSecretK, callHashCopyK]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [rpeel outOff 32 nextOff nextRem ho hr hfit] at hm
  have hspLbl : region lblStr 64 = (region lblStr label.length ⋆
      region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length)) := by
    have h := region_split (a := lblStr) (n1 := label.length) (n2 := 64 - label.length)
      (by rw [Nat.add_sub_of_le hLblLe]; decide)
    rwa [Nat.add_sub_of_le hLblLe] at h
  rw [hspLbl, region_split (a := tmpWork) (n1 := 1232) (n2 := 176) (by decide)] at hm
  refine storeBytesAtK_wp 0 label (le64 hLblLe (by decide))
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        change (region lblStr label.length ⋆ _) m; fperm [tls13DeriveSecret256WorkBytes] hm)
    fun m1 hm1 => ?_; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm1
  let R1 := region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length) ⋆
    region (outBase + BitVec.ofNat 64 outOff) 32 ⋆
    region (outBase + BitVec.ofNat 64 nextOff) nextRem ⋆ region (tmpWork + 1232#64) 176 ⋆ R
  have hdsLen := deriveSecret_length .sha256 secBs label thBs
  refine wp_step_copy _ _ (wp_step_copy _ _ (wp_step_copy _ _ ?_)); dsimp only [Arg.val]
  refine HmacHkdf.stepCall (fun (r, ()) m2 => r = 1#64 ∧
      (Eq ((deriveSecret .sha256 secBs label thBs).At tmpWork) ⋆
        region (tmpWork + 32#64) (tls13DeriveSecret256WorkBytes - 32) ⋆
        Eq (secBs.At secret) ⋆ Eq (label.At lblStr) ⋆ Eq (thBs.At thash) ⋆ R1) m2)
    (hDer _ m1 _ X (by
      dsimp only [tls13DeriveSecret256Spec, vals, Arg.val]
      have hlBv := bv64_ofNat_toNat_lt (lt64 hLblLe (by decide))
      have htBv := bv64_ofNat_toNat_lt (lt64 hThLe (by decide))
      rw [ite_eq_left ⟨hlBv.symm ▸ Nat.le_trans hLblLe (by decide), htBv.symm ▸ hThLe⟩]
      exact ⟨secBs, label, thBs, R1, hSecLen, hlBv, htBv.trans hThLen.symm,
        by fperm [R1, tls13DeriveSecret256WorkBytes] hm1, fun _ h => ⟨rfl, h⟩⟩))
    fun ⟨r, ⟨⟩⟩ m2 ⟨hr, hm2⟩ => ?_; subst hr
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine HmacHkdf.stepCopy_wp hCopy (n := 32) rfl (by rw [hdsLen]; exact Nat.le_refl _)
    (by rw [hdsLen]; decide) (by fperm [R1] hm2) fun m3 hm3 => ?_
  rw [List.take_of_length_le (by rw [hdsLen]; exact Nat.le_refl _)] at hm3
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, vals, Arg.val, lift2]
  rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]; refine hk m3 ?_
  rw [show region tmpWork 1408 =
      (region tmpWork 32 ⋆ region (tmpWork + 32#64) 1200 ⋆ region (tmpWork + 1232#64) 176) by
    rw [show (1408 : Nat) = 32 + (1200 + 176) from rfl, region_split (by decide),
      region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; sep_perm,
    hspLbl]
  sep_frame [bytes, tls13DeriveSecret256WorkBytes] hm3 using
    [bytes_to_reg (n := 32) hdsLen, bytes_to_reg (rfl : label.length = label.length)]
private theorem deriveKeyIvSlotK256_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hKv : HasSpec Γ "tls13_derive_key_iv_aes128" tls13DeriveKeyIv256Spec)
    (hCopy : HasSpec Γ "hmac_copy_bytes" HmacHkdf.hmacCopyBytesSpec)
    {outBase tmpWork : BitVec 64} {outOff rem nextOff nextRem trOff : Nat} {trBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (ho : outOff + 28 = nextOff) (hr : 28 + nextRem = rem) (hfit : rem ≤ 2 ^ 64)
    (htrLen : trBs.length = 32)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) rem ⋆ region tmpWork 1408 ⋆
      Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R) m)
    (hk : let tk := deriveTrafficKeys .aes128GcmSha256 trBs
      ∀ m', (Eq ((tk.key ++ tk.iv).At (outBase + BitVec.ofNat 64 outOff)) ⋆
        region (outBase + BitVec.ofNat 64 nextOff) nextRem ⋆ region tmpWork 1408 ⋆
        Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R) m' → wp Γ Q X (k 1#64) m') :
    wp Γ Q X (deriveKeyIvSlotK false outBase tmpWork 1#64 outOff trOff k) m := by
  dsimp only [deriveKeyIvSlotK, callDeriveKeyIvK, callHashCopyK]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [rpeel outOff 28 nextOff nextRem ho hr hfit,
    region_split (a := tmpWork) (n1 := 768) (n2 := 640) (by decide)] at hm
  let tk := deriveTrafficKeys .aes128GcmSha256 trBs
  have htkL : (tk.key ++ tk.iv).length = 28 := by
    rcases deriveTrafficKeys_lengths .aes128GcmSha256 trBs with ⟨h1, h2⟩
    dsimp only [tk]; rw [List.length_append, h1, h2]; rfl
  let R1 := region (outBase + BitVec.ofNat 64 outOff) 28 ⋆
    region (outBase + BitVec.ofNat 64 nextOff) nextRem ⋆ region (tmpWork + 768#64) 640 ⋆ R
  refine wp_step_copy _ _ (wp_step_add _ _ _ ?_); dsimp only [Arg.val]
  refine HmacHkdf.stepCall (fun (r, ()) m1 => r = 1#64 ∧ (Eq ((tk.key ++ tk.iv).At tmpWork) ⋆
      region (tmpWork + 28#64) (tls13DeriveKeyIv256WorkBytes - 28) ⋆
      Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R1) m1)
    (hKv _ m _ X ⟨trBs, R1, htrLen,
      by dsimp only [vals, Arg.val]; fperm [R1, tls13DeriveKeyIv256WorkBytes] hm,
      fun _ h => ⟨rfl, h⟩⟩) fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_; subst hr
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine HmacHkdf.stepCopy_wp hCopy (n := 28) rfl (by rw [htkL]; exact Nat.le_refl _)
    (by rw [htkL]; decide) (by fperm [R1] hm1) fun m2 hm2 => ?_
  rw [List.take_of_length_le (by rw [htkL]; exact Nat.le_refl _)] at hm2
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, vals, Arg.val, lift2]
  rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]; refine hk m2 ?_
  rw [show region tmpWork 1408 =
      (region tmpWork 28 ⋆ region (tmpWork + 28#64) 740 ⋆ region (tmpWork + 768#64) 640) by
    rw [show (1408 : Nat) = 28 + (740 + 640) from rfl, region_split (by decide),
      region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; sep_perm]
  sep_frame [bytes, tls13DeriveKeyIv256WorkBytes] hm2 using [bytes_to_reg htkL]
/-- Functional contract for `tls13_key_schedule_sha256`. -/
@[expose] public def tls13KeySched256EntrySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let out_ws := args.1; let ecdhe32 := args.2.1; let ch_sh32 := args.2.2.1
    let ch_sf32 := args.2.2.2.1
    ∃ (ecdheBs chShBs chSfBs : List UInt8) (R : Mem 64 → Prop),
      ecdheBs.length = 32 ∧ chShBs.length = 32 ∧ chSfBs.length = 32 ∧
      (region out_ws tls13KeySched256WorkBytes ⋆
        Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R) m ∧
      ∀ m', (Eq ((tls13KeySched256Out ecdheBs chShBs chSfBs).At out_ws) ⋆
        Eq ((List.replicate 16 0).At (out_ws + 496#64)) ⋆
        Eq ((List.replicate 1536 0).At (out_ws + 512#64)) ⋆
        Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R) m' →
        Q (1#64, ()) m'
private theorem tls13KeySched256Entry_wp (Γ : Env)
    (hZero : HasSpec Γ "hmac_memzero" HmacHkdf.hmacMemzeroSpec)
    (hCopy : HasSpec Γ "hmac_copy_bytes" HmacHkdf.hmacCopyBytesSpec)
    (hHash : HasSpec Γ "sha256_hash" HmacHkdf.sha256HashSpec)
    (hHmac : HasSpec Γ "hmac_sha256" hmacSha256AliasSpec)
    (hExt : HasSpec Γ "hkdf_extract_sha256" hkdfExtractAliasSpec)
    (hDer : HasSpec Γ "tls13_derive_secret_sha256" tls13DeriveSecret256Spec)
    (hKv : HasSpec Γ "tls13_derive_key_iv_aes128" tls13DeriveKeyIv256Spec) :
    ∀ xs m Q X, tls13KeySched256EntrySpec xs m Q X →
      Func.wp Γ tls13KeySched256EntryFn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (ecdhe32 : BitVec 64), (ch_sh32 : BitVec 64),
    (ch_sf32 : BitVec 64), ⟨⟩⟩ m Q X ⟨ecdheBs, chShBs, chSfBs, R, hecdheL, hchShL, hchSfL, hm, hQ⟩
  obtain ⟨ks, hksDef⟩ :
      ∃ x, x = computeKeySchedule .aes128GcmSha256 none ecdheBs chShBs chSfBs := ⟨_, rfl⟩
  let z32 : List UInt8 := List.replicate 32 0
  have ⟨hks0, hks1, hks2, hks3, hks4, hks5, hks6, hks7, hks8, hks9, hks10, hks11, hks12, hks13,
      hks14⟩ : HmacHkdf.hkdfExtract z32 z32 = ks.earlySecret ∧
      deriveSecret .sha256 ks.earlySecret labelDerived Tls13Hash.sha256.emptyHash =
        ks.derivedEarly ∧ HmacHkdf.hkdfExtract ks.derivedEarly ecdheBs = ks.handshakeSecret ∧
      deriveSecret .sha256 ks.handshakeSecret labelClientHsTraffic chShBs = ks.clientHsTraffic ∧
      deriveSecret .sha256 ks.handshakeSecret labelServerHsTraffic chShBs = ks.serverHsTraffic ∧
      deriveTrafficKeys .aes128GcmSha256 ks.clientHsTraffic = ks.clientHsKeys ∧
      deriveTrafficKeys .aes128GcmSha256 ks.serverHsTraffic = ks.serverHsKeys ∧
      deriveSecret .sha256 ks.clientHsTraffic labelFinished [] = ks.clientFinishedKey ∧
      deriveSecret .sha256 ks.serverHsTraffic labelFinished [] = ks.serverFinishedKey ∧
      deriveSecret .sha256 ks.handshakeSecret labelDerived Tls13Hash.sha256.emptyHash =
        ks.derivedHs ∧ HmacHkdf.hkdfExtract ks.derivedHs z32 = ks.masterSecret ∧
      deriveSecret .sha256 ks.masterSecret labelClientAppTraffic chSfBs = ks.clientAppTraffic ∧
      deriveSecret .sha256 ks.masterSecret labelServerAppTraffic chSfBs = ks.serverAppTraffic ∧
      deriveTrafficKeys .aes128GcmSha256 ks.clientAppTraffic = ks.clientAppKeys ∧
      deriveTrafficKeys .aes128GcmSha256 ks.serverAppTraffic = ks.serverAppKeys := by
    subst hksDef; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hksDef ▸ computeKeySchedule_lengths .aes128GcmSha256 none ecdheBs chShBs chSfBs with
    ⟨hl0, hl1, hl2, hl3, hl4, hl5k, hl5i, hl6k, hl6i, hl7, hl8, hl9, hl10,
     hl11, hl12, hl13k, hl13i, hl14k, hl14i⟩
  dsimp only [Tls13Cipher.hash, Tls13Hash.digestLen, Tls13Cipher.keyLen, Tls13Cipher.ivLen]
    at hl0 hl1 hl2 hl3 hl4 hl5k hl5i hl6k hl6i hl7 hl8 hl9 hl10 hl11 hl12 hl13k hl13i hl14k hl14i
  dsimp only [Func.wp, tls13KeySched256EntryFn]
  refine wp_add _ _ _ fun zero32 (hzDef : zero32 = out_ws + 512#64) =>
    wp_add _ _ _ fun empty_h (hehDef : empty_h = out_ws + 544#64) =>
    wp_add _ _ _ fun lbl_str (hlsDef : lbl_str = out_ws + 576#64) =>
    wp_add _ _ _ fun tmp (htmpDef : tmp = out_ws + 640#64) => ?_
  let Rext := region (out_ws + 496#64) 16 ⋆ Eq (ecdheBs.At ecdhe32) ⋆
    Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R
  rw [show region out_ws tls13KeySched256WorkBytes =
      (region out_ws 496 ⋆ region (out_ws + 496#64) 16 ⋆ region zero32 1536) by
    rw [show tls13KeySched256WorkBytes = 496 + (16 + 1536) from rfl, region_split (by decide),
      region_split (by decide), hzDef]
    simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc],
    show region zero32 1536 =
      (region zero32 32 ⋆ region empty_h 32 ⋆ region lbl_str 64 ⋆ region tmp 1408) by
    rw [show (1536 : Nat) = 32 + (32 + (64 + 1408)) from rfl, region_split (by decide),
      region_split (by decide), region_split (by decide), hzDef, hehDef, hlsDef, htmpDef]
    simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]] at hm
  have hspTmpH := region_split (a := tmp) (n1 := 416) (n2 := 992) (by decide)
  have hds := @deriveSecretSlotK256_wp Γ [i64] Q X hDer hCopy out_ws tmp lbl_str
  have hkv := @deriveKeyIvSlotK256_wp Γ [i64] Q X hKv hCopy out_ws tmp
  have hex := @extractSlotK256_wp Γ [i64] Q X hExt hCopy out_ws tmp
  refine stepRegionMemzero_wp "hmac_memzero" (fun _ _ R _ _ _ hm hk => ⟨R, hm, hk⟩) hZero (n := 32)
    rfl (by fperm [Rext] hm : (region zero32 32 ⋆ (region out_ws 496 ⋆ region empty_h 32 ⋆
      region lbl_str 64 ⋆ region tmp 1408 ⋆ Rext)) m) fun m0 hm0 => ?_; rw [hspTmpH] at hm0
  let Rh := region (tmp + 416#64) 992 ⋆ Eq (z32.At zero32) ⋆ region out_ws 496 ⋆
    region lbl_str 64 ⋆ Rext
  refine HmacHkdf.stepCall (fun (ok0, ()) m1 => ok0 = 1#64 ∧
      (Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (([] : List UInt8).At zero32) ⋆
        Eq ((List.replicate HmacHkdf.sha256WorkBytes 0).At tmp) ⋆ Rh) m1)
    (hHash _ m0 _ X (by dsimp only [HmacHkdf.sha256HashSpec, vals, Arg.val]
                        rw [ite_eq_left (by decide)]; refine ⟨[], Rh, rfl, ?_, fun _ h => ⟨rfl, h⟩⟩
                        rw [← eq_nil_At zero32]; fperm [Rh, z32] hm0))
    fun ⟨ok0, ⟨⟩⟩ m1 ⟨hok0, hm1⟩ => ?_; subst hok0; rw [← eq_nil_At zero32] at hm1
  have hm1M : (region tmp 1408 ⋆ (Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (z32.At zero32) ⋆
      region out_ws 496 ⋆ region lbl_str 64 ⋆ Rext)) m1 := by
    rw [hspTmpH]; sep_frame [Rh, HmacHkdf.sha256WorkBytes] hm1 using [rep0_to_reg]
  rw [show region out_ws 496 = region (out_ws + 0#64) 496 by simp,
    rpeel 0 32 32 464 rfl rfl (by decide)] at hm1M
  let R0 := region (out_ws + 32#64) 464 ⋆ region lbl_str 64 ⋆
    Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Rext
  refine extractSlotK256_core_wp (R := Eq (z32.At zero32) ⋆ R0) hExt hCopy
    (HmacHkdf.hkdfExtract_length z32 z32) (fun R1 hm1 hR1 => Or.inr (by
      let Rext0 := region (out_ws + 0#64) 32 ⋆ region (tmp + 608#64) 800 ⋆ R0
      exact ⟨rfl, rfl, by decide, z32, Rext0, List.length_replicate.symm,
        by fperm [Rext0] hm1, fun _ h => ⟨rfl, by rw [hR1]; fperm [Rext0] h⟩⟩))
    (by fperm [R0] hm1M) fun m2 hm2 => ?_
  dsimp only [R0] at hm2; rw [hks0, show out_ws + 0#64 = out_ws from BitVec.add_zero out_ws] at hm2
  refine hds (outOff := 32) (nextOff := 64) (nextRem := 432) (thashLen := 32) rfl rfl (by decide)
    (by decide) hl0 (Tls13Hash.emptyHash_length .sha256) (by decide) (by fperm hm2) fun m3 hm3 => ?_
  rw [hks1, rpeel 64 32 96 400 rfl rfl (by decide)] at hm3
  refine wp_add _ _ _ fun d_early hdE => ?_
  let R_p1 := Eq ((ks.earlySecret ++ ks.derivedEarly).At out_ws) ⋆ region (out_ws + 496#64) 16 ⋆
    Eq (ecdheBs.At ecdhe32) ⋆ R
  refine hex (outOff := 64) (sbs := ks.derivedEarly) (ibs := ecdheBs) hl1 hecdheL
    (by rw [hdE]; dsimp only [Arg.val]; fperm [Rext] hm3) fun m4 hm4 => ?_
  rw [hks2, hdE] at hm4; dsimp only [Arg.val] at hm4
  have hm4P : (Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆ region (out_ws + 96#64) 400 ⋆
      region tmp 1408 ⋆ region lbl_str 64 ⋆ Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆
      Eq (z32.At zero32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R_p1) m4 := by
    dsimp only [R_p1]; rw [← eq_append_off hl0 (by rw [hl0, hl1]; decide)]; fperm hm4
  refine wp_add _ _ _ fun hs_sec (hHs' : hs_sec = out_ws + 64#64) => ?_
  let R_sh := Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (z32.At zero32) ⋆
    Eq (chSfBs.At ch_sf32) ⋆ R_p1
  refine hds (outOff := 96) (nextOff := 128) (nextRem := 368) (thashLen := 32) (R := R_sh)
    rfl rfl (by decide) (by decide) hl2 hchShL (by decide) (by rw [hHs']; fperm [R_sh] hm4P)
    fun m5 hm5 => ?_; rw [hks3] at hm5
  refine hds (outOff := 128) (nextOff := 160) (nextRem := 336) (thashLen := 32)
    (R := Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆ R_sh) rfl rfl (by decide) (by decide)
    hl2 hchShL (by decide) (by rw [hHs'] at hm5 ⊢; fperm hm5) fun m6 hm6 => ?_
  rw [hks4, hHs'] at hm6
  let R_kv1 := region lbl_str 64 ⋆ Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆
    Eq (chShBs.At ch_sh32) ⋆ R_sh
  refine hkv (outOff := 160) (nextOff := 188) (nextRem := 308) (trOff := 96)
    (R := Eq (ks.serverHsTraffic.At (out_ws + 128#64)) ⋆ R_kv1) rfl rfl (by decide) hl3
    (by fperm [R_kv1] hm6) fun m7 hm7 => ?_; rw [hks5] at hm7
  refine hkv (outOff := 188) (nextOff := 216) (nextRem := 280) (trOff := 128)
    (R := Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆
      Eq ((ks.clientHsKeys.key ++ ks.clientHsKeys.iv).At (out_ws + 160#64)) ⋆ R_kv1)
    rfl rfl (by decide) hl4 (by fperm hm7) fun m8 hm8 => ?_; rw [hks6] at hm8
  refine wp_add _ _ _ fun c_hs (hChs' : c_hs = out_ws + 96#64) =>
    wp_add _ _ _ fun s_hs (hShs' : s_hs = out_ws + 128#64) => ?_
  let R_khs := Eq ((ks.clientHsKeys.key ++ ks.clientHsKeys.iv).At (out_ws + 160#64)) ⋆
    Eq ((ks.serverHsKeys.key ++ ks.serverHsKeys.iv).At (out_ws + 188#64)) ⋆
    Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆ Eq (chShBs.At ch_sh32) ⋆ R_sh
  refine hds (outOff := 216) (nextOff := 248) (nextRem := 248) (thashLen := 0) (thBs := [])
    (R := Eq (ks.serverHsTraffic.At (out_ws + 128#64)) ⋆ R_khs) rfl rfl (by decide) (by decide)
    hl3 rfl (by decide) (by rw [hChs', ← eq_nil_At zero32]; dsimp only [R_kv1, R_sh] at hm8
                            fperm [R_khs, R_sh] hm8) fun m9 hm9 => ?_
  rw [hks7, hChs', ← eq_nil_At zero32] at hm9
  refine hds (outOff := 248) (nextOff := 280) (nextRem := 216) (thashLen := 0) (thBs := [])
    (R := Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆
      Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆ R_khs) rfl rfl (by decide) (by decide)
    hl4 rfl (by decide) (by rw [hShs', ← eq_nil_At zero32]; fperm hm9) fun m10 hm10 => ?_
  rw [hks8, hShs', ← eq_nil_At zero32] at hm10; dsimp only [R_khs, R_sh] at hm10
  refine hds (outOff := 280) (nextOff := 312) (nextRem := 184) (thashLen := 32) rfl rfl (by decide)
    (by decide) hl2 (Tls13Hash.emptyHash_length .sha256) (by decide) (by rw [hHs']; fperm hm10)
    fun m11 hm11 => ?_; rw [hks9, hHs'] at hm11
  obtain ⟨pfx0_6, hpfxDef⟩ : ∃ x, x = ks.earlySecret ++ ks.derivedEarly ++ ks.handshakeSecret ++
    ks.clientHsTraffic ++ ks.serverHsTraffic ++ (ks.clientHsKeys.key ++ ks.clientHsKeys.iv) ++
    (ks.serverHsKeys.key ++ ks.serverHsKeys.iv) := ⟨_, rfl⟩
  have hpfxL : pfx0_6.length = 216 := by
    simp [hpfxDef, hl0, hl1, hl2, hl3, hl4, hl5k, hl5i, hl6k, hl6i]
  have hP0_6 : Eq (pfx0_6.At out_ws) = (Eq ((ks.earlySecret ++ ks.derivedEarly).At out_ws) ⋆
      Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆ Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆
      Eq (ks.serverHsTraffic.At (out_ws + 128#64)) ⋆
      Eq ((ks.clientHsKeys.key ++ ks.clientHsKeys.iv).At (out_ws + 160#64)) ⋆
      Eq ((ks.serverHsKeys.key ++ ks.serverHsKeys.iv).At (out_ws + 188#64))) := by
    rw [hpfxDef]; exact eq_append6_off (n0 := 64) (n4 := 28) (n5 := 28)
      (by rw [List.length_append, hl0, hl1]) hl2 hl3 hl4 (by rw [List.length_append, hl5k, hl5i])
      (by rw [List.length_append, hl6k, hl6i]) (by decide)
  let R_p2 := Eq (pfx0_6.At out_ws) ⋆ Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆
    Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆ Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆
    region (out_ws + 496#64) 16 ⋆ Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ R
  have hm11P : (Eq (ks.derivedHs.At (out_ws + 280#64)) ⋆ region (out_ws + 312#64) 184 ⋆
      region tmp 1408 ⋆ region lbl_str 64 ⋆ Eq (z32.At zero32) ⋆ Eq (chSfBs.At ch_sf32) ⋆
      R_p2) m11 := by dsimp only [R_p2]; rw [hP0_6]; fperm [R_p1] hm11
  rw [rpeel 312 32 344 152 rfl rfl (by decide)] at hm11P
  refine wp_add _ _ _ fun d_hs (hDhs' : d_hs = out_ws + 280#64) => ?_
  refine hex (outOff := 312) (sbs := ks.derivedHs) (ibs := z32)
    (R := region (out_ws + 344#64) 152 ⋆ region lbl_str 64 ⋆ Eq (chSfBs.At ch_sf32) ⋆ R_p2)
    hl9 List.length_replicate (by rw [hDhs']; fperm hm11P) fun m12 hm12 => ?_
  rw [hks10, hDhs'] at hm12; refine wp_add _ _ _ fun m_sec (hMs' : m_sec = out_ws + 312#64) => ?_
  let R_sf := Eq (ks.derivedHs.At (out_ws + 280#64)) ⋆ Eq (z32.At zero32) ⋆ R_p2
  refine hds (outOff := 344) (nextOff := 376) (nextRem := 120) (thashLen := 32) (R := R_sf)
    rfl rfl (by decide) (by decide) hl10 hchSfL (by decide) (by rw [hMs']; fperm [R_sf] hm12)
    fun m13 hm13 => ?_; rw [hks11] at hm13
  refine hds (outOff := 376) (nextOff := 408) (nextRem := 88) (thashLen := 32)
    (R := Eq (ks.clientAppTraffic.At (out_ws + 344#64)) ⋆ R_sf) rfl rfl (by decide) (by decide)
    hl10 hchSfL (by decide) (by rw [hMs'] at hm13 ⊢; fperm hm13) fun m14 hm14 => ?_
  rw [hks12, hMs'] at hm14
  let R_kv2 := region lbl_str 64 ⋆ Eq (ks.masterSecret.At (out_ws + 312#64)) ⋆
    Eq (chSfBs.At ch_sf32) ⋆ R_sf
  refine hkv (outOff := 408) (nextOff := 436) (nextRem := 60) (trOff := 344)
    (R := Eq (ks.serverAppTraffic.At (out_ws + 376#64)) ⋆ R_kv2) rfl rfl (by decide) hl11
    (by fperm [R_kv2] hm14) fun m15 hm15 => ?_; rw [hks13] at hm15
  refine hkv (outOff := 436) (nextOff := 464) (nextRem := 32) (trOff := 376)
    (R := Eq (ks.clientAppTraffic.At (out_ws + 344#64)) ⋆
      Eq ((ks.clientAppKeys.key ++ ks.clientAppKeys.iv).At (out_ws + 408#64)) ⋆ R_kv2)
    rfl rfl (by decide) hl12 (by fperm hm15) fun m16 hm16 => ?_
  rw [hks14] at hm16; dsimp only [R_kv2, R_sf] at hm16
  obtain ⟨mid9_14, hmidDef⟩ : ∃ x, x = ks.derivedHs ++ ks.masterSecret ++ ks.clientAppTraffic ++
    ks.serverAppTraffic ++ (ks.clientAppKeys.key ++ ks.clientAppKeys.iv) ++
    (ks.serverAppKeys.key ++ ks.serverAppKeys.iv) := ⟨_, rfl⟩
  have hmidL : mid9_14.length = 184 := by
    simp [hmidDef, hl9, hl10, hl11, hl12, hl13k, hl13i, hl14k, hl14i]
  have hM9_14 : Eq (mid9_14.At (out_ws + 280#64)) = (Eq (ks.derivedHs.At (out_ws + 280#64)) ⋆
      Eq (ks.masterSecret.At (out_ws + 312#64)) ⋆ Eq (ks.clientAppTraffic.At (out_ws + 344#64)) ⋆
      Eq (ks.serverAppTraffic.At (out_ws + 376#64)) ⋆
      Eq ((ks.clientAppKeys.key ++ ks.clientAppKeys.iv).At (out_ws + 408#64)) ⋆
      Eq ((ks.serverAppKeys.key ++ ks.serverAppKeys.iv).At (out_ws + 436#64))) := by
    rw [hmidDef]; simpa only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd] using
      eq_append6_off (base := out_ws + 280#64) (e := ks.clientAppKeys.key ++ ks.clientAppKeys.iv)
        (f := ks.serverAppKeys.key ++ ks.serverAppKeys.iv) (n4 := 28) (n5 := 28) hl9 hl10 hl11 hl12
        (by rw [List.length_append, hl13k, hl13i])
        (by rw [List.length_append, hl14k, hl14i]) (by decide)
  have hm16M : (Eq (mid9_14.At (out_ws + 280#64)) ⋆ region (out_ws + 464#64) 32 ⋆ region tmp 1408 ⋆
      region lbl_str 64 ⋆ Eq (z32.At zero32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R_p2) m16 := by
    rw [hM9_14]; fperm hm16
  rw [split_tmp1408_ext tmp] at hm16M
  obtain ⟨cvd, hcvdDef⟩ :
      ∃ x, x = tls13FinishedVerifyData .sha256 ks.clientFinishedKey chSfBs := ⟨_, rfl⟩
  have hcvdL : cvd.length = 32 := hcvdDef ▸ Tls13Hash.hmac_length .sha256 _ _
  let Rb18 := Eq (mid9_14.At (out_ws + 280#64)) ⋆ region (tmp + 608#64) 800 ⋆ region lbl_str 64 ⋆
    Eq (z32.At zero32) ⋆ Eq (pfx0_6.At out_ws) ⋆ Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆
    Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (ecdheBs.At ecdhe32) ⋆
    Eq (chShBs.At ch_sh32) ⋆ R
  let R18 := region (out_ws + 464#64) 32 ⋆ region (out_ws + 496#64) 16 ⋆ Rb18
  refine wp_add _ _ _ fun c_fink (hCf' : c_fink = out_ws + 216#64) =>
    wp_add _ _ _ fun hwork (hHw' : hwork = tmp + 32#64) => ?_
  refine HmacHkdf.stepCall (fun (ok16, ()) m17 => ok16 = 1#64 ∧
      (Eq (cvd.At tmp) ⋆ Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆ Eq (chSfBs.At ch_sf32) ⋆
        Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmp + 32#64)) ⋆ R18) m17)
    (hHmac _ m16 _ X (Or.inl (by
      dsimp only [HmacHkdf.hmacSha256Spec, vals, Arg.val]; rw [ite_eq_left (by decide)]
      exact ⟨ks.clientFinishedKey, chSfBs, R18, hl7.symm, hchSfL.symm,
        by rw [hCf', hHw']; fperm [R18, Rb18, R_p2] hm16M,
        fun _ h => ⟨rfl, by rw [hCf', hHw'] at h; rw [hcvdDef]; exact h⟩⟩)))
    fun ⟨ok16, ⟨⟩⟩ m17 ⟨hok16, hm17⟩ => ?_; subst hok16
  refine wp_add _ _ _ fun c_vd (hCvd' : c_vd = out_ws + 464#64) => ?_
  refine stepCopyBytesArg_wp "hmac_copy_bytes"
    (fun _ _ _ sbs R _ _ _ h1 h2 hm hk => ⟨sbs, R, h1, h2, hm, hk⟩) hCopy (n := 32) (sbs := cvd) rfl
    (by rw [hcvdL]; exact Nat.le_refl _) (by rw [hcvdL]; decide) (by rw [hCvd']; fperm [R18] hm17)
    fun m18 hm18 => ?_
  rw [hCvd', List.take_of_length_le (by rw [hcvdL]; exact Nat.le_refl _)] at hm18
  refine wp_add _ _ _ fun pad_out (hPo' : pad_out = out_ws + 496#64) => ?_
  refine stepRegionMemzero_wp "hmac_memzero" (fun _ _ R _ _ _ hm hk => ⟨R, hm, hk⟩) hZero (n := 16)
    rfl (by rw [hPo']; fperm hm18) fun m19 hm19 => ?_; rw [hPo'] at hm19
  refine stepRegionMemzero_wp "hmac_memzero" (fun _ _ R _ _ _ hm hk => ⟨R, hm, hk⟩) hZero
    (n := 1536) rfl (show (region zero32 1536 ⋆ (Eq (pfx0_6.At out_ws) ⋆
      Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆
      Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆ Eq (mid9_14.At (out_ws + 280#64)) ⋆
      Eq (cvd.At (out_ws + 464#64)) ⋆ Eq ((List.replicate 16 0).At (out_ws + 496#64)) ⋆
      Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R)) m19 by
    rw [show region zero32 1536 = (region zero32 32 ⋆ region empty_h 32 ⋆ region lbl_str 64 ⋆
        region tmp 32 ⋆ region (tmp + 32#64) HmacHkdf.hmacWorkBytes ⋆ region (tmp + 608#64) 800) by
      rw [show (1536 : Nat) = 32 + (32 + (64 + (32 + (HmacHkdf.hmacWorkBytes + 800)))) from rfl,
        region_split (by decide), region_split (by decide), region_split (by decide),
        region_split (by decide), region_split (by decide), hzDef, hehDef, hlsDef, htmpDef]
      simp only [HmacHkdf.bv_add_ofNat_add, HmacHkdf.hmacWorkBytes, Nat.reduceAdd, sep_assoc]]
    sep_frame [Rb18, z32] hm19 using [rep0_to_reg,
      bytes_to_reg (n := 32) (Tls13Hash.emptyHash_length .sha256), bytes_to_reg hcvdL, rep0_to_reg])
    fun m20 hm20 => ?_; rw [hzDef] at hm20
  refine wp_and _ _ _ fun ok hok => ?_; rw [wp_ret]; dsimp only [vals, Arg.val] at hok ⊢
  rw [hok, and11]; refine hQ m20 ?_
  rw [show Eq ((tls13KeySched256Out ecdheBs chShBs chSfBs).At out_ws) =
      (Eq (pfx0_6.At out_ws) ⋆ Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆
       Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆ Eq (mid9_14.At (out_ws + 280#64)) ⋆
       Eq (cvd.At (out_ws + 464#64))) by
    rw [show tls13KeySched256Out ecdheBs chShBs chSfBs =
          pfx0_6 ++ ks.clientFinishedKey ++ ks.serverFinishedKey ++ mid9_14 ++ cvd by
        dsimp only [tls13KeySched256Out]; rw [hpfxDef, hmidDef, hcvdDef, ← hksDef]
        simp only [List.append_assoc]]
    exact eq_append5_off (n0 := 216) (n1 := 32) (n2 := 32) (n3 := 184) (n4 := 32)
      hpfxL hl7 hl8 hmidL hcvdL (by decide)]; fperm hm20
/-- Complete functional contract environment for `tls13KeySched256Mod` (`23` functions). -/
@[expose] public def tls13KeySched256Env : Env := fun f as rs =>
  let fb := HmacHkdf.hmacHkdfEnv f
  let s6 : List Ty := [i64, i64, i64, i64, i64, i64]
  if f == "hmac_sha256" then
    if h : as = s6 ∧ rs = [i64] then h.1 ▸ h.2 ▸ hmacSha256AliasSpec else fb as rs
  else if f == "hkdf_extract_sha256" then
    if h : as = s6 ∧ rs = [i64] then h.1 ▸ h.2 ▸ hkdfExtractAliasSpec else fb as rs
  else if f == "tls13_encode_hkdf_label" then
    if h : as = s6 ∧ rs = [i64] then h.1 ▸ h.2 ▸ tls13EncodeHkdfLabelSpec else fb as rs
  else if f == "tls13_derive_secret_sha256" then
    if h : as = s6 ∧ rs = [i64] then h.1 ▸ h.2 ▸ tls13DeriveSecret256Spec else fb as rs
  else if f == "tls13_derive_key_iv_aes128" then
    if h : as = [i64, i64] ∧ rs = [i64] then h.1 ▸ h.2 ▸ tls13DeriveKeyIv256Spec else fb as rs
  else if f == "tls13_key_schedule_sha256" then
    if h : as = [i64, i64, i64, i64] ∧ rs = [i64] then h.1 ▸ h.2 ▸ tls13KeySched256EntrySpec
    else fb as rs
  else fb as rs
private theorem hmacHkdfEnv_refines_ks256 :
    ∀ g as bs xs m P E, HmacHkdf.hmacHkdfEnv g as bs xs m P E →
      tls13KeySched256Env g as bs xs m P E := by
  intro g as bs xs m P E h; dsimp only [tls13KeySched256Env]
  cases h1 : (g == "hmac_sha256"); case true =>
    rw [eq_of_beq h1] at h ⊢; simp only [↓reduceIte]
    by_cases hs : as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i64]
    · rcases hs with ⟨rfl, rfl⟩; rw [dite_eq_left ⟨rfl, rfl⟩]; exact Or.inl h
    · rw [dite_eq_right hs]; exact h
  cases h2 : (g == "hkdf_extract_sha256"); case true =>
    rw [eq_of_beq h2] at h ⊢; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hs : as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i64]
    · rcases hs with ⟨rfl, rfl⟩; rw [dite_eq_left ⟨rfl, rfl⟩]; exact Or.inl h
    · rw [dite_eq_right hs]; exact h
  cases h3 : (g == "tls13_encode_hkdf_label"); case true => rw [eq_of_beq h3] at h; exact h.elim
  cases h4 : (g == "tls13_derive_secret_sha256"); case true => rw [eq_of_beq h4] at h; exact h.elim
  cases h5 : (g == "tls13_derive_key_iv_aes128"); case true => rw [eq_of_beq h5] at h; exact h.elim
  cases h6 : (g == "tls13_key_schedule_sha256"); case true => rw [eq_of_beq h6] at h; exact h.elim
  exact h
private theorem ks256_lift {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : HmacHkdf.hmacHkdfEnv g as bs = S) :
    ∀ xs m P E, S xs m P E → tls13KeySched256Env g as bs xs m P E :=
  fun xs m P E hs => hmacHkdfEnv_refines_ks256 g as bs xs m P E (h.symm ▸ hs)
private theorem tls13KeySched256Mod_fn_wf : ∀ fn ∈ tls13KeySched256Mod.fns, fn.Wf := by
  intro fn h; rcases List.mem_append.mp h with hH | hT
  · exact HmacHkdf.hmacHkdfMod_fn_wf fn (List.mem_filter.mp hH).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> first
      | exact tls13EncodeHkdfLabel_wf | exact tls13DeriveSecret256_wf
      | exact tls13DeriveKeyIv256_wf | exact tls13KeySched256Entry_wf
/-- Closed `ModuleOk` certificate for all 23 functions in `tls13KeySched256Mod` (`<= std3`). -/
public theorem tls13KeySched256Mod_ok : ModuleOk tls13KeySched256Env tls13KeySched256Mod :=
  Module.moduleOk_of_checkAcyclic tls13KeySched256Mod_acyclic tls13KeySched256Mod_fn_wf
    fun fn h xs m Q X hc => by
      rcases List.mem_append.mp h with hH | hT
      · have hmem : fn ∈ HmacHkdf.hmacHkdfMod.fns := (List.mem_filter.mp hH).1
        by_cases h1 : fn = HmacHkdf.hmacSha256Fn
        · subst h1; exact hmacSha256Alias_wp tls13KeySched256Env (ks256_lift rfl) (ks256_lift rfl)
            (ks256_lift rfl) (ks256_lift rfl) (ks256_lift rfl) (ks256_lift rfl) (ks256_lift rfl)
            (ks256_lift rfl) xs m Q X hc
        · by_cases h2 : fn = HmacHkdf.hkdfExtractFn
          · subst h2; exact hkdfExtractAlias_wp _ (fun _ _ _ _ hs => hs) xs m Q X hc
          · refine moduleOk_fn_wp HmacHkdf.hmacHkdfMod_ok hmacHkdfEnv_refines_ks256 hmem ?_
              xs m Q X hc
            intro _ _ _ _ hsp; simp only [HmacHkdf.hmacHkdfMod, HmacHkdf.hmacHkdfFns, List.mem_cons,
              List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl h1 | exact absurd rfl h2 | exact hsp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl
        · exact tls13EncodeHkdfLabel_wp tls13KeySched256Env xs m Q X hc
        · exact tls13DeriveSecret256_wp _ (fun _ _ _ _ hs => hs) (ks256_lift rfl)
            (ks256_lift rfl) _ _ _ _ hc
        · exact tls13DeriveKeyIv256_wp _ (fun _ _ _ _ hs => hs) (ks256_lift rfl)
            (ks256_lift rfl) _ _ _ _ hc
        · exact tls13KeySched256Entry_wp _ (ks256_lift rfl) (ks256_lift rfl) (ks256_lift rfl)
            (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
            (fun _ _ _ _ hs => hs) _ _ _ _ hc
/-! ## 4. Full `tls13RecordChaChaMod` WP & `ModuleOk` (`<= std3`) -/
private theorem split_keyIv44 {key_iv : BitVec 64} {keyIvBs : List UInt8}
    (hkivL : keyIvBs.length = 44) : Eq (keyIvBs.At key_iv) =
      (Eq ((keyIvBs.take 32).At key_iv) ⋆ Eq ((keyIvBs.drop 32).At (key_iv + 32#64))) := by
  have hle : 32 ≤ keyIvBs.length := hkivL ▸ (by decide : 32 ≤ 44)
  conv => lhs; rw [← List.take_append_drop 32 keyIvBs]
  rw [eq_append_At key_iv (keyIvBs.take 32) (keyIvBs.drop 32)
    (by rw [List.length_take_of_le hle, List.length_drop, hkivL]; decide),
    List.length_take_of_le hle]
public theorem copyAeadKeyK_true_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src : BitVec 64} {keyBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hkey : keyBs.length = 32)
    (hm : (region dst 32 ⋆ Eq (keyBs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq (keyBs.At dst) ⋆ Eq (keyBs.At src) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copyAeadKeyK true dst src k) m := by
  obtain ⟨kws, hkL, hkBytes, hEqS⟩ := HmacHkdf.bs_to_array64 (p := src) (k := 4) (by decide) hkey
  rcases kws with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | _⟩⟩⟩⟩ <;> simp at hkL; rw [hEqS] at hm
  have hmD := sep_mono (fun _ hf => region_to_array64 4 (by decide) hf)
    (by fperm hm : (region dst 32 ⋆ (array64 src [k0, k1, k2, k3] ⋆ R)) m)
  rw [sep_ex_l] at hmD; obtain ⟨dws, hmD⟩ := hmD; rw [sep_pure_l] at hmD; obtain ⟨hdL, hm0⟩ := hmD
  rcases dws with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;> simp at hdL
  have hmS : (array64 src [k0, k1, k2, k3] ⋆ (array64 dst [d0, d1, d2, d3] ⋆ R)) m := by fperm hm0
  unfold copyAeadKeyK; simp only [↓reduceIte]
  iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
  refine wp_load_array64 (base := src) (xs := [k0, k1, k2, k3]) (i := 2) rfl (by simp) hmS ?_
  refine wp_load_array64 (base := src) (xs := [k0, k1, k2, k3]) (i := 3) rfl (by simp) hmS ?_
  iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
  refine wp_store_array64 (i := 2) rfl (by simp) hm0 fun m1 hm1 => ?_
  refine wp_store_array64 (i := 3) rfl (by simp) hm1 fun m2 hm2 => ?_
  have hmS2 : (array64 src [k0, k1, k2, k3] ⋆ (array64 dst [d0, d1, k2, k3] ⋆ R)) m2 := by
    dsimp only [Arg.val, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] at hm2; fperm hm2
  refine wp_load_array64 (base := src) (xs := [k0, k1, k2, k3]) (i := 0)
    (by simp [Arg.val]) (by simp) hmS2 ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine wp_load_array64 (base := src) (xs := [k0, k1, k2, k3]) (i := 1) rfl (by simp) hmS2 ?_
  refine wp_store_array64 (i := 0) (by simp [Arg.val]) (by simp) hm2 fun m3 hm3 => ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine wp_store_array64 (i := 1) rfl (by simp) hm3 fun m4 hm4 => ?_; refine hk m4 ?_
  dsimp only [Arg.val, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hm4
  rw [hEqS, ← hkBytes, ← HmacHkdf.array64_eq_bytesOf_At dst [k0, k1, k2, k3] (by simp)]; fperm hm4
public theorem stepAad_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    {out5 : BitVec 64} {lenArg : Arg Val i64} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hn : lenArg.val.toNat = n) (hm : (region out5 5 ⋆ R) m)
    (hk : ∀ m', (Eq ((tls13RecordAad n).At out5) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "tls13_build_record_aad" (as := [i64, i64]) (bs := [])
      (.var out5, lenArg, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((tls13RecordAad n).At out5) ⋆ R) m')
    (hAad _ m _ X ⟨R, hm, fun _ h => by dsimp only [vals] at h; rwa [hn] at h⟩) (fun () => hk)
public theorem stepNonce_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    {out12 iv12 seq : BitVec 64} {ivBs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hiv : ivBs.length = 12) (hm : (region out12 12 ⋆ Eq (ivBs.At iv12) ⋆ R) m)
    (hk : ∀ m', (Eq ((tls13RecordNonce ivBs (UInt64.ofBitVec seq)).At out12) ⋆
      Eq (ivBs.At iv12) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "tls13_make_nonce" (as := [i64, i64, i64]) (bs := [])
      (.var out12, .var iv12, .var seq, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((tls13RecordNonce ivBs (UInt64.ofBitVec seq)).At out12) ⋆
      Eq (ivBs.At iv12) ⋆ R) m') (hNonce _ m _ X ⟨ivBs, R, hiv, hm, fun _ h => h⟩) (fun () => hk)
/-- Valid input bounds for `tls13_record_seal_*`. -/
@[expose] public def tls13SealValid (content_len ctype_and_pad : BitVec 64) : Prop :=
  let ctype := ctype_and_pad.toNat % 256; let pad := ctype_and_pad.toNat / 256
  ctype ≠ 0 ∧ content_len.toNat ≤ 65535 ∧ pad ≤ 65535 ∧ content_len.toNat + 1 + pad + 16 ≤ 65535
public instance (a b : BitVec 64) : Decidable (tls13SealValid a b) := by
  unfold tls13SealValid; infer_instance
private theorem stepMemzero_cc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hZero : HasSpec Γ "memzero_bytes" ChaChaPoly.memzeroBytesSpec)
    {buf : BitVec 64} {lenArg : Arg Val i64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs} (hfit : bs.length < 2 ^ 64) (hbl : bs.length = n)
    (hn : lenArg.val = BitVec.ofNat 64 n) (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "memzero_bytes" (as := [i64, i64]) (bs := []) (.var buf, lenArg, ()) k) m :=
  stepBytesMemzero_wp "memzero_bytes" (fun _ _ bs R _ _ _ h1 h2 hm hk => ⟨bs, R, h1, h2, hm, hk⟩)
    hZero hfit hbl hn hm hk
private theorem split_seal_region_cc (out_ws : BitVec 64) (cl pd : Nat)
    (out5 aux inner_pt : BitVec 64) (hout5 : out5 = out_ws + 5#64)
    (haux : aux = out5 + BitVec.ofNat 64 (cl + 1 + pd + 16) + 72#64)
    (hipt : inner_pt = aux + 44#64) (henc : cl + 1 + pd + 16 ≤ 65535) :
    let innerLen := cl + 1 + pd; let encLen := innerLen + 16
    region out_ws (5 + encLen + innerLen + tls13RecordChaChaSealWorkBytes) =
      (region out_ws 5 ⋆ region out5 (innerLen + 88) ⋆ region aux 32 ⋆ region (aux + 32#64) 12 ⋆
        region inner_pt cl ⋆ region (inner_pt + BitVec.ofNat 64 cl) 1 ⋆
        region (inner_pt + BitVec.ofNat 64 cl + 1#64) pd) := by
  intro innerLen encLen
  have hin : innerLen ≤ 65535 := Nat.le_trans (Nat.le_add_right _ 16) henc
  have hcl1pd : cl + (1 + pd) = innerLen := (Nat.add_assoc cl 1 pd).symm
  have htot : 5 + ((innerLen + 88) + (32 + (12 + (cl + (1 + pd))))) ≤ 2 ^ 64 := by
    rw [hcl1pd]; exact le64 (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right hin 88)
      (Nat.add_le_add_left (Nat.add_le_add_left hin 12) 32)) 5) (by decide)
  have hsum : 5 + encLen + innerLen + tls13RecordChaChaSealWorkBytes =
      5 + ((innerLen + 88) + (32 + (12 + (cl + (1 + pd))))) := by
    rw [hcl1pd]; dsimp only [encLen, tls13RecordChaChaSealWorkBytes]
    rw [Nat.add_assoc 5, Nat.add_assoc 5, Nat.add_assoc (innerLen + 16),
      show (116 : Nat) = 72 + 44 from rfl, ← Nat.add_assoc innerLen 72 44,
      Nat.add_comm innerLen 72, Nat.add_assoc 72 innerLen 44, ← Nat.add_assoc (innerLen + 16) 72,
      Nat.add_assoc innerLen 16 72, Nat.add_comm innerLen 44,
      show (44 : Nat) = 32 + 12 from rfl, Nat.add_assoc 32 12 innerLen]
  rw [hsum, region_split (n1 := 5) htot, region_split (n1 := innerLen + 88) (add_le_r htot),
    region_split (n1 := 32) (add_le_r (add_le_r htot)),
    region_split (n1 := 12) (add_le_r (add_le_r (add_le_r htot))),
    region_split (n1 := cl) (add_le_r (add_le_r (add_le_r (add_le_r htot)))),
    region_split (n1 := 1) (add_le_r (add_le_r (add_le_r (add_le_r (add_le_r htot))))),
    ← hout5, show out5 + BitVec.ofNat 64 (innerLen + 88) = aux by
      rw [haux, show innerLen + 88 = (innerLen + 16) + 72 from (Nat.add_assoc _ 16 72).symm,
        ← bv_add_ofNat, ← BitVec.add_assoc],
    HmacHkdf.bv_add_ofNat_add aux 32 12, show (32 + 12 : Nat) = 44 from rfl, ← hipt]
  simp only [sep_assoc]
/-- Functional contract for `tls13_record_seal_chacha20`. -/
@[expose] public def tls13RecordSealChaCha20Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let out_ws := args.1; let key_iv := args.2.1; let seq_num := args.2.2.1
    let content := args.2.2.2.1; let content_len := args.2.2.2.2.1
    let ctype_and_pad := args.2.2.2.2.2.1
    if tls13SealValid content_len ctype_and_pad then
      let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
      let pad : Nat := ctype_and_pad.toNat / 256
      let innerLen : Nat := content_len.toNat + 1 + pad; let encLen : Nat := innerLen + 16
      ∃ (keyIvBs contentBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ content_len.toNat = contentBs.length ∧
        (region out_ws (5 + encLen + innerLen + tls13RecordChaChaSealWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m ∧
        let recBs := tls13RecordSeal .chacha20Poly1305Sha256 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad
        ∀ m', (Eq (recBs.At out_ws) ⋆
          Eq ((List.replicate (innerLen + tls13RecordChaChaSealWorkBytes) 0).At
            (out_ws + BitVec.ofNat 64 (5 + encLen))) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
private theorem setup_key_nonce_cc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hNonce : HasSpec Γ "tls13_make_nonce" tls13MakeNonceSpec)
    {kDst key_iv seq_num : BitVec 64} {keyIvBs : List UInt8} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hkivL : keyIvBs.length = 44)
    (hm : (region kDst 32 ⋆ region (kDst + 32#64) 12 ⋆ Eq (keyIvBs.At key_iv) ⋆ R) m)
    (hk : let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
      let knBs := keyIvBs.take 32 ++ nonce
      knBs.length = 44 → knBs.take 32 = keyIvBs.take 32 → knBs.drop 32 = nonce →
      ∀ m', (Eq (knBs.At kDst) ⋆ Eq (keyIvBs.At key_iv) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copyAeadKeyK true kDst key_iv
      (.let_ (.mk (.add i64) (.var key_iv, .imm 32#64, ())) fun r0 =>
       .let_ (.mk (.add i64) (.var kDst, .imm 32#64, ())) fun r1 =>
       .call "tls13_make_nonce" (as := [i64, i64, i64]) (bs := [])
         (.var r1.1, .var r0.1, .var seq_num, ()) fun _ => k)) m := by
  have hk32L : (keyIvBs.take 32).length = 32 :=
    List.length_take_of_le (hkivL ▸ (by decide : 32 ≤ 44))
  have hdropL : (keyIvBs.drop 32).length = 12 := by rw [List.length_drop, hkivL]
  have hKeySplit := split_keyIv44 (key_iv := key_iv) hkivL; rw [hKeySplit] at hm
  refine copyAeadKeyK_true_wp (keyBs := keyIvBs.take 32) hk32L (by fperm hm) fun m2 hm2 => ?_
  iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
  let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
  have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ hdropL
  refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 32) hdropL (by fperm hm2) fun m3 hm3 => ?_
  let knBs := keyIvBs.take 32 ++ nonce
  refine hk (by rw [List.length_append, hk32L, hnonceL]) (by simp [hk32L])
    (by simp [hk32L]) m3 ?_
  rw [← eq_append_off hk32L (by rw [hk32L, hnonceL]; decide), hKeySplit]; fperm hm3
private theorem tls13RecordSealChaCha20_wp (Γ : Env)
    (hAad : HasSpec Γ "tls13_build_record_aad" tls13BuildRecordAadSpec)
    (hNonce : HasSpec Γ "tls13_make_nonce" tls13MakeNonceSpec)
    (hZero : HasSpec Γ "memzero_bytes" ChaChaPoly.memzeroBytesSpec)
    (hSeal : HasSpec Γ "aead_chacha20_poly1305_seal" ChaChaPoly.aeadSealEnvSpec) :
    ∀ xs m Q X, tls13RecordSealChaCha20Spec xs m Q X →
      Func.wp Γ tls13RecordSealChaCha20Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (content : BitVec 64), (content_len : BitVec 64), (ctype_and_pad : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13RecordSealChaCha20Fn, tls13RecordSealBody, callRecordMemzeroK,
    callRecordAeadSealK, tls13RecordSealChaCha20Spec] at hspec ⊢; simp only [↓reduceIte]
  have hctNat : (ctype_and_pad &&& (255 : BitVec 64)).toNat = ctype_and_pad.toNat % 256 :=
    bv_toNat_and_two_pow_sub_one (k := 8) ctype_and_pad
  have hpadNat : (ctype_and_pad >>> (8 : Nat)).toNat = ctype_and_pad.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hInv : ¬ tls13SealValid content_len ctype_and_pad → Q (0#64, ()) m :=
    fun hnv => by rw [ite_eq_right hnv] at hspec; exact hspec
  iterate 3 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, OpCode.wp_lshr, OpCode.wp,
    CmpOp.evalBits, vals, Arg.val, lift2, liftCmp])
  rw [show ctype_and_pad >>> ((8 : BitVec 64).toNat % 64) = ctype_and_pad >>> (8 : Nat) from rfl]
  by_cases hct : ctype_and_pad.toNat % 256 ≠ 0
  · refine wp_jnz_t (decide_eq_true fun hz => hct (by rw [← hctNat, hz]; rfl))
      (wp_ule_jnz content_len 65535 (fun hcl => wp_ule_jnz (ctype_and_pad >>> (8 : Nat)) 65535
        (fun hpd0 => ?_) (fun hpd0 => hInv fun hv => hpd0 (hpadNat.symm ▸ hv.2.2.1)))
        (fun hcl => hInv fun hv => hcl hv.2.1))
    have hpd : ctype_and_pad.toNat / 256 ≤ 65535 := hpadNat ▸ hpd0
    iterate 3 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
    let ctype8 := UInt8.ofNat (ctype_and_pad.toNat % 256); let pad := ctype_and_pad.toNat / 256
    let innerLen := content_len.toNat + 1 + pad; let encLen := innerLen + 16
    have hcl1Le : content_len.toNat + 1 ≤ 65536 := Nat.add_le_add_right hcl 1
    have hinnerLe : innerLen ≤ 131071 := Nat.add_le_add hcl1Le hpd
    have hinnerBv : content_len + 1 + (ctype_and_pad >>> (8 : Nat)) =
        BitVec.ofNat 64 innerLen := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_add, hpadNat, BitVec.toNat_ofNat]
      change ((content_len.toNat + 1) % 2 ^ 64 + pad) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (lt64 hcl1Le (by decide)), Nat.mod_eq_of_lt (lt64 hinnerLe (by decide))])
    have hencLt : encLen < 2 ^ 64 := lt64 (Nat.add_le_add_right hinnerLe 16) (by decide)
    rw [hinnerBv, HmacHkdf.add_u64_nat innerLen 16 hencLt rfl]
    refine wp_ule_jnz (BitVec.ofNat 64 encLen) 65535 (fun henc0 => ?_)
      (fun henc0 => hInv fun hv => henc0 ((bv64_ofNat_toNat_lt hencLt).symm ▸ hv.2.2.2))
    have henc : encLen ≤ 65535 := bv64_ofNat_toNat_lt hencLt ▸ henc0
    rw [ite_eq_left ⟨hct, hcl, hpd, henc⟩] at hspec
    rcases hspec with ⟨keyIvBs, contentBs, R, hkivL, hclen, hm, hQ⟩
    have hin65 : innerLen ≤ 65535 := Nat.le_trans (Nat.le_add_right _ 16) henc
    have hclLt : content_len.toNat < 2 ^ 64 := lt64 hcl (by decide)
    have hpdLt : pad < 2 ^ 64 := lt64 hpd (by decide)
    have h44inLt : 44 + innerLen < 2 ^ 64 := lt64 (Nat.add_le_add_left hin65 44) (by decide)
    obtain ⟨out5, aux, inner_pt, hout5, hauxDef, hiptDef⟩ :
        ∃ a b c, a = out_ws + 5#64 ∧ b = a + BitVec.ofNat 64 encLen + 72#64 ∧ c = b + 44#64 :=
      ⟨_, _, _, rfl, rfl, rfl⟩
    have hclBv : content_len = BitVec.ofNat 64 content_len.toNat :=
      BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_lt hclLt).symm
    have hReg := split_seal_region_cc out_ws content_len.toNat pad out5 aux inner_pt
      hout5 hauxDef hiptDef henc
    dsimp only at hReg ⊢; rw [hReg, ← hclBv] at hm; let aad := tls13RecordAad encLen
    refine stepAad_wp hAad (n := encLen) (by dsimp only [Arg.val]; exact bv64_ofNat_toNat_lt hencLt)
      (by fperm hm) fun m1 hm1 => ?_
    iterate 3 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
    rw [show out_ws + (5 : BitVec 64) = out5 from hout5.symm,
      show out5 + BitVec.ofNat 64 encLen + 72#64 = aux from hauxDef.symm]
    refine setup_key_nonce_cc hNonce hkivL (by fperm hm1) fun hknL hknTk hknDp m3 hm3 => ?_
    let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
    let knBs := keyIvBs.take 32 ++ nonce; refine wp_step_add _ _ _ ?_; dsimp only [Arg.val]
    rw [show aux + 44#64 = inner_pt from hiptDef.symm]
    refine copyBytesInlineK_wp (sbs := contentBs) (hclen ▸ Nat.le_refl _)
      (hclen ▸ Nat.le_of_lt hclLt) (by fperm hm3) fun m4 hm4 => ?_
    rw [List.take_of_length_le (hclen ▸ Nat.le_refl _)] at hm4
    iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, OpCode.wp_trunc, vals, Arg.val,
      lift1, lift2])
    obtain ⟨bs0, hbs0L, hm4c⟩ := region_sep_elim (by fperm hm4 :
      (region (inner_pt + content_len) 1 ⋆ _) m4)
    rcases bs0 with _ | ⟨b0, _ | _⟩ <;> try (simp at hbs0L)
    refine wp_store_cell (t := i8) (by decide) (by
      dsimp only [Arg.val]
      rwa [show cell (t := i8) (inner_pt + content_len) b0.toBitVec = Eq ([b0].At _) by
        change Eq ((Int.toBytes 1 b0.toBitVec.toInt).At _) = _
        rw [int_toBytes1_bv8, UInt8.ofBitVec_toBitVec]]) fun m5 hm5 => ?_
    have hct8 : UInt8.ofBitVec ((ctype_and_pad &&& (255 : BitVec 64)).setWidth 8) = ctype8 :=
      UInt8.toBitVec_inj.mp (by
        change (ctype_and_pad &&& (255 : BitVec 64)).setWidth 8 = _
        rw [bv64_setWidth8_eq, hctNat, Nat.mod_mod])
    change (Eq ((Int.toBytes 1 ((ctype_and_pad &&& (255 : BitVec 64)).setWidth 8).toInt).At _) ⋆
      _) m5 at hm5; rw [int_toBytes1_bv8, hct8] at hm5
    refine wp_step_add _ _ _ ?_; dsimp only [Arg.val]
    obtain ⟨oldPad, holdPadL, hm5P⟩ := region_sep_elim (by fperm hm5 :
      (region (inner_pt + content_len + 1#64) pad ⋆ _) m5)
    refine stepMemzero_cc hZero (n := pad) (holdPadL ▸ hpdLt) holdPadL (BitVec.eq_of_toNat_eq (by
      dsimp only [Arg.val]; rw [hpadNat, bv64_ofNat_toNat_lt hpdLt])) hm5P fun m6 hm6 => ?_
    refine wp_step_copy _ _ ?_; let inner := tls13PackInnerPlaintext contentBs ctype8 pad
    have hinnerL : inner.length = innerLen := by rw [tls13PackInnerPlaintext_length, ← hclen]
    have hEqInner : (Eq (contentBs.At inner_pt) ⋆ Eq ([ctype8].At (inner_pt + content_len)) ⋆
        Eq ((List.replicate pad 0).At (inner_pt + content_len + 1#64))) =
        Eq (inner.At inner_pt) := by
      dsimp only [inner, tls13PackInnerPlaintext]
      rw [show content_len = BitVec.ofNat 64 contentBs.length from hclen ▸ hclBv,
        eq_append_At inner_pt (contentBs ++ [ctype8]) (List.replicate pad 0) (by
          rw [List.length_append, List.length_singleton, List.length_replicate, ← hclen]
          exact le64 hin65 (by decide)),
        eq_append_At inner_pt contentBs [ctype8] (by
          rw [List.length_singleton, ← hclen]
          exact le64 (Nat.add_le_add_right hcl 1) (by decide)),
        List.length_append, List.length_singleton, ← HmacHkdf.bv_add_ofNat_add]
    obtain ⟨ws0, hws0L, hm6W⟩ := region_sep_elim (by rw [← hEqInner]; fperm [bytes] hm6 :
      (region out5 (innerLen + 88) ⋆ (Eq (knBs.At aux) ⋆ Eq (inner.At inner_pt) ⋆
        Eq (aad.At out_ws) ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R)) m6)
    let ctTag := ChaChaPoly.aeadSealCombined (keyIvBs.take 32) nonce aad inner
    let Rs := Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R
    refine HmacHkdf.stepCall (fun (ok, ()) m7 => ok = 1#64 ∧
        (Eq ((ctTag ++ List.replicate 72 0).At out5) ⋆ Eq (knBs.At aux) ⋆ Eq (aad.At out_ws) ⋆
          Eq (inner.At inner_pt) ⋆ Rs) m7)
      (hSeal _ m6 _ X (Or.inr ⟨ws0, knBs, aad, inner, Rs, by rw [hws0L, hinnerL], hknL,
        by rw [tls13RecordAad_length]; decide,
        by rw [hinnerL]; exact Nat.le_trans hin65 (by decide),
        by rw [hinnerL]; exact le64 (Nat.add_le_add_right hin65 88) (by decide),
        by dsimp only [Arg.val]; rw [tls13RecordAad_length]; rfl,
        by dsimp only [Arg.val]; rw [hinnerL], by dsimp only [Arg.val]; fperm [Rs] hm6W,
        fun _ h => ⟨rfl, by rwa [hknTk, hknDp] at h⟩⟩))
      fun ⟨ok, ⟨⟩⟩ m7 ⟨hok1, hm7⟩ => ?_; subst hok1
    refine wp_step_add _ _ _ ?_; dsimp only [Arg.val]
    refine stepMemzero_cc hZero (bs := knBs ++ inner) (n := 44 + innerLen)
      (by rw [List.length_append, hknL, hinnerL]; exact h44inLt)
      (by rw [List.length_append, hknL, hinnerL])
      (by dsimp only [Arg.val]; rw [Nat.add_comm 44 innerLen]
          exact HmacHkdf.add_u64_nat innerLen 44#64 (Nat.add_comm 44 innerLen ▸ h44inLt) rfl)
      (by rw [← eq_append_off hknL (by rw [hknL, hinnerL]; exact Nat.le_of_lt h44inLt), ← hiptDef]
          fperm [Rs] hm7) fun m8 hm8 => ?_; rw [wp_ret]
    have hctTagL : ctTag.length = encLen := by rw [ChaChaPoly.aeadSealCombined_length, hinnerL]
    rw [eq_append_At out5 ctTag (List.replicate 72 0) (by
      rw [hctTagL, List.length_replicate]; exact le64 (Nat.add_le_add_right henc 72) (by decide)),
      hctTagL] at hm8; refine hQ m8 ?_
    rw [show tls13RecordSeal .chacha20Poly1305Sha256 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad = aad ++ ctTag by
        dsimp only [tls13RecordSeal, tls13AeadSeal, aad, ctTag, encLen, inner, nonce]; rw [hinnerL],
      ← eq_append_off (tls13RecordAad_length encLen) (by
        rw [tls13RecordAad_length, hctTagL]; exact le64 (Nat.add_le_add_left henc 5) (by decide)),
      ← hout5, show Eq ((List.replicate (innerLen + tls13RecordChaChaSealWorkBytes) 0).At
          (out_ws + BitVec.ofNat 64 (5 + encLen))) = (Eq ((List.replicate 72 0).At
          (out5 + BitVec.ofNat 64 encLen)) ⋆ Eq ((List.replicate (44 + innerLen) 0).At aux)) by
        rw [show innerLen + tls13RecordChaChaSealWorkBytes = 72 + (44 + innerLen) from
            (Nat.add_comm innerLen (72 + 44)).trans (Nat.add_assoc 72 44 innerLen),
          HmacHkdf.rep_add_u8 72 (44 + innerLen) 0,
          eq_append_At (out_ws + BitVec.ofNat 64 (5 + encLen)) _ _ (by
            rw [List.length_replicate, List.length_replicate]
            exact le64 (Nat.add_le_add_left (Nat.add_le_add_left hin65 44) 72) (by decide)),
          List.length_replicate, hauxDef, show out_ws + BitVec.ofNat 64 (5 + encLen) =
            out5 + BitVec.ofNat 64 encLen by
            rw [hout5]; exact (HmacHkdf.bv_add_ofNat_add _ 5 _).symm]]
    fperm [Rs, aad] hm8
  · exact wp_jnz_f (decide_eq_false fun hne => hct fun hz =>
      hne (BitVec.eq_of_toNat_eq (by rw [hctNat, hz]; rfl)))
      (by rw [wp_ret]; exact hInv fun hv => hct hv.1)
private theorem bv8_or_eq_zero_iff (a b : BitVec 8) : (a ||| b) = 0#8 ↔ a = 0#8 ∧ b = 0#8 :=
  ⟨fun h => ⟨BitVec.eq_of_getLsbD_eq fun i _ => by
      have hi := congrArg (·.getLsbD i) h; simp at hi ⊢; exact hi.1,
    BitVec.eq_of_getLsbD_eq fun i _ => by
      have hi := congrArg (·.getLsbD i) h; simp at hi ⊢; exact hi.2⟩,
   fun ⟨ha, hb⟩ => by subst ha hb; rfl⟩
private theorem bv8_xor_eq_zero_iff (a b : BitVec 8) : (a ^^^ b) = 0#8 ↔ a = b :=
  ⟨fun h => by simpa [BitVec.xor_assoc] using congrArg (· ^^^ b) h, fun h => h ▸ BitVec.xor_self⟩
private theorem ofBytes_or5_xor_eq_zero_iff {xs ys : List UInt8}
    (hx : xs.length = 5) (hy : ys.length = 5) :
    ((BitVec.ofInt 8 (Int.ofBytes (xs.take 1)) ^^^ BitVec.ofInt 8 (Int.ofBytes (ys.take 1))) |||
     (BitVec.ofInt 8 (Int.ofBytes ((xs.drop 1).take 1)) ^^^
       BitVec.ofInt 8 (Int.ofBytes ((ys.drop 1).take 1))) |||
     ((BitVec.ofInt 8 (Int.ofBytes ((xs.drop 2).take 1)) ^^^
        BitVec.ofInt 8 (Int.ofBytes ((ys.drop 2).take 1))) |||
      (BitVec.ofInt 8 (Int.ofBytes ((xs.drop 3).take 1)) ^^^
        BitVec.ofInt 8 (Int.ofBytes ((ys.drop 3).take 1)))) |||
     (BitVec.ofInt 8 (Int.ofBytes ((xs.drop 4).take 1)) ^^^
       BitVec.ofInt 8 (Int.ofBytes ((ys.drop 4).take 1)))) = 0#8 ↔ xs = ys := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hx
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩⟩ <;> simp at hy
  have hb : ∀ u : UInt8, BitVec.ofInt 8 (Int.ofBytes [u]) = u.toBitVec := fun u =>
    BitVec.eq_of_toNat_eq (by simp [Int.ofBytes, Int.zero_mul, Int.zero_add])
  simp only [List.take, List.drop, hb, bv8_or_eq_zero_iff, bv8_xor_eq_zero_iff,
    UInt8.toBitVec_inj, List.cons.injEq, and_true, and_assoc]
public theorem wp_check_record_hdr5 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rec aux : Val i64} {hdr5 aad : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs} (hRec5 : hdr5.length = 5) (haadL : aad.length = 5)
    (hm : (Eq (hdr5.At rec) ⋆ Eq (aad.At aux) ⋆ R) m)
    (hk : wp Γ Q X (k (decide (hdr5 = aad), ())) m) :
    wp Γ Q X (tqbe {
      %r0:i8 = load %rec  %a0:i8 = load %aux  %d0:i8 = xor %r0, %a0
      %rp1:l = add %rec, 1  %ap1:l = add %aux, 1
      %r1:i8 = load %rp1  %a1:i8 = load %ap1  %d1:i8 = xor %r1, %a1
      %rp2:l = add %rec, 2  %ap2:l = add %aux, 2
      %r2:i8 = load %rp2  %a2:i8 = load %ap2  %d2:i8 = xor %r2, %a2
      %rp3:l = add %rec, 3  %ap3:l = add %aux, 3
      %r3:i8 = load %rp3  %a3:i8 = load %ap3  %d3:i8 = xor %r3, %a3
      %rp4:l = add %rec, 4  %ap4:l = add %aux, 4
      %r4:i8 = load %rp4  %a4:i8 = load %ap4  %d4:i8 = xor %r4, %a4
      %o01:i8 = or %d0, %d1  %o23:i8 = or %d2, %d3
      %o03:i8 = or %o01, %o23  %hdiff:i8 = or %o03, %d4
      ⟨Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i8 .bool rfl) (.var hdiff, .imm 0, ())) k⟩
    }) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      exact (congrArg (fun b => wp Γ Q X (k (b, ())) m) (by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        exact ofBytes_or5_xor_eq_zero_iff hRec5 haadL)).mpr hk
private theorem tls13UnpadInnerPlaintext_eq_none_iff :
    ∀ bs : List UInt8, tls13UnpadInnerPlaintext bs = none → bs = List.replicate bs.length 0
  | [], _ => rfl
  | b :: rest, h => by
    dsimp only [tls13UnpadInnerPlaintext] at h
    cases hr : tls13UnpadInnerPlaintext rest <;> rw [hr] at h
    · cases hbeq : (b == 0) <;> rw [hbeq] at h
      · cases h
      · exact eq_of_beq hbeq ▸ congrArg (0 :: ·) (tls13UnpadInnerPlaintext_eq_none_iff rest hr)
    · cases h
private theorem tls13UnpadInnerPlaintext_eq_some_pack :
    ∀ (bs content : List UInt8) (ct : UInt8),
      tls13UnpadInnerPlaintext bs = some (content, ct) → content.length + 1 ≤ bs.length ∧
      bs = tls13PackInnerPlaintext content ct (bs.length - 1 - content.length)
  | [], _, _, h => by cases h
  | b :: rest, content, ct, h => by
    dsimp only [tls13UnpadInnerPlaintext] at h
    cases hr : tls13UnpadInnerPlaintext rest with
    | some p =>
      rw [hr] at h; injection h with hp; injection hp with h1 h2; subst h1 h2
      obtain ⟨hle', heq⟩ := tls13UnpadInnerPlaintext_eq_some_pack rest p.1 p.2 hr
      refine ⟨Nat.succ_le_succ hle', ?_⟩; dsimp only [tls13PackInnerPlaintext] at heq ⊢
      rw [show (b :: rest).length - 1 - (b :: p.1).length = rest.length - 1 - p.1.length by
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm 1 p.1.length]]
      simpa using congrArg (b :: ·) heq
    | none =>
      rw [hr] at h; cases hbeq : (b == 0) <;> rw [hbeq] at h
      · injection h with hp; injection hp with h1 h2; subst h1 h2
        refine ⟨by simp, ?_⟩; dsimp only [tls13PackInnerPlaintext]
        rw [show (b :: rest).length - 1 - ([] : List UInt8).length = rest.length by simp]
        simpa using congrArg (b :: ·) (tls13UnpadInnerPlaintext_eq_none_iff rest hr)
      · cases h
public theorem recordOpen_finish {Q : Post [i64]} {m7 : Mem 64} {out_ws : BitVec 64}
    {Rpost : Mem 64 → Prop} {c : Tls13Cipher} {keys : Tls13TrafficKeys} {seq_num : BitVec 64}
    {recBs : List UInt8} {innerLen : Nat} {opened : Option (List UInt8)}
    {okAead : Bool} {ptOut : List UInt8}
    (hSome : ∀ content ct m',
      tls13RecordOpen c keys (UInt64.ofBitVec seq_num) recBs = some (content, ct) →
      (Eq ((tls13UnpadMetaBytes content.length ct ++
          tls13PackInnerPlaintext content ct (innerLen - 1 - content.length)).At out_ws) ⋆
        Rpost) m' → Q (1#64, ()) m')
    (hNone : ∀ m', tls13RecordOpen c keys (UInt64.ofBitVec seq_num) recBs = none →
      (Eq ((List.replicate (16 + innerLen) 0).At out_ws) ⋆ Rpost) m' → Q (0#64, ()) m')
    (hRecOpen : tls13RecordOpen c keys (UInt64.ofBitVec seq_num) recBs =
      match opened with | none => none | some x => tls13UnpadInnerPlaintext x)
    (hOkA : okAead = true → opened = some ptOut) (hFailA : okAead = false → opened = none)
    (hptOutL : ptOut.length = innerLen)
    (hm7' : (Eq ((if okAead && (tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)).1 then
        let uSt := tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)
        tls13UnpadMetaBytes uSt.2.1 uSt.2.2 ++ ptOut
      else List.replicate (16 + innerLen) 0).At out_ws) ⋆ Rpost) m7) :
    Q (if okAead && (tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)).1 then 1#64 else 0#64,
      ()) m7 := by
  cases ha : okAead with
  | false => rw [hFailA ha] at hRecOpen; exact hNone m7 hRecOpen (by simpa [ha] using hm7')
  | true =>
    rw [hOkA ha] at hRecOpen; dsimp only at hRecOpen
    have huBridge := tls13UnpadInnerCt_spec_unpad ptOut; dsimp only at huBridge
    let uSt := tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)
    by_cases hu : (tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)).1 = true
    · have husome : tls13UnpadInnerPlaintext ptOut = some (ptOut.take uSt.2.1, uSt.2.2) := by
        rw [← huBridge.1]; dsimp only [uSt]; simp [hu]
      have htkL : (ptOut.take uSt.2.1).length = uSt.2.1 :=
        List.length_take_of_le (Nat.le_of_lt (huBridge.2.1 hu))
      have hpack := (tls13UnpadInnerPlaintext_eq_some_pack _ _ _ husome).2
      rw [hptOutL, htkL] at hpack; simp only [ha, Bool.true_and, hu, ↓reduceIte] at hm7' ⊢
      exact hSome _ _ m7 (hRecOpen.trans husome)
        (by rw [htkL]; dsimp only [uSt] at hpack; rwa [← hpack])
    · have huf := Bool.eq_false_iff.mpr hu
      have hunone : tls13UnpadInnerPlaintext ptOut = none := by rw [← huBridge.1]; simp [huf]
      simp only [ha, Bool.true_and, huf, Bool.false_eq_true, ↓reduceIte] at hm7' ⊢
      exact hNone m7 (hRecOpen.trans hunone) hm7'
/-- Functional contract for `tls13_record_open_chacha20`. -/
@[expose] public def tls13RecordOpenChaCha20Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let out_ws := args.1; let key_iv := args.2.1; let seq_num := args.2.2.1
    let recP := args.2.2.2.1; let rec_len := args.2.2.2.2.1
    if 21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541 then
      let innerLen := rec_len.toNat - 21
      ∃ (keyIvBs recBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ rec_len.toNat = recBs.length ∧
        (region out_ws (16 + innerLen + tls13RecordChaChaOpenWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
        Option.casesOn
          (tls13RecordOpen .chacha20Poly1305Sha256 keys (UInt64.ofBitVec seq_num) recBs)
          (if recBs.take 5 = tls13RecordAad (recBs.length - 5) then
            ∀ m', (Eq ((List.replicate (16 + innerLen) 0).At out_ws) ⋆
              Eq ((List.replicate tls13RecordChaChaOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (0#64, ()) m'
          else
            ∀ m', (region out_ws (16 + innerLen + tls13RecordChaChaOpenWorkBytes) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (0#64, ()) m')
          (fun p =>
            ∀ m',
              let outBs := tls13UnpadMetaBytes p.1.length p.2 ++
                tls13PackInnerPlaintext p.1 p.2 (innerLen - 1 - p.1.length)
              (Eq (outBs.At out_ws) ⋆
                Eq ((List.replicate tls13RecordChaChaOpenWorkBytes 0).At
                  (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
                Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (1#64, ()) m')
    else Q (0#64, ()) m
private theorem tls13RecordOpenChaCha20_wp (Γ : Env)
    (hAad : HasSpec Γ "tls13_build_record_aad" tls13BuildRecordAadSpec)
    (hNonce : HasSpec Γ "tls13_make_nonce" tls13MakeNonceSpec)
    (hOpen : HasSpec Γ "aead_chacha20_poly1305_open" ChaChaPoly.aeadOpenEnvSpec)
    (hUnpad : HasSpec Γ "tls13_unpad_inner_ct" tls13UnpadInnerCtSpec)
    (hMask : HasSpec Γ "ct_mask_bytes" ChaChaPoly.ctMaskBytesSpec)
    (hZero : HasSpec Γ "memzero_bytes" ChaChaPoly.memzeroBytesSpec) :
    ∀ xs m Q X, tls13RecordOpenChaCha20Spec xs m Q X →
      Func.wp Γ tls13RecordOpenChaCha20Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (rec : BitVec 64), (rec_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13RecordOpenChaCha20Fn, tls13RecordOpenBody, callRecordAeadOpenK,
    callRecordCtMaskK, callRecordMemzeroK, tls13RecordOpenChaCha20Spec] at hspec ⊢
  simp only [↓reduceIte]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
  by_cases hmin : 21 ≤ rec_len.toNat
  · refine wp_jnz_t (uleT hmin) ?_
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
    by_cases hmax : rec_len.toNat < 65541
    · refine wp_jnz_t (by simpa [BitVec.ult] using decide_eq_true hmax) ?_
      iterate 5 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_sub, OpCode.wp_add, vals, Arg.val,
        lift2])
      rw [ite_eq_left ⟨hmin, hmax⟩] at hspec
      rcases hspec with ⟨keyIvBs, recBs, R, hkivL, hrecL, hm, hQ⟩
      let encLen := rec_len.toNat - 5; let innerLen := rec_len.toNat - 21
      have hrlLe : rec_len.toNat ≤ 65540 := Nat.le_of_lt_succ hmax
      have h5Le : 5 ≤ rec_len.toNat := Nat.le_trans (by decide : 5 ≤ 21) hmin
      have h16Le : 16 ≤ encLen := Nat.le_sub_of_add_le (Nat.add_comm 16 5 ▸ hmin)
      have hencLe : encLen ≤ 65540 := Nat.le_trans (Nat.sub_le _ 5) hrlLe
      have hin65 : innerLen ≤ 65535 := Nat.le_trans (Nat.sub_le_sub_right hrlLe 21) (by decide)
      have hin16Eq : innerLen + 16 = encLen := by
        change rec_len.toNat - (5 + 16) + 16 = _; rw [← Nat.sub_sub, Nat.sub_add_cancel h16Le]
      have hencLt : encLen < 2 ^ 64 := lt64 hencLe (by decide)
      have hinLt : innerLen < 2 ^ 64 := lt64 hin65 (by decide)
      have h16inLt : 16 + innerLen < 2 ^ 64 := lt64 (Nat.add_le_add_left hin65 16) (by decide)
      rw [show rec_len - (5 : BitVec 64) = BitVec.ofNat 64 encLen from BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (5 : BitVec 64).toNat ≤ _ from h5Le))]
          exact (bv64_ofNat_toNat_lt hencLt).symm),
        show BitVec.ofNat 64 encLen - (16 : BitVec 64) = BitVec.ofNat 64 innerLen by
          rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
            HmacHkdf.bv64_sub_nat encLen 16 h16Le hencLt, Nat.sub_sub]]
      obtain ⟨out_pt, aux, hoptDef, hauxDef⟩ :
          ∃ a b, a = out_ws + 16#64 ∧ b = a + BitVec.ofNat 64 innerLen + 88#64 := ⟨_, _, rfl, rfl⟩
      have hspOut : region out_ws (16 + innerLen + tls13RecordChaChaOpenWorkBytes) =
          (region out_ws 16 ⋆ region out_pt (innerLen + 88) ⋆ region aux 5 ⋆
            region (aux + 5#64) 3 ⋆ region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12) := by
        have htot : 16 + ((innerLen + 88) + 52) ≤ 2 ^ 64 := le64 (Nat.add_le_add_left
          (Nat.add_le_add_right (Nat.add_le_add_right hin65 88) 52) 16) (by decide)
        rw [show 16 + innerLen + tls13RecordChaChaOpenWorkBytes = 16 + ((innerLen + 88) + 52) by
            dsimp only [tls13RecordChaChaOpenWorkBytes]
            rw [show (140 : Nat) = 88 + 52 from rfl, Nat.add_assoc 16, ← Nat.add_assoc innerLen 88],
          region_split (n1 := 16) htot, region_split (n1 := innerLen + 88) (add_le_r htot),
          show (52 : Nat) = 5 + (3 + (32 + 12)) from rfl, region_split (n1 := 5) (by decide),
          region_split (n1 := 3) (by decide), region_split (n1 := 32) (by decide), ← hoptDef,
          show out_pt + BitVec.ofNat 64 (innerLen + 88) = aux by
            rw [hauxDef, ← bv_add_ofNat, ← BitVec.add_assoc],
          HmacHkdf.bv_add_ofNat_add aux 5 3, show (5 + 3 : Nat) = 8 from rfl,
          HmacHkdf.bv_add_ofNat_add aux 8 32]; simp only [Nat.reduceAdd, sep_assoc]
      rw [show out_ws + (16 : BitVec 64) = out_pt from hoptDef.symm,
        show out_pt + BitVec.ofNat 64 innerLen + 88#64 = aux from hauxDef.symm]
      have hmS := hm; rw [hspOut] at hmS; let aad := tls13RecordAad encLen
      have haadL := tls13RecordAad_length encLen
      have hRec5 : (recBs.take 5).length = 5 := List.length_take_of_le (hrecL ▸ h5Le)
      have hRecSplit : Eq (recBs.At rec) =
          (Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64))) := by
        conv => lhs; rw [← List.take_append_drop 5 recBs]
        rw [eq_append_At rec _ _ (by rw [hRec5, List.length_drop, ← hrecL]
                                     exact le64 (Nat.add_le_add_left hencLe 5) (by decide)), hRec5]
      have hopenBnd : ¬ (recBs.length < 5 + 16 ∨ 5 + 65536 ≤ recBs.length) :=
        hrecL ▸ fun h => h.elim (Nat.not_lt_of_ge hmin) (Nat.not_le_of_gt hmax)
      have hencRec : recBs.length - 5 = encLen := hrecL ▸ rfl
      refine stepAad_wp hAad (n := encLen)
        (by dsimp only [Arg.val]; exact bv64_ofNat_toNat_lt hencLt) (by fperm hmS) fun m1 hm1 => ?_
      rw [hRecSplit] at hm1
      refine wp_check_record_hdr5 hRec5 haadL (by fperm hm1) (wp_step_copy _ _ ?_)
      dsimp only [Arg.val]; by_cases hhdr : recBs.take 5 = aad
      · refine wp_jnz_t (decide_eq_true hhdr) (wp_step_add _ _ _ ?_); dsimp only [Arg.val]
        rw [show aux + (8 : BitVec 64) = aux + 8#64 from rfl]
        rw [show aux + 40#64 = aux + 8#64 + 32#64 from
          (HmacHkdf.bv_add_ofNat_add aux 8 32).symm] at hm1
        refine setup_key_nonce_cc hNonce hkivL (by fperm hm1) fun hknL hknTk hknDp m3 hm3 => ?_
        refine wp_step_add _ _ _ ?_; dsimp only [Arg.val]
        let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
        let knBs := keyIvBs.take 32 ++ nonce; let ctTag := recBs.drop 5
        let Ro := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region (aux + 5#64) 3 ⋆
          Eq (keyIvBs.At key_iv) ⋆ R
        obtain ⟨ws0, hws0L, hm3W⟩ := region_sep_elim (by dsimp only [Ro]; fperm hm3 :
          (region out_pt (innerLen + 88) ⋆ (Eq (knBs.At (aux + 8#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆
            Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ Ro)) m3)
        have hctTagL : ctTag.length = innerLen + 16 := by
          rw [List.length_drop, ← hrecL]; exact hin16Eq.symm
        let aRes := ChaChaPoly.aeadOpenCT (keyIvBs.take 32) nonce aad
          (ctTag.take innerLen) (ctTag.drop innerLen)
        have haSpec := ChaChaPoly.aeadOpenCT_spec (keyIvBs.take 32) nonce aad
          (ctTag.take innerLen) (ctTag.drop innerLen)
        have hptOutL : aRes.2.length = innerLen := by
          have h := haSpec.1; rwa [List.length_take_of_le (hctTagL ▸ Nat.le_add_right _ 16)] at h
        refine HmacHkdf.stepCall (fun (rcA, ()) m4 => rcA = (if aRes.1 then 1#64 else 0#64) ∧
            (Eq ((aRes.2 ++ List.replicate 88 0).At out_pt) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
              Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆ Ro) m4)
          (hOpen _ m3 _ X (Or.inr ⟨ws0, knBs, recBs.take 5, ctTag, innerLen, Ro, hctTagL, hws0L,
            hknL, by rw [hRec5]; decide, Nat.le_trans hin65 (by decide),
            le64 (Nat.add_le_add_right hin65 88) (by decide),
            by dsimp only [Arg.val]; rw [hRec5]; rfl,
            by dsimp only [Arg.val]; rw [hctTagL, hin16Eq], by dsimp only [Arg.val]; fperm hm3W,
            fun _ h => by
              dsimp only [Arg.val] at h ⊢; rw [hknTk, hknDp, hhdr] at h ⊢; exact ⟨rfl, h⟩⟩))
          fun ⟨rcA, ⟨⟩⟩ m4 ⟨hrcA, hm4⟩ => ?_; subst hrcA
        rw [eq_append_At out_pt aRes.2 (List.replicate 88 0) (by
          rw [hptOutL, List.length_replicate]
          exact le64 (Nat.add_le_add_right hin65 88) (by decide)), hptOutL] at hm4
        let uSt := tls13UnpadRevLoop aRes.2 aRes.2.length (false, 0, 0)
        let Ru := Eq ((List.replicate 88 0).At (out_pt + BitVec.ofNat 64 innerLen)) ⋆
          Eq (knBs.At (aux + 8#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆
          Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ Eq (keyIvBs.At key_iv) ⋆ R
        refine HmacHkdf.stepCall (fun (rcU, ()) m5 => rcU = (if uSt.1 then 1#64 else 0#64) ∧
            (Eq (aRes.2.At out_pt) ⋆ Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆ Ru) m5)
          (hUnpad _ m4 _ X ⟨aRes.2, Ru,
            by dsimp only [vals, Arg.val]; rw [bv64_ofNat_toNat_lt hinLt, hptOutL],
            by dsimp only [vals, Arg.val]; fperm [Ro, Ru] hm4, fun _ h => ⟨rfl, h⟩⟩)
          fun ⟨rcU, ⟨⟩⟩ m5 ⟨hrcU, hm5⟩ => ?_; subst hrcU
        iterate 3 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, OpCode.wp_add, OpCode.wp,
          CmpOp.evalBits, vals, Arg.val, lift2, liftCmp])
        rw [show ((if aRes.1 then (1#64 : BitVec 64) else 0#64) &&&
              (if uSt.1 then 1#64 else 0#64)) =
              if aRes.1 && uSt.1 then 1#64 else 0#64 by cases aRes.1 <;> cases uSt.1 <;> decide,
          show decide ((if aRes.1 && uSt.1 then (1#64 : BitVec 64) else 0#64) = 1) =
              (aRes.1 && uSt.1) by cases aRes.1 && uSt.1 <;> decide]
        let outComb := tls13UnpadMetaBytes uSt.2.1 uSt.2.2 ++ aRes.2
        let maskedOut := if aRes.1 && uSt.1 then outComb else List.replicate (16 + innerLen) 0
        have houtCombL : outComb.length = 16 + innerLen := by
          rw [List.length_append, tls13UnpadMetaBytes_length, hptOutL]
        let Rm := Eq ((List.replicate 88 0).At (out_pt + BitVec.ofNat 64 innerLen)) ⋆
          Eq (knBs.At (aux + 8#64)) ⋆ Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
        refine HmacHkdf.stepCall (fun () m6 => (Eq (maskedOut.At out_ws) ⋆ Rm) m6)
          (hMask _ m5 _ X ⟨outComb, Rm, houtCombL ▸ h16inLt, by
              rw [houtCombL, BitVec.add_comm, Nat.add_comm 16 innerLen]
              exact HmacHkdf.add_u64_nat innerLen (c := 16) 16 (Nat.add_comm 16 innerLen ▸ h16inLt),
            by dsimp only [Arg.val, Rm]
               rw [← eq_append_off (tls13UnpadMetaBytes_length _ _)
                 (by rw [tls13UnpadMetaBytes_length, hptOutL]; exact Nat.le_of_lt h16inLt),
                 ← hoptDef, hRecSplit]; fperm [Ru, ctTag] hm5,
            fun _ h => by dsimp only [maskedOut]; rwa [houtCombL] at h⟩) fun () m6 hm6 => ?_
        refine wp_step_copy _ _ ?_; dsimp only [Arg.val]
        let Rz := Eq (maskedOut.At out_ws) ⋆
          Eq ((List.replicate 88 0).At (out_pt + BitVec.ofNat 64 innerLen)) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
        obtain ⟨pad3, hpad3L, hm6P⟩ := region_sep_elim (by fperm [Rm, Rz] hm6 :
          (region (aux + 5#64) 3 ⋆ (Eq (aad.At aux) ⋆ Eq (knBs.At (aux + 8#64)) ⋆ Rz)) m6)
        let aux52 := aad ++ pad3 ++ knBs
        refine stepMemzero_cc hZero (bs := aux52) (n := 52)
          (by rw [List.length_append, List.length_append, haadL, hpad3L, hknL]; decide)
          (by rw [List.length_append, List.length_append, haadL, hpad3L, hknL]) rfl
          (by rw [show Eq (aux52.At aux) = (Eq (aad.At aux) ⋆ Eq (pad3.At (aux + 5#64)) ⋆
                Eq (knBs.At (aux + 8#64))) by
                dsimp only [aux52]; rw [eq_append_At aux (aad ++ pad3) knBs
                  (by rw [List.length_append, haadL, hpad3L, hknL]; decide),
                  eq_append_At aux aad pad3 (by rw [haadL, hpad3L]; decide),
                  haadL, List.length_append, haadL, hpad3L]]
              fperm hm6P) fun m7 hm7 => ?_; rw [wp_ret]
        exact recordOpen_finish (c := .chacha20Poly1305Sha256)
          (keys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩)
          (opened := ChaChaPoly.aead_chacha20_poly1305_open (keyIvBs.take 32) nonce aad
            (ctTag.take innerLen) (ctTag.drop innerLen)) (okAead := aRes.1) (ptOut := aRes.2)
          (fun _ _ m' hEq hm' => by
            rw [hEq] at hQ; exact hQ m' (by simpa only [sep_assoc] using hm'))
          (fun m' hEq hm' => by
            rw [hEq, hencRec, ite_eq_left hhdr] at hQ
            exact hQ m' (by simpa only [sep_assoc] using hm'))
          (by dsimp only [tls13RecordOpen, tls13AeadOpen]
              rw [ite_eq_right hopenBnd, hencRec, hhdr, beq_self_eq_true, ite_eq_left rfl,
                ite_eq_right (hctTagL.symm ▸ Nat.not_lt_of_ge (Nat.le_add_left 16 _)),
                show (recBs.drop 5).length - 16 = innerLen from
                  hctTagL.symm ▸ Nat.add_sub_cancel _ 16]
              cases ChaChaPoly.aead_chacha20_poly1305_open (keyIvBs.take 32) nonce aad
                (ctTag.take innerLen) (ctTag.drop innerLen) <;> rfl)
          (fun h => haSpec.2.1 h) (fun h => (haSpec.2.2 h).1) hptOutL (by
            rw [show Eq ((List.replicate tls13RecordChaChaOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) = (Eq ((List.replicate 88 0).At
                (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq ((List.replicate 52 0).At aux)) by
              rw [show tls13RecordChaChaOpenWorkBytes = 88 + 52 from rfl,
                HmacHkdf.rep_add_u8 88 52 0,
                eq_append_At (out_ws + BitVec.ofNat 64 (16 + innerLen)) _ _ (by decide),
                List.length_replicate, hauxDef, show out_ws + BitVec.ofNat 64 (16 + innerLen) =
                  out_pt + BitVec.ofNat 64 innerLen by
                  rw [hoptDef]; exact (HmacHkdf.bv_add_ofNat_add _ 16 _).symm]]
            fperm [Rz] hm7)
      · refine wp_jnz_f (decide_eq_false hhdr) ?_
        let Ra := region out_ws 16 ⋆ region out_pt (innerLen + 88) ⋆ region (aux + 5#64) 3 ⋆
          region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12 ⋆ Eq (keyIvBs.At key_iv) ⋆
          Eq (recBs.At rec) ⋆ R
        refine stepMemzero_cc hZero (bs := aad) (n := 5) (R := Ra) (by rw [haadL]; decide) haadL rfl
          (by rw [← hRecSplit] at hm1; fperm [Ra] hm1) fun m2 hm2 => ?_; rw [wp_ret]
        rw [show tls13RecordOpen .chacha20Poly1305Sha256 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
              (UInt64.ofBitVec seq_num) recBs = none by
          dsimp only [tls13RecordOpen]; rw [ite_eq_right hopenBnd, hencRec]
          simp only [aad, Bool.eq_false_iff.mpr fun h => hhdr (eq_of_beq h),
            Bool.false_eq_true, ↓reduceIte]] at hQ
        dsimp only at hQ; rw [hencRec, ite_eq_right hhdr] at hQ
        refine hQ m2 ?_; rw [hspOut]; sep_frame [Ra] hm2 using [rep0_to_reg]
    · refine wp_jnz_f (by simpa [BitVec.ult] using decide_eq_false hmax) ?_
      rw [wp_ret]; rw [ite_eq_right fun hv => hmax hv.2] at hspec; exact hspec
  · refine wp_jnz_f (uleF hmin) ?_
    rw [wp_ret]; rw [ite_eq_right fun hv => hmin hv.1] at hspec; exact hspec
/-- Complete functional contract environment for `tls13RecordChaChaMod` (`21` functions). -/
@[expose] public def tls13RecordChaChaEnv : Env := fun f as rs =>
  let fb := ChaChaPoly.chaChaPolyEnv f
  if f == "tls13_make_nonce" then
    if h : as = [i64, i64, i64] ∧ rs = [] then h.1 ▸ h.2 ▸ tls13MakeNonceSpec else fb as rs
  else if f == "tls13_build_record_aad" then
    if h : as = [i64, i64] ∧ rs = [] then h.1 ▸ h.2 ▸ tls13BuildRecordAadSpec else fb as rs
  else if f == "tls13_unpad_inner_ct" then
    if h : as = [i64, i64, i64] ∧ rs = [i64] then h.1 ▸ h.2 ▸ tls13UnpadInnerCtSpec else fb as rs
  else if f == "tls13_record_seal_chacha20" then
    if h : as = [i64, i64, i64, i64, i64, i64] ∧ rs = [i64] then
      h.1 ▸ h.2 ▸ tls13RecordSealChaCha20Spec
    else fb as rs
  else if f == "tls13_record_open_chacha20" then
    if h : as = [i64, i64, i64, i64, i64] ∧ rs = [i64] then
      h.1 ▸ h.2 ▸ tls13RecordOpenChaCha20Spec
    else fb as rs
  else fb as rs
private theorem chaChaPolyEnv_refines_recordChaCha :
    ∀ g as bs xs m P E, ChaChaPoly.chaChaPolyEnv g as bs xs m P E →
      tls13RecordChaChaEnv g as bs xs m P E := by
  intro g as bs xs m P E h; dsimp only [tls13RecordChaChaEnv]
  cases h1 : (g == "tls13_make_nonce"); case true => rw [eq_of_beq h1] at h; exact h.elim
  cases h2 : (g == "tls13_build_record_aad"); case true => rw [eq_of_beq h2] at h; exact h.elim
  cases h3 : (g == "tls13_unpad_inner_ct"); case true => rw [eq_of_beq h3] at h; exact h.elim
  cases h4 : (g == "tls13_record_seal_chacha20"); case true => rw [eq_of_beq h4] at h; exact h.elim
  cases h5 : (g == "tls13_record_open_chacha20"); case true => rw [eq_of_beq h5] at h; exact h.elim
  exact h
private theorem tls13RecordChaChaMod_fn_wf : ∀ f ∈ tls13RecordChaChaMod.fns, f.Wf := fun f h => by
  rcases List.mem_append.mp h with hC | hT
  · exact moduleOk_fn_wf ChaChaPoly.chaChaPolyMod_ok hC
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl <;> first
      | exact tls13MakeNonce_wf | exact tls13BuildRecordAad_wf | exact tls13UnpadInnerCt_wf
      | exact tls13RecordSealChaCha20_wf | exact tls13RecordOpenChaCha20_wf
private theorem envEntry_self {as rs : List Ty} (S : Spec as rs) :
    ChaChaPoly.envEntry as rs S as rs = S := dite_eq_left ⟨rfl, rfl⟩
private theorem chacha_env_lift {f : Sym} {as rs : List Ty} {S : Spec as rs}
    (hEq : ChaChaPoly.chaChaPolyEnv f as rs = S) :
    ∀ xs m Q X, S xs m Q X → tls13RecordChaChaEnv f as rs xs m Q X :=
  fun xs m Q X h => chaChaPolyEnv_refines_recordChaCha f as rs xs m Q X (hEq.symm ▸ h)
/-- Closed `ModuleOk` certificate for all 21 functions in `tls13RecordChaChaMod` (`<= std3`). -/
public theorem tls13RecordChaChaMod_ok : ModuleOk tls13RecordChaChaEnv tls13RecordChaChaMod :=
  Module.moduleOk_of_checkAcyclic tls13RecordChaChaMod_acyclic tls13RecordChaChaMod_fn_wf
    fun fn h xs m Q X hc => by
      rcases List.mem_append.mp h with hC | hT
      · refine moduleOk_fn_wp ChaChaPoly.chaChaPolyMod_ok chaChaPolyEnv_refines_recordChaCha hC
          (fun _ _ _ _ hsp => by
            simp only [ChaChaPoly.chaChaPolyFns, List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsp) xs m Q X hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · exact tls13MakeNonce_wp tls13RecordChaChaEnv xs m Q X hc
        · exact tls13BuildRecordAad_wp tls13RecordChaChaEnv xs m Q X hc
        · exact tls13UnpadInnerCt_wp tls13RecordChaChaEnv xs m Q X hc
        · exact tls13RecordSealChaCha20_wp _ (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
            (chacha_env_lift (envEntry_self _)) (chacha_env_lift (envEntry_self _)) xs m Q X hc
        · exact tls13RecordOpenChaCha20_wp _ (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
            (chacha_env_lift (envEntry_self _)) (fun _ _ _ _ hs => hs)
            (chacha_env_lift (envEntry_self _)) (chacha_env_lift (envEntry_self _)) xs m Q X hc
end LeanQbe.T.Examples.Crypto.Tls13
