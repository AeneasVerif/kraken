/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.ProofsCore
public import LeanQbe.T.Examples.Crypto.Tls13.Aes256Record
public import LeanQbe.T.Examples.Crypto.AesGcm.Functional
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-! # Verified TLS 1.3 `AES-128-GCM` & `AES-256-GCM` Record-Layer Proofs (`Tls13.ProofsAes`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Tls13

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto
open scoped LeanQbe.T.FC

/-! ## 1. `Aes256Record` Well-Formedness, Acyclicity, & Static DOIT Safety -/

private theorem tls13RecordSealAes256_wf : Fn.Wf tls13RecordSealAes256Fn := by t_wf_reify
private theorem tls13RecordOpenAes256_wf : Fn.Wf tls13RecordOpenAes256Fn := by t_wf_reify
public theorem tls13RecordAes256Mod_acyclic :
    tls13RecordAes256Mod.checkAcyclic = true := by t_kernel_rfl
public theorem tls13RecordAes256Mod_doitSafe :
    tls13RecordAes256Mod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-! ## 2. Shared Memory, BitVec, & Combinator WP Helpers -/

private theorem split_keyIv {key_iv : BitVec 64} {klen : Nat} {keyIvBs : List UInt8}
    (hkivL : keyIvBs.length = klen + 12) (hfit : klen + 12 ≤ 2 ^ 64) :
    Eq (keyIvBs.At key_iv) =
      (Eq ((keyIvBs.take klen).At key_iv) ⋆
        Eq ((keyIvBs.drop klen).At (key_iv + BitVec.ofNat 64 klen))) := by
  conv => lhs; rw [← List.take_append_drop klen keyIvBs]
  rw [eq_append_At key_iv (keyIvBs.take klen) (keyIvBs.drop klen)
    (by rw [List.length_take_of_le (by omega), List.length_drop, hkivL]; omega),
    List.length_take_of_le (by omega)]
private theorem copyAeadKeyK_false_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src : BitVec 64} {keyBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hkey : keyBs.length = 16)
    (hm : (region dst 16 ⋆ Eq (keyBs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq (keyBs.At dst) ⋆ Eq (keyBs.At src) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copyAeadKeyK false dst src k) m := by
  obtain ⟨kws, hkL, hkBytes, hEqS⟩ := HmacHkdf.bs_to_array64 (p := src) (k := 2) (by decide) hkey
  rcases kws with _ | ⟨k0, _ | ⟨k1, _ | _⟩⟩ <;> simp at hkL; rw [hEqS] at hm
  have hmD := sep_mono (fun _ hf => region_to_array64 2 (by decide) hf)
    (by fperm hm : (region dst 16 ⋆ (array64 src [k0, k1] ⋆ R)) m)
  rw [sep_ex_l] at hmD; obtain ⟨dws, hmD⟩ := hmD; rw [sep_pure_l] at hmD; obtain ⟨hdL, hm0⟩ := hmD
  rcases dws with _ | ⟨d0, _ | ⟨d1, _ | _⟩⟩ <;> simp at hdL
  have hmS : (array64 src [k0, k1] ⋆ (array64 dst [d0, d1] ⋆ R)) m := by fperm hm0
  unfold copyAeadKeyK; simp only [Bool.false_eq_true, ↓reduceIte]
  refine wp_load_array64 (base := src) (xs := [k0, k1]) (i := 0)
    (by simp [Arg.val]) (by simp) hmS ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine wp_load_array64 (base := src) (xs := [k0, k1]) (i := 1) rfl (by simp) hmS ?_
  refine wp_store_array64 (i := 0) (by simp [Arg.val]) (by simp) hm0 fun m1 hm1 => ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine wp_store_array64 (i := 1) rfl (by simp) hm1 fun m2 hm2 => ?_
  refine hk m2 ?_
  dsimp only [Arg.val, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hm2
  rw [hEqS, ← hkBytes, ← HmacHkdf.array64_eq_bytesOf_At dst [k0, k1] (by simp)]
  fperm hm2
private theorem stepGcmMemzero_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    {buf : BitVec 64} {lenArg : Arg Val i64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hfit : bs.length < 2 ^ 64) (hbl : bs.length = n) (hn : lenArg.val = BitVec.ofNat 64 n)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "gcm_memzero" (as := [i64, i64]) (bs := []) (.var buf, lenArg, ()) k) m :=
  stepBytesMemzero_wp "gcm_memzero" (fun _ _ bs R _ _ _ h1 h2 hm hk => ⟨bs, R, h1, h2, hm, hk⟩)
    hZero hfit hbl hn hm hk
private theorem gcmOpen_out_length (is256 : Bool) (key iv aad ct tag : List UInt8) :
    let opened := if is256 then AesGcm.aes256GcmOpen key iv aad ct tag
      else AesGcm.aes128GcmOpen key iv aad ct tag
    (opened.getD (List.replicate ct.length 0)).length = ct.length := by
  cases is256
  · dsimp only [AesGcm.aes128GcmOpen]
    by_cases h : (tag == AesGcm.gcmTagWithRks (AesBitsliced.expandKey128
        (AesBitsliced.AesBlock.ofBytes key)) iv aad ct) = true
    · rw [ite_eq_left h]; exact AesGcm.gctrWithRks_length _ _ _ _
    · rw [ite_eq_right h]; exact List.length_replicate
  · dsimp only [AesGcm.aes256GcmOpen]
    by_cases h : (tag == AesGcm.gcmTagWithRks (AesBitsliced.expandKey256
        ⟨AesBitsliced.AesBlock.ofBytes (key.take 16),
         AesBitsliced.AesBlock.ofBytes (key.drop 16)⟩) iv aad ct) = true
    · rw [ite_eq_left h]; exact AesGcm.gctrWithRks_length _ _ _ _
    · rw [ite_eq_right h]; exact List.length_replicate

/-! ## 3. Full `tls13RecordAesMod` (`AES-128-GCM`) WP & `ModuleOk` (`<= std3`) -/

/-- Functional contract for `tls13_record_seal_aes128`. -/
@[expose] public def tls13RecordSealAes128Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, key_iv, seq_num, content, content_len, ctype_and_pad, ()) m Q _ =>
    if tls13SealValid content_len ctype_and_pad then
      let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
      let pad : Nat := ctype_and_pad.toNat / 256
      let innerLen : Nat := content_len.toNat + 1 + pad; let encLen : Nat := innerLen + 16
      ∃ (keyIvBs contentBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 28 ∧ content_len.toNat = contentBs.length ∧
        (region out_ws (5 + encLen + innerLen + tls13RecordAesSealWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
        let recBs := tls13RecordSeal .aes128GcmSha256 keys
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad
        ∀ m', (Eq (recBs.At out_ws) ⋆
          Eq ((List.replicate (innerLen + tls13RecordAesSealWorkBytes) 0).At
            (out_ws + BitVec.ofNat 64 (5 + encLen))) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem tls13RecordSealAes128_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hSeal : ∀ xs m Q X, AesGcm.aes128GcmSealSpec xs m Q X →
      Γ "aes128_gcm_seal" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, tls13RecordSealAes128Spec xs m Q X →
      Func.wp Γ tls13RecordSealAes128Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (content : BitVec 64), (content_len : BitVec 64), (ctype_and_pad : BitVec 64), ⟨⟩⟩
    m Q X hspec
  dsimp only [Func.wp, tls13RecordSealAes128Fn, tls13RecordSealBody, callRecordMemzeroK,
    callRecordAeadSealK, tls13RecordSealAes128Spec] at hspec ⊢
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hctNat : (ctype_and_pad &&& (255 : BitVec 64)).toNat = ctype_and_pad.toNat % 256 :=
    bv_toNat_and_two_pow_sub_one (k := 8) ctype_and_pad
  have hpadNat : (ctype_and_pad >>> (8 : Nat)).toNat = ctype_and_pad.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hv : tls13SealValid content_len ctype_and_pad
  · rw [ite_eq_left hv] at hspec
    rcases hv with ⟨hct, hcl, hpd, henc⟩
    rcases hspec with ⟨keyIvBs, contentBs, R, hkivL, hclen, hm, hQ⟩
    let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
    let pad := ctype_and_pad.toNat / 256
    let innerLen := content_len.toNat + 1 + pad; let encLen := innerLen + 16
    have hctNe : (ctype_and_pad &&& 255) ≠ 0 := fun hz => hct (by rw [← hctNat, hz]; rfl)
    have hpd' : (ctype_and_pad >>> (8 : Nat)).toNat ≤ 65535 := hpadNat.symm ▸ hpd
    have hinnerBv : content_len + 1 + (ctype_and_pad >>> (8 : Nat)) = BitVec.ofNat 64 innerLen := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, hpadNat, innerLen, pad,
        Nat.mod_eq_of_lt (by omega : content_len.toNat + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : content_len.toNat + 1 + pad < 2 ^ 64)]
    have hencEq : BitVec.ofNat 64 innerLen + 16 = BitVec.ofNat 64 encLen :=
      HmacHkdf.add_u64_nat innerLen 16 (by dsimp [encLen, innerLen]; omega) rfl
    have henc' : (content_len + 1 + (ctype_and_pad >>> (8 : Nat)) + 16).toNat ≤ 65535 := by
      rw [hinnerBv, hencEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact henc
    obtain ⟨out5, aux, inner_pt, w944, hout5, hauxDef, hiptDef, hw944⟩ :
        ∃ a b c d, a = out_ws + 5#64 ∧ b = a + BitVec.ofNat 64 encLen + 928#64 ∧
          c = b + 28#64 ∧ d = innerLen + 944 := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
    have hclBv : content_len = BitVec.ofNat 64 contentBs.length :=
      BitVec.eq_of_toNat_eq (by rw [hclen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 16) hkivL (by decide)
    rw [show region out_ws (5 + encLen + innerLen + tls13RecordAesSealWorkBytes) =
        (region out_ws 5 ⋆ region out5 w944 ⋆ region aux 16 ⋆ region (aux + 16#64) 12 ⋆
          region inner_pt contentBs.length ⋆ region (inner_pt + content_len) 1 ⋆
          region (inner_pt + content_len + 1#64) pad) by
      rw [show 5 + encLen + innerLen + tls13RecordAesSealWorkBytes =
          5 + (w944 + (16 + (12 + (contentBs.length + (1 + pad))))) by
            rw [hw944]; dsimp [encLen, innerLen, tls13RecordAesSealWorkBytes]; omega,
        region_split (by omega), region_split (by omega), region_split (by omega),
        region_split (by omega), region_split (by omega), region_split (by omega),
        show out_ws + 5#64 + BitVec.ofNat 64 w944 = aux by
          rw [hauxDef, hout5, hw944]; dsimp only [encLen]
          rw [show innerLen + 944 = innerLen + 16 + 928 by omega, ← bv_add_ofNat,
            ← BitVec.add_assoc],
        HmacHkdf.bv_add_ofNat_add aux 16 12, show (16 + 12 : Nat) = 28 from rfl,
        ← hiptDef, ← hout5, ← hclBv]; simp only [sep_assoc], hKeySplit] at hm
    let aad := tls13RecordAad encLen
    sym =>
      fsteps_nogrp
      ftactic =>
        rw [hinnerBv, hencEq]
        refine stepAad_wp hAad (n := encLen)
          (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          (by fperm hm) fun m1 hm1 => ?_
      fsteps_nogrp
      ftactic =>
        rw [show out_ws + (5 : BitVec 64) = out5 from hout5.symm,
          show out5 + BitVec.ofNat 64 encLen + 928#64 = aux from hauxDef.symm]
        refine copyAeadKeyK_false_wp (keyBs := keyIvBs.take 16)
          (List.length_take_of_le (by omega)) (by fperm hm1) fun m2 hm2 => ?_
      fsteps_nogrp
      ftactic =>
        let nonce := tls13RecordNonce (keyIvBs.drop 16) (UInt64.ofBitVec seq_num)
        have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
        refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 16) (by simp [hkivL])
          (by fperm hm2) fun m3 hm3 => ?_
      fsteps_nogrp
      tactic =>
        let nonce := tls13RecordNonce (keyIvBs.drop 16) (UInt64.ofBitVec seq_num)
        have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
        rename_i m3 hm3
        rw [← hiptDef]
        refine copyBytesInlineK_wp (sbs := contentBs) (by omega) (by omega)
          (by rw [hclen]; fperm hm3) fun m4 hm4 => ?_
        rw [hclen, List.take_of_length_le (Nat.le_refl _)] at hm4
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m5 hm5
            rw [int_toBytes1_bv8,
              show UInt8.ofBitVec ((ctype_and_pad &&& 255#64).setWidth 8) = ctype8 by
                apply UInt8.toBitVec_inj.mp
                change (ctype_and_pad &&& (255 : BitVec 64)).setWidth 8 = ctype8.toBitVec
                rw [bv64_setWidth8_eq, hctNat, Nat.mod_mod]] at hm5
            obtain ⟨oldPad, holdPadL, hm5P⟩ := region_sep_elim (by fperm hm5 :
              (region (inner_pt + content_len + 1#64) pad ⋆ _) m5)
            refine stepGcmMemzero_wp hZero (n := pad) (by omega) holdPadL
              (BitVec.eq_of_toNat_eq (by
                dsimp only [Arg.val]
                rw [hpadNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
              hm5P fun m6 hm6 => ?_
          fsteps_nogrp
          tactic =>
            rename_i m6 hm6
            let knBs := keyIvBs.take 16 ++ nonce
            let inner := tls13PackInnerPlaintext contentBs ctype8 pad
            have hk16L : (keyIvBs.take 16).length = 16 := List.length_take_of_le (by omega)
            have hknL : knBs.length = 28 := by simp [knBs, hk16L, hnonceL]
            have hinnerL : inner.length = innerLen := by
              rw [tls13PackInnerPlaintext_length]; dsimp [innerLen]; omega
            have hEqKn : (Eq ((keyIvBs.take 16).At aux) ⋆ Eq (nonce.At (aux + 16#64))) =
                Eq (knBs.At aux) := eq_append_off hk16L (by rw [hk16L, hnonceL]; decide)
            have hEqInner : (Eq (contentBs.At inner_pt) ⋆
                Eq ([ctype8].At (inner_pt + content_len)) ⋆
                Eq ((List.replicate pad 0).At (inner_pt + content_len + 1#64))) =
                Eq (inner.At inner_pt) := by
              dsimp only [inner, tls13PackInnerPlaintext]
              rw [hclBv, eq_append_At inner_pt (contentBs ++ [ctype8]) (List.replicate pad 0)
                (by simp; omega), eq_append_At inner_pt contentBs [ctype8] (by simp; omega),
                List.length_append, List.length_singleton, ← HmacHkdf.bv_add_ofNat_add]
            have hm6S : (region out5 w944 ⋆ (Eq (knBs.At aux) ⋆ Eq (inner.At inner_pt) ⋆
                Eq (aad.At out_ws) ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R))
                m6 := by
              rw [← hEqKn, ← hEqInner, hKeySplit]; fperm [bytes] hm6
            obtain ⟨ws0, hws0L, hm6W⟩ := region_sep_elim hm6S
            let ctTag := AesGcm.aes128GcmSealBytes (keyIvBs.take 16) nonce aad inner
            have hknTk : knBs.take 16 = keyIvBs.take 16 := by simp [knBs, hk16L]
            have hknDp : knBs.drop 16 = nonce := by simp [knBs, hk16L]
            let Rs := Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R
            refine HmacHkdf.stepCall (fun (ok, ()) m7 => ok = 1#64 ∧
                (Eq ((ctTag ++ List.replicate AesGcm.aes128GcmWorkBytes 0).At out5) ⋆
                  Eq (knBs.At aux) ⋆ Eq (aad.At out_ws) ⋆ Eq (inner.At inner_pt) ⋆ Rs) m7)
              (hSeal _ m6 _ X (Or.inr ⟨ws0, knBs, aad, inner, Rs,
                by rw [hws0L, hw944, hinnerL]
                   simp only [Bool.false_eq_true, ↓reduceIte, AesGcm.aes128GcmWorkBytes],
                hknL, by rw [tls13RecordAad_length]; decide,
                by rw [hinnerL]; dsimp [AesGcm.gcmMaxPtBytes, innerLen]; omega,
                by dsimp only [Arg.val]; rw [tls13RecordAad_length]; rfl,
                by dsimp only [Arg.val]; rw [hinnerL],
                by dsimp only [Arg.val]; fperm [Rs] hm6W,
                fun _ h => ⟨rfl, by rwa [hknTk, hknDp] at h⟩⟩))
              fun ⟨ok, ⟨⟩⟩ m7 ⟨hok1, hm7⟩ => ?_
            subst hok1
            sym =>
              fsteps_nogrp
              tactic =>
                refine stepGcmMemzero_wp hZero (bs := knBs ++ inner) (n := 28 + innerLen)
                  (by rw [List.length_append, hknL, hinnerL]; omega)
                  (by rw [List.length_append, hknL, hinnerL])
                  (by dsimp only [Arg.val]; rw [Nat.add_comm]
                      exact HmacHkdf.add_u64_nat innerLen 28#64 (by omega) rfl)
                  (by rw [← eq_append_off hknL (by rw [hknL, hinnerL]; omega), ← hiptDef]
                      fperm [Rs] hm7)
                  fun m8 hm8 => ?_
                have hctTagL : ctTag.length = encLen := by
                  have h := AesGcm.aes128GcmSeal_lengths (keyIvBs.take 16) nonce aad inner
                  dsimp only [ctTag, AesGcm.aes128GcmSealBytes]
                  rw [List.length_append, h.1, h.2, hinnerL]
                rw [eq_append_At out5 ctTag (List.replicate AesGcm.aes128GcmWorkBytes 0)
                  (by rw [hctTagL, List.length_replicate]
                      dsimp only [AesGcm.aes128GcmWorkBytes]; omega),
                  hctTagL] at hm8
                rw [wp_ret]; refine hQ m8 ?_
                rw [show tls13RecordSeal .aes128GcmSha256 ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
                      (UInt64.ofBitVec seq_num) contentBs ctype8 pad = aad ++ ctTag by
                    dsimp only [tls13RecordSeal, tls13AeadSeal, aad, ctTag,
                      AesGcm.aes128GcmSealBytes, encLen, inner, nonce]; rw [hinnerL],
                  ← eq_append_off (tls13RecordAad_length encLen)
                    (by rw [tls13RecordAad_length, hctTagL]; omega), ← hout5,
                  show Eq ((List.replicate (innerLen + tls13RecordAesSealWorkBytes) 0).At
                      (out_ws + BitVec.ofNat 64 (5 + encLen))) =
                      (Eq ((List.replicate AesGcm.aes128GcmWorkBytes 0).At
                          (out5 + BitVec.ofNat 64 encLen)) ⋆
                        Eq ((List.replicate (28 + innerLen) 0).At aux)) by
                    rw [show innerLen + tls13RecordAesSealWorkBytes =
                        AesGcm.aes128GcmWorkBytes + (28 + innerLen) by
                          dsimp only [tls13RecordAesSealWorkBytes, AesGcm.aes128GcmWorkBytes]
                          omega,
                      HmacHkdf.rep_add_u8 AesGcm.aes128GcmWorkBytes (28 + innerLen) 0,
                      eq_append_At (out_ws + BitVec.ofNat 64 (5 + encLen)) _ _
                        (by rw [List.length_replicate, List.length_replicate]
                            dsimp only [AesGcm.aes128GcmWorkBytes]; omega),
                      List.length_replicate, hauxDef,
                      show out_ws + BitVec.ofNat 64 (5 + encLen) = out5 + BitVec.ofNat 64 encLen by
                        rw [hout5, HmacHkdf.bv_add_ofNat_add]]; rfl]
                fperm [aad] hm8
  · rw [ite_eq_right hv] at hspec
    sym =>
      fsteps_nogrp
      tactic =>
        rename_i h1 h2 h3
        change content_len.toNat ≤ 65535 at h2
        change (ctype_and_pad >>> (8 : Nat)).toNat ≤ 65535 at h3
        change (content_len.toNat + 1 + (ctype_and_pad >>> (8 : Nat)).toNat + 16) % 2 ^ 64 ≤
          65535 at hc
        rw [hpadNat] at h3 hc; rw [Nat.mod_eq_of_lt (by omega)] at hc
        exact False.elim (hv
          ⟨fun hz => h1 (BitVec.eq_of_toNat_eq (by rw [hctNat, hz]; rfl)), h2, h3, hc⟩)

/-- Functional contract for `tls13_record_open_aes128`. -/
@[expose] public def tls13RecordOpenAes128Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, key_iv, seq_num, rec, rec_len, ()) m Q _ =>
    if 21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541 then
      let innerLen := rec_len.toNat - 21
      ∃ (keyIvBs recBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 28 ∧ rec_len.toNat = recBs.length ∧
        (region out_ws (16 + innerLen + tls13RecordAesOpenWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
        match tls13RecordOpen .aes128GcmSha256 keys (UInt64.ofBitVec seq_num) recBs with
        | some (content, ct) =>
          ∀ m',
            let outBs := tls13UnpadMetaBytes content.length ct ++
              tls13PackInnerPlaintext content ct (innerLen - 1 - content.length)
            (Eq (outBs.At out_ws) ⋆
              Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (1#64, ()) m'
        | none =>
          if recBs.take 5 = tls13RecordAad (recBs.length - 5) then
            ∀ m', (Eq ((List.replicate (16 + innerLen) 0).At out_ws) ⋆
              Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (0#64, ()) m'
          else
            ∀ m', (region out_ws (16 + innerLen + tls13RecordAesOpenWorkBytes) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (0#64, ()) m'
    else Q (0#64, ()) m

private theorem tls13RecordOpenAes128_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hUnpad : ∀ xs m Q X, tls13UnpadInnerCtSpec xs m Q X →
      Γ "tls13_unpad_inner_ct" [i64, i64, i64] [i64] xs m Q X)
    (hOpen : ∀ xs m Q X, AesGcm.aes128GcmOpenSpec xs m Q X →
      Γ "aes128_gcm_open" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hMask : ∀ xs m Q X, AesGcm.gcmCtMaskBytesSpec xs m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] xs m Q X) :
    ∀ xs m Q X, tls13RecordOpenAes128Spec xs m Q X →
      Func.wp Γ tls13RecordOpenAes128Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (rec : BitVec 64), (rec_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13RecordOpenAes128Fn, tls13RecordOpenBody, callRecordAeadOpenK,
    callRecordCtMaskK, callRecordMemzeroK, tls13RecordOpenAes128Spec] at hspec ⊢
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hv : 21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541
  · rw [ite_eq_left hv] at hspec
    rcases hv with ⟨hmin, hmax⟩
    rcases hspec with ⟨keyIvBs, recBs, R, hkivL, hrecL, hm, hQ⟩
    let encLen := rec_len.toNat - 5; let innerLen := rec_len.toNat - 21
    have hencBv : rec_len - 5 = BitVec.ofNat 64 encLen := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ rec_len.toNat; omega)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    have hinnerBv : BitVec.ofNat 64 encLen - (16 : BitVec 64) = BitVec.ofNat 64 innerLen := by
      rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        HmacHkdf.bv64_sub_nat encLen 16 (by omega) (by omega),
        show encLen - 16 = innerLen by omega]
    obtain ⟨out_pt, aux, w944, hoptDef, hauxDef, hw944⟩ :
        ∃ a b c, a = out_ws + 16#64 ∧ b = a + BitVec.ofNat 64 innerLen + 944#64 ∧
          c = innerLen + 944 := ⟨_, _, _, rfl, rfl, rfl⟩
    have hspOut : region out_ws (16 + innerLen + tls13RecordAesOpenWorkBytes) =
        (region out_ws 16 ⋆ region out_pt w944 ⋆ region aux 5 ⋆
          region (aux + 5#64) 3 ⋆ region (aux + 8#64) 16 ⋆ region (aux + 24#64) 12) := by
      rw [show 16 + innerLen + tls13RecordAesOpenWorkBytes = 16 + (w944 + (5 + (3 + (16 + 12))))
            by rw [hw944]; dsimp [tls13RecordAesOpenWorkBytes]; omega,
        region_split (by omega), region_split (by omega), region_split (by omega),
        region_split (by omega), region_split (by omega),
        show out_ws + 16#64 + BitVec.ofNat 64 w944 = aux by
          rw [hauxDef, hoptDef, hw944, ← bv_add_ofNat, ← BitVec.add_assoc], ← hoptDef]
      simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]
    have hmS := hm; rw [hspOut] at hmS; let aad := tls13RecordAad encLen
    have haadL : aad.length = 5 := tls13RecordAad_length encLen
    have hRec5 : (recBs.take 5).length = 5 := List.length_take_of_le (by omega)
    have hRecSplit : Eq (recBs.At rec) =
        (Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64))) := by
      conv => lhs; rw [← List.take_append_drop 5 recBs]
      rw [eq_append_At rec _ _ (by rw [hRec5, List.length_drop]; omega), hRec5]
    have hopenBnd : ¬ (recBs.length < 5 + 16 ∨ 5 + 65536 ≤ recBs.length) := by omega
    have hencRec : recBs.length - 5 = encLen := by omega
    sym =>
      fsteps_nogrp
      tactic =>
        rw [hencBv, hinnerBv, show out_ws + (16 : BitVec 64) = out_pt from hoptDef.symm,
          show out_pt + BitVec.ofNat 64 innerLen + 944#64 = aux from hauxDef.symm]
        refine stepAad_wp hAad (n := encLen)
          (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          (by fperm hmS) fun m1 hm1 => ?_
        rw [hRecSplit] at hm1; refine wp_check_record_hdr5 hRec5 haadL (by fperm hm1) ?_
        dsimp only; rw [wp_let]; dsimp only [Op.wp, OpCode.wp_copy, vals, Arg.val]
        by_cases hhdr : recBs.take 5 = aad
        · refine ⟨fun _ => ?_, fun h => Bool.noConfusion ((decide_eq_true hhdr).symm.trans h)⟩
          have hk16L : (keyIvBs.take 16).length = 16 := List.length_take_of_le (by omega)
          have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 16) hkivL (by decide)
          rw [hKeySplit] at hm1
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
          rw [show aux + (8 : BitVec 64) = aux + 8#64 from rfl]
          refine copyAeadKeyK_false_wp (keyBs := keyIvBs.take 16) hk16L
            (by fperm [bytes] hm1) fun m2 hm2 => ?_
          let nonce := tls13RecordNonce (keyIvBs.drop 16) (UInt64.ofBitVec seq_num)
          have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
          iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
          rw [show aux + 8#64 + 16#64 = aux + 24#64 by rw [BitVec.add_assoc]; rfl]
          refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 16) (by simp [hkivL])
            (by fperm [bytes] hm2) fun m3 hm3 => ?_
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
          let knBs := keyIvBs.take 16 ++ nonce
          have hknL : knBs.length = 28 := by simp [knBs, hk16L, hnonceL]
          have hEqKn : (Eq ((keyIvBs.take 16).At (aux + 8#64)) ⋆ Eq (nonce.At (aux + 24#64))) =
              Eq (knBs.At (aux + 8#64)) := by
            rw [show aux + 24#64 = aux + 8#64 + 16#64 by rw [BitVec.add_assoc]; rfl]
            exact eq_append_off hk16L (by rw [hk16L, hnonceL]; decide)
          let Ro := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region (aux + 5#64) 3 ⋆
            Eq (keyIvBs.At key_iv) ⋆ R
          have hm3S : (region out_pt w944 ⋆ (Eq (knBs.At (aux + 8#64)) ⋆
              Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ Ro)) m3 := by
            dsimp only [Ro]; rw [← hEqKn, hKeySplit]; fperm [bytes] hm3
          obtain ⟨ws0, hws0L, hm3W⟩ := region_sep_elim hm3S; rw [hw944] at hws0L
          let ctTag := recBs.drop 5
          have hctTagL : ctTag.length = innerLen + 16 := by simp [ctTag, innerLen]; omega
          have hknTk : knBs.take 16 = keyIvBs.take 16 := by simp [knBs, hk16L]
          have hknDp : knBs.drop 16 = nonce := by simp [knBs, hk16L]
          let opened := AesGcm.aes128GcmOpen (keyIvBs.take 16) nonce aad
            (ctTag.take innerLen) (ctTag.drop innerLen)
          let ptOut := opened.getD (List.replicate innerLen 0)
          have hptOutL : ptOut.length = innerLen := by
            have h := gcmOpen_out_length false (keyIvBs.take 16) nonce aad
              (ctTag.take innerLen) (ctTag.drop innerLen)
            have htk : (ctTag.take innerLen).length = innerLen :=
              List.length_take_of_le (by omega)
            simpa [ptOut, opened, htk] using h
          refine HmacHkdf.stepCall (fun (rcA, ()) m4 =>
              rcA = (if opened.isSome then 1#64 else 0#64) ∧
              (Eq ((ptOut ++ List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At out_pt) ⋆
                Eq (knBs.At (aux + 8#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆
                Eq (ctTag.At (rec + 5#64)) ⋆ Ro) m4)
            (hOpen _ m3 _ X (Or.inr ⟨ws0, knBs, recBs.take 5, ctTag, innerLen, Ro,
              hctTagL, hws0L, hknL, by rw [hRec5]; decide,
              by dsimp [AesGcm.gcmMaxPtBytes, innerLen]; omega,
              by dsimp only [Arg.val]; rw [hRec5]; rfl,
              by dsimp only [Arg.val]; rw [show innerLen + 16 = encLen by omega],
              by dsimp only [Arg.val]; fperm hm3W, fun _ h => by
                dsimp only [Arg.val] at h ⊢; rw [hknTk, hknDp, hhdr] at h ⊢; exact ⟨rfl, h⟩⟩))
            fun ⟨rcA, ⟨⟩⟩ m4 ⟨hrcA, hm4⟩ => ?_
          subst hrcA
          rw [eq_append_At out_pt ptOut (List.replicate AesGcm.aes128GcmOpenWorkBytes 0)
            (by rw [hptOutL, List.length_replicate]
                dsimp only [AesGcm.aes128GcmOpenWorkBytes]; omega), hptOutL] at hm4
          let uSt := tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)
          let Ru := Eq ((List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At
              (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
            Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆
            Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ Eq (keyIvBs.At key_iv) ⋆ R
          refine HmacHkdf.stepCall (fun (rcU, ()) m5 => rcU = (if uSt.1 then 1#64 else 0#64) ∧
              (Eq (ptOut.At out_pt) ⋆
                Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆ Ru) m5)
            (hUnpad _ m4 _ X ⟨ptOut, Ru, by
                dsimp only [Arg.val]
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hptOutL],
              by dsimp only [Arg.val]; fperm [Ro, Ru] hm4, fun _ h => ⟨rfl, h⟩⟩)
            fun ⟨rcU, ⟨⟩⟩ m5 ⟨hrcU, hm5⟩ => ?_
          subst hrcU
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, vals, Arg.val, lift2]
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
          rw [show ((if opened.isSome then (1#64 : BitVec 64) else 0#64) &&&
              (if uSt.1 then 1#64 else 0#64)) = if opened.isSome && uSt.1 then 1#64 else 0#64 by
                cases opened.isSome <;> cases uSt.1 <;> decide,
            show decide ((if opened.isSome && uSt.1 then (1#64 : BitVec 64) else 0#64) = 1) =
              (opened.isSome && uSt.1) by
                cases opened.isSome && uSt.1 <;> decide]
          let outComb := tls13UnpadMetaBytes uSt.2.1 uSt.2.2 ++ ptOut
          let maskedOut :=
            if opened.isSome && uSt.1 then outComb else List.replicate (16 + innerLen) 0
          have houtCombL : outComb.length = 16 + innerLen := by
            simp [outComb, tls13UnpadMetaBytes_length, hptOutL]
          have hOutMerge : (Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆
              Eq (ptOut.At out_pt)) = Eq (outComb.At out_ws) := by
            rw [hoptDef]; exact eq_append_off (tls13UnpadMetaBytes_length _ _)
              (by rw [tls13UnpadMetaBytes_length, hptOutL]; omega)
          let Rm := Eq ((List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At
              (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
            Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
          refine HmacHkdf.stepCall (fun () m6 => (Eq (maskedOut.At out_ws) ⋆ Rm) m6)
            (hMask _ m5 _ X ⟨outComb, Rm, by omega, by
                rw [houtCombL, BitVec.add_comm, Nat.add_comm 16 innerLen]
                exact HmacHkdf.add_u64_nat innerLen (c := 16) 16 (by omega),
              by dsimp only [Rm, Arg.val]; rw [← hOutMerge, hRecSplit]
                 fperm [Ru, ctTag] hm5,
              fun _ h => by dsimp only [maskedOut]; rwa [houtCombL] at h⟩) fun () m6 hm6 => ?_
          obtain ⟨pad3, hpad3L, hm6P⟩ := region_sep_elim (by
            fperm [Rm] hm6 : (region (aux + 5#64) 3 ⋆ _) m6)
          let aux36 := aad ++ pad3 ++ knBs
          refine stepGcmMemzero_wp hZero (bs := aux36) (n := 36)
            (by simp [aux36, haadL, hpad3L, hknL]) (by simp [aux36, haadL, hpad3L, hknL]) rfl
            (by rw [show Eq (aux36.At aux) =
                  (Eq (aad.At aux) ⋆ Eq (pad3.At (aux + 5#64)) ⋆ Eq (knBs.At (aux + 8#64))) by
                  dsimp only [aux36]
                  rw [eq_append_At aux (aad ++ pad3) knBs (by simp [haadL, hpad3L, hknL]),
                    eq_append_At aux aad pad3 (by simp [haadL, hpad3L]), haadL, List.length_append,
                    haadL, hpad3L]]; fperm hm6P) fun m7 hm7 => ?_
          have hm7' : (Eq (maskedOut.At out_ws) ⋆
              (Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R)) m7 := by
            rw [show Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
                  (out_ws + BitVec.ofNat 64 (16 + innerLen))) =
                (Eq ((List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At
                    (out_pt + BitVec.ofNat 64 innerLen)) ⋆
                  Eq ((List.replicate 36 0).At aux)) by
              rw [show tls13RecordAesOpenWorkBytes = AesGcm.aes128GcmOpenWorkBytes + 36 from rfl,
                HmacHkdf.rep_add_u8 AesGcm.aes128GcmOpenWorkBytes 36 0,
                eq_append_At (out_ws + BitVec.ofNat 64 (16 + innerLen)) _ _
                  (by rw [List.length_replicate, List.length_replicate]; decide),
                List.length_replicate, hauxDef,
                show out_ws + BitVec.ofNat 64 (16 + innerLen) = out_pt + BitVec.ofNat 64 innerLen by
                  rw [hoptDef, HmacHkdf.bv_add_ofNat_add]]; rfl]; fperm hm7
          rw [wp_ret]
          exact recordOpen_finish
            (c := .aes128GcmSha256) (keys := ⟨keyIvBs.take 16, keyIvBs.drop 16⟩)
            (seq_num := seq_num) (recBs := recBs)
            (opened := opened) (okAead := opened.isSome) (ptOut := ptOut)
            (fun content ct m' hro hm' => by
              rw [hro] at hQ; exact hQ m' (by simpa only [sep_assoc] using hm'))
            (fun m' hro hm' => by
              rw [hro] at hQ; dsimp only at hQ; rw [hencRec, ite_eq_left hhdr] at hQ
              exact hQ m' (by simpa only [sep_assoc] using hm'))
            (by dsimp only [tls13RecordOpen, tls13AeadOpen]
                rw [ite_eq_right hopenBnd, hencRec, hhdr, beq_self_eq_true, ite_eq_left rfl,
                  ite_eq_right (by change ¬ ctTag.length < 16; omega),
                  show (recBs.drop 5).length - 16 = innerLen by
                    change ctTag.length - 16 = innerLen; omega]
                change (match opened with
                  | some inner => tls13UnpadInnerPlaintext inner | none => none) = _
                cases opened <;> rfl)
            (by dsimp only [ptOut]; cases opened <;> simp)
            (by cases opened <;> simp)
            hptOutL hm7'
        · refine ⟨fun h => Bool.noConfusion ((decide_eq_false hhdr).symm.trans h), fun _ => ?_⟩
          let Ra := region out_ws 16 ⋆ region out_pt w944 ⋆ region (aux + 5#64) 3 ⋆
            region (aux + 8#64) 16 ⋆ region (aux + 24#64) 12 ⋆
            Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
          refine stepGcmMemzero_wp hZero (bs := aad) (n := 5) (R := Ra)
            (by rw [haadL]; decide) haadL rfl
            (by rw [← hRecSplit] at hm1; fperm [bytes, aad, Ra] hm1) fun m2 hm2 => ?_
          rw [wp_ret]
          rw [show tls13RecordOpen .aes128GcmSha256 ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
                (UInt64.ofBitVec seq_num) recBs = none by
            dsimp only [tls13RecordOpen]; rw [ite_eq_right hopenBnd, hencRec]
            simp only [aad, show (recBs.take 5 == aad) = false from
              Bool.eq_false_iff.mpr fun h => hhdr (eq_of_beq h),
              Bool.false_eq_true, ↓reduceIte]] at hQ
          dsimp only at hQ; rw [hencRec, ite_eq_right hhdr] at hQ
          refine hQ m2 ?_; rw [hspOut]; sep_frame [bytes, Ra] hm2 using [rep0_to_reg]
  · rw [ite_eq_right hv] at hspec
    sym => fsteps

/-- Parametric functional contract environment for 25-function TLS 1.3 AES-GCM record modules. -/
@[expose] public def tls13RecordAesEnvOf (sealNm : Sym)
    (sealSpec : Spec [i64, i64, i64, i64, i64, i64] [i64]) (openNm : Sym)
    (openSpec : Spec [i64, i64, i64, i64, i64] [i64]) : Env := fun f as rs =>
  let fb := AesGcm.aesGcmEnv f
  if f == "tls13_make_nonce" then
    match as, rs with | [.bits 64, .bits 64, .bits 64], [] => tls13MakeNonceSpec | a, r => fb a r
  else if f == "tls13_build_record_aad" then
    match as, rs with | [.bits 64, .bits 64], [] => tls13BuildRecordAadSpec | a, r => fb a r
  else if f == "tls13_unpad_inner_ct" then match as, rs with
    | [.bits 64, .bits 64, .bits 64], [.bits 64] => tls13UnpadInnerCtSpec | a, r => fb a r
  else if f == sealNm then match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sealSpec
    | a, r => fb a r
  else if f == openNm then match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => openSpec | a, r => fb a r
  else fb as rs

/-- Complete functional contract environment for `tls13RecordAesMod` (`25` functions). -/
@[expose] public def tls13RecordAesEnv : Env :=
  tls13RecordAesEnvOf "tls13_record_seal_aes128" tls13RecordSealAes128Spec
    "tls13_record_open_aes128" tls13RecordOpenAes128Spec

private theorem aesGcmEnv_refines_recordAesOf {sealNm openNm : Sym}
    {sealSpec : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    {openSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    (hs : ∀ a r x m P E, ¬ AesGcm.aesGcmEnv sealNm a r x m P E)
    (ho : ∀ a r x m P E, ¬ AesGcm.aesGcmEnv openNm a r x m P E) :
    ∀ g as bs xs m P E, AesGcm.aesGcmEnv g as bs xs m P E →
      tls13RecordAesEnvOf sealNm sealSpec openNm openSpec g as bs xs m P E := by
  intro g as bs xs m P E h; dsimp only [tls13RecordAesEnvOf]
  cases h1 : (g == "tls13_make_nonce"); case true => rw [eq_of_beq h1] at h; exact h.elim
  cases h2 : (g == "tls13_build_record_aad"); case true => rw [eq_of_beq h2] at h; exact h.elim
  cases h3 : (g == "tls13_unpad_inner_ct"); case true => rw [eq_of_beq h3] at h; exact h.elim
  cases h4 : (g == sealNm); case true => rw [eq_of_beq h4] at h; exact (hs _ _ _ _ _ _ h).elim
  cases h5 : (g == openNm); case true => rw [eq_of_beq h5] at h; exact (ho _ _ _ _ _ _ h).elim
  exact h

/-- Closed `ModuleOk` certificate for all 25 functions in `tls13RecordAesMod` (`<= std3`). -/
public theorem tls13RecordAesMod_ok : ModuleOk tls13RecordAesEnv tls13RecordAesMod := by
  have href := aesGcmEnv_refines_recordAesOf (sealNm := "tls13_record_seal_aes128")
    (openNm := "tls13_record_open_aes128") (sealSpec := tls13RecordSealAes128Spec)
    (openSpec := tls13RecordOpenAes128Spec) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
  let lift {f : Sym} {as rs : List Ty} {S : Spec as rs} (hEq : AesGcm.aesGcmEnv f as rs = S) :
      ∀ xs m Q X, S xs m Q X → tls13RecordAesEnv f as rs xs m Q X :=
    fun xs m Q X h => href f as rs xs m Q X (hEq.symm ▸ h)
  refine Module.moduleOk_of_checkAcyclic tls13RecordAesMod_acyclic (fun fn h => by
      rcases List.mem_append.mp h with hA | hT
      · exact moduleOk_fn_wf AesGcm.aesGcmMod_ok hA
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;> first
          | exact tls13MakeNonce_wf | exact tls13BuildRecordAad_wf | exact tls13UnpadInnerCt_wf
          | exact tls13RecordSealAes128_wf | exact tls13RecordOpenAes128_wf)
    fun fn h xs m Q X hc => by
      rcases List.mem_append.mp h with hA | hT
      · refine moduleOk_fn_wp AesGcm.aesGcmMod_ok href hA (fun _ _ _ _ hsp => ?_) xs m Q X hc
        simp only [AesGcm.aesGcmFns, List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · exact tls13MakeNonce_wp tls13RecordAesEnv xs m Q X hc
        · exact tls13BuildRecordAad_wp tls13RecordAesEnv xs m Q X hc
        · exact tls13UnpadInnerCt_wp tls13RecordAesEnv xs m Q X hc
        · exact tls13RecordSealAes128_wp _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (lift rfl) (lift rfl) xs m Q X hc
        · exact tls13RecordOpenAes128_wp _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (lift rfl)
            (fun _ _ _ _ h => h) (lift rfl) (lift rfl) xs m Q X hc

/-! ## 4. Full `tls13RecordAes256Mod` (`AES-256-GCM`) WP & `ModuleOk` (`<= std3`) -/

/-- Functional contract for `tls13_record_seal_aes256`. -/
@[expose] public def tls13RecordSealAes256Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, key_iv, seq_num, content, content_len, ctype_and_pad, ()) m Q _ =>
    if tls13SealValid content_len ctype_and_pad then
      let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
      let pad : Nat := ctype_and_pad.toNat / 256
      let innerLen : Nat := content_len.toNat + 1 + pad; let encLen : Nat := innerLen + 16
      ∃ (keyIvBs contentBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ content_len.toNat = contentBs.length ∧
        (region out_ws (5 + encLen + innerLen + tls13RecordAes256SealWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
        let recBs := tls13RecordSeal .aes256GcmSha384 keys
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad
        ∀ m', (Eq (recBs.At out_ws) ⋆
          Eq ((List.replicate (innerLen + tls13RecordAes256SealWorkBytes) 0).At
            (out_ws + BitVec.ofNat 64 (5 + encLen))) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem tls13RecordSealAes256_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hSeal : ∀ xs m Q X, AesGcm.aes256GcmSealSpec xs m Q X →
      Γ "aes256_gcm_seal" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, tls13RecordSealAes256Spec xs m Q X →
      Func.wp Γ tls13RecordSealAes256Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (content : BitVec 64), (content_len : BitVec 64), (ctype_and_pad : BitVec 64), ⟨⟩⟩
    m Q X hspec
  dsimp only [Func.wp, tls13RecordSealAes256Fn, tls13RecordSealAes256Body,
    tls13RecordSealAes256Spec] at hspec ⊢
  have hctNat : (ctype_and_pad &&& (255 : BitVec 64)).toNat = ctype_and_pad.toNat % 256 :=
    bv_toNat_and_two_pow_sub_one (k := 8) ctype_and_pad
  have hpadNat : (ctype_and_pad >>> (8 : Nat)).toNat = ctype_and_pad.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hv : tls13SealValid content_len ctype_and_pad
  · rw [ite_eq_left hv] at hspec
    rcases hv with ⟨hct, hcl, hpd, henc⟩
    rcases hspec with ⟨keyIvBs, contentBs, R, hkivL, hclen, hm, hQ⟩
    let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
    let pad := ctype_and_pad.toNat / 256
    let innerLen := content_len.toNat + 1 + pad; let encLen := innerLen + 16
    have hctNe : (ctype_and_pad &&& 255) ≠ 0 := fun hz => hct (by rw [← hctNat, hz]; rfl)
    have hpd' : (ctype_and_pad >>> (8 : Nat)).toNat ≤ 65535 := hpadNat.symm ▸ hpd
    have hinnerBv : content_len + 1 + (ctype_and_pad >>> (8 : Nat)) = BitVec.ofNat 64 innerLen := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, hpadNat, innerLen, pad,
        Nat.mod_eq_of_lt (by omega : content_len.toNat + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : content_len.toNat + 1 + pad < 2 ^ 64)]
    have hencEq : BitVec.ofNat 64 innerLen + 16 = BitVec.ofNat 64 encLen :=
      HmacHkdf.add_u64_nat innerLen 16 (by dsimp [encLen, innerLen]; omega) rfl
    have henc' : (content_len + 1 + (ctype_and_pad >>> (8 : Nat)) + 16).toNat ≤ 65535 := by
      rw [hinnerBv, hencEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact henc
    obtain ⟨out5, aux, inner_pt, w1200, hout5, hauxDef, hiptDef, hw1200⟩ :
        ∃ a b c d, a = out_ws + 5#64 ∧ b = a + BitVec.ofNat 64 encLen + 1184#64 ∧
          c = b + 44#64 ∧ d = innerLen + 1200 := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
    have hclBv : content_len = BitVec.ofNat 64 contentBs.length :=
      BitVec.eq_of_toNat_eq (by rw [hclen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 32) hkivL (by decide)
    rw [show region out_ws (5 + encLen + innerLen + tls13RecordAes256SealWorkBytes) =
        (region out_ws 5 ⋆ region out5 w1200 ⋆ region aux 32 ⋆ region (aux + 32#64) 12 ⋆
          region inner_pt contentBs.length ⋆ region (inner_pt + content_len) 1 ⋆
          region (inner_pt + content_len + 1#64) pad) by
      rw [show 5 + encLen + innerLen + tls13RecordAes256SealWorkBytes =
          5 + (w1200 + (32 + (12 + (contentBs.length + (1 + pad))))) by
            rw [hw1200]; dsimp [encLen, innerLen, tls13RecordAes256SealWorkBytes,
              AesGcm.aes256GcmWorkBytes, tls13RecordSealAes256AuxBytes]; omega,
        region_split (by omega), region_split (by omega), region_split (by omega),
        region_split (by omega), region_split (by omega), region_split (by omega),
        show out_ws + 5#64 + BitVec.ofNat 64 w1200 = aux by
          rw [hauxDef, hout5, hw1200]; dsimp only [encLen]
          rw [show innerLen + 1200 = innerLen + 16 + 1184 by omega, ← bv_add_ofNat,
            ← BitVec.add_assoc],
        HmacHkdf.bv_add_ofNat_add aux 32 12, show (32 + 12 : Nat) = 44 from rfl,
        ← hiptDef, ← hout5, ← hclBv]; simp only [sep_assoc], hKeySplit] at hm
    let aad := tls13RecordAad encLen
    sym =>
      fsteps_nogrp
      ftactic =>
        rw [hinnerBv, hencEq]
        refine stepAad_wp hAad (n := encLen)
          (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          (by fperm hm) fun m1 hm1 => ?_
      fsteps_nogrp
      ftactic =>
        rw [show out_ws + (5 : BitVec 64) = out5 from hout5.symm,
          show out5 + BitVec.ofNat 64 encLen + BitVec.ofNat 64 AesGcm.aes256GcmWorkBytes = aux
            from hauxDef.symm]
        refine copyAeadKeyK_true_wp (keyBs := keyIvBs.take 32)
          (List.length_take_of_le (by omega)) (by fperm hm1) fun m2 hm2 => ?_
      fsteps_nogrp
      ftactic =>
        let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
        have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
        rw [show key_iv + (32 : BitVec 64) = key_iv + 32#64 from rfl,
          show aux + (32 : BitVec 64) = aux + 32#64 from rfl]
        refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 32) (by simp [hkivL])
          (by fperm hm2) fun m3 hm3 => ?_
      fsteps_nogrp
      tactic =>
        let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
        have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
        rename_i m3 hm3
        rw [show aux + BitVec.ofNat 64 tls13RecordSealAes256AuxBytes = inner_pt from hiptDef.symm]
        refine copyBytesInlineK_wp (sbs := contentBs) (by omega) (by omega)
          (by rw [hclen]; fperm hm3) fun m4 hm4 => ?_
        rw [hclen, List.take_of_length_le (Nat.le_refl _)] at hm4
        sym =>
          fsteps_nogrp
          tactic =>
            rename_i m5 hm5
            rw [int_toBytes1_bv8,
              show UInt8.ofBitVec ((ctype_and_pad &&& 255#64).setWidth 8) = ctype8 by
                apply UInt8.toBitVec_inj.mp
                change (ctype_and_pad &&& (255 : BitVec 64)).setWidth 8 = ctype8.toBitVec
                rw [bv64_setWidth8_eq, hctNat, Nat.mod_mod]] at hm5
            obtain ⟨oldPad, holdPadL, hm5P⟩ := region_sep_elim (by fperm hm5 :
              (region (inner_pt + content_len + 1#64) pad ⋆ _) m5)
            refine stepGcmMemzero_wp hZero (n := pad) (by omega) holdPadL
              (BitVec.eq_of_toNat_eq (by
                dsimp only [Arg.val]
                rw [hpadNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
              hm5P fun m6 hm6 => ?_
            let knBs := keyIvBs.take 32 ++ nonce
            let inner := tls13PackInnerPlaintext contentBs ctype8 pad
            have hk32L : (keyIvBs.take 32).length = 32 := List.length_take_of_le (by omega)
            have hknL : knBs.length = 44 := by simp [knBs, hk32L, hnonceL]
            have hinnerL : inner.length = innerLen := by
              rw [tls13PackInnerPlaintext_length]; dsimp [innerLen]; omega
            have hEqKn : (Eq ((keyIvBs.take 32).At aux) ⋆ Eq (nonce.At (aux + 32#64))) =
                Eq (knBs.At aux) := eq_append_off hk32L (by rw [hk32L, hnonceL]; decide)
            have hEqInner : (Eq (contentBs.At inner_pt) ⋆
                Eq ([ctype8].At (inner_pt + content_len)) ⋆
                Eq ((List.replicate pad 0).At (inner_pt + content_len + 1#64))) =
                Eq (inner.At inner_pt) := by
              dsimp only [inner, tls13PackInnerPlaintext]
              rw [hclBv, eq_append_At inner_pt (contentBs ++ [ctype8]) (List.replicate pad 0)
                (by simp; omega), eq_append_At inner_pt contentBs [ctype8] (by simp; omega),
                List.length_append, List.length_singleton, ← HmacHkdf.bv_add_ofNat_add]
            have hm6S : (region out5 w1200 ⋆ (Eq (knBs.At aux) ⋆ Eq (inner.At inner_pt) ⋆
                Eq (aad.At out_ws) ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R))
                m6 := by
              dsimp only at hm6; rw [← hEqKn, ← hEqInner, hKeySplit]; fperm [bytes] hm6
            obtain ⟨ws0, hws0L, hm6W⟩ := region_sep_elim hm6S
            let ctTag := AesGcm.aes256GcmSealBytes (keyIvBs.take 32) nonce aad inner
            have hknTk : knBs.take 32 = keyIvBs.take 32 := by simp [knBs, hk32L]
            have hknDp : knBs.drop 32 = nonce := by simp [knBs, hk32L]
            let Rs := Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R
            refine HmacHkdf.stepCall (fun (ok, ()) m7 => ok = 1#64 ∧
                (Eq ((ctTag ++ List.replicate AesGcm.aes256GcmWorkBytes 0).At out5) ⋆
                  Eq (knBs.At aux) ⋆ Eq (aad.At out_ws) ⋆ Eq (inner.At inner_pt) ⋆ Rs) m7)
              (hSeal _ m6 _ X (Or.inr ⟨ws0, knBs, aad, inner, Rs,
                by rw [hws0L, hw1200, hinnerL]
                   simp only [↓reduceIte, AesGcm.aes256GcmWorkBytes],
                hknL, by rw [tls13RecordAad_length]; decide,
                by rw [hinnerL]; dsimp [AesGcm.gcmMaxPtBytes, innerLen]; omega,
                by dsimp only [Arg.val]; rw [tls13RecordAad_length]; rfl,
                by dsimp only [Arg.val]; rw [hinnerL],
                by dsimp only [Arg.val]; fperm [Rs] hm6W,
                fun _ h => ⟨rfl, by rwa [hknTk, hknDp] at h⟩⟩))
              fun ⟨ok, ⟨⟩⟩ m7 ⟨hok1, hm7⟩ => ?_
            subst hok1
            sym =>
              fsteps_nogrp
              tactic =>
                refine stepGcmMemzero_wp hZero (bs := knBs ++ inner) (n := 44 + innerLen)
                  (by rw [List.length_append, hknL, hinnerL]; omega)
                  (by rw [List.length_append, hknL, hinnerL])
                  (by dsimp only [Arg.val, tls13RecordSealAes256AuxBytes]; rw [Nat.add_comm]
                      exact HmacHkdf.add_u64_nat innerLen 44#64 (by omega) rfl)
                  (by rw [← eq_append_off hknL (by rw [hknL, hinnerL]; omega), ← hiptDef]
                      fperm [Rs] hm7)
                  fun m8 hm8 => ?_
                have hctTagL : ctTag.length = encLen := by
                  have h := AesGcm.aes256GcmSeal_lengths (keyIvBs.take 32) nonce aad inner
                  dsimp only [ctTag, AesGcm.aes256GcmSealBytes]
                  rw [List.length_append, h.1, h.2, hinnerL]
                rw [eq_append_At out5 ctTag (List.replicate AesGcm.aes256GcmWorkBytes 0)
                  (by rw [hctTagL, List.length_replicate]
                      dsimp only [AesGcm.aes256GcmWorkBytes]; omega),
                  hctTagL] at hm8
                rw [wp_ret]; refine hQ m8 ?_
                rw [show tls13RecordSeal .aes256GcmSha384 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
                      (UInt64.ofBitVec seq_num) contentBs ctype8 pad = aad ++ ctTag by
                    dsimp only [tls13RecordSeal, tls13AeadSeal, aad, ctTag,
                      AesGcm.aes256GcmSealBytes, encLen, inner, nonce]; rw [hinnerL],
                  ← eq_append_off (tls13RecordAad_length encLen)
                    (by rw [tls13RecordAad_length, hctTagL]; omega), ← hout5,
                  show Eq ((List.replicate (innerLen + tls13RecordAes256SealWorkBytes) 0).At
                      (out_ws + BitVec.ofNat 64 (5 + encLen))) =
                      (Eq ((List.replicate AesGcm.aes256GcmWorkBytes 0).At
                          (out5 + BitVec.ofNat 64 encLen)) ⋆
                        Eq ((List.replicate (44 + innerLen) 0).At aux)) by
                    rw [show innerLen + tls13RecordAes256SealWorkBytes =
                        AesGcm.aes256GcmWorkBytes + (44 + innerLen) by
                          dsimp only [tls13RecordAes256SealWorkBytes, AesGcm.aes256GcmWorkBytes,
                            tls13RecordSealAes256AuxBytes]; omega,
                      HmacHkdf.rep_add_u8 AesGcm.aes256GcmWorkBytes (44 + innerLen) 0,
                      eq_append_At (out_ws + BitVec.ofNat 64 (5 + encLen)) _ _
                        (by rw [List.length_replicate, List.length_replicate]
                            dsimp only [AesGcm.aes256GcmWorkBytes]; omega),
                      List.length_replicate, hauxDef,
                      show out_ws + BitVec.ofNat 64 (5 + encLen) = out5 + BitVec.ofNat 64 encLen by
                        rw [hout5, HmacHkdf.bv_add_ofNat_add]]; rfl]
                fperm [aad] hm8
  · rw [ite_eq_right hv] at hspec
    sym =>
      fsteps_nogrp
      tactic =>
        rename_i h1 h2 h3
        change content_len.toNat ≤ 65535 at h2
        change (ctype_and_pad >>> (8 : Nat)).toNat ≤ 65535 at h3
        change (content_len.toNat + 1 + (ctype_and_pad >>> (8 : Nat)).toNat + 16) % 2 ^ 64 ≤
          65535 at hc
        rw [hpadNat] at h3 hc; rw [Nat.mod_eq_of_lt (by omega)] at hc
        exact False.elim (hv
          ⟨fun hz => h1 (BitVec.eq_of_toNat_eq (by rw [hctNat, hz]; rfl)), h2, h3, hc⟩)

/-- Active wiped scratch size for `tls13_record_open_aes256` (`1200` GCM + `52` aux = `1252` B;
the trailing `12` bytes of the `64`-byte aux allocation remain untouched). -/
@[expose] public def tls13RecordAes256OpenWipeBytes : Nat :=
  AesGcm.aes256GcmOpenWorkBytes + 52

/-- Functional contract for `tls13_record_open_aes256`. -/
@[expose] public def tls13RecordOpenAes256Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, key_iv, seq_num, rec, rec_len, ()) m Q _ =>
    if 21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541 then
      let innerLen := rec_len.toNat - 21
      ∃ (keyIvBs recBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ rec_len.toNat = recBs.length ∧
        (region out_ws (16 + innerLen + tls13RecordAes256OpenWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
        match tls13RecordOpen .aes256GcmSha384 keys (UInt64.ofBitVec seq_num) recBs with
        | some (content, ct) =>
          ∀ m',
            let outBs := tls13UnpadMetaBytes content.length ct ++
              tls13PackInnerPlaintext content ct (innerLen - 1 - content.length)
            (Eq (outBs.At out_ws) ⋆
              Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              region (out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes))
                12 ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (1#64, ()) m'
        | none =>
          if recBs.take 5 = tls13RecordAad (recBs.length - 5) then
            ∀ m', (Eq ((List.replicate (16 + innerLen) 0).At out_ws) ⋆
              Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              region (out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes))
                12 ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (0#64, ()) m'
          else
            ∀ m', (region out_ws (16 + innerLen + tls13RecordAes256OpenWorkBytes) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (0#64, ()) m'
    else Q (0#64, ()) m

private theorem tls13RecordOpenAes256_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hUnpad : ∀ xs m Q X, tls13UnpadInnerCtSpec xs m Q X →
      Γ "tls13_unpad_inner_ct" [i64, i64, i64] [i64] xs m Q X)
    (hOpen : ∀ xs m Q X, AesGcm.aes256GcmOpenSpec xs m Q X →
      Γ "aes256_gcm_open" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hMask : ∀ xs m Q X, AesGcm.gcmCtMaskBytesSpec xs m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] xs m Q X) :
    ∀ xs m Q X, tls13RecordOpenAes256Spec xs m Q X →
      Func.wp Γ tls13RecordOpenAes256Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (rec : BitVec 64), (rec_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13RecordOpenAes256Fn, tls13RecordOpenAes256Body,
    tls13RecordOpenAes256Spec] at hspec ⊢
  by_cases hv : 21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541
  · rw [ite_eq_left hv] at hspec
    rcases hv with ⟨hmin, hmax⟩
    rcases hspec with ⟨keyIvBs, recBs, R, hkivL, hrecL, hm, hQ⟩
    let encLen := rec_len.toNat - 5; let innerLen := rec_len.toNat - 21
    have hencBv : rec_len - 5 = BitVec.ofNat 64 encLen := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ rec_len.toNat; omega)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    have hinnerBv : BitVec.ofNat 64 encLen - (16 : BitVec 64) = BitVec.ofNat 64 innerLen := by
      rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        HmacHkdf.bv64_sub_nat encLen 16 (by omega) (by omega),
        show encLen - 16 = innerLen by omega]
    obtain ⟨out_pt, aux, w1200, hoptDef, hauxDef, hw1200⟩ :
        ∃ a b c, a = out_ws + 16#64 ∧ b = a + BitVec.ofNat 64 innerLen + 1200#64 ∧
          c = innerLen + 1200 := ⟨_, _, _, rfl, rfl, rfl⟩
    have hspOut : region out_ws (16 + innerLen + tls13RecordAes256OpenWorkBytes) =
        (region out_ws 16 ⋆ region out_pt w1200 ⋆ region aux 5 ⋆
          region (aux + 5#64) 3 ⋆ region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12 ⋆
          region (aux + 52#64) 12) := by
      rw [show 16 + innerLen + tls13RecordAes256OpenWorkBytes =
            16 + (w1200 + (5 + (3 + (32 + (12 + 12))))) by
            rw [hw1200]; dsimp [tls13RecordAes256OpenWorkBytes,
              AesGcm.aes256GcmOpenWorkBytes, tls13RecordOpenAes256AuxBytes]; omega,
        region_split (by omega), region_split (by omega), region_split (by omega),
        region_split (by omega), region_split (by omega), region_split (by omega),
        show out_ws + 16#64 + BitVec.ofNat 64 w1200 = aux by
          rw [hauxDef, hoptDef, hw1200, ← bv_add_ofNat, ← BitVec.add_assoc], ← hoptDef]
      simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]
    have hmS := hm; rw [hspOut] at hmS; let aad := tls13RecordAad encLen
    have haadL : aad.length = 5 := tls13RecordAad_length encLen
    have hRec5 : (recBs.take 5).length = 5 := List.length_take_of_le (by omega)
    have hRecSplit : Eq (recBs.At rec) =
        (Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64))) := by
      conv => lhs; rw [← List.take_append_drop 5 recBs]
      rw [eq_append_At rec _ _ (by rw [hRec5, List.length_drop]; omega), hRec5]
    have hopenBnd : ¬ (recBs.length < 5 + 16 ∨ 5 + 65536 ≤ recBs.length) := by omega
    have hencRec : recBs.length - 5 = encLen := by omega
    sym =>
      fsteps_nogrp
      tactic =>
        rw [hencBv, hinnerBv, show out_ws + (16 : BitVec 64) = out_pt from hoptDef.symm,
          show out_pt + BitVec.ofNat 64 innerLen +
            BitVec.ofNat 64 AesGcm.aes256GcmOpenWorkBytes = aux from hauxDef.symm]
        refine stepAad_wp hAad (n := encLen)
          (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          (by fperm hmS) fun m1 hm1 => ?_
        rw [hRecSplit] at hm1; refine wp_check_record_hdr5 hRec5 haadL (by fperm hm1) ?_
        dsimp only; by_cases hhdr : recBs.take 5 = aad
        · refine ⟨fun _ => ?_, fun h => Bool.noConfusion ((decide_eq_true hhdr).symm.trans h)⟩
          have hk32L : (keyIvBs.take 32).length = 32 := List.length_take_of_le (by omega)
          have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 32) hkivL (by decide)
          rw [hKeySplit] at hm1
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
          rw [show aux + (8 : BitVec 64) = aux + 8#64 from rfl]
          refine copyAeadKeyK_true_wp (keyBs := keyIvBs.take 32) hk32L
            (by fperm [bytes] hm1) fun m2 hm2 => ?_
          let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
          have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
          iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
          rw [show aux + 8#64 + (32 : BitVec 64) = aux + 40#64 by rw [BitVec.add_assoc]; rfl,
            show key_iv + (32 : BitVec 64) = key_iv + 32#64 from rfl]
          refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 32) (by simp [hkivL])
            (by fperm [bytes] hm2) fun m3 hm3 => ?_
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
          let knBs := keyIvBs.take 32 ++ nonce
          have hknL : knBs.length = 44 := by simp [knBs, hk32L, hnonceL]
          have hEqKn : (Eq ((keyIvBs.take 32).At (aux + 8#64)) ⋆ Eq (nonce.At (aux + 40#64))) =
              Eq (knBs.At (aux + 8#64)) := by
            rw [show aux + 40#64 = aux + 8#64 + 32#64 by rw [BitVec.add_assoc]; rfl]
            exact eq_append_off hk32L (by rw [hk32L, hnonceL]; decide)
          let Ro := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region (aux + 5#64) 3 ⋆
            region (aux + 52#64) 12 ⋆ Eq (keyIvBs.At key_iv) ⋆ R
          have hm3S : (region out_pt w1200 ⋆ (Eq (knBs.At (aux + 8#64)) ⋆
              Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ Ro)) m3 := by
            dsimp only [Ro]; rw [← hEqKn, hKeySplit]; fperm [bytes] hm3
          obtain ⟨ws0, hws0L, hm3W⟩ := region_sep_elim hm3S; rw [hw1200] at hws0L
          let ctTag := recBs.drop 5
          have hctTagL : ctTag.length = innerLen + 16 := by simp [ctTag, innerLen]; omega
          have hknTk : knBs.take 32 = keyIvBs.take 32 := by simp [knBs, hk32L]
          have hknDp : knBs.drop 32 = nonce := by simp [knBs, hk32L]
          let opened := AesGcm.aes256GcmOpen (keyIvBs.take 32) nonce aad
            (ctTag.take innerLen) (ctTag.drop innerLen)
          let ptOut := opened.getD (List.replicate innerLen 0)
          have hptOutL : ptOut.length = innerLen := by
            have h := gcmOpen_out_length true (keyIvBs.take 32) nonce aad
              (ctTag.take innerLen) (ctTag.drop innerLen)
            have htk : (ctTag.take innerLen).length = innerLen :=
              List.length_take_of_le (by omega)
            simpa [ptOut, opened, htk] using h
          refine HmacHkdf.stepCall (fun (rcA, ()) m4 =>
              rcA = (if opened.isSome then 1#64 else 0#64) ∧
              (Eq ((ptOut ++ List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At out_pt) ⋆
                Eq (knBs.At (aux + 8#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆
                Eq (ctTag.At (rec + 5#64)) ⋆ Ro) m4)
            (hOpen _ m3 _ X (Or.inr ⟨ws0, knBs, recBs.take 5, ctTag, innerLen, Ro,
              hctTagL, hws0L, hknL, by rw [hRec5]; decide,
              by dsimp [AesGcm.gcmMaxPtBytes, innerLen]; omega,
              by dsimp only [Arg.val]; rw [hRec5]; rfl,
              by dsimp only [Arg.val]; rw [show innerLen + 16 = encLen by omega],
              by dsimp only [Arg.val]; fperm hm3W, fun _ h => by
                dsimp only [Arg.val] at h ⊢; rw [hknTk, hknDp, hhdr] at h ⊢; exact ⟨rfl, h⟩⟩))
            fun ⟨rcA, ⟨⟩⟩ m4 ⟨hrcA, hm4⟩ => ?_
          subst hrcA
          rw [eq_append_At out_pt ptOut (List.replicate AesGcm.aes256GcmOpenWorkBytes 0)
            (by rw [hptOutL, List.length_replicate]
                dsimp only [AesGcm.aes256GcmOpenWorkBytes]; omega), hptOutL] at hm4
          let uSt := tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)
          let Ru := Eq ((List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At
              (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
            Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆
            Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ region (aux + 52#64) 12 ⋆
            Eq (keyIvBs.At key_iv) ⋆ R
          refine HmacHkdf.stepCall (fun (rcU, ()) m5 => rcU = (if uSt.1 then 1#64 else 0#64) ∧
              (Eq (ptOut.At out_pt) ⋆
                Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆ Ru) m5)
            (hUnpad _ m4 _ X ⟨ptOut, Ru, by
                dsimp only [Arg.val]
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hptOutL],
              by dsimp only [Arg.val]; fperm [Ro, Ru] hm4, fun _ h => ⟨rfl, h⟩⟩)
            fun ⟨rcU, ⟨⟩⟩ m5 ⟨hrcU, hm5⟩ => ?_
          subst hrcU
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, vals, Arg.val, lift2]
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
          rw [show ((if opened.isSome then (1#64 : BitVec 64) else 0#64) &&&
              (if uSt.1 then 1#64 else 0#64)) = if opened.isSome && uSt.1 then 1#64 else 0#64 by
                cases opened.isSome <;> cases uSt.1 <;> decide,
            show decide ((if opened.isSome && uSt.1 then (1#64 : BitVec 64) else 0#64) = 1) =
              (opened.isSome && uSt.1) by
                cases opened.isSome && uSt.1 <;> decide]
          let outComb := tls13UnpadMetaBytes uSt.2.1 uSt.2.2 ++ ptOut
          let maskedOut :=
            if opened.isSome && uSt.1 then outComb else List.replicate (16 + innerLen) 0
          have houtCombL : outComb.length = 16 + innerLen := by
            simp [outComb, tls13UnpadMetaBytes_length, hptOutL]
          have hOutMerge : (Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆
              Eq (ptOut.At out_pt)) = Eq (outComb.At out_ws) := by
            rw [hoptDef]; exact eq_append_off (tls13UnpadMetaBytes_length _ _)
              (by rw [tls13UnpadMetaBytes_length, hptOutL]; omega)
          let Rm := Eq ((List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At
              (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
            Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ region (aux + 52#64) 12 ⋆
            Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
          refine HmacHkdf.stepCall (fun () m6 => (Eq (maskedOut.At out_ws) ⋆ Rm) m6)
            (hMask _ m5 _ X ⟨outComb, Rm, by omega, by
                rw [houtCombL, BitVec.add_comm, Nat.add_comm 16 innerLen]
                exact HmacHkdf.add_u64_nat innerLen (c := 16) 16 (by omega),
              by dsimp only [Rm, Arg.val]; rw [← hOutMerge, hRecSplit]
                 fperm [Ru, ctTag] hm5,
              fun _ h => by dsimp only [maskedOut]; rwa [houtCombL] at h⟩) fun () m6 hm6 => ?_
          obtain ⟨pad3, hpad3L, hm6P⟩ := region_sep_elim (by
            fperm [Rm] hm6 : (region (aux + 5#64) 3 ⋆ _) m6)
          let aux52 := aad ++ pad3 ++ knBs
          refine stepGcmMemzero_wp hZero (bs := aux52) (n := 52)
            (by simp [aux52, haadL, hpad3L, hknL]) (by simp [aux52, haadL, hpad3L, hknL]) rfl
            (by rw [show Eq (aux52.At aux) =
                  (Eq (aad.At aux) ⋆ Eq (pad3.At (aux + 5#64)) ⋆ Eq (knBs.At (aux + 8#64))) by
                  dsimp only [aux52]
                  rw [eq_append_At aux (aad ++ pad3) knBs (by simp [haadL, hpad3L, hknL]),
                    eq_append_At aux aad pad3 (by simp [haadL, hpad3L]), haadL, List.length_append,
                    haadL, hpad3L]]; fperm hm6P) fun m7 hm7 => ?_
          have hPad52 : aux + 52#64 =
              out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes) := by
            rw [hauxDef, hoptDef]
            simp only [tls13RecordAes256OpenWipeBytes, AesGcm.aes256GcmOpenWorkBytes]
            rw [HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add,
              ← Nat.add_assoc]
          have hm7' : (Eq (maskedOut.At out_ws) ⋆
              (Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              region (out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes))
                12 ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R)) m7 := by
            rw [← hPad52, show Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
                  (out_ws + BitVec.ofNat 64 (16 + innerLen))) =
                (Eq ((List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At
                    (out_pt + BitVec.ofNat 64 innerLen)) ⋆
                  Eq ((List.replicate 52 0).At aux)) by
              rw [show tls13RecordAes256OpenWipeBytes = AesGcm.aes256GcmOpenWorkBytes + 52 from rfl,
                HmacHkdf.rep_add_u8 AesGcm.aes256GcmOpenWorkBytes 52 0,
                eq_append_At (out_ws + BitVec.ofNat 64 (16 + innerLen)) _ _
                  (by rw [List.length_replicate, List.length_replicate]; decide),
                List.length_replicate, hauxDef,
                show out_ws + BitVec.ofNat 64 (16 + innerLen) = out_pt + BitVec.ofNat 64 innerLen by
                  rw [hoptDef, HmacHkdf.bv_add_ofNat_add]]; rfl]; fperm hm7
          rw [wp_ret]
          exact recordOpen_finish
            (c := .aes256GcmSha384) (keys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩)
            (seq_num := seq_num) (recBs := recBs)
            (opened := opened) (okAead := opened.isSome) (ptOut := ptOut)
            (fun content ct m' hro hm' => by
              rw [hro] at hQ; exact hQ m' (by simpa only [sep_assoc] using hm'))
            (fun m' hro hm' => by
              rw [hro] at hQ; dsimp only at hQ; rw [hencRec, ite_eq_left hhdr] at hQ
              exact hQ m' (by simpa only [sep_assoc] using hm'))
            (by dsimp only [tls13RecordOpen, tls13AeadOpen]
                rw [ite_eq_right hopenBnd, hencRec, hhdr, beq_self_eq_true, ite_eq_left rfl,
                  ite_eq_right (by change ¬ ctTag.length < 16; omega),
                  show (recBs.drop 5).length - 16 = innerLen by
                    change ctTag.length - 16 = innerLen; omega]
                change (match opened with
                  | some inner => tls13UnpadInnerPlaintext inner | none => none) = _
                cases opened <;> rfl)
            (by dsimp only [ptOut]; cases opened <;> simp)
            (by cases opened <;> simp)
            hptOutL hm7'
        · refine ⟨fun h => Bool.noConfusion ((decide_eq_false hhdr).symm.trans h), fun _ => ?_⟩
          let Ra := region out_ws 16 ⋆ region out_pt w1200 ⋆ region (aux + 5#64) 3 ⋆
            region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12 ⋆ region (aux + 52#64) 12 ⋆
            Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
          refine stepGcmMemzero_wp hZero (bs := aad) (n := 5) (R := Ra)
            (by rw [haadL]; decide) haadL rfl
            (by rw [← hRecSplit] at hm1; fperm [bytes, aad, Ra] hm1) fun m2 hm2 => ?_
          rw [wp_ret]
          rw [show tls13RecordOpen .aes256GcmSha384 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
                (UInt64.ofBitVec seq_num) recBs = none by
            dsimp only [tls13RecordOpen]; rw [ite_eq_right hopenBnd, hencRec]
            simp only [aad, show (recBs.take 5 == aad) = false from
              Bool.eq_false_iff.mpr fun h => hhdr (eq_of_beq h),
              Bool.false_eq_true, ↓reduceIte]] at hQ
          dsimp only at hQ; rw [hencRec, ite_eq_right hhdr] at hQ
          refine hQ m2 ?_; rw [hspOut]; sep_frame [bytes, Ra] hm2 using [rep0_to_reg]
  · rw [ite_eq_right hv] at hspec
    sym => fsteps

/-- Complete functional contract environment for `tls13RecordAes256Mod` (`25` functions). -/
@[expose] public def tls13RecordAes256Env : Env :=
  tls13RecordAesEnvOf "tls13_record_seal_aes256" tls13RecordSealAes256Spec
    "tls13_record_open_aes256" tls13RecordOpenAes256Spec

/-- Closed `ModuleOk` certificate for all 25 functions in `tls13RecordAes256Mod` (`<= std3`). -/
public theorem tls13RecordAes256Mod_ok : ModuleOk tls13RecordAes256Env tls13RecordAes256Mod := by
  have href := aesGcmEnv_refines_recordAesOf (sealNm := "tls13_record_seal_aes256")
    (openNm := "tls13_record_open_aes256") (sealSpec := tls13RecordSealAes256Spec)
    (openSpec := tls13RecordOpenAes256Spec) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
  let lift {f : Sym} {as rs : List Ty} {S : Spec as rs} (hEq : AesGcm.aesGcmEnv f as rs = S) :
      ∀ xs m Q X, S xs m Q X → tls13RecordAes256Env f as rs xs m Q X :=
    fun xs m Q X h => href f as rs xs m Q X (hEq.symm ▸ h)
  refine Module.moduleOk_of_checkAcyclic tls13RecordAes256Mod_acyclic (fun fn h => by
      rcases List.mem_append.mp h with hA | hT
      · exact moduleOk_fn_wf AesGcm.aesGcmMod_ok hA
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;> first
          | exact tls13MakeNonce_wf | exact tls13BuildRecordAad_wf | exact tls13UnpadInnerCt_wf
          | exact tls13RecordSealAes256_wf | exact tls13RecordOpenAes256_wf)
    fun fn h xs m Q X hc => by
      rcases List.mem_append.mp h with hA | hT
      · refine moduleOk_fn_wp AesGcm.aesGcmMod_ok href hA (fun _ _ _ _ hsp => ?_) xs m Q X hc
        simp only [AesGcm.aesGcmFns, List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · exact tls13MakeNonce_wp tls13RecordAes256Env xs m Q X hc
        · exact tls13BuildRecordAad_wp tls13RecordAes256Env xs m Q X hc
        · exact tls13UnpadInnerCt_wp tls13RecordAes256Env xs m Q X hc
        · exact tls13RecordSealAes256_wp _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (lift rfl) (lift rfl) xs m Q X hc
        · exact tls13RecordOpenAes256_wp _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (lift rfl)
            (fun _ _ _ _ h => h) (lift rfl) (lift rfl) xs m Q X hc

end LeanQbe.T.Examples.Crypto.Tls13
