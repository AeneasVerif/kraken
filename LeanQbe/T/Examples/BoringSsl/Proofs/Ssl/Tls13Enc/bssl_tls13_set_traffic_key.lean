/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_tls13_set_traffic_key`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem keys_iv_to_regions {klen : Nat} {keyBs ivBs : List UInt8}
    {p_k p_iv : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hkL : keyBs.length = klen) (hivL : ivBs.length = 12) (hle : klen ≤ 32)
    (hm : (Eq (keyBs.At p_k) ⋆ region (p_k + BitVec.ofNat 64 klen) (32 - klen) ⋆
      Eq (ivBs.At p_iv) ⋆ P) m) :
    (region p_k 32 ⋆ (region p_iv 12 ⋆ P)) m := by
  have h1 := bytes_At_to_region hkL (by fperm hm : (Eq (keyBs.At p_k) ⋆ _) m)
  have h2 := bytes_At_to_region hivL (by fperm h1 : (Eq (ivBs.At p_iv) ⋆ _) m)
  have h32 : (32 : Nat) = klen + (32 - klen) := by omega
  have hsp : region p_k 32 = (region p_k klen ⋆
      region (p_k + BitVec.ofNat 64 klen) (32 - klen)) := by
    have h0 := sep_region_split_eq (a := p_k) (n1 := klen) (n2 := 32 - klen) (by omega)
    rwa [← h32] at h0
  rw [hsp]; fperm h2

private theorem bssl_wipe_kiv_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {a1 p_k p_iv p_iv' : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i32]}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (ha1 : a1 = p_k) (hpiv : p_iv = p_iv')
    (hreg : (region p_k 32 ⋆ (region p_iv 12 ⋆ P)) m)
    (hk : ∀ mf1 mf2 mw2, (Eq mf1 ⋆ region p_iv' 12) mw2 → (Eq mf2 ⋆ region p_k 32) mf1 → P mf2 →
      wpRoInd ro Γ Ψ Q X (k ()) mw2) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (Arg.var a1, Arg.imm 32#64, ())
        fun _ =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun s =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_iv', Arg.var s.fst, ()) } fun a =>
        .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
          (Arg.var a.fst, Arg.imm 12#64, ()) k) m := by
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨_, by rw [ha1]; exact hreg, fun mw1 hmw1 => ?_⟩
  rw [ha1] at hmw1
  have hwk := bytes_At_to_region (n := 32) List.length_replicate hmw1
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, op1, vals, Arg.val, lift1, i32, i64]
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨_, by rw [bv64_signExtend_zero, BitVec.add_zero, ← hpiv]; fperm hwk, fun mw2 hmw2 => ?_⟩
  rw [bv64_signExtend_zero, BitVec.add_zero, ← hpiv] at hmw2
  obtain ⟨mf1, hmf1, hR1⟩ := pop_stack_1 (bytes_At_to_region (n := 12) List.length_replicate hmw2)
  obtain ⟨mf2, hmf2, hR2⟩ := pop_stack_1 hR1
  exact hk mf1 mf2 mw2 (hpiv ▸ hmf1) hmf2 hR2

private theorem hs_memcpy_traffic_secret_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {hs1 hs' : SSL_HANDSHAKE}
    {hsPtr secPtr : BitVec 64} {dstOff k : Nat} {arr : C0Arr (BitVec 8) 48}
    {secBs : List UInt8} {R_all : Mem 64 → Prop} {m3 : Mem 64}
    {e : Tup Val [] → Expr Val Cont rs}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hv : HsPtrValid hsPtr)
    (hsecL : secBs.length = k) (hk : k ≤ 48) (hlo : 48 ≤ dstOff) (hhi : dstOff + 48 ≤ 2752 - 48)
    (hslice : (hs1.toBytes.drop dstOff).take 48 = c0ArrToByteList arr)
    (hset : hs1.toBytes.take dstOff ++ c0ArrToByteList (c0ArrSetPrefix arr secBs) ++
      hs1.toBytes.drop (dstOff + 48) = hs'.toBytes)
    (hrSec3 : BytesReadable ro m3 secPtr secBs)
    (hnoAlias : secPtr = hsPtr + BitVec.ofNat 64 dstOff ∨
      recBuffersAlias secPtr (BitVec.ofNat 64 k)
        (hsPtr + BitVec.ofNat 64 dstOff) (BitVec.ofNat 64 k) = false)
    (hm3 : (Eq (hs1.At hsPtr) ⋆ R_all) m3)
    (hk_post : ∀ m4, (Eq (hs'.At hsPtr) ⋆ R_all) m4 → wpRoInd ro Γ Ψ Q X (e ()) m4) :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
        (Arg.var (hsPtr + BitVec.ofNat 64 dstOff), Arg.var secPtr,
          Arg.var (BitVec.ofNat 64 k), ()) e) m3 := by
  have hk_to : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine FC.Head.head_wpRoInd_call rfl (hMemcpy _ _ _ _ ?_)
  dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
  rcases hnoAlias with rfl | hdisjA
  · right; left
    have hf := hs_focus_field (by omega : dstOff + 48 ≤ 2752) hslice hm3
    have hsp : c0ArrToByteList arr =
        (c0ArrToByteList arr).take k ++ (c0ArrToByteList arr).drop k :=
      (List.take_append_drop k _).symm
    have htkL : ((c0ArrToByteList arr).take k).length = k :=
      List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hk)
    have htot : ((c0ArrToByteList arr).take k).length + ((c0ArrToByteList arr).drop k).length ≤
        2 ^ 64 := by rw [htkL, List.length_drop, c0ArrToByteList_length]; omega
    rw [hsp, Mem.At_append_sep _ _ _ htot, htkL] at hf
    have hsecEq : (c0ArrToByteList arr).take k = secBs :=
      bytesReadable_submap_same (htkL.trans hsecL.symm) (by omega) (by fperm hf) hrSec3
    have hsEq : hs'.toBytes = hs1.toBytes := by
      rw [← hset, c0ArrSetPrefix_self_of_take arr secBs (by rwa [hsecL]), ← hslice]
      have h1 : (hs1.toBytes.drop dstOff).take 48 ++ hs1.toBytes.drop (dstOff + 48) =
          hs1.toBytes.drop dstOff := by
        rw [show hs1.toBytes.drop (dstOff + 48) = (hs1.toBytes.drop dstOff).drop 48 by
          rw [List.drop_drop, Nat.add_comm], List.take_append_drop]
      rw [List.append_assoc, h1, List.take_append_drop]
    have hreg := bytes_At_to_region htkL (by fperm hf)
    refine ⟨rfl, sep_mono_r (fun _ _ => trivial) (by rw [hk_to]; exact hreg), hk_post m3 ?_⟩
    change (Eq (hs'.toBytes.At hsPtr) ⋆ R_all) m3
    rw [hsEq]; exact hm3
  · right; right
    have hf := hs_focus_field (by omega : dstOff + 48 ≤ 2752) hslice hm3
    have hsp : c0ArrToByteList arr =
        (c0ArrToByteList arr).take k ++ (c0ArrToByteList arr).drop k :=
      (List.take_append_drop k _).symm
    have htkL : ((c0ArrToByteList arr).take k).length = k :=
      List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hk)
    have htot : ((c0ArrToByteList arr).take k).length + ((c0ArrToByteList arr).drop k).length ≤
        2 ^ 64 := by rw [htkL, List.length_drop, c0ArrToByteList_length]; omega
    rw [hsp, Mem.At_append_sep _ _ _ htot, htkL] at hf
    obtain ⟨m_frame, hm_sp, hm_frame⟩ := sep_eq_rem_intro
      (by fperm hf : (Eq (((c0ArrToByteList arr).take k).At (hsPtr + BitVec.ofNat 64 dstOff)) ⋆
        (Eq (((c0ArrToByteList arr).drop k).At
          (hsPtr + BitVec.ofNat 64 dstOff + BitVec.ofNat 64 k)) ⋆
          hsFieldFrame hs1 hsPtr dstOff 48 R_all)) m3)
    refine ⟨secBs, Eq m_frame, by rw [hsecL, hk_to],
      by rw [hk_to]; exact bytes_At_to_region htkL hm_sp, ?_, fun m4 hm4 => ?_⟩
    · rcases hrSec3 with ⟨R_s, hm_s⟩ | hro
      · left; rintro _ rfl
        have hdj := recBuffersAlias_false_disj_hs (secBs := secBs) hv (by omega) hlo (by omega)
          htkL.symm (by rwa [hsecL])
        exact sep_disj_submap_of_bytes hm_sp hm_s hdj
      · exact Or.inr hro
    · have hm4' := sep_eq_rem_elim hm4 hm_frame
      exact hk_post m4 (hs_repack_prefix48 hsecL hk (by omega) hset hm4')

private theorem set_traffic_key_aead_and_copy_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {c : Tls13Cipher} {hs : SSL_HANDSHAKE}
    {hsPtr secPtr p_k p_iv_s : BitVec 64} {aeadOff dstOff : Nat}
    {actx0 : SSL_AEAD_CTX} {dstArr : C0Arr (BitVec 8) 48}
    {secBs keyBs ivBs : List UInt8} {R : Mem 64 → Prop} {m m2 : Mem 64}
    {k_tail : Tup Val [i32] → Expr Val Cont [i32]}
    (hAeadInit : Γ.Has "bssl_aead_ctx_init" (bsslAeadCtxInitSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hv : HsPtrValid hsPtr) (hdisj : m.inter ro.mem = ∅) (hdisj2 : m2.inter ro.mem = ∅)
    (hEvp : EvpAeadCipherRo ro c)
    (hcid : cipherIdToCipher? hs.cipher_id = some c)
    (hpkNz : p_k ≠ 0#64) (hpivNz : p_iv_s ≠ 0#64)
    (haeadLo : 48 ≤ aeadOff) (haeadHi : aeadOff + 608 ≤ 2752 - 48)
    (hdstLo : 48 ≤ dstOff) (hdstHi : dstOff + 48 ≤ 2752 - 48)
    (hsliceA : (hs.toBytes.drop aeadOff).take 608 = actx0.toBytes)
    (hsecL : secBs.length = c.hash.digestLen)
    (hkeyL : keyBs.length = hs.key_len.toNat) (hivL : ivBs.length = 12)
    (hklLe : hs.key_len.toNat ≤ 32)
    (hrSec : BytesReadable ro m secPtr secBs)
    (hnoAead : recBuffersAlias secPtr (BitVec.ofNat 64 c.hash.digestLen)
      (hsPtr + BitVec.ofNat 64 aeadOff) 608#64 = false)
    (hnoDst : secPtr = hsPtr + BitVec.ofNat 64 dstOff ∨
      recBuffersAlias secPtr (BitVec.ofNat 64 c.hash.digestLen)
        (hsPtr + BitVec.ofNat 64 dstOff) (BitVec.ofNat 64 c.hash.digestLen) = false)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hki_ro : ∀ ma, (region p_k 32 ⋆ region p_iv_s 12) ma → ma.inter ro.mem = ∅)
    (hm2_eqm : (Eq m ⋆ (Eq (keyBs.At p_k) ⋆
      region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
      Eq (ivBs.At p_iv_s))) m2)
    (setAead : SSL_AEAD_CTX → SSL_HANDSHAKE)
    (hsetAead : ∀ a', hs.toBytes.take aeadOff ++ a'.toBytes ++ hs.toBytes.drop (aeadOff + 608) =
      (setAead a').toBytes)
    (hsliceDstA : ∀ a', ((setAead a').toBytes.drop dstOff).take 48 = c0ArrToByteList dstArr)
    (setDst : SSL_AEAD_CTX → SSL_HANDSHAKE)
    (hsetDst : ∀ a', (setAead a').toBytes.take dstOff ++
      c0ArrToByteList (c0ArrSetPrefix dstArr secBs) ++
      (setAead a').toBytes.drop (dstOff + 48) = (setDst a').toBytes)
    (hk_fail : hs.key_len.toNat ≠ c.keyLen → ∀ m3,
      (region p_k 32 ⋆ (region p_iv_s 12 ⋆ (Eq ((setAead (zeroSslAeadCtx actx0.ctx._pad0)).At
        hsPtr) ⋆ R))) m3 →
      wpRoInd ro Γ Ψ Q X (k_tail (0#32, ())) m3)
    (hk_ok : hs.key_len.toNat = c.keyLen → ∀ actx' m4,
      SslAeadCtxInv ro actx' c ⟨keyBs, ivBs⟩ 0 →
      actx'.ctx._pad0 = actx0.ctx._pad0 → actx'._pad0 = 0#32 →
      (region p_k 32 ⋆ (region p_iv_s 12 ⋆ (Eq ((setDst actx').At hsPtr) ⋆ R))) m4 →
      wpRoInd ro Γ Ψ Q X (k_tail (1#32, ())) m4) :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_aead_ctx_init" (as := [i64, i16, i64, i64, i64, i64]) (bs := [i32])
        (Arg.var (hsPtr + BitVec.ofNat 64 aeadOff), Arg.var hs.cipher_id, Arg.var p_k,
         Arg.var (BitVec.setWidth 64 hs.key_len), Arg.var p_iv_s, Arg.imm 12#64, ())
        fun ok =>
        .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => k_tail ok) Blocks.nil) fun Js =>
        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var ok.fst, Arg.imm 0#32, ()) } fun c1 =>
        .jnz (Arg.var c1.fst)
          (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun s0 =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (hsPtr + BitVec.ofNat 64 dstOff),
                            Arg.var s0.fst, ()) } fun d0 =>
           .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
             (Arg.var d0.fst, Arg.var secPtr, Arg.var (BitVec.ofNat 64 c.hash.digestLen), ())
             fun _ => .jump Js.fst ())
          (.jump Js.fst ())) m2 := by
  have hhlLe : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  have haeadNz : hsPtr + BitVec.ofNat 64 aeadOff ≠ 0#64 := hsPtrValid_add_ne_null hv (by omega)
  have hklTo : (BitVec.setWidth 64 hs.key_len).toNat = hs.key_len.toNat :=
    bv_zext_toNat (by decide) _
  -- Split `actx0` out of `m` FIRST so we preserve `secBs` across `aead_ctx_init`
  have hfoc_m := hs_focus_field (off := aeadOff) (n := 608) (by omega) hsliceA hm
  obtain ⟨m_noAead, hm_spA, hm_noAead⟩ := sep_eq_rem_intro hfoc_m
  have hrSec_noAead :
      (∃ R', (Eq (secBs.At secPtr) ⋆ R') m_noAead) ∨
      (∃ R_ro, (Eq (secBs.At secPtr) ⋆ R_ro) ro.mem) := by
    rcases hrSec with ⟨R_s, hm_s⟩ | ⟨_, R_ro, hro⟩
    · left
      have hdj := recBuffersAlias_false_disj_hs (secBs := secBs) hv (by omega) haeadLo haeadHi
        (SSL_AEAD_CTX.toBytes_length actx0).symm (by rwa [hsecL])
      exact sep_disj_submap_of_bytes hm_spA hm_s hdj
    · exact Or.inr ⟨R_ro, hro⟩
  have hm2_aead : (Eq (actx0.At (hsPtr + BitVec.ofNat 64 aeadOff)) ⋆
      (Eq m_noAead ⋆ Eq (keyBs.At p_k) ⋆
        region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
        Eq (ivBs.At p_iv_s))) m2 := by
    have := sep_mono (fun _ heq => heq ▸ hm_spA) hm2_eqm; fperm this
  refine FC.Head.head_wpRoInd_call rfl (hAeadInit _ _ _ _ ?_)
  dsimp only [bsslAeadCtxInitSpec, vals, Arg.val]
  rw [ite_eq_right (by intro h0; rcases h0 with h1 | h2 | h3 | h4 <;>
    first | exact haeadNz h1 | exact hpkNz h2 | exact hpivNz h3 | exact h4 rfl)]
  refine ⟨actx0, Eq m_noAead ⋆ Eq (keyBs.At p_k) ⋆
      region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
      Eq (ivBs.At p_iv_s), hm2_aead, ?_⟩
  rw [show cipherFromId? (UInt16.ofBitVec hs.cipher_id) = cipherIdToCipher? hs.cipher_id from rfl,
    hcid]; dsimp only
  refine ⟨hdisj2, hEvp, ?_⟩
  by_cases hklBad : hs.key_len.toNat ≠ c.keyLen
  · rw [ite_eq_left (by rwa [hklTo])]
    intro m3 hm3
    have hm3_hs := sep_mono_r (fun _ heq => heq ▸ hm_noAead)
      (by fperm hm3 : ((Eq ((zeroSslAeadCtx actx0.ctx._pad0).At (hsPtr + BitVec.ofNat 64 aeadOff)) ⋆
        Eq (keyBs.At p_k) ⋆
        region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
        Eq (ivBs.At p_iv_s)) ⋆ Eq m_noAead) m3)
    have hrep3 := hs_repack_field (hs' := setAead (zeroSslAeadCtx actx0.ctx._pad0))
      (SSL_AEAD_CTX.toBytes_length _) (by omega) (hsetAead _)
      (by dsimp only [SSL_AEAD_CTX.At] at hm3_hs; fperm [hsFieldFrame] hm3_hs)
    have hreg3 := keys_iv_to_regions hkeyL hivL hklLe (by fperm hrep3)
    refine wpRoInd_group1 (fun _ mx => mx = m3)
      (fun _ hJ => by sym => fsteps; tactic => rfl)
      (fun _ _ _ heq => by cases heq; exact hk_fail hklBad m3 hreg3)
  · have hklEq : hs.key_len.toNat = c.keyLen := Classical.not_not.mp hklBad
    rw [ite_eq_right (by rw [hklTo]; exact hklBad)]
    refine ⟨keyBs, ivBs, by rw [hkeyL, hklEq], hivL,
      Or.inl fun mr hmr => ⟨Eq m_noAead ⋆
        region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
        Eq (ivBs.At p_iv_s), by fperm hmr⟩,
      Or.inl fun mr hmr => ⟨Eq m_noAead ⋆ Eq (keyBs.At p_k) ⋆
        region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat), by fperm hmr⟩,
      fun actx' m3 hinv hpad hpad0 hm3 => ?_⟩
    have hm3_hs := sep_mono_r (fun _ heq => heq ▸ hm_noAead)
      (by fperm hm3 : ((Eq (actx'.At (hsPtr + BitVec.ofNat 64 aeadOff)) ⋆
        Eq (keyBs.At p_k) ⋆
        region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
        Eq (ivBs.At p_iv_s)) ⋆ Eq m_noAead) m3)
    have hrep3 := hs_repack_field (hs' := setAead actx')
      (SSL_AEAD_CTX.toBytes_length _) (by omega) (hsetAead _)
      (by dsimp only [SSL_AEAD_CTX.At] at hm3_hs; fperm [hsFieldFrame] hm3_hs)
    have hdisj3 : m3.inter ro.mem = ∅ := by
      have h1 : ((Eq (actx'.At (hsPtr + BitVec.ofNat 64 aeadOff)) ⋆ Eq m_noAead) ⋆
          (region p_k 32 ⋆ region p_iv_s 12)) m3 := by
        have := keys_iv_to_regions hkeyL hivL hklLe (by fperm hm3); fperm this
      obtain ⟨mA, mB, huA, _, hA, hB⟩ := sep_iff.mp h1
      obtain ⟨_, _, hu0, _, rfl, rfl⟩ := sep_iff.mp hm_spA
      obtain ⟨_, _, huA', _, rfl, rfl⟩ := sep_iff.mp hA
      have h0d : (actx0.At (hsPtr + BitVec.ofNat 64 aeadOff)).inter ro.mem = ∅ :=
        mem_inter_empty_iff.mpr fun j hj =>
          mem_inter_empty_iff.mp hdisj j (hu0 ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hj))
      have had' : (actx'.At (hsPtr + BitVec.ofNat 64 aeadOff)).inter ro.mem = ∅ :=
        bytes_inter_ro_same_len h0d
          (by rw [SSL_AEAD_CTX.toBytes_length, SSL_AEAD_CTX.toBytes_length])
      exact mem_inter_empty_iff.mpr fun k hk => by
        rw [← huA] at hk
        rcases ExtHashMap.mem_union_iff.mp hk with hka | hkb
        · rw [← huA'] at hka
          rcases ExtHashMap.mem_union_iff.mp hka with hk1 | hk2
          · exact mem_inter_empty_iff.mp had' k hk1
          · exact mem_inter_empty_iff.mp hdisj k (hu0 ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk2))
        · exact mem_inter_empty_iff.mp (hki_ro mB hB) k hkb
    have hrSec3 : BytesReadable ro m3 secPtr secBs := by
      rcases hrSec_noAead with ⟨R', hm_s⟩ | ⟨R_ro, hro⟩
      · have h1 := sep_mono_r (fun _ heq => heq ▸ hm_s)
          (by fperm hm3 : ((Eq (actx'.At (hsPtr + BitVec.ofNat 64 aeadOff)) ⋆
            Eq (keyBs.At p_k) ⋆
            region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
            Eq (ivBs.At p_iv_s)) ⋆ Eq m_noAead) m3)
        exact bytesReadable_of_mem (by fperm h1)
      · exact bytesReadable_of_ro hdisj3 hro
    refine wpRoInd_group1
      (fun _ m4 => (Eq ((setDst actx').At hsPtr) ⋆
        (R ⋆ Eq (keyBs.At p_k) ⋆
          region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
          Eq (ivBs.At p_iv_s))) m4)
      (fun _ hJ => ?_)
      (fun _ _ m4 hm4 => hk_ok hklEq actx' m4 hinv hpad hpad0
        (keys_iv_to_regions hkeyL hivL hklLe (by fperm hm4)))
    sym => fsteps; ftactic =>
      rw [bv64_signExtend_zero, BitVec.add_zero]
      exact hs_memcpy_traffic_secret_wp hMemcpy hv hsecL hhlLe hdstLo hdstHi
        (hsliceDstA actx') (hsetDst actx') hrSec3 hnoDst (by fperm hrep3)
        fun m4 hm4 => hJ () m4 hm4

set_option maxHeartbeats 600000 in
/-- WP soundness proof for `bssl_tls13_set_traffic_key` against
`bsslTls13SetTrafficKeySpec ro`. -/
public theorem bssl_tls13_set_traffic_key_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hRo : Tls13EncRo ro)
    (hExpand : Γ.Has "bssl_hs_expand_empty" (bsslHsExpandEmptySpec ro))
    (hAeadInit : Γ.Has "bssl_aead_ctx_init" (bsslAeadCtxInitSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13SetTrafficKeySpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_set_traffic_key_body a m Q X := by
  rintro ⟨hsPtr, isRead, secPtr, secLen, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTls13SetTrafficKeySpec] at hspec
  unfold Func.wpRoInd bssl_tls13_set_traffic_key_body
  by_cases hbad0 : hsPtr = 0#64 ∨ secPtr = 0#64
  · rw [ite_eq_left hbad0] at hspec
    rcases hbad0 with rfl | rfl <;> (sym => fsteps)
  rw [ite_eq_right hbad0] at hspec
  have hhs_nz : hsPtr ≠ 0#64 := fun h => hbad0 (Or.inl h)
  have hsec_nz : secPtr ≠ 0#64 := fun h => hbad0 (Or.inr h)
  rcases hspec with ⟨hs, R, hvalid, hm, hlen_ite⟩
  let hlen : Nat := if hs.cipher_id = 0x1302#16 then 48 else 32
  have hcid32_eq : (hs.cipher_id.setWidth 32 = 4866#32) ↔ hs.cipher_id = 0x1302#16 :=
    ⟨fun h => by have := congrArg (BitVec.setWidth 16) h; simpa using this,
     fun h => by rw [h]; decide⟩
  by_cases hbad_sl : secLen.toNat ≠ hlen
  · rw [ite_eq_left hbad_sl] at hlen_ite
    have hne_bv : secLen ≠ BitVec.ofNat 64 hlen := fun heq => hbad_sl (by
      rw [heq, BitVec.toNat_ofNat]; dsimp only [hlen]; split <;> decide)
    by_cases h384 : hs.cipher_id = 0x1302#16
    · have hne48 : secLen ≠ 48#64 := by simpa [hlen, h384] using hne_bv
      have h32 : hs.cipher_id.setWidth 32 = 4866#32 := hcid32_eq.mpr h384
      sym => fsteps
    · have hne32 : secLen ≠ 32#64 := by simpa [hlen, h384] using hne_bv
      have h32 : hs.cipher_id.setWidth 32 ≠ 4866#32 := fun h => h384 (hcid32_eq.mp h)
      sym => fsteps
  rw [ite_eq_right hbad_sl] at hlen_ite
  have hsl_eq : secLen.toNat = hlen := Classical.not_not.mp hbad_sl
  have hsl_bv : secLen = BitVec.ofNat 64 hlen := by
    apply BitVec.eq_of_toNat_eq; rw [hsl_eq, BitVec.toNat_ofNat]
    dsimp only [hlen]; split <;> decide
  by_cases hbad_kl : hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8
  · rw [ite_eq_left hbad_kl] at hlen_ite
    have h16 : BitVec.setWidth 64 hs.key_len ≠ 16#64 := fun h => hbad_kl.1 (by
      have := congrArg (BitVec.setWidth 8) h; simpa using this)
    have h32 : BitVec.setWidth 64 hs.key_len ≠ 32#64 := fun h => hbad_kl.2 (by
      have := congrArg (BitVec.setWidth 8) h; simpa using this)
    by_cases h384 : hs.cipher_id = 0x1302#16
    · have h48 : secLen = 48#64 := by simpa [hlen, h384] using hsl_bv
      have hcid32 : hs.cipher_id.setWidth 32 = 4866#32 := hcid32_eq.mpr h384
      sym => fsteps
    · have h32s : secLen = 32#64 := by simpa [hlen, h384] using hsl_bv
      have hcid32 : hs.cipher_id.setWidth 32 ≠ 4866#32 := fun h => h384 (hcid32_eq.mp h)
      sym => fsteps
  rw [ite_eq_right hbad_kl] at hlen_ite
  have hkl_ok : hs.key_len = 16#8 ∨ hs.key_len = 32#8 := by
    by_cases h16 : hs.key_len = 16#8
    · exact Or.inl h16
    · exact Or.inr (Classical.byContradiction fun h32 => hbad_kl ⟨h16, h32⟩)
  have hkl_le32 : hs.key_len.toNat ≤ 32 := by rcases hkl_ok with h | h <;> rw [h] <;> decide
  have hkl_to : (BitVec.setWidth 64 hs.key_len).toNat = hs.key_len.toNat :=
    bv_zext_toNat (by decide) _
  have hkl_nz : BitVec.setWidth 64 hs.key_len ≠ 0#64 := by
    rcases hkl_ok with h | h <;> rw [h] <;> decide
  by_cases h384 : hs.cipher_id = 0x1302#16 <;> (
    have hcid32_h : (hs.cipher_id.setWidth 32 = 4866#32) ↔ hs.cipher_id = 0x1302#16 := hcid32_eq
    have hcid32_branch : if hs.cipher_id = 0x1302#16 then hs.cipher_id.setWidth 32 = 4866#32
        else hs.cipher_id.setWidth 32 ≠ 4866#32 := by
      by_cases h : hs.cipher_id = 0x1302#16 <;> simp only [h, ↓reduceIte]
      · decide
      · exact fun heq => h (hcid32_h.mp heq)
    simp only [h384, ↓reduceIte] at hcid32_branch
    have hsl_h : secLen = if hs.cipher_id = 0x1302#16 then 48#64 else 32#64 := by
      rw [hsl_bv]; dsimp only [hlen]; split <;> rfl
    simp only [h384, ↓reduceIte] at hsl_h
    rcases hkl_ok with hkl_eq | hkl_eq <;> (
      have hkl64_eq : BitVec.setWidth 64 hs.key_len = BitVec.ofNat 64 hs.key_len.toNat := by
        rw [hkl_eq]; decide
      sym =>
        fsteps; ftactic =>
          refine focus_stack2 (rs := [i32]) (Q := Q) (X := X)
            fun p_k p_iv_s m_z hpk hpiv hm_eq => ?_
          obtain ⟨m_zk, hreg_iv0, hreg_k0⟩ :
              ∃ m_zk, (region p_iv_s 12 ⋆ Eq m_zk) m_z ∧ (region p_k 32 ⋆ Eq m) m_zk :=
            ⟨_, by rw [hpiv, hm_eq]; framecalc, by rw [hpk]; framecalc⟩
          have hreg_both : (region p_k 32 ⋆ region p_iv_s 12 ⋆ Eq m) m_z := by
            have := sep_mono_r (fun _ heq => heq ▸ hreg_k0) hreg_iv0; fperm this
          have hreg_k : (region p_k 32 ⋆ (region p_iv_s 12 ⋆ Eq m)) m_z := by fperm hreg_both
          have hm_z_hs : (Eq (hs.At hsPtr) ⋆ R ⋆ region p_k 32 ⋆ region p_iv_s 12) m_z := by
            have := sep_mono (fun _ heq => heq ▸ hm)
              (by fperm hreg_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m_z)
            fperm this
          have hk_raw : ∃ bs0 : List UInt8, bs0.length = 32 ∧ (bs0.At p_k).inter ro.mem = ∅ :=
            ⟨_, by assumption, by rw [hpk]; assumption⟩
          have hk_ro : ∀ ma, region p_k 32 ma → ma.inter ro.mem = ∅ := by
            rintro ma ⟨bs1, hl1, rfl⟩
            rcases hk_raw with ⟨bs0, hl0, hd0⟩
            exact bytes_inter_ro_same_len hd0 (by omega)
          have hiv_raw :
              ∃ bs0 : List UInt8, bs0.length = 12 ∧ (bs0.At p_iv_s).inter ro.mem = ∅ :=
            ⟨_, by assumption, by rw [hpiv]; assumption⟩
          have hiv_ro : ∀ ma, region p_iv_s 12 ma → ma.inter ro.mem = ∅ := by
            rintro ma ⟨bs1, hl1, rfl⟩
            rcases hiv_raw with ⟨bs0, hl0, hd0⟩
            exact bytes_inter_ro_same_len hd0 (by omega)
          have hki_ro := reg2_inter_ro hk_ro hiv_ro
          cases hcid : cipherIdToCipher? hs.cipher_id with
          | none =>
            rw [hcid] at hlen_ite; dsimp only at hlen_ite
            obtain ⟨p_key, ha_key, _, _⟩ := roHasBytes_to_ro_sep hRo.lbl_key
              (by decide : (Tls13.labelKey ++ [0]).take Tls13.labelKey.length = Tls13.labelKey)
              (by decide)
            sym =>
              fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                sym => fsteps; ftactic =>
                  refine bssl_wipe_kiv_wp hMemzero (by rw [add_sext0, ← hpk]) hpiv hreg_k
                    fun mf1 mf2 _ hmf1 hmf2 (hR2 : Eq m mf2) => by
                      sym => fsteps; ftactic =>
                        refine ⟨mf1, hmf1, ?_⟩; sym => fsteps; tactic =>
                          refine ⟨mf2, hpk ▸ hmf2, ?_⟩
                          dsimp only [wpRoInd, vals, Arg.val]; exact hR2 ▸ hlen_ite
          | some c =>
            rw [hcid] at hlen_ite; dsimp only at hlen_ite
            rcases hlen_ite with ⟨hdisj, hEvp, secBs, hsecBsL, hrSec, hnoAead, hnoDst, hbranch⟩
            have hdisj_z : m_z.inter ro.mem = ∅ :=
              inter_ro_empty_of_sep hdisj
                (by fperm hreg_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m_z) hki_ro
            have hpk_nz : p_k ≠ 0#64 :=
              region_ne_null_of_nullRo (n := 32) hNullRo (by decide) hdisj_z
                (sep_mono_r (fun _ _ => trivial) hreg_k)
            have hpiv_nz : p_iv_s ≠ 0#64 :=
              region_ne_null_of_nullRo (n := 12) hNullRo (by decide) hdisj_z
                (sep_mono_r (fun _ _ => trivial)
                  (by fperm hreg_both : (region p_iv_s 12 ⋆ (region p_k 32 ⋆ Eq m)) m_z))
            obtain ⟨p_key, ha_key, hnz_key, hr_key⟩ := roHasBytes_take_readable hRo.lbl_key hdisj
              (by decide : (Tls13.labelKey ++ [0]).take Tls13.labelKey.length = Tls13.labelKey)
              (by decide)
            obtain ⟨p_iv, ha_iv, hnz_iv, hr_iv⟩ := roHasBytes_take_readable hRo.lbl_iv hdisj
              (by decide : (Tls13.labelIv ++ [0]).take Tls13.labelIv.length = Tls13.labelIv)
              (by decide)
            have hsecLen_eq : secLen = BitVec.ofNat 64 c.hash.digestLen := by
              rcases cipherIdToCipher?_cases hcid with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
                simpa [hlen, h1, Tls13Cipher.hash, Tls13Hash.digestLen] using hsl_bv
            have hrSec_z := bytesReadable_sep_extend hrSec
              (by fperm hreg_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m_z) hki_ro
            have hrKey_z := bytesReadable_sep_extend hr_key
              (by fperm hreg_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m_z) hki_ro
            have hk_sp : (region p_k hs.key_len.toNat ⋆
                (region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
                  region p_iv_s 12 ⋆ Eq m)) m_z := by
              have h32 : (32 : Nat) = hs.key_len.toNat + (32 - hs.key_len.toNat) := by omega
              have h1 := hreg_k; rw [h32, sep_region_split_eq (by omega)] at h1; fperm h1
            sym =>
              fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                refine ⟨hdisj_z, ?_⟩
                rw [ite_eq_right (by
                  intro hb; rcases hb with ⟨h1, _⟩ | h2 | h3 | ⟨_, h4⟩ | h5
                  · exact hpk_nz (by rwa [add_sext0, ← hpk] at h1)
                  · rw [hkl_to] at h2
                    cases c <;> simp [Tls13Cipher.hash, Tls13Hash.digestLen] at h2 <;> omega
                  · simp at h3
                  · exact hnz_key h4
                  · exact hsec_nz h5)]
                rw [ite_eq_right hkl_nz]
                refine ⟨secBs, Tls13.labelKey, _, hsecBsL, by decide,
                  by rw [add_sext0, ← hpk, hkl_to]; exact hk_sp, hrSec_z, hrKey_z,
                  fun m1 hm1 => ?_⟩
                rw [add_sext0, ← hpk, hkl_to] at hm1
                let keyBs := Tls13.hkdfExpandLabel c.hash secBs Tls13.labelKey [] hs.key_len.toNat
                have hkeyL : keyBs.length = hs.key_len.toNat :=
                  Tls13.hkdfExpandLabel_length _ _ _ _ _
                    (by cases c <;> simp [Tls13Cipher.hash, Tls13Hash.digestLen] <;> omega)
                have hreg1_both : (region p_k 32 ⋆ region p_iv_s 12 ⋆ Eq m) m1 := by
                  have h1 := bytes_At_to_region hkeyL hm1
                  have h32 : (32 : Nat) = hs.key_len.toNat + (32 - hs.key_len.toNat) := by omega
                  rw [h32, sep_region_split_eq (by omega)]; fperm h1
                have hdisj1 : m1.inter ro.mem = ∅ :=
                  inter_ro_empty_of_sep hdisj
                    (by fperm hreg1_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m1) hki_ro
                have hrSec1 := bytesReadable_sep_extend hrSec
                  (by fperm hreg1_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m1) hki_ro
                have hrIv1 := bytesReadable_sep_extend hr_iv
                  (by fperm hreg1_both : (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m1) hki_ro
                have hm1_hs : (Eq (hs.At hsPtr) ⋆ R ⋆ Eq (keyBs.At p_k) ⋆
                    region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
                    region p_iv_s 12) m1 := by
                  have := sep_mono (fun _ heq => heq ▸ hm)
                    (by fperm hm1 : (Eq m ⋆ (Eq (keyBs.At p_k) ⋆
                      region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
                      region p_iv_s 12)) m1)
                  fperm this
                sym =>
                  fsteps; ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                    dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                    refine ⟨hdisj1, ?_⟩
                    rw [ite_eq_right (by
                      intro hb; rcases hb with ⟨h1, _⟩ | h2 | h3 | ⟨_, h4⟩ | h5
                      · exact hpiv_nz (by rwa [add_sext0, ← hpiv] at h1)
                      · cases c <;> simp [Tls13Cipher.hash, Tls13Hash.digestLen] at h2
                      · simp at h3
                      · exact hnz_iv h4
                      · exact hsec_nz h5)]
                    rw [ite_eq_right (by decide)]
                    refine ⟨secBs, Tls13.labelIv, _, hsecBsL, by decide,
                      by rw [add_sext0, ← hpiv]; fperm hm1, hrSec1, hrIv1, fun m2 hm2 => ?_⟩
                    rw [add_sext0, ← hpiv] at hm2
                    let ivBs := Tls13.hkdfExpandLabel c.hash secBs Tls13.labelIv [] 12
                    have hivL : ivBs.length = 12 :=
                      Tls13.hkdfExpandLabel_length _ _ _ _ _ (by cases c.hash <;> decide)
                    have hreg2_both : (region p_k 32 ⋆ region p_iv_s 12 ⋆ Eq m) m2 := by
                      have h1 := bytes_At_to_region hkeyL
                        (by fperm hm2 : (Eq (keyBs.At p_k) ⋆ _) m2)
                      have h2 := bytes_At_to_region hivL
                        (by fperm h1 : (Eq (ivBs.At p_iv_s) ⋆ _) m2)
                      have h32 : (32 : Nat) = hs.key_len.toNat + (32 - hs.key_len.toNat) := by omega
                      rw [h32, sep_region_split_eq (by omega)]; fperm h2
                    have hdisj2 : m2.inter ro.mem = ∅ :=
                      inter_ro_empty_of_sep hdisj
                        (by fperm hreg2_both :
                          (Eq m ⋆ (region p_k 32 ⋆ region p_iv_s 12)) m2) hki_ro
                    have hm2_eqm : (Eq m ⋆ (Eq (keyBs.At p_k) ⋆
                        region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
                        Eq (ivBs.At p_iv_s))) m2 := by fperm hm2
                    have hm2_hs : (Eq (hs.At hsPtr) ⋆ R ⋆ Eq (keyBs.At p_k) ⋆
                        region (p_k + BitVec.ofNat 64 hs.key_len.toNat) (32 - hs.key_len.toNat) ⋆
                        Eq (ivBs.At p_iv_s)) m2 := by
                      have := sep_mono (fun _ heq => heq ▸ hm) hm2_eqm; fperm this
                    have hkeys_eq : hs.key_len.toNat = c.keyLen →
                        (⟨keyBs, ivBs⟩ : Tls13TrafficKeys) = Tls13.deriveTrafficKeys c secBs := by
                      intro hkEq
                      have hivLen : c.ivLen = 12 := by cases c <;> rfl
                      dsimp only [Tls13.deriveTrafficKeys, keyBs, ivBs]; rw [hkEq, hivLen]
                    by_cases hrd : isRead ≠ 0#32
                    · simp only [hrd] at hnoAead hnoDst hbranch
                      sym =>
                        fsteps; ftactic =>
                          rw [add_sext0, add_sext0, ← hpk, ← hpiv, hsecLen_eq]
                          refine set_traffic_key_aead_and_copy_wp (aeadOff := 296) (dstOff := 1896)
                            (actx0 := hs.read_aead) (dstArr := hs.read_traffic_secret)
                            hAeadInit hMemcpy hvalid hdisj hdisj2 hEvp hcid hpk_nz hpiv_nz
                            (by decide) (by decide) (by decide) (by decide)
                            (SSL_HANDSHAKE.slice_read_aead hs) hsecBsL hkeyL hivL hkl_le32
                            hrSec (by rwa [hsecLen_eq] at hnoAead) (by rwa [hsecLen_eq] at hnoDst)
                            hm hki_ro hm2_eqm
                            (fun a' => hs.set_read_aead a')
                            (fun a' => SSL_HANDSHAKE.set_read_aead_toBytes hs a')
                            (fun a' =>
                              SSL_HANDSHAKE.slice_read_traffic_secret (hs.set_read_aead a'))
                            (fun a' => (hs.set_read_aead a').set_read_traffic_secret
                              (c0ArrSetPrefix hs.read_traffic_secret secBs))
                            (fun a' => SSL_HANDSHAKE.set_read_traffic_secret_toBytes
                              (hs.set_read_aead a') _)
                            (fun hbad m3 hm3 => by
                              rw [ite_eq_left hbad] at hbranch
                              sym => fsteps; ftactic =>
                                refine bssl_wipe_kiv_wp hMemzero (by rw [add_sext0, ← hpk]) hpiv
                                  hm3 fun mf1 mf2 _ hmf1 hmf2 hR2 => by
                                    sym => fsteps; ftactic =>
                                      refine ⟨mf1, hmf1, ?_⟩; sym => fsteps; tactic =>
                                        refine ⟨mf2, hpk ▸ hmf2, ?_⟩
                                        dsimp only [wpRoInd, vals, Arg.val]; exact hbranch mf2 hR2)
                            (fun hok actx' m4 hinv hpad hpad0 hm4 => by
                              rw [ite_eq_right (fun h => h hok)] at hbranch
                              rw [hkeys_eq hok] at hinv
                              sym => fsteps; ftactic =>
                                refine bssl_wipe_kiv_wp hMemzero (by rw [add_sext0, ← hpk]) hpiv
                                  hm4 fun mf1 mf2 _ hmf1 hmf2 hR2 => by
                                    sym => fsteps; ftactic =>
                                      refine ⟨mf1, hmf1, ?_⟩; sym => fsteps; tactic =>
                                        refine ⟨mf2, hpk ▸ hmf2, ?_⟩
                                        dsimp only [wpRoInd, vals, Arg.val]
                                        exact hbranch actx' mf2 hinv hpad hpad0 hR2)
                    · have hwr : isRead = 0#32 := Classical.not_not.mp hrd
                      subst hwr
                      simp only [not_true_eq_false, ↓reduceIte] at hnoAead hnoDst hbranch
                      sym =>
                        fsteps; ftactic =>
                          rw [add_sext0, add_sext0, ← hpk, ← hpiv, hsecLen_eq]
                          refine set_traffic_key_aead_and_copy_wp (aeadOff := 904) (dstOff := 1944)
                            (actx0 := hs.write_aead) (dstArr := hs.write_traffic_secret)
                            hAeadInit hMemcpy hvalid hdisj hdisj2 hEvp hcid hpk_nz hpiv_nz
                            (by decide) (by decide) (by decide) (by decide)
                            (SSL_HANDSHAKE.slice_write_aead hs) hsecBsL hkeyL hivL hkl_le32
                            hrSec (by rwa [hsecLen_eq] at hnoAead) (by rwa [hsecLen_eq] at hnoDst)
                            hm hki_ro hm2_eqm
                            (fun a' => hs.set_write_aead a')
                            (fun a' => SSL_HANDSHAKE.set_write_aead_toBytes hs a')
                            (fun a' =>
                              SSL_HANDSHAKE.slice_write_traffic_secret (hs.set_write_aead a'))
                            (fun a' => (hs.set_write_aead a').set_write_traffic_secret
                              (c0ArrSetPrefix hs.write_traffic_secret secBs))
                            (fun a' => SSL_HANDSHAKE.set_write_traffic_secret_toBytes
                              (hs.set_write_aead a') _)
                            (fun hbad m3 hm3 => by
                              rw [ite_eq_left hbad] at hbranch
                              sym => fsteps; ftactic =>
                                refine bssl_wipe_kiv_wp hMemzero (by rw [add_sext0, ← hpk]) hpiv
                                  hm3 fun mf1 mf2 _ hmf1 hmf2 hR2 => by
                                    sym => fsteps; ftactic =>
                                      refine ⟨mf1, hmf1, ?_⟩; sym => fsteps; tactic =>
                                        refine ⟨mf2, hpk ▸ hmf2, ?_⟩
                                        dsimp only [wpRoInd, vals, Arg.val]; exact hbranch mf2 hR2)
                            (fun hok actx' m4 hinv hpad hpad0 hm4 => by
                              rw [ite_eq_right (fun h => h hok)] at hbranch
                              rw [hkeys_eq hok] at hinv
                              sym => fsteps; ftactic =>
                                refine bssl_wipe_kiv_wp hMemzero (by rw [add_sext0, ← hpk]) hpiv
                                  hm4 fun mf1 mf2 _ hmf1 hmf2 hR2 => by
                                    sym => fsteps; ftactic =>
                                      refine ⟨mf1, hmf1, ?_⟩; sym => fsteps; tactic =>
                                        refine ⟨mf2, hpk ▸ hmf2, ?_⟩
                                        dsimp only [wpRoInd, vals, Arg.val]
                                        exact hbranch actx' mf2 hinv hpad hpad0 hR2)))

#assert_std3 bssl_tls13_set_traffic_key_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
