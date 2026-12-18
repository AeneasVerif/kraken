/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_derive_session_psk`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open scoped LeanQbe.T.FC

private theorem pmKdf_deriveSessionPsk_eq (h : Tls13Hash) (rm nonce : List UInt8) :
    deriveSessionPsk (pmKdf h) rm nonce =
      Tls13.hkdfExpandLabel h rm Ref.PskMtls.labelResumption nonce h.digestLen := by
  dsimp only [deriveSessionPsk, pskHkdfExpandLabel, pmKdf, Tls13.hkdfExpandLabel]
  rw [Proofs.Ref.PskMtls.encodeHkdfLabel_eq_cbsCbb]

private theorem loadVal_md_size_ro {ro : RoState} {mdPtr : BitVec 64} {mdV : EVP_MD}
    {R_ro : Mem 64 → Prop} {n : Nat} (hro : (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem) (m : Mem 64)
    (hsz : mdV.md_size = BitVec.ofNat 32 n) (hdisj : m.inter ro.mem = ∅) :
    loadVal (roLoadMem ro.mem m) i32 (mdPtr + 4#64) = some (BitVec.ofNat 32 n) := by
  have hslice := EVP_MD.slice_md_size mdV
  have hld := loadVal_bits_ro_off ro mdPtr mdV.toBytes 56 4 32 mdV.md_size R_ro m
    hdisj (EVP_MD.toBytes_length mdV) (by decide) (by decide)
    (by simpa [Ty.bytes, Ty.size, c0ScalarToBytes] using hslice) hro
  rw [show BitVec.ofInt 64 (4 : Nat) = 4#64 from rfl, hsz] at hld
  exact hld

private theorem bytesReadable_of_sep_eq_l {ro : RoState} {m mL : Mem 64} {p q : BitVec 64}
    {bs bsS : List UInt8} (hbr : BytesReadable ro m p bs)
    (hro : (bsS.At q).inter ro.mem = ∅) (hm : (Eq m ⋆ Eq (bsS.At q)) mL) :
    BytesReadable ro mL p bs := by
  rcases hbr with ⟨R, hR⟩ | ⟨hd, R_ro, hroM⟩
  · left; exact ⟨R ⋆ Eq (bsS.At q), by have := sep_mono (fun _ heq => heq ▸ hR) hm; fperm this⟩
  · right; exact ⟨inter_ro_empty_of_sep_bytes hd hm hro, R_ro, hroM⟩

private abbrev lblResumptionSym : Sym :=
  "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Src_Ssl_Tls13PskMtls_bssl_psk_prim_af5292b2_str_1"

private theorem nonce_bytesReadable_sel {ro : RoState} {m : Mem 64}
    {rmPtr noncePtr nonceLen : BitVec 64} {nonceBs : List UInt8}
    (hnonceL : nonceBs.length = nonceLen.toNat) (hbrNonce : BytesReadable ro m noncePtr nonceBs) :
    BytesReadable ro m (if nonceLen = 0#64 then rmPtr else noncePtr) nonceBs := by
  by_cases hnl : nonceLen = 0#64
  · rw [ite_eq_left hnl]
    have hnil : nonceBs = [] := List.eq_nil_of_length_eq_zero (by simpa [hnl] using hnonceL)
    subst hnil
    left
    refine ⟨Eq m, ?_⟩
    rw [← eq_nil_At rmPtr, Std.ExtHashMap.emp_sep]
  · rw [ite_eq_right hnl]; exact hbrNonce

private theorem wpRoInd_store_ivec_ro {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p inPtr lenVal : BitVec 64} {sym : Sym} {bs : List UInt8}
    {m0 m_all : Mem 64} {k : Expr Val Cont rs}
    (ha : ro.addr sym = some inPtr) (hbs : bs.length = 16) (hm : (Eq m0 ⋆ bytes p bs) m_all)
    (hro_p : (bs.At p).inter ro.mem = ∅)
    (hk : ∀ m',
      (Eq m0 ⋆ Eq (({ «in» := inPtr, len := lenVal } : CRYPTO_IVEC).At p)) m' →
      (∀ ma, Eq (({ «in» := inPtr, len := lenVal } : CRYPTO_IVEC).At p) ma →
        ma.inter ro.mem = ∅) →
      wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p)
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8#64, ()) }
          fun a0 =>
          .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a0.fst)
            (.roAddr sym fun p_ro =>
              .store (t := i64) (Arg.var p_ro) (Arg.var p)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p, Arg.imm 8#64, ()) } fun a1 =>
                  .store (t := i64) (Arg.imm lenVal) (Arg.var a1.fst) k)))) m_all := by
  have hsp : bytes p bs =
      (Eq ((bs.take 8).At p) ⋆ Eq ((bs.drop 8).At (p + 8#64))) := by
    have hlen : (bs.take 8).length + (bs.drop 8).length ≤ 2 ^ 64 := by simp [hbs]
    have heq : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
    have ht8 : (bs.take 8).length = 8 := by simp [hbs]
    have h1 := Mem.At_append_sep (bs.take 8) (bs.drop 8) p hlen
    rw [← heq, ht8] at h1
    funext mx; dsimp only [bytes]; exact congrFun h1 mx
  rw [hsp] at hm
  obtain ⟨v0, hm1⟩ := region_to_cell_bits (w := 64) rfl rfl
    (sep_mono (fun _ h => ⟨bs.take 8, by simp [hbs]; rfl, h.symm⟩)
      (by fperm hm : (Eq ((bs.take 8).At p) ⋆ _) m_all))
  obtain ⟨v1, hm2⟩ := region_to_cell_bits (w := 64) rfl rfl
    (sep_mono (fun _ h => ⟨bs.drop 8, by simp [hbs]; rfl, h.symm⟩)
      (by fperm hm1 : (Eq ((bs.drop 8).At (p + 8#64)) ⋆ _) m_all))
  clear hm hm1
  sym => fsteps; ftactic =>
    rename_i hm_st
    have hAt : Eq (({ «in» := inPtr, len := lenVal } : CRYPTO_IVEC).At p) =
        (cell64 p inPtr ⋆ cell64 (p + 8#64) lenVal) := by
      let v : CRYPTO_IVEC := { «in» := inPtr, len := lenVal }
      have hbytes : v.toBytes = Int.toBytes 8 inPtr.toInt ++ Int.toBytes 8 lenVal.toInt := by
        have h1 := CRYPTO_IVEC.slice_in v; have h2 := CRYPTO_IVEC.slice_len v
        have hl := CRYPTO_IVEC.toBytes_length v
        have hsp2 : v.toBytes = v.toBytes.take 8 ++ v.toBytes.drop 8 :=
          (List.take_append_drop 8 _).symm
        rw [hsp2]
        have ht1 : v.toBytes.take 8 = Int.toBytes 8 inPtr.toInt := by
          simpa [c0ScalarToBytes] using h1
        have ht2 : v.toBytes.drop 8 = Int.toBytes 8 lenVal.toInt := by
          have := h2; rw [List.take_of_length_le (by rw [List.length_drop, hl]; omega)] at this
          simpa [c0ScalarToBytes] using this
        rw [ht1, ht2]
      dsimp only [CRYPTO_IVEC.At]
      rw [hbytes, Mem.At_append_sep _ _ p (by rw [Int.toBytes_length, Int.toBytes_length]; decide),
        Int.toBytes_length]
      have hc : ∀ (q val : BitVec 64), cell64 q val = Eq ((Int.toBytes 8 val.toInt).At q) := by
        intro q val; funext my; rfl
      rw [hc p inPtr, hc (p + 8#64) lenVal]
    refine hk _ (by rw [hAt]; framecalc) fun ma hma => ?_
    rw [← hma]
    exact mem_inter_empty_iff.mpr fun addr haddr => by
      have hdom : addr ∈ bs.At p := by
        rw [mem_At_iff] at haddr ⊢
        rcases haddr with ⟨i, hi, rfl⟩
        exact ⟨i, by rw [hbs]; simpa [CRYPTO_IVEC.toBytes_length] using hi, rfl⟩
      exact mem_inter_empty_iff.mp hro_p addr hdom

private theorem wpRoInd_store_ivec_ternary {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p noncePtr rmPtr nonceLen : BitVec 64} {bs : List UInt8}
    {m0 m_all : Mem 64} {k : Expr Val Cont rs}
    (hbs : bs.length = 16) (hm : (Eq m0 ⋆ bytes p bs) m_all)
    (hro_p : (bs.At p).inter ro.mem = ∅)
    (hk : ∀ m',
      let np := if nonceLen = 0#64 then rmPtr else noncePtr
      (Eq m0 ⋆ Eq (({ «in» := np, len := nonceLen } : CRYPTO_IVEC).At p)) m' →
      (∀ ma, Eq (({ «in» := np, len := nonceLen } : CRYPTO_IVEC).At p) ma →
        ma.inter ro.mem = ∅) →
      wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p)
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8#64, ()) }
          fun a0 =>
          .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a0.fst)
            (.group (sig := [[i64]]) (fun _ => Blocks.cons (fun np_arg =>
              .store (t := i64) (Arg.var np_arg.fst) (Arg.var p)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p, Arg.imm 8#64, ()) } fun a1 =>
                  .store (t := i64) (Arg.var nonceLen) (Arg.var a1.fst) k)) Blocks.nil)
              fun Js =>
              .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (Arg.var nonceLen, Arg.imm 0#64, ()) } fun gt0 =>
              .jnz (Arg.var gt0.fst)
                (.jump Js.fst (Arg.var noncePtr, ()))
                (.jump Js.fst (Arg.var rmPtr, ()))))) m_all := by
  have hsp : bytes p bs =
      (Eq ((bs.take 8).At p) ⋆ Eq ((bs.drop 8).At (p + 8#64))) := by
    have hlen : (bs.take 8).length + (bs.drop 8).length ≤ 2 ^ 64 := by simp [hbs]
    have heq : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
    have ht8 : (bs.take 8).length = 8 := by simp [hbs]
    have h1 := Mem.At_append_sep (bs.take 8) (bs.drop 8) p hlen
    rw [← heq, ht8] at h1
    funext mx; dsimp only [bytes]; exact congrFun h1 mx
  rw [hsp] at hm
  obtain ⟨v0, hm1⟩ := region_to_cell_bits (w := 64) rfl rfl
    (sep_mono (fun _ h => ⟨bs.take 8, by simp [hbs]; rfl, h.symm⟩)
      (by fperm hm : (Eq ((bs.take 8).At p) ⋆ _) m_all))
  obtain ⟨v1, hm2⟩ := region_to_cell_bits (w := 64) rfl rfl
    (sep_mono (fun _ h => ⟨bs.drop 8, by simp [hbs]; rfl, h.symm⟩)
      (by fperm hm1 : (Eq ((bs.drop 8).At (p + 8#64)) ⋆ _) m_all))
  clear hm hm1
  have hAt : ∀ val : BitVec 64,
      Eq (({ «in» := val, len := nonceLen } : CRYPTO_IVEC).At p) =
        (cell64 p val ⋆ cell64 (p + 8#64) nonceLen) := by
    intro val
    let v : CRYPTO_IVEC := { «in» := val, len := nonceLen }
    have hbytes : v.toBytes = Int.toBytes 8 val.toInt ++ Int.toBytes 8 nonceLen.toInt := by
      have h1 := CRYPTO_IVEC.slice_in v; have h2 := CRYPTO_IVEC.slice_len v
      have hl := CRYPTO_IVEC.toBytes_length v
      have hsp2 : v.toBytes = v.toBytes.take 8 ++ v.toBytes.drop 8 :=
        (List.take_append_drop 8 _).symm
      rw [hsp2]
      have ht1 : v.toBytes.take 8 = Int.toBytes 8 val.toInt := by simpa [c0ScalarToBytes] using h1
      have ht2 : v.toBytes.drop 8 = Int.toBytes 8 nonceLen.toInt := by
        have := h2; rw [List.take_of_length_le (by rw [List.length_drop, hl]; omega)] at this
        simpa [c0ScalarToBytes] using this
      rw [ht1, ht2]
    dsimp only [CRYPTO_IVEC.At]
    rw [hbytes, Mem.At_append_sep _ _ p (by rw [Int.toBytes_length, Int.toBytes_length]; decide),
      Int.toBytes_length]
    have hc : ∀ (q w : BitVec 64), cell64 q w = Eq ((Int.toBytes 8 w.toInt).At q) := by
      intro q w; funext my; rfl
    rw [hc p val, hc (p + 8#64) nonceLen]
  have hro_any : ∀ (val : BitVec 64) (ma : Mem 64),
      Eq (({ «in» := val, len := nonceLen } : CRYPTO_IVEC).At p) ma → ma.inter ro.mem = ∅ := by
    intro val ma hma; rw [← hma]
    exact mem_inter_empty_iff.mpr fun addr haddr => by
      have hdom : addr ∈ bs.At p := by
        rw [mem_At_iff] at haddr ⊢; rcases haddr with ⟨i, hi, rfl⟩
        exact ⟨i, by rw [hbs]; simpa [CRYPTO_IVEC.toBytes_length] using hi, rfl⟩
      exact mem_inter_empty_iff.mp hro_p addr hdom
  by_cases h0 : nonceLen = 0#64
  · have hult : BitVec.ult 0#64 nonceLen = false := by subst h0; decide
    sym => fsteps; ftactic =>
      refine hk _ (by rw [ite_eq_left h0, hAt]; framecalc)
        (by rw [ite_eq_left h0]; exact hro_any rmPtr)
  · have hposN : 0 < nonceLen.toNat :=
      Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
    have hult : BitVec.ult 0#64 nonceLen = true := by rw [BitVec.ult]; exact decide_eq_true hposN
    sym => fsteps; ftactic =>
      refine hk _ (by rw [ite_eq_right h0, hAt]; framecalc)
        (by rw [ite_eq_right h0]; exact hro_any noncePtr)

private theorem derive_psk_ivec3_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hExpand : Γ.Has "bssl_tls13_hkdf_expand_label" (bsslTls13HkdfExpandLabelSpec ro))
    {h : Tls13Hash} {rmPtr noncePtr nonceLen outPtr outLenPtr mdPtr p_lbl : BitVec 64}
    {mdV : EVP_MD} {rmBs nonceBs : List UInt8}
    {R R_md R_lbl : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hdisj : m0.inter ro.mem = ∅)
    (hrmNz : rmPtr ≠ 0#64) (houtNz : outPtr ≠ 0#64)
    (hmdNz : mdPtr ≠ 0#64) (hnz_lbl : p_lbl ≠ 0#64)
    (ha_lbl : ro.addr lblResumptionSym = some p_lbl)
    (hle255 : ¬ 255 < nonceLen.toNat)
    (hnonceOk : ¬ (nonceLen ≠ 0#64 ∧ noncePtr = 0#64))
    (hrmL : rmBs.length = h.digestLen) (hnonceL : nonceBs.length = nonceLen.toNat)
    (hmdSz : mdV.md_size = BitVec.ofNat 32 h.digestLen)
    (hmdRo : (Eq (mdV.At mdPtr) ⋆ R_md) ro.mem)
    (hro_lbl : (Eq (Ref.PskMtls.labelResumption.At p_lbl) ⋆ R_lbl) ro.mem)
    (hm0 : (region outPtr h.digestLen ⋆ cell64 outLenPtr 0#64 ⋆ R) m0)
    (hbrRm : BytesReadable ro m0 rmPtr rmBs) (hbrNonce : BytesReadable ro m0 noncePtr nonceBs)
    (hQ : ∀ m',
      (Eq ((deriveSessionPsk (pmKdf h) rmBs nonceBs).At outPtr) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R) m' → Q (1#32, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 16 8 (ts := [i32]) (fun p1 d1 =>
        .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p1)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p1, Arg.imm 8#64, ()) } fun a10 =>
            .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a10.fst)
              (.store (t := i64) (Arg.var rmPtr) (Arg.var p1)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p1, Arg.imm 8#64, ()) } fun a1 =>
                  .store (t := i64) (Arg.var (BitVec.ofNat 64 h.digestLen)) (Arg.var a1.fst)
                    (.stackalloc 16 8 (ts := [i32]) (fun p2 d2 =>
                      .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p2)
                        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var p2, Arg.imm 8#64, ()) } fun a20 =>
                          .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a20.fst)
                            (.roAddr lblResumptionSym
                              fun p_ro =>
                              .store (t := i64) (Arg.var p_ro) (Arg.var p2)
                                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var p2, Arg.imm 8#64, ()) } fun a2 =>
                                  .store (t := i64) (Arg.imm 10#64) (Arg.var a2.fst)
                                    (.stackalloc 16 8 (ts := [i32]) (fun p3 d3 =>
                                      .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p3)
                                        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                 args := (Arg.var p3, Arg.imm 8#64, ()) } fun a30 =>
                                          .store (t := i64) (Arg.imm (0#64 : Val i64))
                                            (Arg.var a30.fst)
                                            (.group (sig := [[i64]]) (fun _ => Blocks.cons
                                              (fun np_arg =>
                                                .store (t := i64) (Arg.var np_arg.fst) (Arg.var p3)
                                                  (.let_ { sig := [i64, i64],
                                                           code := OpCode.add i64,
                                                           args := (Arg.var p3, Arg.imm 8#64, ()) }
                                                    fun a3 =>
                                                    .store (t := i64) (Arg.var nonceLen)
                                                      (Arg.var a3.fst)
                                                      (.call "bssl_tls13_hkdf_expand_label"
                                                        (as := [i64, i64, i64, i64, i64, i64])
                                                        (bs := [i32])
                                                        (Arg.var outPtr,
                                                         Arg.var (BitVec.ofNat 64 h.digestLen),
                                                         Arg.var mdPtr, Arg.var p1, Arg.var p2,
                                                         Arg.var p3, ()) fun ok =>
                                                       .let_ { sig := [i32, i32],
                                                               code := OpCode.cmp CmpOp.eq i32
                                                                 Ty.bool rfl,
                                                               args := (Arg.var ok.fst,
                                                                 Arg.imm 1#32, ()) } fun ok1 =>
                                                       .jnz (Arg.var ok1.fst)
                                                         (.store (t := i64)
                                                           (Arg.var (BitVec.ofNat 64 h.digestLen))
                                                           (Arg.var outLenPtr)
                                                           (.jump d3 (Arg.imm 1#32, ())))
                                                         (.jump d3 (Arg.imm 0#32, ())))))
                                              Blocks.nil)
                                              fun Js =>
                                              .let_ { sig := [i64, i64],
                                                      code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                                      args := (Arg.var nonceLen, Arg.imm 0#64, ()) }
                                                fun gt0 =>
                                              .jnz (Arg.var gt0.fst)
                                                (.jump Js.fst (Arg.var noncePtr, ()))
                                                (.jump Js.fst (Arg.var rmPtr, ())))))
                                      (fun r => .jump d2 (Arg.var r.fst, ())))))))
                      (fun r => .jump d1 (Arg.var r.fst, ())))))))
        (fun r => .ret (Arg.var r.fst, ()))) m0 := by
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p1 bs1 _ hbs1 hro1 m1 hm1 d1 hd1 =>
      wpRoInd_store_ivec hbs1 hm1 hro1 fun m1' hm1' hro1' => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p2 bs2 _ hbs2 hro2 m2 hm2 d2 hd2 =>
      wpRoInd_store_ivec_ro ha_lbl hbs2 hm2 hro2 fun m2' hm2' hro2' => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p3 bs3 _ hbs3 hro3 m3 hm3 d3 hd3 =>
      wpRoInd_store_ivec_ternary hbs3 hm3 hro3 fun m3' hm3' hro3' => ?_
  let np : BitVec 64 := if nonceLen = 0#64 then rmPtr else noncePtr
  let sV : CRYPTO_IVEC := { «in» := rmPtr, len := BitVec.ofNat 64 h.digestLen }
  let lV : CRYPTO_IVEC := { «in» := p_lbl, len := 10#64 }
  let nV : CRYPTO_IVEC := { «in» := np, len := nonceLen }
  have hp1Nz : p1 ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hro1
  have hp2Nz : p2 ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hro2
  have hp3Nz : p3 ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hro3
  have hm_all3 : (Eq (sV.At p1) ⋆ Eq (lV.At p2) ⋆ Eq (nV.At p3) ⋆ Eq m0) m3' := by
    have h21 : ((Eq m0 ⋆ Eq (sV.At p1)) ⋆ Eq (lV.At p2)) m2' :=
      sep_mono (fun _ heq => heq ▸ hm1') hm2'
    have h32 : (((Eq m0 ⋆ Eq (sV.At p1)) ⋆ Eq (lV.At p2)) ⋆ Eq (nV.At p3)) m3' :=
      sep_mono (fun _ heq => heq ▸ h21) hm3'
    fperm h32
  have hdisj3 : m3'.inter ro.mem = ∅ := by
    have h1 := inter_ro_empty_of_sep_bytes hdisj hm1' (hro1' _ rfl)
    have h2 := inter_ro_empty_of_sep_bytes h1 hm2' (hro2' _ rfl)
    exact inter_ro_empty_of_sep_bytes h2 hm3' (hro3' _ rfl)
  have hbrN_use := nonce_bytesReadable_sel (rmPtr := rmPtr) hnonceL hbrNonce
  have hbrRm3 : BytesReadable ro m3' rmPtr rmBs :=
    bytesReadable_of_sep_eq_l
      (bytesReadable_of_sep_eq_l (bytesReadable_of_sep_eq_l hbrRm (hro1' _ rfl) hm1')
        (hro2' _ rfl) hm2') (hro3' _ rfl) hm3'
  have hbrN3 : BytesReadable ro m3' np nonceBs :=
    bytesReadable_of_sep_eq_l
      (bytesReadable_of_sep_eq_l (bytesReadable_of_sep_eq_l hbrN_use (hro1' _ rfl) hm1')
        (hro2' _ rfl) hm2') (hro3' _ rfl) hm3'
  have hdlNz : BitVec.ofNat 64 h.digestLen ≠ 0#64 := by cases h <;> decide
  have hdlTo : (BitVec.ofNat 64 h.digestLen).toNat = h.digestLen := by cases h <;> decide
  have hsz32 : BitVec.ofNat 32 h.digestLen = 32#32 ∨ BitVec.ofNat 32 h.digestLen = 48#32 := by
    cases h <;> decide
  have hmdH : (if BitVec.ofNat 32 h.digestLen = 32#32 then Tls13Hash.sha256 else .sha384) = h := by
    cases h <;> decide
  have hnpValid : ¬ (nonceLen ≠ 0#64 ∧ np = 0#64) := by
    rintro ⟨hnl, hnp0⟩; dsimp only [np] at hnp0; rw [ite_eq_right hnl] at hnp0
    exact hnonceOk ⟨hnl, hnp0⟩
  have hlblL : Ref.PskMtls.labelResumption.length = 10 := by decide
  refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
  dsimp only [bsslTls13HkdfExpandLabelSpec, vals, Arg.val]
  rw [ite_eq_right (by intro h0; rcases h0 with h1 | h1 | h1 | h1 | ⟨h1, _⟩
                       · exact hmdNz h1
                       · exact hp1Nz h1
                       · exact hp2Nz h1
                       · exact hp3Nz h1
                       · exact houtNz h1)]
  refine ⟨BitVec.ofNat 32 h.digestLen, loadVal_md_size_ro hmdRo m3' hmdSz hdisj3, ?_⟩
  rw [ite_eq_right (by rintro ⟨h1, h2⟩; rcases hsz32 with ha | hb; exact h1 ha; exact h2 hb), hmdH]
  refine ⟨sV, lV, nV, Eq m0, hm_all3, ?_⟩
  rw [ite_eq_right (by intro h0; rcases h0 with h1 | h1 | h1 | ⟨_, h1⟩ | h1 | ⟨_, h1⟩
                       · rw [hdlTo] at h1; cases h <;> exact absurd h1 (by decide)
                       · dsimp only [lV] at h1; exact absurd h1 (by decide)
                       · exact hle255 h1
                       · exact hnz_lbl h1
                       · exact hnpValid h1
                       · exact hrmNz h1)]
  rw [ite_eq_right hdlNz]
  refine ⟨rmBs, Ref.PskMtls.labelResumption, nonceBs, cell64 outLenPtr 0#64 ⋆ R,
    by rw [hrmL, hdlTo], by dsimp only [lV]; rw [hlblL]; rfl, hnonceL,
    by rw [hrmL]; cases h <;> decide,
    by rw [hdlTo]; have := sep_mono (fun _ heq => heq ▸ hm0)
         (by fperm hm_all3 : (Eq m0 ⋆ _) m3'); fperm this,
    by rw [hrmL]; have hle128 : h.digestLen ≤ 128 := by cases h <;> decide
       rw [ite_eq_left hle128]; exact hbrRm3,
    Or.inr ⟨hdisj3, R_lbl, hro_lbl⟩, hbrN3, fun m4 hm4 => ?_⟩
  sym => fsteps; ftactic =>
    rename_i hm_st
    have hr1 := bytes_At_to_region (CRYPTO_IVEC.toBytes_length sV)
      (by fperm hm_st : (Eq (sV.toBytes.At p1) ⋆ _) _)
    have hr2 := bytes_At_to_region (CRYPTO_IVEC.toBytes_length lV)
      (by fperm hr1 : (Eq (lV.toBytes.At p2) ⋆ _) _)
    have hr3 := bytes_At_to_region (CRYPTO_IVEC.toBytes_length nV)
      (by fperm hr2 : (Eq (nV.toBytes.At p3) ⋆ _) _)
    obtain ⟨mf3, hmf3, hR3⟩ := pop_stack_1
      (by fperm hr3 : (region p3 16 ⋆ (region p2 16 ⋆ (region p1 16 ⋆ _))) _)
    obtain ⟨mf2, hmf2, hR2⟩ := pop_stack_1 hR3
    obtain ⟨mf1, hmf1, hR1⟩ := pop_stack_1 hR2
    exact ⟨mf3, hmf3, by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hd2 (1#32, ()) mf3 ⟨mf2, hmf2, by
        dsimp only [wpRoInd, vals, Arg.val]
        exact hd1 (1#32, ()) mf2 ⟨mf1, hmf1, hQ mf1 (by
          rw [pmKdf_deriveSessionPsk_eq]; rw [hdlTo] at hR1; fperm hR1)⟩⟩⟩

private theorem derive_psk_hlen_group_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hExpand : Γ.Has "bssl_tls13_hkdf_expand_label" (bsslTls13HkdfExpandLabelSpec ro))
    {cid : BitVec 16} {h : Tls13Hash}
    {rmPtr noncePtr nonceLen outPtr outLenPtr mdPtr p_lbl : BitVec 64}
    {mdV : EVP_MD} {rmBs nonceBs : List UInt8}
    {R R_md R_lbl : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hcidH : (if cid.setWidth 32 = 4866#32 then Tls13Hash.sha384 else .sha256) = h)
    (hdisj : m0.inter ro.mem = ∅)
    (hrmNz : rmPtr ≠ 0#64) (houtNz : outPtr ≠ 0#64)
    (hmdNz : mdPtr ≠ 0#64) (hnz_lbl : p_lbl ≠ 0#64)
    (ha_lbl : ro.addr lblResumptionSym = some p_lbl)
    (hle255 : ¬ 255 < nonceLen.toNat)
    (hnonceOk : ¬ (nonceLen ≠ 0#64 ∧ noncePtr = 0#64))
    (hrmL : rmBs.length = h.digestLen) (hnonceL : nonceBs.length = nonceLen.toNat)
    (hmdSz : mdV.md_size = BitVec.ofNat 32 h.digestLen)
    (hmdRo : (Eq (mdV.At mdPtr) ⋆ R_md) ro.mem)
    (hro_lbl : (Eq (Ref.PskMtls.labelResumption.At p_lbl) ⋆ R_lbl) ro.mem)
    (hm0 : (region outPtr h.digestLen ⋆ cell64 outLenPtr 0#64 ⋆ R) m0)
    (hbrRm : BytesReadable ro m0 rmPtr rmBs) (hbrNonce : BytesReadable ro m0 noncePtr nonceBs)
    (hQ : ∀ m',
      (Eq ((deriveSessionPsk (pmKdf h) rmBs nonceBs).At outPtr) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R) m' → Q (1#32, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]]) (fun _ => Blocks.cons (fun hlen_arg =>
        .stackalloc 16 8 (ts := [i32]) (fun p1 d1 =>
          .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p1)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p1, Arg.imm 8#64, ()) } fun a10 =>
              .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a10.fst)
                (.store (t := i64) (Arg.var rmPtr) (Arg.var p1)
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var p1, Arg.imm 8#64, ()) } fun a1 =>
                    .store (t := i64) (Arg.var hlen_arg.fst) (Arg.var a1.fst)
                      (.stackalloc 16 8 (ts := [i32]) (fun p2 d2 =>
                        .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p2)
                          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var p2, Arg.imm 8#64, ()) } fun a20 =>
                            .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a20.fst)
                              (.roAddr lblResumptionSym fun p_ro =>
                                .store (t := i64) (Arg.var p_ro) (Arg.var p2)
                                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var p2, Arg.imm 8#64, ()) } fun a2 =>
                                    .store (t := i64) (Arg.imm 10#64) (Arg.var a2.fst)
                                      (.stackalloc 16 8 (ts := [i32]) (fun p3 d3 =>
                                        .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p3)
                                          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                   args := (Arg.var p3, Arg.imm 8#64, ()) }
                                            fun a30 =>
                                            .store (t := i64) (Arg.imm (0#64 : Val i64))
                                              (Arg.var a30.fst)
                                              (.group (sig := [[i64]]) (fun _ => Blocks.cons
                                                (fun np_arg =>
                                                  .store (t := i64) (Arg.var np_arg.fst)
                                                    (Arg.var p3)
                                                    (.let_ { sig := [i64, i64],
                                                             code := OpCode.add i64,
                                                             args := (Arg.var p3,
                                                               Arg.imm 8#64, ()) }
                                                      fun a3 =>
                                                      .store (t := i64) (Arg.var nonceLen)
                                                        (Arg.var a3.fst)
                                                        (.call "bssl_tls13_hkdf_expand_label"
                                                          (as := [i64, i64, i64, i64, i64, i64])
                                                          (bs := [i32])
                                                          (Arg.var outPtr, Arg.var hlen_arg.fst,
                                                           Arg.var mdPtr, Arg.var p1, Arg.var p2,
                                                           Arg.var p3, ()) fun ok =>
                                                         .let_ { sig := [i32, i32],
                                                                 code := OpCode.cmp CmpOp.eq i32
                                                                   Ty.bool rfl,
                                                                 args := (Arg.var ok.fst,
                                                                   Arg.imm 1#32, ()) } fun ok1 =>
                                                         .jnz (Arg.var ok1.fst)
                                                           (.store (t := i64)
                                                             (Arg.var hlen_arg.fst)
                                                             (Arg.var outLenPtr)
                                                             (.jump d3 (Arg.imm 1#32, ())))
                                                           (.jump d3 (Arg.imm 0#32, ())))))
                                                Blocks.nil)
                                                fun Js =>
                                                .let_ { sig := [i64, i64],
                                                        code := OpCode.cmp CmpOp.ugt i64
                                                          Ty.bool rfl,
                                                        args := (Arg.var nonceLen,
                                                          Arg.imm 0#64, ()) }
                                                  fun gt0 =>
                                                .jnz (Arg.var gt0.fst)
                                                  (.jump Js.fst (Arg.var noncePtr, ()))
                                                  (.jump Js.fst (Arg.var rmPtr, ())))))
                                        (fun r => .jump d2 (Arg.var r.fst, ())))))))
                        (fun r => .jump d1 (Arg.var r.fst, ())))))))
          (fun r => .ret (Arg.var r.fst, ()))) Blocks.nil)
        fun Js =>
        .let_ { sig := [i16], code := OpCode.zext 16 32, args := (Arg.var cid, ()) } fun z =>
        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var z.fst, Arg.imm 4866#32, ()) } fun is384 =>
        .jnz (Arg.var is384.fst)
          (.jump Js.fst (Arg.imm 48#64, ()))
          (.jump Js.fst (Arg.imm 32#64, ()))) m0 := by
  refine FC.Head.wpRoInd_unroll_group fun _ hJ_h => ?_
  cases h with
  | sha256 =>
    have hne : cid.setWidth 32 ≠ 4866#32 := by intro heq; simp [heq] at hcidH
    sym => fstep; fstep; fstep; fstep; ftactic =>
      exact hJ_h _ _ (derive_psk_ivec3_wp (h := .sha256) hNullRo hExpand hdisj hrmNz houtNz
        hmdNz hnz_lbl ha_lbl hle255 hnonceOk hrmL hnonceL hmdSz hmdRo hro_lbl hm0 hbrRm
        hbrNonce hQ)
  | sha384 =>
    have heq : cid.setWidth 32 = 4866#32 := by
      by_cases he : cid.setWidth 32 = 4866#32
      · exact he
      · simp [he] at hcidH
    sym => fstep; fstep; fstep; fstep; ftactic =>
      exact hJ_h _ _ (derive_psk_ivec3_wp (h := .sha384) hNullRo hExpand hdisj hrmNz houtNz
        hmdNz hnz_lbl ha_lbl hle255 hnonceOk hrmL hnonceL hmdSz hmdRo hro_lbl hm0 hbrRm
        hbrNonce hQ)

/-- WP soundness proof for `bssl_tls13_derive_session_psk`. -/
public theorem bssl_tls13_derive_session_psk_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hRo : Tls13PskMtlsRo ro) (hMdRo : EvpMdRo ro)
    (hValid : Γ.Has "pm_valid_cipher" pmValidCipherSpec)
    (hSha256 : Γ.Has "bssl_evp_sha256" (bsslEvpSha256Spec ro))
    (hSha384 : Γ.Has "bssl_evp_sha384" (bsslEvpSha384Spec ro))
    (hExpand : Γ.Has "bssl_tls13_hkdf_expand_label" (bsslTls13HkdfExpandLabelSpec ro)) :
    ∀ a m Q X, bsslTls13DeriveSessionPskSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_derive_session_psk_body a m Q X := by
  rintro ⟨cid, rmPtr, noncePtr, nonceLen, outPtr, outLenPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13DeriveSessionPskSpec, withZeroOutLen] at hPre
  unfold Func.wpRoInd bssl_tls13_derive_session_psk_body
  by_cases hol : outLenPtr = 0#64
  · rw [ite_eq_left hol] at hPre; subst hol
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [pmValidCipherSpec, vals, Arg.val]
        cases hcid : cipherIdToCipher? cid with
        | none =>
          rw [hcid] at hPre; dsimp only at hPre
          rw [ite_eq_right (cipherIdToCipher?_none_ne hcid)]; sym => fsteps
        | some c =>
          rw [hcid] at hPre; dsimp only at hPre
          rw [ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))] at hPre
          have hval : cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
            rcases cipherIdToCipher?_some_cases hcid with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          rw [ite_eq_left hval]
          by_cases hrm : rmPtr = 0#64 <;> (try subst hrm) <;>
          by_cases ho : outPtr = 0#64 <;> (try subst ho) <;> sym => fsteps
  · rw [ite_eq_right hol] at hPre
    rcases hPre with ⟨R_l, hm_l, hK⟩
    obtain ⟨oldL, hmCell⟩ := region_to_cell_bits (w := 64) rfl rfl hm_l
    clear hm_l
    sym =>
      fsteps; ftactic =>
        have hPost := hK _ (by assumption)
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [pmValidCipherSpec, vals, Arg.val]
        cases hcid : cipherIdToCipher? cid with
        | none =>
          rw [hcid] at hPost; dsimp only at hPost
          rw [ite_eq_right (cipherIdToCipher?_none_ne hcid)]; sym => fsteps
        | some c =>
          rw [hcid] at hPost; dsimp only at hPost
          have hcases := cipherIdToCipher?_some_cases hcid
          have hval : cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
            rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          rw [ite_eq_left hval]
          by_cases hbad : rmPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 ∨
              255 < nonceLen.toNat ∨ (nonceLen ≠ 0#64 ∧ noncePtr = 0#64)
          · rw [ite_eq_left hbad] at hPost
            rcases hbad with rfl | rfl | hbad | hgt | ⟨hnlNz, rfl⟩
            · sym => fsteps
            · by_cases hrm : rmPtr = 0#64 <;> (try subst hrm) <;> sym => fsteps
            · exact absurd hbad hol
            · have hgtBv : 255#64 < nonceLen := by
                rw [BitVec.lt_def, show (255#64).toNat = 255 from rfl]; exact hgt
              have hgtB : BitVec.ult 255#64 nonceLen = true := by
                rw [BitVec.ult, show (255#64).toNat = 255 from rfl]; exact decide_eq_true hgt
              by_cases hrm : rmPtr = 0#64 <;> (try subst hrm) <;>
              by_cases ho : outPtr = 0#64 <;> (try subst ho) <;> sym => fsteps
            · have hposN : 0 < nonceLen.toNat :=
                Nat.pos_of_ne_zero fun hz => hnlNz (BitVec.eq_of_toNat_eq (by simpa using hz))
              have hgt0 : 0#64 < nonceLen := by rw [BitVec.lt_def]; exact hposN
              have hgt0B : BitVec.ult 0#64 nonceLen = true := by
                rw [BitVec.ult]; exact decide_eq_true hposN
              by_cases hgt : 255 < nonceLen.toNat
              · have hgtBv : 255#64 < nonceLen := by
                  rw [BitVec.lt_def, show (255#64).toNat = 255 from rfl]; exact hgt
                have hgtB : BitVec.ult 255#64 nonceLen = true := by
                  rw [BitVec.ult, show (255#64).toNat = 255 from rfl]; exact decide_eq_true hgt
                by_cases hrm : rmPtr = 0#64 <;> (try subst hrm) <;>
                by_cases ho : outPtr = 0#64 <;> (try subst ho) <;> sym => fsteps
              · have hleBv : ¬ 255#64 < nonceLen := by
                  rw [BitVec.lt_def, show (255#64).toNat = 255 from rfl]; omega
                have hleB : BitVec.ult 255#64 nonceLen = false := by
                  rw [BitVec.ult, show (255#64).toNat = 255 from rfl]; exact decide_eq_false hgt
                by_cases hrm : rmPtr = 0#64 <;> (try subst hrm) <;>
                by_cases ho : outPtr = 0#64 <;> (try subst ho) <;> sym => fsteps
          · rw [ite_eq_right hbad] at hPost
            rcases not_or.mp hbad with ⟨hrmNz, hr1⟩
            rcases not_or.mp hr1 with ⟨houtNz, hr2⟩
            rcases not_or.mp hr2 with ⟨_, hr3⟩
            rcases not_or.mp hr3 with ⟨hle255, hnonceOk⟩
            rcases hPost with ⟨rmBs, nonceBs, R, hdisj, hrmL, hnonceL, hm0, hbrRm, hbrNonce, hQ⟩
            have hleBv : ¬ 255#64 < nonceLen := by
              rw [BitVec.lt_def, show (255#64).toNat = 255 from rfl]; omega
            have hleB : BitVec.ult 255#64 nonceLen = false := by
              rw [BitVec.ult, show (255#64).toNat = 255 from rfl]; exact decide_eq_false hle255
            obtain ⟨p_lbl, ha_lbl, hnz_lbl, R_lbl, hro_lbl⟩ :=
              Tls13PskMtls.roHasBytes_to_ro_sep hRo.lbl_resumption
                (by decide : (Ref.PskMtls.labelResumption ++ [0]).take
                  Ref.PskMtls.labelResumption.length = Ref.PskMtls.labelResumption) (by decide)
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · obtain ⟨mdPtr, mdV, R_md, hmdAddr, hmdNz, hmdSz, hmdRo⟩ := hMdRo.1
              sym =>
                fsteps
                all_goals
                  ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (hSha256 _ _ _ _ ⟨mdPtr, hmdAddr, ?_⟩)
                    dsimp only [wpRoInd, vals, Arg.val]; apply hJ
                    exact derive_psk_hlen_group_wp (h := .sha256) hNullRo hExpand (by decide)
                      hdisj hrmNz houtNz hmdNz hnz_lbl ha_lbl hle255 hnonceOk hrmL hnonceL
                      hmdSz hmdRo hro_lbl hm0 hbrRm hbrNonce hQ
            · obtain ⟨mdPtr, mdV, R_md, hmdAddr, hmdNz, hmdSz, hmdRo⟩ := hMdRo.2
              sym =>
                fsteps
                all_goals
                  ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (hSha384 _ _ _ _ ⟨mdPtr, hmdAddr, ?_⟩)
                    dsimp only [wpRoInd, vals, Arg.val]; apply hJ
                    exact derive_psk_hlen_group_wp (h := .sha384) hNullRo hExpand (by decide)
                      hdisj hrmNz houtNz hmdNz hnz_lbl ha_lbl hle255 hnonceOk hrmL hnonceL
                      hmdSz hmdRo hro_lbl hm0 hbrRm hbrNonce hQ
            · obtain ⟨mdPtr, mdV, R_md, hmdAddr, hmdNz, hmdSz, hmdRo⟩ := hMdRo.1
              sym =>
                fsteps
                all_goals
                  ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (hSha256 _ _ _ _ ⟨mdPtr, hmdAddr, ?_⟩)
                    dsimp only [wpRoInd, vals, Arg.val]; apply hJ
                    exact derive_psk_hlen_group_wp (h := .sha256) hNullRo hExpand (by decide)
                      hdisj hrmNz houtNz hmdNz hnz_lbl ha_lbl hle255 hnonceOk hrmL hnonceL
                      hmdSz hmdRo hro_lbl hm0 hbrRm hbrNonce hQ

#assert_std3 bssl_tls13_derive_session_psk_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
