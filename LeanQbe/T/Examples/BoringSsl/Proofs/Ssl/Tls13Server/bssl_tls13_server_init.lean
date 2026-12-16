/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FsmChHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_tls13_server_init`
(`Proofs.Ssl.Tls13Server.bssl_tls13_server_init`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private def mkCtxZero (hs' : SSL_HANDSHAKE) : SSL_SERVER_CTX :=
  { hs := hs'
    cred := { cert_der := 0#64, cert_der_len := 0#64,
              priv_seed := c0ArrZero 32, pubkey := c0ArrZero 32 }
    rbio := 0#64, wbio := 0#64, srv_state := 0#32, send_ccs := 0#32
    in_buf := 0#64, in_len := 0#64, in_cap := 0#64 }

private theorem rep_app_zero (a b : Nat) :
    List.replicate a (0 : UInt8) ++ List.replicate b 0 = List.replicate (a + b) 0 := by
  induction a with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem ctx_zero_tail_bytes (hs' : SSL_HANDSHAKE) :
    (mkCtxZero hs').toBytes.drop 2752 = List.replicate 128 0 := by
  have h1 : (mkCtxZero hs').toBytes.drop 2752 =
      ((mkCtxZero hs').cred.toBytes ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
        Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt ++
        Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (0#64 : BitVec 64).toInt) := by
    simp only [SSL_SERVER_CTX.toBytes, mkCtxZero, List.append_assoc]
    rw [List.drop_append_of_le_length (by rw [SSL_HANDSHAKE.toBytes_length]; omega),
      List.drop_eq_nil_of_le (by rw [SSL_HANDSHAKE.toBytes_length]; omega), List.nil_append]
  rw [h1]
  have hz8 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 0 := by decide
  have hz4 : Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 0 := by decide
  have hcred : (mkCtxZero hs').cred.toBytes = List.replicate 80 0 := by
    simp only [BSSL_SERVER_CRED.toBytes, mkCtxZero, c0ArrToBytes_c0ArrZero, hz8, rep_app_zero]
  rw [hcred, hz8, hz4]; simp only [rep_app_zero]

private theorem region2880_split_init (p : BitVec 64) :
    region p 2880 =
      (region p 2752 ⋆ region (p + 2752#64) 8 ⋆ region (p + 2760#64) 8 ⋆
        region (p + 2768#64) 32 ⋆ region (p + 2800#64) 32 ⋆
        region (p + 2832#64) 8 ⋆ region (p + 2840#64) 8 ⋆
        region (p + 2848#64) 4 ⋆ region (p + 2852#64) 4 ⋆
        region (p + 2856#64) 8 ⋆ region (p + 2864#64) 8 ⋆ region (p + 2872#64) 8) := by
  have h := regionList_eq p [2752, 8, 8, 32, 32, 8, 8, 4, 4, 8, 8, 8] (by decide)
  dsimp only [regionList, List.sum_cons, List.sum_nil] at h
  simp only [bv64_add_ofNat_srv, sep_emp] at h
  change (region p 2752 ⋆ (region (p + 2752#64) 8 ⋆ (region (p + 2760#64) 8 ⋆
    (region (p + 2768#64) 32 ⋆ (region (p + 2800#64) 32 ⋆ (region (p + 2832#64) 8 ⋆
    (region (p + 2840#64) 8 ⋆ (region (p + 2848#64) 4 ⋆ (region (p + 2852#64) 4 ⋆
    (region (p + 2856#64) 8 ⋆ (region (p + 2864#64) 8 ⋆ region (p + 2872#64) 8))))))))))) =
    region p 2880 at h
  rw [← h]; funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

private theorem region32_split8_init (p : BitVec 64) :
    region p 32 =
      (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8) := by
  have h := regionList_eq p [8, 8, 8, 8] (by decide)
  dsimp only [regionList, List.sum_cons, List.sum_nil] at h
  simp only [bv64_add_ofNat_srv, sep_emp] at h
  change (region p 8 ⋆ (region (p + 8#64) 8 ⋆ (region (p + 16#64) 8 ⋆ region (p + 24#64) 8))) =
    region p 32 at h
  rw [← h]; funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

private theorem pack_ctxZero_init (p : BitVec 64) (hs' : SSL_HANDSHAKE) {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (Eq (hs'.At p) ⋆ cell64 (p + 2752#64) 0#64 ⋆ cell64 (p + 2760#64) 0#64 ⋆
      Eq ((List.replicate 32 0).At (p + 2768#64)) ⋆ Eq ((List.replicate 32 0).At (p + 2800#64)) ⋆
      cell64 (p + 2832#64) 0#64 ⋆ cell64 (p + 2840#64) 0#64 ⋆
      cell (t := i32) (p + 2848#64) 0#32 ⋆ cell (t := i32) (p + 2852#64) 0#32 ⋆
      cell64 (p + 2856#64) 0#64 ⋆ cell64 (p + 2864#64) 0#64 ⋆
      cell64 (p + 2872#64) 0#64 ⋆ F) m) :
    (Eq ((mkCtxZero hs').At p) ⋆ F) m := by
  rw [ctx_split_hs_fch p (mkCtxZero hs')]
  have hhs : (mkCtxZero hs').hs = hs' := rfl
  rw [hhs, ctx_zero_tail_bytes hs']
  have h08 : cell64 = fun a v => bytes a (Int.toBytes 8 v.toInt) := rfl
  have hz8 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 0 := by decide
  have hz4 : Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 0 := by decide
  have hflat : [List.replicate 8 (0 : UInt8), List.replicate 8 0, List.replicate 32 0,
      List.replicate 32 0, List.replicate 8 0, List.replicate 8 0, List.replicate 4 0,
      List.replicate 4 0, List.replicate 8 0, List.replicate 8 0, List.replicate 8 0].flatten =
      List.replicate 128 0 := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, rep_app_zero]
  have htail := bytesList_eq (p + 2752#64)
    [List.replicate 8 0, List.replicate 8 0, List.replicate 32 0, List.replicate 32 0,
     List.replicate 8 0, List.replicate 8 0, List.replicate 4 0, List.replicate 4 0,
     List.replicate 8 0, List.replicate 8 0, List.replicate 8 0]
    (by rw [hflat, List.length_replicate]; decide)
  rw [hflat] at htail
  dsimp only [bytesList, List.length_replicate] at htail
  simp only [bv64_add_ofNat_srv, sep_emp] at htail
  change (bytes (p + 2752#64) (List.replicate 8 0) ⋆ (bytes (p + 2760#64) (List.replicate 8 0) ⋆
    (bytes (p + 2768#64) (List.replicate 32 0) ⋆ (bytes (p + 2800#64) (List.replicate 32 0) ⋆
    (bytes (p + 2832#64) (List.replicate 8 0) ⋆ (bytes (p + 2840#64) (List.replicate 8 0) ⋆
    (bytes (p + 2848#64) (List.replicate 4 0) ⋆ (bytes (p + 2852#64) (List.replicate 4 0) ⋆
    (bytes (p + 2856#64) (List.replicate 8 0) ⋆ (bytes (p + 2864#64) (List.replicate 8 0) ⋆
    bytes (p + 2872#64) (List.replicate 8 0))))))))))) =
    bytes (p + 2752#64) (List.replicate 128 0) at htail
  change (Eq (hs'.At p) ⋆ bytes (p + 2752#64) (List.replicate 128 0) ⋆ F) m
  rw [← htail]
  rw [cell_i32_eq_bytes, cell_i32_eq_bytes, hz4] at hm
  simp only [h08, hz8] at hm
  framecalc using hm

private theorem cred_load_cert_der (ro : RoState) (credPtr : BitVec 64) (cred : BSSL_SERVER_CRED)
    {P R : Mem 64 → Prop} {m : Mem 64} (hm : (P ⋆ R) m)
    (hbr : BytesReadableDisj ro R m credPtr cred.toBytes) :
    loadVal (roLoadMem ro.mem m) i64 credPtr = some cred.cert_der ∧
    loadVal (roLoadMem ro.mem m) i64 (credPtr + 8#64) = some cred.cert_der_len := by
  have hr := bytesReadable_of_disj hm hbr
  rcases hr with ⟨R1, h1⟩ | ⟨hdisj, R_ro, hro⟩
  · have h0 := loadVal_bits_mem_off ro credPtr cred.toBytes 80 0 64 cred.cert_der R1 m
      (BSSL_SERVER_CRED.toBytes_length cred) (by decide) (by decide)
      (BSSL_SERVER_CRED.slice_cert_der cred) h1
    have h8 := loadVal_bits_mem_off ro credPtr cred.toBytes 80 8 64 cred.cert_der_len R1 m
      (BSSL_SERVER_CRED.toBytes_length cred) (by decide) (by decide)
      (BSSL_SERVER_CRED.slice_cert_der_len cred) h1
    exact ⟨by simpa using h0, by simpa using h8⟩
  · have h0 := loadVal_bits_ro_off ro credPtr cred.toBytes 80 0 64 cred.cert_der R_ro m hdisj
      (BSSL_SERVER_CRED.toBytes_length cred) (by decide) (by decide)
      (BSSL_SERVER_CRED.slice_cert_der cred) hro
    have h8 := loadVal_bits_ro_off ro credPtr cred.toBytes 80 8 64 cred.cert_der_len R_ro m hdisj
      (BSSL_SERVER_CRED.toBytes_length cred) (by decide) (by decide)
      (BSSL_SERVER_CRED.slice_cert_der_len cred) hro
    exact ⟨by simpa using h0, by simpa using h8⟩

private theorem ctx_split_cred_pubkey (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (ctx.At ctxPtr) ⋆ F) m) :
    (region (ctxPtr + 2800#64) 32 ⋆
      Eq ((ctx.toBytes.drop 2832).At (ctxPtr + 2832#64)) ⋆
      Eq ((ctx.toBytes.take 2800).At ctxPtr) ⋆ F) m := by
  have hf := sep_slice_focus ctxPtr ctx.toBytes 2880 2800 32 F m
    (SSL_SERVER_CTX.toBytes_length ctx) (by decide) (by decide) hm
  have hl : ((ctx.toBytes.drop 2800).take 32).length = 32 :=
    List.length_take_of_le (by rw [List.length_drop, SSL_SERVER_CTX.toBytes_length]; decide)
  rw [bv64_add_ofNat_srv] at hf
  framecalc using hf

private theorem ctx_repack_cred_pubkey (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    (pub32 : List UInt8) (hpub : pub32.length = 32) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (pub32.At (ctxPtr + 2800#64)) ⋆
      Eq ((ctx.toBytes.drop 2832).At (ctxPtr + 2832#64)) ⋆
      Eq ((ctx.toBytes.take 2800).At ctxPtr) ⋆ F) m) :
    (Eq ((ctx.set_cred (ctx.cred.set_pubkey
      (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pub32))).At ctxPtr) ⋆ F) m := by
  let pkArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pub32
  have hpkB : c0ArrToBytes (c0ScalarToBytes 1 8) pkArr = pub32 :=
    c0ArrToByteList_fromBytes 32 pub32 hpub
  have hset : ctx.toBytes.take 2800 ++ pub32 ++ ctx.toBytes.drop 2832 =
      (ctx.set_cred (ctx.cred.set_pubkey pkArr)).toBytes := by
    have hc1 := (SSL_SERVER_CTX.set_cred_toBytes ctx (ctx.cred.set_pubkey pkArr)).symm
    have hc2 : (ctx.cred.set_pubkey pkArr).toBytes =
        ctx.cred.toBytes.take 48 ++ c0ArrToBytes (c0ScalarToBytes 1 8) pkArr ++
        ctx.cred.toBytes.drop 80 := (BSSL_SERVER_CRED.set_pubkey_toBytes ctx.cred pkArr).symm
    rw [hc1, hc2, hpkB]
    have hsl := SSL_SERVER_CTX.slice_cred ctx
    have hcl := BSSL_SERVER_CRED.toBytes_length ctx.cred
    have htk : ctx.toBytes.take 2800 = ctx.toBytes.take 2752 ++ ctx.cred.toBytes.take 48 := by
      have h1 : ctx.toBytes.take 2800 =
          ctx.toBytes.take 2752 ++ (ctx.toBytes.drop 2752).take 48 := by
        have h := (List.take_append_drop 2752 (ctx.toBytes.take 2800)).symm
        rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take] at h; exact h
      rw [h1, ← hsl, List.take_take, Nat.min_eq_left (by decide)]
    have hdp : ctx.cred.toBytes.drop 80 = [] := List.drop_eq_nil_of_le (by omega)
    rw [htk, hdp, List.append_nil]; simp only [List.append_assoc]
  exact sep_slice_repack ctxPtr ctx.toBytes pub32
    (ctx.set_cred (ctx.cred.set_pubkey pkArr)).toBytes 2880 2800 32 F m
    (SSL_SERVER_CTX.toBytes_length ctx) hpub (by decide) (by decide) hset
    (by rw [bv64_add_ofNat_srv]; fperm hm)

private theorem ctx_split_cred_priv_seed (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (ctx.At ctxPtr) ⋆ F) m) :
    (region (ctxPtr + 2768#64) 32 ⋆
      Eq ((ctx.toBytes.drop 2800).At (ctxPtr + 2800#64)) ⋆
      Eq ((ctx.toBytes.take 2768).At ctxPtr) ⋆ F) m := by
  have hf := sep_slice_focus ctxPtr ctx.toBytes 2880 2768 32 F m
    (SSL_SERVER_CTX.toBytes_length ctx) (by decide) (by decide) hm
  have hl : ((ctx.toBytes.drop 2768).take 32).length = 32 :=
    List.length_take_of_le (by rw [List.length_drop, SSL_SERVER_CTX.toBytes_length]; decide)
  rw [bv64_add_ofNat_srv] at hf
  framecalc using hf

private theorem ctx_repack_cred_priv_seed (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    (seed : C0Arr (BitVec 8) 32) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((c0ArrToByteList seed).At (ctxPtr + 2768#64)) ⋆
      Eq ((ctx.toBytes.drop 2800).At (ctxPtr + 2800#64)) ⋆
      Eq ((ctx.toBytes.take 2768).At ctxPtr) ⋆ F) m) :
    (Eq ((ctx.set_cred (ctx.cred.set_priv_seed seed)).At ctxPtr) ⋆ F) m := by
  have hset : ctx.toBytes.take 2768 ++ c0ArrToByteList seed ++ ctx.toBytes.drop 2800 =
      (ctx.set_cred (ctx.cred.set_priv_seed seed)).toBytes := by
    have hc1 := (SSL_SERVER_CTX.set_cred_toBytes ctx (ctx.cred.set_priv_seed seed)).symm
    have hc2 : (ctx.cred.set_priv_seed seed).toBytes =
        ctx.cred.toBytes.take 16 ++ c0ArrToBytes (c0ScalarToBytes 1 8) seed ++
        ctx.cred.toBytes.drop 48 := (BSSL_SERVER_CRED.set_priv_seed_toBytes ctx.cred seed).symm
    rw [hc1, hc2]
    have hsl := SSL_SERVER_CTX.slice_cred ctx
    have htk : ctx.toBytes.take 2768 = ctx.toBytes.take 2752 ++ ctx.cred.toBytes.take 16 := by
      have h1 : ctx.toBytes.take 2768 =
          ctx.toBytes.take 2752 ++ (ctx.toBytes.drop 2752).take 16 := by
        have h := (List.take_append_drop 2752 (ctx.toBytes.take 2768)).symm
        rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take] at h; exact h
      rw [h1, ← hsl, List.take_take, Nat.min_eq_left (by decide)]
    have hdp : ctx.toBytes.drop 2800 = ctx.cred.toBytes.drop 48 ++ ctx.toBytes.drop 2832 := by
      rw [← hsl, List.drop_take, List.drop_drop]
      have hsp := (List.take_append_drop 32 (ctx.toBytes.drop 2800)).symm
      rw [List.drop_drop] at hsp; exact hsp
    change ctx.toBytes.take 2768 ++ c0ArrToBytes (c0ScalarToBytes 1 8) seed ++
      ctx.toBytes.drop 2800 = _
    rw [htk, hdp]; simp only [List.append_assoc]
  exact sep_slice_repack ctxPtr ctx.toBytes (c0ArrToByteList seed)
    (ctx.set_cred (ctx.cred.set_priv_seed seed)).toBytes 2880 2768 32 F m
    (SSL_SERVER_CTX.toBytes_length ctx) (c0ArrToByteList_length seed) (by decide) (by decide) hset
    (by rw [bv64_add_ofNat_srv]; fperm hm)

private theorem srvInitCtxBase_eq_steps (hs' : SSL_HANDSHAKE) (hZ : HsZeroedAll hs')
    (trBuf trCap workBuf workCap srvMethodPtr x509Ptr : BitVec 64) :
    let (hb, hcap) := srvInitHsBuf workBuf workCap
    let ctx0 := mkCtxZero hs'
    let hs1 :=
      ((((((((((hs'.set_min_version 0x0304#16).set_max_version 0x0304#16).set_in_handshake
        1#8).set_is_server 1#8).set_selected_group 0x001d#16).set_method
        srvMethodPtr).set_x509_method x509Ptr).set_work_buf workBuf).set_work_cap
        workCap).set_hs_buf hb).set_hs_buf_cap hcap
    (ctx0.set_hs (hs1.set_transcript (transcriptInitVal trBuf trCap))) =
      srvInitCtxBase ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr := by
  dsimp only [srvInitCtxBase, mkCtxZero, transcriptInitVal, hashCtxZero]
  have hzf : hsZeroFrom hs' = hs' :=
    (hsZeroFrom_eq_hsZeroPreservingTranscript hs').trans hZ.symm
  rw [hzf]; rfl

private theorem srvInitCtxOk_eq_steps (ctx0 : SSL_SERVER_CTX)
    (trBuf trCap workBuf workCap srvMethodPtr x509Ptr : BitVec 64)
    (cred : BSSL_SERVER_CRED) (pub32 : List UInt8) :
    let base := srvInitCtxBase ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr
    let c1 := base.set_cred (base.cred.set_pubkey
      (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pub32))
    let c2 := c1.set_cred ((c1.cred.set_cert_der cred.cert_der).set_cert_der_len cred.cert_der_len)
    let c3 := c2.set_cred (c2.cred.set_priv_seed cred.priv_seed)
    (c3.set_srv_state 0#32).set_send_ccs 1#32 =
      srvInitCtxOk ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr cred pub32 := rfl

private theorem ctx_noCarve_eq (hs' : SSL_HANDSHAKE) (hZ : HsZeroedAll hs')
    (srvMethodPtr x509Ptr workBuf workCap : BitVec 64) :
    let hsMeth :=
      ((((((hs'.set_min_version 0x0304#16).set_max_version 0x0304#16).set_in_handshake
        1#8).set_is_server 1#8).set_selected_group 0x001d#16).set_method srvMethodPtr)
    (((((mkCtxZero hsMeth).set_hs_x509_method x509Ptr).set_hs_work_buf workBuf).set_hs_work_cap
      workCap)) =
    ((mkCtxZero hs').set_hs
      (((((hsMeth.set_x509_method x509Ptr).set_work_buf workBuf).set_work_cap
        workCap).set_hs_buf 0#64).set_hs_buf_cap 0#64)) := by
  have hzb : hs'.hs_buf = 0#64 := congrArg SSL_HANDSHAKE.hs_buf hZ
  have hzc : hs'.hs_buf_cap = 0#64 := congrArg SSL_HANDSHAKE.hs_buf_cap hZ
  dsimp only [mkCtxZero]
  cases hs' with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ hb _ hc _ _ _ _ =>
    dsimp only at hzb hzc; subst hzb; subst hzc; rfl

private theorem wpRoInd_with_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hm : P m) (k : ∀ m', P m' → wpRoInd ro Γ Ψ Q X e m') :
    wpRoInd ro Γ Ψ Q X e m := k m hm

private theorem wpRoInd_group1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Tup Cont [[]] → Tup Val [] → Expr Val Cont rs)
    (entry : Tup Cont [[]] → Expr Val Cont rs)
    (h : ∀ (Js : Tup Cont [[]]),
      (∀ m', wpRoInd ro Γ Ψ Q X (body Js ()) m' → Js.fst () m') →
      wpRoInd ro Γ Ψ Q X (entry Js) m) :
    wpRoInd ro Γ Ψ Q X (.group (fun Js => Blocks.cons (body Js) Blocks.nil) entry) m :=
  fun Js hc => h Js fun m' hm' => hc.1 () m' hm'

private theorem same_dom_ctx_reg1 {ctxPtr p0 : BitVec 64} {c : SSL_SERVER_CTX} {mR mA mB : Mem 64}
    (hA : (Eq (c.At ctxPtr) ⋆ Eq mR ⋆ region p0 8) mA)
    (hB : (Eq (c.At ctxPtr) ⋆ Eq mR ⋆ region p0 8) mB) : ∀ k, k ∈ mA ↔ k ∈ mB :=
  sep_same_dom_srv (A1 := Eq (c.At ctxPtr)) (A2 := Eq (c.At ctxPtr))
    (B1 := Eq mR ⋆ region p0 8) (B2 := Eq mR ⋆ region p0 8)
    (fun _ _ h1 h2 => by subst h1; subst h2; intro _; exact Iff.rfl)
    (fun _ _ h1 h2 => sep_same_dom_srv eq_same_dom_srv (fun _ _ => region_same_dom_srv) h1 h2)
    (by fperm hA) (by fperm hB)

private theorem same_dom_ctx_reg2 {ctxPtr p0 p1 : BitVec 64} {c : SSL_SERVER_CTX}
    {mR mA mB : Mem 64}
    (hA : (Eq (c.At ctxPtr) ⋆ Eq mR ⋆ region p0 8 ⋆ region p1 8) mA)
    (hB : (Eq (c.At ctxPtr) ⋆ Eq mR ⋆ region p0 8 ⋆ region p1 8) mB) : ∀ k, k ∈ mA ↔ k ∈ mB :=
  sep_same_dom_srv (A1 := Eq (c.At ctxPtr)) (A2 := Eq (c.At ctxPtr))
    (B1 := Eq mR ⋆ (region p0 8 ⋆ region p1 8)) (B2 := Eq mR ⋆ (region p0 8 ⋆ region p1 8))
    (fun _ _ h1 h2 => by subst h1; subst h2; intro _; exact Iff.rfl)
    (fun _ _ h1 h2 => sep_same_dom_srv eq_same_dom_srv
      (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ => region_same_dom_srv)
        (fun _ _ => region_same_dom_srv) h1 h2) h1 h2)
    (by fperm hA) (by fperm hB)

private theorem same_dom_ctx_reg3 {ctxPtr p0 p1 p2 : BitVec 64} {c : SSL_SERVER_CTX}
    {mR mA mB : Mem 64}
    (hA : (Eq (c.At ctxPtr) ⋆ Eq mR ⋆ region p0 8 ⋆ region p1 8 ⋆ region p2 8) mA)
    (hB : (Eq (c.At ctxPtr) ⋆ Eq mR ⋆ region p0 8 ⋆ region p1 8 ⋆ region p2 8) mB) :
    ∀ k, k ∈ mA ↔ k ∈ mB :=
  sep_same_dom_srv (A1 := Eq (c.At ctxPtr)) (A2 := Eq (c.At ctxPtr))
    (B1 := Eq mR ⋆ (region p0 8 ⋆ (region p1 8 ⋆ region p2 8)))
    (B2 := Eq mR ⋆ (region p0 8 ⋆ (region p1 8 ⋆ region p2 8)))
    (fun _ _ h1 h2 => by subst h1; subst h2; intro _; exact Iff.rfl)
    (fun _ _ h1 h2 => sep_same_dom_srv eq_same_dom_srv
      (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ => region_same_dom_srv)
        (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ => region_same_dom_srv)
          (fun _ _ => region_same_dom_srv) h1 h2) h1 h2) h1 h2)
    (by fperm hA) (by fperm hB)

private theorem same_dom_ctx_with_tail {ctxPtr p0 p1 p2 p3 : BitVec 64}
    {cA cB : SSL_SERVER_CTX} {mR mA mB : Mem 64}
    (hA : (Eq (cA.At ctxPtr) ⋆ region p0 8 ⋆ region p1 8 ⋆ region p2 8 ⋆ region p3 32 ⋆ Eq mR) mA)
    (hB : (Eq (cB.At ctxPtr) ⋆ region p0 8 ⋆ region p1 8 ⋆ region p2 8 ⋆ region p3 32 ⋆ Eq mR) mB) :
    ∀ k, k ∈ mA ↔ k ∈ mB :=
  sep_same_dom_srv (A1 := Eq (cA.At ctxPtr)) (A2 := Eq (cB.At ctxPtr))
    (B1 := region p0 8 ⋆ (region p1 8 ⋆ (region p2 8 ⋆ (region p3 32 ⋆ Eq mR))))
    (B2 := region p0 8 ⋆ (region p1 8 ⋆ (region p2 8 ⋆ (region p3 32 ⋆ Eq mR))))
    (fun _ _ h1 h2 => by
      subst h1; subst h2; exact at_same_dom_of_len_srv (by simp [SSL_SERVER_CTX.toBytes_length]))
    (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ => region_same_dom_srv)
      (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ => region_same_dom_srv)
        (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ => region_same_dom_srv)
          (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ => region_same_dom_srv) eq_same_dom_srv h1 h2)
          h1 h2) h1 h2) h1 h2)
    (by fperm hA) (by fperm hB)

private theorem stackalloc4_ro_and_null {ro : RoState}
    {m mT mA0 mS0 mA1 mS1 mA2 mS2 mA3 mS3 : Mem 64}
    {p0 p1 p2 p3 : BitVec 64} {bs0 bs1 bs2 bs3 : List UInt8}
    (hl0 : bs0.length = 8) (hl1 : bs1.length = 8) (hl2 : bs2.length = 8) (hl3 : bs3.length = 32)
    (hro0 : (bs0.At p0).inter ro.mem = ∅) (hro1 : (bs1.At p1).inter ro.mem = ∅)
    (hro2 : (bs2.At p2).inter ro.mem = ∅) (hro3 : (bs3.At p3).inter ro.mem = ∅)
    (hmA0 : (Eq mT ⋆ bytes p0 bs0) mA0) (hmA1 : (Eq mS0 ⋆ bytes p1 bs1) mA1)
    (hmA2 : (Eq mS1 ⋆ bytes p2 bs2) mA2) (hmA3 : (Eq mS2 ⋆ bytes p3 bs3) mA3)
    (hdomT : ∀ k, k ∈ m ↔ k ∈ mT) (hdom0 : ∀ k, k ∈ mA0 ↔ k ∈ mS0)
    (hdom1 : ∀ k, k ∈ mA1 ↔ k ∈ mS1) (hdom2 : ∀ k, k ∈ mA2 ↔ k ∈ mS2)
    (hdom3 : ∀ k, k ∈ mA3 ↔ k ∈ mS3) :
    (m.inter ro.mem = ∅ → mS3.inter ro.mem = ∅) ∧
    (x509NullReserved ro m →
      p0 ≠ 0#64 ∧ p1 ≠ 0#64 ∧ p2 ≠ 0#64 ∧ p3 ≠ 0#64 ∧ x509NullReserved ro mS3) := by
  constructor
  · intro hdm
    have hdT := mem_inter_ro_of_same_dom_srv hdomT hdm
    obtain ⟨_, _, hu0, _, rfl, h0b⟩ := sep_iff.mp hmA0
    have hdS0 := mem_inter_ro_of_same_dom_srv hdom0
      (by rw [← hu0]; exact inter_union_empty hdT (h0b ▸ hro0))
    obtain ⟨_, _, hu1, _, rfl, h1b⟩ := sep_iff.mp hmA1
    have hdS1 := mem_inter_ro_of_same_dom_srv hdom1
      (by rw [← hu1]; exact inter_union_empty hdS0 (h1b ▸ hro1))
    obtain ⟨_, _, hu2, _, rfl, h2b⟩ := sep_iff.mp hmA2
    have hdS2 := mem_inter_ro_of_same_dom_srv hdom2
      (by rw [← hu2]; exact inter_union_empty hdS1 (h2b ▸ hro2))
    obtain ⟨_, _, hu3, _, rfl, h3b⟩ := sep_iff.mp hmA3
    exact mem_inter_ro_of_same_dom_srv hdom3
      (by rw [← hu3]; exact inter_union_empty hdS2 (h3b ▸ hro3))
  · intro hnr0
    have hnrT : x509NullReserved ro mT := nullReserved_of_same_dom_srv hdomT hnr0
    have hp0 := stackalloc_ne_null_srv hnrT hro0 hmA0 (by omega)
    have hnrS0 := nullReserved_of_same_dom_srv hdom0 (nullReserved_of_sep_eq_srv hnrT hmA0)
    have hp1 := stackalloc_ne_null_srv hnrS0 hro1 hmA1 (by omega)
    have hnrS1 := nullReserved_of_same_dom_srv hdom1 (nullReserved_of_sep_eq_srv hnrS0 hmA1)
    have hp2 := stackalloc_ne_null_srv hnrS1 hro2 hmA2 (by omega)
    have hnrS2 := nullReserved_of_same_dom_srv hdom2 (nullReserved_of_sep_eq_srv hnrS1 hmA2)
    have hp3 := stackalloc_ne_null_srv hnrS2 hro3 hmA3 (by omega)
    have hnrS3 := nullReserved_of_same_dom_srv hdom3 (nullReserved_of_sep_eq_srv hnrS2 hmA3)
    exact ⟨hp0, hp1, hp2, hp3, hnrS3⟩

private theorem srv_init_post_extract (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (ctxPtr trBuf trCap workBuf workCap credPtr srvMethodPtr x509Ptr : BitVec 64)
    (pTbsOff pTbsLen pSigOff pPkLoc : BitVec 64)
    (ctx0 : SSL_SERVER_CTX) (cred : BSSL_SERVER_CRED) (ext : ExtractedEd25519Cert)
    (hpubL : ext.pub32.length = 32) (mR : Mem 64) (m : Mem 64)
    (R : Mem 64 → Prop) (hmR : R mR)
    (hCredBr : BytesReadableDisj ro (Eq mR) m credPtr cred.toBytes)
    (Q : Post [i32]) (Qloc : Post [i32]) (Xloc : XPost) (done0 done1 done2 done3 : Post [i32])
    (hd3 : ∀ mZ, (∃ mA, (Eq mA ⋆ region pPkLoc 32) mZ ∧ done2 (1#32, ()) mA) →
      done3 (1#32, ()) mZ)
    (hd2 : ∀ mA, (∃ mB, (Eq mB ⋆ region pSigOff 8) mA ∧ done1 (1#32, ()) mB) →
      done2 (1#32, ()) mA)
    (hd1 : ∀ mB, (∃ mC, (Eq mC ⋆ region pTbsLen 8) mB ∧ done0 (1#32, ()) mC) →
      done1 (1#32, ()) mB)
    (hd0 : ∀ mC, (∃ mD, (Eq mD ⋆ region pTbsOff 8) mC ∧ Q (1#32, ()) mD) →
      done0 (1#32, ()) mC)
    (hQ : let ctxOk := srvInitCtxOk ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr
            cred ext.pub32
          ∀ m', (Eq (ctxOk.At ctxPtr) ⋆ R) m' → Q (1#32, ()) m')
    (hm : let ctxBase := srvInitCtxBase ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr
          (Eq (ctxBase.At ctxPtr) ⋆
            cell64 pTbsOff (BitVec.ofNat 64 ext.tbsOff) ⋆
            cell64 pTbsLen (BitVec.ofNat 64 ext.tbsLen) ⋆
            cell64 pSigOff (BitVec.ofNat 64 ext.sigOff) ⋆
            Eq (ext.pub32.At pPkLoc) ⋆ Eq mR) m) :
    wpRoInd ro Γ Ψ Qloc Xloc
      (.let_ (Op.mk (.add i64) (Arg.var ctxPtr, Arg.imm 2800#64, ())) fun a0 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 0#32, ())) fun a1 =>
      .let_ (Op.mk (.add i64) (Arg.var a0.fst, Arg.var a1.fst, ())) fun a2 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 0#32, ())) fun a3 =>
      .let_ (Op.mk (.add i64) (Arg.var pPkLoc, Arg.var a3.fst, ())) fun a4 =>
      .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
        (Arg.var a2.fst, Arg.var a4.fst, Arg.imm 32#64, ()) fun _ =>
      .load i64 (Arg.var credPtr) fun a5 =>
      .let_ (Op.mk (.add i64) (Arg.var ctxPtr, Arg.imm 2752#64, ())) fun a6 =>
      .store (t := i64) (Arg.var a5) (Arg.var a6.fst)
      (.let_ (Op.mk (.add i64) (Arg.var credPtr, Arg.imm 8#64, ())) fun a7 =>
      .load i64 (Arg.var a7.fst) fun a8 =>
      .let_ (Op.mk (.add i64) (Arg.var ctxPtr, Arg.imm 2760#64, ())) fun a9 =>
      .store (t := i64) (Arg.var a8) (Arg.var a9.fst)
      (.let_ (Op.mk (.add i64) (Arg.var ctxPtr, Arg.imm 2768#64, ())) fun a10 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 0#32, ())) fun a11 =>
      .let_ (Op.mk (.add i64) (Arg.var a10.fst, Arg.var a11.fst, ())) fun a12 =>
      .let_ (Op.mk (.add i64) (Arg.var credPtr, Arg.imm 16#64, ())) fun a13 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 0#32, ())) fun a14 =>
      .let_ (Op.mk (.add i64) (Arg.var a13.fst, Arg.var a14.fst, ())) fun a15 =>
      .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
        (Arg.var a12.fst, Arg.var a15.fst, Arg.imm 32#64, ()) fun _ =>
      .let_ (Op.mk (.add i64) (Arg.var ctxPtr, Arg.imm 2848#64, ())) fun a16 =>
      .store (t := i32) (Arg.imm 0#32) (Arg.var a16.fst)
      (.let_ (Op.mk (.add i64) (Arg.var ctxPtr, Arg.imm 2852#64, ())) fun a17 =>
      .store (t := i32) (Arg.imm 1#32) (Arg.var a17.fst)
      (.jump done3 (Arg.imm 1#32, ())))))) m := by
  let ctxBase := srvInitCtxBase ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr
  let ctx1 := ctxBase.set_cred (ctxBase.cred.set_pubkey
    (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 ext.pub32))
  let ctx1a := ctx1.set_cred (ctx1.cred.set_cert_der cred.cert_der)
  let ctx2 := ctx1a.set_cred (ctx1a.cred.set_cert_der_len cred.cert_der_len)
  let ctx3 := ctx2.set_cred (ctx2.cred.set_priv_seed cred.priv_seed)
  let ctxOk := srvInitCtxOk ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr cred ext.pub32
  dsimp only at hm hQ
  have hreg0 : (Eq (ctxBase.At ctxPtr) ⋆ region pTbsOff 8 ⋆ region pTbsLen 8 ⋆
      region pSigOff 8 ⋆ region pPkLoc 32 ⋆ Eq mR) m := by framecalc using hm
  have hsp1 := ctx_split_cred_pubkey ctxPtr ctxBase (by fperm hm)
  sym =>
    fsteps_nogrp
    ftactic =>
      let F1 : Mem 64 → Prop :=
        Eq ((ctxBase.toBytes.drop 2832).At (ctxPtr + 2832#64)) ⋆
        Eq ((ctxBase.toBytes.take 2800).At ctxPtr) ⋆
        cell64 pTbsOff (BitVec.ofNat 64 ext.tbsOff) ⋆
        cell64 pTbsLen (BitVec.ofNat 64 ext.tbsLen) ⋆
        cell64 pSigOff (BitVec.ofNat 64 ext.sigOff) ⋆
        Eq (ext.pub32.At pPkLoc) ⋆ Eq mR
      refine ⟨fun _ m1 => (Eq (ext.pub32.At (ctxPtr + 2800#64)) ⋆ F1) m1,
        Xloc, hMemcpy _ m _ Xloc ?_, fun ⟨⟩ m1 hm1 => ?_, fun _ _ _ _ hx => hx⟩
      · dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
        simp only [bv64_signExtend_zero, BitVec.add_zero,
          show (32#64 : BitVec 64).toNat = 32 from rfl]
        right; right
        refine ⟨ext.pub32, F1, hpubL, by fperm hsp1,
          Or.inl fun mr hmr => ⟨Eq ((ctxBase.toBytes.drop 2832).At (ctxPtr + 2832#64)) ⋆
            Eq ((ctxBase.toBytes.take 2800).At ctxPtr) ⋆
            cell64 pTbsOff (BitVec.ofNat 64 ext.tbsOff) ⋆
            cell64 pTbsLen (BitVec.ofNat 64 ext.tbsLen) ⋆
            cell64 pSigOff (BitVec.ofNat 64 ext.sigOff) ⋆ Eq mR,
            by dsimp only [F1] at hmr; fperm hmr⟩,
          fun m' hm' => by fperm hm'⟩
      · dsimp only [F1] at hm1
        have hm1' : (Eq (ctx1.At ctxPtr) ⋆
            cell64 pTbsOff (BitVec.ofNat 64 ext.tbsOff) ⋆
            cell64 pTbsLen (BitVec.ofNat 64 ext.tbsLen) ⋆
            cell64 pSigOff (BitVec.ofNat 64 ext.sigOff) ⋆
            Eq (ext.pub32.At pPkLoc) ⋆ Eq mR) m1 := by
          have h := ctx_repack_cred_pubkey ctxPtr ctxBase ext.pub32 hpubL (by fperm hm1)
          fperm h
        have hdom1 := same_dom_ctx_with_tail (mB := m1) hreg0 (by framecalc using hm1')
        have hCred1 := bytesReadableDisj_mono_m hCredBr (mem_inter_ro_of_same_dom_srv hdom1)
        have ⟨hld0, _⟩ := cred_load_cert_der ro credPtr cred (P := Eq (ctx1.At ctxPtr) ⋆
          cell64 pTbsOff (BitVec.ofNat 64 ext.tbsOff) ⋆
          cell64 pTbsLen (BitVec.ofNat 64 ext.tbsLen) ⋆
          cell64 pSigOff (BitVec.ofNat 64 ext.sigOff) ⋆
          Eq (ext.pub32.At pPkLoc)) (by fperm hm1') hCred1
        refine ⟨cred.cert_der, hld0, ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wpRoInd_with_mem (P := fun m1a =>
                (Eq (ctx1a.At ctxPtr) ⋆
                  cell64 pTbsOff (BitVec.ofNat 64 ext.tbsOff) ⋆
                  cell64 pTbsLen (BitVec.ofNat 64 ext.tbsLen) ⋆
                  cell64 pSigOff (BitVec.ofNat 64 ext.sigOff) ⋆
                  Eq (ext.pub32.At pPkLoc) ⋆ Eq mR) m1a) (by framecalc) fun m1a hm1a => ?_
            have hdom1a := same_dom_ctx_with_tail (mB := m1a) hreg0 (by framecalc using hm1a)
            have hCred1a := bytesReadableDisj_mono_m hCredBr
              (mem_inter_ro_of_same_dom_srv hdom1a)
            have ⟨_, hld8a⟩ := cred_load_cert_der ro credPtr cred
              (P := Eq (ctx1a.At ctxPtr) ⋆
                cell64 pTbsOff (BitVec.ofNat 64 ext.tbsOff) ⋆
                cell64 pTbsLen (BitVec.ofNat 64 ext.tbsLen) ⋆
                cell64 pSigOff (BitVec.ofNat 64 ext.sigOff) ⋆
                Eq (ext.pub32.At pPkLoc)) (by fperm hm1a) hCred1a
            refine ⟨cred.cert_der_len, hld8a, ?_⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wpRoInd_with_mem (P := fun m2 =>
                    (Eq (ctx2.At ctxPtr) ⋆
                      cell64 pTbsOff (BitVec.ofNat 64 ext.tbsOff) ⋆
                      cell64 pTbsLen (BitVec.ofNat 64 ext.tbsLen) ⋆
                      cell64 pSigOff (BitVec.ofNat 64 ext.sigOff) ⋆
                      Eq (ext.pub32.At pPkLoc) ⋆ Eq mR) m2) (by framecalc) fun m2 hm2 => ?_
                let F2 : Mem 64 → Prop :=
                  Eq ((ctx2.toBytes.drop 2800).At (ctxPtr + 2800#64)) ⋆
                  Eq ((ctx2.toBytes.take 2768).At ctxPtr) ⋆
                  cell64 pTbsOff (BitVec.ofNat 64 ext.tbsOff) ⋆
                  cell64 pTbsLen (BitVec.ofNat 64 ext.tbsLen) ⋆
                  cell64 pSigOff (BitVec.ofNat 64 ext.sigOff) ⋆
                  Eq (ext.pub32.At pPkLoc) ⋆ Eq mR
                refine ⟨fun _ m3 =>
                    (Eq ((c0ArrToByteList cred.priv_seed).At (ctxPtr + 2768#64)) ⋆ F2) m3,
                  Xloc, hMemcpy _ m2 _ Xloc ?_, fun ⟨⟩ m3 hm3 => ?_, fun _ _ _ _ hx => hx⟩
                · dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                  simp only [bv64_signExtend_zero, BitVec.add_zero,
                    show (32#64 : BitVec 64).toNat = 32 from rfl]
                  right; right
                  have hdom2 := same_dom_ctx_with_tail (mB := m2) hreg0 (by framecalc using hm2)
                  have hCred2 := bytesReadableDisj_mono_m hCredBr
                    (mem_inter_ro_of_same_dom_srv hdom2)
                  have hSeedBr : BytesReadableDisj ro (Eq mR) m2 (credPtr + 16#64)
                      (c0ArrToByteList cred.priv_seed) := by
                    have hsl := bytesReadableDisj_slice (off := 16) (n := 32)
                      (by rw [BSSL_SERVER_CRED.toBytes_length]; decide)
                      (by rw [BSSL_SERVER_CRED.toBytes_length]; decide) hCred2
                    rw [BSSL_SERVER_CRED.slice_priv_seed cred] at hsl; exact hsl
                  have hsp2 := ctx_split_cred_priv_seed ctxPtr ctx2 (by fperm hm2)
                  have hBrF2 : BytesReadableDisj ro F2 m2 (credPtr + 16#64)
                      (c0ArrToByteList cred.priv_seed) := by
                    rcases hSeedBr with hL | hR
                    · left; intro mr hmr
                      have h1 : (Eq mR ⋆ (Eq ((ctx2.toBytes.drop 2800).At (ctxPtr + 2800#64)) ⋆
                          Eq ((ctx2.toBytes.take 2768).At ctxPtr) ⋆
                          cell64 pTbsOff (BitVec.ofNat 64 ext.tbsOff) ⋆
                          cell64 pTbsLen (BitVec.ofNat 64 ext.tbsLen) ⋆
                          cell64 pSigOff (BitVec.ofNat 64 ext.sigOff) ⋆
                          Eq (ext.pub32.At pPkLoc))) mr := by dsimp only [F2] at hmr; fperm hmr
                      obtain ⟨mr1, mr2, hu, hd, hr1, hr2⟩ := sep_iff.mp h1
                      obtain ⟨R', hR'⟩ := hL mr1 hr1
                      have h2 : ((Eq ((c0ArrToByteList cred.priv_seed).At (credPtr + 16#64)) ⋆
                          R') ⋆ Eq mr2) mr := sep_iff.mpr ⟨mr1, mr2, hu, hd, hR', rfl⟩
                      exact ⟨R' ⋆ Eq mr2, by fperm h2⟩
                    · exact Or.inr hR
                  exact ⟨c0ArrToByteList cred.priv_seed, F2, c0ArrToByteList_length _,
                    by fperm hsp2, hBrF2, fun m' hm' => by fperm hm'⟩
                · dsimp only [F2] at hm3
                  have hm3' : (Eq (ctx3.At ctxPtr) ⋆
                      cell64 pTbsOff (BitVec.ofNat 64 ext.tbsOff) ⋆
                      cell64 pTbsLen (BitVec.ofNat 64 ext.tbsLen) ⋆
                      cell64 pSigOff (BitVec.ofNat 64 ext.sigOff) ⋆
                      Eq (ext.pub32.At pPkLoc) ⋆ Eq mR) m3 := by
                    have h := ctx_repack_cred_priv_seed ctxPtr ctx2 cred.priv_seed (by fperm hm3)
                    fperm h
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      have hEqOk : ((ctx3.set_srv_state 0#32).set_send_ccs 1#32) = ctxOk :=
                        srvInitCtxOk_eq_steps ctx0 trBuf trCap workBuf workCap srvMethodPtr
                          x509Ptr cred ext.pub32
                      exact stackalloc_exit4 (H := Eq (ctxOk.At ctxPtr) ⋆ Eq mR)
                        pTbsOff pTbsLen pSigOff pPkLoc (by rw [← hEqOk]; framecalc) hd2 hd1 hd0
                        fun mD hmD => hQ mD (by
                          obtain ⟨ma, mb, hu, hd, ha, rfl⟩ := sep_iff.mp hmD
                          exact sep_iff.mpr ⟨ma, mR, hu, hd, ha, hmR⟩)

private theorem srv_init_extract_dispatch (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hExtCert : Γ.Has "bssl_x509_extract_ed25519_cert" (bsslX509ExtractEd25519CertSpec ro))
    {ctxPtr p0 p1 p2 p3 : BitVec 64} {ctxBase : SSL_SERVER_CTX} {cred : BSSL_SERVER_CRED}
    {certDer : List UInt8} {m mR mS3 : Mem 64} {Qloc : Post [i32]} {Xloc : XPost}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hregS3 : (Eq (ctxBase.At ctxPtr) ⋆ region p0 8 ⋆ region p1 8 ⋆ region p2 8 ⋆
      region p3 32 ⋆ Eq mR) mS3)
    (hDisjS3 : m.inter ro.mem = ∅ → mS3.inter ro.mem = ∅)
    (hNull4 : x509NullReserved ro m →
      p0 ≠ 0#64 ∧ p1 ≠ 0#64 ∧ p2 ≠ 0#64 ∧ p3 ≠ 0#64 ∧ x509NullReserved ro mS3)
    (hCertInfo : cred.cert_der ≠ 0#64 →
      x509NullReserved ro m ∧ certDer.length = cred.cert_der_len.toNat ∧
      cred.cert_der.toNat + certDer.length < 2 ^ 64)
    (hCertBrEq : cred.cert_der ≠ 0#64 → cred.cert_der_len ≠ 0#64 →
      BytesReadableDisj ro (Eq mR) m cred.cert_der certDer)
    (hK0 : (cred.cert_der = 0#64 ∨ extractEd25519CertFull certDer 2 0 = none) →
      wpRoInd ro Γ Ψ Qloc Xloc (k (0#32, ())) mS3)
    (hK1 : ∀ (ext : ExtractedEd25519Cert) (mE : Mem 64),
      cred.cert_der ≠ 0#64 → extractEd25519CertFull certDer 2 0 = some ext →
      (Eq (ctxBase.At ctxPtr) ⋆ cell64 p0 (BitVec.ofNat 64 ext.tbsOff) ⋆
        cell64 p1 (BitVec.ofNat 64 ext.tbsLen) ⋆ cell64 p2 (BitVec.ofNat 64 ext.sigOff) ⋆
        Eq (ext.pub32.At p3) ⋆ Eq mR) mE →
      wpRoInd ro Γ Ψ Qloc Xloc (k (1#32, ())) mE) :
    wpRoInd ro Γ Ψ Qloc Xloc
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32])
        "bssl_x509_extract_ed25519_cert"
        (Arg.var cred.cert_der, Arg.var cred.cert_der_len, Arg.var p0, Arg.var p1, Arg.var p3,
          Arg.var p2, ()) k) mS3 := by
  by_cases hcd0 : cred.cert_der = 0#64
  · refine ⟨fun r mE => r = (0#32, ()) ∧ mE = mS3, Xloc,
      hExtCert _ mS3 _ Xloc (by
        dsimp only [bsslX509ExtractEd25519CertSpec, vals, Arg.val]
        rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl hcd0))))]; exact ⟨rfl, rfl⟩),
      fun ⟨rc, ⟨⟩⟩ mE ⟨hrc, hmE⟩ => by cases hrc; cases hmE; exact hK0 (Or.inl hcd0),
      fun _ _ _ _ hx => hx⟩
  · obtain ⟨hnr0, hcdL, hcdNw⟩ := hCertInfo hcd0
    obtain ⟨hp0, hp1, hp2, hp3, hnrS3⟩ := hNull4 hnr0
    have hnoNull : ¬ (p0 = 0#64 ∨ p1 = 0#64 ∨ p2 = 0#64 ∨ cred.cert_der = 0#64 ∨ p3 = 0#64) := by
      rintro (rfl | rfl | rfl | h | rfl)
      · exact hp0 rfl
      · exact hp1 rfl
      · exact hp2 rfl
      · exact hcd0 h
      · exact hp3 rfl
    cases hext : extractEd25519CertFull certDer 2 0 with
    | none =>
      have hbrCert : BytesReadable ro mS3 cred.cert_der certDer := by
        by_cases hcl0 : cred.cert_der_len = 0#64
        · have hnil : certDer = [] := List.eq_nil_of_length_eq_zero (by rw [hcdL, hcl0]; rfl)
          rw [hnil]
          exact Or.inl ⟨Eq mS3, by
            change (bytes cred.cert_der [] ⋆ Eq mS3) mS3; rw [bytes_nil_eq_emp, emp_sep]⟩
        · exact bytesReadable_of_disj
            (P := Eq (ctxBase.At ctxPtr) ⋆ region p0 8 ⋆ region p1 8 ⋆ region p2 8 ⋆ region p3 32)
            (by fperm hregS3) (bytesReadableDisj_mono_m (hCertBrEq hcd0 hcl0) hDisjS3)
      refine ⟨fun r mE => r = (0#32, ()) ∧ mE = mS3, Xloc,
        hExtCert _ mS3 _ Xloc (by
          dsimp only [bsslX509ExtractEd25519CertSpec, vals, Arg.val]
          rw [ite_eq_right hnoNull]
          refine ⟨hnrS3, certDer, hcdL, hcdNw, ?_⟩; rw [hext]; exact ⟨hbrCert, rfl, rfl⟩),
        fun ⟨rc, ⟨⟩⟩ mE ⟨hrc, hmE⟩ => by cases hrc; cases hmE; exact hK0 (Or.inr hext),
        fun _ _ _ _ hx => hx⟩
    | some ext =>
      have hclNz : cred.cert_der_len ≠ 0#64 := by
        intro h0
        have hnil : certDer = [] := List.eq_nil_of_length_eq_zero (by rw [hcdL, h0]; rfl)
        rw [hnil] at hext; nomatch hext
      have hCertBrS3 := bytesReadableDisj_mono_m (hCertBrEq hcd0 hclNz) hDisjS3
      refine ⟨fun r mE => r = (1#32, ()) ∧
          (Eq (ctxBase.At ctxPtr) ⋆ cell64 p0 (BitVec.ofNat 64 ext.tbsOff) ⋆
            cell64 p1 (BitVec.ofNat 64 ext.tbsLen) ⋆ cell64 p2 (BitVec.ofNat 64 ext.sigOff) ⋆
            Eq (ext.pub32.At p3) ⋆ Eq mR) mE,
        Xloc, hExtCert _ mS3 _ Xloc (by
          dsimp only [bsslX509ExtractEd25519CertSpec, vals, Arg.val]
          rw [ite_eq_right hnoNull]
          refine ⟨hnrS3, certDer, hcdL, hcdNw, ?_⟩; rw [hext]
          exact ⟨Eq (ctxBase.At ctxPtr) ⋆ Eq mR, by fperm hregS3,
            bytesReadableDisj_to_x509Frame (bytesReadableDisj_weaken_frame hCertBrS3),
            fun m' hm' => ⟨rfl, by fperm hm'⟩⟩),
        fun ⟨rc, ⟨⟩⟩ mE ⟨hrc, hmE⟩ => by cases hrc; exact hK1 ext mE hcd0 hext hmE,
        fun _ _ _ _ hx => hx⟩

set_option maxHeartbeats 400000 in
public theorem bssl_tls13_server_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZeroAll : Γ.Has "bssl_hs_zero_all" bsslHsZeroAllSpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hX509M : Γ.Has "bssl_default_x509_method" (Ssl.SslX509.bsslDefaultX509MethodSpec ro))
    (hTrInit : Γ.Has "bssl_transcript_init" bsslTranscriptInitSpec)
    (hExtCert : Γ.Has "bssl_x509_extract_ed25519_cert" (bsslX509ExtractEd25519CertSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, bsslTls13ServerInitSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_server_init_body xs m Q X := by
  rintro ⟨ctxPtr, trBuf, trCap, workBuf, workCap, credPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13ServerInitSpec] at hPre
  let extPubLen := @extractEd25519CertFull_pub32_length
  dsimp only [Func.wpRoInd, bssl_tls13_server_init_body]
  by_cases hnull : ctxPtr = 0#64 ∨ credPtr = 0#64
  · rw [ite_eq_left hnull] at hPre
    rcases hnull with rfl | rfl
    · sym => fsteps_nogrp
    · by_cases hctx0 : ctxPtr = 0#64
      · subst hctx0; sym => fsteps_nogrp
      · sym => fsteps_nogrp
  · rw [ite_eq_right hnull] at hPre
    have hCtxNN : ctxPtr ≠ 0#64 := fun h => hnull (Or.inl h)
    have hCredNN : credPtr ≠ 0#64 := fun h => hnull (Or.inr h)
    obtain ⟨srvMethodPtr, x509Ptr, cred, certDer, R, hRoSrv, hRoX509, hCertInfo, hm0,
      hCredBr0, hCertBr0, hQ⟩ := hPre
    obtain ⟨mCtx0, mR, hu0, hd0, hReg0, hmR⟩ := sep_iff.mp hm0
    have hmEq0 : (region ctxPtr 2880 ⋆ Eq mR) m := sep_iff.mpr ⟨mCtx0, mR, hu0, hd0, hReg0, rfl⟩
    have hCredBrEq := bytesReadableDisj_of_eq_frame hmR hCredBr0
    have hCertBrEq : cred.cert_der ≠ 0#64 → cred.cert_der_len ≠ 0#64 →
        BytesReadableDisj ro (Eq mR) m cred.cert_der certDer :=
      fun h1 h2 => bytesReadableDisj_of_eq_frame hmR (hCertBr0 h1 h2)
    have hsp0 : (region ctxPtr 2752 ⋆ region (ctxPtr + 2752#64) 8 ⋆
        region (ctxPtr + 2760#64) 8 ⋆ region (ctxPtr + 2768#64) 32 ⋆
        region (ctxPtr + 2800#64) 32 ⋆ region (ctxPtr + 2832#64) 8 ⋆
        region (ctxPtr + 2840#64) 8 ⋆ region (ctxPtr + 2848#64) 4 ⋆
        region (ctxPtr + 2852#64) 4 ⋆ region (ctxPtr + 2856#64) 8 ⋆
        region (ctxPtr + 2864#64) 8 ⋆ region (ctxPtr + 2872#64) 8 ⋆ Eq mR) m := by
      rw [region2880_split_init] at hmEq0; fperm hmEq0
    have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    sym =>
      fsteps_nogrp
      ftactic =>
        refine ⟨fun _ m1 => ∃ hs' : SSL_HANDSHAKE, HsZeroedAll hs' ∧
            (Eq (hs'.At ctxPtr) ⋆ region (ctxPtr + 2752#64) 8 ⋆
              region (ctxPtr + 2760#64) 8 ⋆ region (ctxPtr + 2768#64) 32 ⋆
              region (ctxPtr + 2800#64) 32 ⋆ region (ctxPtr + 2832#64) 8 ⋆
              region (ctxPtr + 2840#64) 8 ⋆ region (ctxPtr + 2848#64) 4 ⋆
              region (ctxPtr + 2852#64) 4 ⋆ region (ctxPtr + 2856#64) 8 ⋆
              region (ctxPtr + 2864#64) 8 ⋆ region (ctxPtr + 2872#64) 8 ⋆ Eq mR) m1,
          X, hZeroAll _ m _ X ?_, fun ⟨⟩ m1 ⟨hs', hZeroed, hm1⟩ => ?_, fun _ _ _ _ hx => hx⟩
        · dsimp only [bsslHsZeroAllSpec, vals, Arg.val]
          right; exact ⟨_, by fperm hsp0, fun hs' m' hZ hm' => ⟨hs', hZ, by fperm hm'⟩⟩
        · sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨fun _ m3 =>
                  (Eq (hs'.At ctxPtr) ⋆ cell64 (ctxPtr + 2752#64) 0#64 ⋆
                    cell64 (ctxPtr + 2760#64) 0#64 ⋆
                    Eq ((List.replicate 32 0).At (ctxPtr + 2768#64)) ⋆
                    region (ctxPtr + 2800#64) 32 ⋆ region (ctxPtr + 2832#64) 8 ⋆
                    region (ctxPtr + 2840#64) 8 ⋆ region (ctxPtr + 2848#64) 4 ⋆
                    region (ctxPtr + 2852#64) 4 ⋆ region (ctxPtr + 2856#64) 8 ⋆
                    region (ctxPtr + 2864#64) 8 ⋆ region (ctxPtr + 2872#64) 8 ⋆ Eq mR) m3,
                X, hMemzero _ _ _ X (by
                  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                  simp only [hSext0, BitVec.add_zero]
                  exact ⟨_, by framecalc, fun m' hm' => by framecalc using hm'⟩),
                fun ⟨⟩ m3 hm3 => ?_, fun _ _ _ _ hx => hx⟩
              dsimp only at hm3
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine ⟨fun _ m4 =>
                      (Eq (hs'.At ctxPtr) ⋆ cell64 (ctxPtr + 2752#64) 0#64 ⋆
                        cell64 (ctxPtr + 2760#64) 0#64 ⋆
                        Eq ((List.replicate 32 0).At (ctxPtr + 2768#64)) ⋆
                        Eq ((List.replicate 32 0).At (ctxPtr + 2800#64)) ⋆
                        region (ctxPtr + 2832#64) 8 ⋆ region (ctxPtr + 2840#64) 8 ⋆
                        region (ctxPtr + 2848#64) 4 ⋆ region (ctxPtr + 2852#64) 4 ⋆
                        region (ctxPtr + 2856#64) 8 ⋆ region (ctxPtr + 2864#64) 8 ⋆
                        region (ctxPtr + 2872#64) 8 ⋆ Eq mR) m4,
                    X, hMemzero _ _ _ X (by
                      dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                      simp only [hSext0, BitVec.add_zero]
                      exact ⟨_, by framecalc, fun m' hm' => by framecalc using hm'⟩),
                    fun ⟨⟩ m4 hm4 => ?_, fun _ _ _ _ hx => hx⟩
                  dsimp only at hm4
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let hsMeth :=
                        ((((((hs'.set_min_version 0x0304#16).set_max_version
                          0x0304#16).set_in_handshake 1#8).set_is_server
                          1#8).set_selected_group 0x001d#16).set_method srvMethodPtr)
                      refine ⟨fun r m7 => r = (x509Ptr, ()) ∧
                          (Eq ((mkCtxZero hsMeth).At ctxPtr) ⋆ Eq mR) m7, X,
                        hX509M _ _ _ X ⟨x509Ptr, hRoX509,
                          ⟨rfl, pack_ctxZero_init ctxPtr hsMeth (by framecalc)⟩⟩,
                        fun ⟨xp, ⟨⟩⟩ m7 ⟨hxp, hm7⟩ => ?_, fun _ _ _ _ hx => hx⟩
                      cases hxp
                      let ctx0 := mkCtxZero hs'
                      let ctxBase := srvInitCtxBase ctx0 trBuf trCap workBuf workCap
                        srvMethodPtr x509Ptr
                      let hsPreTr :=
                        ((((hsMeth.set_x509_method x509Ptr).set_work_buf
                          workBuf).set_work_cap workCap).set_hs_buf
                          (srvInitHsBuf workBuf workCap).1).set_hs_buf_cap
                          (srvInitHsBuf workBuf workCap).2
                      let ctxCarved := ctx0.set_hs hsPreTr
                      let ctxPreCarve :=
                        (((mkCtxZero hsMeth).set_hs_x509_method x509Ptr).set_hs_work_buf
                          workBuf).set_hs_work_cap workCap
                      have hEqNoCarve := ctx_noCarve_eq hs' hZeroed srvMethodPtr x509Ptr workBuf
                        workCap
                      sym =>
                        fstep; fstep; fstep; fstep; fstep; fstep
                        ftactic =>
                          intro Js hc
                          have hJoin : ∀ mJ, (Eq (ctxCarved.At ctxPtr) ⋆ Eq mR) mJ →
                              Js.fst () mJ := by
                            intro mJ hmJ
                            apply hc.1 () mJ
                            have hspTr := ctx_split_tr_fch ctxPtr ctxCarved hmJ
                            sym =>
                              fsteps_straight
                              ftactic =>
                                refine ⟨fun r mT => r = (1#32, ()) ∧
                                    (Eq ((transcriptInitVal trBuf trCap).At (ctxPtr + 48#64)) ⋆
                                      Eq ((ctxCarved.hs.toBytes.drop 296).At
                                        (ctxPtr + 296#64)) ⋆
                                      Eq ((ctxCarved.hs.toBytes.take 48).At ctxPtr) ⋆
                                      Eq ((ctxCarved.toBytes.drop 2752).At
                                        (ctxPtr + 2752#64)) ⋆ Eq mR) mT,
                                  X, hTrInit _ mJ _ X ?_,
                                  fun ⟨trRc, ⟨⟩⟩ mT ⟨htrRc, hmT⟩ => ?_,
                                  fun _ _ _ _ hx => hx⟩
                                · dsimp only [bsslTranscriptInitSpec, vals, Arg.val, lift2]
                                  have htrL : ctxCarved.hs.transcript.toBytes.length = 248 :=
                                    SSL_TRANSCRIPT.toBytes_length _
                                  exact ⟨Eq ((ctxCarved.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
                                      Eq ((ctxCarved.hs.toBytes.take 48).At ctxPtr) ⋆
                                      Eq ((ctxCarved.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
                                      Eq mR,
                                    by framecalc using hspTr,
                                    fun m' hm' => ⟨rfl, by fperm hm'⟩⟩
                                · cases htrRc
                                  have hmBase : (Eq (ctxBase.At ctxPtr) ⋆ Eq mR) mT := by
                                    have hrep := ctx_repack_tr_fch ctxPtr ctxCarved
                                      (transcriptInitVal trBuf trCap) hmT
                                    have hEqB : ctxCarved.set_hs
                                        (ctxCarved.hs.set_transcript
                                          (transcriptInitVal trBuf trCap)) = ctxBase := by
                                      dsimp only [ctxCarved, hsPreTr, hsMeth, ctxBase, ctx0]
                                      exact srvInitCtxBase_eq_steps hs' hZeroed trBuf trCap
                                        workBuf workCap srvMethodPtr x509Ptr
                                    rwa [hEqB] at hrep
                                  have hdomT : ∀ k, k ∈ m ↔ k ∈ mT :=
                                    sep_same_dom_srv
                                      (fun a1 a2 h1 h2 => region_same_dom_srv h1
                                        ⟨ctxBase.toBytes, SSL_SERVER_CTX.toBytes_length _,
                                          h2.symm⟩)
                                      eq_same_dom_srv hmEq0 hmBase
                                  sym =>
                                    fstep; fstep
                                    ftactic =>
                                      refine ⟨by unfold StackAllocOk; decide,
                                        fun p0 bs0 _ hl0 hro0 mA0 hmA0 done0 hd0 => ?_⟩
                                      have hmA0' : (Eq (ctxBase.At ctxPtr) ⋆ Eq mR ⋆
                                          region p0 8) mA0 := by
                                        have h := sep_of_eq_m hmBase hmA0; framecalc using h
                                      sym =>
                                        fstep
                                        ftactic =>
                                          refine wpRoInd_with_mem (P := fun mS0 =>
                                              (Eq (ctxBase.At ctxPtr) ⋆ Eq mR ⋆
                                                cell64 p0 0#64) mS0)
                                            (by framecalc) fun mS0 hmS0 => ?_
                                          have hdom0 := same_dom_ctx_reg1 (mB := mS0) hmA0'
                                            (by framecalc using hmS0)
                                          refine ⟨by unfold StackAllocOk; decide,
                                            fun p1 bs1 _ hl1 hro1 mA1 hmA1 done1 hd1 => ?_⟩
                                          have hmA1' : (Eq (ctxBase.At ctxPtr) ⋆ Eq mR ⋆
                                              cell64 p0 0#64 ⋆ region p1 8) mA1 := by
                                            have h := sep_of_eq_m hmS0 hmA1; framecalc using h
                                          sym =>
                                            fstep
                                            ftactic =>
                                              refine wpRoInd_with_mem (P := fun mS1 =>
                                                  (Eq (ctxBase.At ctxPtr) ⋆ Eq mR ⋆
                                                    cell64 p0 0#64 ⋆ cell64 p1 0#64) mS1)
                                                (by framecalc) fun mS1 hmS1 => ?_
                                              have hdom1 := same_dom_ctx_reg2 (mA := mA1)
                                                (mB := mS1) (by framecalc using hmA1')
                                                (by framecalc using hmS1)
                                              refine ⟨by unfold StackAllocOk; decide,
                                                fun p2 bs2 _ hl2 hro2 mA2 hmA2 done2 hd2 => ?_⟩
                                              have hmA2' : (Eq (ctxBase.At ctxPtr) ⋆ Eq mR ⋆
                                                  cell64 p0 0#64 ⋆ cell64 p1 0#64 ⋆
                                                  region p2 8) mA2 := by
                                                have h := sep_of_eq_m hmS1 hmA2; framecalc using h
                                              sym =>
                                                fstep; fstep; fstep; fstep
                                                ftactic =>
                                                  simp only [hSext0, BitVec.zero_mul,
                                                    BitVec.add_zero]
                                                fstep; fstep; fstep; fstep
                                                ftactic =>
                                                  simp only [hSext0, BitVec.zero_mul,
                                                    BitVec.add_zero]
                                                fstep; fstep; fstep; fstep
                                                ftactic =>
                                                  simp only [hSext0, BitVec.zero_mul,
                                                    BitVec.add_zero]
                                                fstep
                                                ftactic =>
                                                  refine wpRoInd_with_mem (P := fun mS2 =>
                                                      (Eq (ctxBase.At ctxPtr) ⋆ Eq mR ⋆
                                                        cell64 p0 0#64 ⋆ cell64 p1 0#64 ⋆
                                                        cell64 p2 0#64) mS2)
                                                    (by framecalc) fun mS2 hmS2 => ?_
                                                  have hdom2 := same_dom_ctx_reg3 (mA := mA2)
                                                    (mB := mS2) (by framecalc using hmA2')
                                                    (by framecalc using hmS2)
                                                  refine ⟨by unfold StackAllocOk; decide,
                                                    fun p3 bs3 _ hl3 hro3 mA3 hmA3 done3 hd3 => ?_⟩
                                                  have hreg3 : (Eq (ctxBase.At ctxPtr) ⋆
                                                      region p0 8 ⋆ region p1 8 ⋆ region p2 8 ⋆
                                                      region p3 32 ⋆ Eq mR) mA3 := by
                                                    have h := sep_of_eq_m hmS2 hmA3
                                                    framecalc using h
                                                  have hmA3_sp : (Eq (ctxBase.At ctxPtr) ⋆ Eq mR ⋆
                                                      cell64 p0 0#64 ⋆ cell64 p1 0#64 ⋆
                                                      cell64 p2 0#64 ⋆ region p3 8 ⋆
                                                      region (p3 + 8#64) 8 ⋆ region (p3 + 16#64) 8 ⋆
                                                      region (p3 + 24#64) 8) mA3 := by
                                                    have h := sep_of_eq_m hmS2 hmA3
                                                    have h1 : (Eq (ctxBase.At ctxPtr) ⋆ Eq mR ⋆
                                                        cell64 p0 0#64 ⋆ cell64 p1 0#64 ⋆
                                                        cell64 p2 0#64 ⋆ region p3 32) mA3 := by
                                                      framecalc using h
                                                    rw [region32_split8_init] at h1; fperm h1
                                                  sym =>
                                                    fstep; fstep; fstep; fstep; fstep; fstep; fstep
                                                    ftactic =>
                                                      refine wpRoInd_with_mem (P := fun mS3 =>
                                                          (Eq (ctxBase.At ctxPtr) ⋆ Eq mR ⋆
                                                            cell64 p0 0#64 ⋆ cell64 p1 0#64 ⋆
                                                            cell64 p2 0#64 ⋆ cell64 p3 0#64 ⋆
                                                            cell64 (p3 + 8#64) 0#64 ⋆
                                                            cell64 (p3 + 16#64) 0#64 ⋆
                                                            cell64 (p3 + 24#64) 0#64) mS3)
                                                        (by framecalc) fun mS3 hmS3 => ?_
                                                      have hregS3 : (Eq (ctxBase.At ctxPtr) ⋆
                                                          region p0 8 ⋆ region p1 8 ⋆ region p2 8 ⋆
                                                          region p3 32 ⋆ Eq mR) mS3 := by
                                                        rw [region32_split8_init]
                                                        framecalc using hmS3
                                                      have ⟨hDisjS3, hNull4⟩ :=
                                                        stackalloc4_ro_and_null hl0 hl1 hl2 hl3
                                                          hro0 hro1 hro2 hro3 hmA0 hmA1 hmA2 hmA3
                                                          hdomT hdom0 hdom1 hdom2
                                                          (same_dom_ctx_with_tail hreg3 hregS3)
                                                      have hCredS3 := bytesReadableDisj_mono_m
                                                        hCredBrEq hDisjS3
                                                      have ⟨hld0, hld8⟩ := cred_load_cert_der ro
                                                        credPtr cred
                                                        (P := Eq (ctxBase.At ctxPtr) ⋆
                                                          region p0 8 ⋆ region p1 8 ⋆
                                                          region p2 8 ⋆ region p3 32)
                                                        (by fperm hregS3) hCredS3
                                                      refine ⟨cred.cert_der, hld0, ?_⟩
                                                      sym =>
                                                        fstep
                                                        ftactic =>
                                                          refine ⟨cred.cert_der_len, hld8, ?_⟩
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              simp only [hSext0, BitVec.zero_mul,
                                                                BitVec.add_zero]
                                                              refine srv_init_extract_dispatch ro Γ
                                                                Ψ hExtCert hregS3 hDisjS3 hNull4
                                                                hCertInfo hCertBrEq ?_ ?_
                                                              · intro _
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  tactic =>
                                                                    exact stackalloc_exit4
                                                                      (H := Eq (ctxBase.At ctxPtr) ⋆
                                                                        Eq mR) p0 p1 p2 p3
                                                                      (by fperm hregS3)
                                                                      (fun mA hA =>
                                                                        hd2 (0#32, ()) mA hA)
                                                                      (fun mB hB =>
                                                                        hd1 (0#32, ()) mB hB)
                                                                      (fun mC hC =>
                                                                        hd0 (0#32, ()) mC hC)
                                                                      fun mD hmD =>
                                                                        (hQ 0#32 ctx0 mD
                                                                          (Or.inl rfl)
                                                                          (fun _ => rfl)).1 rfl (by
                                                                          obtain ⟨ma, mb, hu, hd,
                                                                            ha, rfl⟩ :=
                                                                            sep_iff.mp hmD
                                                                          exact sep_iff.mpr
                                                                            ⟨ma, mR, hu, hd, ha,
                                                                              hmR⟩)
                                                              · intro ext mE hcd0 hext hmE
                                                                have hpubL := extPubLen hext
                                                                have hdom3E :=
                                                                  same_dom_ctx_with_tail (mB := mE)
                                                                    hregS3 (by framecalc using hmE)
                                                                have hCredE :=
                                                                  bytesReadableDisj_mono_m hCredS3
                                                                    (mem_inter_ro_of_same_dom_srv
                                                                      hdom3E)
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  ftactic =>
                                                                    exact srv_init_post_extract ro Γ
                                                                      Ψ hMemcpy ctxPtr trBuf trCap
                                                                      workBuf workCap credPtr
                                                                      srvMethodPtr x509Ptr p0 p1 p2
                                                                      p3 ctx0 cred ext hpubL mR mE R
                                                                      hmR hCredE Q _ _ done0 done1
                                                                      done2 done3
                                                                      (fun mZ hZ =>
                                                                        hd3 (1#32, ()) mZ hZ)
                                                                      (fun mA hA =>
                                                                        hd2 (1#32, ()) mA hA)
                                                                      (fun mB hB =>
                                                                        hd1 (1#32, ()) mB hB)
                                                                      (fun mC hC =>
                                                                        hd0 (1#32, ()) mC hC)
                                                                      (fun m' hm' =>
                                                                        (hQ 1#32 ctx0 m'
                                                                          (Or.inr rfl)
                                                                          (fun h => by
                                                                            rcases h with h | h
                                                                            · exact absurd h hcd0
                                                                            · rw [h] at hext
                                                                              nomatch hext)).2
                                                                          rfl ext hext hm')
                                                                      hmE
                          intro Js_1 hc1
                          have hsh1 : (workCap >>>
                              ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)) =
                              workCap >>> 1 := by
                            rw [show (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 from
                              by decide]
                          have hJoin1 : ¬ (workBuf ≠ 0#64 ∧ 34000 ≤ workCap.toNat) →
                              ∀ mJ1, (Eq (ctxPreCarve.At ctxPtr) ⋆ Eq mR) mJ1 →
                                Js_1.fst () mJ1 := by
                            intro hnot1 mJ1 hmJ1
                            apply hc1.1 () mJ1
                            apply wpRoInd_group1; intro Js_2 hc2
                            have hJoin2 : ∀ mJ2, (Eq (ctxCarved.At ctxPtr) ⋆ Eq mR) mJ2 →
                                Js_2.fst () mJ2 := fun mJ2 hmJ2 => hc2 mJ2 (hJoin mJ2 hmJ2)
                            sym =>
                              fsteps_nogrp
                              all_goals
                                ftactic =>
                                  refine hJoin2 _ ?_
                                  dsimp only [ctxCarved, hsPreTr]
                                  first
                                  | (have hc2v : srvInitHsBuf workBuf workCap =
                                        (workBuf + (workCap >>> 1), workCap - (workCap >>> 1)) := by
                                      simp only [srvInitHsBuf, hnot1, ↓reduceIte]
                                      rw [ite_eq_left ⟨‹_›, ‹_›⟩]
                                     rw [hc2v, ← hsh1]; framecalc)
                                  | (have hc3v : srvInitHsBuf workBuf workCap = (0#64, 0#64) := by
                                      simp only [srvInitHsBuf, hnot1, ↓reduceIte]
                                      split
                                      · exfalso; grind
                                      · rfl
                                     rw [hc3v, ← hEqNoCarve]; framecalc)
                          sym =>
                            fsteps_nogrp
                            all_goals
                              ftactic =>
                                first
                                | (refine hJoin _ ?_
                                   have hc1v : srvInitHsBuf workBuf workCap =
                                       (workBuf + 16896#64, workCap - 16896#64) := by
                                     simp only [srvInitHsBuf]; rw [ite_eq_left ⟨‹_›, ‹_›⟩]
                                   dsimp only [ctxCarved, hsPreTr]; rw [hc1v]; framecalc)
                                | (refine hJoin1 (by grind) _ (by framecalc))

#assert_std3 bssl_tls13_server_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
