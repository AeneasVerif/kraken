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
import LeanQbe.T.Logic.C0StepRules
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
# WP Soundness Proof for `bssl_tls13_fail_closed`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem hs_memzero_arr_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hs hs' : SSL_HANDSHAKE} {hsPtr ptr : BitVec 64} {off n : Nat}
    {arr : C0Arr (BitVec 8) n} {R : Mem 64 → Prop} {m : Mem 64}
    {e : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hfit : off + n ≤ 2752) (hslice : (hs.toBytes.drop off).take n = c0ArrToByteList arr)
    (hset : hs.toBytes.take off ++ c0ArrToByteList (c0ArrZero n) ++ hs.toBytes.drop (off + n) =
      hs'.toBytes)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hptr : ptr = hsPtr + BitVec.ofNat 64 off)
    (hk : ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (e ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
        (Arg.var ptr, Arg.imm (BitVec.ofNat 64 n), ()) e) m := by
  have hn_to : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfoc := hs_focus_field hfit hslice hm
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨hsFieldFrame hs hsPtr off n R,
    by rw [hptr, hn_to]; exact bytes_At_to_region (c0ArrToByteList_length arr) hfoc,
    fun m' hm' => ?_⟩
  rw [hptr, hn_to, show List.replicate n (0 : UInt8) = c0ArrToByteList (c0ArrZero n) from
    (c0ArrToBytes_c0ArrZero n).symm] at hm'
  exact hk m' (hs_repack_field (c0ArrToByteList_length _) hfit hset hm')

private theorem hs_zero_step_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hs hs' : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off n : Nat}
    {arr : C0Arr (BitVec 8) n} {R : Mem 64 → Prop} {m : Mem 64}
    {e : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hfit : off + n ≤ 2752) (hslice : (hs.toBytes.drop off).take n = c0ArrToByteList arr)
    (hset : hs.toBytes.take off ++ c0ArrToByteList (c0ArrZero n) ++ hs.toBytes.drop (off + n) =
      hs'.toBytes)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hk : ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (e ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hsPtr, Arg.imm (BitVec.ofNat 64 off), ()) } fun p1 =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun s0 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p1.fst, Arg.var s0.fst, ()) } fun p2 =>
       .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
         (Arg.var p2.fst, Arg.imm (BitVec.ofNat 64 n), ()) e) m := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  exact hs_memzero_arr_wp hMemzero hfit hslice hset hm
    (by rw [bv64_signExtend_zero, BitVec.add_zero]) hk

private theorem tr_memzero_hash_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {tr : SSL_TRANSCRIPT} {trPtr ptr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {e : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hm : (Eq (tr.At trPtr) ⋆ R) m) (hptr : ptr = trPtr + 40#64)
    (hk : ∀ m', (Eq (({ tr with hash := { _bytes := 0#1664 } } : SSL_TRANSCRIPT).At trPtr) ⋆ R) m' →
      wpRoInd ro Γ Ψ Q X (e ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
        (Arg.var ptr, Arg.imm 208#64, ()) e) m := by
  have hf := bytes_slice_focus (SSL_TRANSCRIPT.toBytes_length tr) (off := 40) (n := 208)
    (by decide) (by decide) hm
  rw [SSL_TRANSCRIPT.slice_hash tr] at hf
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨Eq ((tr.toBytes.take 40).At trPtr) ⋆
      Eq ((tr.toBytes.drop (40 + 208)).At (trPtr + 40#64 + 208#64)) ⋆ R, ?_, fun m' hm' => ?_⟩
  · rw [hptr, show (208#64 : BitVec 64).toNat = 208 from rfl]
    exact bytes_At_to_region (n := 208) (bssl_hash_ctx_u.toBytes_length tr.hash) hf
  · rw [hptr, show (208#64 : BitVec 64).toNat = 208 from rfl, ← hashCtxZero_toBytes] at hm'
    have hrep := bytes_slice_repack (SSL_TRANSCRIPT.toBytes_length tr) (off := 40) (n := 208)
      (bssl_hash_ctx_u.toBytes_length { _bytes := 0#1664 }) (by decide) (by decide) hm'
    rw [SSL_TRANSCRIPT.set_hash_toBytes tr { _bytes := 0#1664 }] at hrep
    exact hk m' hrep

private theorem tr_hash_zero_step_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {tr : SSL_TRANSCRIPT} {hsPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {e : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hm : (Eq (tr.At (hsPtr + 48#64)) ⋆ R) m)
    (hk : ∀ m', (Eq (({ tr with hash := { _bytes := 0#1664 } } : SSL_TRANSCRIPT).At
        (hsPtr + 48#64)) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (e ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hsPtr, Arg.imm 88#64, ()) } fun p1 =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun s0 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p1.fst, Arg.var s0.fst, ()) } fun p2 =>
       .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
         (Arg.var p2.fst, Arg.imm 208#64, ()) e) m := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  exact tr_memzero_hash_wp hMemzero hm
    (by rw [bv64_signExtend_zero, BitVec.add_zero, BitVec.add_assoc]; rfl) hk

private theorem replace_hs_buf_disj_ro {hs hs' : SSL_HANDSHAKE} {hsPtr bufPtr : BitVec 64}
    {buf0 buf1 : List UInt8} {m m' m_R roMem : Mem 64}
    (hdisj : m.inter roMem = ∅) (hlenB : buf0.length = buf1.length)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (buf0.At bufPtr) ⋆ Eq m_R) m)
    (hm' : (Eq (hs'.At hsPtr) ⋆ Eq (buf1.At bufPtr) ⋆ Eq m_R) m') :
    m'.inter roMem = ∅ := by
  obtain ⟨m12, _, hu, _, h12, rfl⟩ := sep_iff.mp hm
  obtain ⟨_, _, hu12, _, rfl, rfl⟩ := sep_iff.mp h12
  obtain ⟨m12', _, hu', _, h12', rfl⟩ := sep_iff.mp hm'
  obtain ⟨_, _, hu12', _, rfl, rfl⟩ := sep_iff.mp h12'
  have hhs1 : (hs.At hsPtr).inter roMem = ∅ := mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k
      (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl (hu12 ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hk))))
  have hbuf1 : (buf0.At bufPtr).inter roMem = ∅ := mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k
      (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl (hu12 ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))))
  have hhs2 : (hs'.At hsPtr).inter roMem = ∅ :=
    bytes_inter_ro_same_len (bs2 := hs'.toBytes) hhs1
      (by rw [SSL_HANDSHAKE.toBytes_length, SSL_HANDSHAKE.toBytes_length])
  have hbuf2 := bytes_inter_ro_same_len hbuf1 hlenB
  exact mem_inter_empty_iff.mpr fun k hk => by
    rw [← hu'] at hk
    rcases ExtHashMap.mem_union_iff.mp hk with h12k | hrk
    · rw [← hu12'] at h12k
      rcases ExtHashMap.mem_union_iff.mp h12k with hk1 | hk2
      · exact mem_inter_empty_iff.mp hhs2 k hk1
      · exact mem_inter_empty_iff.mp hbuf2 k hk2
    · exact mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hrk))

/-- WP soundness proof for `bssl_tls13_fail_closed` against `bsslTls13FailClosedSpec ro`. -/
public theorem bssl_tls13_fail_closed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hAeadClean : Γ.Has "bssl_aead_ctx_cleanup" (bsslAeadCtxCleanupSpec ro)) :
    ∀ a m Q X, bsslTls13FailClosedSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_fail_closed_body a m Q X := by
  rintro ⟨hsPtr, alert, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTls13FailClosedSpec] at hspec
  unfold Func.wpRoInd bssl_tls13_fail_closed_body
  by_cases hnull : hsPtr = 0#64
  · subst hnull; rw [ite_eq_left rfl] at hspec; sym => fsteps
  rw [ite_eq_right hnull] at hspec
  rcases hspec with ⟨hs, R, hRaRo, hWaRo, hbuf_ite⟩
  let hasBuf := hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  obtain ⟨m_R, hm0, hRmR, hdisj_pres⟩ :
      ∃ m_R : Mem 64,
        (Eq (hs.At hsPtr) ⋆
          (if hasBuf then region hs.transcript.buffer hs.transcript.buffer_len.toNat else emp) ⋆
          Eq m_R) m ∧
        R m_R ∧
        (∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64), m.inter ro.mem = ∅ →
          (Eq (hs'.At hsPtr) ⋆
            (if hasBuf then
              Eq ((List.replicate hs.transcript.buffer_len.toNat 0).At hs.transcript.buffer)
             else emp) ⋆ Eq m_R) m' → m'.inter ro.mem = ∅) := by
    by_cases hb : hasBuf
    · have hb' : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 := hb
      rw [ite_eq_left hb'] at hbuf_ite
      obtain ⟨m_R, hm_s, hRmR⟩ := sep_eq_rem_intro
        (by fperm hbuf_ite.1 :
          ((Eq (hs.At hsPtr) ⋆ region hs.transcript.buffer hs.transcript.buffer_len.toNat) ⋆ R) m)
      refine ⟨m_R, by simp only [hb, ↓reduceIte]; fperm hm_s, hRmR, fun hs' m' hd hm' => ?_⟩
      simp only [hb, ↓reduceIte] at hm'
      obtain ⟨m12, _, hu, hd12, h12, rfl⟩ := sep_iff.mp hm_s
      obtain ⟨_, _, hu12, hd_hb, rfl, ⟨bs0', hbs0', rfl⟩⟩ := sep_iff.mp h12
      have hm_b0 : (Eq (hs.At hsPtr) ⋆ Eq (bs0'.At hs.transcript.buffer) ⋆ Eq m_R) m :=
        sep_iff.mpr ⟨m12, m_R, hu, hd12, sep_iff.mpr ⟨_, _, hu12, hd_hb, rfl, rfl⟩, rfl⟩
      exact replace_hs_buf_disj_ro hd (hbs0'.trans List.length_replicate.symm) hm_b0 hm'
    · have hb' : ¬ (hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64) := hb
      rw [ite_eq_right hb'] at hbuf_ite
      obtain ⟨m_R, hm_s, hRmR⟩ := sep_eq_rem_intro hbuf_ite.1
      refine ⟨m_R, by simp only [hb, ↓reduceIte, sep_emp]; exact hm_s, hRmR,
        fun hs' m' hd hm' => ?_⟩
      simp only [hb, ↓reduceIte, sep_emp] at hm'
      exact hs_replace_disj_ro hd hm_s hm'
  let R_buf : Mem 64 → Prop :=
    (if hasBuf then region hs.transcript.buffer hs.transcript.buffer_len.toNat else emp) ⋆ Eq m_R
  have hm0' : (Eq (hs.At hsPtr) ⋆ R_buf) m := by dsimp only [R_buf]; fperm hm0
  clear hm0
  sym =>
    fsteps; ftactic =>
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_secret _)
        (SSL_HANDSHAKE.set_secret_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_early_traffic_secret _)
        (SSL_HANDSHAKE.set_early_traffic_secret_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_client_handshake_secret _)
        (SSL_HANDSHAKE.set_client_handshake_secret_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_server_handshake_secret _)
        (SSL_HANDSHAKE.set_server_handshake_secret_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_client_traffic_secret_0 _)
        (SSL_HANDSHAKE.set_client_traffic_secret_0_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_server_traffic_secret_0 _)
        (SSL_HANDSHAKE.set_server_traffic_secret_0_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_exporter_secret _)
        (SSL_HANDSHAKE.set_exporter_secret_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_resumption_master_secret _)
        (SSL_HANDSHAKE.set_resumption_master_secret_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_read_traffic_secret _)
        (SSL_HANDSHAKE.set_read_traffic_secret_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_write_traffic_secret _)
        (SSL_HANDSHAKE.set_write_traffic_secret_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_expected_verify_data _)
        (SSL_HANDSHAKE.set_expected_verify_data_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_ecdhe_private _)
        (SSL_HANDSHAKE.set_ecdhe_private_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_ecdhe_public _)
        (SSL_HANDSHAKE.set_ecdhe_public_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_ecdhe_shared _)
        (SSL_HANDSHAKE.set_ecdhe_shared_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_peer_pubkey _)
        (SSL_HANDSHAKE.set_peer_pubkey_toBytes _ _) ‹_› fun _ _ => ?_
      refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_hrr_cookie _)
        (SSL_HANDSHAKE.set_hrr_cookie_toBytes _ _) ‹_› fun _ _ => ?_
      sym =>
        fsteps; ftactic =>
          refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_ecdhe_public_p256 _)
            (SSL_HANDSHAKE.set_ecdhe_public_p256_toBytes _ _) ‹_› fun _ _ => ?_
          refine hs_zero_step_wp hMemzero (by decide) (SSL_HANDSHAKE.slice_peer_ecdhe_p256 _)
            (SSL_HANDSHAKE.set_peer_ecdhe_p256_toBytes _ _) ‹_› fun _ _ => ?_
          let hs_p : SSL_HANDSHAKE :=
            { hsFailClosed hs alert with
              transcript := hs.transcript, read_aead := hs.read_aead, write_aead := hs.write_aead }
          have hfoc_tr := hs_focus_field (hs := hs_p) (off := 48) (n := 248) (by decide)
            (SSL_HANDSHAKE.slice_transcript hs_p) ‹_›
          refine tr_hash_zero_step_wp hMemzero hfoc_tr fun m_th hm_th => ?_
          refine FC.Head.wpRoInd_unroll_group fun Js hJs => ?_
          let R_fin : Mem 64 → Prop :=
            (if hasBuf then
              Eq ((List.replicate hs.transcript.buffer_len.toNat 0).At hs.transcript.buffer)
             else emp) ⋆ Eq m_R
          have finish_after_buf : ∀ {m_b : Mem 64},
              (Eq (({ hs.transcript with hash := { _bytes := 0#1664 } } : SSL_TRANSCRIPT).At
                  (hsPtr + 48#64)) ⋆ hsFieldFrame hs_p hsPtr 48 248 R_fin) m_b →
              (∀ mf, (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ R_fin) mf → Q () mf) →
              True ∧ Js () m_b := by
            intro m_b hm_b hQ_fin
            refine ⟨trivial, ?_⟩
            apply hJs
            sym =>
              fsteps; ftactic =>
                refine focus_wp_mem fun m_tr2 hm_tr2_eq => ?_
                have hm_tr2 : (Eq (({ hs.transcript with
                    hash := { _bytes := 0#1664 }, buffer_len := 0#64, md := 0#64,
                    error := 1#32 } : SSL_TRANSCRIPT).At (hsPtr + 48#64)) ⋆
                    hsFieldFrame hs_p hsPtr 48 248 R_fin) m_tr2 := by
                  rw [hm_tr2_eq]; framecalc
                have hrep_tr := hs_repack_field (SSL_TRANSCRIPT.toBytes_length _) (by decide)
                  (SSL_HANDSHAKE.set_transcript_toBytes _ _) hm_tr2
                have hfoc_ra := hs_focus_field (off := 296) (n := 608) (by decide)
                  (SSL_HANDSHAKE.slice_read_aead _) hrep_tr
                refine FC.Head.head_wpRoInd_call rfl (hAeadClean _ _ _ _ ?_)
                dsimp only [bsslAeadCtxCleanupSpec, vals, Arg.val]
                refine ⟨hs.read_aead, _, hfoc_ra, fun hne => ?_, fun m_ra hm_ra => ?_⟩
                · obtain ⟨hd, hv⟩ := hRaRo hne
                  exact ⟨hdisj_pres _ m_tr2 hd
                    (by dsimp only [R_fin] at hrep_tr; fperm hrep_tr), hv⟩
                · rw [show (296 : BitVec 64) = 296#64 from rfl] at hm_ra
                  have hrep_ra := hs_repack_field (SSL_AEAD_CTX.toBytes_length _)
                    (by decide) (SSL_HANDSHAKE.set_read_aead_toBytes _ _) hm_ra
                  sym =>
                    fsteps; ftactic =>
                      have hfoc_wa := hs_focus_field (off := 904) (n := 608) (by decide)
                        (SSL_HANDSHAKE.slice_write_aead _) hrep_ra
                      refine FC.Head.head_wpRoInd_call rfl (hAeadClean _ _ _ _ ?_)
                      dsimp only [bsslAeadCtxCleanupSpec, vals, Arg.val]
                      refine ⟨hs.write_aead, _, hfoc_wa, fun hne => ?_, fun m_wa hm_wa => ?_⟩
                      · obtain ⟨hd, hv⟩ := hWaRo hne
                        exact ⟨hdisj_pres _ m_ra hd
                          (by dsimp only [R_fin] at hrep_ra; fperm hrep_ra),
                          hv⟩
                      · rw [show (904 : BitVec 64) = 904#64 from rfl] at hm_wa
                        have hrep_wa := hs_repack_field (SSL_AEAD_CTX.toBytes_length _)
                          (by decide) (SSL_HANDSHAKE.set_write_aead_toBytes _ _) hm_wa
                        sym => fsteps; tactic => exact hrep_wa
          clear hJs
          by_cases hb : hasBuf
          · have hb' : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 := hb
            rw [ite_eq_left hb'] at hbuf_ite
            dsimp only [R_buf] at hm_th; simp only [hb, ↓reduceIte] at hm_th
            have hbnz : hs.transcript.buffer ≠ 0#64 := hb.1
            have hblpos : 0#64 < hs.transcript.buffer_len := by
              rw [BitVec.lt_def]; exact Nat.pos_of_ne_zero fun h => hb.2 (BitVec.eq_of_toNat_eq h)
            sym =>
              fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                refine ⟨_, by fperm [hsFieldFrame] hm_th, fun m_bz hm_bz => ?_⟩
                sym =>
                  fsteps; ftactic =>
                    refine (finish_after_buf (by
                      dsimp only [R_fin]; simp only [hb, ↓reduceIte]
                      fperm [hsFieldFrame] hm_bz) fun mf hmf => ?_).2
                    dsimp only [R_fin] at hmf; simp only [hb, ↓reduceIte] at hmf
                    have hmfR := sep_mono_r (fun _ heq => heq ▸ hRmR)
                      (by fperm hmf : ((Eq ((hsFailClosed hs alert).At hsPtr) ⋆
                        Eq ((List.replicate hs.transcript.buffer_len.toNat 0).At
                          hs.transcript.buffer)) ⋆ Eq m_R) mf)
                    exact hbuf_ite.2 mf (by fperm hmfR)
          · have hb' : ¬ (hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64) := hb
            rw [ite_eq_right hb'] at hbuf_ite
            dsimp only [R_buf] at hm_th; simp only [hb, ↓reduceIte] at hm_th
            have hQ_nb : ∀ mf, (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ R_fin) mf → Q () mf := by
              intro mf hmf
              dsimp only [R_fin] at hmf; simp only [hb, ↓reduceIte] at hmf
              rw [emp_sep] at hmf
              exact hbuf_ite.2 mf (sep_eq_rem_elim hmf hRmR)
            by_cases hbnz : hs.transcript.buffer = 0#64
            · sym => fsteps; ftactic =>
                exact (finish_after_buf
                  (by dsimp only [R_fin]; simp only [hb, ↓reduceIte]; exact hm_th) hQ_nb).2
            · have hbl0 : hs.transcript.buffer_len = 0#64 :=
                Classical.byContradiction fun h => hb ⟨hbnz, h⟩
              sym => fsteps; ftactic =>
                exact (finish_after_buf
                  (by dsimp only [R_fin]; simp only [hb, ↓reduceIte]; exact hm_th) hQ_nb).2

#assert_std3 bssl_tls13_fail_closed_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
