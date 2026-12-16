/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
import LeanQbe.T.Logic.Rules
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
# Shared Wire Framing & Record Helpers (`Proofs.Ssl.HandshakeClient.WireHelpers`)

Reusable FrameCalc V2.9 helpers shared across `cw_run_hs_msgs`, `bssl_tls13_client_recv_record`,
and `bssl_tls13_client_feed_bytes`:
1. Domain-preservation, `ro.mem` disjointness, and `tlsBothNullReserved` propagation lemmas.
2. Universal `bssl_tls13_fail_emit` call combinators (`wpRoInd_hs_fail_emit_call`,
   `wpRoInd_hs_fail_emit_gen`).
3. `hs->method->set_write_state` call combinator (`wpRoInd_hs_set_write_state`).
4. Buffer compaction step lemma, `splitHsMsgs` / `splitTlsRecords` fuel-irrelevance and stepping
   lemmas, `ClientWorkMem` / `ClientWorkWf` invariance, and `bsslOpenOutcome` bounds.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Domain, Disjointness, & `tlsBothNullReserved` Lemmas -/

public theorem wire_mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, not_and]

public theorem wire_union_inter_empty_iff {a b c : Mem 64} :
    (a.union b).inter c = ∅ ↔ a.inter c = ∅ ∧ b.inter c = ∅ := by
  simp only [wire_mem_inter_empty_iff, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  exact ⟨fun h => ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩,
    fun ⟨ha, hb⟩ k hk => hk.elim (ha k) (hb k)⟩

public theorem wire_mem_At_mem_of_same_len {p : BitVec 64} {a b : List UInt8}
    (hlen : a.length = b.length) {k : BitVec 64} (hk : k ∈ a.At p) : k ∈ b.At p := by
  rw [mem_At_iff] at hk ⊢; rcases hk with ⟨i, hi, rfl⟩; exact ⟨i, hlen ▸ hi, rfl⟩

public theorem wire_mem_At_inter_empty_of_same_len {p : BitVec 64} {a b : List UInt8}
    {roM : Mem 64} (hlen : a.length = b.length) (h : (a.At p).inter roM = ∅) :
    (b.At p).inter roM = ∅ := by
  rw [wire_mem_inter_empty_iff] at h ⊢
  intro k hk; exact h k (wire_mem_At_mem_of_same_len hlen.symm hk)

public theorem wire_sep_inter_empty_1 {roM m1 m2 mR : Mem 64} {p : BitVec 64}
    {a1 a2 : List UInt8} (h1 : a1.length = a2.length) (hd : m1.inter roM = ∅)
    (hm1 : (Eq (a1.At p) ⋆ Eq mR) m1) (hm2 : (Eq (a2.At p) ⋆ Eq mR) m2) :
    m2.inter roM = ∅ := by
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hm1
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp hm2
  rw [← hu1, wire_union_inter_empty_iff] at hd
  rw [← hu2, wire_union_inter_empty_iff]
  exact ⟨wire_mem_At_inter_empty_of_same_len h1 hd.1, hd.2⟩

public theorem wire_sep_inter_empty_2 {roM m1 m2 mR : Mem 64} {p1 p2 : BitVec 64}
    {a1 a2 b1 b2 : List UInt8} (h1 : a1.length = a2.length) (h2 : b1.length = b2.length)
    (hd : m1.inter roM = ∅)
    (hm1 : (Eq (a1.At p1) ⋆ Eq (b1.At p2) ⋆ Eq mR) m1)
    (hm2 : (Eq (a2.At p1) ⋆ Eq (b2.At p2) ⋆ Eq mR) m2) : m2.inter roM = ∅ := by
  obtain ⟨m12, _, hu1, _, h12, rfl⟩ := sep_iff.mp hm1
  obtain ⟨_, _, hu12, _, rfl, rfl⟩ := sep_iff.mp h12
  obtain ⟨n12, _, hu2, _, h22, rfl⟩ := sep_iff.mp hm2
  obtain ⟨_, _, hu22, _, rfl, rfl⟩ := sep_iff.mp h22
  rw [← hu1, ← hu12, wire_union_inter_empty_iff, wire_union_inter_empty_iff] at hd
  rw [← hu2, ← hu22, wire_union_inter_empty_iff, wire_union_inter_empty_iff]
  exact ⟨⟨wire_mem_At_inter_empty_of_same_len h1 hd.1.1,
    wire_mem_At_inter_empty_of_same_len h2 hd.1.2⟩, hd.2⟩

public theorem wire_nullReserved_of_sep_eq_l {ro : RoState} {m0 m1 : Mem 64} {P : Mem 64 → Prop}
    (hnr : tlsBothNullReserved ro m0) (hm : (Eq m0 ⋆ P) m1) : tlsBothNullReserved ro m1 := by
  rcases hnr with hm0 | hro0
  · left; rcases sep_iff.mp hm with ⟨_, _, hu, _, rfl, _⟩
    exact hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hm0)
  · exact Or.inr hro0

public theorem wire_nullReserved_of_same_dom {ro : RoState} {m1 m2 : Mem 64}
    (hdom : ∀ k, k ∈ m1 → k ∈ m2) (hnr : tlsBothNullReserved ro m1) :
    tlsBothNullReserved ro m2 :=
  hnr.elim (fun h => Or.inl (hdom 0#64 h)) Or.inr

public theorem wire_nullReserved_of_sep_1 {ro : RoState} {m1 m2 mR : Mem 64} {p : BitVec 64}
    {a1 a2 : List UInt8} (h1 : a1.length = a2.length) (hnr : tlsBothNullReserved ro m1)
    (hm1 : (Eq (a1.At p) ⋆ Eq mR) m1) (hm2 : (Eq (a2.At p) ⋆ Eq mR) m2) :
    tlsBothNullReserved ro m2 := by
  refine wire_nullReserved_of_same_dom (fun k hk => ?_) hnr
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hm1
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp hm2
  rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
  rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  exact hk.elim (fun ha => Or.inl (wire_mem_At_mem_of_same_len h1 ha)) Or.inr

public theorem wire_nullReserved_of_sep_2 {ro : RoState} {m1 m2 mR : Mem 64} {p1 p2 : BitVec 64}
    {a1 a2 b1 b2 : List UInt8} (h1 : a1.length = a2.length) (h2 : b1.length = b2.length)
    (hnr : tlsBothNullReserved ro m1)
    (hm1 : (Eq (a1.At p1) ⋆ Eq (b1.At p2) ⋆ Eq mR) m1)
    (hm2 : (Eq (a2.At p1) ⋆ Eq (b2.At p2) ⋆ Eq mR) m2) : tlsBothNullReserved ro m2 := by
  refine wire_nullReserved_of_same_dom (fun k hk => ?_) hnr
  obtain ⟨m12, _, hu1, _, h12, rfl⟩ := sep_iff.mp hm1
  obtain ⟨_, _, hu12, _, rfl, rfl⟩ := sep_iff.mp h12
  obtain ⟨n12, _, hu2, _, h22, rfl⟩ := sep_iff.mp hm2
  obtain ⟨_, _, hu22, _, rfl, rfl⟩ := sep_iff.mp h22
  rw [← hu1, ← hu12, ExtHashMap.union_eq, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff] at hk
  rw [← hu2, ← hu22, ExtHashMap.union_eq, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
  rcases hk with (ha | hb) | hr
  · exact Or.inl (Or.inl (wire_mem_At_mem_of_same_len h1 ha))
  · exact Or.inl (Or.inr (wire_mem_At_mem_of_same_len h2 hb))
  · exact Or.inr hr

public theorem wire_stackalloc_ptr_ne_zero {ro : RoState} {m mAll : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hpos : 0 < bs.length) (hnr : tlsBothNullReserved ro m)
    (hro : (bs.At p).inter ro.mem = ∅) (hall : (Eq m ⋆ bytes p bs) mAll) : p ≠ 0#64 := by
  intro hp0; subst hp0
  have h0in : (0#64 : BitVec 64) ∈ bs.At 0#64 := by
    rw [mem_At_iff]; exact ⟨0, hpos, by simp⟩
  rcases hnr with hm0 | hro0
  · rcases sep_iff.mp hall with ⟨_, _, _, hdisj, rfl, rfl⟩
    exact wire_mem_inter_empty_iff.mp hdisj 0#64 hm0 h0in
  · exact wire_mem_inter_empty_iff.mp hro 0#64 h0in hro0

public theorem wire_outPtr6_ne_zero {outPtr : BitVec 64} {outCap : Nat}
    (hnn : outPtr ≠ 0#64) (h32 : 32 ≤ outCap) (hnoWrap : outPtr.toNat + outCap < 2 ^ 64) :
    outPtr + 6#64 ≠ 0#64 := by
  intro hz; have h1 := congrArg BitVec.toNat hz
  have hpos : 0 < outPtr.toNat := Nat.pos_of_ne_zero fun h => hnn (BitVec.eq_of_toNat_eq h)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 6 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1
  simp at h1

public theorem wire_hs_ptr_off_ne_zero {hsPtr : BitVec 64} {off : Nat}
    (hV : HsPtrValid hsPtr) (hOff : off ≤ 2752) : hsPtr + BitVec.ofNat 64 off ≠ 0#64 := by
  intro hz; have h1 := congrArg BitVec.toNat hz; have h2 := hV.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : hsPtr.toNat + off < 2 ^ 64)] at h1
  have hnn : hsPtr.toNat ≠ 0 := fun h0 => hV.1 (BitVec.eq_of_toNat_eq h0)
  simp at h1; omega

/-! ## 2. Universal `bssl_tls13_fail_emit` Bridge Combinators -/

private theorem alert_byte_eq (alert : BitVec 32) :
    UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32)) = UInt8.ofNat (alert.toNat % 256) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [UInt8.toBitVec_ofBitVec, UInt8.ofNat,
    BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 255 < 2 ^ 32),
    show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem plain_alert_eq (alert : BitVec 32) :
    plainFatalAlertRecord alert = plainFatalAlertBytes alert := by
  simp only [plainFatalAlertRecord, plainFatalAlertBytes, alert_byte_eq]

private theorem failEmit_seal_ok {ro : RoState} {hs : SSL_HANDSHAKE} {alert : BitVec 32}
    {wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)}
    (hMatch : SslAeadMatches ro hs.write_aead wrAead?)
    (hAeadNz : hs.write_aead.ctx.aead ≠ 0#64)
    (hSeqOk : hs.write_aead.seq ≠ 0xffffffffffffffff#64) :
    ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (sealedAl : List UInt8),
      wrAead? = some (c, keys) ∧
      SslAeadCtxInv ro hs.write_aead c keys (UInt64.ofBitVec hs.write_aead.seq) ∧
      tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
        [2, UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32))] 21 0 = .ok sealedAl ∧
      sealedAl.length = 24 := by
  cases wrAead? with
  | none => exact absurd hMatch hAeadNz
  | some ck =>
    rcases ck with ⟨c, keys⟩
    have hSeqNe : (UInt64.ofBitVec hs.write_aead.seq == UInt64.ofNat (2 ^ 64 - 1)) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; apply hSeqOk
      exact congrArg UInt64.toBitVec heq
    refine ⟨c, keys, tls13RecordSeal c keys (UInt64.ofBitVec hs.write_aead.seq)
      [2, UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32))] 21 0, rfl, hMatch.1, ?_, ?_⟩
    · unfold tlsRecordSealBssl
      simp only [hSeqNe, Bool.false_eq_true, ↓reduceIte, tls13MaxInnerPlainLen]
      rfl
    · unfold tls13RecordSeal
      rw [List.length_append, tls13RecordAad_length, tls13AeadSeal_length,
        tls13PackInnerPlaintext_length]
      rfl

private theorem failEmit_seal_err_of_max {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {alert : BitVec 32} {seq : BitVec 64} (hmax : seq = 0xffffffffffffffff#64) :
    tlsRecordSealBssl c keys (UInt64.ofBitVec seq)
      [2, UInt8.ofNat (alert.toNat % 256)] ssl3RtAlert 0 = .error sslAdInternalError := by
  subst hmax; unfold tlsRecordSealBssl; rfl

private theorem region_dom_eq {roM : Mem 64} {p : BitVec 64} {n : Nat} {a b : Mem 64}
    (ha : region p n a) (hb : region p n b) :
    (a.inter roM = ∅ → b.inter roM = ∅) ∧ (∀ k, k ∈ a → k ∈ b) := by
  rcases ha with ⟨bs1, hl1, rfl⟩; rcases hb with ⟨bs2, hl2, rfl⟩
  exact ⟨wire_mem_At_inter_empty_of_same_len (by rw [hl1, hl2]),
    fun _ hk => wire_mem_At_mem_of_same_len (by rw [hl1, hl2]) hk⟩

private theorem bytes_reg_dom_eq {roM : Mem 64} {p : BitVec 64} {n : Nat} {bs : List UInt8}
    (hle : bs.length ≤ n) (hmax : n < 2 ^ 64) {a b : Mem 64}
    (ha : region p n a)
    (hb : (Eq (bs.At p) ⋆ region (p + BitVec.ofNat 64 bs.length) (n - bs.length)) b) :
    (a.inter roM = ∅ → b.inter roM = ∅) ∧ (∀ k, k ∈ a → k ∈ b) := by
  obtain ⟨tailBs, htailL, hbFlat⟩ := region_sep_elim
    (by fperm hb : (region (p + BitVec.ofNat 64 bs.length) (n - bs.length) ⋆ Eq (bs.At p)) b)
  have hsp := Mem.At_append_sep bs tailBs p (by rw [htailL]; omega)
  have hbEq : (bs ++ tailBs).At p = b := by rw [hsp]; fperm hbFlat
  have hregB : region p n b := ⟨bs ++ tailBs, by rw [List.length_append, htailL]; omega, hbEq.symm⟩
  exact region_dom_eq ha hregB

/-- Universal call combinator for `bssl_tls13_fail_emit(hs, alert, out, outLen, ap)` preserving
`m'.inter ro.mem = ∅` and `tlsBothNullReserved ro m'` and producing exact `hsAfterFailEmit`,
transcript wipe `trBuf'`, and `FailEmitOutMem`. -/
public theorem wpRoInd_hs_fail_emit_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {hsPtr outPtr outLenPtr oldOutLen : BitVec 64} {alert : BitVec 32} {ap : BitVec 8}
    {hs : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {rdAead? wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)}
    {trBuf : List UInt8} {outCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {a_hs a_out a_olen : Arg Val i64} {a_al : Arg Val i32} {a_ap : Arg Val i8}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hInv : HsWireInv ro hsPtr hs bt cid? rdAead? wrAead?)
    (hTrWf : TrBufWf hs.transcript bt trBuf)
    (hDisj : m.inter ro.mem = ∅)
    (hNullRes : tlsBothNullReserved ro m)
    (hOutMax : outCap < 2 ^ 64)
    (hOutFit : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outPtr + 6#64 ≠ 0#64)
    (hOutLenNN : outLenPtr ≠ 0#64)
    (hhs : Arg.val a_hs = hsPtr) (hal : Arg.val a_al = alert)
    (hout : Arg.val a_out = outPtr) (holen : Arg.val a_olen = outLenPtr) (hap : Arg.val a_ap = ap)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      cell64 outLenPtr oldOutLen ⋆ F) m)
    (hk : let trBuf' :=
        if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
          List.replicate hs.transcript.buffer_len.toNat 0 ++
            trBuf.drop hs.transcript.buffer_len.toNat
        else trBuf
      let hsF := hsAfterFailEmit hs alert outPtr outLenPtr
      ∀ m', m'.inter ro.mem = ∅ → tlsBothNullReserved ro m' →
        (Eq (hsF.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
          FailEmitOutMem hs alert (decide (ap ≠ 0#8)) wrAead? outPtr outLenPtr oldOutLen outCap ⋆
          F) m' →
        wpRoInd ro Γ Ψ Q X (k (-alert, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_tls13_fail_emit"
      (as := [i64, i32, i64, i64, i8]) (bs := [i32])
      (a_hs, a_al, a_out, a_olen, a_ap, ()) k) m := by
  have hPtrV := hInv.1
  have hTrStruct := hInv.2.2.2.1
  have hWrMatch := hInv.2.2.2.2.2.1
  have hVts := hsAeadVtablesRo_of_wireInv hDisj hInv
  have ⟨_, hbl, _, hcapLt, hble⟩ := transcriptStructMem_hdr hTrStruct
  have hTrLe : hs.transcript.buffer ≠ 0#64 → hs.transcript.buffer_len.toNat ≤ trBuf.length := by
    intro hne; rcases hTrWf with ⟨h0, _⟩ | ⟨_, hlen, _⟩
    · exact absurd h0 hne
    · rw [hbl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen]; exact hble
  have hTrMax : hs.transcript.buffer ≠ 0#64 → trBuf.length < 2 ^ 64 := by
    intro hne; rcases hTrWf with ⟨h0, _⟩ | ⟨_, hlen, _⟩
    · exact absurd h0 hne
    · rw [hlen]; exact hcapLt
  let trTailPred :=
    if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
      Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
        (hs.transcript.buffer + hs.transcript.buffer_len))
    else TrBufMem hs.transcript trBuf
  have hTrSp := hsTrWipe_split hTrStruct hTrWf (by fperm hm : (TrBufMem hs.transcript trBuf ⋆ _) m)
  obtain ⟨mL0, mRest, hu0, hd0, hL0, hRest⟩ := sep_iff.mp
    (by fperm hTrSp : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr oldOutLen) ⋆
      (trTailPred ⋆ F)) m)
  have hmPin : (Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr oldOutLen ⋆
      Eq mRest) m := by
    have := sep_iff.mpr ⟨mL0, mRest, hu0, hd0, hL0, rfl⟩; fperm this
  have hTrDomWipe : ∀ a b, HsTrWipePre hs a → HsTrWipePost hs b →
      (a.inter ro.mem = ∅ → b.inter ro.mem = ∅) ∧ (∀ k, k ∈ a → k ∈ b) := by
    intro a b ha hb
    by_cases hcond : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
    · rw [HsTrWipePre, ite_eq_left hcond] at ha
      rw [HsTrWipePost, ite_eq_left hcond] at hb
      rcases ha with ⟨bs0, hl0, rfl⟩
      have hbEq : b = (List.replicate hs.transcript.buffer_len.toNat 0).At hs.transcript.buffer :=
        hb.symm
      rw [hbEq]
      exact ⟨wire_mem_At_inter_empty_of_same_len (by simp [hl0]),
        fun _ hk => wire_mem_At_mem_of_same_len (by simp [hl0]) hk⟩
    · rw [HsTrWipePre, ite_eq_right hcond, emp_iff] at ha
      rw [HsTrWipePost, ite_eq_right hcond, emp_iff] at hb
      subst ha hb; exact ⟨id, fun _ h => h⟩
  have hDomKeep : ∀ {hsX : SSL_HANDSHAKE} {outPost : Mem 64 → Prop} {lenV : BitVec 64}
      {m' : Mem 64}
      (hOutDom : ∀ a b, (if outPtr = 0#64 then emp else region outPtr outCap) a → outPost b →
        (a.inter ro.mem = ∅ → b.inter ro.mem = ∅) ∧ (∀ k, k ∈ a → k ∈ b)),
      (Eq (hsX.At hsPtr) ⋆ HsTrWipePost hs ⋆ outPost ⋆ cell64 outLenPtr lenV ⋆ Eq mRest) m' →
      m'.inter ro.mem = ∅ ∧ tlsBothNullReserved ro m' := by
    intro hsX outPost lenV m' hOutDom hm'
    obtain ⟨mA1, _, hu1, _, hA1, rfl⟩ := sep_iff.mp hmPin
    obtain ⟨mA2, _, hu2, _, hA2, rfl⟩ := sep_iff.mp hm'
    obtain ⟨mO1, mC1, huC1, _, hO1, hC1⟩ := sep_iff.mp hA1
    obtain ⟨mO2, mC2, huC2, _, hO2, hC2⟩ := sep_iff.mp hA2
    obtain ⟨mT1, mU1, huO1, _, hT1, hU1⟩ := sep_iff.mp hO1
    obtain ⟨mT2, mU2, huO2, _, hT2, hU2⟩ := sep_iff.mp hO2
    obtain ⟨mH1, mW1, huT1, _, hH1, hW1⟩ := sep_iff.mp hT1
    obtain ⟨mH2, mW2, huT2, _, hH2, hW2⟩ := sep_iff.mp hT2
    have hHsLen : hs.toBytes.length = hsX.toBytes.length := by
      rw [SSL_HANDSHAKE.toBytes_length, SSL_HANDSHAKE.toBytes_length]
    have hC1Eq : mC1 = (Int.toBytes 8 oldOutLen.toInt).At outLenPtr := hC1.symm
    have hC2Eq : mC2 = (Int.toBytes 8 lenV.toInt).At outLenPtr := hC2.symm
    have hCLen : (Int.toBytes 8 oldOutLen.toInt).length = (Int.toBytes 8 lenV.toInt).length := by
      simp [Int.toBytes_length]
    have hTrD := hTrDomWipe mW1 mW2 hW1 hW2
    have hOutD := hOutDom mU1 mU2 hU1 hU2
    have hDisj' : m'.inter ro.mem = ∅ := by
      rw [← hu1, ← huC1, ← huO1, ← huT1,
        wire_union_inter_empty_iff, wire_union_inter_empty_iff,
        wire_union_inter_empty_iff, wire_union_inter_empty_iff] at hDisj
      rw [← hu2, ← huC2, ← huO2, ← huT2,
        wire_union_inter_empty_iff, wire_union_inter_empty_iff,
        wire_union_inter_empty_iff, wire_union_inter_empty_iff]
      refine ⟨⟨⟨⟨?_, hTrD.1 hDisj.1.1.1.2⟩, hOutD.1 hDisj.1.1.2⟩, ?_⟩, hDisj.2⟩
      · rw [← hH1] at hDisj; rw [← hH2]
        exact wire_mem_At_inter_empty_of_same_len hHsLen hDisj.1.1.1.1
      · rw [hC1Eq] at hDisj; rw [hC2Eq]
        exact wire_mem_At_inter_empty_of_same_len hCLen hDisj.1.2
    have hNr' : tlsBothNullReserved ro m' := by
      refine wire_nullReserved_of_same_dom (fun k hk => ?_) hNullRes
      rw [← hu1, ← huC1, ← huO1, ← huT1] at hk
      rw [← hu2, ← huC2, ← huO2, ← huT2]
      simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk ⊢
      rcases hk with ((((hh | hw) | hu) | hc) | hr)
      · rw [← hH1] at hh; rw [← hH2]
        exact Or.inl (Or.inl (Or.inl (Or.inl (wire_mem_At_mem_of_same_len hHsLen hh))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (hTrD.2 k hw))))
      · exact Or.inl (Or.inl (Or.inr (hOutD.2 k hu)))
      · rw [hC1Eq] at hc; rw [hC2Eq]
        exact Or.inl (Or.inr (wire_mem_At_mem_of_same_len hCLen hc))
      · exact Or.inr hr
    exact ⟨hDisj', hNr'⟩
  have hUnpin : ∀ {hsX : SSL_HANDSHAKE} {outPost : Mem 64 → Prop} {m' : Mem 64},
      (Eq (hsX.At hsPtr) ⋆ HsTrWipePost hs ⋆ outPost ⋆ Eq mRest) m' →
      let trBuf' :=
        if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
          List.replicate hs.transcript.buffer_len.toNat 0 ++
            trBuf.drop hs.transcript.buffer_len.toNat
        else trBuf
      (Eq (hsX.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆ outPost ⋆ F) m' := by
    intro hsX outPost m' hm'
    obtain ⟨mL, _, hu, hd, hL, rfl⟩ := sep_iff.mp
      (by fperm hm' : ((Eq (hsX.At hsPtr) ⋆ HsTrWipePost hs ⋆ outPost) ⋆ Eq mRest) m')
    have hmU : (HsTrWipePost hs ⋆ trTailPred ⋆ (Eq (hsX.At hsPtr) ⋆ outPost ⋆ F)) m' := by
      have := sep_iff.mpr ⟨mL, mRest, hu, hd, hL, hRest⟩; fperm this
    by_cases hbuf0 : hs.transcript.buffer = 0#64
    · have hcond : ¬(hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64) :=
        fun h => h.1 hbuf0
      dsimp only [trTailPred] at hmU
      rw [HsTrWipePost, ite_eq_right hcond, ite_eq_right hcond, emp_sep] at hmU
      dsimp only; rw [ite_eq_right hcond]; fperm hmU
    · have hM := hsTrWipe_merge hTrLe (hTrMax hbuf0) hmU
      dsimp only at hM ⊢; fperm hM
  refine FC.Head.head_wpRoInd_call (vs := (hsPtr, alert, outPtr, outLenPtr, ap, ()))
    (by simp [vals, hhs, hal, hout, holen, hap])
    (hFailEmit _ m _ X ?_)
  unfold bsslTls13FailEmitSpec; dsimp only
  by_cases hOut0 : outPtr = 0#64
  · rw [ite_eq_left (Or.inl hOut0)]
    unfold bsslTls13FailClosedSpec; dsimp only
    rw [ite_eq_right hPtrV.1]
    refine ⟨hs, cell64 outLenPtr oldOutLen ⋆ Eq mRest, hVts.1, hVts.2, ?_⟩
    have hPost0 : ∀ m',
        (Eq ((Spec.Ssl.Tls13Enc.hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs ⋆
          cell64 outLenPtr oldOutLen ⋆ Eq mRest) m' →
        wpRoInd ro Γ Ψ Q X (k (-alert, ())) m' := by
      intro m' hm'
      have hDN := hDomKeep (m' := m') (outPost := emp) (fun a b ha hb => by
        rw [ite_eq_left hOut0, emp_iff] at ha; rw [emp_iff] at hb
        subst ha hb; exact ⟨id, fun _ h => h⟩) (by rw [sep_emp]; fperm hm')
      have hU := hUnpin (outPost := cell64 outLenPtr oldOutLen) (by fperm hm')
      have hHsEq : hsAfterFailEmit hs alert outPtr outLenPtr =
          Spec.Ssl.Tls13Enc.hsFailClosed hs alert := by
        unfold hsAfterFailEmit Spec.Ssl.HandshakeClient.hsFailClosed; simp [hOut0]
      have hOutM : FailEmitOutMem hs alert (decide (ap ≠ 0#8)) wrAead?
          outPtr outLenPtr oldOutLen outCap = cell64 outLenPtr oldOutLen := by
        unfold FailEmitOutMem; rw [ite_eq_left (Or.inl hOut0), ite_eq_left hOut0,
          ite_eq_right hOutLenNN, emp_sep]
      dsimp only at hU; exact hk m' hDN.1 hDN.2 (by rw [hHsEq, hOutM]; fperm hU)
    rw [ite_eq_left hOut0, sep_emp] at hmPin
    by_cases hcond : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
    · rw [ite_eq_left hcond]; rw [HsTrWipePre, ite_eq_left hcond] at hmPin
      refine ⟨by fperm hmPin, fun m' hm' => hPost0 m' ?_⟩
      rw [HsTrWipePost, ite_eq_left hcond]; fperm hm'
    · rw [ite_eq_right hcond]; rw [HsTrWipePre, ite_eq_right hcond, sep_emp] at hmPin
      refine ⟨by fperm hmPin, fun m' hm' => hPost0 m' ?_⟩
      rw [HsTrWipePost, ite_eq_right hcond, sep_emp]; fperm hm'
  · rw [ite_eq_right (by simp [hOut0, hOutLenNN])]
    obtain ⟨hOut30, hOut6NN⟩ := hOutFit hOut0
    rw [ite_eq_right hOut0] at hmPin
    have hLenReg : ∀ m0, cell64 outLenPtr oldOutLen m0 → region outLenPtr 8 m0 :=
      fun _ hc => ⟨Int.toBytes 8 oldOutLen.toInt, Int.toBytes_length _ _, hc.symm⟩
    have hmPinLen : (Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outPtr outCap ⋆
        region outLenPtr 8 ⋆ Eq mRest) m :=
      by fperm (sep_mono hLenReg (by fperm hmPin : (cell64 outLenPtr oldOutLen ⋆ _) m))
    by_cases hWa0 : hs.write_aead.ctx.aead = 0#64
    · by_cases hAp0 : ap = 0#8
      · refine ⟨hs, region outPtr outCap ⋆ Eq mRest, hPtrV, hVts, ?_⟩
        rw [ite_eq_left hWa0, ite_eq_left hAp0]
        refine ⟨by fperm hmPinLen, fun m' hm' => ?_⟩
        have hDN := hDomKeep (m' := m') (outPost := region outPtr outCap)
          (fun a b ha hb => by rw [ite_eq_right hOut0] at ha; exact region_dom_eq ha hb)
          (by fperm hm')
        have hU := hUnpin (outPost := region outPtr outCap ⋆ cell64 outLenPtr 0#64) (by fperm hm')
        have hHsEq : hsAfterFailEmit hs alert outPtr outLenPtr =
            Spec.Ssl.Tls13Enc.hsFailClosed hs alert := by
          unfold hsAfterFailEmit Spec.Ssl.HandshakeClient.hsFailClosed; simp [hWa0]
        have hBsNil : failEmitBytes hs alert (decide (ap ≠ 0#8)) wrAead? = [] := by
          unfold failEmitBytes; simp [hWa0, hAp0]
        have hOutM : FailEmitOutMem hs alert (decide (ap ≠ 0#8)) wrAead?
            outPtr outLenPtr oldOutLen outCap =
            (region outPtr outCap ⋆ cell64 outLenPtr 0#64) := by
          unfold FailEmitOutMem
          rw [ite_eq_right (by simp [hOut0, hOutLenNN])]; dsimp only
          rw [hBsNil, List.length_nil, list_At_nil_eq_empty, eq_empty_eq_emp, emp_sep,
            BitVec.add_zero, Nat.sub_zero]
        dsimp only at hU; exact hk m' hDN.1 hDN.2 (by rw [hHsEq, hOutM]; fperm hU)
      · refine ⟨hs, region (outPtr + 7#64) (outCap - 7) ⋆ Eq mRest, hPtrV, hVts, ?_⟩
        rw [ite_eq_left hWa0, ite_eq_right hAp0]
        have hsp7 := region_split_at outPtr outCap 7 (by omega) (by omega)
        rw [hsp7] at hmPinLen
        refine ⟨by fperm hmPinLen, fun m' hm' => ?_⟩
        have hPlEq := plain_alert_eq alert
        have hPlLen : (plainFatalAlertBytes alert).length = 7 := rfl
        rw [hPlEq] at hm'
        have hDN := hDomKeep (m' := m')
          (outPost := Eq ((plainFatalAlertBytes alert).At outPtr) ⋆
            region (outPtr + 7#64) (outCap - 7))
          (fun a b ha hb => by
            rw [ite_eq_right hOut0] at ha
            exact bytes_reg_dom_eq (by rw [hPlLen]; omega) hOutMax ha
              (by simpa [hPlLen] using hb))
          (by fperm hm')
        have hU := hUnpin
          (outPost := Eq ((plainFatalAlertBytes alert).At outPtr) ⋆
            region (outPtr + 7#64) (outCap - 7) ⋆ cell64 outLenPtr 7#64) (by fperm hm')
        have hHsEq : hsAfterFailEmit hs alert outPtr outLenPtr =
            Spec.Ssl.Tls13Enc.hsFailClosed hs alert := by
          unfold hsAfterFailEmit Spec.Ssl.HandshakeClient.hsFailClosed; simp [hWa0]
        have hBsPl : failEmitBytes hs alert (decide (ap ≠ 0#8)) wrAead? =
            plainFatalAlertBytes alert := by
          unfold failEmitBytes; simp [hWa0, hAp0]
        have hOutM : FailEmitOutMem hs alert (decide (ap ≠ 0#8)) wrAead?
            outPtr outLenPtr oldOutLen outCap =
            (Eq ((plainFatalAlertBytes alert).At outPtr) ⋆
              region (outPtr + 7#64) (outCap - 7) ⋆ cell64 outLenPtr 7#64) := by
          unfold FailEmitOutMem
          rw [ite_eq_right (by simp [hOut0, hOutLenNN])]; dsimp only
          rw [hBsPl, hPlLen]
        dsimp only at hU; exact hk m' hDN.1 hDN.2 (by rw [hHsEq, hOutM]; fperm hU)
    · let sendCcs := hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
      let ccsOff : Nat := if sendCcs then 6 else 0
      let hs1 : SSL_HANDSHAKE := if sendCcs then hs.set_ccs_sent 1#8 else hs
      have hHsEq : hsAfterFailEmit hs alert outPtr outLenPtr =
          Spec.Ssl.Tls13Enc.hsFailClosed hs1 alert := by
        unfold hsAfterFailEmit Spec.Ssl.HandshakeClient.hsFailClosed
        dsimp only [hs1, sendCcs]
        by_cases hsc : hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
        · rw [ite_eq_left ⟨hOut0, hOutLenNN, hWa0, hsc⟩, ite_eq_left hsc]
        · rw [ite_eq_right (fun h => hsc h.2.2.2), ite_eq_right hsc]
      by_cases hSeqMax : hs.write_aead.seq = 0xffffffffffffffff#64
      · refine ⟨hs, (if sendCcs then region (outPtr + 6#64) (outCap - 6)
            else region outPtr outCap) ⋆ Eq mRest, hPtrV, hVts, ?_⟩
        rw [ite_eq_right hWa0, ite_eq_left hSeqMax]
        have hmPre : (Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆
            (if sendCcs then region outPtr 6 else emp) ⋆ region outLenPtr 8 ⋆
            ((if sendCcs then region (outPtr + 6#64) (outCap - 6)
              else region outPtr outCap) ⋆ Eq mRest)) m := by
          by_cases hsc : sendCcs
          · rw [ite_eq_left hsc, ite_eq_left hsc]
            rw [region_split_at outPtr outCap 6 (by omega) (by omega)] at hmPinLen; fperm hmPinLen
          · rw [ite_eq_right hsc, ite_eq_right hsc, sep_emp]; fperm hmPinLen
        refine ⟨hmPre, fun m' hm' => ?_⟩
        have hmRegOut : (Eq ((Spec.Ssl.Tls13Enc.hsFailClosed hs1 alert).At hsPtr) ⋆
            HsTrWipePost hs ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ Eq mRest) m' := by
          by_cases hsc : sendCcs
          · rw [ite_eq_left hsc, ite_eq_left hsc] at hm'
            dsimp only [hs1]; rw [ite_eq_left hsc] at hm' ⊢
            rw [region_split_at outPtr outCap 6 (by omega) (by omega)]
            have hm1 := sep_mono (P := Eq (compatCcsRecord.At outPtr)) (P' := region outPtr 6)
              (fun _ hx => ⟨compatCcsRecord, rfl, hx.symm⟩)
              (by fperm hm' : (Eq (compatCcsRecord.At outPtr) ⋆ _) m')
            fperm hm1
          · rw [ite_eq_right hsc, ite_eq_right hsc, sep_emp] at hm'
            dsimp only [hs1]; rw [ite_eq_right hsc] at hm' ⊢; fperm hm'
        have ⟨hD', hN'⟩ := hDomKeep (outPost := region outPtr outCap)
          (fun a b ha hb => by rw [ite_eq_right hOut0] at ha; exact region_dom_eq ha hb) hmRegOut
        have hU := hUnpin (outPost := region outPtr outCap ⋆ cell64 outLenPtr 0#64)
          (by fperm hmRegOut)
        have hBsNil : failEmitBytes hs alert (decide (ap ≠ 0#8)) wrAead? = [] := by
          unfold failEmitBytes; rw [ite_eq_left hWa0]
          cases wrAead? with
          | none => rfl
          | some ck => dsimp only; rw [failEmit_seal_err_of_max hSeqMax]
        have hOutM : FailEmitOutMem hs alert (decide (ap ≠ 0#8)) wrAead?
            outPtr outLenPtr oldOutLen outCap =
            (region outPtr outCap ⋆ cell64 outLenPtr 0#64) := by
          unfold FailEmitOutMem
          rw [ite_eq_right (by simp [hOut0, hOutLenNN])]; dsimp only
          rw [hBsNil, List.length_nil, list_At_nil_eq_empty, eq_empty_eq_emp, emp_sep,
            BitVec.add_zero, Nat.sub_zero]
        dsimp only at hU; exact hk m' hD' hN' (by rw [hHsEq, hOutM]; fperm hU)
      · obtain ⟨c, keys, sealedAl, hWrEq, hCtxInv, hSealOk, hSealL⟩ :=
          failEmit_seal_ok hWrMatch hWa0 hSeqMax
        have hOffLe : ccsOff + 24 ≤ outCap := by dsimp only [ccsOff]; split <;> omega
        refine ⟨hs, region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24)) ⋆
            Eq mRest, hPtrV, hVts, ?_⟩
        rw [ite_eq_right hWa0, ite_eq_right hSeqMax]
        have hsp := region_split_at outPtr outCap (ccsOff + 24) hOffLe (by omega)
        rw [hsp] at hmPinLen
        refine ⟨c, keys, hNullRes, fun _ => hOut6NN, hCtxInv, by fperm hmPinLen, ?_⟩
        rw [hSealOk]; dsimp only
        intro m' hm'
        let emitted := (if sendCcs then compatCcsRecord else []) ++ sealedAl
        have hEmL : emitted.length = ccsOff + 24 := by
          dsimp only [emitted, ccsOff]
          rw [List.length_append, hSealL]; split <;> simp [compatCcsRecord]
        have hBsEm : failEmitBytes hs alert (decide (ap ≠ 0#8)) wrAead? = emitted := by
          unfold failEmitBytes; rw [ite_eq_left hWa0, hWrEq]; dsimp only
          rw [← alert_byte_eq, show ssl3RtAlert = (21 : UInt8) from rfl, hSealOk]
          rfl
        have hDN := hDomKeep (m' := m')
          (outPost := Eq (emitted.At outPtr) ⋆
            region (outPtr + BitVec.ofNat 64 emitted.length) (outCap - emitted.length))
          (fun a b ha hb => by
            rw [ite_eq_right hOut0] at ha
            exact bytes_reg_dom_eq (by rw [hEmL]; omega) hOutMax ha hb)
          (by rw [hEmL]; fperm hm')
        have hU := hUnpin
          (outPost := Eq (emitted.At outPtr) ⋆
            region (outPtr + BitVec.ofNat 64 emitted.length) (outCap - emitted.length) ⋆
            cell64 outLenPtr (BitVec.ofNat 64 emitted.length))
          (by rw [hEmL]; fperm hm')
        have hOutM : FailEmitOutMem hs alert (decide (ap ≠ 0#8)) wrAead?
            outPtr outLenPtr oldOutLen outCap =
            (Eq (emitted.At outPtr) ⋆
              region (outPtr + BitVec.ofNat 64 emitted.length) (outCap - emitted.length) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 emitted.length)) := by
          unfold FailEmitOutMem
          rw [ite_eq_right (by simp [hOut0, hOutLenNN]), hBsEm]
        dsimp only at hU; exact hk m' hDN.1 hDN.2 (by rw [hHsEq, hOutM]; fperm hU)

private theorem failEmit_out_bytes_len {ro : RoState} {hs : SSL_HANDSHAKE} {alert : BitVec 32}
    {allowPlain : Bool} {wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)}
    (hMatch : SslAeadMatches ro hs.write_aead wrAead?) :
    (failEmitBytes hs alert allowPlain wrAead?).length ≤ 30 := by
  unfold failEmitBytes
  by_cases ha : hs.write_aead.ctx.aead ≠ 0#64
  · rw [ite_eq_left ha]
    cases wrAead? with
    | none => exact absurd hMatch ha
    | some ck =>
      rcases ck with ⟨c, keys⟩; dsimp only
      by_cases hseq : hs.write_aead.seq = 0xffffffffffffffff#64
      · rw [failEmit_seal_err_of_max hseq]; simp
      · obtain ⟨_, _, sealedAl, hEq, _, hOk, hSL⟩ := failEmit_seal_ok hMatch ha hseq
        injection hEq with hEq'; rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
        rw [← alert_byte_eq, show ssl3RtAlert = (21 : UInt8) from rfl, hOk]
        dsimp only; rw [List.length_append, hSL]
        split <;> simp [ccsRecordBytes]
  · rw [ite_eq_right ha]; cases allowPlain <;> simp [plainFatalAlertBytes]

/-- Corollary of `wpRoInd_hs_fail_emit_call` unpacking `FailEmitOutMem` and `hsFailClosed_wireInv`
into the existential `(hs', bt', trBuf', outBs, outLen', m')` postcondition form used by
`cw_run_hs_msgs`, `bssl_tls13_client_recv_record`, and `bssl_tls13_client_feed_bytes`. -/
public theorem wpRoInd_hs_fail_emit_gen {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {hsPtr outPtr outLenPtr oldOutLen : BitVec 64} {alert : BitVec 32} {ap : BitVec 8}
    {hs : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {rdAead? wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)}
    {trBuf : List UInt8} {outCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {a_hs a_out a_olen : Arg Val i64} {a_al : Arg Val i32} {a_ap : Arg Val i8}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hInv : HsWireInv ro hsPtr hs bt cid? rdAead? wrAead?)
    (hTrWf : TrBufWf hs.transcript bt trBuf)
    (hDisj : m.inter ro.mem = ∅)
    (hNullRes : tlsBothNullReserved ro m)
    (hOutMax : outCap < 2 ^ 64)
    (hOutFit : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outPtr + 6#64 ≠ 0#64)
    (hOutLenNN : outLenPtr ≠ 0#64)
    (hOldOutLe : outPtr = 0#64 → oldOutLen.toNat ≤ outCap)
    (hhs : Arg.val a_hs = hsPtr) (hal : Arg.val a_al = alert)
    (hout : Arg.val a_out = outPtr) (holen : Arg.val a_olen = outLenPtr) (hap : Arg.val a_ap = ap)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      cell64 outLenPtr oldOutLen ⋆ F) m)
    (hk : ∀ (bt' : BufferedTranscript) (trBuf' outBs : List UInt8) (outLen' : BitVec 64)
        (m' : Mem 64),
      let hsF := hsAfterFailEmit hs alert outPtr outLenPtr
      m'.inter ro.mem = ∅ →
      tlsBothNullReserved ro m' →
      HsWireInv ro hsPtr hsF bt' none none none →
      TrBufWf hsF.transcript bt' trBuf' →
      outBs.length = outLen'.toNat →
      outLen'.toNat ≤ outCap →
      (outPtr = 0#64 → outLen' = oldOutLen) →
      (Eq (hsF.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
        (if outPtr = 0#64 then emp
         else Eq (outBs.At outPtr) ⋆
           region (outPtr + outLen') (outCap - outLen'.toNat)) ⋆
        cell64 outLenPtr outLen' ⋆ F) m' →
      wpRoInd ro Γ Ψ Q X (k (-alert, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_tls13_fail_emit"
      (as := [i64, i32, i64, i64, i8]) (bs := [i32])
      (a_hs, a_al, a_out, a_olen, a_ap, ()) k) m := by
  refine wpRoInd_hs_fail_emit_call hFailEmit hInv hTrWf hDisj hNullRes hOutMax hOutFit hOutLenNN
    hhs hal hout holen hap hm ?_
  dsimp only; intro m' hD' hN' hm'
  let hs1 :=
    if outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧
       hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 then
      hs.set_ccs_sent 1#8
    else hs
  have hInv1 : HsWireInv ro hsPtr hs1 bt cid? rdAead? wrAead? := by
    dsimp only [hs1]; split
    · have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12⟩ := hInv
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Or.inr rfl, h12⟩
    · exact hInv
  have hTrWf1 : TrBufWf hs1.transcript bt trBuf := by dsimp only [hs1]; split <;> exact hTrWf
  have hTrEq1 : hs1.transcript = hs.transcript := by dsimp only [hs1]; split <;> rfl
  obtain ⟨bt', hInvF, hWfF⟩ := hsFailClosed_wireInv (alert := alert) hInv1
  have hWfF' := hWfF trBuf hTrWf1
  dsimp only at hWfF'; rw [hTrEq1] at hWfF'
  have hHsFEq : hsAfterFailEmit hs alert outPtr outLenPtr =
      Spec.Ssl.HandshakeClient.hsFailClosed hs1 alert := rfl
  by_cases hOut0 : outPtr = 0#64
  · unfold FailEmitOutMem at hm'
    rw [ite_eq_left (c := outPtr = 0#64 ∨ outLenPtr = 0#64) (Or.inl hOut0),
      ite_eq_left (c := outPtr = 0#64) hOut0,
      ite_eq_right (c := outLenPtr = 0#64) hOutLenNN, emp_sep] at hm'
    refine hk bt' _ (List.replicate oldOutLen.toNat 0) oldOutLen m' hD' hN'
      (hHsFEq.symm ▸ hInvF) (hHsFEq.symm ▸ hWfF') (List.length_replicate) (hOldOutLe hOut0)
      (fun _ => rfl) ?_
    rw [ite_eq_left hOut0, sep_emp]; fperm hm'
  · unfold FailEmitOutMem at hm'
    rw [ite_eq_right (c := outPtr = 0#64 ∨ outLenPtr = 0#64) (by simp [hOut0, hOutLenNN])] at hm'
    dsimp only at hm'
    let bs := failEmitBytes hs alert (decide (ap ≠ 0#8)) wrAead?
    have hBsLe30 : bs.length ≤ 30 := failEmit_out_bytes_len hInv.2.2.2.2.2.1
    have hBsCap : bs.length ≤ outCap := Nat.le_trans hBsLe30 (hOutFit hOut0).1
    have hBsNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine hk bt' _ bs (BitVec.ofNat 64 bs.length) m' hD' hN'
      (hHsFEq.symm ▸ hInvF) (hHsFEq.symm ▸ hWfF') hBsNat.symm (by omega)
      (fun h => absurd h hOut0) ?_
    rw [ite_eq_right hOut0, hBsNat]; fperm hm'

/-! ## 3. Shared `hs->method->set_write_state` Combinator -/

private theorem wire_recBuffersAlias_false_disj {hsPtr : BitVec 64} {o1 n1 o2 n2 : Nat}
    (hV : HsPtrValid hsPtr) (h1 : o1 + n1 ≤ 2752) (h2 : o2 + n2 ≤ 2752)
    (hdisj : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) :
    recBuffersAlias (hsPtr + BitVec.ofNat 64 o1) (BitVec.ofNat 64 n1)
      (hsPtr + BitVec.ofNat 64 o2) (BitVec.ofNat 64 n2) = false := by
  have hV2 := hV.2
  have ha1 : (hsPtr + BitVec.ofNat 64 o1).toNat = hsPtr.toNat + o1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have ha2 : (hsPtr + BitVec.ofNat 64 o2).toNat = hsPtr.toNat + o2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hn1 : (BitVec.ofNat 64 n1).toNat = n1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn2 : (BitVec.ofNat 64 n2).toNat = n2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold recBuffersAlias
  by_cases h0 : (BitVec.ofNat 64 n1 == 0#64 || BitVec.ofNat 64 n2 == 0#64) = true
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hn1Pos : 0 < n1 :=
      Classical.byContradiction fun hz => h0 (by simp [show n1 = 0 by omega])
    have hn2Pos : 0 < n2 :=
      Classical.byContradiction fun hz => h0 (by simp [show n2 = 0 by omega])
    have hne : (hsPtr + BitVec.ofNat 64 o1 == hsPtr + BitVec.ofNat 64 o2) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; rw [ha1, ha2] at this; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : (hsPtr + BitVec.ofNat 64 o1).ult (hsPtr + BitVec.ofNat 64 o2) = true
    · rw [ite_eq_left hlt]
      have hlt' : hsPtr.toNat + o1 < hsPtr.toNat + o2 := by
        simp only [BitVec.ult, decide_eq_true_eq, ha1, ha2] at hlt; exact hlt
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha1, ha2]; omega), ha1, ha2, hn1]; omega
    · rw [ite_eq_right hlt]
      have hge' : hsPtr.toNat + o2 ≤ hsPtr.toNat + o1 := by
        simp only [BitVec.ult, decide_eq_true_eq, ha1, ha2] at hlt; omega
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha1, ha2]; omega), ha1, ha2, hn2]; omega

public theorem wire_cipher_props {cid : BitVec 16} {c : Tls13Cipher}
    (hc : cipherFromId? (UInt16.ofBitVec cid) = some c) :
    (if cid = 0x1302#16 then 48 else 32) = c.hash.digestLen ∧
    (c.keyLen = 16 ∨ c.keyLen = 32) ∧
    (c.hash.digestLen = 32 ∨ c.hash.digestLen = 48) := by
  unfold cipherFromId? tlsCipherAes128GcmSha256 tlsCipherAes256GcmSha384
    tlsCipherChaCha20Poly1305Sha256 at hc
  simp only [beq_iff_eq] at hc
  by_cases h1 : UInt16.ofBitVec cid = 0x1301
  · rw [ite_eq_left h1] at hc; injection hc with hc; subst hc
    have hne : cid ≠ 0x1302#16 := fun h => by subst h; cases h1
    simp [hne, Tls13Cipher.hash, Tls13Cipher.keyLen, Tls13Hash.digestLen]
  · rw [ite_eq_right h1] at hc
    by_cases h2 : UInt16.ofBitVec cid = 0x1302
    · rw [ite_eq_left h2] at hc; injection hc with hc; subst hc
      have heq : cid = 0x1302#16 := congrArg UInt16.toBitVec h2
      simp [heq, Tls13Cipher.hash, Tls13Cipher.keyLen, Tls13Hash.digestLen]
    · rw [ite_eq_right h2] at hc
      by_cases h3 : UInt16.ofBitVec cid = 0x1303
      · rw [ite_eq_left h3] at hc; injection hc with hc; subst hc
        have hne : cid ≠ 0x1302#16 := fun h => by subst h; cases h3
        simp [hne, Tls13Cipher.hash, Tls13Cipher.keyLen, Tls13Hash.digestLen]
      · rw [ite_eq_right h3] at hc; cases hc

public theorem wire_evpAeadCipherRo_of_ro {ro : RoState} (hRo : EvpAeadRo ro) (c : Tls13Cipher) :
    EvpAeadCipherRo ro c := by
  cases c with
  | aes128GcmSha256 => exact hRo.1
  | aes256GcmSha384 => exact hRo.2.1
  | chacha20Poly1305Sha256 => exact hRo.2.2

public theorem wire_evpAeadVtableRo_of_inv {ro : RoState} {actx : SSL_AEAD_CTX}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {seq : UInt64}
    (hRo : EvpAeadCipherRo ro c) (hInv : SslAeadCtxInv ro actx c keys seq) :
    EvpAeadVtableRo ro actx.ctx.aead := by
  rcases hRo with ⟨p, hp, _, hvt⟩
  have heq : p = actx.ctx.aead := Option.some.inj (hp.symm.trans hInv.2.2.1)
  exact heq ▸ hvt

/-- Reusable `hs->method->set_write_state` indirect-call combinator preserving `m'.inter ro.mem = ∅`
and `tlsBothNullReserved ro m'`. -/
public theorem wpRoInd_hs_set_write_state {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {meth : SSL_PROTOCOL_METHOD} {R_ro : Mem 64 → Prop} {c : Tls13Cipher}
    {secOff : Nat} {secArr : C0Arr (BitVec 8) 48} {F : Mem 64 → Prop} {m : Mem 64}
    {a_fn a_hs a_sec a_len : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hSetWr : MethodSetWriteOk ro Ψ)
    (hMethRo : (Eq (meth.At hs.method) ⋆ R_ro) ro.mem)
    (hPtrValid : HsPtrValid hsPtr) (hDisj : m.inter ro.mem = ∅)
    (hNullRes : tlsBothNullReserved ro m) (hAeadRo : EvpAeadCipherRo ro c)
    (hCip : cipherIdToCipher? hs.cipher_id = some c)
    (hKeyL : hs.key_len = BitVec.ofNat 8 c.keyLen)
    (hSecOff : secOff + 48 ≤ 2752)
    (hDisjAead : secOff + 48 ≤ 904 ∨ 904 + 608 ≤ secOff)
    (hDisjWr : secOff + 48 ≤ 1944 ∨ 1944 + 48 ≤ secOff)
    (hSecSl : (hs.toBytes.drop secOff).take 48 = c0ArrToByteList secArr)
    (hfn : Arg.val a_fn = meth.set_write_state) (hhs : Arg.val a_hs = hsPtr)
    (hsec : Arg.val a_sec = hsPtr + BitVec.ofNat 64 secOff)
    (hlen : Arg.val a_len = BitVec.ofNat 64 c.hash.digestLen)
    (hm : (Eq (hs.At hsPtr) ⋆ F) m)
    (hk : let secBs := (c0ArrToByteList secArr).take c.hash.digestLen
      let keys := deriveTrafficKeys c secBs
      ∀ (actx' : SSL_AEAD_CTX) (m' : Mem 64),
        m'.inter ro.mem = ∅ → tlsBothNullReserved ro m' →
        SslAeadMatches ro actx' (some (c, keys)) →
        actx'.seq = 0#64 →
        let hs' := (hs.set_write_aead actx').set_write_traffic_secret
          (Spec.Ssl.HandshakeClient.c0ArrSetPrefix hs.write_traffic_secret secBs)
        (Eq (hs'.At hsPtr) ⋆ F) m' → wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.callInd a_fn (as := [i64, i64, i64]) (bs := [i32])
      (a_hs, a_sec, a_len, ()) k) m := by
  obtain ⟨hHlenIf, hKL, hDL⟩ := wire_cipher_props hCip
  have hSecNN : hsPtr + BitVec.ofNat 64 secOff ≠ 0#64 :=
    wire_hs_ptr_off_ne_zero hPtrValid (by omega)
  have hDLle : c.hash.digestLen ≤ 48 := by omega
  have hLenNat : (BitVec.ofNat 64 c.hash.digestLen).toNat = c.hash.digestLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hKLNe : ¬ (hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8) := by
    rw [hKeyL]; rcases hKL with h | h <;> simp [h]
  have hKLNat : hs.key_len.toNat = c.keyLen := by
    rw [hKeyL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let secBs := (c0ArrToByteList secArr).take c.hash.digestLen
  have hSecBsL : secBs.length = c.hash.digestLen := by
    rw [List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hDLle)]
  have hSecSlice : (hs.toBytes.drop secOff).take c.hash.digestLen = secBs := by
    have h1 := congrArg (List.take c.hash.digestLen) hSecSl
    rwa [List.take_take, Nat.min_eq_left hDLle] at h1
  obtain ⟨mH0, mF0, hu0, hd0, hH0, hF0⟩ := sep_iff.mp hm
  have hmPin : (Eq (hs.At hsPtr) ⋆ Eq mF0) m := sep_iff.mpr ⟨mH0, mF0, hu0, hd0, hH0, rfl⟩
  have hReadSec : BytesReadable ro m (hsPtr + BitVec.ofNat 64 secOff) secBs := by
    have hsp := sep_slice_focus hsPtr hs.toBytes 2752 secOff c.hash.digestLen F m
      (SSL_HANDSHAKE.toBytes_length hs) (by omega) (by decide) hm
    rw [hSecSlice] at hsp; exact Or.inl ⟨_, hsp⟩
  refine FC.Head.head_wpRoInd_callInd hfn
    (vs := (hsPtr, hsPtr + BitVec.ofNat 64 secOff, BitVec.ofNat 64 c.hash.digestLen, ()))
    (by simp [vals, hhs, hsec, hlen])
    (hSetWr hs.method meth R_ro hMethRo _ m _ X ?_)
  unfold bsslTls13SetWriteStateSpec bsslTls13SetTrafficKeySpec; dsimp only
  rw [ite_eq_right (by simp [hPtrValid.1, hSecNN])]
  refine ⟨hs, Eq mF0, hPtrValid, hmPin, ?_⟩
  rw [ite_eq_right (by simp [hLenNat, hHlenIf]), ite_eq_right hKLNe, hCip]; dsimp only
  refine ⟨hDisj, hAeadRo, secBs, hSecBsL, hReadSec, ?_, ?_, ?_⟩
  · simpa using wire_recBuffersAlias_false_disj hPtrValid (by omega) (by decide)
      (by rcases hDisjAead with h | h <;> omega)
  · right; simpa using wire_recBuffersAlias_false_disj hPtrValid (by omega) (by omega)
      (by rcases hDisjWr with h | h <;> omega)
  · rw [ite_eq_right (by simp [hKLNat])]
    intro actx' m' hInv _ _ hm'
    have hD' := wire_sep_inter_empty_1 (by rw [SSL_HANDSHAKE.toBytes_length,
      SSL_HANDSHAKE.toBytes_length]) hDisj hmPin hm'
    have hN' := wire_nullReserved_of_sep_1 (by rw [SSL_HANDSHAKE.toBytes_length,
      SSL_HANDSHAKE.toBytes_length]) hNullRes hmPin hm'
    have hSeq0 : actx'.seq = 0#64 := by simpa using hInv.2.2.2.2.2.2.2.2.2.2.1
    have hMatch : SslAeadMatches ro actx' (some (c, deriveTrafficKeys c secBs)) :=
      ⟨by rw [hSeq0]; exact hInv, wire_evpAeadVtableRo_of_inv hAeadRo hInv⟩
    obtain ⟨mH', _, hu', hd', hH', rfl⟩ := sep_iff.mp hm'
    exact hk actx' m' hD' hN' hMatch hSeq0 (sep_iff.mpr ⟨mH', mF0, hu', hd', hH', hF0⟩)

/-! ## 4. Pure Compaction, Framing Splitters, Workspace & Open-Record Lemmas -/

public theorem compact_step_list {bs0 bs : List UInt8} {pos rem i : Nat}
    (hLen : bs.length = bs0.length) (hFit : pos + rem ≤ bs0.length) (hi : i < rem)
    (hPre : bs.take i = (bs0.drop pos).take i)
    (hSuf : bs.drop (pos + i) = bs0.drop (pos + i)) :
    let b := bs.getD (pos + i) 0
    let bs' := bs.set i b
    bs'.length = bs0.length ∧
    b = bs0.getD (pos + i) 0 ∧
    bs'.take (i + 1) = (bs0.drop pos).take (i + 1) ∧
    (pos > 0 → bs'.drop (pos + (i + 1)) = bs0.drop (pos + (i + 1))) := by
  have hbEq : bs.getD (pos + i) 0 = bs0.getD (pos + i) 0 := by
    have h1 := congrArg (fun l => l.getD 0 0) hSuf
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero] at h1
    exact h1
  refine ⟨by simp [hLen], hbEq, ?_, fun hpos => ?_⟩
  · apply List.ext_getElem
    · simp [List.length_take, List.length_set, hLen]; omega
    · intro k hk1 hk2
      have hkLt : k < i + 1 := by simp [List.length_take, List.length_set, hLen] at hk1; omega
      simp only [List.getElem_take, List.getElem_set, List.getElem_drop]
      by_cases hki : i = k
      · subst hki; simp only [↓reduceIte, hbEq]
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : pos + i < bs0.length)]
      · simp only [hki, ↓reduceIte]
        have hlt : k < i := by omega
        have hpk := congrArg (fun l => l[k]?) hPre
        simp only [List.getElem?_take_of_lt hlt, List.getElem?_drop,
          List.getElem?_eq_getElem (by omega : k < bs.length),
          List.getElem?_eq_getElem (by omega : pos + k < bs0.length)] at hpk
        exact Option.some.inj hpk
  · apply List.ext_getElem
    · simp [List.length_drop, List.length_set, hLen]
    · intro k hk1 hk2
      have hkLt : pos + (i + 1) + k < bs0.length := by
        simp [List.length_drop, List.length_set, hLen] at hk1; omega
      simp only [List.getElem_drop, List.getElem_set]
      have hne : i ≠ pos + (i + 1) + k := by omega
      simp only [hne, ↓reduceIte]
      have hpk := congrArg (fun l => l[k + 1]?) hSuf
      simp only [List.getElem?_drop,
        show pos + i + (k + 1) = pos + (i + 1) + k by omega,
        List.getElem?_eq_getElem (by omega : pos + (i + 1) + k < bs.length),
        List.getElem?_eq_getElem hkLt] at hpk
      exact Option.some.inj hpk

private theorem splitHsMsgsAux_eq_of_ge (buffered : Bool) (cap : Nat) :
    ∀ (f1 f2 : Nat) (stream : List UInt8), stream.length ≤ f1 → stream.length ≤ f2 →
      splitHsMsgsAux buffered cap stream f1 = splitHsMsgsAux buffered cap stream f2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 stream h1 h2
    have hnil : stream = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h1)
    subst hnil; cases f2 with
    | zero => rfl
    | succ _ => cases buffered <;> rfl
  | succ f1 ih =>
    intro f2 stream h1 h2
    cases f2 with
    | zero =>
      have hnil : stream = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h2)
      subst hnil; cases buffered <;> rfl
    | succ f2 =>
      unfold splitHsMsgsAux
      cases buffered with
      | true =>
        simp only [↓reduceIte]
        by_cases h4 : stream.length < 4
        · simp only [h4, ↓reduceIte]
        · simp only [h4, ↓reduceIte]
          by_cases hc : 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 > cap
          · simp only [hc, ↓reduceIte]
          · simp only [hc, ↓reduceIte]
            by_cases hs : 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 > stream.length
            · simp only [hs, ↓reduceIte]
            · simp only [hs, ↓reduceIte]
              rw [ih f2 _ (by simp; omega) (by simp; omega)]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hem : stream.isEmpty
        · simp only [hem, ↓reduceIte]
        · simp only [hem, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : stream.length < 4
          · simp only [h4, ↓reduceIte]
          · simp only [h4, ↓reduceIte]
            by_cases hs : 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 > stream.length
            · simp only [hs, ↓reduceIte]
            · simp only [hs, ↓reduceIte]
              rw [ih f2 _ (by simp; omega) (by simp; omega)]

public theorem splitHsMsgsAux_mono (buffered : Bool) (cap : Nat)
    (fuel : Nat) (stream : List UInt8) (hle : stream.length ≤ fuel) :
    splitHsMsgsAux buffered cap stream fuel = splitHsMsgs buffered cap stream :=
  splitHsMsgsAux_eq_of_ge buffered cap fuel stream.length stream hle (Nat.le_refl _)

public theorem splitHsMsgs_step_buf (cap : Nat) (stream : List UInt8)
    (h4 : 4 ≤ stream.length)
    (hcap : 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 ≤ cap)
    (hlen : 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 ≤ stream.length) :
    let ml := (decodeU24BE ((stream.drop 1).take 3)).getD 0
    splitHsMsgs true cap stream =
      match splitHsMsgs true cap (stream.drop (4 + ml)) with
      | .ok rest rem => .ok (stream.take (4 + ml) :: rest) rem
      | .err rest al => .err (stream.take (4 + ml) :: rest) al := by
  dsimp only
  obtain ⟨f, hf⟩ : ∃ f, stream.length = f + 1 := ⟨stream.length - 1, by omega⟩
  conv => lhs; unfold splitHsMsgs; rw [hf]; unfold splitHsMsgsAux
  simp only [↓reduceIte, show ¬ stream.length < 4 by omega,
    show ¬ 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 > cap by omega,
    show ¬ 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 > stream.length by omega]
  rw [splitHsMsgsAux_mono true cap f _ (by simp; omega)]
  rfl

public theorem splitHsMsgs_step_direct (cap : Nat) (stream : List UInt8)
    (h4 : 4 ≤ stream.length)
    (hlen : 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 ≤ stream.length) :
    let ml := (decodeU24BE ((stream.drop 1).take 3)).getD 0
    splitHsMsgs false cap stream =
      match splitHsMsgs false cap (stream.drop (4 + ml)) with
      | .ok rest rem => .ok (stream.take (4 + ml) :: rest) rem
      | .err rest al => .err (stream.take (4 + ml) :: rest) al := by
  dsimp only
  obtain ⟨f, hf⟩ : ∃ f, stream.length = f + 1 := ⟨stream.length - 1, by omega⟩
  have hne : stream.isEmpty = false := by cases stream with | nil => simp at h4 | cons _ _ => rfl
  conv => lhs; unfold splitHsMsgs; rw [hf]; unfold splitHsMsgsAux
  simp only [Bool.false_eq_true, ↓reduceIte, hne, show ¬ stream.length < 4 by omega,
    show ¬ 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 > stream.length by omega]
  rw [splitHsMsgsAux_mono false cap f _ (by simp; omega)]
  rfl

private theorem splitTlsRecordsAux_eq_of_ge :
    ∀ (f1 f2 : Nat) (buf : List UInt8), buf.length ≤ f1 → buf.length ≤ f2 →
      splitTlsRecordsAux buf f1 = splitTlsRecordsAux buf f2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 buf h1 h2
    have hnil : buf = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h1)
    subst hnil; cases f2 with | zero => rfl | succ _ => rfl
  | succ f1 ih =>
    intro f2 buf h1 h2
    cases f2 with
    | zero =>
      have hnil : buf = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h2)
      subst hnil; rfl
    | succ f2 =>
      unfold splitTlsRecordsAux
      by_cases h5 : buf.length < 5
      · simp only [h5, ↓reduceIte]
      · simp only [h5, ↓reduceIte]
        by_cases hov : (decodeU16BE ((buf.drop 3).take 2)).getD 0 > bsslMaxEncryptedLen
        · simp only [hov, ↓reduceIte]
        · simp only [hov, ↓reduceIte]
          by_cases hs : 5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0 > buf.length
          · simp only [hs, ↓reduceIte]
          · simp only [hs, ↓reduceIte]
            rw [ih f2 _ (by simp; omega) (by simp; omega)]

public theorem splitTlsRecordsAux_mono (fuel : Nat) (buf : List UInt8) (hle : buf.length ≤ fuel) :
    splitTlsRecordsAux buf fuel = splitTlsRecords buf :=
  splitTlsRecordsAux_eq_of_ge fuel buf.length buf hle (Nat.le_refl _)

public theorem splitTlsRecords_step (buf : List UInt8) (h5 : 5 ≤ buf.length)
    (hov : (decodeU16BE ((buf.drop 3).take 2)).getD 0 ≤ bsslMaxEncryptedLen)
    (hlen : 5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0 ≤ buf.length) :
    let rlen := 5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0
    splitTlsRecords buf =
      match splitTlsRecords (buf.drop rlen) with
      | .ok rest rem => .ok (buf.take rlen :: rest) rem
      | .overflow rest rem => .overflow (buf.take rlen :: rest) rem := by
  dsimp only
  obtain ⟨f, hf⟩ : ∃ f, buf.length = f + 1 := ⟨buf.length - 1, by omega⟩
  conv => lhs; unfold splitTlsRecords; rw [hf]; unfold splitTlsRecordsAux
  simp only [show ¬ buf.length < 5 by omega, ↓reduceIte,
    show ¬ (decodeU16BE ((buf.drop 3).take 2)).getD 0 > bsslMaxEncryptedLen by omega,
    show ¬ 5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0 > buf.length by omega]
  rw [splitTlsRecordsAux_mono f _ (by simp; omega)]
  rfl

public structure EnsureHsBufProps (hs : SSL_HANDSHAKE) : Prop where
  ptBuf : (ensureHsBufPure hs).1 = hs.work_buf
  ptCapLe : (ensureHsBufPure hs).2.1.toNat ≤ hs.work_cap.toNat
  workBuf : (ensureHsBufPure hs).2.2.work_buf = hs.work_buf
  workCap : (ensureHsBufPure hs).2.2.work_cap = hs.work_cap
  readBuf : (ensureHsBufPure hs).2.2.read_buf = hs.read_buf
  readBufCap : (ensureHsBufPure hs).2.2.read_buf_cap = hs.read_buf_cap
  readBufLen : (ensureHsBufPure hs).2.2.read_buf_len = hs.read_buf_len
  hsBufLen : (ensureHsBufPure hs).2.2.hs_buf_len = hs.hs_buf_len
  method : (ensureHsBufPure hs).2.2.method = hs.method
  transcript : (ensureHsBufPure hs).2.2.transcript = hs.transcript
  readAead : (ensureHsBufPure hs).2.2.read_aead = hs.read_aead
  writeAead : (ensureHsBufPure hs).2.2.write_aead = hs.write_aead
  state : (ensureHsBufPure hs).2.2.state = hs.state
  dead : (ensureHsBufPure hs).2.2.dead = hs.dead
  hrrReceived : (ensureHsBufPure hs).2.2.hrr_received = hs.hrr_received
  ccsSent : (ensureHsBufPure hs).2.2.ccs_sent = hs.ccs_sent
  emptyRec : (ensureHsBufPure hs).2.2.empty_record_count = hs.empty_record_count
  warnAlert : (ensureHsBufPure hs).2.2.warning_alert_count = hs.warning_alert_count
  consecCcs : (ensureHsBufPure hs).2.2.consec_ccs_count = hs.consec_ccs_count
  sidLen : (ensureHsBufPure hs).2.2.legacy_session_id_len = hs.legacy_session_id_len
  sniLen : (ensureHsBufPure hs).2.2.sni_len = hs.sni_len
  alpnLen : (ensureHsBufPure hs).2.2.alpn_len = hs.alpn_len
  ckLen : (ensureHsBufPure hs).2.2.hrr_cookie_len = hs.hrr_cookie_len

private theorem mkEnsureHsBufProps_id {hs : SSL_HANDSHAKE}
    (he : ensureHsBufPure hs = (hs.work_buf, hs.work_cap, hs)) : EnsureHsBufProps hs :=
  { ptBuf := by rw [he]
    ptCapLe := by rw [he]; exact Nat.le_refl _
    workBuf := by rw [he]
    workCap := by rw [he]
    readBuf := by rw [he]
    readBufCap := by rw [he]
    readBufLen := by rw [he]
    hsBufLen := by rw [he]
    method := by rw [he]
    transcript := by rw [he]
    readAead := by rw [he]
    writeAead := by rw [he]
    state := by rw [he]
    dead := by rw [he]
    hrrReceived := by rw [he]
    ccsSent := by rw [he]
    emptyRec := by rw [he]
    warnAlert := by rw [he]
    consecCcs := by rw [he]
    sidLen := by rw [he]
    sniLen := by rw [he]
    alpnLen := by rw [he]
    ckLen := by rw [he] }

private theorem mkEnsureHsBufProps_split {hs : SSL_HANDSHAKE} {ptCap b c : BitVec 64}
    (he : ensureHsBufPure hs = (hs.work_buf, ptCap, (hs.set_hs_buf b).set_hs_buf_cap c))
    (hle : ptCap.toNat ≤ hs.work_cap.toNat) : EnsureHsBufProps hs :=
  { ptBuf := by rw [he]
    ptCapLe := by rw [he]; exact hle
    workBuf := by rw [he]; rfl
    workCap := by rw [he]; rfl
    readBuf := by rw [he]; rfl
    readBufCap := by rw [he]; rfl
    readBufLen := by rw [he]; rfl
    hsBufLen := by rw [he]; rfl
    method := by rw [he]; rfl
    transcript := by rw [he]; rfl
    readAead := by rw [he]; rfl
    writeAead := by rw [he]; rfl
    state := by rw [he]; rfl
    dead := by rw [he]; rfl
    hrrReceived := by rw [he]; rfl
    ccsSent := by rw [he]; rfl
    emptyRec := by rw [he]; rfl
    warnAlert := by rw [he]; rfl
    consecCcs := by rw [he]; rfl
    sidLen := by rw [he]; rfl
    sniLen := by rw [he]; rfl
    alpnLen := by rw [he]; rfl
    ckLen := by rw [he]; rfl }

public theorem ensureHsBufPure_props (hs : SSL_HANDSHAKE) : EnsureHsBufProps hs := by
  by_cases h1 : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64
  · exact mkEnsureHsBufProps_id (by unfold ensureHsBufPure; rw [ite_eq_left h1])
  · by_cases h2 : hs.work_buf ≠ 0#64 ∧ 34000 ≤ hs.work_cap.toNat
    · exact mkEnsureHsBufProps_split
        (by unfold ensureHsBufPure; rw [ite_eq_right h1, ite_eq_left h2])
        (by rw [BitVec.toNat_ofNat]; omega)
    · by_cases h3 : hs.work_buf ≠ 0#64 ∧ 16384 ≤ hs.work_cap.toNat
      · exact mkEnsureHsBufProps_split
          (by unfold ensureHsBufPure; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3])
          (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega)
      · exact mkEnsureHsBufProps_id
          (by unfold ensureHsBufPure; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3])

public theorem clientWorkMem_eq_of_post {hs hs' : SSL_HANDSHAKE} {ptMemCap : Nat}
    {hsBufBs : List UInt8}
    (hWb : hs'.work_buf = hs.work_buf) (hWc : hs'.work_cap = hs.work_cap)
    (hHb : hs'.hs_buf = (ensureHsBufPure hs).2.2.hs_buf)
    (hHc : hs'.hs_buf_cap = (ensureHsBufPure hs).2.2.hs_buf_cap) :
    ClientWorkMem hs' ptMemCap hsBufBs = ClientWorkMem hs ptMemCap hsBufBs := by
  unfold ClientWorkMem
  have hPt1 := (ensureHsBufPure_props hs).ptBuf
  have hPt1' := (ensureHsBufPure_props hs').ptBuf
  have hEqHb : (ensureHsBufPure hs').2.2.hs_buf = (ensureHsBufPure hs).2.2.hs_buf ∧
      (ensureHsBufPure hs').2.2.hs_buf_cap = (ensureHsBufPure hs).2.2.hs_buf_cap := by
    by_cases h1 : (ensureHsBufPure hs).2.2.hs_buf ≠ 0#64 ∧
        (ensureHsBufPure hs).2.2.hs_buf_cap ≠ 0#64
    · have h1' : hs'.hs_buf ≠ 0#64 ∧ hs'.hs_buf_cap ≠ 0#64 := by rwa [hHb, hHc]
      have heq' : ensureHsBufPure hs' = (hs'.work_buf, hs'.work_cap, hs') := by
        unfold ensureHsBufPure; rw [ite_eq_left h1']
      rw [heq']; exact ⟨hHb, hHc⟩
    · have h1' : ¬(hs'.hs_buf ≠ 0#64 ∧ hs'.hs_buf_cap ≠ 0#64) := by rwa [hHb, hHc]
      unfold ensureHsBufPure
      rw [ite_eq_right h1']
      by_cases hA : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64
      · simp [ensureHsBufPure, hA] at h1
      · rw [ite_eq_right hA, hWb, hWc]
        by_cases hB : hs.work_buf ≠ 0#64 ∧ 34000 ≤ hs.work_cap.toNat
        · rw [ite_eq_left hB, ite_eq_left hB]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hB, ite_eq_right hB]
          by_cases hC : hs.work_buf ≠ 0#64 ∧ 16384 ≤ hs.work_cap.toNat
          · rw [ite_eq_left hC, ite_eq_left hC]; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hC, ite_eq_right hC]
            simp only [ensureHsBufPure, hA, hB, hC, ↓reduceIte] at hHb hHc
            exact ⟨hHb, hHc⟩
  dsimp only
  rw [hPt1, hPt1', hWb, hEqHb.1, hEqHb.2]

public theorem clientWorkWf_of_post {hs hs' : SSL_HANDSHAKE} {ptMemCap : Nat}
    {hsBufBs hsBufBs' : List UInt8}
    (hwf : ClientWorkWf hs ptMemCap hsBufBs)
    (hWb : hs'.work_buf = hs.work_buf) (hWc : hs'.work_cap = hs.work_cap)
    (hHb : hs'.hs_buf = (ensureHsBufPure hs).2.2.hs_buf)
    (hHc : hs'.hs_buf_cap = (ensureHsBufPure hs).2.2.hs_buf_cap)
    (hBufL : hs'.hs_buf ≠ 0#64 ∧ hs'.hs_buf_cap ≠ 0#64 →
      hsBufBs'.length = hs'.hs_buf_cap.toNat ∧ hs'.hs_buf_len.toNat ≤ hs'.hs_buf_cap.toNat) :
    ClientWorkWf hs' ptMemCap hsBufBs' := by
  unfold ClientWorkWf at hwf ⊢
  have hPt1 := (ensureHsBufPure_props hs).ptBuf
  have hPt1' := (ensureHsBufPure_props hs').ptBuf
  dsimp only at hwf ⊢
  have h1 : (ensureHsBufPure hs').1 ≠ 0#64 →
      min hs'.work_cap.toNat 16385 ≤ ptMemCap ∧ 64 ≤ ptMemCap := by
    intro hne; rw [hPt1', hWb] at hne; rw [hWc]; exact hwf.1 (hPt1.symm ▸ hne)
  refine ⟨h1, ?_⟩
  by_cases hAct : (ensureHsBufPure hs).2.2.hs_buf ≠ 0#64 ∧
      (ensureHsBufPure hs).2.2.hs_buf_cap ≠ 0#64
  · have hAct' : hs'.hs_buf ≠ 0#64 ∧ hs'.hs_buf_cap ≠ 0#64 := by rwa [hHb, hHc]
    have heq' : ensureHsBufPure hs' = (hs'.work_buf, hs'.work_cap, hs') := by
      unfold ensureHsBufPure; rw [ite_eq_left hAct']
    rw [heq']; dsimp only; intro _
    have ⟨hBL, hLenLe⟩ := hBufL hAct'
    have ⟨_, _, hCapMax⟩ := hwf.2 hAct
    exact ⟨hBL, hLenLe, hHc ▸ hCapMax⟩
  · have hAct' : ¬(hs'.hs_buf ≠ 0#64 ∧ hs'.hs_buf_cap ≠ 0#64) := by rwa [hHb, hHc]
    have hSame : (ensureHsBufPure hs').2.2.hs_buf = (ensureHsBufPure hs).2.2.hs_buf ∧
        (ensureHsBufPure hs').2.2.hs_buf_cap = (ensureHsBufPure hs).2.2.hs_buf_cap := by
      unfold ensureHsBufPure
      rw [ite_eq_right hAct']
      by_cases hA : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64
      · simp [ensureHsBufPure, hA] at hAct
      · rw [ite_eq_right hA, hWb, hWc]
        by_cases hB : hs.work_buf ≠ 0#64 ∧ 34000 ≤ hs.work_cap.toNat
        · rw [ite_eq_left hB, ite_eq_left hB]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hB, ite_eq_right hB]
          by_cases hC : hs.work_buf ≠ 0#64 ∧ 16384 ≤ hs.work_cap.toNat
          · rw [ite_eq_left hC, ite_eq_left hC]; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hC, ite_eq_right hC]
            simp only [ensureHsBufPure, hA, hB, hC, ↓reduceIte] at hHb hHc
            exact ⟨hHb, hHc⟩
    intro hne; rw [hSame.1, hSame.2] at hne; exact absurd hne hAct

public theorem wire_ensureHsBufPure_wireInv {ro : RoState} {hsPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {rdAead? wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)}
    {ptMemCap : Nat} {hsBufBs : List UInt8}
    (hInv : HsWireInv ro hsPtr hs bt cid? rdAead? wrAead?)
    (hwf : ClientWorkWf hs ptMemCap hsBufBs) :
    HsWireInv ro hsPtr (ensureHsBufPure hs).2.2 bt cid? rdAead? wrAead? := by
  have hp := ensureHsBufPure_props hs
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩ := hInv
  refine ⟨h1, hp.method.symm ▸ h2, h3, hp.transcript.symm ▸ h4, hp.readAead.symm ▸ h5,
    hp.writeAead.symm ▸ h6, hp.sidLen.symm ▸ h7, hp.sniLen.symm ▸ h8, hp.alpnLen.symm ▸ h9,
    hp.ckLen.symm ▸ h10, hp.ccsSent.symm ▸ h11, fun hne => by
      rw [hp.hsBufLen]; exact (hwf.2 hne).2.1⟩

private theorem wire_tls13AeadOpen_length (c : Tls13Cipher) (key iv12 aad ctTag inner : List UInt8)
    (h : tls13AeadOpen c key iv12 aad ctTag = some inner) :
    inner.length = ctTag.length - 16 := by
  dsimp only [tls13AeadOpen] at h; split at h
  · cases h
  · have hctL : (ctTag.take (ctTag.length - 16)).length = ctTag.length - 16 :=
      List.length_take_of_le (Nat.sub_le _ _)
    cases c <;> dsimp only [LeanQbe.T.Examples.Crypto.AesGcm.aes128GcmOpen,
      LeanQbe.T.Examples.Crypto.AesGcm.aes256GcmOpen,
      LeanQbe.T.Examples.Crypto.ChaChaPoly.aead_chacha20_poly1305_open] at h
    · split at h
      · cases h; rw [LeanQbe.T.Examples.Crypto.AesGcm.gctrWithRks_length, hctL]
      · cases h
    · split at h
      · cases h; rw [LeanQbe.T.Examples.Crypto.AesGcm.gctrWithRks_length, hctL]
      · cases h
    · split at h
      · split at h
        · cases h; rw [LeanQbe.T.Examples.Crypto.ChaChaPoly.chacha20_xor_length, hctL]
        · cases h
      · cases h

private theorem wire_tls13Unpad_length_lt : ∀ (inner ct : List UInt8) (ty : UInt8),
    tls13UnpadInnerPlaintext inner = some (ct, ty) → ct.length < inner.length
  | [], _, _, h => by cases h
  | b :: rest, ct, ty, h => by
    unfold tls13UnpadInnerPlaintext at h
    cases hrec : tls13UnpadInnerPlaintext rest with
    | some p =>
      rw [hrec] at h; injection h with heq; cases heq
      have ih := wire_tls13Unpad_length_lt rest p.1 p.2 hrec
      simp; omega
    | none =>
      rw [hrec] at h
      by_cases hb : b == 0
      · simp [hb] at h
      · simp [hb] at h; rcases h with ⟨rfl, rfl⟩; simp

public theorem wire_sslAeadMatches_set_seq {ro : RoState} {actx : SSL_AEAD_CTX}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    (hMatch : SslAeadMatches ro actx (some (c, keys))) :
    SslAeadMatches ro (actx.set_seq (actx.seq + 1#64)) (some (c, keys)) := by
  rcases hMatch with ⟨hInv, hVt⟩
  refine ⟨?_, hVt⟩
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, h13, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl, h12, h13, h14⟩

public theorem wire_bsslOpenOutcome_ok_bounds {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {seq : UInt64} {recBs content : List UInt8} {ctype : UInt8}
    (hok : bsslOpenOutcome c keys seq recBs = .ok content ctype) :
    content.length ≤ 16384 ∧ content.length ≤ recBs.length - 5 := by
  cases recBs with
  | nil => simp [bsslOpenOutcome] at hok
  | cons b0 t0 => cases t0 with
    | nil => simp [bsslOpenOutcome] at hok
    | cons b1 t1 => cases t1 with
      | nil => simp [bsslOpenOutcome] at hok
      | cons b2 t2 => cases t2 with
        | nil => simp [bsslOpenOutcome] at hok
        | cons b3 t3 => cases t3 with
          | nil => simp [bsslOpenOutcome] at hok
          | cons b4 rest =>
            unfold bsslOpenOutcome at hok; dsimp only at hok
            split at hok; · cases hok
            split at hok; · cases hok
            split at hok; · cases hok
            split at hok; · cases hok
            split at hok; · cases hok
            rename_i hlen _ _ _ h16
            cases hopen : tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seq)
                [b0, b1, b2, b3, b4] rest with
            | none => simp [hopen] at hok
            | some inner =>
              rw [hopen] at hok; dsimp only at hok
              split at hok; · cases hok
              split at hok; · cases hok
              rename_i hmax _
              cases hscan : tls13UnpadScanBssl inner with
              | none => simp [hscan] at hok
              | some cc =>
                rcases cc with ⟨ct, ty⟩
                rw [hscan] at hok; dsimp only at hok
                split at hok; · cases hok
                split at hok; · cases hok
                injection hok with hct _; subst hct
                have hrestL : rest.length = b3.toNat * 256 + b4.toNat :=
                  Classical.not_not.mp (by simpa [bne_iff_ne] using hlen)
                have hinnerL : inner.length = rest.length - 16 :=
                  wire_tls13AeadOpen_length c keys.key _ _ rest inner hopen
                have hctLt : ct.length < inner.length := by
                  unfold tls13UnpadScanBssl at hscan
                  rw [tls13UnpadScanCT_eq_unpad] at hscan
                  exact wire_tls13Unpad_length_lt inner ct ty hscan
                have h16385 : b3.toNat * 256 + b4.toNat - 16 ≤ 16385 := by
                  dsimp only [tls13MaxInnerPlainLen] at hmax; omega
                simp only [List.length_cons]
                omega

/-! ## 5. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 wire_mem_inter_empty_iff
#assert_std3 wire_union_inter_empty_iff
#assert_std3 wire_mem_At_mem_of_same_len
#assert_std3 wire_mem_At_inter_empty_of_same_len
#assert_std3 wire_sep_inter_empty_1
#assert_std3 wire_sep_inter_empty_2
#assert_std3 wire_nullReserved_of_sep_eq_l
#assert_std3 wire_nullReserved_of_same_dom
#assert_std3 wire_nullReserved_of_sep_1
#assert_std3 wire_nullReserved_of_sep_2
#assert_std3 wire_stackalloc_ptr_ne_zero
#assert_std3 wire_outPtr6_ne_zero
#assert_std3 wire_hs_ptr_off_ne_zero
#assert_std3 wpRoInd_hs_fail_emit_call
#assert_std3 wpRoInd_hs_fail_emit_gen
#assert_std3 wire_cipher_props
#assert_std3 wire_evpAeadCipherRo_of_ro
#assert_std3 wire_evpAeadVtableRo_of_inv
#assert_std3 wpRoInd_hs_set_write_state
#assert_std3 compact_step_list
#assert_std3 splitHsMsgsAux_mono
#assert_std3 splitHsMsgs_step_buf
#assert_std3 splitHsMsgs_step_direct
#assert_std3 splitTlsRecordsAux_mono
#assert_std3 splitTlsRecords_step
#assert_std3 ensureHsBufPure_props
#assert_std3 clientWorkMem_eq_of_post
#assert_std3 clientWorkWf_of_post
#assert_std3 wire_ensureHsBufPure_wireInv
#assert_std3 wire_sslAeadMatches_set_seq
#assert_std3 wire_bsslOpenOutcome_ok_bounds

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
