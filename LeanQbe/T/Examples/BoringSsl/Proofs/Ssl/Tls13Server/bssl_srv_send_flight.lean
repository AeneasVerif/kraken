/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FlightHelpers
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

/-! # WP Soundness Proof for `bssl_srv_send_flight` -/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13 LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC
/-! ## 1. Separation, Call/Join, Readability, & Pure Bounds Helpers -/
private abbrev FltOutMem (ctxPtr outWire outLenPtr outCap pos0 pos : BitVec 64)
    (ctx ctxCur : SSL_SERVER_CTX) (hsBufBs trBuf bs : List UInt8) (mR : Mem 64) : Mem 64 → Prop :=
  Eq (ctxCur.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
  region outWire pos0.toNat ⋆ Eq (bs.At (outWire + pos0)) ⋆
  region (outWire + pos) (outCap.toNat - pos.toNat) ⋆ cell64 outLenPtr pos ⋆ Eq mR
private abbrev FltErrMem (ctxPtr outWire outLenPtr outCap pos : BitVec 64)
    (ctx ctxCur : SSL_SERVER_CTX) (hsBufBs trBuf : List UInt8) (mR : Mem 64) : Mem 64 → Prop :=
  Eq (ctxCur.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
  region outWire outCap.toNat ⋆ cell64 outLenPtr pos ⋆ Eq mR
private abbrev StEcdheUpd (st stE : SrvPureState) : Prop :=
  stE = { st with
    ecdhePrivate := stE.ecdhePrivate, ecdhePublicX := stE.ecdhePublicX,
    ecdhePublicP := stE.ecdhePublicP, ecdheShared := stE.ecdheShared }
private abbrev fltFailTrBuf (tr : SSL_TRANSCRIPT) (trBuf : List UInt8) : List UInt8 :=
  if tr.buffer ≠ 0#64 ∧ tr.buffer_len ≠ 0#64 then
    List.replicate tr.buffer_len.toNat 0 ++ trBuf.drop tr.buffer_len.toNat
  else trBuf
private abbrev fltFailCall (ctxPtr : BitVec 64) (al : Arg Val i32) : Expr Val Cont [i32] :=
  Expr.call (as := [i64, i32]) (bs := [i32]) "flt_fail" (Arg.var ctxPtr, al, ())
    fun p => Expr.ret (Arg.var p.fst, ())
private abbrev FltFailQ (ro : RoState) (ctxPtr outWire outLenPtr outCap : BitVec 64)
    (ctx : SSL_SERVER_CTX) (hsBufBs : List UInt8) (R : Mem 64 → Prop) (Q : Post [i32])
    (al : BitVec 32) (posErr : Nat) (stF : SrvPureState) : Prop :=
  ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) m',
    SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len → ctx'.in_len = 0#64 →
    m'.inter ro.mem = ∅ → SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' stF →
    (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
      region outWire outCap.toNat ⋆ cell64 outLenPtr (BitVec.ofNat 64 posErr) ⋆ R) m' →
    Q (-al, ()) m'
private abbrev FltOkQ (ro : RoState) (ctxPtr outWire outLenPtr outCap pos0 : BitVec 64)
    (ctx : SSL_SERVER_CTX) (hsBufBs flightBs : List UInt8) (R : Mem 64 → Prop) (Q : Post [i32])
    (st' : SrvPureState) : Prop :=
  let pos' := pos0 + BitVec.ofNat 64 flightBs.length
  ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) m',
    SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len → ctx'.in_len = 0#64 →
    m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
    SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' st' →
    (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
      region outWire pos0.toNat ⋆ Eq (flightBs.At (outWire + pos0)) ⋆
      region (outWire + pos') (outCap.toNat - pos'.toNat) ⋆ cell64 outLenPtr pos' ⋆ R) m' →
    Q (1#32, ()) m'
private theorem cipher_digestLen_lt (c : Tls13Cipher) : c.hash.digestLen < 256 := by
  rcases (cipher_digestLen_cases c).1 with h | h <;> omega
private theorem sep_eq_to_R_flt {P R : Mem 64 → Prop} {mR m : Mem 64} (hR : R mR)
    (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m := sep_mono_r (fun _ (heq : mR = _) => heq ▸ hR) hm
private theorem wpRoInd_call_flt {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64} (P : Post bs) (h : Γ fn as bs (vals args) m P X)
    (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call fn args k) m := ⟨P, X, h, hk, fun _ _ _ _ hx => hx⟩
private theorem wpRoInd_join_flt {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {b : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') → wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hjoin : ∀ xs m', Inv xs m' → wpRoInd ro Γ Ψ Q X (b xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (fun _ => .cons b .nil) entry) m :=
  FC.Head.wpRoInd_unroll_group fun J hJ => hentry J fun xs m' hi => hJ xs m' (hjoin xs m' hi)
private theorem bytesReadableDisj_of_mR {ro : RoState} {P : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hDisj : m.inter ro.mem = ∅)
    (hsrc : (∃ R', (Eq (bs.At p) ⋆ R') mR) ∨ (∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)) :
    BytesReadableDisj ro (P ⋆ Eq mR) m p bs := by
  rcases hsrc with ⟨R', hR'⟩ | ⟨R_ro, hRo⟩
  · left; intro mr hmr; obtain ⟨m1, _, hu, hd, h1, rfl⟩ := sep_iff.mp hmr
    exact ⟨P ⋆ R', by fperm (sep_iff.mpr ⟨m1, mR, hu, hd, h1, hR'⟩ : (P ⋆ (Eq (bs.At p) ⋆ R')) mr)⟩
  · right; exact ⟨hDisj, R_ro, hRo⟩
private theorem chMsg_trFrameBytesReadable {ro : RoState} {P : Mem 64 → Prop}
    {hs : SSL_HANDSHAKE} {hsBufBs chMsg : List UInt8} {chPtr chLen : BitVec 64} {mR m : Mem 64}
    (hCh : (hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 ∧ chPtr = hs.hs_buf ∧
        chMsg = hsBufBs.take chLen.toNat ∧ chLen.toNat ≤ hsBufBs.length ∧
        hsBufBs.length < 2 ^ 64) ∨ (∃ R', (Eq (chMsg.At chPtr) ⋆ R') mR)) :
    TrFrameBytesReadable ro m (SrvWorkMem hs hsBufBs ⋆ P ⋆ Eq mR) chPtr chMsg := by
  rcases hCh with ⟨hnb, hnc, rfl, rfl, hle, hlt⟩ | ⟨R', hR'⟩
  · intro mr hmr
    have hsp : (HsBufMem hs hsBufBs ⋆ ((if hs.work_buf = 0#64 then emp
        else region hs.work_buf (srvWlim hs)) ⋆ P ⋆ Eq mR)) mr := by
      dsimp only [SrvWorkMem] at hmr; fperm hmr
    rw [HsBufMem, ite_eq_left ⟨hnb, hnc⟩] at hsp
    change (bytes hs.hs_buf hsBufBs ⋆ _) mr at hsp
    rw [bytes_split_n hs.hs_buf hsBufBs chLen.toNat hle (by omega)] at hsp
    dsimp only [bytes] at hsp; exact ⟨_, by fperm hsp⟩
  · intro mr hmr
    obtain ⟨m1, _, hu, hd, h1m, rfl⟩ := sep_iff.mp
      (by fperm hmr : ((SrvWorkMem hs hsBufBs ⋆ P) ⋆ Eq mR) mr)
    exact ⟨(SrvWorkMem hs hsBufBs ⋆ P) ⋆ R',
      by fperm (sep_iff.mpr ⟨m1, mR, hu, hd, h1m, hR'⟩ :
        ((SrvWorkMem hs hsBufBs ⋆ P) ⋆ (Eq (chMsg.At chPtr) ⋆ R')) mr)⟩
private theorem shBody_trFrameBytesReadable {ro : RoState} {outWire pos0 : BitVec 64}
    {shRec : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} (hge : 5 ≤ shRec.length)
    (hlt : shRec.length < 2 ^ 64) :
    TrFrameBytesReadable ro m (Eq (shRec.At (outWire + pos0)) ⋆ F)
      (outWire + pos0 + 5#64) (shRec.drop 5) := fun mr hmr => by
  change (bytes (outWire + pos0) shRec ⋆ F) mr at hmr
  rw [bytes_split_n (outWire + pos0) shRec 5 hge (by omega)] at hmr
  dsimp only [bytes] at hmr; exact ⟨_, by fperm hmr⟩
private theorem hsAeadVtablesRo_of_srvAeadStates {ro : RoState} {m : Mem 64} {hs : SSL_HANDSHAKE}
    {c : Tls13Cipher} {rdKeys wrKeys : Tls13TrafficKeys} (hDisj : m.inter ro.mem = ∅)
    (hRd : SrvAeadState ro hs.read_aead (some (c, rdKeys)))
    (hWr : SrvAeadState ro hs.write_aead (some (c, wrKeys))) : HsAeadVtablesRo ro m hs :=
  ⟨fun _ => ⟨hDisj, hRd.2⟩, fun _ => ⟨hDisj, hWr.2⟩⟩
private theorem srvCtxBufPreserved_trans {c3 c2 c1 : SSL_SERVER_CTX}
    (h32 : SrvCtxBufPreserved c3 c2) (h21 : SrvCtxBufPreserved c2 c1) :
    SrvCtxBufPreserved c3 c1 := ⟨srvHsInstallPreserved_trans h32.1 h21.1, h32.2.trans h21.2⟩
private theorem srvCtxBufPreserved_of_core {c' c : SSL_SERVER_CTX}
    (hCore : SrvHsCorePreserved c'.hs c.hs) (hCred : c'.cred = c.cred) :
    SrvCtxBufPreserved c' c ∧ c'.hs.hs_buf_len = c.hs.hs_buf_len := ⟨⟨hCore.1, hCred⟩, hCore.2.2.1⟩
private theorem srvWorkMem_congr_buf {c' c : SSL_SERVER_CTX} {hsBufBs : List UInt8}
    (h : SrvCtxBufPreserved c' c) :
    SrvWorkMem c'.hs hsBufBs = SrvWorkMem c.hs hsBufBs ∧ srvWlim c'.hs = srvWlim c.hs := by
  have hwlim : srvWlim c'.hs = srvWlim c.hs := by
    unfold srvWlim; rw [h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1]
  refine ⟨?_, hwlim⟩
  unfold SrvWorkMem HsBufMem; rw [h.1.2.2.2.1, hwlim, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1]
private theorem trBufMem_congr_buf {c' c : SSL_SERVER_CTX} {trBuf : List UInt8}
    (h : SrvCtxBufPreserved c' c) :
    TrBufMem c'.hs.transcript trBuf = TrBufMem c.hs.transcript trBuf := by
  unfold TrBufMem; rw [h.1.2.2.2.2.2.2.2.1]
private theorem emitShRecBytes_bounds (grp cipher : BitVec 16)
    (sid rand32 pubX pubP : List UInt8) (hSid : sid.length ≤ 32) (hRand : rand32.length = 32)
    (hPubX : pubX.length = 32) (hPubP : pubP.length = 65) :
    5 ≤ (emitShRecBytes grp cipher false sid rand32 pubX pubP).length ∧
    (emitShRecBytes grp cipher false sid rand32 pubX pubP).length ≤ 160 := by
  unfold emitShRecBytes
  by_cases hg : grp = 0x0017#16 <;>
    simp [hg, u16BeBytes_length, u24BeBytes_length, hRand, hPubX, hPubP] <;> omega
private theorem region_out_merge_prefix {outWire pos0 pos outCap : BitVec 64}
    {bs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hPosEq : pos = pos0 + BitVec.ofNat 64 bs.length)
    (hPosLe : pos.toNat ≤ outCap.toNat) (hPosNat : pos.toNat = pos0.toNat + bs.length)
    (hm : (region outWire pos0.toNat ⋆ Eq (bs.At (outWire + pos0)) ⋆
      region (outWire + pos) (outCap.toNat - pos.toNat) ⋆ F) m) :
    (region outWire outCap.toNat ⋆ F) m := by
  have hCapLt := outCap.isLt
  have h1 := srv_region_merge3 (p := outWire) (a := pos0.toNat) (bs := bs)
    (c := outCap.toNat - pos.toNat) (by omega) (by
      have ha1 : outWire + BitVec.ofNat 64 pos0.toNat = outWire + pos0 := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have ha2 : outWire + BitVec.ofNat 64 (pos0.toNat + bs.length) = outWire + pos := by
        rw [← bv64_add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, hPosEq, BitVec.add_assoc]
      rw [ha1, ha2]; fperm hm)
  rwa [show pos0.toNat + bs.length + (outCap.toNat - pos.toNat) = outCap.toNat by omega] at h1
private theorem tlsRecordSealBssl_ok_of_le (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    {seq : UInt64} {content : List UInt8}
    (hseq : seq ≠ UInt64.ofNat (2 ^ 64 - 1)) (hlen : content.length ≤ 16384) :
    tlsRecordSealBssl c keys seq content ssl3RtHandshake 0 =
      .ok (tls13RecordSeal c keys seq content ssl3RtHandshake 0) := by
  unfold tlsRecordSealBssl
  simp [show seq ≠ 18446744073709551615 from hseq, show (ssl3RtHandshake == 0) = false from rfl,
    show ¬ (content.length + 1 + 0 > tls13MaxInnerPlainLen) by change ¬ (_ > 16385); omega]
private theorem tlsRecordSealBssl_err_of_gt (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    {seq : UInt64} {content : List UInt8}
    (hseq : seq ≠ UInt64.ofNat (2 ^ 64 - 1)) (hlen : 16384 < content.length) :
    tlsRecordSealBssl c keys seq content ssl3RtHandshake 0 = .error sslAdRecordOverflow := by
  unfold tlsRecordSealBssl
  simp [show seq ≠ 18446744073709551615 from hseq, show (ssl3RtHandshake == 0) = false from rfl,
    show content.length + 1 + 0 > tls13MaxInnerPlainLen by change _ > 16385; omega]
private theorem ksApp_eq_of_hsToKsState {c : Tls13Cipher} {hs : SSL_HANDSHAKE}
    {ksHs : Tls13KsState} {thFin : List UInt8} (hC : ksHs.cipher = c)
    (hSec : (c0ArrToByteList hs.secret).take c.hash.digestLen = ksHs.secret) :
    let z := List.replicate c.hash.digestLen 0
    let a := ksDeriveApplication (ksAdvance (hsToKsState c hs) z) thFin
    let b := ksDeriveApplication (ksAdvance ksHs z) thFin
    a.secret = b.secret ∧ a.clientTrafficSecret0 = b.clientTrafficSecret0 ∧
    a.serverTrafficSecret0 = b.serverTrafficSecret0 := by
  subst hC; simp [ksDeriveApplication, ksAdvance, hsToKsState, hSec]

/-! ## 2. Pure ECDHE Refinement, `SrvCtxMatchesPure` Fail-Closed, & `flt_fail` Discharge -/

private theorem srvP256KeygenSec1_length {priv pub : List UInt8}
    (h : srvP256KeygenSec1 priv = some pub) : pub.length = 65 := by
  unfold srvP256KeygenSec1 at h; split at h
  · split at h <;> first | (injection h with heq; subst heq; simp [decodeBytesAux_length]) | cases h
  · cases h
private theorem srvP256EcdhSec1_length {priv peer sh : List UInt8}
    (h : srvP256EcdhSec1 priv peer = some sh) : sh.length = 32 := by
  unfold srvP256EcdhSec1 at h; split at h
  · dsimp only at h
    split at h <;> first | (injection h with heq; subst heq; simp [decodeBytesAux_length]) | cases h
  · cases h
private theorem srvX25519Ecdh_length {priv peer sh : List UInt8}
    (h : srvX25519Ecdh priv peer = some sh) : sh.length = 32 := by
  unfold srvX25519Ecdh at h; split at h
  · cases h
  · dsimp only at h; split at h
    · cases h
    · injection h with heq; subst heq; exact X25519.x25519Spec_length _ _
private def SrvHsCommonMeta (a b : SSL_HANDSHAKE) : Prop :=
  a.in_handshake = b.in_handshake ∧ a.is_server = b.is_server ∧ a.hrr_received = b.hrr_received ∧
  a.finished_verified = b.finished_verified ∧ a.selected_group = b.selected_group ∧
  a.legacy_session_id_len = b.legacy_session_id_len ∧ a.legacy_session_id = b.legacy_session_id ∧
  a.server_random = b.server_random ∧ a.empty_record_count = b.empty_record_count ∧
  a.warning_alert_count = b.warning_alert_count ∧ a.consec_ccs_count = b.consec_ccs_count ∧
  a.peer_alert_received = b.peer_alert_received ∧ a.hs_has_unprocessed = b.hs_has_unprocessed ∧
  a.peer_pubkey = b.peer_pubkey ∧ a.peer_ecdhe_p256 = b.peer_ecdhe_p256 ∧
  a.resumption_master_secret = b.resumption_master_secret ∧ a.last_alert = b.last_alert
private def EcdhePreserved (hs1 hs0 : SSL_HANDSHAKE) : Prop :=
  SrvHsInstallPreserved hs1 hs0 ∧ (SrvHsCommonMeta hs1 hs0 ∧ hs1.ccs_sent = hs0.ccs_sent) ∧
  hs1.hs_buf_len = hs0.hs_buf_len ∧ hs1.read_aead = hs0.read_aead ∧
  hs1.write_aead = hs0.write_aead ∧ hs1.cipher_id = hs0.cipher_id ∧
  hs1.hash_len = hs0.hash_len ∧ hs1.key_len = hs0.key_len ∧
  hs1.dead = hs0.dead ∧ hs1.transcript = hs0.transcript
private theorem ep_p256_err (hs : SSL_HANDSHAKE) p q :
    EcdhePreserved ((hs.set_ecdhe_private p).set_ecdhe_public_p256 q) hs :=
  ⟨srvHsInstallPreserved_refl _, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem ep_p256 (hs : SSL_HANDSHAKE) p q s :
    EcdhePreserved (((hs.set_ecdhe_private p).set_ecdhe_public_p256 q).set_ecdhe_shared s) hs :=
  ⟨srvHsInstallPreserved_refl _, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem ep_x25519 (hs : SSL_HANDSHAKE) x s :
    EcdhePreserved ((hs.set_ecdhe_public x).set_ecdhe_shared s) hs :=
  ⟨srvHsInstallPreserved_refl _, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem srvComputeEcdhe_refine {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) :
    (∃ al1 hs1 stE, srvComputeEcdhePure ctx.hs = .err al1 hs1 ∧
      srvComputeEcdheState st = .err al1 stE ∧ (-al1).toInt < 0 ∧ EcdhePreserved hs1 ctx.hs ∧
      srvFailPure stE al1 = srvFailPure st al1) ∨
    (∃ hs1 stE, srvComputeEcdhePure ctx.hs = .ok hs1 ∧ srvComputeEcdheState st = .ok stE ∧
      EcdhePreserved hs1 ctx.hs ∧ c0ArrToByteList hs1.ecdhe_private = stE.ecdhePrivate ∧
      c0ArrToByteList hs1.ecdhe_public = stE.ecdhePublicX ∧
      c0ArrToByteList hs1.ecdhe_public_p256 = stE.ecdhePublicP ∧
      c0ArrToByteList hs1.ecdhe_shared = stE.ecdheShared ∧ StEcdheUpd st stE) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hGrp, _, _, _, _, _, hPriv, hPubX, hPubP, hPeerX,
    hPeerP, _⟩ := hM
  unfold srvComputeEcdhePure srvComputeEcdheState; rw [hGrp, hPriv, hPeerX, hPeerP]
  by_cases hg : st.selectedGroup = 0x0017#16
  · simp only [hg, ↓reduceIte]
    cases hKg1 : srvP256KeygenSec1 st.ecdhePrivate with
    | some pub65 =>
      have h65 := srvP256KeygenSec1_length hKg1; simp only [hPriv]
      cases hEc : srvP256EcdhSec1 st.ecdhePrivate st.peerPubP with
      | none => exact Or.inl ⟨47#32, _, _, rfl, rfl, by decide, ep_p256 ctx.hs _ _ _,
          by simp [srvFailPure, hg]⟩
      | some sh32 =>
        exact Or.inr ⟨_, _, rfl, rfl, ep_p256 ctx.hs _ _ _, hPriv, hPubX,
          c0ArrToByteList_fromBytes 65 pub65 h65,
          c0ArrToByteList_fromBytes 32 sh32 (srvP256EcdhSec1_length hEc),
          by cases st; simp at hg; subst hg; rfl⟩
    | none =>
      have hClamp : c0ArrToByteList (p256ClampPrivate ctx.hs.ecdhe_private) =
          p256ClampBytes st.ecdhePrivate := by rw [p256ClampPrivate_toByteList, hPriv]
      simp only [hClamp]
      cases hKg2 : srvP256KeygenSec1 (p256ClampBytes st.ecdhePrivate) with
      | none => exact Or.inl ⟨80#32, _, _, rfl, rfl, by decide, ep_p256_err ctx.hs _ _,
          by simp [srvFailPure, hg]⟩
      | some pub65 =>
        have h65 := srvP256KeygenSec1_length hKg2
        cases hEc : srvP256EcdhSec1 (p256ClampBytes st.ecdhePrivate) st.peerPubP with
        | none => exact Or.inl ⟨47#32, _, _, rfl, rfl, by decide, ep_p256 ctx.hs _ _ _,
            by simp [srvFailPure, hg]⟩
        | some sh32 =>
          exact Or.inr ⟨_, _, rfl, rfl, ep_p256 ctx.hs _ _ _, hClamp, hPubX,
            c0ArrToByteList_fromBytes 65 pub65 h65,
            c0ArrToByteList_fromBytes 32 sh32 (srvP256EcdhSec1_length hEc),
            by cases st; simp at hg; subst hg; rfl⟩
  · simp only [hg, ↓reduceIte]
    cases hEc : srvX25519Ecdh st.ecdhePrivate st.peerPubX with
    | none => exact Or.inl ⟨47#32, _, _, rfl, rfl, by decide, ep_x25519 ctx.hs _ _, rfl⟩
    | some sh32 =>
      exact Or.inr ⟨_, _, rfl, rfl, ep_x25519 ctx.hs _ _, hPriv,
        c0ArrToByteList_fromBytes 32 _ (X25519.encodeUCoordinate_length _), hPubP,
        c0ArrToByteList_fromBytes 32 sh32 (srvX25519Ecdh_length hEc), by cases st; rfl⟩
private def SrvHsMetaRel (hs : SSL_HANDSHAKE) (st : SrvPureState) : Prop :=
  decide (hs.in_handshake ≠ 0#8) = st.inHandshake ∧ decide (hs.is_server ≠ 0#8) = st.isServer ∧
  decide (hs.hrr_received ≠ 0#8) = st.hrrReceived ∧
  decide (hs.finished_verified ≠ 0#8) = st.finishedVerified ∧
  decide (hs.ccs_sent ≠ 0#8) = st.ccsSent ∧ hs.cipher_id = st.cipherId ∧
  hs.selected_group = st.selectedGroup ∧ hs.hash_len.toNat = st.hashLen ∧
  hs.key_len.toNat = st.keyLen ∧ hs.legacy_session_id_len = st.legacySidLen ∧
  c0ArrToByteList hs.legacy_session_id = st.legacySid ∧
  c0ArrToByteList hs.server_random = st.serverRandom ∧
  hs.empty_record_count = st.emptyRecCount ∧ hs.warning_alert_count = st.warnAlertCount ∧
  hs.consec_ccs_count = st.consecCcsCount ∧ hs.peer_alert_received = st.peerAlertReceived ∧
  decide (hs.hs_has_unprocessed ≠ 0#8) = st.hsHasUnprocessed
private theorem srvCtxMatches_failClosed {ro : RoState} {ctxPtr : BitVec 64}
    {ctx ctxCur : SSL_SERVER_CTX} {hsBufBs trBuf trBufCur : List UInt8}
    {st stCur : SrvPureState} (alert : BitVec 32)
    (hM0 : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hBuf : SrvCtxBufPreserved ctxCur ctx) (hHsBuf : ctxCur.hs.hs_buf_len = ctx.hs.hs_buf_len)
    (hSend : decide (ctxCur.send_ccs ≠ 0#32) = stCur.sendCcs)
    (hTrWf : TrBufWf ctxCur.hs.transcript trBufCur) (hMeta : SrvHsMetaRel ctxCur.hs stCur)
    (hBufSt : stCur.hsBufEnabled = st.hsBufEnabled ∧ stCur.hsBufCap = st.hsBufCap ∧
      stCur.hsBuf = st.hsBuf ∧ stCur.workCap = st.workCap ∧ stCur.wlim = st.wlim) :
    SrvCtxMatchesPure ro ctxPtr (srvCtxFailClosed ctxCur alert) hsBufBs
      (fltFailTrBuf ctxCur.hs.transcript trBufCur) (srvFailPure stCur alert) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hHbEn0, hHbProps0, hWc0, hWl0, _⟩ := hM0
  obtain ⟨mIn, mSrv, mHrr, mFin, mCcs, mCiph, mGrp, mHl, mKl, mSidL, mSid, mRand, mEmp, mWarn,
    mCcsC, mPeerAl, mUnp⟩ := hMeta
  obtain ⟨bEn, bCap, bBuf, bWc, bWl⟩ := hBufSt
  have ⟨_, hWlimEq⟩ := srvWorkMem_congr_buf (hsBufBs := hsBufBs) hBuf; have hInst := hBuf.1
  have hTrWf' : TrBufWf (srvCtxFailClosed ctxCur alert).hs.transcript
      (fltFailTrBuf ctxCur.hs.transcript trBufCur) := by
    by_cases h0 : ctxCur.hs.transcript.buffer = 0#64
    · exact Or.inl h0
    · right; rcases hTrWf with hb0 | ⟨hcap, hle, hlt⟩
      · exact absurd hb0 h0
      · have hLenEq : (fltFailTrBuf ctxCur.hs.transcript trBufCur).length = trBufCur.length := by
          dsimp only [fltFailTrBuf]; split
          · rw [List.length_append, List.length_replicate, List.length_drop]; omega
          · rfl
        exact ⟨by change ctxCur.hs.transcript.buffer_cap = _; rw [hLenEq]; exact hcap,
          by change (0#64 : BitVec 64).toNat ≤ _; simp, by omega⟩
  refine ⟨rfl, hSend, rfl, rfl, rfl, mIn, mSrv, mHrr, mFin, mCcs, mCiph, mGrp, mHl, mKl, mSidL,
    mSid, mRand, c0ArrToByteList_zero 32, c0ArrToByteList_zero 32, c0ArrToByteList_zero 65,
    c0ArrToByteList_zero 32, c0ArrToByteList_zero 65, c0ArrToByteList_zero 32,
    (fun _ h => by cases h), (fun _ h => by cases h), mEmp, mWarn, mCcsC, mPeerAl, rfl, mUnp,
    (by change decide (ctxCur.hs.hs_buf ≠ 0#64 ∧ ctxCur.hs.hs_buf_cap ≠ 0#64) = stCur.hsBufEnabled
        rw [hInst.2.2.2.2.2.1, hInst.2.2.2.2.2.2.1, bEn]; exact hHbEn0),
    (fun hEn => by
      change stCur.hsBufEnabled = true at hEn
      obtain ⟨h1, h2, h3, h4, h5⟩ := hHbProps0 (by rwa [bEn] at hEn)
      change hsBufBs.length = ctxCur.hs.hs_buf_cap.toNat ∧
        ctxCur.hs.hs_buf_cap.toNat = stCur.hsBufCap ∧
        ctxCur.hs.hs_buf_len.toNat = stCur.hsBuf.length ∧ stCur.hsBuf.length ≤ stCur.hsBufCap ∧
        hsBufBs.take stCur.hsBuf.length = stCur.hsBuf
      rw [hInst.2.2.2.2.2.2.1, hHsBuf, bCap, bBuf]; exact ⟨h1, h2, h3, h4, h5⟩),
    (by change ctxCur.hs.work_cap.toNat = stCur.workCap; rw [hInst.2.2.2.2.1, bWc]; exact hWc0),
    (by change srvWlim (hsFailClosed ctxCur.hs alert) = stCur.wlim
        rw [show srvWlim (hsFailClosed ctxCur.hs alert) = srvWlim ctxCur.hs from rfl, hWlimEq, bWl]
        exact hWl0),
    rfl, (fun _ _ _ h => by cases h), rfl, (fun _ _ _ h => by cases h), (fun h => by cases h),
    (fun _ => ⟨hTrWf', rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩),
    (fun h => by cases h.2)⟩
private theorem flt_fail_ro_disj {ro : RoState} {ctxPtr : BitVec 64} {ctxCur ctxF : SSL_SERVER_CTX}
    {trBufCur trBuf' : List UInt8} {F : Mem 64 → Prop} {mCur : Mem 64}
    (hDisj : mCur.inter ro.mem = ∅)
    (hLen : ctxCur.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBufCur.length)
    (hm : (Eq (ctxCur.At ctxPtr) ⋆ TrBufMem ctxCur.hs.transcript trBufCur ⋆ F) mCur) :
    ∃ mF : Mem 64, F mF ∧
      (Eq (ctxCur.At ctxPtr) ⋆ TrBufMem ctxCur.hs.transcript trBufCur ⋆ Eq mF) mCur ∧
      ∀ m1, (Eq (ctxF.At ctxPtr) ⋆ TrBufMem ctxCur.hs.transcript trBuf' ⋆ Eq mF) m1 →
        (Eq (ctxF.At ctxPtr) ⋆ TrBufMem ctxCur.hs.transcript trBuf' ⋆ F) m1 ∧
        m1.inter ro.mem = ∅ := by
  obtain ⟨mCT, mF, hu, hd, hCT, hF⟩ := sep_iff.mp
    (by fperm hm : ((Eq (ctxCur.At ctxPtr) ⋆ TrBufMem ctxCur.hs.transcript trBufCur) ⋆ F) mCur)
  refine ⟨mF, hF, by fperm (sep_iff.mpr ⟨mCT, mF, hu, hd, hCT, rfl⟩), fun m1 hm1 => ?_⟩
  obtain ⟨mCT1, _, hu1, hd1, hCT1, rfl⟩ := sep_iff.mp
    (by fperm hm1 : ((Eq (ctxF.At ctxPtr) ⋆ TrBufMem ctxCur.hs.transcript trBuf') ⋆ Eq mF) m1)
  refine ⟨by fperm (sep_iff.mpr ⟨mCT1, mF, hu1, hd1, hCT1, hF⟩), ?_⟩
  rw [← hu1]; refine inter_union_empty ?_ (inter_of_union_right (hu ▸ hDisj))
  obtain ⟨_, mT0, hu0, _, rfl, hT0⟩ := sep_iff.mp hCT
  obtain ⟨_, mT1, hu2, _, rfl, hT1⟩ := sep_iff.mp hCT1
  have hCTd : ((ctxCur.At ctxPtr).union mT0).inter ro.mem = ∅ :=
    hu0 ▸ inter_of_union_left (hu ▸ hDisj)
  rw [← hu2]; refine inter_union_empty (at_inter_empty_of_len_eq
    ((SSL_SERVER_CTX.toBytes_length ctxCur).trans (SSL_SERVER_CTX.toBytes_length ctxF).symm)
    (inter_of_union_left hCTd)) ?_
  by_cases hb0 : ctxCur.hs.transcript.buffer = 0#64
  · rw [TrBufMem, ite_eq_left hb0, ← eq_empty_eq_emp] at hT1; rw [← hT1]
    exact Std.ExtHashMap.ext_getElem? fun _ => by simp
  · rw [TrBufMem, ite_eq_right hb0] at hT0 hT1; rw [← hT1]
    exact at_inter_empty_of_len_eq (hLen hb0).symm (hT0 ▸ inter_of_union_right hCTd)

section FltShared
variable {ro : RoState} {ctxPtr outWire outLenPtr outCap pos0 : BitVec 64}
  {ctx : SSL_SERVER_CTX} {hsBufBs : List UInt8} {mR : Mem 64} {X : XPost}
private theorem flt_fail_discharge {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {posCur : BitVec 64}
    {posErr : Nat} {alertArg : Arg Val i32} {ctxCur : SSL_SERVER_CTX} {stF : SrvPureState}
    {trBufCur : List UInt8} {R : Mem 64 → Prop} {mCur : Mem 64}
    (hFail : Γ.Has "flt_fail" (fltFailSpec ro)) (hCtxV : CtxPtrValid ctxPtr)
    (hBufPres : SrvCtxBufPreserved ctxCur ctx) (hHsBufL : ctxCur.hs.hs_buf_len = ctx.hs.hs_buf_len)
    (hInLen : ctxCur.in_len = 0#64) (hVtab : HsAeadVtablesRo ro mCur ctxCur.hs)
    (hTrWf : TrBufWf ctxCur.hs.transcript trBufCur) (hDisj : mCur.inter ro.mem = ∅)
    (hPosEq : posCur = BitVec.ofNat 64 posErr) (hR : R mR)
    (hMatchF : SrvCtxMatchesPure ro ctxPtr (srvCtxFailClosed ctxCur alertArg.val) hsBufBs
      (fltFailTrBuf ctxCur.hs.transcript trBufCur) stF)
    (hm : FltErrMem ctxPtr outWire outLenPtr outCap posCur ctx ctxCur hsBufBs trBufCur mR mCur)
    (hSpecErr : FltFailQ ro ctxPtr outWire outLenPtr outCap ctx hsBufBs R Q
      alertArg.val posErr stF) :
    wpRoInd ro Γ Ψ Q X (fltFailCall ctxPtr alertArg) mCur := by
  refine wpRoInd_call_flt _ (hFail _ mCur _ X ?_) (fun _ _ h => h); dsimp only [vals, Arg.val]
  have hTrBufEq : ctxCur.hs.transcript.buffer = ctx.hs.transcript.buffer :=
    hBufPres.1.2.2.2.2.2.2.2.1
  let ctxF := srvCtxFailClosed ctxCur alertArg.val
  let trBuf' := fltFailTrBuf ctxCur.hs.transcript trBufCur
  have hTrLen : ctxCur.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBufCur.length := by
    intro hnn; dsimp only [trBuf', fltFailTrBuf]; split
    · rcases hTrWf with h0 | ⟨_, hle, _⟩
      · exact absurd h0 hnn
      · rw [List.length_append, List.length_replicate, List.length_drop]; omega
    · rfl
  obtain ⟨mF, _, hm0, hPost⟩ := flt_fail_ro_disj (ctxF := ctxF) (trBuf' := trBuf') hDisj hTrLen
    (by rw [TrBufMem, hTrBufEq, ← TrBufMem]; fperm hm :
      (Eq (ctxCur.At ctxPtr) ⋆ TrBufMem ctxCur.hs.transcript trBufCur ⋆
        (SrvWorkMem ctx.hs hsBufBs ⋆ region outWire outCap.toNat ⋆
          cell64 outLenPtr posCur ⋆ Eq mR)) mCur)
  refine ⟨ctxCur, trBufCur, Eq mF, hCtxV.1, hTrWf, hVtab, hm0, fun m' hm' => ?_⟩
  obtain ⟨hm'F, hDisj'⟩ := hPost m' hm'
  have hm'R : (Eq (ctxF.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
      region outWire outCap.toNat ⋆ cell64 outLenPtr (BitVec.ofNat 64 posErr) ⋆ R) m' := by
    rw [TrBufMem, hTrBufEq, ← TrBufMem, hPosEq] at hm'F; fperm (sep_eq_to_R_flt hR (by fperm hm'F))
  sym => fsteps_nogrp; tactic =>
    exact hSpecErr ctxF trBuf' m'
      (srvCtxBufPreserved_trans ⟨srvHsInstallPreserved_refl _, rfl⟩ hBufPres)
      hHsBufL hInLen hDisj' hMatchF hm'R

/-! ## 3. Modular Call-Site Helpers (`ecdhe`, `emit_sh`, `tr_init`, `tr_upd`) -/

private theorem flt_ecdhe_pre {trBuf : List UInt8} {m1 : Mem 64} (hDisj1 : m1.inter ro.mem = ∅)
    (hm1 : FltErrMem ctxPtr outWire outLenPtr outCap pos0 ctx (ctx.set_in_len 0#64) hsBufBs
      trBuf mR m1) :
    let ctxIn0 := ctx.set_in_len 0#64
    let P_ecdhe : Post [i32] := fun r m2 =>
      match srvComputeEcdhePure ctx.hs with
      | .ok hs1 => r.fst = 1#32 ∧ m2.inter ro.mem = ∅ ∧
        FltErrMem ctxPtr outWire outLenPtr outCap pos0 ctx (ctxIn0.set_hs hs1) hsBufBs trBuf mR m2
      | .err al hs1 => r.fst = -al ∧ m2.inter ro.mem = ∅ ∧
        FltErrMem ctxPtr outWire outLenPtr outCap pos0 ctx (ctxIn0.set_hs hs1) hsBufBs trBuf mR m2
    srvComputeEcdheSpec (ctxPtr, ()) m1 P_ecdhe X := by
  intro ctxIn0 P_ecdhe
  obtain ⟨mE, _, hm1E, hEcdheDisj⟩ := hs_update_preserves_ro_disj hDisj1 (by
    dsimp only [FltErrMem] at hm1; rw [flt_ctx_split_hs] at hm1; fperm hm1 :
      (Eq (ctx.hs.At ctxPtr) ⋆ (Eq ((ctxIn0.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
        SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        region outWire outCap.toNat ⋆ cell64 outLenPtr pos0 ⋆ Eq mR)) m1)
  refine ⟨ctx.hs, Eq mE, hm1E, ?_⟩
  cases hEc : srvComputeEcdhePure ctx.hs with
  | ok hs1 | err _ hs1 =>
    intro m2 hm2; obtain ⟨hm2F, hDisj2⟩ := hEcdheDisj hs1 m2 hm2
    dsimp only [P_ecdhe]; rw [hEc]
    exact ⟨rfl, hDisj2, by dsimp only [FltErrMem]; rw [← flt_ctx_repack_hs]; fperm hm2F⟩
private theorem flt_emit_sh_pre {hs1 : SSL_HANDSHAKE} {trBuf : List UInt8} {m2 : Mem 64}
    (hHsV : HsPtrValid ctxPtr) (hOutNN : outWire ≠ 0#64) (hOutLenNN : outLenPtr ≠ 0#64)
    (hSidLe : ctx.hs.legacy_session_id_len.toNat ≤ 32) (hPos0Le : pos0.toNat ≤ outCap.toNat)
    (hCap256 : 256 ≤ outCap.toNat - pos0.toNat) (hE : EcdhePreserved hs1 ctx.hs)
    (hDisj2 : m2.inter ro.mem = ∅)
    (hm2Sp : (Eq (((ctx.set_in_len 0#64).set_hs hs1).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf ⋆ region outWire pos0.toNat ⋆
      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos0 ⋆ Eq mR) m2) :
    let sid := (c0ArrToByteList ctx.hs.legacy_session_id).take ctx.hs.legacy_session_id_len.toNat
    let shRec := emitShRecBytes ctx.hs.selected_group ctx.hs.cipher_id false sid
      (c0ArrToByteList ctx.hs.server_random)
      (c0ArrToByteList hs1.ecdhe_public) (c0ArrToByteList hs1.ecdhe_public_p256)
    let pos1 := pos0 + BitVec.ofNat 64 shRec.length
    let P_sh : Post [i32] := fun _ m3 => m3.inter ro.mem = ∅ ∧
      FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos1 ctx
        ((ctx.set_in_len 0#64).set_hs hs1) hsBufBs trBuf shRec mR m3
    bsslEmitTls13ShRecSpec ro
      (ctxPtr, ctxPtr + 2280#64 + BitVec.signExtend 64 (0 : BitVec 32),
        BitVec.setWidth 64 ctx.hs.legacy_session_id_len,
        ctxPtr + 2072#64 + BitVec.signExtend 64 (0 : BitVec 32), outWire, outLenPtr, ())
      m2 P_sh X := by
  intro sid shRec pos1 P_sh; let ctxIn0 := ctx.set_in_len 0#64
  have hShBnd : 5 ≤ shRec.length ∧ shRec.length ≤ 160 := emitShRecBytes_bounds
    ctx.hs.selected_group ctx.hs.cipher_id sid (c0ArrToByteList ctx.hs.server_random)
    (c0ArrToByteList hs1.ecdhe_public) (c0ArrToByteList hs1.ecdhe_public_p256)
    (by dsimp only [sid]; rw [List.length_take]; omega)
    (c0ArrToByteList_length _) (c0ArrToByteList_length _) (c0ArrToByteList_length _)
  have hShEq1 : emitShRecBytes hs1.selected_group hs1.cipher_id false sid
      (c0ArrToByteList ctx.hs.server_random) (c0ArrToByteList hs1.ecdhe_public)
      (c0ArrToByteList hs1.ecdhe_public_p256) = shRec := by
    dsimp only [shRec]; rw [hE.2.1.1.2.2.2.2.1, hE.2.2.2.2.2.1]
  let F_sh_tail : Mem 64 → Prop := Eq ((ctxIn0.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
    SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ region outWire pos0.toNat ⋆ Eq mR
  let F_sh : Mem 64 → Prop := Eq (hs1.toBytes.At ctxPtr) ⋆ F_sh_tail
  obtain ⟨mFsh, hFsh, hm2Sh0, _⟩ := sep_preserve_ro_disj (roMem := ro.mem)
    (by rw [← flt_ctx_repack_hs] at hm2Sp; fperm hm2Sp :
      (region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ (cell64 outLenPtr pos0 ⋆ F_sh)) m2)
  obtain ⟨mCell0, mRestSh, huCs, hdCs, hCell0, hRestSh⟩ := sep_iff.mp hFsh
  have hm2ShR : (region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
      cell64 outLenPtr pos0 ⋆ Eq mRestSh) m2 := by
    obtain ⟨mReg0, _, huR0, hdR0, hReg0, rfl⟩ := sep_iff.mp hm2Sh0
    fperm (sep_iff.mpr ⟨mReg0, mFsh, huR0, hdR0, hReg0,
      sep_iff.mpr ⟨mCell0, mRestSh, huCs, hdCs, hCell0, rfl⟩⟩)
  dsimp only [bsslEmitTls13ShRecSpec]; have hlt := ctx.hs.legacy_session_id_len.isLt
  have hSidZext : (BitVec.setWidth 64 ctx.hs.legacy_session_id_len &&& 0xff#64).toNat =
      ctx.hs.legacy_session_id_len.toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : ctx.hs.legacy_session_id_len.toNat < 2 ^ 64),
      show (0xff#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  have hNotHrr : ((BitVec.setWidth 64 ctx.hs.legacy_session_id_len >>> 8) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : ctx.hs.legacy_session_id_len.toNat < 2 ^ 64),
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rw [hSidZext, hNotHrr, show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl,
    BitVec.add_zero, BitVec.add_zero]
  have hNoRej : ¬ (ctxPtr = 0#64 ∨ ctxPtr + 2072#64 = 0#64 ∨ outWire = 0#64 ∨ outLenPtr = 0#64 ∨
      32 < ctx.hs.legacy_session_id_len.toNat ∨
      (0 < ctx.hs.legacy_session_id_len.toNat ∧ ctxPtr + 2280#64 = 0#64)) := by
    rintro (h | h | h | h | h | ⟨_, h⟩)
    · exact hHsV.1 h
    · exact ptr_add_ne_zero hHsV.1 hHsV.2 (by decide) h
    · exact hOutNN h
    · exact hOutLenNN h
    · omega
    · exact ptr_add_ne_zero hHsV.1 hHsV.2 (by decide) h
  rw [ite_eq_right hNoRej, show decide ((0#64 : BitVec 64) ≠ 0#64) = false from rfl]
  refine ⟨hs1, sid, c0ArrToByteList ctx.hs.server_random, pos0, outCap.toNat - pos0.toNat,
    Eq mRestSh, by dsimp only [sid]; rw [List.length_take, c0ArrToByteList_length]; omega,
    c0ArrToByteList_length _, by rw [hShEq1]; omega, by have := outCap.isLt; omega, hm2ShR,
    Or.inl (fun mr (hmr : mRestSh = mr) => ⟨F_sh_tail, hmr ▸ hRestSh⟩), ?_, ?_, fun m3 hm3 => ?_⟩
  · left; intro mr (hmr : mRestSh = mr); subst hmr
    have hf := sep_slice_focus ctxPtr hs1.toBytes 2752 2072 32 _ mRestSh
      (SSL_HANDSHAKE.toBytes_length hs1) (by decide) (by decide) (by fperm hRestSh)
    rw [SSL_HANDSHAKE.slice_server_random, hE.2.1.1.2.2.2.2.2.2.2.1] at hf
    exact ⟨_, hf⟩
  · intro _; left; intro mr (hmr : mRestSh = mr); subst hmr
    have hf := sep_slice_focus ctxPtr hs1.toBytes 2752 2280 ctx.hs.legacy_session_id_len.toNat
      _ mRestSh (SSL_HANDSHAKE.toBytes_length hs1) (by omega) (by decide) (by fperm hRestSh)
    have h1 := SSL_HANDSHAKE.slice_legacy_session_id hs1
    rw [hE.2.1.1.2.2.2.2.2.2.1] at h1
    rw [show (hs1.toBytes.drop 2280).take ctx.hs.legacy_session_id_len.toNat = sid by
      dsimp only [sid, c0ArrToByteList]; rw [← h1, List.take_take, Nat.min_eq_left hSidLe]] at hf
    exact ⟨_, hf⟩
  · rw [hShEq1] at hm3
    have hPos1Nat : pos1.toNat = pos0.toNat + shRec.length := by
      dsimp only [pos1]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by have := outCap.isLt; omega)]
    have hDisj3 : m3.inter ro.mem = ∅ := by
      have h := srv_region_merge_eq (p := outWire + pos0) (bs := shRec)
        (rem := outCap.toNat - pos0.toNat - shRec.length)
        (by have := outCap.isLt; omega) (by fperm hm3)
      rw [show shRec.length + (outCap.toNat - pos0.toNat - shRec.length) =
        outCap.toNat - pos0.toNat by omega] at h
      obtain ⟨_, mCR3, hu3, _, ⟨bs3, hl3, rfl⟩, hCR3⟩ := sep_iff.mp (by fperm h :
        (region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
          (cell64 outLenPtr pos1 ⋆ Eq mRestSh)) m3)
      obtain ⟨mC3, _, huC3, _, hC3, rfl⟩ := sep_iff.mp hCR3; rw [← hu3, ← huC3]
      have hDFsh : (mCell0.union mRestSh).inter ro.mem = ∅ := by
        obtain ⟨_, _, hu0, _, _, rfl⟩ := sep_iff.mp hm2Sh0
        rw [huCs]; exact inter_of_union_right (hu0 ▸ hDisj2)
      have hDC3 : mC3.inter ro.mem = ∅ := by
        rw [← show (Int.toBytes 8 pos1.toInt).At outLenPtr = mC3 from hC3]
        exact at_inter_empty_of_len_eq
          ((Int.toBytes_length 8 _).trans (Int.toBytes_length 8 _).symm)
          (by rw [show (Int.toBytes 8 pos0.toInt).At outLenPtr = mCell0 from hCell0]
              exact inter_of_union_left hDFsh)
      exact inter_union_empty (region_inter_empty_of_sep hm2Sh0 hDisj2 bs3 hl3)
        (inter_union_empty hDC3 (inter_of_union_right hDFsh))
    refine ⟨hDisj3, ?_⟩
    have h1 := sep_eq_to_R_flt hRestSh (by fperm hm3 :
      ((Eq (shRec.At (outWire + pos0)) ⋆ region (outWire + pos0 + BitVec.ofNat 64 shRec.length)
          (outCap.toNat - pos0.toNat - shRec.length) ⋆ cell64 outLenPtr pos1) ⋆ Eq mRestSh) m3)
    rw [show outWire + pos0 + BitVec.ofNat 64 shRec.length = outWire + pos1 by
        dsimp only [pos1]; rw [BitVec.add_assoc],
      show outCap.toNat - pos0.toNat - shRec.length = outCap.toNat - pos1.toNat by omega] at h1
    dsimp only [F_sh, F_sh_tail] at h1; dsimp only [FltOutMem]; rw [← flt_ctx_repack_hs]; fperm h1
private theorem tr_struct_update_ro_disj {ro : RoState} {trPtr bufPtr : BitVec 64}
    {bt bt' : BufferedTranscript} {cid? cid?' : Option Tls13Cipher} {mTr0 mR0 m m' : Mem 64}
    (hu0 : mTr0.union mR0 = m) (hDisj : m.inter ro.mem = ∅)
    (hSt0 : TranscriptStructMem ro trPtr bt cid? bufPtr mTr0)
    (hm' : (TranscriptStructMem ro trPtr bt' cid?' bufPtr ⋆ Eq mR0) m') :
    m'.inter ro.mem = ∅ := by
  obtain ⟨mTr', _, hu', _, hSt', rfl⟩ := sep_iff.mp hm'
  obtain ⟨tr0, hEq0, _⟩ := transcriptStructMem_to_struct hSt0
  obtain ⟨tr', hEq', _⟩ := transcriptStructMem_to_struct hSt'
  rw [← hu0] at hDisj; rw [← hu', hEq']
  exact inter_union_empty (at_inter_empty_of_len_eq
    ((SSL_TRANSCRIPT.toBytes_length tr0).trans (SSL_TRANSCRIPT.toBytes_length tr').symm)
    (by change mTr0 = tr0.toBytes.At trPtr at hEq0; rw [← hEq0]; exact inter_of_union_left hDisj))
    (inter_of_union_right hDisj)
private theorem tr_init_hash_ok_props {hs1 : SSL_HANDSHAKE} {bt : BufferedTranscript}
    {cid? : Option Tls13Cipher} {chMsg certDer trBuf : List UInt8} {c : Tls13Cipher} {m1 : Mem 64}
    (hTr : SrvTrWf ro ctxPtr hs1 bt cid? trBuf) (hErrF : bt.err = false) (hMd0 : bt.md? = none)
    (hCiph : cipherIdToCipher? hs1.cipher_id = some c)
    (hBound : bt.buffer.length + bt.hashedMsgs.length + chMsg.length + certDer.length + 512 <
      maxHashMsgBytes c.hash) (hDisj : m1.inter ro.mem = ∅) {F : Mem 64 → Prop}
    (hm : (Eq (hs1.At ctxPtr) ⋆ TrBufMem hs1.transcript trBuf ⋆ F) m1) :
    ∃ (R1 : Mem 64 → Prop), bt.buffer.length < maxHashMsgBytes c.hash ∧
      (TranscriptStructMem ro (ctxPtr + 48#64) bt none hs1.transcript.buffer ⋆
        Eq (bt.buffer.At hs1.transcript.buffer) ⋆ R1) m1 ∧
      let bt' := (bt.initHash (UInt16.ofBitVec hs1.cipher_id)).2
      ∀ m2, (TranscriptStructMem ro (ctxPtr + 48#64) bt' (some c) hs1.transcript.buffer ⋆
          Eq ((List.replicate bt.buffer.length 0).At hs1.transcript.buffer) ⋆ R1) m2 →
        ∃ (tr2 : SSL_TRANSCRIPT) (trBuf2 : List UInt8),
          tr2.buffer = hs1.transcript.buffer ∧ tr2.buffer_cap = hs1.transcript.buffer_cap ∧
          SrvTrWf ro ctxPtr (hs1.set_transcript tr2) bt' (some c) trBuf2 ∧ m2.inter ro.mem = ∅ ∧
          (Eq ((hs1.set_transcript tr2).At ctxPtr) ⋆ TrBufMem hs1.transcript trBuf2 ⋆ F) m2 := by
  have hCid0 : cid? = none := by have h := hTr.1.2.2; rw [hMd0] at h; exact h.1
  have hTrSt : (TranscriptStructMem ro (ctxPtr + 48#64) bt none hs1.transcript.buffer ⋆
      (Eq ((hs1.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
       Eq ((hs1.toBytes.take 48).At ctxPtr) ⋆ TrBufMem hs1.transcript trBuf ⋆ F)) m1 :=
    sep_of_eq_m (hCid0 ▸ hTr.1) (by fperm (hs_split_transcript ctxPtr hs1 (by fperm hm)))
  have ⟨hbc1, _⟩ := hs_transcript_fields_of_srvTrWf hTr
  have hBt'Props : let bt' := (bt.initHash (UInt16.ofBitVec hs1.cipher_id)).2
      bt'.bufferCap = bt.bufferCap ∧ bt'.buffer = [] := by
    dsimp only [BufferedTranscript.initHash]
    simp [hErrF, hMd0, show cipherFromId? _ = some c from hCiph]
  by_cases hb0 : hs1.transcript.buffer = 0#64
  · have hcap0 := hTr.2.2.1 hb0; have hbl0 : bt.buffer.length = 0 := by have := hTr.1.2.1; omega
    obtain ⟨mTr0, mR0, hu0, hd0, hTrM0, hR0⟩ := sep_iff.mp hTrSt
    refine ⟨Eq mR0, by omega, by
      rw [List.eq_nil_of_length_eq_zero hbl0, list_At_nil_eq_empty, eq_empty_eq_emp, sep_emp]
      exact sep_iff.mpr ⟨mTr0, mR0, hu0, hd0, hTrM0, rfl⟩, fun m2 hm2 => ?_⟩
    rw [hbl0, List.replicate_zero, list_At_nil_eq_empty, eq_empty_eq_emp, sep_emp] at hm2
    obtain ⟨tr2, hbp, hbc2, _, hTrWf2, hm2Rep⟩ := srvTrWf_repack_transcript (trBuf' := trBuf)
      (fun _ => hBt'Props.1.trans hcap0) (fun h => absurd hb0 h) (fun h => absurd hb0 h)
      (by have h := sep_eq_to_R_flt hR0 hm2; fperm h)
    exact ⟨tr2, trBuf, hbp, by rw [hbc2, hBt'Props.1, ← hbc1], hTrWf2,
      tr_struct_update_ro_disj hu0 hDisj hTrM0 hm2, by fperm hm2Rep⟩
  · have hcapEq := trBuf_len_eq_cap hTr hb0
    have ⟨hle, hmax⟩ : bt.buffer.length ≤ trBuf.length ∧ trBuf.length ≤ 2 ^ 64 :=
      ⟨by have := hTr.1.2.1; omega, by have := hTr.1.1; omega⟩
    obtain ⟨mTB, mR0, hu0, hd0, hTB0, hR0⟩ := sep_iff.mp (by
      rw [TrBufMem, ite_eq_right hb0] at hTrSt
      change (_ ⋆ (_ ⋆ _ ⋆ bytes hs1.transcript.buffer trBuf ⋆ F)) m1 at hTrSt
      rw [bytes_split_n hs1.transcript.buffer trBuf bt.buffer.length hle hmax,
        hTr.2.2.2 hb0] at hTrSt
      dsimp only [bytes] at hTrSt; fperm hTrSt :
      (TranscriptStructMem ro (ctxPtr + 48#64) bt none hs1.transcript.buffer ⋆
        Eq (bt.buffer.At hs1.transcript.buffer) ⋆
        (Eq ((trBuf.drop bt.buffer.length).At
          (hs1.transcript.buffer + BitVec.ofNat 64 bt.buffer.length)) ⋆
         Eq ((hs1.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
         Eq ((hs1.toBytes.take 48).At ctxPtr) ⋆ F)) m1)
    refine ⟨Eq mR0, by omega, sep_iff.mpr ⟨mTB, mR0, hu0, hd0, hTB0, rfl⟩, fun m2 hm2 => ?_⟩
    have hDisj2 : m2.inter ro.mem = ∅ := by
      obtain ⟨mTB2, _, hu2, _, hTB2, rfl⟩ := sep_iff.mp hm2
      obtain ⟨mTr0, _, huA, _, hSt0, rfl⟩ := sep_iff.mp hTB0
      obtain ⟨mTr2, _, huB, _, hSt2, rfl⟩ := sep_iff.mp hTB2
      obtain ⟨tr0, hEq0, _⟩ := transcriptStructMem_to_struct hSt0
      obtain ⟨tr2, hEq2, _⟩ := transcriptStructMem_to_struct hSt2
      rw [← hu0, ← huA] at hDisj; rw [← hu2, ← huB, hEq2]; have hD0 := inter_of_union_left hDisj
      exact inter_union_empty (inter_union_empty (at_inter_empty_of_len_eq
        ((SSL_TRANSCRIPT.toBytes_length tr0).trans (SSL_TRANSCRIPT.toBytes_length tr2).symm)
        (by change mTr0 = tr0.toBytes.At (ctxPtr + 48#64) at hEq0
            rw [← hEq0]; exact inter_of_union_left hD0))
        (at_inter_empty_of_len_eq (by rw [List.length_replicate]) (inter_of_union_right hD0)))
        (inter_of_union_right hDisj)
    let trBuf2 := List.replicate bt.buffer.length 0 ++ trBuf.drop bt.buffer.length
    have hLen2 : trBuf2.length = bt.bufferCap := by
      dsimp only [trBuf2]; rw [List.length_append, List.length_replicate, List.length_drop]; omega
    obtain ⟨tr2, hbp, hbc2, _, hTrWf2, hm2Rep⟩ := srvTrWf_repack_transcript
      (F := TrBufMem hs1.transcript trBuf2 ⋆ F) (trBuf' := trBuf2)
      (fun h => absurd h hb0) (fun _ => hLen2.trans hBt'Props.1.symm)
      (fun _ => by rw [hBt'Props.2, List.length_nil, List.take_zero]) (by
        have h1 := sep_eq_to_R_flt hR0 hm2; rw [TrBufMem, ite_eq_right hb0]
        change (_ ⋆ _ ⋆ _ ⋆ (bytes hs1.transcript.buffer trBuf2 ⋆ F)) m2
        rw [show bytes hs1.transcript.buffer trBuf2 =
            (Eq ((List.replicate bt.buffer.length 0).At hs1.transcript.buffer) ⋆
             Eq ((trBuf.drop bt.buffer.length).At
               (hs1.transcript.buffer + BitVec.ofNat 64 bt.buffer.length))) by
          dsimp only [trBuf2]; rw [← bytes_append_eq hs1.transcript.buffer _ _
            (by rw [List.length_replicate, List.length_drop]; omega), List.length_replicate]; rfl]
        fperm h1)
    exact ⟨tr2, trBuf2, hbp, by rw [hbc2, hBt'Props.1, ← hbc1], hTrWf2, hDisj2, by fperm hm2Rep⟩
private def FltInvInit (ro : RoState) (ctxPtr outWire outLenPtr outCap pos0 pos1 : BitVec 64)
    (ctx : SSL_SERVER_CTX) (hs1 : SSL_HANDSHAKE) (bt : BufferedTranscript)
    (cid? : Option Tls13Cipher) (chMsg certDer hsBufBs trBuf shRec : List UInt8)
    (mR : Mem 64) : Tup Val [] → Mem 64 → Prop := fun _ mA =>
  (bt.err = true ∧ SrvTrWf ro ctxPtr hs1 bt cid? trBuf ∧ mA.inter ro.mem = ∅ ∧
    HsAeadVtablesRo ro mA hs1 ∧
    FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos1 ctx ((ctx.set_in_len 0#64).set_hs hs1)
      hsBufBs trBuf shRec mR mA) ∨
  (∃ (c : Tls13Cipher) (hsA : SSL_HANDSHAKE) (btA : BufferedTranscript) (trBufA : List UInt8),
    bt.err = false ∧ cipherIdToCipher? ctx.hs.cipher_id = some c ∧
    btA = (if ctx.srv_state = 0#32 then
      (bt.initHash (UInt16.ofBitVec ctx.hs.cipher_id)).2 else bt) ∧
    btA.err = false ∧ btA.md? = some c.hash ∧ SrvHsCorePreserved hsA hs1 ∧
    hsA.write_aead = hs1.write_aead ∧ SrvTrWf ro ctxPtr hsA btA (some c) trBufA ∧
    btA.hashedMsgs.length + chMsg.length + certDer.length + 512 < maxHashMsgBytes c.hash ∧
    mA.inter ro.mem = ∅ ∧ HsAeadVtablesRo ro mA hsA ∧
    FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos1 ctx ((ctx.set_in_len 0#64).set_hs hsA)
      hsBufBs trBufA shRec mR mA)
private theorem flt_tr_init_pre {pos1 : BitVec 64} {hs1 : SSL_HANDSHAKE} {bt : BufferedTranscript}
    {cid? : Option Tls13Cipher} {chMsg certDer trBuf shRec : List UInt8} {m3 : Mem 64}
    (hHsV : HsPtrValid ctxPtr) (hSt0 : ctx.srv_state = 0#32) (hE : EcdhePreserved hs1 ctx.hs)
    (hTr1 : SrvTrWf ro ctxPtr hs1 bt cid? trBuf) (hEvpMd : EvpMdRo ro)
    (hCiphPre : ∀ c, cipherIdToCipher? ctx.hs.cipher_id = some c →
      ((cid? = none ∧ bt.md? = none) ∨ (cid? = some c ∧ bt.md? = some c.hash)) ∧
      bt.buffer.length + bt.hashedMsgs.length + chMsg.length + certDer.length + 512 <
        maxHashMsgBytes c.hash)
    (hDisj3 : m3.inter ro.mem = ∅) (hVtab3 : HsAeadVtablesRo ro m3 hs1)
    (hm3Ctx : FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos1 ctx
      ((ctx.set_in_len 0#64).set_hs hs1) hsBufBs trBuf shRec mR m3) :
    let P_init : Post [i32] := fun r mA =>
      (r.fst = 0#32 ∧ (bt.err = true ∨ cipherIdToCipher? ctx.hs.cipher_id = none) ∧ mA = m3) ∨
      (r.fst = 1#32 ∧ FltInvInit ro ctxPtr outWire outLenPtr outCap pos0 pos1 ctx hs1 bt cid?
        chMsg certDer hsBufBs trBuf shRec mR () mA)
    bsslTranscriptInitHashSpec ro (ctxPtr + 48#64, hs1.cipher_id, ()) m3 P_init X := by
  intro P_init; let ctxIn0 := ctx.set_in_len 0#64
  dsimp only [bsslTranscriptInitHashSpec]
  rw [ite_eq_right (ptr_add_ne_zero hHsV.1 hHsV.2 (by decide))]
  have hTrEq1 : hs1.transcript = ctx.hs.transcript := hE.2.2.2.2.2.2.2.2.2
  have hm3Hs : (Eq (hs1.At ctxPtr) ⋆ TrBufMem hs1.transcript trBuf ⋆
      (Eq ((ctxIn0.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
        region outWire pos0.toNat ⋆ Eq (shRec.At (outWire + pos0)) ⋆
        region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆
        cell64 outLenPtr pos1 ⋆ Eq mR)) m3 := by
    dsimp only [FltOutMem] at hm3Ctx
    rw [TrBufMem, hTrEq1, ← TrBufMem]; rw [← flt_ctx_repack_hs] at hm3Ctx; fperm hm3Ctx
  refine ⟨bt, cid?, hs1.transcript.buffer, _,
    sep_of_eq_m hTr1.1 (by fperm (hs_split_transcript ctxPtr hs1 (by fperm hm3Hs))), ?_⟩
  by_cases herr : bt.err = true
  · simp only [herr, ↓reduceIte]; exact Or.inl ⟨rfl, Or.inl herr, rfl⟩
  have hErrF : bt.err = false := Bool.eq_false_iff.mpr herr
  simp only [hErrF, Bool.false_eq_true, ↓reduceIte]
  cases hCiph1 : cipherFromId? (UInt16.ofBitVec hs1.cipher_id) with
  | none => exact Or.inl ⟨rfl, Or.inr (by rw [← hE.2.2.2.2.2.1]; exact hCiph1), rfl⟩
  | some c =>
    have hCiph0 : cipherIdToCipher? ctx.hs.cipher_id = some c := by
      rw [← hE.2.2.2.2.2.1]; exact hCiph1
    obtain ⟨mdPtr, _, _, hMdAddr, _⟩ := evpMdVtableRo_of_all hEvpMd c.hash
    refine ⟨mdPtr, hMdAddr, ?_⟩
    cases hMd : bt.md? with
    | some h0 =>
      obtain ⟨hCases, hBnd⟩ := hCiphPre c hCiph0; simp only [Option.isSome_some, ↓reduceIte]
      have ⟨hCidEq, hEqH⟩ : cid? = some c ∧ h0 = c.hash := by
        rcases hCases with ⟨_, hn⟩ | ⟨hc, hm⟩
        · rw [hMd] at hn; cases hn
        · rw [hMd] at hm; exact ⟨hc, Option.some.inj hm⟩
      subst hEqH; rw [ite_eq_left hCidEq]
      exact Or.inr ⟨rfl, Or.inr ⟨c, hs1, bt, trBuf, hErrF, hCiph0,
        by rw [ite_eq_left hSt0]; unfold BufferedTranscript.initHash; simp [hErrF, hMd],
        hErrF, hMd, srvHsCorePreserved_refl hs1, rfl, hCidEq ▸ hTr1, by omega, hDisj3, hVtab3,
        hm3Ctx⟩⟩
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨_, hBnd⟩ := hCiphPre c hCiph0
      obtain ⟨R1, hLt, hPre1, hPost1⟩ :=
        tr_init_hash_ok_props hTr1 hErrF hMd hCiph1 hBnd hDisj3 (by fperm hm3Hs)
      refine ⟨R1, hLt, hDisj3, hPre1, fun m4 hm4 => ?_⟩
      obtain ⟨tr2, trBuf2, hbp2, hbc2, hTrWf2, hDisj4, hm4Rep⟩ := hPost1 m4 hm4
      let bt2 := (bt.initHash (UInt16.ofBitVec hs1.cipher_id)).2
      have hBt2Eq : bt2.err = false ∧ bt2.md? = some c.hash ∧ bt2.hashedMsgs = bt.buffer := by
        dsimp only [bt2, BufferedTranscript.initHash]; simp [hErrF, hMd, hCiph1]
      refine Or.inr ⟨rfl, Or.inr ⟨c, hs1.set_transcript tr2, bt2, trBuf2, hErrF, hCiph0,
        by rw [ite_eq_left hSt0]; dsimp only [bt2]; rw [hE.2.2.2.2.2.1],
        hBt2Eq.1, hBt2Eq.2.1, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbp2, hbc2, rfl⟩,
          srvHsMetaPreserved_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, hTrWf2, by rw [hBt2Eq.2.2]; omega, hDisj4, hsAeadVtablesRo_of_disj hVtab3 hDisj4,
        by dsimp only [FltOutMem]; rw [TrBufMem, hTrEq1, ← TrBufMem] at hm4Rep
           rw [← flt_ctx_repack_hs]; fperm hm4Rep⟩⟩
private theorem flt_tr_upd_err_pre {dataPtr dataLen : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {trBuf : List UInt8} {F : Mem 64 → Prop}
    {m : Mem 64} (hTr : SrvTrWf ro ctxPtr hs bt cid? trBuf) (hErr : bt.err = true)
    (hm : (Eq (hs.At ctxPtr) ⋆ TrBufMem hs.transcript trBuf ⋆ F) m) :
    bsslTranscriptUpdateSpec ro (ctxPtr + 48#64, dataPtr, dataLen, ()) m
      (fun r m' => r.fst = 0#32 ∧ m' = m) X := by
  refine ⟨bt, cid?, hs.transcript.buffer, _, by
    simp only [hErr, ↓reduceIte]
    exact ⟨sep_of_eq_m hTr.1 (by fperm (hs_split_transcript ctxPtr hs (by fperm hm))),
      trivial, trivial⟩⟩
private theorem flt_tr_upd_stream_pre {dataPtr dataLen pos1 : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {c : Tls13Cipher} {dataBs trBuf shRec : List UInt8} {m : Mem 64}
    (hBuf : SrvCtxBufPreserved ((ctx.set_in_len 0#64).set_hs hs) ctx)
    (hHsBuf : hs.hs_buf_len = ctx.hs.hs_buf_len) (hVtab : HsAeadVtablesRo ro m hs)
    (hTr : SrvTrWf ro ctxPtr hs bt (some c) trBuf) (hErrF : bt.err = false)
    (hMd : bt.md? = some c.hash) (hLen : dataBs.length = dataLen.toNat)
    (hMax : bt.hashedMsgs.length + dataBs.length < maxHashMsgBytes c.hash)
    (hDisj : m.inter ro.mem = ∅)
    (hmCtx : FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos1 ctx
      ((ctx.set_in_len 0#64).set_hs hs) hsBufBs trBuf shRec mR m)
    (hRead : TrFrameBytesReadable ro m
      (SrvWorkMem ctx.hs hsBufBs ⋆
        Eq (((ctx.set_in_len 0#64).toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
        region outWire pos0.toNat ⋆ Eq (shRec.At (outWire + pos0)) ⋆
        region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆ cell64 outLenPtr pos1 ⋆ Eq mR)
      dataPtr dataBs) :
    let ctxIn0 := ctx.set_in_len 0#64
    let P_upd : Post [i32] := fun r m' =>
      r.fst = 1#32 ∧ ∃ tr' : SSL_TRANSCRIPT,
        let hs' := hs.set_transcript tr'; let bt' := (bt.update dataBs).2
        bt'.err = false ∧ bt'.md? = some c.hash ∧
        bt'.hashedMsgs.length = bt.hashedMsgs.length + dataBs.length ∧
        SrvHsCorePreserved hs' hs ∧ SrvCtxBufPreserved (ctxIn0.set_hs hs') ctx ∧
        hs'.hs_buf_len = ctx.hs.hs_buf_len ∧ SrvTrWf ro ctxPtr hs' bt' (some c) trBuf ∧
        HsAeadVtablesRo ro m' hs' ∧ m'.inter ro.mem = ∅ ∧
        FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos1 ctx (ctxIn0.set_hs hs') hsBufBs
          trBuf shRec mR m'
    bsslTranscriptUpdateSpec ro (ctxPtr + 48#64, dataPtr, dataLen, ()) m P_upd X := by
  intro ctxIn0 P_upd
  have hTrBuf : hs.transcript.buffer = ctx.hs.transcript.buffer := hBuf.1.2.2.2.2.2.2.2.1
  let F_upd : Mem 64 → Prop := SrvWorkMem ctx.hs hsBufBs ⋆
    Eq ((ctxIn0.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ region outWire pos0.toNat ⋆
    Eq (shRec.At (outWire + pos0)) ⋆ region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆
    cell64 outLenPtr pos1 ⋆ Eq mR
  have hmUpd : (Eq (hs.At ctxPtr) ⋆ TrBufMem hs.transcript trBuf ⋆ F_upd) m := by
    dsimp only [FltOutMem] at hmCtx
    rw [TrBufMem, hTrBuf, ← TrBufMem]; rw [← flt_ctx_repack_hs] at hmCtx; fperm hmCtx
  have ⟨hbc0, _⟩ := hs_transcript_fields_of_srvTrWf hTr
  let R_st : Mem 64 → Prop := Eq ((hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
    Eq ((hs.toBytes.take 48).At ctxPtr) ⋆ TrBufMem hs.transcript trBuf ⋆ F_upd
  obtain ⟨mTr0, mR0, hu0, hd0, hTrM0, hR0⟩ := sep_iff.mp
    (sep_of_eq_m hTr.1 (by fperm (hs_split_transcript ctxPtr hs (by fperm hmUpd))) :
      (TranscriptStructMem ro (ctxPtr + 48#64) bt (some c) hs.transcript.buffer ⋆ R_st) m)
  refine ⟨bt, some c, hs.transcript.buffer, Eq mR0, ?_⟩
  simp only [hErrF, Bool.false_eq_true, ↓reduceIte, hMd]
  refine ⟨dataBs, hLen, hMax, hDisj, sep_iff.mpr ⟨mTr0, mR0, hu0, hd0, hTrM0, rfl⟩,
    fun mr (hmr : mR0 = mr) => trFrame_weaken_frame
      (P := Eq ((hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
        Eq ((hs.toBytes.take 48).At ctxPtr) ⋆ TrBufMem hs.transcript trBuf) hRead mr
      (by rw [← hmr]; dsimp only [R_st] at hR0; fperm hR0),
    fun m' hm' => ?_⟩
  have hDisj' := tr_struct_update_ro_disj hu0 hDisj hTrM0 hm'
  have hUpd : (bt.update dataBs).2 = { bt with hashedMsgs := bt.hashedMsgs ++ dataBs } := by
    simp [BufferedTranscript.update, hErrF, hMd]
  obtain ⟨tr', hbp, hbc', _, hTrWf', hm'Rep⟩ := srvTrWf_repack_transcript
    (bt' := (bt.update dataBs).2) (trBuf' := trBuf)
    (fun h0 => by rw [hUpd]; exact hTr.2.2.1 h0)
    (fun hnn => by rw [hUpd]; dsimp only; exact trBuf_len_eq_cap hTr hnn)
    (fun hnn => by rw [hUpd]; exact hTr.2.2.2 hnn)
    (by have h1 := sep_eq_to_R_flt hR0 hm'; dsimp only [R_st] at h1; fperm h1)
  have hCore' : SrvHsCorePreserved (hs.set_transcript tr') hs :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbp,
      by change tr'.buffer_cap = _; rw [hbc', hUpd]; exact hbc0.symm, rfl⟩,
      srvHsMetaPreserved_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ⟨hBuf'_, _⟩ := srvCtxBufPreserved_of_core
    (c' := ctxIn0.set_hs (hs.set_transcript tr')) (c := ctxIn0.set_hs hs) hCore' rfl
  refine ⟨rfl, tr', by rw [hUpd]; exact hErrF, by rw [hUpd]; exact hMd,
    by rw [hUpd]; exact List.length_append, hCore', srvCtxBufPreserved_trans hBuf'_ hBuf,
    hHsBuf, hTrWf', hsAeadVtablesRo_of_disj hVtab hDisj', hDisj',
    by dsimp only [FltOutMem]; rw [TrBufMem, hTrBuf, ← TrBufMem] at hm'Rep
       dsimp only [F_upd] at hm'Rep; rw [← flt_ctx_repack_hs]; fperm hm'Rep⟩

/-! ## 4. CCS Packing, Key/Emit Call-Site Helpers, & Final Spec Assembly -/

private theorem bytes6_eq_cells (p : BitVec 64) (b0 b1 b2 b3 b4 b5 : UInt8) :
    Eq (([b0, b1, b2, b3, b4, b5] : List UInt8).At p) =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
       cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆
       cell (t := i8) (p + 4#64) b4.toBitVec ⋆ cell (t := i8) (p + 5#64) b5.toBitVec) := by
  change bytes p [b0, b1, b2, b3, b4, b5] = _
  rw [bytes_cons_eq_cell_i8 p b0 _ (by simp), bytes_cons_eq_cell_i8 (p + 1#64) b1 _ (by simp),
    bytes_cons_eq_cell_i8 _ b2 _ (by simp), bytes_cons_eq_cell_i8 _ b3 _ (by simp),
    bytes_cons_eq_cell_i8 _ b4 _ (by simp), bytes_cons_eq_cell_i8 _ b5 [] (by simp),
    bytes_nil_eq_emp, sep_emp]; simp only [BitVec.add_assoc, sep_assoc]; rfl
private theorem bt_getHash_eq_of_ok {bt : BufferedTranscript} {h : Tls13Hash}
    (hErr : bt.err = false) (hMd : bt.md? = some h) : bt.getHash = some (h.hash bt.hashedMsgs) := by
  unfold BufferedTranscript.getHash; simp [hErr, hMd]
private theorem bt_update_ok_props {bt : BufferedTranscript} {h : Tls13Hash} {bs : List UInt8}
    (hErr : bt.err = false) (hMd : bt.md? = some h) :
    (bt.update bs).2.err = false ∧ (bt.update bs).2.md? = some h ∧
    (bt.update bs).2.hashedMsgs.length = bt.hashedMsgs.length + bs.length := by
  simp [BufferedTranscript.update, hErr, hMd]
private theorem sep_concat_wire {posA : BitVec 64} {a b : List UInt8} {F : Mem 64 → Prop}
    {m : Mem 64} (hPosA : posA = pos0 + BitVec.ofNat 64 a.length)
    (hMax : a.length + b.length ≤ 2 ^ 64)
    (hm : (Eq (a.At (outWire + pos0)) ⋆ Eq (b.At (outWire + posA)) ⋆ F) m) :
    (Eq ((a ++ b).At (outWire + pos0)) ⋆ F) m := by
  rw [Mem.At_append_sep a b (outWire + pos0) hMax, BitVec.add_assoc, ← hPosA]; fperm hm
private theorem hs_set_ccs_sent_mem {ctxPtr : BitVec 64} {ctx : SSL_SERVER_CTX}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (ctx.At ctxPtr) ⋆ F) m) :
    (cell (t := i8) (ctxPtr + 2452#64) ctx.hs.ccs_sent ⋆
      Eq ((ctx.toBytes.drop 2453).At (ctxPtr + 2453#64)) ⋆
      Eq ((ctx.toBytes.take 2452).At ctxPtr) ⋆ F) m := by
  have h1 := sep_slice_focus ctxPtr ctx.toBytes 2880 2452 1 F m
    (SSL_SERVER_CTX.toBytes_length ctx) (by decide) (by decide) hm
  have hSl : (ctx.toBytes.drop 2452).take 1 = Int.toBytes 1 ctx.hs.ccs_sent.toInt := by
    rw [show (ctx.toBytes.drop 2452).take 1 = ((ctx.toBytes.take 2752).drop 2452).take 1 by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by decide)], SSL_SERVER_CTX.slice_hs]
    exact SSL_HANDSHAKE.slice_ccs_sent ctx.hs
  rw [hSl, show ctxPtr + 2452#64 + 1#64 = ctxPtr + 2453#64 by bv_omega] at h1
  rw [FC.cell_i8_eq_bytes]; dsimp only [bytes]; fperm h1
private theorem hs_repack_ccs_sent_mem {ctxPtr : BitVec 64} {ctx : SSL_SERVER_CTX}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (cell (t := i8) (ctxPtr + 2452#64) 1#8 ⋆
      Eq ((ctx.toBytes.drop 2453).At (ctxPtr + 2453#64)) ⋆
      Eq ((ctx.toBytes.take 2452).At ctxPtr) ⋆ F) m) :
    (Eq ((ctx.set_hs (ctx.hs.set_ccs_sent 1#8)).At ctxPtr) ⋆ F) m := by
  have hToB : (ctx.set_hs (ctx.hs.set_ccs_sent 1#8)).toBytes =
      ctx.toBytes.take 2452 ++ Int.toBytes 1 (1#8 : BitVec 8).toInt ++ ctx.toBytes.drop 2453 := by
    rw [← SSL_SERVER_CTX.set_hs_toBytes, ← SSL_HANDSHAKE.set_ccs_sent_toBytes]
    have hhs := SSL_SERVER_CTX.slice_hs ctx
    have h2 : ctx.hs.toBytes.drop 2453 ++ ctx.toBytes.drop 2752 = ctx.toBytes.drop 2453 := by
      rw [← hhs, List.drop_take]
      have hsp := (List.take_append_drop 299 (ctx.toBytes.drop 2453)).symm
      rw [List.drop_drop] at hsp; exact hsp.symm
    rw [show ctx.hs.toBytes.take 2452 = ctx.toBytes.take 2452 by
      rw [← hhs, List.take_take, Nat.min_eq_left (by decide)],
      List.append_assoc, List.append_assoc, h2, ← List.append_assoc]
  refine sep_slice_repack ctxPtr ctx.toBytes (Int.toBytes 1 (1#8 : BitVec 8).toInt)
    (ctx.set_hs (ctx.hs.set_ccs_sent 1#8)).toBytes 2880 2452 1 F m
    (SSL_SERVER_CTX.toBytes_length ctx) (Int.toBytes_length 1 _) (by omega) (by omega) hToB.symm ?_
  rw [show ctxPtr + 2452#64 + 1#64 = ctxPtr + 2453#64 by bv_omega]
  rw [FC.cell_i8_eq_bytes] at hm; dsimp only [bytes] at hm; fperm hm
private theorem ctx_split_final_fields {ctxPtr : BitVec 64} {ctx : SSL_SERVER_CTX}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (ctx.At ctxPtr) ⋆ F) m) :
    (cell (t := i32) ctxPtr ctx.hs.state ⋆ cell (t := i32) (ctxPtr + 4#64) ctx.hs.wait ⋆
      Eq (((ctx.toBytes.drop 8).take 2840).At (ctxPtr + 8#64)) ⋆
      cell (t := i32) (ctxPtr + 2848#64) ctx.srv_state ⋆
      Eq ((ctx.toBytes.drop 2852).At (ctxPtr + 2852#64)) ⋆ F) m := by
  have h1 := sep_slice_focus ctxPtr ctx.toBytes 2880 0 8 F m
    (SSL_SERVER_CTX.toBytes_length ctx) (by decide) (by decide) hm
  rw [show ctxPtr + 0#64 = ctxPtr by bv_omega, List.drop_zero, List.take_zero,
    list_At_nil_eq_empty, eq_empty_eq_emp, emp_sep] at h1
  have h2 := sep_slice_focus (ctxPtr + 8#64) (ctx.toBytes.drop 8) 2872 2840 4 _ m
    (by rw [List.length_drop, SSL_SERVER_CTX.toBytes_length]) (by decide) (by decide)
    (by fperm h1 : (Eq ((ctx.toBytes.drop 8).At (ctxPtr + 8#64)) ⋆ _) m)
  rw [show ctxPtr + 8#64 + 2840#64 = ctxPtr + 2848#64 by bv_omega,
    show ctxPtr + 2848#64 + 4#64 = ctxPtr + 2852#64 by bv_omega,
    List.drop_drop, List.drop_drop] at h2
  have hSt : ctx.toBytes.take 8 =
      Int.toBytes 4 ctx.hs.state.toInt ++ Int.toBytes 4 ctx.hs.wait.toInt := by
    have hhs := SSL_SERVER_CTX.slice_hs ctx
    have h8 := (List.take_append_drop 4 (ctx.toBytes.take 8)).symm
    rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take] at h8
    rw [h8, show ctx.toBytes.take 4 = ctx.hs.toBytes.take 4 by
        rw [← hhs, List.take_take, Nat.min_eq_left (by decide)],
      show (ctx.toBytes.drop 4).take 4 = (ctx.hs.toBytes.drop 4).take 4 by
        rw [← hhs, List.drop_take, List.take_take, Nat.min_eq_left (by decide)],
      SSL_HANDSHAKE.slice_state, SSL_HANDSHAKE.slice_wait]
  rw [SSL_SERVER_CTX.slice_srv_state, hSt,
    Mem.At_append_sep _ _ ctxPtr (by simp [Int.toBytes_length]),
    show (Int.toBytes 4 ctx.hs.state.toInt).length = 4 from Int.toBytes_length 4 _] at h2
  rw [FC.cell_i32_eq_bytes, FC.cell_i32_eq_bytes, FC.cell_i32_eq_bytes]
  dsimp only [bytes]; fperm h2
private theorem ctx_repack_final_fields {ctxPtr : BitVec 64} {ctx : SSL_SERVER_CTX}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) ctxPtr 7#32 ⋆ cell (t := i32) (ctxPtr + 4#64) 3#32 ⋆
      Eq (((ctx.toBytes.drop 8).take 2840).At (ctxPtr + 8#64)) ⋆
      cell (t := i32) (ctxPtr + 2848#64) 4#32 ⋆
      Eq ((ctx.toBytes.drop 2852).At (ctxPtr + 2852#64)) ⋆ F) m) :
    let ctxF := (ctx.set_hs ((ctx.hs.set_state 7#32).set_wait 3#32)).set_srv_state 4#32
    (Eq (ctxF.At ctxPtr) ⋆ F) m := by
  intro ctxF; let b7 := Int.toBytes 4 (7#32 : BitVec 32).toInt
  let b3 := Int.toBytes 4 (3#32 : BitVec 32).toInt; let b4 := Int.toBytes 4 (4#32 : BitVec 32).toInt
  have hToB : ctxF.toBytes = b7 ++ b3 ++ (ctx.toBytes.drop 8).take 2840 ++ b4 ++
      ctx.toBytes.drop 2852 := by
    dsimp only [ctxF, b7, b3, b4]
    rw [← SSL_SERVER_CTX.set_srv_state_toBytes, ← SSL_SERVER_CTX.set_hs_toBytes,
      ← SSL_HANDSHAKE.set_wait_toBytes, ← SSL_HANDSHAKE.set_state_toBytes]
    have hhs := SSL_SERVER_CTX.slice_hs ctx; have hLh := SSL_HANDSHAKE.toBytes_length ctx.hs
    have hMid : ctx.hs.toBytes.drop 8 ++ (ctx.toBytes.drop 2752).take 96 =
        (ctx.toBytes.drop 8).take 2840 := by
      rw [← hhs, List.drop_take]
      have hsp := (List.take_append_drop 2744 ((ctx.toBytes.drop 8).take 2840)).symm
      rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take, List.drop_drop] at hsp
      exact hsp.symm
    have hLenL : (b7 ++ b3 ++ ctx.hs.toBytes.drop 8).length = 2752 := by simp [b7, b3, hLh]
    rw [show (b7 ++ ctx.hs.toBytes.drop 4).take 4 = b7 by
        rw [List.take_append_of_le_length (by decide), List.take_of_length_le (by decide)],
      show (b7 ++ ctx.hs.toBytes.drop 4).drop 8 = ctx.hs.toBytes.drop 8 by
        rw [List.drop_append, show b7.length = 4 from rfl, List.drop_of_length_le (by decide),
          List.nil_append, List.drop_drop],
      show ((b7 ++ b3 ++ ctx.hs.toBytes.drop 8) ++ ctx.toBytes.drop 2752).take 2848 =
        b7 ++ b3 ++ (ctx.toBytes.drop 8).take 2840 by
        rw [List.take_append, List.take_of_length_le (by omega), hLenL,
          List.append_assoc, List.append_assoc, hMid, ← List.append_assoc],
      show ((b7 ++ b3 ++ ctx.hs.toBytes.drop 8) ++ ctx.toBytes.drop 2752).drop 2852 =
        ctx.toBytes.drop 2852 by
        rw [List.drop_append, hLenL, List.drop_of_length_le (by omega),
          List.nil_append, List.drop_drop]]
  change (bytes ctxPtr ctxF.toBytes ⋆ F) m; rw [hToB]
  have hml : ((ctx.toBytes.drop 8).take 2840).length = 2840 := by
    rw [List.length_take, List.length_drop, SSL_SERVER_CTX.toBytes_length]; decide
  have hdl : (ctx.toBytes.drop 2852).length = 28 := by
    rw [List.length_drop, SSL_SERVER_CTX.toBytes_length]
  rw [← bytes_append_eq ctxPtr _ _ (by simp [b7, b3, b4, hml, hdl]),
    ← bytes_append_eq ctxPtr _ _ (by simp [b7, b3, b4, hml]),
    ← bytes_append_eq ctxPtr _ _ (by simp [b7, b3, hml]), ← bytes_append_eq ctxPtr _ _ (by decide)]
  simp only [List.length_append, hml, show b7.length = 4 from rfl, show b3.length = 4 from rfl,
    show b4.length = 4 from rfl]
  rw [show BitVec.ofNat 64 (4 + 4) = 8#64 from rfl,
    show BitVec.ofNat 64 (4 + 4 + 2840) = 2848#64 from rfl,
    show BitVec.ofNat 64 (4 + 4 + 2840 + 4) = 2852#64 from rfl]
  rw [FC.cell_i32_eq_bytes, FC.cell_i32_eq_bytes, FC.cell_i32_eq_bytes] at hm
  dsimp only [bytes, b7, b3, b4] at hm ⊢; fperm hm
private theorem flt_ccs_repack_post {pos1 : BitVec 64} {ctxC : SSL_SERVER_CTX}
    {trBufC shRec : List UInt8} {m7 : Mem 64} (hPos1Eq : pos1 = pos0 + BitVec.ofNat 64 shRec.length)
    (hPos1Nat : pos1.toNat = pos0.toNat + shRec.length)
    (hCcsLe : pos0.toNat + shRec.length + 6 ≤ outCap.toNat) (hShMax : shRec.length + 6 ≤ 2 ^ 64)
    (hm7 : (cell (t := i8) (ctxPtr + 2452#64) 1#8 ⋆
      Eq ((ctxC.toBytes.drop 2453).At (ctxPtr + 2453#64)) ⋆
      Eq ((ctxC.toBytes.take 2452).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBufC ⋆ region outWire pos0.toNat ⋆
      Eq (shRec.At (outWire + pos0)) ⋆
      cell (t := i8) (outWire + pos1) 20#8 ⋆ cell (t := i8) (outWire + pos1 + 1#64) 3#8 ⋆
      cell (t := i8) (outWire + pos1 + 2#64) 3#8 ⋆ cell (t := i8) (outWire + pos1 + 3#64) 0#8 ⋆
      cell (t := i8) (outWire + pos1 + 4#64) 1#8 ⋆ cell (t := i8) (outWire + pos1 + 5#64) 1#8 ⋆
      region (outWire + pos1 + 6#64) (outCap.toNat - pos1.toNat - 6) ⋆
      cell64 outLenPtr (pos1 + 6#64) ⋆ Eq mR) m7) :
    FltOutMem ctxPtr outWire outLenPtr outCap pos0 (pos1 + 6#64) ctx
      (ctxC.set_hs (ctxC.hs.set_ccs_sent 1#8)) hsBufBs trBufC (shRec ++ ccsRecordBytes) mR m7 := by
  have hP16Nat : (pos1 + 6#64).toNat = pos1.toNat + 6 := by
    rw [BitVec.toNat_add, show (6#64 : BitVec 64).toNat = 6 from rfl,
      Nat.mod_eq_of_lt (by have := outCap.isLt; omega)]
  have h1 := hs_repack_ccs_sent_mem (by fperm hm7)
  have h3 := sep_concat_wire (posA := pos1) (a := shRec) (b := ccsRecordBytes)
    (F := Eq ((ctxC.set_hs (ctxC.hs.set_ccs_sent 1#8)).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBufC ⋆ region outWire pos0.toNat ⋆
      region (outWire + pos1 + 6#64) (outCap.toNat - pos1.toNat - 6) ⋆
      cell64 outLenPtr (pos1 + 6#64) ⋆ Eq mR) hPos1Eq
    (by rw [show ccsRecordBytes.length = 6 from rfl]; exact hShMax)
    (by rw [show ccsRecordBytes = [20, 3, 3, 0, 1, 1] from rfl, bytes6_eq_cells]
        rw [show (20 : UInt8).toBitVec = 20#8 from rfl, show (3 : UInt8).toBitVec = 3#8 from rfl,
          show (0 : UInt8).toBitVec = 0#8 from rfl, show (1 : UInt8).toBitVec = 1#8 from rfl]
        fperm h1)
  dsimp only [FltOutMem]
  rw [show outCap.toNat - (pos1 + 6#64).toNat = outCap.toNat - pos1.toNat - 6 by omega,
    show outWire + (pos1 + 6#64) = outWire + pos1 + 6#64 by bv_omega]; fperm h3
private theorem flt_ccs_split_pre {pos1 : BitVec 64} {ctxC : SSL_SERVER_CTX}
    {trBufC shRec : List UInt8} {m6 : Mem 64} (h6 : 6 ≤ outCap.toNat - pos1.toNat)
    (hm6Ctx : FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos1 ctx ctxC hsBufBs trBufC
      shRec mR m6) :
    ∃ c0 c1 c2 c3 c4 c5 : UInt8,
      (cell (t := i8) (outWire + pos1) c0.toBitVec ⋆
       cell (t := i8) (outWire + pos1 + 1#64) c1.toBitVec ⋆
       cell (t := i8) (outWire + pos1 + 2#64) c2.toBitVec ⋆
       cell (t := i8) (outWire + pos1 + 3#64) c3.toBitVec ⋆
       cell (t := i8) (outWire + pos1 + 4#64) c4.toBitVec ⋆
       cell (t := i8) (outWire + pos1 + 5#64) c5.toBitVec ⋆
       cell (t := i8) (ctxPtr + 2452#64) ctxC.hs.ccs_sent ⋆
       Eq ((ctxC.toBytes.drop 2453).At (ctxPtr + 2453#64)) ⋆
       Eq ((ctxC.toBytes.take 2452).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
       TrBufMem ctx.hs.transcript trBufC ⋆ region outWire pos0.toNat ⋆
       Eq (shRec.At (outWire + pos0)) ⋆
       region (outWire + pos1 + 6#64) (outCap.toNat - pos1.toNat - 6) ⋆
       cell64 outLenPtr pos1 ⋆ Eq mR) m6 := by
  have h1 := hs_set_ccs_sent_mem (by fperm hm6Ctx)
  rw [show outCap.toNat - pos1.toNat = 6 + (outCap.toNat - pos1.toNat - 6) by omega,
    region_split (by have := outCap.isLt; omega)] at h1
  obtain ⟨bs, hbs, hmC⟩ := region_sep_elim (by fperm h1 : (region (outWire + pos1) 6 ⋆ _) m6)
  match bs, hbs with
  | [c0, c1, c2, c3, c4, c5], _ =>
    rw [bytes6_eq_cells] at hmC; exact ⟨c0, c1, c2, c3, c4, c5, by fperm hmC⟩
private def FltEmitErrRes (ro : RoState) (ctxPtr outWire outLenPtr outCap posErr : BitVec 64)
    (ctx ctxPrev : SSL_SERVER_CTX) (hsBufBs : List UInt8) (mR m' : Mem 64) : Prop :=
  ∃ ctx' trBuf',
    SrvHsCorePreserved ctx'.hs ctxPrev.hs ∧ ctx'.in_len = 0#64 ∧ ctx'.send_ccs = ctx.send_ccs ∧
    SrvCtxBufPreserved ctx' ctx ∧ ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len ∧
    HsAeadVtablesRo ro m' ctx'.hs ∧ TrBufWf ctx'.hs.transcript trBuf' ∧ m'.inter ro.mem = ∅ ∧
    FltErrMem ctxPtr outWire outLenPtr outCap posErr ctx ctx' hsBufBs trBuf' mR m'
private def FltCcsFromHs1 (hsCcs hs1 : SSL_HANDSHAKE) (ccsSent : Bool) : Prop :=
  SrvHsInstallPreserved hsCcs hs1 ∧
  (SrvHsCommonMeta hsCcs hs1 ∧ hsCcs.ecdhe_private = hs1.ecdhe_private ∧
    hsCcs.ecdhe_shared = hs1.ecdhe_shared) ∧
  decide (hsCcs.ccs_sent ≠ 0#8) = ccsSent ∧ hsCcs.hs_buf_len = hs1.hs_buf_len ∧
  hsCcs.cipher_id = hs1.cipher_id ∧ hsCcs.hash_len = hs1.hash_len ∧ hsCcs.dead = hs1.dead ∧
  hsCcs.ecdhe_public = hs1.ecdhe_public ∧ hsCcs.ecdhe_public_p256 = hs1.ecdhe_public_p256
private theorem flt_ccs_post_props {hs1 hsC : SSL_HANDSHAKE} {c : Tls13Cipher}
    {btC : BufferedTranscript} {trBufA : List UInt8} {st stE : SrvPureState} {m6 m7 : Mem 64}
    (P : Prop) [Decidable P] (hE : EcdhePreserved hs1 ctx.hs) (hCoreC : SrvHsCorePreserved hsC hs1)
    (hTrC : SrvTrWf ro ctxPtr hsC btC (some c) trBufA) (hVtab6 : HsAeadVtablesRo ro m6 hsC)
    (hDisj7 : m7.inter ro.mem = ∅) (hCcsM : decide (ctx.hs.ccs_sent ≠ 0#8) = st.ccsSent)
    (hStE : stE.ccsSent = st.ccsSent) :
    let hsCcs := if P then hsC.set_ccs_sent 1#8 else hsC
    let ccsOpt := if P then ccsRecordBytes else []
    FltCcsFromHs1 hsCcs hs1 (stE.ccsSent || !ccsOpt.isEmpty) ∧
    SrvTrWf ro ctxPtr hsCcs btC (some c) trBufA ∧ HsAeadVtablesRo ro m7 hsCcs := by
  intro hsCcs ccsOpt
  have hSent : decide (hsCcs.ccs_sent ≠ 0#8) = (stE.ccsSent || !ccsOpt.isEmpty) := by
    dsimp only [hsCcs, ccsOpt]; by_cases hP : P
    · simp only [hP, ↓reduceIte, ccsRecordBytes, List.isEmpty_cons, Bool.not_false, Bool.or_true]
      exact decide_eq_true (by change (1#8 : BitVec 8) ≠ 0#8; decide)
    · simp only [hP, ↓reduceIte, List.isEmpty_nil, Bool.not_true, Bool.or_false]
      rw [hCoreC.2.1.2.2.2.2.1, hE.2.1.2, hStE]; exact hCcsM
  obtain ⟨hI, hM, hHl, _, hCi, hHa, _, hDe, _, _, _, hPx, hPp⟩ := hCoreC
  have h := hsAeadVtablesRo_of_disj hVtab6 hDisj7
  have hMm : SrvHsCommonMeta hsCcs hs1 ∧ hsCcs.ecdhe_private = hs1.ecdhe_private ∧
      hsCcs.ecdhe_shared = hs1.ecdhe_shared := by
    obtain ⟨a1, a2, a3, a4, _, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20⟩ := hM
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      (dsimp only [hsCcs]; split <;> assumption)
  refine ⟨⟨by dsimp only [hsCcs]; split <;> exact hI, hMm, hSent,
      by dsimp only [hsCcs]; split <;> exact hHl, by dsimp only [hsCcs]; split <;> exact hCi,
      by dsimp only [hsCcs]; split <;> exact hHa, by dsimp only [hsCcs]; split <;> exact hDe,
      by dsimp only [hsCcs]; split <;> exact hPx, by dsimp only [hsCcs]; split <;> exact hPp⟩,
    by unfold SrvTrWf
       rw [show hsCcs.transcript = hsC.transcript by dsimp only [hsCcs]; split <;> rfl]; exact hTrC,
    ⟨by rw [show hsCcs.read_aead = hsC.read_aead by dsimp only [hsCcs]; split <;> rfl]; exact h.1,
     by rw [show hsCcs.write_aead = hsC.write_aead by dsimp only [hsCcs]; split <;> rfl]
        exact h.2⟩⟩
private theorem flt_install_hs_pre {pos2 : BitVec 64} {hs1 hsCcs : SSL_HANDSHAKE} {c : Tls13Cipher}
    {ccsSent : Bool} {btC : BufferedTranscript} {trBufC shRec ccsOpt : List UInt8} {m7 : Mem 64}
    (hHsV : HsPtrValid ctxPtr) (hE : EcdhePreserved hs1 ctx.hs)
    (hCcs : FltCcsFromHs1 hsCcs hs1 ccsSent) (hVtab7 : HsAeadVtablesRo ro m7 hsCcs)
    (hMeth : SrvProtocolMethodRo ro ctx.hs.method) (hEvpAead : EvpAeadRo ro)
    (hCiph0 : cipherIdToCipher? ctx.hs.cipher_id = some c)
    (hTrCcs : SrvTrWf ro ctxPtr hsCcs btC (some c) trBufC) (hErrC : btC.err = false)
    (hMdC : btC.md? = some c.hash) (hDisj7 : m7.inter ro.mem = ∅)
    (hm7 : FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos2 ctx
      ((ctx.set_in_len 0#64).set_hs hsCcs) hsBufBs trBufC (shRec ++ ccsOpt) mR m7) :
    let ctxIn0 := ctx.set_in_len 0#64
    let ksHs := ksDeriveHandshake
      (ksAdvance (ksInit c none) (c0ArrToByteList hs1.ecdhe_shared)) (c.hash.hash btC.hashedMsgs)
    let P_hs : Post [i32] := fun r m8 =>
      ∃ hsK : SSL_HANDSHAKE,
        let ctxK := ctxIn0.set_hs hsK
        SrvCtxBufPreserved ctxK ctx ∧ SrvHsMetaPreserved hsK hsCcs ∧
        ctxK.hs.hs_buf_len = ctx.hs.hs_buf_len ∧ hsK.cipher_id = ctx.hs.cipher_id ∧
        hsK.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧ hsK.key_len = BitVec.ofNat 8 c.keyLen ∧
        hsK.dead = ctx.hs.dead ∧ hsK.ecdhe_public = hs1.ecdhe_public ∧
        hsK.ecdhe_public_p256 = hs1.ecdhe_public_p256 ∧
        SrvTrWf ro ctxPtr hsK btC (some c) trBufC ∧ m8.inter ro.mem = ∅ ∧
        HsAeadVtablesRo ro m8 hsK ∧
        FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos2 ctx ctxK hsBufBs trBufC
          (shRec ++ ccsOpt) mR m8 ∧
        if ctx.hs.hash_len.toNat ≠ c.hash.digestLen then r.fst = 0#32
        else r.fst = 1#32 ∧ (c0ArrToByteList hsK.secret).take c.hash.digestLen = ksHs.secret ∧
          (c0ArrToByteList hsK.client_handshake_secret).take c.hash.digestLen =
            ksHs.clientHsSecret ∧
          (c0ArrToByteList hsK.server_handshake_secret).take c.hash.digestLen =
            ksHs.serverHsSecret ∧
          SrvAeadState ro hsK.write_aead (some (c, deriveTrafficKeys c ksHs.serverHsSecret)) ∧
          hsK.write_aead.seq = 0#64 ∧
          SrvAeadState ro hsK.read_aead (some (c, deriveTrafficKeys c ksHs.clientHsSecret)) ∧
          hsK.read_aead.seq = 0#64
    srvInstallHsKeysSpec ro (ctxPtr, ()) m7 P_hs X := by
  intro ctxIn0 ksHs P_hs
  obtain ⟨hCInst, hCMeta, _, hCHl, hCCiph, hCHlen, hCDead, hCEx, hCEp⟩ := hCcs
  have hCiphEq := hCCiph.trans hE.2.2.2.2.2.1; have hHlenEq := hCHlen.trans hE.2.2.2.2.2.2.1
  have hDeadEq := hCDead.trans hE.2.2.2.2.2.2.2.2.1
  have hInst1 := srvHsInstallPreserved_trans hCInst hE.1; have hDigLt := cipher_digestLen_lt c
  have hHlenIff : (hsCcs.hash_len == BitVec.ofNat 8 c.hash.digestLen) =
      decide (ctx.hs.hash_len.toNat = c.hash.digestLen) := by
    rw [hHlenEq]; by_cases hEq : ctx.hs.hash_len.toNat = c.hash.digestLen
    · rw [decide_eq_true hEq, show ctx.hs.hash_len = BitVec.ofNat 8 c.hash.digestLen by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDigLt]; exact hEq,
        beq_self_eq_true]
    · rw [decide_eq_false hEq, beq_false_of_ne fun h => hEq (by
        have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDigLt] at this)]
  refine ⟨hsCcs, btC, some c,
    Eq ((ctxIn0.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
    TrBufMem ctx.hs.transcript trBufC ⋆ region outWire pos0.toNat ⋆
    Eq ((shRec ++ ccsOpt).At (outWire + pos0)) ⋆
    region (outWire + pos2) (outCap.toNat - pos2.toNat) ⋆ cell64 outLenPtr pos2 ⋆ Eq mR,
    hHsV, hVtab7, by rw [hInst1.2.2.2.2.2.2.2.2.2]; exact hMeth,
    fun c' hc' => by
      rw [hCiphEq, hCiph0] at hc'; injection hc' with heq; subst heq
      exact ⟨evpAeadCipherRo_of_all hEvpAead c, Or.inr hMdC⟩,
    hTrCcs.1, by dsimp only [FltOutMem] at hm7; rw [← flt_ctx_repack_hs] at hm7; fperm hm7,
    hDisj7, ?_⟩
  simp only [show cipherIdToCipher? hsCcs.cipher_id = some c by rw [hCiphEq]; exact hCiph0,
    bt_getHash_eq_of_ok hErrC hMdC, hHlenIff]
  by_cases hNe : ctx.hs.hash_len.toNat ≠ c.hash.digestLen
  · rw [decide_eq_false hNe, ite_eq_left rfl]
    intro hsK m8 hDisj8 hVtab8 hInstK hMetaK hHlK hTrK hCiphK hDeadK hExK hEpK hHkLen hm8
    obtain ⟨hHlenK, hKlenK⟩ := hHkLen c rfl
    exact ⟨hsK, ⟨srvHsInstallPreserved_trans hInstK hInst1, rfl⟩, hMetaK,
      hHlK.trans (hCHl.trans hE.2.2.1), hCiphK.trans hCiphEq, hHlenK, hKlenK,
      hDeadK.trans hDeadEq, hExK.trans hCEx, hEpK.trans hCEp,
      by unfold SrvTrWf; rw [hTrK]; exact hTrCcs, hDisj8, hVtab8,
      by dsimp only [FltOutMem]; rw [← flt_ctx_repack_hs]; fperm hm8, by rw [ite_eq_left hNe]⟩
  · rw [decide_eq_true (Classical.not_not.mp hNe), ite_eq_right (by decide)]
    intro hsK m8 hDisj8 hInstK hMetaK hHlK hTrK hCiphK hDeadK hExK hEpK hKs hm8
    obtain ⟨hHlenK, hKlenK, hSecK, hChsK, hShsK, _, _, hWrAeadK, hWrSeqK, hRdAeadK, hRdSeqK⟩ :=
      hKs c (c.hash.hash btC.hashedMsgs) rfl rfl
    rw [hCMeta.2.2] at hSecK hChsK hShsK hWrAeadK hRdAeadK
    exact ⟨hsK, ⟨srvHsInstallPreserved_trans hInstK hInst1, rfl⟩, hMetaK,
      hHlK.trans (hCHl.trans hE.2.2.1), hCiphK.trans hCiphEq, hHlenK, hKlenK,
      hDeadK.trans hDeadEq, hExK.trans hCEx, hEpK.trans hCEp,
      by unfold SrvTrWf; rw [hTrK]; exact hTrCcs, hDisj8,
      hsAeadVtablesRo_of_srvAeadStates hDisj8 hRdAeadK hWrAeadK,
      by dsimp only [FltOutMem]; rw [← flt_ctx_repack_hs]; fperm hm8,
      by rw [ite_eq_right hNe]
         exact ⟨rfl, hSecK, hChsK, hShsK, hWrAeadK, hWrSeqK, hRdAeadK, hRdSeqK⟩⟩
private def FltEmitCtx (ro : RoState) (ctxPtr outWire outLenPtr outCap pos0 posA : BitVec 64)
    (ctx ctxA : SSL_SERVER_CTX) (c : Tls13Cipher) (btA : BufferedTranscript)
    (hsBufBs trBufA prefixBs : List UInt8) (keys : Tls13TrafficKeys) (mR mA : Mem 64) : Prop :=
  CtxPtrValid ctxPtr ∧ SrvCtxBufPreserved ctxA ctx ∧ ctxA.hs.hs_buf_len = ctx.hs.hs_buf_len ∧
  ctxA.in_len = 0#64 ∧ ctxA.send_ccs = ctx.send_ccs ∧ HsAeadVtablesRo ro mA ctxA.hs ∧
  posA.toNat ≤ outCap.toNat ∧ posA = pos0 + BitVec.ofNat 64 prefixBs.length ∧
  posA.toNat = pos0.toNat + prefixBs.length ∧ outLenPtr ≠ 0#64 ∧ outWire ≠ 0#64 ∧
  outWire.toNat + outCap.toNat < 2 ^ 64 ∧ ctx.hs.work_buf ≠ 0#64 ∧ 274 ≤ srvWlim ctx.hs ∧
  SrvTrWf ro ctxPtr ctxA.hs btA (some c) trBufA ∧ btA.err = false ∧ btA.md? = some c.hash ∧
  SrvAeadState ro ctxA.hs.write_aead (some (c, keys)) ∧ mA.inter ro.mem = ∅ ∧
  FltOutMem ctxPtr outWire outLenPtr outCap pos0 posA ctx ctxA hsBufBs trBufA prefixBs mR mA
private theorem flt_emit_err_mk {posA posErr : BitVec 64} {ctxPrev ctx' : SSL_SERVER_CTX}
    {c : Tls13Cipher} {btA : BufferedTranscript} {trBufA trBuf' prefixBs : List UInt8}
    {keys : Tls13TrafficKeys} {mA m' : Mem 64}
    (hE : FltEmitCtx ro ctxPtr outWire outLenPtr outCap pos0 posA ctx ctxPrev c btA hsBufBs trBufA
      prefixBs keys mR mA)
    (hCore' : SrvHsCorePreserved ctx'.hs ctxPrev.hs) (hCred' : ctx'.cred = ctxPrev.cred)
    (hIn' : ctx'.in_len = ctxPrev.in_len) (hSend' : ctx'.send_ccs = ctxPrev.send_ccs)
    (hDisj' : m'.inter ro.mem = ∅) (hVtab' : HsAeadVtablesRo ro m' ctx'.hs)
    (hWf' : TrBufWf ctx'.hs.transcript trBuf')
    (hm' : (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctxPrev.hs hsBufBs ⋆
      TrBufMem ctxPrev.hs.transcript trBuf' ⋆ region (outWire + posA) (outCap.toNat - posA.toNat) ⋆
      cell64 outLenPtr posErr ⋆
      ((region outWire pos0.toNat ⋆ Eq (prefixBs.At (outWire + pos0))) ⋆ Eq mR)) m') :
    FltEmitErrRes ro ctxPtr outWire outLenPtr outCap posErr ctx ctxPrev hsBufBs mR m' := by
  obtain ⟨_, hBuf, hHsBuf, hIn, hSend, _, hPosLe, hPosEq, hPosNat, _⟩ := hE
  have ⟨hWm, _⟩ := srvWorkMem_congr_buf (hsBufBs := hsBufBs) hBuf
  have ⟨hBuf'_, hHsBuf'_⟩ := srvCtxBufPreserved_of_core hCore' hCred'
  rw [hWm, trBufMem_congr_buf hBuf] at hm'
  exact ⟨ctx', trBuf', hCore', hIn'.trans hIn, hSend'.trans hSend,
    srvCtxBufPreserved_trans hBuf'_ hBuf, hHsBuf'_.trans hHsBuf, hVtab', hWf', hDisj',
    by fperm (region_out_merge_prefix hPosEq hPosLe hPosNat (by fperm hm'))⟩
private def FltEmitOkRes (ro : RoState) (ctxPtr outWire outLenPtr outCap pos0 pos' : BitVec 64)
    (ctx ctxPrev : SSL_SERVER_CTX) (c : Tls13Cipher) (bt' : BufferedTranscript)
    (hsBufBs wireAll : List UInt8) (keys : Tls13TrafficKeys) (seq' : BitVec 64)
    (mR m' : Mem 64) : Prop :=
  ∃ ctx' trBuf',
    SrvHsCorePreserved ctx'.hs ctxPrev.hs ∧ ctx'.hs.write_aead.seq = seq' ∧
    FltEmitCtx ro ctxPtr outWire outLenPtr outCap pos0 pos' ctx ctx' c bt' hsBufBs trBuf' wireAll
      keys mR m'
private theorem flt_emit_ok_mk {posA seqStep seq' : BitVec 64} {ctxPrev ctx' : SSL_SERVER_CTX}
    {c : Tls13Cipher} {btA bt' : BufferedTranscript} {trBufA trBuf' prefixBs addBs : List UInt8}
    {keys : Tls13TrafficKeys} {mA m' : Mem 64}
    (hE : FltEmitCtx ro ctxPtr outWire outLenPtr outCap pos0 posA ctx ctxPrev c btA hsBufBs trBufA
      prefixBs keys mR mA) (hFit : posA.toNat + addBs.length ≤ outCap.toNat)
    (hCore' : SrvHsCorePreserved ctx'.hs ctxPrev.hs) (hCred' : ctx'.cred = ctxPrev.cred)
    (hIn' : ctx'.in_len = ctxPrev.in_len) (hSend' : ctx'.send_ccs = ctxPrev.send_ccs)
    (hDisj' : m'.inter ro.mem = ∅) (hTr' : SrvTrWf ro ctxPtr ctx'.hs bt' (some c) trBuf')
    (hErr' : bt'.err = false) (hMd' : bt'.md? = some c.hash)
    (hSeq' : ctx'.hs.write_aead.seq = ctxPrev.hs.write_aead.seq + seqStep)
    (hSeqV : ctxPrev.hs.write_aead.seq + seqStep = seq')
    (hWr' : SrvAeadState ro ctx'.hs.write_aead (some (c, keys)))
    (hVtab' : HsAeadVtablesRo ro m' ctx'.hs)
    (hm' : (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctxPrev.hs hsBufBs ⋆
      TrBufMem ctxPrev.hs.transcript trBuf' ⋆ Eq (addBs.At (outWire + posA)) ⋆
      region (outWire + (posA + BitVec.ofNat 64 addBs.length))
        (outCap.toNat - (posA + BitVec.ofNat 64 addBs.length).toNat) ⋆
      cell64 outLenPtr (posA + BitVec.ofNat 64 addBs.length) ⋆
      ((region outWire pos0.toNat ⋆ Eq (prefixBs.At (outWire + pos0))) ⋆ Eq mR)) m') :
    FltEmitOkRes ro ctxPtr outWire outLenPtr outCap pos0
      (pos0 + BitVec.ofNat 64 (prefixBs ++ addBs).length) ctx ctxPrev c bt' hsBufBs
      (prefixBs ++ addBs) keys seq' mR m' := by
  obtain ⟨hCtxV, hBuf, hHsBuf, hIn, hSend, _, _, hPosEq, hPosNat, hOL, hON, hOOv, hWb, hWl, _⟩ := hE
  have ⟨hWm, _⟩ := srvWorkMem_congr_buf (hsBufBs := hsBufBs) hBuf
  have ⟨hBuf'_, hHsBuf'_⟩ := srvCtxBufPreserved_of_core hCore' hCred'; have hCapLt := outCap.isLt
  have hPEq : posA + BitVec.ofNat 64 addBs.length =
      pos0 + BitVec.ofNat 64 (prefixBs ++ addBs).length := by
    rw [hPosEq, bv64_add_ofNat, ← List.length_append]
  have hPNat : (pos0 + BitVec.ofNat 64 (prefixBs ++ addBs).length).toNat =
      pos0.toNat + (prefixBs ++ addBs).length := by
    rw [List.length_append, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hWm, trBufMem_congr_buf hBuf, hPEq] at hm'
  exact ⟨ctx', trBuf', hCore', hSeq'.trans hSeqV, hCtxV, srvCtxBufPreserved_trans hBuf'_ hBuf,
    hHsBuf'_.trans hHsBuf, hIn'.trans hIn, hSend'.trans hSend, hVtab',
    by rw [hPNat, List.length_append]; omega, rfl, hPNat, hOL, hON, hOOv, hWb, hWl, hTr', hErr',
    hMd', hWr', hDisj', by fperm (sep_concat_wire (pos0 := pos0) (posA := posA) (a := prefixBs)
      (b := addBs) hPosEq (by omega) (by fperm hm'))⟩
private theorem flt_emit_ctx_to_pre {posA : BitVec 64} {ctxA : SSL_SERVER_CTX} {c : Tls13Cipher}
    {btA : BufferedTranscript} {trBufA prefixBs : List UInt8} {keys : Tls13TrafficKeys}
    {mA : Mem 64}
    (hE : FltEmitCtx ro ctxPtr outWire outLenPtr outCap pos0 posA ctx ctxA c btA hsBufBs trBufA
      prefixBs keys mR mA) :
    SrvEmitPre ro ctxPtr outWire outLenPtr outCap posA ctxA btA (some c) hsBufBs trBufA c keys
      ((region outWire pos0.toNat ⋆ Eq (prefixBs.At (outWire + pos0))) ⋆ Eq mR) mA := by
  obtain ⟨hCtxV, hBuf, _, _, _, hVtab, hPosLe, _, _, hOL, hON, hOOv, hWb, _, hTr, hErr, hMd, hWr,
    hDisj, hm⟩ := hE
  have ⟨hWm, _⟩ := srvWorkMem_congr_buf (hsBufBs := hsBufBs) hBuf
  exact ⟨hCtxV, hVtab, hPosLe, hOL, hON, hOOv, by rw [hBuf.1.2.2.2.1]; exact hWb, hTr, hErr, hMd,
    hWr, by rw [hWm, trBufMem_congr_buf hBuf]; fperm hm, hDisj⟩
private theorem flt_emit_ee_cert_pre {pos2 : BitVec 64} {ctxK : SSL_SERVER_CTX} {c : Tls13Cipher}
    {btC : BufferedTranscript} {certDer trBufC shRec ccsOpt : List UInt8}
    {hsWrKeys : Tls13TrafficKeys} {m8 : Mem 64}
    (hE : FltEmitCtx ro ctxPtr outWire outLenPtr outCap pos0 pos2 ctx ctxK c btC hsBufBs trBufC
      (shRec ++ ccsOpt) hsWrKeys mR m8) (hDerL : certDer.length = ctx.cred.cert_der_len.toNat)
    (hCapNoOv : outCap.toNat + certDer.length + 256 < 2 ^ 64)
    (hBtCBnd : btC.hashedMsgs.length + 6 + (13 + certDer.length) < maxHashMsgBytes c.hash)
    (hWrSeqK : ctxK.hs.write_aead.seq = 0#64)
    (hCertSrc : (∃ R', (Eq (certDer.At ctx.cred.cert_der) ⋆ R') mR) ∨
      (∃ R_ro, (Eq (certDer.At ctx.cred.cert_der) ⋆ R_ro) ro.mem)) :
    let eeRec := tls13RecordSeal c hsWrKeys 0 srvEeMsgBytes ssl3RtHandshake 0
    let pos3 := pos2 + BitVec.ofNat 64 eeRec.length
    let certMsg := srvCertMsgBytes certDer
    let eeCertBs := eeRec ++ tls13RecordSeal c hsWrKeys 1 certMsg ssl3RtHandshake 0
    let btCert := ((btC.update srvEeMsgBytes).2.update certMsg).2
    let pos4 := pos0 + BitVec.ofNat 64 ((shRec ++ ccsOpt) ++ eeCertBs).length
    let Err p m := FltEmitErrRes ro ctxPtr outWire outLenPtr outCap p ctx ctxK hsBufBs mR m
    let P_ee : Post [i32] := fun r m9 =>
      if outCap.toNat < pos2.toNat + 38 then r.fst = -80#32 ∧ Err pos2 m9
      else if outCap.toNat < pos2.toNat + eeRec.length + certMsg.length + 64 ∨
          srvWlim ctx.hs < certMsg.length then r.fst = -80#32 ∧ Err pos3 m9
      else if 16384 < certMsg.length then r.fst = -22#32 ∧ Err pos3 m9
      else r.fst = 1#32 ∧
        btCert.hashedMsgs.length = btC.hashedMsgs.length + 6 + (13 + certDer.length) ∧
        FltEmitOkRes ro ctxPtr outWire outLenPtr outCap pos0 pos4 ctx ctxK c btCert hsBufBs
          ((shRec ++ ccsOpt) ++ eeCertBs) hsWrKeys 2#64 mR m9
    srvEmitEeCertSpec ro (ctxPtr, outWire, outLenPtr, outCap, ()) m8 P_ee X := by
  intro eeRec pos3 certMsg eeCertBs btCert pos4 Err P_ee
  have ⟨_, hBufK, _, _, _, _, _, _, _, _, _, _, _, hWlim274, _, hErrC, hBtCMd, _, hDisj8, _⟩ := hE
  have ⟨_, hWlimK⟩ := srvWorkMem_congr_buf (hsBufBs := hsBufBs) hBufK
  refine ⟨ctxK, btC, some c, certDer, hsBufBs, trBufC, pos2, c, hsWrKeys, _, flt_emit_ctx_to_pre hE,
    by rw [hBufK.2]; exact hDerL, by omega, by rw [hWlimK]; omega, hBtCBnd,
    by rw [hBufK.2]; exact bytesReadableDisj_of_mR hDisj8 hCertSrc, ?_⟩
  have hSeq0 : UInt64.ofBitVec ctxK.hs.write_aead.seq = 0 := by rw [hWrSeqK]; rfl
  have hEeLen : eeRec.length = 28 := by dsimp only [eeRec]; rw [tls13RecordSeal_length]; rfl
  have hCertMsgL : certMsg.length = 13 + certDer.length := by
    dsimp only [certMsg, srvCertMsgBytes, encodeU24BE]; simp; omega
  by_cases h1 : outCap.toNat < pos2.toNat + 38
  · rw [ite_eq_left h1]; intro ctx3 trBuf3 m9 hC hCr hIn hSn hD hV hWf hm9
    dsimp only [P_ee]; rw [ite_eq_left h1]
    exact ⟨rfl, flt_emit_err_mk hE hC hCr hIn hSn hD hV hWf hm9⟩
  rw [ite_eq_right h1, show tlsRecordSealBssl c hsWrKeys (UInt64.ofBitVec ctxK.hs.write_aead.seq)
    srvEeMsgBytes ssl3RtHandshake 0 = .ok eeRec by
      rw [hSeq0]; exact tlsRecordSealBssl_ok_of_le c hsWrKeys (by decide) (by decide)]
  dsimp only
  rw [hWlimK, show pos3.toNat = pos2.toNat + eeRec.length by
    dsimp only [pos3]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
  by_cases h2 : outCap.toNat < pos2.toNat + eeRec.length + certMsg.length + 64 ∨
      srvWlim ctx.hs < certMsg.length
  · rw [ite_eq_left h2]; intro ctx3 trBuf3 m9 hC hCr hIn hSn hD hV hWf hm9
    dsimp only [P_ee]; rw [ite_eq_right h1, ite_eq_left h2]
    exact ⟨rfl, flt_emit_err_mk hE hC hCr hIn hSn hD hV hWf hm9⟩
  rw [ite_eq_right h2]
  by_cases h3 : 16384 < certMsg.length
  · rw [show tlsRecordSealBssl c hsWrKeys (UInt64.ofBitVec ctxK.hs.write_aead.seq + 1) certMsg
      ssl3RtHandshake 0 = .error sslAdRecordOverflow by
        rw [hSeq0]; exact tlsRecordSealBssl_err_of_gt c hsWrKeys (by decide) h3]
    intro ctx3 trBuf3 m9 hC hCr hIn hSn hD hV hWf hm9
    dsimp only [P_ee]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    exact ⟨rfl, flt_emit_err_mk hE hC hCr hIn hSn hD hV hWf hm9⟩
  · rw [show tlsRecordSealBssl c hsWrKeys (UInt64.ofBitVec ctxK.hs.write_aead.seq + 1) certMsg
      ssl3RtHandshake 0 = .ok (tls13RecordSeal c hsWrKeys 1 certMsg ssl3RtHandshake 0) by
        rw [hSeq0]; exact tlsRecordSealBssl_ok_of_le c hsWrKeys (by decide) (by omega)]
    intro ctx3 trBuf3 m9 hC hCr hIn hSn hD hTr3 hSq hWr hV hm9
    dsimp only [P_ee]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    have hBt1 := bt_update_ok_props (bs := srvEeMsgBytes) hErrC hBtCMd
    have hBt2 := bt_update_ok_props (bs := certMsg) hBt1.1 hBt1.2.1
    have hEeCertL : eeCertBs.length = 28 + (certMsg.length + 22) := by
      dsimp only [eeCertBs]; rw [List.length_append, hEeLen, tls13RecordSeal_length]
    exact ⟨rfl, by rw [hBt2.2.2, hBt1.2.2, hCertMsgL]; rfl,
      flt_emit_ok_mk hE (by omega) hC hCr hIn hSn hD hTr3 hBt2.1 hBt2.2.1 hSq
        (by rw [hWrSeqK]; rfl) hWr hV hm9⟩
private theorem flt_emit_cv_pre {pos4 : BitVec 64} {ctx3 : SSL_SERVER_CTX} {c : Tls13Cipher}
    {btCert : BufferedTranscript} {trBuf3 prefixBs : List UInt8} {hsWrKeys : Tls13TrafficKeys}
    {m9 : Mem 64}
    (hE : FltEmitCtx ro ctxPtr outWire outLenPtr outCap pos0 pos4 ctx ctx3 c btCert hsBufBs trBuf3
      prefixBs hsWrKeys mR m9) (hCapNoOv : outCap.toNat + 128 < 2 ^ 64)
    (hWbNoOv : ctx.hs.work_buf.toNat + 274 < 2 ^ 64)
    (hBt3Bnd : btCert.hashedMsgs.length + 72 < maxHashMsgBytes c.hash)
    (hSeq3V : ctx3.hs.write_aead.seq = 2#64) :
    let sig64 := srvEd25519Sign (c0ArrToByteList ctx.cred.priv_seed)
      (certVerifySigInput true (c.hash.hash btCert.hashedMsgs))
    let cvMsg := srvCvMsgBytes sig64
    let cvRec := tls13RecordSeal c hsWrKeys 2 cvMsg ssl3RtHandshake 0
    let btCv := (btCert.update cvMsg).2
    let pos5 := pos0 + BitVec.ofNat 64 (prefixBs ++ cvRec).length
    let P_cv : Post [i32] := fun r m10 =>
      if outCap.toNat < pos4.toNat + 104 then
        r.fst = -80#32 ∧
        FltEmitErrRes ro ctxPtr outWire outLenPtr outCap pos4 ctx ctx3 hsBufBs mR m10
      else r.fst = 1#32 ∧ btCv.hashedMsgs.length = btCert.hashedMsgs.length + 72 ∧
        FltEmitOkRes ro ctxPtr outWire outLenPtr outCap pos0 pos5 ctx ctx3 c btCv hsBufBs
          (prefixBs ++ cvRec) hsWrKeys 3#64 mR m10
    srvEmitCvSpec ro (ctxPtr, outWire, outLenPtr, outCap, ()) m9 P_cv X := by
  intro sig64 cvMsg cvRec btCv pos5 P_cv
  have ⟨_, hBuf3, _, _, _, _, _, _, _, _, _, _, _, hWlim274, _, hErr3, hMd3, _⟩ := hE
  have ⟨_, hWlim3⟩ := srvWorkMem_congr_buf (hsBufBs := hsBufBs) hBuf3
  refine ⟨ctx3, btCert, some c, hsBufBs, trBuf3, c.hash.hash btCert.hashedMsgs, pos4, c, hsWrKeys,
    _, flt_emit_ctx_to_pre hE, hCapNoOv, by rw [hWlim3]; exact hWlim274,
    by rw [hBuf3.1.2.2.2.1]; exact hWbNoOv, bt_getHash_eq_of_ok hErr3 hMd3, hBt3Bnd, ?_⟩
  dsimp only; rw [hBuf3.2]
  by_cases h1 : outCap.toNat < pos4.toNat + 104
  · rw [ite_eq_left h1]; intro ctx4 trBuf4 m10 hC hCr hIn hSn hD hV hWf hm10
    dsimp only [P_cv]; rw [ite_eq_left h1]
    exact ⟨rfl, flt_emit_err_mk hE hC hCr hIn hSn hD hV hWf hm10⟩
  · have hSigL : sig64.length = 64 := srvEd25519Sign_length (c0ArrToByteList_length _)
    have hCvMsgL : cvMsg.length = 72 := by simp [cvMsg, srvCvMsgBytes, encodeU16BE, hSigL]
    have hCvRecL : cvRec.length = 94 := by rw [tls13RecordSeal_length, hCvMsgL]
    rw [ite_eq_right h1]
    change match tlsRecordSealBssl c hsWrKeys (UInt64.ofBitVec ctx3.hs.write_aead.seq) cvMsg
        ssl3RtHandshake 0 with | _ => _
    rw [show tlsRecordSealBssl c hsWrKeys (UInt64.ofBitVec ctx3.hs.write_aead.seq) cvMsg
      ssl3RtHandshake 0 = .ok cvRec by
        rw [show UInt64.ofBitVec ctx3.hs.write_aead.seq = 2 by rw [hSeq3V]; rfl]
        exact tlsRecordSealBssl_ok_of_le c hsWrKeys (by decide) (by omega)]
    intro ctx4 trBuf4 m10 hC hCr hIn hSn hD hTr4 hSq hWr hV hm10
    dsimp only [P_cv]; rw [ite_eq_right h1]
    have hBt4 := bt_update_ok_props (bs := cvMsg) hErr3 hMd3
    exact ⟨rfl, by rw [hBt4.2.2, hCvMsgL], flt_emit_ok_mk hE (by omega) hC hCr hIn hSn hD hTr4
      hBt4.1 hBt4.2.1 hSq (by rw [hSeq3V]; rfl) hWr hV hm10⟩
private theorem flt_emit_fin_pre {pos5 : BitVec 64} {ctx4 : SSL_SERVER_CTX} {c : Tls13Cipher}
    {btCv : BufferedTranscript} {trBuf4 prefixBs shs : List UInt8} {hsWrKeys : Tls13TrafficKeys}
    {m10 : Mem 64}
    (hE : FltEmitCtx ro ctxPtr outWire outLenPtr outCap pos0 pos5 ctx ctx4 c btCv hsBufBs trBuf4
      prefixBs hsWrKeys mR m10) (hCapNoOv : outCap.toNat + 128 < 2 ^ 64)
    (hCiph4 : cipherIdToCipher? ctx4.hs.cipher_id = some c)
    (hHlen4 : ctx4.hs.hash_len = BitVec.ofNat 8 c.hash.digestLen)
    (hShs4 : (c0ArrToByteList ctx4.hs.server_handshake_secret).take c.hash.digestLen = shs)
    (hBt4Bnd : btCv.hashedMsgs.length + 52 < maxHashMsgBytes c.hash)
    (hSeq4V : ctx4.hs.write_aead.seq = 3#64) :
    let finMsg := srvFinMsgBytes (tls13FinishedVerifyData c.hash
      (hkdfExpandLabel c.hash shs labelFinished [] c.hash.digestLen) (c.hash.hash btCv.hashedMsgs))
    let finRec := tls13RecordSeal c hsWrKeys 3 finMsg ssl3RtHandshake 0
    let btFin := (btCv.update finMsg).2
    let pos6 := pos0 + BitVec.ofNat 64 (prefixBs ++ finRec).length
    let P_fin : Post [i32] := fun r m11 =>
      if outCap.toNat < pos5.toNat + finMsg.length + 32 then
        r.fst = -80#32 ∧
        FltEmitErrRes ro ctxPtr outWire outLenPtr outCap pos5 ctx ctx4 hsBufBs mR m11
      else r.fst = 1#32 ∧ FltEmitOkRes ro ctxPtr outWire outLenPtr outCap pos0 pos6 ctx ctx4 c btFin
        hsBufBs (prefixBs ++ finRec) hsWrKeys 4#64 mR m11
    srvEmitFinSpec ro (ctxPtr, outWire, outLenPtr, outCap, ()) m10 P_fin X := by
  intro finMsg finRec btFin pos6 P_fin
  have ⟨_, hBuf4, _, _, _, _, _, _, _, _, _, _, _, hWlim274, _, hErr4, hMd4, _⟩ := hE
  have ⟨_, hWlim4⟩ := srvWorkMem_congr_buf (hsBufBs := hsBufBs) hBuf4
  refine ⟨ctx4, btCv, some c, hsBufBs, trBuf4, c.hash.hash btCv.hashedMsgs, pos5, c, hsWrKeys, _,
    flt_emit_ctx_to_pre hE, hCapNoOv, by rw [hWlim4]; omega, hCiph4, hHlen4,
    bt_getHash_eq_of_ok hErr4 hMd4, hBt4Bnd, ?_⟩
  dsimp only; rw [hShs4]
  change if outCap.toNat < pos5.toNat + finMsg.length + 32 then _
    else match tlsRecordSealBssl c hsWrKeys (UInt64.ofBitVec ctx4.hs.write_aead.seq) finMsg
      ssl3RtHandshake 0 with | _ => _
  by_cases h1 : outCap.toNat < pos5.toNat + finMsg.length + 32
  · rw [ite_eq_left h1]; intro ctx5 trBuf5 m11 hC hCr hIn hSn hD hV hWf hm11
    dsimp only [P_fin]; rw [ite_eq_left h1]
    exact ⟨rfl, flt_emit_err_mk hE hC hCr hIn hSn hD hV hWf hm11⟩
  · have hDigC := (cipher_digestLen_cases c).1
    have hFinMsgL : finMsg.length = 4 + c.hash.digestLen := by
      dsimp only [finMsg, srvFinMsgBytes, encodeU24BE]; simp [tls13FinishedVerifyData_length]; omega
    have hFinRecL : finRec.length = finMsg.length + 22 := tls13RecordSeal_length _ _ _ _ _
    rw [ite_eq_right h1, show tlsRecordSealBssl c hsWrKeys (UInt64.ofBitVec ctx4.hs.write_aead.seq)
      finMsg ssl3RtHandshake 0 = .ok finRec by
        rw [show UInt64.ofBitVec ctx4.hs.write_aead.seq = 3 by rw [hSeq4V]; rfl]
        exact tlsRecordSealBssl_ok_of_le c hsWrKeys (by decide) (by omega)]
    intro ctx5 trBuf5 m11 hC hCr hIn hSn hD hTr5 hSq hWr hV hm11
    dsimp only [P_fin]; rw [ite_eq_right h1]
    have hBt5 := bt_update_ok_props (bs := finMsg) hErr4 hMd4
    exact ⟨rfl, flt_emit_ok_mk hE (by omega) hC hCr hIn hSn hD hTr5 hBt5.1 hBt5.2.1 hSq
      (by rw [hSeq4V]; rfl) hWr hV hm11⟩
private theorem flt_install_app_pre {pos6 : BitVec 64} {ctx5 : SSL_SERVER_CTX} {c : Tls13Cipher}
    {ksHs : Tls13KsState} {btFin : BufferedTranscript} {trBuf5 flightBs : List UInt8}
    {m11 : Mem 64} (hHsV : HsPtrValid ctxPtr)
    (hBuf5 : SrvCtxBufPreserved ctx5 ctx) (hHsBuf5 : ctx5.hs.hs_buf_len = ctx.hs.hs_buf_len)
    (hVtab11 : HsAeadVtablesRo ro m11 ctx5.hs) (hMeth : SrvProtocolMethodRo ro ctx.hs.method)
    (hEvpAead : EvpAeadRo ro) (hCiph5 : cipherIdToCipher? ctx5.hs.cipher_id = some c)
    (hHlen5 : ctx5.hs.hash_len = BitVec.ofNat 8 c.hash.digestLen)
    (hKlen5 : ctx5.hs.key_len = BitVec.ofNat 8 c.keyLen) (hKsC : ksHs.cipher = c)
    (hSec5 : (c0ArrToByteList ctx5.hs.secret).take c.hash.digestLen = ksHs.secret)
    (hTr5 : SrvTrWf ro ctxPtr ctx5.hs btFin (some c) trBuf5) (hErr5 : btFin.err = false)
    (hMd5 : btFin.md? = some c.hash) (hDisj11 : m11.inter ro.mem = ∅)
    (hm11 : FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos6 ctx ctx5 hsBufBs trBuf5
      flightBs mR m11) :
    let ksApp := ksDeriveApplication (ksAdvance ksHs (List.replicate c.hash.digestLen 0))
      (c.hash.hash btFin.hashedMsgs)
    let P_app : Post [i32] := fun r m12 =>
      r.fst = 1#32 ∧ ∃ hs6 : SSL_HANDSHAKE,
        let ctx6 := ctx5.set_hs hs6
        SrvCtxBufPreserved ctx6 ctx ∧ SrvHsMetaPreserved hs6 ctx5.hs ∧
        ctx6.hs.hs_buf_len = ctx.hs.hs_buf_len ∧ SrvTrWf ro ctxPtr ctx6.hs btFin (some c) trBuf5 ∧
        m12.inter ro.mem = ∅ ∧ hs6.read_aead = ctx5.hs.read_aead ∧
        hs6.cipher_id = ctx5.hs.cipher_id ∧ hs6.hash_len = ctx5.hs.hash_len ∧
        hs6.key_len = ctx5.hs.key_len ∧ hs6.dead = ctx5.hs.dead ∧
        hs6.ecdhe_public = ctx5.hs.ecdhe_public ∧
        hs6.ecdhe_public_p256 = ctx5.hs.ecdhe_public_p256 ∧
        hs6.client_handshake_secret = ctx5.hs.client_handshake_secret ∧
        hs6.server_handshake_secret = ctx5.hs.server_handshake_secret ∧
        (c0ArrToByteList hs6.secret).take c.hash.digestLen = ksApp.secret ∧
        (c0ArrToByteList hs6.client_traffic_secret_0).take c.hash.digestLen =
          ksApp.clientTrafficSecret0 ∧
        (c0ArrToByteList hs6.server_traffic_secret_0).take c.hash.digestLen =
          ksApp.serverTrafficSecret0 ∧
        SrvAeadState ro hs6.write_aead (some (c, deriveTrafficKeys c ksApp.serverTrafficSecret0)) ∧
        hs6.write_aead.seq = 0#64 ∧
        FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos6 ctx ctx6 hsBufBs trBuf5 flightBs mR m12
    srvInstallAppWriteSpec ro (ctxPtr, ()) m11 P_app X := by
  intro ksApp P_app
  refine ⟨ctx5.hs, btFin, some c, c, c.hash.hash btFin.hashedMsgs,
    Eq ((ctx5.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
    TrBufMem ctx.hs.transcript trBuf5 ⋆ region outWire pos0.toNat ⋆
    Eq (flightBs.At (outWire + pos0)) ⋆
    region (outWire + pos6) (outCap.toNat - pos6.toNat) ⋆ cell64 outLenPtr pos6 ⋆ Eq mR,
    hHsV, hVtab11, by rw [hBuf5.1.2.2.2.2.2.2.2.2.2]; exact hMeth, hCiph5, hHlen5, hKlen5,
    evpAeadCipherRo_of_all hEvpAead c, hMd5, bt_getHash_eq_of_ok hErr5 hMd5, hTr5.1,
    by dsimp only [FltOutMem] at hm11; rw [flt_ctx_split_hs] at hm11; fperm hm11, hDisj11, ?_⟩
  have ⟨hSecEq, hCapEq, hSapEq⟩ :=
    ksApp_eq_of_hsToKsState (thFin := c.hash.hash btFin.hashedMsgs) hKsC hSec5
  dsimp only
  intro hs6 m12 hDisj12 hInst6 hMeta6 hHl6 _ hTr6 hRd6 hCiph6 hHlen6 hKlen6 hDead6 hEx6 hEp6
    hChs6 hShs6 hSec6 hCap6 hSap6 _ _ hWr6 hWrSeq6 hm12
  rw [hSecEq] at hSec6; rw [hCapEq] at hCap6; rw [hSapEq] at hSap6 hWr6
  exact ⟨rfl, hs6, ⟨srvHsInstallPreserved_trans hInst6 hBuf5.1, hBuf5.2⟩, hMeta6,
    hHl6.trans hHsBuf5,
    by unfold SrvTrWf; rw [show (ctx5.set_hs hs6).hs = hs6 from rfl, hTr6]; exact hTr5,
    hDisj12, hRd6, hCiph6, hHlen6, hKlen6, hDead6, hEx6, hEp6, hChs6, hShs6, hSec6, hCap6,
    hSap6, hWr6, hWrSeq6, by dsimp only [FltOutMem]; rw [← flt_ctx_repack_hs]; fperm hm12⟩
private theorem flt_fail_match_ecdhe {hs1 : SSL_HANDSHAKE} {trBuf : List UInt8}
    {st stE : SrvPureState} (alert : BitVec 32)
    (hM0 : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st) (hE : EcdhePreserved hs1 ctx.hs)
    (hTrWf : TrBufWf hs1.transcript trBuf)
    (hFailEq : srvFailPure stE alert = srvFailPure st alert) :
    let ctx1 := (ctx.set_in_len 0#64).set_hs hs1
    SrvCtxMatchesPure ro ctxPtr (srvCtxFailClosed ctx1 alert) hsBufBs
      (fltFailTrBuf ctx1.hs.transcript trBuf) (srvFailPure stE alert) := by
  rw [hFailEq]
  have ⟨_, hSend0, _, _, _, hIn0, hSrv0, hHrr0, hFin0, hCcs0, hCiph0, hGrp0, hHl0, hKl0,
    hSidL0, hSid0, hRand0, _, _, _, _, _, _, _, _, hEmp0, hWarn0, hCcsC0, hPeerAl0, _, hUnp0, _⟩ :=
    hM0
  have ⟨hInst, ⟨⟨eIn, eSrv, eHrr, eFin, eGrp, eSidL, eSid, eRand, eEmp, eWarn, eCcsC,
    ePeerAl, eUnp, _⟩, eCcs⟩, hHbL, _, _, hCiph, hHl, hKl, _⟩ := hE
  exact srvCtxMatches_failClosed (stCur := st) alert hM0 ⟨hInst, rfl⟩ hHbL hSend0 hTrWf
    ⟨by change decide (hs1.in_handshake ≠ 0#8) = _; rw [eIn]; exact hIn0,
     by change decide (hs1.is_server ≠ 0#8) = _; rw [eSrv]; exact hSrv0,
     by change decide (hs1.hrr_received ≠ 0#8) = _; rw [eHrr]; exact hHrr0,
     by change decide (hs1.finished_verified ≠ 0#8) = _; rw [eFin]; exact hFin0,
     by change decide (hs1.ccs_sent ≠ 0#8) = _; rw [eCcs]; exact hCcs0,
     hCiph.trans hCiph0, eGrp.trans hGrp0, by change hs1.hash_len.toNat = _; rw [hHl]; exact hHl0,
     by change hs1.key_len.toNat = _; rw [hKl]; exact hKl0, eSidL.trans hSidL0,
     by change c0ArrToByteList hs1.legacy_session_id = _; rw [eSid]; exact hSid0,
     by change c0ArrToByteList hs1.server_random = _; rw [eRand]; exact hRand0,
     eEmp.trans hEmp0, eWarn.trans hWarn0, eCcsC.trans hCcsC0, ePeerAl.trans hPeerAl0,
     by change decide (hs1.hs_has_unprocessed ≠ 0#8) = _; rw [eUnp]; exact hUnp0⟩
    ⟨rfl, rfl, rfl, rfl, rfl⟩
private def FltCcsBase (ro : RoState) (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    (hs1 hsCcs : SSL_HANDSHAKE) (hsBufBs trBuf : List UInt8) (st stE stCcs : SrvPureState) : Prop :=
  SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st ∧ StEcdheUpd st stE ∧
  stCcs = { stE with ccsSent := stCcs.ccsSent } ∧ EcdhePreserved hs1 ctx.hs ∧
  FltCcsFromHs1 hsCcs hs1 stCcs.ccsSent
private theorem srvHsMetaRel_of_ccs {ctxCur : SSL_SERVER_CTX} {hs1 hsCcs : SSL_HANDSHAKE}
    {c : Tls13Cipher} {trBuf : List UInt8} {st stE stCcs : SrvPureState}
    (hB : FltCcsBase ro ctxPtr ctx hs1 hsCcs hsBufBs trBuf st stE stCcs)
    (hMeta : SrvHsMetaPreserved ctxCur.hs hsCcs) (hSend : ctxCur.send_ccs = ctx.send_ccs)
    (hCiph : ctxCur.hs.cipher_id = ctx.hs.cipher_id)
    (hHlen : ctxCur.hs.hash_len = BitVec.ofNat 8 c.hash.digestLen)
    (hKlen : ctxCur.hs.key_len = BitVec.ofNat 8 c.keyLen) :
    decide (ctxCur.send_ccs ≠ 0#32) = stCcs.sendCcs ∧
    SrvHsMetaRel ctxCur.hs { stCcs with hashLen := c.hash.digestLen, keyLen := c.keyLen } ∧
    (stCcs.hsBufEnabled = st.hsBufEnabled ∧ stCcs.hsBufCap = st.hsBufCap ∧
      stCcs.hsBuf = st.hsBuf ∧ stCcs.workCap = st.workCap ∧ stCcs.wlim = st.wlim) := by
  obtain ⟨hM0, hStE, hStCcs, hE, hCcs⟩ := hB
  have hDigLt := cipher_digestLen_lt c
  have hKeyLt : c.keyLen < 256 := by rcases (cipher_digestLen_cases c).2 with h | h <;> omega
  obtain ⟨_, hSend0, _, _, _, hIn0, hSrv0, hHrr0, hFin0, _, hCiph0, hGrp0, _, _, hSidL0, hSid0,
    hRand0, _, _, _, _, _, _, _, _, hEmp0, hWarn0, hCcsC0, hPeerAl0, _, hUnp0, _⟩ := hM0
  obtain ⟨mIn, mSrv, mHrr, mFin, mCcs, mGrp, mSidL, mSid, mRand, mEmp, mWarn, mCcsC, mPeerAl,
    mUnp, _⟩ := hMeta
  obtain ⟨_, ⟨⟨cIn, cSrv, cHrr, cFin, cGrp, cSidL, cSid, cRand, cEmp, cWarn, cCcsC, cPeerAl,
    cUnp, _⟩, _⟩, cCcs, _⟩ := hCcs
  obtain ⟨_, ⟨⟨eIn, eSrv, eHrr, eFin, eGrp, eSidL, eSid, eRand, eEmp, eWarn, eCcsC, ePeerAl,
    eUnp, _⟩, _⟩, _⟩ := hE
  refine ⟨by rw [hSend, hStCcs, hStE]; exact hSend0,
    ⟨by rw [mIn, cIn, eIn, hStCcs, hStE]; exact hIn0,
     by rw [mSrv, cSrv, eSrv, hStCcs, hStE]; exact hSrv0,
     by rw [mHrr, cHrr, eHrr, hStCcs, hStE]; exact hHrr0,
     by rw [mFin, cFin, eFin, hStCcs, hStE]; exact hFin0,
     by rw [mCcs]; exact cCcs, by rw [hCiph, hStCcs, hStE]; exact hCiph0,
     by rw [mGrp, cGrp, eGrp, hStCcs, hStE]; exact hGrp0,
     by rw [hHlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDigLt],
     by rw [hKlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKeyLt],
     by rw [mSidL, cSidL, eSidL, hStCcs, hStE]; exact hSidL0,
     by rw [mSid, cSid, eSid, hStCcs, hStE]; exact hSid0,
     by rw [mRand, cRand, eRand, hStCcs, hStE]; exact hRand0,
     by rw [mEmp, cEmp, eEmp, hStCcs, hStE]; exact hEmp0,
     by rw [mWarn, cWarn, eWarn, hStCcs, hStE]; exact hWarn0,
     by rw [mCcsC, cCcsC, eCcsC, hStCcs, hStE]; exact hCcsC0,
     by rw [mPeerAl, cPeerAl, ePeerAl, hStCcs, hStE]; exact hPeerAl0,
     by rw [mUnp, cUnp, eUnp, hStCcs, hStE]; exact hUnp0⟩,
    by rw [hStCcs, hStE]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
private theorem flt_fail_match_km {ctxCur : SSL_SERVER_CTX} {hs1 hsCcs : SSL_HANDSHAKE}
    {c : Tls13Cipher} {trBuf trBufCur : List UInt8} {st stE stCcs : SrvPureState}
    (alert : BitVec 32)
    (hB : FltCcsBase ro ctxPtr ctx hs1 hsCcs hsBufBs trBuf st stE stCcs)
    (hMeta : SrvHsMetaPreserved ctxCur.hs hsCcs) (hBuf : SrvCtxBufPreserved ctxCur ctx)
    (hHsBuf : ctxCur.hs.hs_buf_len = ctx.hs.hs_buf_len) (hSend : ctxCur.send_ccs = ctx.send_ccs)
    (hCiph : ctxCur.hs.cipher_id = ctx.hs.cipher_id)
    (hHlen : ctxCur.hs.hash_len = BitVec.ofNat 8 c.hash.digestLen)
    (hKlen : ctxCur.hs.key_len = BitVec.ofNat 8 c.keyLen)
    (hTrWf : TrBufWf ctxCur.hs.transcript trBufCur) :
    let stKm := { stCcs with hashLen := c.hash.digestLen, keyLen := c.keyLen }
    SrvCtxMatchesPure ro ctxPtr (srvCtxFailClosed ctxCur alert) hsBufBs
      (fltFailTrBuf ctxCur.hs.transcript trBufCur) (srvFailPure stKm alert) := by
  let stKm : SrvPureState := { stCcs with hashLen := c.hash.digestLen, keyLen := c.keyLen }
  have ⟨hS, hM, hBf⟩ := srvHsMetaRel_of_ccs hB hMeta hSend hCiph hHlen hKlen
  exact srvCtxMatches_failClosed (stCur := stKm) alert hB.1 hBuf hHsBuf hS hTrWf hM hBf
private theorem flt_emit_fail_discharge {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]}
    {posErr : BitVec 64} {posErrN : Nat} {al : BitVec 32} {ctxPrev : SSL_SERVER_CTX}
    {hs1 hsCcs : SSL_HANDSHAKE} {c : Tls13Cipher} {trBuf : List UInt8} {st stE stCcs : SrvPureState}
    {R : Mem 64 → Prop} {m' : Mem 64} (hFail : Γ.Has "flt_fail" (fltFailSpec ro))
    (hCtxV : CtxPtrValid ctxPtr)
    (hB : FltCcsBase ro ctxPtr ctx hs1 hsCcs hsBufBs trBuf st stE stCcs)
    (hMetaPrev : SrvHsMetaPreserved ctxPrev.hs hsCcs)
    (hCiphPrev : ctxPrev.hs.cipher_id = ctx.hs.cipher_id)
    (hHlenPrev : ctxPrev.hs.hash_len = BitVec.ofNat 8 c.hash.digestLen)
    (hKlenPrev : ctxPrev.hs.key_len = BitVec.ofNat 8 c.keyLen)
    (hPosBv : posErr = BitVec.ofNat 64 posErrN) (hR : R mR)
    (hErrRes : FltEmitErrRes ro ctxPtr outWire outLenPtr outCap posErr ctx ctxPrev hsBufBs mR m')
    (hSpecErr : FltFailQ ro ctxPtr outWire outLenPtr outCap ctx hsBufBs R Q al posErrN
      (srvFailPure { stCcs with hashLen := c.hash.digestLen, keyLen := c.keyLen } al)) :
    wpRoInd ro Γ Ψ Q X (fltFailCall ctxPtr (Arg.var (-(-al)))) m' := by
  obtain ⟨ctx', trBuf', hCore', hIn', hSend', hBuf', hHsBuf', hVtab', hWf', hDisj', hm'⟩ := hErrRes
  have hNeg : -(-al) = al := bv32_neg_neg al
  exact flt_fail_discharge (ctx := ctx) (alertArg := Arg.var (-(-al))) hFail hCtxV hBuf' hHsBuf'
    hIn' hVtab' hWf' hDisj' hPosBv hR
    (by change SrvCtxMatchesPure _ _ (srvCtxFailClosed _ (-(-al))) _ _ _
        rw [hNeg]; exact flt_fail_match_km al hB (srvHsMetaPreserved_trans hCore'.2.1 hMetaPrev)
          hBuf' hHsBuf' hSend' (hCore'.2.2.2.2.1.trans hCiphPrev)
          (hCore'.2.2.2.2.2.1.trans hHlenPrev) (hCore'.2.2.2.2.2.2.1.trans hKlenPrev) hWf')
    hm' (by dsimp only [Arg.val]; rw [hNeg]; exact hSpecErr)
private abbrev fltStFin (stCcs : SrvPureState) (c : Tls13Cipher) (ksHs ksApp : Tls13KsState)
    (btFin : BufferedTranscript) (hsRdKeys appWrKeys : Tls13TrafficKeys) : SrvPureState :=
  { stCcs with
    srvState := 4#32, hsState := 7#32, wait := 3#32, dead := false, keyLen := c.keyLen,
    hsSecrets? := some ⟨ksApp.secret, ksHs.clientHsSecret, ksHs.serverHsSecret,
      ksApp.clientTrafficSecret0, ksApp.serverTrafficSecret0⟩,
    bt := btFin, btCid? := some c,
    rdAead? := some (c, hsRdKeys, 0#64), wrAead? := some (c, appWrKeys, 0#64) }
private theorem flight_final_discharge {pos6 : BitVec 64} {ctx5 : SSL_SERVER_CTX}
    {hs1 hsCcs hs6 : SSL_HANDSHAKE} {st stE stCcs : SrvPureState} {c : Tls13Cipher}
    {ksHs ksApp : Tls13KsState} {btFin : BufferedTranscript}
    {trBuf trBuf5 flightBs flightRef : List UInt8} {hsRdKeys appWrKeys : Tls13TrafficKeys}
    {R : Mem 64 → Prop} {mFinal : Mem 64} {Q : Post [i32]}
    (hB : FltCcsBase ro ctxPtr ctx hs1 hsCcs hsBufBs trBuf st stE stCcs) (hDead0 : st.dead = false)
    (hFin0 : st.finishedVerified = false)
    (hPriv1 : c0ArrToByteList hs1.ecdhe_private = stE.ecdhePrivate)
    (hPubX1 : c0ArrToByteList hs1.ecdhe_public = stE.ecdhePublicX)
    (hPubP1 : c0ArrToByteList hs1.ecdhe_public_p256 = stE.ecdhePublicP)
    (hSh1 : c0ArrToByteList hs1.ecdhe_shared = stE.ecdheShared)
    (hMeta6C : SrvHsMetaPreserved hs6 hsCcs) (hBuf6 : SrvCtxBufPreserved (ctx5.set_hs hs6) ctx)
    (hHsBuf6 : (ctx5.set_hs hs6).hs.hs_buf_len = ctx.hs.hs_buf_len) (hIn5 : ctx5.in_len = 0#64)
    (hSend5 : ctx5.send_ccs = ctx.send_ccs) (hDisjF : mFinal.inter ro.mem = ∅)
    (hCiph6 : hs6.cipher_id = ctx.hs.cipher_id)
    (hHlen6 : hs6.hash_len = BitVec.ofNat 8 c.hash.digestLen)
    (hHlenSt : st.hashLen = c.hash.digestLen) (hKlen6 : hs6.key_len = BitVec.ofNat 8 c.keyLen)
    (hDead6 : hs6.dead = ctx.hs.dead) (hEx6 : hs6.ecdhe_public = hs1.ecdhe_public)
    (hEp6 : hs6.ecdhe_public_p256 = hs1.ecdhe_public_p256)
    (hChs6 : (c0ArrToByteList hs6.client_handshake_secret).take c.hash.digestLen =
      ksHs.clientHsSecret)
    (hShs6 : (c0ArrToByteList hs6.server_handshake_secret).take c.hash.digestLen =
      ksHs.serverHsSecret)
    (hSec6 : (c0ArrToByteList hs6.secret).take c.hash.digestLen = ksApp.secret)
    (hCap6 : (c0ArrToByteList hs6.client_traffic_secret_0).take c.hash.digestLen =
      ksApp.clientTrafficSecret0)
    (hSap6 : (c0ArrToByteList hs6.server_traffic_secret_0).take c.hash.digestLen =
      ksApp.serverTrafficSecret0)
    (hRdAead6 : SrvAeadState ro hs6.read_aead (some (c, hsRdKeys)))
    (hRdSeq6 : hs6.read_aead.seq = 0#64)
    (hWrAead6 : SrvAeadState ro hs6.write_aead (some (c, appWrKeys)))
    (hWrSeq6 : hs6.write_aead.seq = 0#64)
    (hTr6 : SrvTrWf ro ctxPtr (ctx5.set_hs hs6).hs btFin (some c) trBuf5)
    (hFltEq : flightBs = flightRef) (hPos6Eq : pos6 = pos0 + BitVec.ofNat 64 flightRef.length)
    (hR : R mR)
    (hm : FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos6 ctx
      (((ctx5.set_hs hs6).set_hs ((hs6.set_state 7#32).set_wait 3#32)).set_srv_state 4#32)
      hsBufBs trBuf5 flightBs mR mFinal)
    (hSpecOk : FltOkQ ro ctxPtr outWire outLenPtr outCap pos0 ctx hsBufBs flightRef R Q
      (fltStFin stCcs c ksHs ksApp btFin hsRdKeys appWrKeys)) :
    Q (1#32, ()) mFinal := by
  let ctx6 := ctx5.set_hs hs6; let stFin := fltStFin stCcs c ksHs ksApp btFin hsRdKeys appWrKeys
  let ctxF := (ctx6.set_hs ((hs6.set_state 7#32).set_wait 3#32)).set_srv_state 4#32
  have ⟨hM0, hStE, hStCcs, hE, hCcs⟩ := hB
  have hHlCcs : stCcs.hashLen = c.hash.digestLen := by rw [hStCcs, hStE]; exact hHlenSt
  have ⟨hSendF, hMetaF, b1, b2, b3, b4, b5⟩ :=
    srvHsMetaRel_of_ccs (ctxCur := ctx6) hB hMeta6C hSend5 hCiph6 hHlen6 hKlen6
  obtain ⟨mIn, mSrv, mHrr, mFin, mCcs, mCiph, mGrp, mHl, mKl, mSidL, mSid, mRand, mEmp, mWarn,
    mCcsC, mPeerAl, mUnp⟩ := hMetaF
  obtain ⟨_, _, _, _, hDeadM, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPeerX0, hPeerP0,
    _, _, hRes0, _, _, _, _, hLast0, _, hHbEn0, hHbProps0, hWc0, hWl0, _⟩ := hM0
  have ⟨_, hWlimEq⟩ := srvWorkMem_congr_buf (hsBufBs := hsBufBs) hBuf6
  have hInst : SrvHsInstallPreserved hs6 ctx.hs := hBuf6.1
  have hDead6' : hs6.dead = 0#8 := by
    rw [hDead6]; exact Classical.byContradiction fun hne => by
      rw [decide_eq_true hne, hDead0] at hDeadM; cases hDeadM
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, mPriv, mPX, mPP, mSh, mRes, mLast⟩ := hMeta6C
  obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, cPX, cPP, cRes, cLast⟩, cPriv, cSh⟩, _⟩ :=
    hCcs
  obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ePX, ePP, eRes, eLast⟩, _⟩, _⟩ := hE
  rw [hFltEq, hPos6Eq] at hm
  exact hSpecOk ctxF trBuf5 mFinal hBuf6 hHsBuf6 hIn5 hDisjF
    (hsAeadVtablesRo_of_srvAeadStates hDisjF hRdAead6 hWrAead6)
    ⟨rfl, hSendF, rfl, rfl, (by change decide (hs6.dead ≠ 0#8) = false; simp [hDead6']),
      mIn, mSrv, mHrr, mFin, mCcs, mCiph, mGrp,
      (by change hs6.hash_len.toNat = stCcs.hashLen; rw [hHlCcs]; exact mHl),
      mKl, mSidL, mSid, mRand,
      (by change c0ArrToByteList hs6.ecdhe_private = _; rw [mPriv, cPriv, hPriv1, hStCcs]),
      (by change c0ArrToByteList hs6.ecdhe_public = _; rw [hEx6, hPubX1, hStCcs]),
      (by change c0ArrToByteList hs6.ecdhe_public_p256 = _; rw [hEp6, hPubP1, hStCcs]),
      (by change c0ArrToByteList hs6.peer_pubkey = _
          rw [mPX, cPX, ePX, hStCcs, hStE]; exact hPeerX0),
      (by change c0ArrToByteList hs6.peer_ecdhe_p256 = _
          rw [mPP, cPP, ePP, hStCcs, hStE]; exact hPeerP0),
      (by change c0ArrToByteList hs6.ecdhe_shared = _; rw [mSh, cSh, hSh1, hStCcs]),
      (fun secs hsecs => by
        injection hsecs with heq; subst heq
        change (c0ArrToByteList hs6.secret).take stCcs.hashLen = _ ∧
          (c0ArrToByteList hs6.client_handshake_secret).take stCcs.hashLen = _ ∧
          (c0ArrToByteList hs6.server_handshake_secret).take stCcs.hashLen = _ ∧
          (c0ArrToByteList hs6.client_traffic_secret_0).take stCcs.hashLen = _ ∧
          (c0ArrToByteList hs6.server_traffic_secret_0).take stCcs.hashLen = _
        rw [hHlCcs]; exact ⟨hSec6, hChs6, hShs6, hCap6, hSap6⟩),
      (fun resSec hres => by
        change stCcs.resumptionSecret? = some resSec at hres
        change (c0ArrToByteList hs6.resumption_master_secret).take stCcs.hashLen = resSec
        rw [mRes, cRes, eRes, hHlCcs, ← hHlenSt]
        exact hRes0 resSec (by rwa [hStCcs, hStE] at hres)),
      mEmp, mWarn, mCcsC, mPeerAl,
      (by change hs6.last_alert = _; rw [mLast, cLast, eLast, hStCcs, hStE]; exact hLast0),
      mUnp,
      (by change decide (hs6.hs_buf ≠ 0#64 ∧ hs6.hs_buf_cap ≠ 0#64) = stFin.hsBufEnabled
          rw [hInst.2.2.2.2.2.1, hInst.2.2.2.2.2.2.1, b1]; exact hHbEn0),
      (fun hEn => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hHbProps0 (by rwa [b1] at hEn)
        change hsBufBs.length = hs6.hs_buf_cap.toNat ∧ hs6.hs_buf_cap.toNat = stFin.hsBufCap ∧
          hs6.hs_buf_len.toNat = stFin.hsBuf.length ∧ stFin.hsBuf.length ≤ stFin.hsBufCap ∧
          hsBufBs.take stFin.hsBuf.length = stFin.hsBuf
        rw [hInst.2.2.2.2.2.2.1, show hs6.hs_buf_len = ctx.hs.hs_buf_len from hHsBuf6, b2, b3]
        exact ⟨h1, h2, h3, h4, h5⟩),
      (by change hs6.work_cap.toNat = stFin.workCap; rw [hInst.2.2.2.2.1, b4]; exact hWc0),
      (by change srvWlim ((hs6.set_state 7#32).set_wait 3#32) = stFin.wlim
          rw [show srvWlim ((hs6.set_state 7#32).set_wait 3#32) = srvWlim ctx6.hs from rfl,
            hWlimEq, b5]; exact hWl0),
      hRdAead6, (fun _ _ _ h => by injection h with heq; cases heq; exact hRdSeq6),
      hWrAead6, (fun _ _ _ h => by injection h with heq; cases heq; exact hWrSeq6),
      (fun _ => hTr6), (fun h => by cases h),
      (fun h => by
        change stCcs.finishedVerified = true ∧ _ at h; rw [hStCcs, hStE, hFin0] at h; cases h.1)⟩
    (by fperm (sep_eq_to_R_flt hR (by fperm hm : ((Eq (ctxF.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf5 ⋆ region outWire pos0.toNat ⋆
      Eq (flightRef.At (outWire + pos0)) ⋆
      region (outWire + (pos0 + BitVec.ofNat 64 flightRef.length))
        (outCap.toNat - (pos0 + BitVec.ofNat 64 flightRef.length).toNat) ⋆
      cell64 outLenPtr (pos0 + BitVec.ofNat 64 flightRef.length)) ⋆ Eq mR) mFinal)))

end FltShared
private abbrev fltStCcs (stE : SrvPureState) (ccsOpt : List UInt8) : SrvPureState :=
  { stE with ccsSent := stE.ccsSent || !ccsOpt.isEmpty }
private abbrev fltBtSh (btA : BufferedTranscript) (chMsg shRec : List UInt8) :
    BufferedTranscript := ((btA.update chMsg).2.update (shRec.drop 5)).2
private abbrev fltKsHs (stE : SrvPureState) (c : Tls13Cipher) (btA : BufferedTranscript)
    (chMsg shRec : List UInt8) : Tls13KsState :=
  ksDeriveHandshake (ksAdvance (ksInit c none) stE.ecdheShared)
    (c.hash.hash (fltBtSh btA chMsg shRec).hashedMsgs)
private abbrev fltEeRec (stE : SrvPureState) (c : Tls13Cipher) (btA : BufferedTranscript)
    (chMsg shRec : List UInt8) : List UInt8 :=
  tls13RecordSeal c (deriveTrafficKeys c (fltKsHs stE c btA chMsg shRec).serverHsSecret)
    0 srvEeMsgBytes ssl3RtHandshake 0
private abbrev fltCertRec (stE : SrvPureState) (c : Tls13Cipher) (btA : BufferedTranscript)
    (certDer chMsg shRec : List UInt8) : List UInt8 :=
  tls13RecordSeal c (deriveTrafficKeys c (fltKsHs stE c btA chMsg shRec).serverHsSecret)
    1 (srvCertMsgBytes certDer) ssl3RtHandshake 0
private abbrev fltCvRec (stE : SrvPureState) (c : Tls13Cipher) (btA : BufferedTranscript)
    (certDer privSeed chMsg shRec : List UInt8) : List UInt8 :=
  tls13RecordSeal c (deriveTrafficKeys c (fltKsHs stE c btA chMsg shRec).serverHsSecret) 2
    (srvCvMsgBytes (srvEd25519Sign privSeed (certVerifySigInput true (c.hash.hash
      (((fltBtSh btA chMsg shRec).update srvEeMsgBytes).2.update
        (srvCertMsgBytes certDer)).2.hashedMsgs)))) ssl3RtHandshake 0
private abbrev fltFinMsg (stE : SrvPureState) (c : Tls13Cipher) (btA : BufferedTranscript)
    (certDer privSeed chMsg shRec : List UInt8) : List UInt8 :=
  let btCert :=
    (((fltBtSh btA chMsg shRec).update srvEeMsgBytes).2.update (srvCertMsgBytes certDer)).2
  let sig := srvEd25519Sign privSeed (certVerifySigInput true (c.hash.hash btCert.hashedMsgs))
  srvFinMsgBytes (tls13FinishedVerifyData c.hash (hkdfExpandLabel c.hash
    (fltKsHs stE c btA chMsg shRec).serverHsSecret labelFinished [] c.hash.digestLen)
    (c.hash.hash (btCert.update (srvCvMsgBytes sig)).2.hashedMsgs))
private theorem srvFlightPure_bt0_none {st stE : SrvPureState} {ctx : SSL_SERVER_CTX}
    {certDer privSeed chMsg shRec : List UInt8} {pos0 outCap : Nat}
    (hEcS : srvComputeEcdheState st = .ok stE)
    (hNotBad : ¬ (pos0 > outCap ∨ outCap - pos0 < 256 ∨ stE.workCap < 2048))
    (hStE : StEcdheUpd st stE) (hCiphM : ctx.hs.cipher_id = st.cipherId)
    (hShRef : emitShRecBytes stE.selectedGroup stE.cipherId false
      (stE.legacySid.take stE.legacySidLen.toNat) stE.serverRandom stE.ecdhePublicX
      stE.ecdhePublicP = shRec)
    (hFail : st.bt.err = true ∨ cipherIdToCipher? ctx.hs.cipher_id = none) :
    srvFlightPure st certDer privSeed chMsg pos0 outCap =
      .err 80#32 (pos0 + shRec.length) (srvFailPure stE 80#32) := by
  unfold srvFlightPure; rw [hEcS]; dsimp only; rw [ite_eq_right hNotBad, hShRef]
  rcases hFail with hErr | hNone
  · rw [show stE.bt.err = true by rw [hStE]; exact hErr, ite_eq_left rfl]
  · rw [show cipherIdToCipher? stE.cipherId = none by rw [hStE, ← hCiphM]; exact hNone]
    by_cases hE : stE.bt.err = true <;> simp [hE]
private theorem flt_bt0_inner {st stE : SrvPureState} {ctx : SSL_SERVER_CTX} {c : Tls13Cipher}
    {btA : BufferedTranscript} {d1 : Decidable (stE.srvState = 0#32)}
    {d2 : Decidable (stE.bt.md?.isSome = true ∧ ¬ (stE.btCid? = some c))}
    {d3 : Decidable (stE.bt.md? = some c.hash)} (hStE : StEcdheUpd st stE)
    (hSrvSt0 : ctx.srv_state = st.srvState) (hCiphM : ctx.hs.cipher_id = st.cipherId)
    (hBtAEq : btA = if ctx.srv_state = 0#32 then
      (st.bt.initHash (UInt16.ofBitVec ctx.hs.cipher_id)).2 else st.bt)
    (hMdA : btA.md? = some c.hash)
    (hCiphPre : (st.btCid? = none ∧ st.bt.md? = none) ∨
      (st.btCid? = some c ∧ st.bt.md? = some c.hash)) :
    (@ite _ (stE.srvState = 0#32) d1
      (@ite _ (stE.bt.md?.isSome = true ∧ ¬ (stE.btCid? = some c)) d2 none
        (some (c, (stE.bt.initHash (UInt16.ofBitVec stE.cipherId)).2)))
      (@ite _ (stE.bt.md? = some c.hash) d3 (some (c, stE.bt)) none)) = some (c, btA) := by
  by_cases hS0 : stE.srvState = 0#32
  · have hNoBad : ¬ (stE.bt.md?.isSome = true ∧ ¬ (stE.btCid? = some c)) := by
      rw [hStE]; rcases hCiphPre with ⟨_, hn⟩ | ⟨hc, _⟩ <;> simp [*]
    rw [ite_eq_left hS0, ite_eq_right hNoBad, hBtAEq,
      ite_eq_left (hSrvSt0.trans (by rw [← hS0, hStE])), hStE, ← hCiphM]
  · have hS0c : ctx.srv_state ≠ 0#32 := fun h => hS0 (by rw [hStE, ← hSrvSt0]; exact h)
    rw [ite_eq_right hS0c] at hBtAEq; rw [hBtAEq] at hMdA
    rw [ite_eq_right hS0, ite_eq_left (by rw [hStE]; exact hMdA), hStE, ← hBtAEq]
private def FltPostBt0Hyps (st stE : SrvPureState) (ctx : SSL_SERVER_CTX)
    (shRec ccsOpt : List UInt8) (pos0 outCap pos2N : Nat) (c : Tls13Cipher)
    (btA : BufferedTranscript) : Prop :=
  srvComputeEcdheState st = .ok stE ∧
  ¬ (pos0 > outCap ∨ outCap - pos0 < 256 ∨ stE.workCap < 2048) ∧
  StEcdheUpd st stE ∧ ctx.srv_state = st.srvState ∧ ctx.hs.cipher_id = st.cipherId ∧
  emitShRecBytes stE.selectedGroup stE.cipherId false (stE.legacySid.take stE.legacySidLen.toNat)
    stE.serverRandom stE.ecdhePublicX stE.ecdhePublicP = shRec ∧
  st.bt.err = false ∧ cipherIdToCipher? ctx.hs.cipher_id = some c ∧
  btA = (if ctx.srv_state = 0#32 then
    (st.bt.initHash (UInt16.ofBitVec ctx.hs.cipher_id)).2 else st.bt) ∧
  btA.md? = some c.hash ∧
  ((st.btCid? = none ∧ st.bt.md? = none) ∨ (st.btCid? = some c ∧ st.bt.md? = some c.hash)) ∧
  (if stE.sendCcs ∧ !stE.ccsSent ∧ pos0 + shRec.length + 6 ≤ outCap
    then ccsRecordBytes else []) = ccsOpt ∧ pos0 + shRec.length + ccsOpt.length = pos2N
private theorem srvFlightPure_post_bt0_base {st stE : SrvPureState} {ctx : SSL_SERVER_CTX}
    {certDer privSeed chMsg shRec ccsOpt : List UInt8} {pos0 outCap pos2N : Nat}
    {c : Tls13Cipher} {btA : BufferedTranscript}
    (h : FltPostBt0Hyps st stE ctx shRec ccsOpt pos0 outCap pos2N c btA) :
    let stCcs := fltStCcs stE ccsOpt
    let stKm : SrvPureState := { stCcs with hashLen := c.hash.digestLen, keyLen := c.keyLen }
    let ks := fltKsHs stE c btA chMsg shRec; let wk := deriveTrafficKeys c ks.serverHsSecret
    let ee := fltEeRec stE c btA chMsg shRec; let ce := fltCertRec stE c btA certDer chMsg shRec
    let cv := fltCvRec stE c btA certDer privSeed chMsg shRec
    let fm := fltFinMsg stE c btA certDer privSeed chMsg shRec
    let fr := tls13RecordSeal c wk 3 fm ssl3RtHandshake 0
    let btCert :=
      (((fltBtSh btA chMsg shRec).update srvEeMsgBytes).2.update (srvCertMsgBytes certDer)).2
    let btFin := ((btCert.update (srvCvMsgBytes (srvEd25519Sign privSeed
      (certVerifySigInput true (c.hash.hash btCert.hashedMsgs))))).2.update fm).2
    let ka := ksDeriveApplication (ksAdvance ks (List.replicate c.hash.digestLen 0))
      (c.hash.hash btFin.hashedMsgs)
    srvFlightPure st certDer privSeed chMsg pos0 outCap =
      if ¬ (stE.hashLen = c.hash.digestLen) then .err 80#32 pos2N (srvFailPure stKm 80#32)
      else if outCap < pos2N + 38 then .err 80#32 pos2N (srvFailPure stKm 80#32)
      else if outCap < pos2N + ee.length + (srvCertMsgBytes certDer).length + 64 ∨
          stE.wlim < (srvCertMsgBytes certDer).length then
        .err 80#32 (pos2N + ee.length) (srvFailPure stKm 80#32)
      else if 16384 < (srvCertMsgBytes certDer).length then
        .err 22#32 (pos2N + ee.length) (srvFailPure stKm 22#32)
      else if outCap < pos2N + ee.length + ce.length + 104 then
        .err 80#32 (pos2N + ee.length + ce.length) (srvFailPure stKm 80#32)
      else if outCap < pos2N + ee.length + ce.length + cv.length + fm.length + 32 then
        .err 80#32 (pos2N + ee.length + ce.length + cv.length) (srvFailPure stKm 80#32)
      else .ok c (shRec ++ ccsOpt ++ ee ++ ce ++ cv ++ fr)
        (fltStFin stCcs c ks ka btFin (deriveTrafficKeys c ks.clientHsSecret)
          (deriveTrafficKeys c ka.serverTrafficSecret0)) := by
  obtain ⟨hEcS, hNotBad, hStE, hSrvSt0, hCiphM, hShRef, hBtErrF, hCiph0, hBtAEq, hMdA, hCiphPre,
    hCcsOptEq, hPos2N⟩ := h
  unfold srvFlightPure; rw [hEcS]; dsimp only
  rw [ite_eq_right hNotBad, hShRef, show stE.bt.err = false by rw [hStE]; exact hBtErrF,
    ite_eq_right (by decide),
    show cipherIdToCipher? stE.cipherId = some c by rw [hStE, ← hCiphM]; exact hCiph0]
  dsimp only; rw [flt_bt0_inner hStE hSrvSt0 hCiphM hBtAEq hMdA hCiphPre]; dsimp only
  rw [hCcsOptEq, hPos2N]
private theorem flt_sh_pos1_props {ctx : SSL_SERVER_CTX} {hs1 : SSL_HANDSHAKE}
    {st stE : SrvPureState} {pos0 outCap : BitVec 64} (hStE : StEcdheUpd st stE)
    (hGrpM : ctx.hs.selected_group = st.selectedGroup) (hCiphM : ctx.hs.cipher_id = st.cipherId)
    (hSidLM : ctx.hs.legacy_session_id_len = st.legacySidLen)
    (hSidM : c0ArrToByteList ctx.hs.legacy_session_id = st.legacySid)
    (hRandM : c0ArrToByteList ctx.hs.server_random = st.serverRandom)
    (hPubX1 : c0ArrToByteList hs1.ecdhe_public = stE.ecdhePublicX)
    (hPubP1 : c0ArrToByteList hs1.ecdhe_public_p256 = stE.ecdhePublicP)
    (hSidLe : ctx.hs.legacy_session_id_len.toNat ≤ 32)
    (hPos0Le : pos0.toNat ≤ outCap.toNat) (hCap256 : 256 ≤ outCap.toNat - pos0.toNat) :
    let sid := (c0ArrToByteList ctx.hs.legacy_session_id).take ctx.hs.legacy_session_id_len.toNat
    let shRec := emitShRecBytes ctx.hs.selected_group ctx.hs.cipher_id false sid
      (c0ArrToByteList ctx.hs.server_random)
      (c0ArrToByteList hs1.ecdhe_public) (c0ArrToByteList hs1.ecdhe_public_p256)
    let pos1 := pos0 + BitVec.ofNat 64 shRec.length
    emitShRecBytes stE.selectedGroup stE.cipherId false (stE.legacySid.take stE.legacySidLen.toNat)
        stE.serverRandom stE.ecdhePublicX stE.ecdhePublicP = shRec ∧
    5 ≤ shRec.length ∧ shRec.length ≤ 160 ∧ pos1.toNat = pos0.toNat + shRec.length ∧
    pos1 = BitVec.ofNat 64 (pos0.toNat + shRec.length) ∧ pos1.toNat ≤ outCap.toNat ∧
    pos0 + BitVec.ofNat 64 shRec.length - pos0 - (5 : BitVec 64) =
      BitVec.ofNat 64 (shRec.length - 5) := by
  intro sid shRec pos1
  have hBnd : 5 ≤ shRec.length ∧ shRec.length ≤ 160 := emitShRecBytes_bounds
    ctx.hs.selected_group ctx.hs.cipher_id sid (c0ArrToByteList ctx.hs.server_random)
    (c0ArrToByteList hs1.ecdhe_public) (c0ArrToByteList hs1.ecdhe_public_p256)
    (by dsimp only [sid]; rw [List.length_take]; omega)
    (c0ArrToByteList_length _) (c0ArrToByteList_length _) (c0ArrToByteList_length _)
  have hP1Nat : pos1.toNat = pos0.toNat + shRec.length := by
    dsimp only [pos1]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by have := outCap.isLt; omega)]
  refine ⟨by rw [show stE.selectedGroup = ctx.hs.selected_group by rw [hStE, ← hGrpM],
      show stE.cipherId = ctx.hs.cipher_id by rw [hStE, ← hCiphM],
      show stE.legacySid = c0ArrToByteList ctx.hs.legacy_session_id by rw [hStE, ← hSidM],
      show stE.legacySidLen = ctx.hs.legacy_session_id_len by rw [hStE, ← hSidLM],
      show stE.serverRandom = c0ArrToByteList ctx.hs.server_random by rw [hStE, ← hRandM],
      ← hPubX1, ← hPubP1], hBnd.1, hBnd.2, hP1Nat,
    by rw [← hP1Nat, BitVec.ofNat_toNat, BitVec.setWidth_eq], by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [show pos0 + BitVec.ofNat 64 shRec.length - pos0 = BitVec.ofNat 64 shRec.length by bv_omega,
    BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (5 : BitVec 64).toNat = 5 from rfl]; omega
private theorem flt_pos2_props {ctx : SSL_SERVER_CTX} {st stE : SrvPureState}
    {pos0 outCap : BitVec 64} {shRec : List UInt8} (hStE : StEcdheUpd st stE)
    (hSend0 : decide (ctx.send_ccs ≠ 0#32) = st.sendCcs)
    (hCcsM : decide (ctx.hs.ccs_sent ≠ 0#8) = st.ccsSent)
    (hPos0Le : pos0.toNat ≤ outCap.toNat) (hCap256 : 256 ≤ outCap.toNat - pos0.toNat)
    (hShLe : shRec.length ≤ 160) :
    let ccsOpt := if ctx.send_ccs ≠ 0#32 ∧ ctx.hs.ccs_sent = 0#8 ∧
        pos0.toNat + shRec.length + 6 ≤ outCap.toNat then ccsRecordBytes else []
    let pos2 := pos0 + BitVec.ofNat 64 (shRec ++ ccsOpt).length
    (if stE.sendCcs ∧ !stE.ccsSent ∧ pos0.toNat + shRec.length + 6 ≤ outCap.toNat
      then ccsRecordBytes else []) = ccsOpt ∧
    pos2.toNat = pos0.toNat + (shRec ++ ccsOpt).length ∧ pos2.toNat ≤ outCap.toNat := by
  intro ccsOpt pos2
  have hNat : pos2.toNat = pos0.toNat + (shRec ++ ccsOpt).length := by
    dsimp only [pos2, ccsOpt]; split <;>
      (simp only [ccsRecordBytes, List.length_append, List.length_cons, List.length_nil];
       rw [BitVec.toNat_add, BitVec.toNat_ofNat,
         Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by have := outCap.isLt; omega)])
  refine ⟨by dsimp only [ccsOpt]
             rw [show stE.sendCcs = decide (ctx.send_ccs ≠ 0#32) by rw [hStE, ← hSend0],
               show stE.ccsSent = decide (ctx.hs.ccs_sent ≠ 0#8) by rw [hStE, ← hCcsM]]
             by_cases ha : ctx.send_ccs ≠ 0#32 <;> by_cases hb : ctx.hs.ccs_sent = 0#8 <;>
               simp [ha, hb],
    hNat, by rw [hNat]; dsimp only [ccsOpt]; split <;>
      (simp only [ccsRecordBytes, List.length_append, List.length_cons, List.length_nil]; omega)⟩
private theorem flt_ecdhe_vtab_tr {ro : RoState} {ctxPtr : BitVec 64} {ctx : SSL_SERVER_CTX}
    {hs1 : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {trBuf : List UInt8}
    {m m2 : Mem 64} (hE : EcdhePreserved hs1 ctx.hs) (hVtab : HsAeadVtablesRo ro m ctx.hs)
    (hTr : SrvTrWf ro ctxPtr ctx.hs bt cid? trBuf) (hDisj2 : m2.inter ro.mem = ∅) :
    HsAeadVtablesRo ro m2 hs1 ∧ SrvTrWf ro ctxPtr hs1 bt cid? trBuf := by
  have h := hsAeadVtablesRo_of_disj hVtab hDisj2
  exact ⟨⟨fun hr => by rw [hE.2.2.2.1] at hr ⊢; exact h.1 hr,
          fun hw => by rw [hE.2.2.2.2.1] at hw ⊢; exact h.2 hw⟩,
         by unfold SrvTrWf; rw [hE.2.2.2.2.2.2.2.2.2]; exact hTr⟩
private theorem flt_ccs_skip_nz {ctx : SSL_SERVER_CTX} {hs1 hsC : SSL_HANDSHAKE}
    {pos0 outCap : BitVec 64} {shRec : List UInt8} (hE : EcdhePreserved hs1 ctx.hs)
    (hCoreC : SrvHsCorePreserved hsC hs1) (hPos0Le : pos0.toNat ≤ outCap.toNat)
    (hCap256 : 256 ≤ outCap.toNat - pos0.toNat) (hShLe : shRec.length ≤ 160)
    (h1 : ctx.send_ccs ≠ 0#32) (hNot : ¬ (ctx.send_ccs ≠ 0#32 ∧ ctx.hs.ccs_sent = 0#8 ∧
      pos0.toNat + shRec.length + 6 ≤ outCap.toNat)) : BitVec.setWidth 32 hsC.ccs_sent ≠ 0#32 := by
  have h2 : hsC.ccs_sent ≠ 0#8 := fun hz => hNot ⟨h1, by
    rwa [hCoreC.2.1.2.2.2.2.1, hE.2.1.2] at hz, by omega⟩
  exact fun hz => h2 (by
    apply BitVec.eq_of_toNat_eq; have hlt := hsC.ccs_sent.isLt; have := congrArg BitVec.toNat hz
    rwa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at this)
private theorem flt_pos3_bv {pos2 outCap : BitVec 64} {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    (hge : ¬ outCap.toNat < pos2.toNat + 38) :
    let eeRec := tls13RecordSeal c keys 0 srvEeMsgBytes ssl3RtHandshake 0
    pos2 + BitVec.ofNat 64 eeRec.length = BitVec.ofNat 64 (pos2.toNat + eeRec.length) := by
  intro eeRec; have hEeLen : eeRec.length = 28 := by rw [tls13RecordSeal_length]; rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by have := outCap.isLt; omega),
    Nat.mod_eq_of_lt (by have := outCap.isLt; omega)]
private theorem flt_cap128 {a n : Nat} (h : a + n + 256 < 2 ^ 64) : a + 128 < 2 ^ 64 := by omega
private theorem flt_tr_bnds {a b s certL maxH : Nat} (hBnd : a + certL + 512 < maxH)
    (h1 : b = a + (s - 5)) (hS : s ≤ 160) :
    b + 6 + (13 + certL) < maxH ∧ (∀ c, c = b + 6 + (13 + certL) → c + 72 < maxH) ∧
    (∀ c d, c = b + 6 + (13 + certL) → d = c + 72 → d + 52 < maxH) :=
  ⟨by omega, fun _ _ => by omega, fun _ _ _ _ => by omega⟩
private abbrev fltEmitStep (ctxPtr outWire outLenPtr outCap : BitVec 64) (fn : Sym)
    (kOk : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.call (as := [i64, i64, i64, i64]) (bs := [i32]) fn
    (Arg.var ctxPtr, Arg.var outWire, Arg.var outLenPtr, Arg.var outCap, ()) fun p =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var p.fst, Arg.imm 1, ()) } fun p1 =>
      Expr.jnz (Arg.var p1.fst)
        (Expr.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.var p.fst, ()) } fun p2 =>
          fltFailCall ctxPtr (Arg.var p2.fst)) kOk
private abbrev fltPostCcsExpr (ctxPtr outWire outLenPtr outCap : BitVec 64) : Expr Val Cont [i32] :=
  Expr.call (as := [i64]) (bs := [i32]) "srv_install_hs_keys" (Arg.var ctxPtr, ()) fun p =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var p.fst, Arg.imm 0, ()) } fun p1 => Expr.jnz (Arg.var p1.fst)
      (fltEmitStep ctxPtr outWire outLenPtr outCap "srv_emit_ee_cert"
        (fltEmitStep ctxPtr outWire outLenPtr outCap "srv_emit_cv"
          (fltEmitStep ctxPtr outWire outLenPtr outCap "srv_emit_fin"
            (Expr.call (as := [i64]) (bs := [i32]) "srv_install_app_write" (Arg.var ctxPtr, ())
              fun p => Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                   args := (Arg.var p.fst, Arg.imm 0, ()) } fun p1 =>
                Expr.jnz (Arg.var p1.fst) (Expr.store (t := i32) (Arg.imm 7) (Arg.var ctxPtr)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var ctxPtr, Arg.imm 4, ()) } fun p2 =>
                    Expr.store (t := i32) (Arg.imm 3) (Arg.var p2.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var ctxPtr, Arg.imm 2848, ()) } fun p3 =>
                        Expr.store (t := i32) (Arg.imm 4) (Arg.var p3.fst)
                          (Expr.ret (Arg.imm 1, ())))))
                  (fltFailCall ctxPtr (Arg.imm 80))))))
      (fltFailCall ctxPtr (Arg.imm 80))

set_option maxHeartbeats 500000 in
private theorem flt_post_ccs_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "flt_fail" (fltFailSpec ro))
    (hInstallHs : Γ.Has "srv_install_hs_keys" (srvInstallHsKeysSpec ro))
    (hEmitEeCert : Γ.Has "srv_emit_ee_cert" (srvEmitEeCertSpec ro))
    (hEmitCv : Γ.Has "srv_emit_cv" (srvEmitCvSpec ro))
    (hEmitFin : Γ.Has "srv_emit_fin" (srvEmitFinSpec ro))
    (hInstallApp : Γ.Has "srv_install_app_write" (srvInstallAppWriteSpec ro))
    {ctxPtr outWire outLenPtr outCap pos0 : BitVec 64} {ctx : SSL_SERVER_CTX}
    {hs1 hsCcs : SSL_HANDSHAKE} {st stE : SrvPureState} {c : Tls13Cipher} {btA : BufferedTranscript}
    {chMsg certDer hsBufBs trBuf trBufA shRec ccsOpt : List UInt8}
    {R : Mem 64 → Prop} {mR m7 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hCtxV : CtxPtrValid ctxPtr) (hOutNN : outWire ≠ 0#64) (hOutLenNN : outLenPtr ≠ 0#64)
    (hDead0 : st.dead = false) (hFin0 : st.finishedVerified = false)
    (hMatch0 : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hHlenM : ctx.hs.hash_len.toNat = st.hashLen) (hWlM : srvWlim ctx.hs = st.wlim)
    (hMeth : SrvProtocolMethodRo ro ctx.hs.method) (hEvpAead : EvpAeadRo ro)
    (hDerL : certDer.length = ctx.cred.cert_der_len.toNat)
    (hOutNoOv : outWire.toNat + outCap.toNat < 2 ^ 64)
    (hCapNoOv : outCap.toNat + certDer.length + 256 < 2 ^ 64)
    (hWbNN : ctx.hs.work_buf ≠ 0#64) (hWlim274 : 274 ≤ srvWlim ctx.hs)
    (hWbNoOv : ctx.hs.work_buf.toNat + 274 < 2 ^ 64) (hE : EcdhePreserved hs1 ctx.hs)
    (hPriv1 : c0ArrToByteList hs1.ecdhe_private = stE.ecdhePrivate)
    (hPubX1 : c0ArrToByteList hs1.ecdhe_public = stE.ecdhePublicX)
    (hPubP1 : c0ArrToByteList hs1.ecdhe_public_p256 = stE.ecdhePublicP)
    (hSh1 : c0ArrToByteList hs1.ecdhe_shared = stE.ecdheShared) (hShLe' : shRec.length ≤ 160)
    (hBndA : btA.hashedMsgs.length + chMsg.length + certDer.length + 512 < maxHashMsgBytes c.hash)
    (hErrC : (fltBtSh btA chMsg shRec).err = false)
    (hMdC : (fltBtSh btA chMsg shRec).md? = some c.hash)
    (hLenBC : (fltBtSh btA chMsg shRec).hashedMsgs.length =
      btA.hashedMsgs.length + chMsg.length + (shRec.length - 5))
    (hPos2Le : (pos0 + BitVec.ofNat 64 (shRec ++ ccsOpt).length).toNat ≤ outCap.toNat)
    (hPos2Nat : (pos0 + BitVec.ofNat 64 (shRec ++ ccsOpt).length).toNat =
      pos0.toNat + (shRec ++ ccsOpt).length)
    (hCcsFromHs1 : FltCcsFromHs1 hsCcs hs1 (stE.ccsSent || !ccsOpt.isEmpty))
    (hTrCcs : SrvTrWf ro ctxPtr hsCcs (fltBtSh btA chMsg shRec) (some c) trBufA)
    (hVtab7 : HsAeadVtablesRo ro m7 hsCcs) (hDisj7 : m7.inter ro.mem = ∅)
    (hPbt0 : FltPostBt0Hyps st stE ctx shRec ccsOpt pos0.toNat outCap.toNat
      (pos0 + BitVec.ofNat 64 (shRec ++ ccsOpt).length).toNat c btA)
    (hCertSrc : (∃ R', (Eq (certDer.At ctx.cred.cert_der) ⋆ R') mR) ∨
      (∃ R_ro, (Eq (certDer.At ctx.cred.cert_der) ⋆ R_ro) ro.mem)) (hR : R mR)
    (hm7 : FltOutMem ctxPtr outWire outLenPtr outCap pos0
      (pos0 + BitVec.ofNat 64 (shRec ++ ccsOpt).length) ctx
      ((ctx.set_in_len 0#64).set_hs hsCcs) hsBufBs trBufA (shRec ++ ccsOpt) mR m7)
    (hSpec : match srvFlightPure st certDer (c0ArrToByteList ctx.cred.priv_seed) chMsg
          pos0.toNat outCap.toNat with
      | .ok _ flightBs st' =>
        FltOkQ ro ctxPtr outWire outLenPtr outCap pos0 ctx hsBufBs flightBs R Q st'
      | .err al posErr stF =>
        FltFailQ ro ctxPtr outWire outLenPtr outCap ctx hsBufBs R Q al posErr stF) :
    wpRoInd ro Γ Ψ Q X (fltPostCcsExpr ctxPtr outWire outLenPtr outCap) m7 := by
  have hHsV := ctxPtrValid_hsPtrValid hCtxV
  have hStE := hPbt0.2.2.1; have hCiph0 := hPbt0.2.2.2.2.2.2.2.1
  let pos2 := pos0 + BitVec.ofNat 64 (shRec ++ ccsOpt).length; let stCcs := fltStCcs stE ccsOpt
  have hBase : FltCcsBase ro ctxPtr ctx hs1 hsCcs hsBufBs trBuf st stE stCcs :=
    ⟨hMatch0, hStE, rfl, hE, hCcsFromHs1⟩
  obtain ⟨hBC, hB3f, hB4f⟩ := flt_tr_bnds hBndA hLenBC hShLe'
  sym =>
    ftactic =>
      refine wpRoInd_call_flt _ (hInstallHs _ m7 _ X <| by
        dsimp only [vals, Arg.val]; exact flt_install_hs_pre hHsV hE hCcsFromHs1 hVtab7 hMeth
          hEvpAead hCiph0 hTrCcs hErrC hMdC hDisj7 hm7) ?_
      rintro ⟨rK, ⟨⟩⟩ m8 ⟨hsK, hBufK, hMetaK, hHsBufK, hCiphK, hHlenK, hKlenK, hDeadK, hExK,
        hEpK, hTrK_wf, hDisj8, hVtab8, hm8Ctx, hKPost⟩
      by_cases hHlenNe : ctx.hs.hash_len.toNat ≠ c.hash.digestLen
      · rw [ite_eq_left hHlenNe] at hKPost; dsimp only at hKPost; subst hKPost
        have hNeE : ¬ (stE.hashLen = c.hash.digestLen) := by rw [hStE, ← hHlenM]; exact hHlenNe
        rw [srvFlightPure_post_bt0_base hPbt0, ite_eq_left hNeE] at hSpec; dsimp only at hSpec
        sym => fsteps_nogrp; tactic =>
          exact flt_fail_discharge (ctx := ctx) hFail hCtxV hBufK hHsBufK rfl hVtab8 hTrK_wf.2.1
            hDisj8 (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) hR
            (flt_fail_match_km (ctxCur := (ctx.set_in_len 0#64).set_hs hsK) 80#32 hBase hMetaK
              hBufK hHsBufK rfl hCiphK hHlenK hKlenK hTrK_wf.2.1)
            (by fperm (region_out_merge_prefix rfl hPos2Le hPos2Nat (by fperm hm8Ctx))) hSpec
      rw [ite_eq_right hHlenNe] at hKPost
      have hHlenEqE : ¬ ¬ (stE.hashLen = c.hash.digestLen) := by rw [hStE, ← hHlenM]; exact hHlenNe
      obtain ⟨hRk1, hSecK, hChsK, hShsK, hWrAeadK, hWrSeqK, hRdAeadK, hRdSeqK⟩ := hKPost
      dsimp only at hRk1; subst hRk1; let ksHs := fltKsHs stE c btA chMsg shRec
      let hsWrKeys := deriveTrafficKeys c ksHs.serverHsSecret
      rw [hSh1] at hSecK hChsK hShsK hWrAeadK hRdAeadK; clear hm7
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_call_flt _ (hEmitEeCert _ m8 _ X <| by
        dsimp only [vals, Arg.val]; exact flt_emit_ee_cert_pre ⟨hCtxV, hBufK, hHsBufK, rfl, rfl,
          hVtab8, hPos2Le, rfl, hPos2Nat, hOutLenNN, hOutNN, hOutNoOv, hWbNN, hWlim274, hTrK_wf,
          hErrC, hMdC, hWrAeadK, hDisj8, hm8Ctx⟩ hDerL hCapNoOv hBC hWrSeqK hCertSrc) ?_
      rintro ⟨r1, ⟨⟩⟩ m9 hEePost
      rw [show srvWlim ctx.hs = stE.wlim by rw [hStE, hWlM]] at hEePost
      by_cases hE1 : outCap.toNat < pos2.toNat + 38
      · rw [ite_eq_left hE1] at hEePost
        rw [srvFlightPure_post_bt0_base hPbt0, ite_eq_right hHlenEqE, ite_eq_left hE1] at hSpec
        dsimp only at hSpec; obtain ⟨rfl, hErr⟩ := hEePost
        sym => fsteps_nogrp; tactic =>
          exact flt_emit_fail_discharge hFail hCtxV hBase hMetaK hCiphK hHlenK hKlenK
            (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) hR hErr hSpec
      rw [ite_eq_right hE1] at hEePost
      let eeRec := fltEeRec stE c btA chMsg shRec
      have hPos3Bv := flt_pos3_bv (c := c) (keys := hsWrKeys) hE1
      by_cases hE2 :
          outCap.toNat < pos2.toNat + eeRec.length + (srvCertMsgBytes certDer).length + 64 ∨
          stE.wlim < (srvCertMsgBytes certDer).length
      · rw [ite_eq_left hE2] at hEePost
        rw [srvFlightPure_post_bt0_base hPbt0, ite_eq_right hHlenEqE, ite_eq_right hE1,
          ite_eq_left hE2] at hSpec; dsimp only at hSpec; obtain ⟨rfl, hErr⟩ := hEePost
        sym => fsteps_nogrp; tactic =>
          exact flt_emit_fail_discharge hFail hCtxV hBase hMetaK hCiphK hHlenK hKlenK hPos3Bv hR
            hErr hSpec
      rw [ite_eq_right hE2] at hEePost
      by_cases hE3 : 16384 < (srvCertMsgBytes certDer).length
      · rw [ite_eq_left hE3] at hEePost
        rw [srvFlightPure_post_bt0_base hPbt0, ite_eq_right hHlenEqE, ite_eq_right hE1,
          ite_eq_right hE2, ite_eq_left hE3] at hSpec; dsimp only at hSpec
        obtain ⟨rfl, hErr⟩ := hEePost; sym => fsteps_nogrp; tactic =>
          exact flt_emit_fail_discharge hFail hCtxV hBase hMetaK hCiphK hHlenK hKlenK hPos3Bv hR
            hErr hSpec
      rw [ite_eq_right hE3] at hEePost
      obtain ⟨rfl, hBt3Len, ctx3, trBuf3, hCore3, hSeq3V, hEmit3⟩ := hEePost
      let certRec := fltCertRec stE c btA certDer chMsg shRec
      let prefix4 := (shRec ++ ccsOpt) ++ (eeRec ++ certRec)
      let pos4 := pos0 + BitVec.ofNat 64 prefix4.length
      have hPos4Eq : pos4.toNat = pos2.toNat + eeRec.length + certRec.length := by
        rw [hEmit3.2.2.2.2.2.2.2.2.1, List.length_append, ← Nat.add_assoc, ← hPos2Nat,
          show (eeRec ++ certRec).length = eeRec.length + certRec.length from List.length_append,
          ← Nat.add_assoc]
      clear hm8Ctx
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_call_flt _ (hEmitCv _ m9 _ X <| by
        dsimp only [vals, Arg.val]; exact flt_emit_cv_pre hEmit3 (flt_cap128 hCapNoOv) hWbNoOv
          (hB3f _ hBt3Len) hSeq3V) ?_
      rintro ⟨r2, ⟨⟩⟩ m10 hCvPost
      by_cases hC1 : outCap.toNat < pos4.toNat + 104
      · rw [ite_eq_left hC1] at hCvPost
        rw [srvFlightPure_post_bt0_base hPbt0, ite_eq_right hHlenEqE, ite_eq_right hE1,
          ite_eq_right hE2, ite_eq_right hE3, ← hPos4Eq, ite_eq_left hC1] at hSpec
        dsimp only at hSpec; obtain ⟨rfl, hErr⟩ := hCvPost; sym => fsteps_nogrp; tactic =>
          exact flt_emit_fail_discharge hFail hCtxV hBase
            (srvHsMetaPreserved_trans hCore3.2.1 hMetaK) (hCore3.2.2.2.2.1.trans hCiphK)
            (hCore3.2.2.2.2.2.1.trans hHlenK) (hCore3.2.2.2.2.2.2.1.trans hKlenK)
            (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) hR hErr hSpec
      rw [ite_eq_right hC1] at hCvPost
      obtain ⟨rfl, hBt4Len, ctx4, trBuf4, hCore4, hSeq4V, hEmit4⟩ := hCvPost
      have hCore4K : SrvHsCorePreserved ctx4.hs hsK := srvHsCorePreserved_trans hCore4 hCore3
      let cvRec := fltCvRec stE c btA certDer (c0ArrToByteList ctx.cred.priv_seed) chMsg shRec
      let prefix5 := prefix4 ++ cvRec; let pos5 := pos0 + BitVec.ofNat 64 prefix5.length
      have hPos5Eq : pos5.toNat = pos4.toNat + cvRec.length := by
        rw [hEmit4.2.2.2.2.2.2.2.2.1, List.length_append, ← Nat.add_assoc,
          ← hEmit3.2.2.2.2.2.2.2.2.1]
      clear hEmit3
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_call_flt _ (hEmitFin _ m10 _ X <| by
        dsimp only [vals, Arg.val]; exact flt_emit_fin_pre (shs := ksHs.serverHsSecret) hEmit4
          (flt_cap128 hCapNoOv) (by rw [hCore4K.2.2.2.2.1, hCiphK]; exact hCiph0)
          (hCore4K.2.2.2.2.2.1.trans hHlenK) (by rw [hCore4K.2.2.2.2.2.2.2.2.2.2.1]; exact hShsK)
          (hB4f _ _ hBt3Len hBt4Len) hSeq4V) ?_
      rintro ⟨r3, ⟨⟩⟩ m11 hFinPost
      let finMsg := fltFinMsg stE c btA certDer (c0ArrToByteList ctx.cred.priv_seed) chMsg shRec
      by_cases hF1 : outCap.toNat < pos5.toNat + finMsg.length + 32
      · rw [ite_eq_left hF1] at hFinPost
        rw [srvFlightPure_post_bt0_base hPbt0, ite_eq_right hHlenEqE, ite_eq_right hE1,
          ite_eq_right hE2, ite_eq_right hE3, ← hPos4Eq, ite_eq_right hC1, ← hPos5Eq,
          ite_eq_left hF1] at hSpec; dsimp only at hSpec; obtain ⟨rfl, hErr⟩ := hFinPost
        sym => fsteps_nogrp; tactic =>
          exact flt_emit_fail_discharge hFail hCtxV hBase
            (srvHsMetaPreserved_trans hCore4K.2.1 hMetaK) (hCore4K.2.2.2.2.1.trans hCiphK)
            (hCore4K.2.2.2.2.2.1.trans hHlenK) (hCore4K.2.2.2.2.2.2.1.trans hKlenK)
            (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) hR hErr hSpec
      rw [ite_eq_right hF1] at hFinPost
      obtain ⟨rfl, ctx5, trBuf5, hCore5, _, _, hBuf5, hHsBuf5, hIn5, hSend5, hVtab11, _, _, _,
        _, _, _, _, _, hTr5, hErr5, hMd5, _, hDisj11, hm11Cat⟩ := hFinPost
      have hCore5K : SrvHsCorePreserved ctx5.hs hsK := srvHsCorePreserved_trans hCore5 hCore4K
      clear hEmit4
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_call_flt _ (hInstallApp _ m11 _ X <| by
        dsimp only [vals, Arg.val]; exact flt_install_app_pre (ksHs := ksHs) hHsV hBuf5 hHsBuf5
          hVtab11 hMeth hEvpAead (by rw [hCore5K.2.2.2.2.1, hCiphK]; exact hCiph0)
          (hCore5K.2.2.2.2.2.1.trans hHlenK) (hCore5K.2.2.2.2.2.2.1.trans hKlenK) rfl
          (by rw [hCore5K.2.2.2.2.2.2.2.2.1]; exact hSecK) hTr5 hErr5 hMd5 hDisj11 hm11Cat) ?_
      rintro ⟨_, ⟨⟩⟩ m12 ⟨rfl, hs6, hBuf6, hMeta6, hHsBuf6, hTr6_wf, hDisj12, hRd6, hCiph6,
        hHlen6, hKlen6, hDead6, hEx6, hEp6, hChs6, hShs6, hSec6, hCap6, hSap6, hWrAead6,
        hWrSeq6, hm12Ctx⟩
      have hm12Sp := ctx_split_final_fields (by fperm hm12Ctx); clear hm11Cat hm12Ctx
    fsteps_nogrp
    tactic =>
      rename_i mF hmF hDisjF
      rw [srvFlightPure_post_bt0_base hPbt0, ite_eq_right hHlenEqE, ite_eq_right hE1,
        ite_eq_right hE2, ite_eq_right hE3, ← hPos4Eq, ite_eq_right hC1, ← hPos5Eq,
        ite_eq_right hF1] at hSpec; dsimp only at hSpec
      have hmFR := ctx_repack_final_fields (by fperm hmF); dsimp only at hmFR
      have hFltEq : prefix5 ++ tls13RecordSeal c hsWrKeys 3 finMsg ssl3RtHandshake 0 =
          shRec ++ ccsOpt ++ eeRec ++ certRec ++ cvRec ++
            tls13RecordSeal c hsWrKeys 3 finMsg ssl3RtHandshake 0 := by
        dsimp only [prefix5, prefix4]; simp only [List.append_assoc]
      exact flight_final_discharge (ksHs := ksHs) hBase hDead0 hFin0 hPriv1 hPubX1 hPubP1 hSh1
        (srvHsMetaPreserved_trans hMeta6 (srvHsMetaPreserved_trans hCore5K.2.1 hMetaK)) hBuf6
        hHsBuf6 hIn5 hSend5 hDisjF (hCiph6.trans (hCore5K.2.2.2.2.1.trans hCiphK))
        (hHlen6.trans (hCore5K.2.2.2.2.2.1.trans hHlenK))
        (by rw [← hHlenM]; exact Classical.not_not.mp hHlenNe)
        (hKlen6.trans (hCore5K.2.2.2.2.2.2.1.trans hKlenK))
        (hDead6.trans (hCore5K.2.2.2.2.2.2.2.1.trans hDeadK))
        (hEx6.trans (hCore5K.2.2.2.2.2.2.2.2.2.2.2.1.trans hExK))
        (hEp6.trans (hCore5K.2.2.2.2.2.2.2.2.2.2.2.2.trans hEpK))
        (by rw [hChs6, hCore5K.2.2.2.2.2.2.2.2.2.1]; exact hChsK)
        (by rw [hShs6, hCore5K.2.2.2.2.2.2.2.2.2.2.1]; exact hShsK) hSec6 hCap6 hSap6
        (by rw [hRd6, hCore5K.2.2.2.1]; exact hRdAeadK)
        (by rw [hRd6, hCore5K.2.2.2.1]; exact hRdSeqK) hWrAead6 hWrSeq6 hTr6_wf hFltEq
        (congrArg (fun bs => pos0 + BitVec.ofNat 64 bs.length) hFltEq) hR (by fperm hmFR) hSpec

/-! ## 5. Main Flat WP Proof for `bssl_srv_send_flight` (`<= 450` LOC) -/

set_option maxHeartbeats 750000 in
public theorem bssl_srv_send_flight_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "flt_fail" (fltFailSpec ro))
    (hEcdhe : Γ.Has "srv_compute_ecdhe" srvComputeEcdheSpec)
    (hEmitSh : Γ.Has "bssl_emit_tls13_sh_rec" (bsslEmitTls13ShRecSpec ro))
    (hTrInit : Γ.Has "bssl_transcript_init_hash" (bsslTranscriptInitHashSpec ro))
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (hInstallHs : Γ.Has "srv_install_hs_keys" (srvInstallHsKeysSpec ro))
    (hEmitEeCert : Γ.Has "srv_emit_ee_cert" (srvEmitEeCertSpec ro))
    (hEmitCv : Γ.Has "srv_emit_cv" (srvEmitCvSpec ro))
    (hEmitFin : Γ.Has "srv_emit_fin" (srvEmitFinSpec ro))
    (hInstallApp : Γ.Has "srv_install_app_write" (srvInstallAppWriteSpec ro)) :
    ∀ xs m Q X, bsslSrvSendFlightSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_srv_send_flight_body xs m Q X := by
  rintro ⟨ctxPtr, chPtr, chLen, outWire, outLenPtr, outCap, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslSrvSendFlightSpec] at hPre; dsimp only [Func.wpRoInd, bssl_srv_send_flight_body]
  by_cases hNull : ctxPtr = 0#64 ∨ outWire = 0#64 ∨ outLenPtr = 0#64
  · rw [ite_eq_left hNull] at hPre
    by_cases hc0 : ctxPtr = 0#64
    · subst hc0; sym => fsteps
    · by_cases hw0 : outWire = 0#64
      · subst hw0; sym => fsteps
      · have hl0 : outLenPtr = 0#64 := hNull.elim (absurd · hc0) (·.elim (absurd · hw0) id)
        subst hl0; sym => fsteps
  rw [ite_eq_right hNull] at hPre
  obtain ⟨hCtxNN, hOutNN, hOutLenNN⟩ : ctxPtr ≠ 0#64 ∧ outWire ≠ 0#64 ∧ outLenPtr ≠ 0#64 :=
    ⟨fun h => hNull (Or.inl h), fun h => hNull (Or.inr (Or.inl h)),
      fun h => hNull (Or.inr (Or.inr h))⟩
  obtain ⟨ctx, st, chMsg, certDer, hsBufBs, trBuf, pos0, R,
    hCtxV, hVtab, hDead0, hFin0, hMatch0, hMeth, hEvpMd, hEvpAead, hChL, hDerL, hSidLe0,
    hOutNoOv, hCapNoOv, hWork2k, _, hCiphPre, hNonZeroSt, hm, hChRead0, hCertRead0,
    hDisj, hSpec⟩ := hPre
  have hHsV := ctxPtrValid_hsPtrValid hCtxV
  have ⟨hSrvSt0, hSendCcs0, _, _, _, _, _, _, _, hCcsM, hCiphM, hGrpM, hHlenM, _, hSidLM,
    hSidM, hRandM, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hWcM, hWlM, _, _, _, _, hTrM,
    _⟩ := hMatch0
  have hTr := hTrM hDead0; have hSidLe : ctx.hs.legacy_session_id_len.toNat ≤ 32 := by rwa [hSidLM]
  obtain ⟨mA, mR, huR, hdR, hmA', hR⟩ := sep_iff.mp (by fperm hm :
    ((Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      region outWire outCap.toNat ⋆ cell64 outLenPtr pos0) ⋆ R) m)
  have hm0 : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      region outWire outCap.toNat ⋆ cell64 outLenPtr pos0 ⋆ Eq mR) m := by
    fperm (sep_iff.mpr ⟨mA, mR, huR, hdR, hmA', rfl⟩)
  have hCertSrc : (∃ R', (Eq (certDer.At ctx.cred.cert_der) ⋆ R') mR) ∨
      (∃ R_ro, (Eq (certDer.At ctx.cred.cert_der) ⋆ R_ro) ro.mem) :=
    hCertRead0.elim (fun h1 => Or.inl (h1 mR hR)) (fun ⟨_, h2⟩ => Or.inr h2)
  have hChSrc : (ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64 ∧ chPtr = ctx.hs.hs_buf ∧
      chMsg = hsBufBs.take chLen.toNat ∧ chLen.toNat ≤ hsBufBs.length ∧
      hsBufBs.length < 2 ^ 64) ∨ (∃ R', (Eq (chMsg.At chPtr) ⋆ R') mR) :=
    hChRead0.elim Or.inl (fun h => Or.inr (h mR hR))
  have hPos0Bv : pos0 = BitVec.ofNat 64 pos0.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear hm hmA'; let ctxIn0 := ctx.set_in_len 0#64
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1 hDisj1
      refine wpRoInd_call_flt _ (hEcdhe _ m1 _ X
        (by dsimp only [vals, Arg.val]; exact flt_ecdhe_pre hDisj1 (by fperm hm1))) ?_
      rintro ⟨erc, ⟨⟩⟩ m2 hEcdhePost
      rcases srvComputeEcdhe_refine hMatch0 with
        ⟨al1, hs1, stE, hEcP, hEcS, hAlNeg, hE, hFailEq⟩ |
        ⟨hs1, stE, hEcP, hEcS, hE, hPriv1, hPubX1, hPubP1, hSh1, hStE⟩
      · rw [hEcP] at hEcdhePost; unfold srvFlightPure at hSpec; rw [hEcS] at hSpec
        dsimp only at hSpec
        obtain ⟨hErcEq, hDisj2, hm2⟩ := hEcdhePost; dsimp only at hErcEq; subst hErcEq
        obtain ⟨hVtab2, hTr1⟩ := flt_ecdhe_vtab_tr hE hVtab hTr hDisj2
        sym => fsteps_nogrp; tactic =>
          have hNeg : -(-al1) = al1 := bv32_neg_neg al1
          exact flt_fail_discharge (ctx := ctx) (ctxCur := ctxIn0.set_hs hs1)
            (alertArg := Arg.var (-(-al1))) hFail hCtxV ⟨hE.1, rfl⟩ hE.2.2.1 rfl hVtab2 hTr1.2.1
            hDisj2 hPos0Bv hR
            (by change SrvCtxMatchesPure _ _ (srvCtxFailClosed _ (-(-al1))) _ _ _
                rw [hNeg]; exact flt_fail_match_ecdhe al1 hMatch0 hE hTr1.2.1 hFailEq)
            hm2 (by dsimp only [Arg.val]; rw [hNeg]; exact hSpec)
      rw [hEcP] at hEcdhePost
      obtain ⟨hErcEq, hDisj2, hm2⟩ := hEcdhePost; dsimp only at hErcEq; subst hErcEq
      let ctx1 := ctxIn0.set_hs hs1
      change (Eq (ctx1.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        region outWire outCap.toNat ⋆ cell64 outLenPtr pos0 ⋆ Eq mR) m2 at hm2
      have hBuf1 : SrvCtxBufPreserved ctx1 ctx := ⟨hE.1, rfl⟩
      have hHsBuf1 := hE.2.2.1; have hTrEq1 := hE.2.2.2.2.2.2.2.2.2
      obtain ⟨hVtab2, hTr1⟩ := flt_ecdhe_vtab_tr hE hVtab hTr hDisj2
      have hStEFail : ∀ al, srvFailPure stE al = srvFailPure st al := fun al => by rw [hStE]; rfl
      have hWcE : stE.workCap = ctx.hs.work_cap.toNat := by rw [hStE, ← hWcM]
      clear hm0 hm1
      by_cases hBad : pos0.toNat > outCap.toNat ∨ outCap.toNat - pos0.toNat < 256 ∨
          stE.workCap < 2048
      · unfold srvFlightPure at hSpec; rw [hEcS] at hSpec; dsimp only at hSpec
        rw [ite_eq_left hBad] at hSpec; dsimp only at hSpec
        have hFailM2 := flt_fail_discharge (ctx := ctx) (Ψ := Ψ) (X := X)
          (alertArg := Arg.imm (t := i32) 80) hFail hCtxV hBuf1 hHsBuf1 rfl hVtab2 hTr1.2.1
          hDisj2 hPos0Bv hR (flt_fail_match_ecdhe 80#32 hMatch0 hE hTr1.2.1 (hStEFail 80#32))
          hm2 hSpec
        by_cases h1 : pos0.toNat > outCap.toNat; · (sym => fsteps_nogrp; tactic => exact hFailM2)
        · by_cases h2 : outCap.toNat - pos0.toNat < 256
          · have hSub : (outCap - pos0).toNat < 256 := by rw [BitVec.toNat_sub]; omega
            sym => fsteps_nogrp; tactic => exact hFailM2
          · have hSub : ¬ (outCap - pos0).toNat < 256 := by rw [BitVec.toNat_sub]; omega
            have hWcLt : ctx1.hs.work_cap.toNat < 2048 := by
              change hs1.work_cap.toNat < 2048; rw [hE.1.2.2.2.2.1]; omega
            sym => fsteps_nogrp; tactic => exact hFailM2
      have ⟨hPos0Le, hCap256⟩ : pos0.toNat ≤ outCap.toNat ∧ 256 ≤ outCap.toNat - pos0.toNat := by
        omega
      have hWcGe : 2048 ≤ ctx1.hs.work_cap.toNat := by
        change 2048 ≤ hs1.work_cap.toNat; rw [hE.1.2.2.2.2.1]; omega
      have ⟨hWbNN, hWlim274, hWbNoOv⟩ := hWork2k (by rw [← hWcM, ← hWcE]; omega)
      rw [← hWlM] at hWlim274
      have hSub256 : ¬ (outCap - pos0).toNat < 256 := by rw [BitVec.toNat_sub]; omega
      have hm2Sp : (Eq (ctx1.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
          TrBufMem ctx.hs.transcript trBuf ⋆ region outWire pos0.toNat ⋆
          region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
          cell64 outLenPtr pos0 ⋆ Eq mR) m2 := by
        rw [show outCap.toNat = pos0.toNat + (outCap.toNat - pos0.toNat) by omega,
          region_split (by have := outCap.isLt; omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
          at hm2; fperm hm2
      clear hm2
    fsteps_nogrp
    ftactic =>
      let sid := (c0ArrToByteList ctx.hs.legacy_session_id).take ctx.hs.legacy_session_id_len.toNat
      let shRec := emitShRecBytes ctx.hs.selected_group ctx.hs.cipher_id false sid
        (c0ArrToByteList ctx.hs.server_random)
        (c0ArrToByteList hs1.ecdhe_public) (c0ArrToByteList hs1.ecdhe_public_p256)
      let pos1 := pos0 + BitVec.ofNat 64 shRec.length
      obtain ⟨hShRef, hShGe, hShLe, hPos1Nat, hPos1Bv, hPos1Le, hShLenBv⟩ :=
        flt_sh_pos1_props hStE hGrpM hCiphM hSidLM hSidM hRandM hPubX1 hPubP1 hSidLe hPos0Le hCap256
      have hShLe' : shRec.length ≤ 160 := hShLe
      refine wpRoInd_call_flt _ (hEmitSh _ m2 _ X (by
        dsimp only [vals, Arg.val]
        exact flt_emit_sh_pre hHsV hOutNN hOutLenNN hSidLe hPos0Le hCap256 hE hDisj2 hm2Sp)) ?_
      rintro ⟨_, ⟨⟩⟩ m3 ⟨hDisj3, hm3Ctx⟩; dsimp only [FltOutMem] at hm3Ctx
      have hVtab3 : HsAeadVtablesRo ro m3 ctx1.hs := hsAeadVtablesRo_of_disj hVtab2 hDisj3
      clear hm2Sp
    fstep; fstep; fstep
    ftactic =>
      let InvInit := FltInvInit ro ctxPtr outWire outLenPtr outCap pos0 pos1 ctx hs1 st.bt
        st.btCid? chMsg certDer hsBufBs trBuf shRec mR
      refine wpRoInd_join_flt (ts := []) InvInit ?_ ?_
      · intro J hJ
        by_cases hSt0 : ctx.srv_state = 0#32
        · have hSt1 : ctx1.srv_state = 0#32 := hSt0
          sym => fsteps_nogrp; ftactic =>
            refine wpRoInd_call_flt _ (hTrInit _ m3 _ X (by
              dsimp only [vals, Arg.val]
              exact flt_tr_init_pre hHsV hSt0 hE hTr1 hEvpMd
                (fun c hc => hCiphPre c (by rwa [← hCiphM])) hDisj3 hVtab3 hm3Ctx)) ?_
            rintro ⟨_, ⟨⟩⟩ mA (⟨rfl, hFailTr, rfl⟩ | ⟨rfl, hInv⟩)
            · sym => fsteps_nogrp; tactic =>
                rw [srvFlightPure_bt0_none hEcS hBad hStE hCiphM hShRef hFailTr] at hSpec
                dsimp only at hSpec
                exact flt_fail_discharge (ctx := ctx) hFail hCtxV hBuf1 hHsBuf1 rfl hVtab3
                  hTr1.2.1 hDisj3 hPos1Bv hR
                  (flt_fail_match_ecdhe 80#32 hMatch0 hE hTr1.2.1 (hStEFail 80#32))
                  (by fperm (region_out_merge_prefix rfl hPos1Le hPos1Nat (by fperm hm3Ctx))) hSpec
            · sym => fsteps_nogrp; tactic => exact hInv
        · have hSt1 : ctx1.srv_state ≠ 0#32 := hSt0
          have hInvSelf : InvInit () m3 := by
            by_cases herr : st.bt.err = true
            · exact Or.inl ⟨herr, hTr1, hDisj3, hVtab3, hm3Ctx⟩
            · have hErrF := Bool.eq_false_iff.mpr herr
              obtain ⟨c, hCiphC, hCidC, hMdC⟩ := hNonZeroSt (by rwa [← hSrvSt0]) hErrF
              exact Or.inr ⟨c, hs1, st.bt, trBuf, hErrF, by rw [hCiphM]; exact hCiphC,
                by rw [ite_eq_right hSt0], hErrF, hMdC, srvHsCorePreserved_refl hs1, rfl,
                hCidC ▸ hTr1, by have := (hCiphPre c hCiphC).2; omega, hDisj3, hVtab3, hm3Ctx⟩
          sym => fsteps_nogrp
      rintro ⟨⟩ m4 (⟨hBtErr, hTrErr, hDisj4, hVtab4, hm4⟩ |
        ⟨c, hsA, btA, trBufA, hBtErrF, hCiph0, hBtAEq, hErrA, hMdA, hCoreA, _, hTrA, hBndA,
          hDisj4, hVtab4, hm4⟩)
      · sym => fsteps_nogrp; ftactic =>
          refine wpRoInd_call_flt _ (hTrUpd _ m4 _ X (by
            dsimp only [vals, Arg.val]
            exact flt_tr_upd_err_pre
              (F := Eq ((ctxIn0.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
                SrvWorkMem ctx.hs hsBufBs ⋆ region outWire pos0.toNat ⋆
                Eq (shRec.At (outWire + pos0)) ⋆
                region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆
                cell64 outLenPtr pos1 ⋆ Eq mR) hTrErr hBtErr (by
              rw [TrBufMem, hTrEq1, ← TrBufMem]; rw [← flt_ctx_repack_hs] at hm4; fperm hm4))) ?_
          rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          sym => fsteps; tactic =>
            rw [srvFlightPure_bt0_none hEcS hBad hStE hCiphM hShRef (Or.inl hBtErr)] at hSpec
            dsimp only at hSpec
            exact flt_fail_discharge (ctx := ctx) hFail hCtxV hBuf1 hHsBuf1 rfl hVtab4 hTrErr.2.1
              hDisj4 hPos1Bv hR (flt_fail_match_ecdhe 80#32 hMatch0 hE hTrErr.2.1 (hStEFail 80#32))
              (by fperm (region_out_merge_prefix rfl hPos1Le hPos1Nat (by fperm hm4))) hSpec
      have ⟨hBufA_, hHsBufA_⟩ :=
        srvCtxBufPreserved_of_core (c' := ctxIn0.set_hs hsA) (c := ctx1) hCoreA rfl
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_call_flt _ (hTrUpd _ m4 _ X (by
        dsimp only [vals, Arg.val]
        exact flt_tr_upd_stream_pre (srvCtxBufPreserved_trans hBufA_ hBuf1)
          (hHsBufA_.trans hHsBuf1) hVtab4 hTrA hErrA hMdA hChL (by omega) hDisj4 hm4
          (fun mr hmr => chMsg_trFrameBytesReadable (ro := ro) (m := m4)
            (P := Eq ((ctxIn0.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
              region outWire pos0.toNat ⋆ Eq (shRec.At (outWire + pos0)) ⋆
              region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆ cell64 outLenPtr pos1)
            hChSrc mr (by fperm hmr)))) ?_
      rintro ⟨_, ⟨⟩⟩ m5 ⟨rfl, trB, hErrB, hMdB, hLenB, hCoreB_, hBufB, hHsBufB, hTrB, hVtab5,
        hDisj5, hm5⟩
      let hsB := hsA.set_transcript trB; have hCoreB := srvHsCorePreserved_trans hCoreB_ hCoreA
    fsteps_nogrp
    ftactic =>
      have hShDropL : (shRec.drop 5).length = (BitVec.ofNat 64 (shRec.length - 5)).toNat := by
        rw [List.length_drop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine wpRoInd_call_flt _ (hTrUpd _ m5 _ X (by
        dsimp only [vals, Arg.val]; rw [hShLenBv]
        exact flt_tr_upd_stream_pre hBufB hHsBufB hVtab5 hTrB hErrB hMdB hShDropL
          (by rw [hLenB, List.length_drop]; omega) hDisj5 hm5
          (fun mr hmr => shBody_trFrameBytesReadable (ro := ro) (outWire := outWire) (pos0 := pos0)
            (shRec := shRec) (F := SrvWorkMem ctx.hs hsBufBs ⋆
              Eq ((ctxIn0.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆ region outWire pos0.toNat ⋆
              region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆ cell64 outLenPtr pos1 ⋆ Eq mR)
            (m := m5) hShGe (by omega) mr (by fperm hmr)))) ?_
      rintro ⟨_, ⟨⟩⟩ m6 ⟨rfl, trC, hErrC, hMdC, hLenC, hCoreC_, hBufC, hHsBufC, hTrC, hVtab6,
        hDisj6, hm6Ctx⟩
      dsimp only [FltOutMem] at hm6Ctx
      let hsC := hsB.set_transcript trC; let ctxC := ctxIn0.set_hs hsC
      have hCoreC := srvHsCorePreserved_trans hCoreC_ hCoreB
      let ccsCond := ctx.send_ccs ≠ 0#32 ∧ ctx.hs.ccs_sent = 0#8 ∧
        pos0.toNat + shRec.length + 6 ≤ outCap.toNat
      let ccsOpt := if ccsCond then ccsRecordBytes else []
      let pos2 := pos0 + BitVec.ofNat 64 (shRec ++ ccsOpt).length
      let hsCcs := if ccsCond then hsC.set_ccs_sent 1#8 else hsC; let ctxCcs := ctxIn0.set_hs hsCcs
      obtain ⟨hCcsOptEq, hPos2Nat, hPos2Le⟩ :=
        flt_pos2_props hStE hSendCcs0 hCcsM hPos0Le hCap256 hShLe
      clear hm4 hm5
    fstep
    ftactic =>
      refine FC.Head.head_wpRoInd_jnz (vc := true) rfl (fun _ => ?_) (fun h => absurd h (by decide))
      let InvCcs : Tup Val [] → Mem 64 → Prop := fun _ m7 => m7.inter ro.mem = ∅ ∧
        FltOutMem ctxPtr outWire outLenPtr outCap pos0 pos2 ctx ctxCcs hsBufBs trBufA
          (shRec ++ ccsOpt) mR m7
      refine wpRoInd_join_flt (ts := []) InvCcs ?_ ?_
      · intro Jc hJc
        by_cases hCcsCond : ccsCond
        · have hCcs0 : ctxC.hs.ccs_sent = 0#8 := by
            change hsC.ccs_sent = 0#8; rw [hCoreC.2.1.2.2.2.2.1, hE.2.1.2]; exact hCcsCond.2.1
          have hP16 : (pos1 + 6#64).toNat ≤ outCap.toNat := by
            rw [BitVec.toNat_add, show (6#64 : BitVec 64).toNat = 6 from rfl, hPos1Nat,
              Nat.mod_eq_of_lt (by have := outCap.isLt; omega)]; exact hCcsCond.2.2
          sym =>
            fstep; fstep; fstep
            ftactic =>
              refine FC.Head.head_wpRoInd_jnz (vc := true) (by simp; exact hCcsCond.1)
                (fun _ => ?_) (fun h => absurd h (by decide))
              obtain ⟨c0, c1, c2, c3, c4, c5, hm6C⟩ := flt_ccs_split_pre
                (by have : pos1.toNat = pos0.toNat + shRec.length := hPos1Nat; omega) hm6Ctx
              rw [hCcs0] at hm6C; clear hm6Ctx
            fsteps
            tactic =>
              rename_i m7 hm7 hDisj7; refine ⟨hDisj7, ?_⟩
              have hCcsV : ccsOpt = ccsRecordBytes := ite_eq_left hCcsCond
              rw [show ctxCcs = ctxC.set_hs (ctxC.hs.set_ccs_sent 1#8) by
                  dsimp only [ctxCcs, ctxC, hsCcs]; rw [ite_eq_left hCcsCond]; rfl,
                show pos2 = pos1 + 6#64 by
                  dsimp only [pos2, pos1]
                  rw [hCcsV, List.length_append, show ccsRecordBytes.length = 6 from rfl,
                    bv64_add_ofNat], hCcsV]
              exact flt_ccs_repack_post rfl hPos1Nat hCcsCond.2.2 (by omega) (by fperm hm7)
        · have hCcsV : ccsOpt = [] := ite_eq_right hCcsCond
          have hInvSkip : InvCcs () m6 := ⟨hDisj6, by
            rw [show ctxCcs = ctxC by dsimp only [ctxCcs, ctxC, hsCcs]; rw [ite_eq_right hCcsCond],
              show pos2 = pos1 by dsimp only [pos2, pos1]; rw [hCcsV, List.append_nil],
              hCcsV, List.append_nil]; exact hm6Ctx⟩
          by_cases h1 : ctx.send_ccs = 0#32
          · have h1' : ctxC.send_ccs = 0#32 := h1; sym => fsteps
          · have h2z := flt_ccs_skip_nz hE hCoreC hPos0Le hCap256 hShLe h1 hCcsCond
            sym =>
              fstep; fstep; fstep
              ftactic =>
                refine FC.Head.head_wpRoInd_jnz (vc := true) (by simp; exact h1)
                  (fun _ => ?_) (fun h => absurd h (by decide))
              fstep; fstep; fstep; fstep
              ftactic =>
                refine FC.Head.head_wpRoInd_jnz (vc := false) (by simp; exact h2z)
                  (fun h => absurd h (by decide)) (fun _ => ?_)
              fsteps
      rintro ⟨⟩ m7 ⟨hDisj7, hm7⟩
      obtain ⟨hCcsFromHs1, hTrCcs, hVtab7⟩ := flt_ccs_post_props (stE := stE) ccsCond
        hE hCoreC hTrC hVtab6 hDisj7 hCcsM (by rw [hStE])
      exact flt_post_ccs_wp ro Γ Ψ hFail hInstallHs hEmitEeCert hEmitCv hEmitFin hInstallApp
        hCtxV hOutNN hOutLenNN hDead0 hFin0 hMatch0 hHlenM hWlM hMeth hEvpAead hDerL hOutNoOv
        hCapNoOv hWbNN hWlim274 hWbNoOv hE hPriv1 hPubX1 hPubP1 hSh1 hShLe hBndA
        hErrC hMdC (by rw [hLenC, hLenB, List.length_drop]) hPos2Le hPos2Nat hCcsFromHs1 hTrCcs
        hVtab7 hDisj7
        ⟨hEcS, hBad, hStE, hSrvSt0, hCiphM, hShRef, hBtErrF, hCiph0, hBtAEq, hMdA,
          (hCiphPre c (by rwa [← hCiphM])).1, hCcsOptEq,
          by rw [hPos2Nat, List.length_append, Nat.add_assoc]⟩
        hCertSrc hR hm7 hSpec

#assert_std3 bssl_srv_send_flight_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
