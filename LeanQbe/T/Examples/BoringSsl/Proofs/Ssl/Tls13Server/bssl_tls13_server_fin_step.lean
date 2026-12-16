/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FsmChHelpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FsmFinHelpers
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
# WP Soundness Proof for `bssl_tls13_server_fin_step`
(`Proofs.Ssl.Tls13Server.bssl_tls13_server_fin_step`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Pure & Refinement Helpers -/

private theorem wp_group1_fs {ro Γ Ψ} {rs ts : List Ty} {Q : Post rs} {X m b e}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (he : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') → wpRoInd ro Γ Ψ Q X (e (J, ())) m)
    (hb : ∀ xs m', Inv xs m' → wpRoInd ro Γ Ψ Q X (b xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) e) m := by
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc; exact he J fun xs m' hi => hc.1 xs m' (hb xs m' hi)

private theorem bv8_zext32_add1_trunc8_fs (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x + 1#32) = x + 1#8 := by
  have hlt := x.isLt; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]

private abbrev FinPost (ro : RoState) (hsPtr outPtr outLenPtr : BitVec 64)
    (hs : SSL_HANDSHAKE) (outCap : Nat) (R : Mem 64 → Prop) (Q : Post [i32]) (res : SrvStepRes) :=
  ∀ (hs' : SSL_HANDSHAKE) (hsBufBs' trBuf' : List UInt8) m',
    m'.inter ro.mem = ∅ → SrvHsInstallPreserved hs' hs → HsAeadVtablesRo ro m' hs' →
    SrvHsMatchesPure ro hsPtr hs' hsBufBs' trBuf' res.st →
    (Eq (hs'.At hsPtr) ⋆ SrvWorkMem hs hsBufBs' ⋆ TrBufMem hs.transcript trBuf' ⋆
      SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m'

private theorem fin_outSliceMem_nil {outPtr outLenPtr outCap F m}
    (hm : ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ F) m) :
    (SrvOutSliceMem outPtr outLenPtr outCap [] ⋆ F) m := by
  unfold SrvOutSliceMem; by_cases ho : outPtr = 0#64
  · simp only [ho, ↓reduceIte, List.length_nil] at hm ⊢; exact hm
  · simp only [ho, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero] at hm ⊢
    rw [show Eq (([] : List UInt8).At outPtr) = emp from bytes_nil_eq_emp outPtr, emp_sep]; exact hm

private theorem fin_split_region_n (p : BitVec 64) {n cap : Nat} (hle : n ≤ cap)
    (hmax : cap ≤ 2 ^ 64) :
    region p cap = (region p n ⋆ region (p + BitVec.ofNat 64 n) (cap - n)) := by
  conv => lhs; rw [show cap = n + (cap - n) by omega]
  exact region_split (n1 := n) (n2 := cap - n) (by omega)

private theorem fin_pt_bounds {hs : SSL_HANDSHAKE} {n inN outCap : Nat} (hle : n ≤ 16384)
    (hlt : n < inN) (hW0 : hs.work_buf = 0#64 → min inN 16384 ≤ outCap)
    (hW1 : hs.work_buf ≠ 0#64 → min inN 16384 ≤ srvWlim hs) :
    (hs.work_buf = 0#64 → n ≤ outCap) ∧ (hs.work_buf ≠ 0#64 → n ≤ srvWlim hs) :=
  ⟨fun hw => Nat.le_trans (by omega) (hW0 hw), fun hw => Nat.le_trans (by omega) (hW1 hw)⟩

private def finTrBufWiped (tr : SSL_TRANSCRIPT) (trBuf : List UInt8) : List UInt8 :=
  if tr.buffer ≠ 0#64 ∧ tr.buffer_len ≠ 0#64 then
    List.replicate tr.buffer_len.toNat 0 ++ trBuf.drop tr.buffer_len.toNat
  else trBuf

private theorem finTrBufWiped_len {tr trBuf} (hWf : TrBufWf tr trBuf) (hnn : tr.buffer ≠ 0#64) :
    (finTrBufWiped tr trBuf).length = trBuf.length := by
  unfold finTrBufWiped; split
  · rcases hWf with h0 | ⟨_, hle, _⟩
    · exact absurd h0 hnn
    · rw [List.length_append, List.length_replicate, List.length_drop]; omega
  · rfl

private theorem fin_trBufWf_failClosed {hs al trBuf trBuf'} (hWf : TrBufWf hs.transcript trBuf)
    (hlen : hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) :
    TrBufWf (hsFailClosed hs al).transcript trBuf' := by
  rcases hWf with h0 | ⟨hcap, _, hlt⟩
  · exact Or.inl h0
  · by_cases h0 : hs.transcript.buffer = 0#64
    · exact Or.inl h0
    · right; have hl := hlen h0
      exact ⟨by change hs.transcript.buffer_cap = _; rw [hl]; exact hcap, Nat.zero_le _, by omega⟩

private theorem fin_matches_failClosed {ro hsPtr hs hsBufBs trBuf trBuf' st} (al : BitVec 32)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st)
    (hWf' : TrBufWf (hsFailClosed hs al).transcript trBuf') :
    SrvHsMatchesPure ro hsPtr (hsFailClosed hs al) hsBufBs trBuf' (srvFailPure st al) := by
  rcases hM with ⟨_, _, _, hInHs, hIsSrv, hHrr, hFinV, hCcs, hCid, hGrp, hHl, hKl, hSidL,
    hSid, hRand, _, _, _, _, _, _, _, _, hEmp, hWarn, hConsec, hPeerAl, _, hUnp, hHbEn, hHb,
    hWcap, hWlim, _, _, _, _, _, _, _⟩
  exact ⟨rfl, rfl, rfl, hInHs, hIsSrv, hHrr, hFinV, hCcs, hCid, hGrp, hHl, hKl, hSidL, hSid, hRand,
    c0ArrToByteList_zero 32, c0ArrToByteList_zero 32, c0ArrToByteList_zero 65,
    c0ArrToByteList_zero 32, c0ArrToByteList_zero 65, c0ArrToByteList_zero 32,
    (fun _ h => by cases h), (fun _ h => by cases h), hEmp, hWarn, hConsec, hPeerAl, rfl, hUnp,
    hHbEn, hHb, hWcap, hWlim, rfl, (fun _ _ _ h => by cases h), rfl, (fun _ _ _ h => by cases h),
    (fun h => by cases h), (fun _ => ⟨hWf', rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩),
    (fun h => by cases h.2)⟩

private theorem fin_matches_set_ccs_sent {ro hsPtr hs hsBufBs trBuf st}
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr (hs.set_ccs_sent 1#8) hsBufBs trBuf { st with ccsSent := true } := by
  rcases hM with ⟨a, b, c, d, e, f, g, _, r⟩; exact ⟨a, b, c, d, e, f, g, rfl, r⟩

private theorem fin_matches_failEmit {ro hsPtr outPtr outLenPtr hs hsBufBs trBuf trBuf' st}
    (al : BitVec 32) (hLenNN : outLenPtr ≠ 0#64)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st)
    (hWf' : TrBufWf (hsAfterSrvFailEmit hs al outPtr outLenPtr).transcript trBuf') :
    SrvHsMatchesPure ro hsPtr (hsAfterSrvFailEmit hs al outPtr outLenPtr) hsBufBs trBuf'
      (srvFailEmitPure st al (decide (outPtr ≠ 0#64))) := by
  have hWrSt := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWrIff : hs.write_aead.ctx.aead ≠ 0#64 ↔ st.wrAead?.isSome = true := by
    cases hwr : st.wrAead? with
    | none => rw [hwr] at hWrSt; dsimp only [Option.map, SrvAeadState] at hWrSt; simp [hWrSt]
    | some _ => rw [hwr] at hWrSt; simp [hWrSt.1.2.2.2.1]
  have hCondIff : (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧
      hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8) ↔
      (decide (outPtr ≠ 0#64) = true ∧ st.wrAead?.isSome = true ∧
       (!st.isServer) = true ∧ (!st.ccsSent) = true ∧ st.inHandshake = true) := by
    rw [hWrIff, ← hM.2.2.2.2.1, ← hM.2.2.2.2.2.2.2.1, ← hM.2.2.2.1]; simp [hLenNN]
  unfold hsAfterSrvFailEmit at hWf' ⊢; unfold srvFailEmitPure
  by_cases hc : outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧
      hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
  · rw [ite_eq_left hc] at hWf'; rw [ite_eq_left hc, ite_eq_left (hCondIff.mp hc)]
    exact fin_matches_failClosed al (fin_matches_set_ccs_sent hM) hWf'
  · rw [ite_eq_right hc] at hWf'; rw [ite_eq_right hc, ite_eq_right fun h => hc (hCondIff.mpr h)]
    exact fin_matches_failClosed al hM hWf'

private theorem fin_matches_set_ccs_counts {ro hsPtr hs hsBufBs trBuf st} (c1 : BitVec 8)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr ((hs.set_empty_record_count c1).set_consec_ccs_count c1)
      hsBufBs trBuf { st with emptyRecCount := c1, consecCcsCount := c1 } := by
  rcases hM with ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, _, y, _, z⟩
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, rfl, y, rfl, z⟩

private theorem fin_matches_set_read_seq {ro hsPtr hs hsBufBs trBuf st c keys seq}
    (hrd : st.rdAead? = some (c, keys, seq))
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr (hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64)))
      hsBufBs trBuf { st with rdAead? := st.rdAead?.map fun (c, k, s) => (c, k, s + 1#64) } := by
  rcases hM with ⟨a, b, c0, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z,
    h27, h28, h29, h30, h31, h32, h33, hRdSt, hRdSeq, h36⟩
  have hSeq := hRdSeq c keys seq hrd
  exact ⟨a, b, c0, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z, h27, h28,
    h29, h30, h31, h32, h33, by rw [hrd] at hRdSt ⊢; exact srvAeadState_set_seq hRdSt,
    fun _ _ _ hs' => by
      rw [hrd] at hs'; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs'
      rw [← hs'.2.2, hSeq]; rfl, h36⟩

private theorem fin_matches_set_warn {ro hsPtr hs hsBufBs trBuf st} (nw : BitVec 8)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr (hs.set_warning_alert_count nw) hsBufBs trBuf
      { st with warnAlertCount := nw } := by
  rcases hM with ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, _, z⟩
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, rfl, z⟩

private theorem fin_matches_set_peer_alert {ro hsPtr hs hsBufBs trBuf st} (pr : BitVec 8)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr (hs.set_peer_alert_received pr) hsBufBs trBuf
      { st with peerAlertReceived := pr } := by
  rcases hM with ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z, _,
    q2⟩
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z, rfl, q2⟩

private theorem fin_matches_clr_counts {ro hsPtr hs hsBufBs trBuf st}
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr
      (((hs.set_empty_record_count 0#8).set_warning_alert_count 0#8).set_consec_ccs_count 0#8)
      hsBufBs trBuf
      { st with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 } := by
  rcases hM with ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, _, _, _, z⟩
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, rfl, rfl, rfl, z⟩

private theorem fin_matches_set_unproc {ro hsPtr hs hsBufBs trBuf st}
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr (hs.set_hs_has_unprocessed 1#8) hsBufBs trBuf
      { st with hsHasUnprocessed := true } := by
  rcases hM with ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z,
    h27, h28, _, h30⟩
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z,
    h27, h28, rfl, h30⟩

private theorem fin_matches_hs_buf_upd {ro hsPtr hs hsBufBs hsBufBs' trBuf buf' st newLen unp unpB}
    (hUnp : decide (unp ≠ 0#8) = unpB)
    (hHb' : st.hsBufEnabled = true →
      hsBufBs'.length = hs.hs_buf_cap.toNat ∧ hs.hs_buf_cap.toNat = st.hsBufCap ∧
      newLen.toNat = buf'.length ∧ buf'.length ≤ st.hsBufCap ∧ hsBufBs'.take buf'.length = buf')
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr ((hs.set_hs_buf_len newLen).set_hs_has_unprocessed unp)
      hsBufBs' trBuf { st with hsBuf := buf', hsHasUnprocessed := unpB } := by
  rcases hM with ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z,
    h27, h28, _, h30, _, h32⟩
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z,
    h27, h28, hUnp, h30, hHb', h32⟩

private theorem fin_matches_hs_buf_zero {ro hsPtr hs hsBufBs hsBufBs' trBuf st}
    (hLen' : st.hsBufEnabled = true → hsBufBs'.length = hs.hs_buf_cap.toNat)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr (hs.set_hs_buf_len 0#64) hsBufBs' trBuf { st with hsBuf := [] } := by
  rcases hM with ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z,
    h27, h28, h29, h30, hHb, h32⟩
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z,
    h27, h28, h29, h30, fun he => ⟨hLen' he, (hHb he).2.1, rfl, Nat.zero_le _, rfl⟩, h32⟩

private theorem hsAfterSrvFailEmit_evd0 (hs : SSL_HANDSHAKE) (al : BitVec 32)
    (outPtr outLenPtr : BitVec 64) :
    hsAfterSrvFailEmit (hs.set_expected_verify_data (c0ArrZero 48)) al outPtr outLenPtr =
      hsAfterSrvFailEmit hs al outPtr outLenPtr := by
  cases hs; unfold hsAfterSrvFailEmit
  have h : ∀ (P : Prop) [Decidable P] (a b c d : SSL_HANDSHAKE),
      hsFailClosed a al = hsFailClosed c al → hsFailClosed b al = hsFailClosed d al →
      hsFailClosed (if P then a else b) al = hsFailClosed (if P then c else d) al := by
    intro P _ a b c d h1 h2; split <;> assumption
  exact h _ _ _ _ _ rfl rfl

private theorem fin_vtab_of_same_ctx {ro m m' hs hs'} (h : HsAeadVtablesRo ro m hs)
    (hr : hs'.read_aead.ctx.aead = hs.read_aead.ctx.aead)
    (hw : hs'.write_aead.ctx.aead = hs.write_aead.ctx.aead) (hD : m'.inter ro.mem = ∅) :
    HsAeadVtablesRo ro m' hs' :=
  ⟨fun hne => ⟨hD, hr ▸ (h.1 (hr ▸ hne)).2⟩, fun hne => ⟨hD, hw ▸ (h.2 (hw ▸ hne)).2⟩⟩

private theorem hsAeadVtablesRo_failClosed_fs {ro m} (hs : SSL_HANDSHAKE) (al : BitVec 32) :
    HsAeadVtablesRo ro m (hsFailClosed hs al) := ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩

private theorem hsAeadVtablesRo_failEmit_fs {ro m} (hs : SSL_HANDSHAKE) (al : BitVec 32)
    (outPtr outLenPtr : BitVec 64) :
    HsAeadVtablesRo ro m (hsAfterSrvFailEmit hs al outPtr outLenPtr) :=
  hsAeadVtablesRo_failClosed_fs _ al

private theorem srvHsInstallPreserved_refl (hs : SSL_HANDSHAKE) : SrvHsInstallPreserved hs hs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem srvHsInstallPreserved_trans {a b c : SSL_HANDSHAKE}
    (h1 : SrvHsInstallPreserved a b) (h2 : SrvHsInstallPreserved b c) :
    SrvHsInstallPreserved a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
   h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2⟩

private theorem fin_trBufWf_failEmit {hs al outPtr outLenPtr trBuf}
    (hTrWf : TrBufWf hs.transcript trBuf) :
    TrBufWf (hsAfterSrvFailEmit hs al outPtr outLenPtr).transcript
      (finTrBufWiped hs.transcript trBuf) := by
  unfold hsAfterSrvFailEmit; split <;> exact fin_trBufWf_failClosed hTrWf (finTrBufWiped_len hTrWf)

private theorem srvHsInstallPreserved_failEmit (hs hs0 : SSL_HANDSHAKE) (al : BitVec 32)
    (outPtr outLenPtr : BitVec 64) (h : SrvHsInstallPreserved hs hs0) :
    SrvHsInstallPreserved (hsAfterSrvFailEmit hs al outPtr outLenPtr) hs0 := by
  unfold hsAfterSrvFailEmit; split <;> exact h

/-! ## 2. Transcript-Preserving Fail/Alert, `srvOpenRecordPure`, & `srvFinVerifyPure` Wrappers -/

private theorem fin_fail_closed_tr {ro hsPtr al hs trBuf F m Q X} (hHsNN : hsPtr ≠ 0#64)
    (hVt : HsAeadVtablesRo ro m hs) (hTrWf : TrBufWf hs.transcript trBuf) (hD : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆ F) m)
    (hQ : ∀ m', m'.inter ro.mem = ∅ →
      (Eq ((hsFailClosed hs al).At hsPtr) ⋆
        TrBufMem hs.transcript (finTrBufWiped hs.transcript trBuf) ⋆ F) m' → Q () m') :
    bsslTls13FailClosedSpec ro (hsPtr, al, ()) m Q X := by
  dsimp only [bsslTls13FailClosedSpec]; rw [ite_eq_right hHsNN]
  have hmW := trBuf_wipe_pre_ff hs trBuf hTrWf (F := Eq (hs.At hsPtr) ⋆ F) (by fperm hm)
  let trRest : Mem 64 → Prop :=
    if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
      Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
        (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat))
    else TrBufMem hs.transcript trBuf
  obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
    (by fperm hmW : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs) ⋆ (trRest ⋆ F)) m)
  refine ⟨hs, Eq m_rem, hVt.1, hVt.2, ?_⟩
  by_cases hb : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  · rw [ite_eq_left hb]
    rw [show HsTrWipePre hs = region hs.transcript.buffer hs.transcript.buffer_len.toNat by
      unfold HsTrWipePre; rw [ite_eq_left hb]] at hmR
    refine ⟨by fperm hmR, fun m' hm' => hQ m' (sep_dom_eq_ro hD hmR (by fperm hm')
      (dom_eq_sep (dom_eq_bytes_bytes (by simp [SSL_HANDSHAKE.toBytes_length]))
        (dom_eq_reg_bytes List.length_replicate))).1 (by
      have hm'1 := sep_eq_rem_elim_ff hFrem (by fperm hm')
      have hPost := trBuf_wipe_post_ff hs trBuf hTrWf (F := Eq ((hsFailClosed hs al).At hsPtr) ⋆ F)
        (by unfold HsTrWipePost; rw [ite_eq_left hb]; dsimp only [trRest] at hm'1; fperm hm'1)
      unfold finTrBufWiped; fperm hPost)⟩
  · rw [ite_eq_right hb]
    rw [show HsTrWipePre hs = emp by unfold HsTrWipePre; rw [ite_eq_right hb], sep_emp] at hmR
    refine ⟨hmR, fun m' hm' => hQ m' (sep_replace_hs_ro_disj hD hmR hm').1 (by
      have hm'1 := sep_eq_rem_elim_ff hFrem hm'
      have hPost := trBuf_wipe_post_ff hs trBuf hTrWf (F := Eq ((hsFailClosed hs al).At hsPtr) ⋆ F)
        (by unfold HsTrWipePost; rw [ite_eq_right hb, emp_sep]
            dsimp only [trRest] at hm'1; fperm hm'1)
      unfold finTrBufWiped; fperm hPost)⟩

private theorem fin_fail_emit_tr {ro hsPtr outPtr outLenPtr al hs trBuf outCap wrAead? F m Q X}
    (hHsV : HsPtrValid hsPtr) (hVt : HsAeadVtablesRo ro m hs) (hTrWf : TrBufWf hs.transcript trBuf)
    (hWrAead : SrvAeadState ro hs.write_aead wrAead?) (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hNullRes : tlsBothNullReserved ro m)
    (hOut6 : outPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.is_server = 0#8 ∧
      hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64)
    (hD : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ F) m)
    (hQ : ∀ m', m'.inter ro.mem = ∅ →
      (Eq ((hsAfterSrvFailEmit hs al outPtr outLenPtr).At hsPtr) ⋆
        TrBufMem hs.transcript (finTrBufWiped hs.transcript trBuf) ⋆
        SrvFailEmitOutMem hs al false wrAead? outPtr outLenPtr outCap 0#64 ⋆ F) m' →
      Q (-al, ()) m') :
    bsslTls13FailEmitSpec ro (hsPtr, al, outPtr, outLenPtr, 0#8, ()) m Q X := by
  dsimp only [bsslTls13FailEmitSpec]
  by_cases ho : outPtr = 0#64
  · rw [ite_eq_left (Or.inl ho)]
    refine fin_fail_closed_tr hHsV.1 hVt hTrWf hD
      (F := (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ F)
      (by fperm hm) fun m' hD' hm' => hQ m' hD' ?_
    rw [show hsAfterSrvFailEmit hs al outPtr outLenPtr = hsFailClosed hs al by
      simp [hsAfterSrvFailEmit, ho],
      SrvFailEmitOutMem, ite_eq_left (Or.inl ho), ite_eq_left ho, ite_eq_right hLenNN]
    rw [ite_eq_left ho] at hm'; fperm hm'
  · have hno : ¬ (outPtr = 0#64 ∨ outLenPtr = 0#64) := by rintro (h | h) <;> contradiction
    rw [ite_eq_right hno]; rw [ite_eq_right ho] at hm
    obtain ⟨hCap30, hCapMax⟩ := hOutCap ho
    let trRest : Mem 64 → Prop :=
      if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
          (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat))
      else TrBufMem hs.transcript trBuf
    have hmTr : (HsTrWipePre hs ⋆ Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆
        cell64 outLenPtr 0#64 ⋆ trRest ⋆ F) m := by
      have h1 := trBuf_wipe_pre_ff hs trBuf hTrWf
        (F := Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ F) (by fperm hm)
      dsimp only [trRest]; fperm h1
    have hDomTr : ∀ mp mq k, HsTrWipePre hs mp → HsTrWipePost hs mq → (k ∈ mp ↔ k ∈ mq) := by
      intro mp mq k hp hq; unfold HsTrWipePre at hp; unfold HsTrWipePost at hq; split at hp
      · rename_i hb; rw [ite_eq_left hb] at hq
        exact dom_eq_reg_bytes List.length_replicate mp mq k hp hq
      · rename_i hb; rw [ite_eq_right hb] at hq; rw [emp_iff.mp hp, emp_iff.mp hq]
    have hDomCell (v : BitVec 64) :=
      dom_eq_reg_bytes (p := outLenPtr) (bs := Int.toBytes 8 v.toInt) (Int.toBytes_length 8 v.toInt)
    have hDomHs (hs1 : SSL_HANDSHAKE) :=
      dom_eq_bytes_bytes (p := hsPtr) (a := hs.toBytes) (b := hs1.toBytes)
        (by simp [SSL_HANDSHAKE.toBytes_length])
    have hFinish : ∀ (hs1 : SSL_HANDSHAKE) (outP : Mem 64 → Prop) m', m'.inter ro.mem = ∅ →
        (Eq ((hsFailClosed hs1 al).At hsPtr) ⋆ HsTrWipePost hs ⋆ outP ⋆ trRest ⋆ F) m' →
        hsFailClosed hs1 al = hsAfterSrvFailEmit hs al outPtr outLenPtr →
        (∀ m0, outP m0 → SrvFailEmitOutMem hs al false wrAead? outPtr outLenPtr outCap 0#64 m0) →
        Q (-al, ()) m' := fun hs1 outP m' hD' hm' hEq hOut => by
      have h1 := trBuf_wipe_post_ff hs trBuf hTrWf
        (F := Eq ((hsFailClosed hs1 al).At hsPtr) ⋆ outP ⋆ F)
        (by dsimp only [trRest] at hm'; fperm hm')
      obtain ⟨mo, mr, hu, hd, hmo, hmr⟩ := sep_iff.mp
        (by fperm h1 : (outP ⋆ (Eq ((hsFailClosed hs1 al).At hsPtr) ⋆
          TrBufMem hs.transcript (finTrBufWiped hs.transcript trBuf) ⋆ F)) m')
      exact hQ m' hD' (by rw [← hEq]; fperm (sep_iff.mpr ⟨mo, mr, hu, hd, hOut mo hmo, hmr⟩))
    have hSilent : ∀ (hEq : hsFailClosed hs al = hsAfterSrvFailEmit hs al outPtr outLenPtr)
        (hOut : ∀ m0, (region outPtr outCap ⋆ cell64 outLenPtr 0#64) m0 →
          SrvFailEmitOutMem hs al false wrAead? outPtr outLenPtr outCap 0#64 m0),
        ∃ m_rem, (Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outLenPtr 8 ⋆ Eq m_rem) m ∧
          ∀ m', (Eq ((hsFailClosed hs al).At hsPtr) ⋆ HsTrWipePost hs ⋆
            cell64 outLenPtr 0#64 ⋆ Eq m_rem) m' → Q (-al, ()) m' := fun hEq hOut => by
      obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
        (by framecalc using hmTr : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outLenPtr 8) ⋆
          (region outPtr outCap ⋆ trRest ⋆ F)) m)
      refine ⟨m_rem, by fperm hmR, fun m' hm' => ?_⟩
      have hD' := (sep_dom_eq_ro hD hmR
        (by fperm hm' : ((Eq ((hsFailClosed hs al).At hsPtr) ⋆ HsTrWipePost hs ⋆
          cell64 outLenPtr 0#64) ⋆ Eq m_rem) m')
        (dom_eq_sep (dom_eq_sep (hDomHs _) hDomTr) (hDomCell 0#64))).1
      exact hFinish hs (region outPtr outCap ⋆ cell64 outLenPtr 0#64) m' hD'
        (by fperm (sep_eq_rem_elim_ff hFrem (by fperm hm'))) hEq hOut
    by_cases ha0 : hs.write_aead.ctx.aead = 0#64
    · obtain ⟨m_rem, hmR, hPost⟩ := hSilent (by simp [hsAfterSrvFailEmit, ha0]) fun m0 hm0 => by
        rw [SrvFailEmitOutMem, ite_eq_right hno, ite_eq_right (by simp [ha0]),
          show srvFailEmitBytes hs al false wrAead? = [] by simp [srvFailEmitBytes, ha0]]
        simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
        rw [show Eq (([] : List UInt8).At outPtr) = emp from bytes_nil_eq_emp outPtr, emp_sep]
        exact hm0
      refine ⟨hs, Eq m_rem, hHsV, hVt, ?_⟩
      rw [ite_eq_left ha0, ite_eq_left rfl]; exact ⟨hmR, hPost⟩
    · let sendCcs := hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
      have hhsEq : hsFailClosed (if sendCcs then hs.set_ccs_sent 1#8 else hs) al =
          hsAfterSrvFailEmit hs al outPtr outLenPtr := by
        unfold hsAfterSrvFailEmit; by_cases hsc : sendCcs
        · simp [ho, hLenNN, ha0, hsc, sendCcs]
        · rw [ite_eq_right hsc, ite_eq_right (fun ⟨_, _, _, a, b, c⟩ => hsc ⟨a, b, c⟩)]
      by_cases hseq : hs.write_aead.seq = 0xffffffffffffffff#64
      · by_cases hsc : sendCcs
        · have hsp6 := fin_split_region_n outPtr (n := 6) (by omega) hCapMax
          rw [hsp6] at hmTr
          obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
            (by framecalc using hmTr : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outPtr 6 ⋆
              region outLenPtr 8) ⋆ (region (outPtr + 6#64) (outCap - 6) ⋆ trRest ⋆ F)) m)
          refine ⟨hs, Eq m_rem, hHsV, hVt, ?_⟩
          rw [ite_eq_right ha0, ite_eq_left hseq]; dsimp only [sendCcs] at hsc; rw [ite_eq_left hsc]
          refine ⟨by fperm hmR, fun m' hm' => ?_⟩
          rw [ite_eq_left hsc, ite_eq_left hsc] at hm'
          have hD' := (sep_dom_eq_ro hD hmR
            (by fperm hm' : ((Eq ((hsFailClosed (hs.set_ccs_sent 1#8) al).At hsPtr) ⋆
              HsTrWipePost hs ⋆ Eq (compatCcsRecord.At outPtr) ⋆ cell64 outLenPtr 0#64) ⋆
              Eq m_rem) m')
            (dom_eq_sep (dom_eq_sep (dom_eq_sep (hDomHs _) hDomTr)
              (dom_eq_reg_bytes (bs := compatCcsRecord) rfl)) (hDomCell 0#64))).1
          refine hFinish (hs.set_ccs_sent 1#8) (Eq (compatCcsRecord.At outPtr) ⋆
              region (outPtr + 6#64) (outCap - 6) ⋆ cell64 outLenPtr 0#64) m' hD'
            (by fperm (sep_eq_rem_elim_ff hFrem (by fperm hm')))
            (by rw [← hhsEq]; simp [sendCcs, hsc]) fun m0 hm0 => by
              rw [SrvFailEmitOutMem, ite_eq_right hno, ite_eq_left ⟨ha0, hseq⟩, hsp6]
              have h6 : compatCcsRecord.length = 6 := rfl; framecalc using hm0
        · obtain ⟨m_rem, hmR, hPost⟩ := hSilent (by rw [← hhsEq]; simp [sendCcs, hsc]) fun _ h => by
            rw [SrvFailEmitOutMem, ite_eq_right hno, ite_eq_left ⟨ha0, hseq⟩]; exact h
          refine ⟨hs, Eq m_rem, hHsV, hVt, ?_⟩
          rw [ite_eq_right ha0, ite_eq_left hseq]
          dsimp only [sendCcs] at hsc; rw [ite_eq_right hsc]
          exact ⟨by fperm hmR, fun m' hm' => by
            rw [ite_eq_right hsc, ite_eq_right hsc, sep_emp] at hm'; exact hPost m' (by fperm hm')⟩
      · cases hwr : wrAead? with
        | none => rw [hwr] at hWrAead; exact absurd hWrAead ha0
        | some ck =>
          rcases ck with ⟨c, keys⟩; rw [hwr] at hWrAead; obtain ⟨hInv, _⟩ := hWrAead
          let n := (if sendCcs then 6 else 0) + 24
          have hsp := fin_split_region_n outPtr (n := n)
            (by dsimp only [n]; split <;> omega) hCapMax
          rw [hsp] at hmTr
          obtain ⟨sealedAl, hSeal, hSealL⟩ := seal_alert_ok_len_ff c keys
            (UInt64.ofBitVec hs.write_aead.seq) (UInt8.ofNat (al.toNat % 256)) (by simpa using hseq)
          obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
            (by framecalc using hmTr : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆
              region outPtr n ⋆ region outLenPtr 8) ⋆
              (region (outPtr + BitVec.ofNat 64 n) (outCap - n) ⋆ trRest ⋆ F)) m)
          refine ⟨hs, Eq m_rem, hHsV, hVt, ?_⟩
          rw [ite_eq_right ha0, ite_eq_right hseq]
          refine ⟨c, keys, hNullRes, fun h => hOut6 ⟨ho, ha0, h.1, h.2.1, h.2.2⟩,
            hInv, by fperm hmR, ?_⟩
          rw [alert_byte_eq_ff, hSeal]; intro m' hm'
          have hBsL : ((if sendCcs then compatCcsRecord else []) ++ sealedAl).length = n := by
            rw [List.length_append, hSealL]; dsimp only [n]; split <;> rfl
          have hD' := (sep_dom_eq_ro hD hmR
            (by fperm hm' : ((Eq ((hsFailClosed (if sendCcs then hs.set_ccs_sent 1#8 else hs) al).At
              hsPtr) ⋆ HsTrWipePost hs ⋆
              Eq (((if sendCcs then compatCcsRecord else []) ++ sealedAl).At outPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 n)) ⋆ Eq m_rem) m')
            (dom_eq_sep (dom_eq_sep (dom_eq_sep (hDomHs _) hDomTr)
              (dom_eq_reg_bytes hBsL)) (hDomCell (BitVec.ofNat 64 n)))).1
          refine hFinish (if sendCcs then hs.set_ccs_sent 1#8 else hs)
            (Eq (((if sendCcs then compatCcsRecord else []) ++ sealedAl).At outPtr) ⋆
              region (outPtr + BitVec.ofNat 64 n) (outCap - n) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 n)) m' hD'
            (by fperm (sep_eq_rem_elim_ff hFrem (by fperm hm'))) hhsEq fun m0 hm0 => by
              have hBsEq : srvFailEmitBytes hs al false (some (c, keys)) =
                  (if sendCcs then compatCcsRecord else []) ++ sealedAl := by
                unfold srvFailEmitBytes; rw [ite_eq_left ha0]; dsimp only
                have hS' : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
                    [2, UInt8.ofNat (al.toNat % 256)] ssl3RtAlert 0 = .ok sealedAl := hSeal
                rw [hS']; rfl
              rw [SrvFailEmitOutMem, ite_eq_right hno, ite_eq_right (fun h => hseq h.2),
                hwr, hBsEq, hBsL]; exact hm0

private theorem fin_process_alert_tr {ro hsPtr alertPtr alertLen outPtr outLenPtr hs alertBs trBuf
    outCap wrAead? F m Q X} (hHsV : HsPtrValid hsPtr) (hAlNN : alertPtr ≠ 0#64)
    (hOutNN : outPtr ≠ 0#64) (hLenNN : outLenPtr ≠ 0#64) (hAlLen : alertBs.length = alertLen.toNat)
    (hVt : HsAeadVtablesRo ro m hs) (hTrWf : TrBufWf hs.transcript trBuf)
    (hWrAead : SrvAeadState ro hs.write_aead wrAead?)
    (hOutCap : 30 ≤ outCap ∧ outCap ≤ 2 ^ 64) (hNullRes : tlsBothNullReserved ro m)
    (hOut6 : hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧
      hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64)
    (hD : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆ region outPtr outCap ⋆
      cell64 outLenPtr 0#64 ⋆ F) m)
    (hAlBr : alertLen = 2#64 → BytesReadable ro m alertPtr alertBs)
    (hQ : match srvAlertOutcome hs alertBs with
      | .warningUserCanceled nw =>
        ∀ m', m'.inter ro.mem = ∅ →
          (Eq ((hs.set_warning_alert_count nw).At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
            region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ F) m' → Q (2#32, ()) m'
      | .warningOverflow nw =>
        let hs1 := hs.set_warning_alert_count nw
        ∀ m', m'.inter ro.mem = ∅ →
          (Eq ((hsAfterSrvFailEmit hs1 10#32 outPtr outLenPtr).At hsPtr) ⋆
            TrBufMem hs.transcript (finTrBufWiped hs.transcript trBuf) ⋆
            SrvFailEmitOutMem hs1 10#32 false wrAead? outPtr outLenPtr outCap 0#64 ⋆ F) m' →
          Q (-10#32, ()) m'
      | .peerFatal pr pad =>
        ∀ m', m'.inter ro.mem = ∅ →
          (Eq ((hsFailClosed (hs.set_peer_alert_received pr) pad).At hsPtr) ⋆
            TrBufMem hs.transcript (finTrBufWiped hs.transcript trBuf) ⋆
            region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ F) m' → Q (-pad, ()) m'
      | .closeNotifyReject => Q (0#32, ()) m
      | .failEmit al =>
        ∀ m', m'.inter ro.mem = ∅ →
          (Eq ((hsAfterSrvFailEmit hs al outPtr outLenPtr).At hsPtr) ⋆
            TrBufMem hs.transcript (finTrBufWiped hs.transcript trBuf) ⋆
            SrvFailEmitOutMem hs al false wrAead? outPtr outLenPtr outCap 0#64 ⋆ F) m' →
          Q (-al, ()) m') :
    bsslTls13ProcessAlertSpec ro
      (hsPtr, alertPtr, alertLen, outPtr, outLenPtr, 0#8, ()) m Q X := by
  dsimp only [bsslTls13ProcessAlertSpec, withZeroOutLen]
  rw [ite_eq_right hLenNN]
  obtain ⟨m_rem, hmR, _⟩ := sep_eq_rem_intro_ff
    (by fperm hm : (cell64 outLenPtr 0#64 ⋆ (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outCap ⋆ F)) m)
  refine ⟨Eq m_rem, by framecalc using hmR, fun m1 hm1 => ?_⟩
  have hm1Eq : m1 = m := by
    obtain ⟨_, _, hu1, _, h1a, rfl⟩ := sep_iff.mp hm1
    obtain ⟨_, _, hu, _, ha, rfl⟩ := sep_iff.mp hmR; rw [← hu1, ← hu, ← h1a, ← ha]
  rw [hm1Eq, ite_eq_right (by rintro (h | h); exact hHsV.1 h; exact hAlNN h)]
  have hFe : ∀ (al : BitVec 32),
      (∀ m', m'.inter ro.mem = ∅ →
        (Eq ((hsAfterSrvFailEmit hs al outPtr outLenPtr).At hsPtr) ⋆
          TrBufMem hs.transcript (finTrBufWiped hs.transcript trBuf) ⋆
          SrvFailEmitOutMem hs al false wrAead? outPtr outLenPtr outCap 0#64 ⋆ F) m' →
        Q (-al, ()) m') →
      bsslTls13FailEmitSpec ro (hsPtr, al, outPtr, outLenPtr, 0#8, ()) m Q X := fun al =>
    fin_fail_emit_tr (al := al) (Q := Q) (X := X) hHsV hVt hTrWf hWrAead hLenNN
      (fun _ => hOutCap) hNullRes (fun h => hOut6 h.2) hD (by rw [ite_eq_right hOutNN]; exact hm)
  by_cases hlen2 : alertLen ≠ 2#64
  · rw [ite_eq_left hlen2]
    have hnot2 : alertBs.length ≠ 2 := fun h2 => hlen2 (BitVec.eq_of_toNat_eq (by
      change alertLen.toNat = 2; omega))
    have hout : srvAlertOutcome hs alertBs = .failEmit 50#32 := by
      match alertBs with
      | [_, _] => simp at hnot2 | [] | [_] | _ :: _ :: _ :: _ => rfl
    rw [hout] at hQ; exact hFe 50#32 hQ
  · rw [ite_eq_right hlen2]
    have hlenEq : alertLen = 2#64 := Classical.not_not.mp hlen2
    have hlenB : alertBs.length = 2 := by rw [hAlLen, hlenEq]; rfl
    match alertBs with
    | [] | [_] | _ :: _ :: _ :: _ => simp at hlenB
    | [lvl, desc] =>
      refine ⟨lvl, desc, hAlBr hlenEq, ?_⟩
      by_cases hl1 : lvl = 1
      · rw [ite_eq_left hl1]
        by_cases hd0 : desc = sslAdCloseNotify
        · rw [ite_eq_left hd0]
          rw [show srvAlertOutcome hs [lvl, desc] = .closeNotifyReject by
            simp [srvAlertOutcome, srvAlertOutcomePure, hl1, hd0, sslAdCloseNotify]] at hQ; exact hQ
        · rw [ite_eq_right hd0]
          by_cases hd90 : desc ≠ sslAdUserCanceled
          · rw [ite_eq_left hd90]
            have h0 : desc ≠ 0 := hd0; have h90 : desc ≠ 90 := hd90
            rw [show srvAlertOutcome hs [lvl, desc] = .failEmit 50#32 by
              simp [srvAlertOutcome, srvAlertOutcomePure, hl1, h0, h90]] at hQ; exact hFe 50#32 hQ
          · rw [ite_eq_right hd90]; have hd90Eq : desc = 90 := Classical.not_not.mp hd90
            obtain ⟨m_r2, hmR2, hFr2⟩ := sep_eq_rem_intro_ff (by fperm hm : (Eq (hs.At hsPtr) ⋆
              (TrBufMem hs.transcript trBuf ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ F)) m)
            refine ⟨hs, Eq m_r2, hmR2, fun m2 hm2 => ?_⟩
            obtain ⟨hD2, hdom2⟩ := sep_replace_hs_ro_disj hD hmR2 hm2
            have hm2' := sep_eq_rem_elim_ff hFr2 hm2
            let cnt' := hs.warning_alert_count + 1#8
            by_cases h4 : 4 < cnt'.toNat
            · rw [ite_eq_left h4]
              have h4' : 4 < (hs.warning_alert_count.toNat + 1) % 256 := by
                simpa [cnt', BitVec.toNat_add] using h4
              rw [show srvAlertOutcome hs [lvl, desc] = .warningOverflow cnt' by
                simp [srvAlertOutcome, srvAlertOutcomePure, hl1, hd90Eq, cnt', h4']] at hQ
              exact fin_fail_emit_tr (hs := hs.set_warning_alert_count cnt') hHsV
                (hsAeadVtablesRo_of_same_aead hVt rfl rfl hD2) hTrWf hWrAead hLenNN
                (fun _ => hOutCap) (tlsBothNullReserved_of_dom_eq hNullRes hdom2)
                (fun h => hOut6 h.2) hD2 (by rw [ite_eq_right hOutNN]; fperm hm2') hQ
            · rw [ite_eq_right h4]
              have h4' : ¬ 4 < (hs.warning_alert_count.toNat + 1) % 256 := by
                simpa [cnt', BitVec.toNat_add] using h4
              rw [show srvAlertOutcome hs [lvl, desc] = .warningUserCanceled cnt' by
                simp [srvAlertOutcome, srvAlertOutcomePure, hl1, hd90Eq, cnt', h4']] at hQ
              exact hQ m2 hD2 (by fperm hm2')
      · rw [ite_eq_right hl1]
        by_cases hl2 : lvl = 2
        · rw [ite_eq_left hl2]
          obtain ⟨m_r2, hmR2, hFr2⟩ := sep_eq_rem_intro_ff (by fperm hm : (Eq (hs.At hsPtr) ⋆
            (TrBufMem hs.transcript trBuf ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ F)) m)
          refine ⟨hs, Eq m_r2, hmR2, fun m2 hm2 => ?_⟩
          obtain ⟨hD2, _⟩ := sep_replace_hs_ro_disj hD hmR2 hm2
          have hm2' := sep_eq_rem_elim_ff hFr2 hm2
          let peerAd : BitVec 8 := if desc ≠ 0 then desc.toBitVec else 1#8
          let pad : BitVec 32 := if desc ≠ 0 then BitVec.ofNat 32 desc.toNat else 10#32
          have hpadEq : pad = (if desc ≠ 0 then desc.toBitVec.setWidth 32 else 10#32) := by
            dsimp only [pad]; split
            · apply BitVec.eq_of_toNat_eq; have : desc.toNat < 256 := desc.toBitVec.isLt
              simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : desc.toNat < 2 ^ 32)]
            · rfl
          rw [show srvAlertOutcome hs [lvl, desc] = .peerFatal peerAd pad by
            simp [srvAlertOutcome, srvAlertOutcomePure, hl2, peerAd, hpadEq]] at hQ
          exact fin_fail_closed_tr (hs := hs.set_peer_alert_received peerAd) hHsV.1
            (hsAeadVtablesRo_of_same_aead hVt rfl rfl hD2) hTrWf hD2
            (F := region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ F) (by fperm hm2')
            (fun m' hD' hm' => hQ m' hD' (by fperm hm'))
        · rw [ite_eq_right hl2]
          rw [show srvAlertOutcome hs [lvl, desc] = .failEmit 47#32 by
            simp [srvAlertOutcome, srvAlertOutcomePure, beq_false_of_ne hl1,
              beq_false_of_ne hl2]] at hQ
          exact hFe 47#32 hQ

private theorem fin_open_pure_spec_wrap {ro hsPtr inPtr inLen outPtr outLenPtr pCtype pDec hs st
    inBs hsBufBs trBuf outCap R m Q X} (hHsV : HsPtrValid hsPtr) (hInNN : inPtr ≠ 0#64)
    (hOutNN : outPtr ≠ 0#64) (hPDecNN : pDec ≠ 0#64) (hPCtypeNN : pCtype ≠ 0#64)
    (hGe5 : 5 ≤ inLen.toNat) (hInLen : inBs.length = inLen.toNat)
    (hOutCap : 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hMatch : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st)
    (hW0 : hs.work_buf = 0#64 → min inLen.toNat 16384 ≤ outCap)
    (hW1 : hs.work_buf ≠ 0#64 → min inLen.toNat 16384 ≤ srvWlim hs)
    (hInInR : TrFrameBytesReadable ro m R inPtr inBs) (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
      cell (t := i8) pCtype 0#8 ⋆ cell64 pDec 0#64 ⋆ R) m)
    (hRes : match srvOpenRecordPure st.rdAead? inBs with
      | .err al8 =>
        let orc : BitVec 64 := -BitVec.setWidth 64 (BitVec.ofNat 32 al8.toNat)
        orc.toInt < 0 → BitVec.setWidth 32 (-orc) = al8.toBitVec.setWidth 32 → Q (orc, ()) m
      | .ok ptBs ctype =>
        ∀ (c : Tls13Cipher) (rdKeys : Tls13TrafficKeys) (seq : BitVec 64) (m' : Mem 64),
          st.rdAead? = some (c, rdKeys, seq) →
          ptBs.length ≤ 16384 → ptBs.length < inLen.toNat →
          (ctype = 21 ∨ ctype = 22 → 0 < ptBs.length) →
          m'.inter ro.mem = ∅ → (tlsBothNullReserved ro m → tlsBothNullReserved ro m') →
          let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
          let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
          let ptCap := if hs.work_buf ≠ 0#64 then srvWlim hs else outCap
          (Eq (hs1.At hsPtr) ⋆ Eq (ptBs.At ptBuf) ⋆
            region (ptBuf + BitVec.ofNat 64 ptBs.length) (ptCap - ptBs.length) ⋆
            (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
             else SrvWorkMem hs hsBufBs) ⋆
            TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr 0#64 ⋆
            cell (t := i8) pCtype ctype.toBitVec ⋆
            cell64 pDec (BitVec.ofNat 64 ptBs.length) ⋆ R) m' → Q (1#64, ()) m') :
    let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
    bsslTlsOpenRecordSpec ro (hsPtr + 296#64, inPtr, inLen, ptBuf, pDec, pCtype, ()) m Q X := by
  dsimp only [bsslTlsOpenRecordSpec]
  have hRdSt := hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRdSeq := hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [ite_eq_right (by rintro (h | h); omega; exact hInNN h)]
  have hBr : BytesReadable ro m inPtr inBs :=
    bytesReadable_of_disj (by fperm hm) (trFrame_to_bytesReadableDisj_fch hInInR)
  refine ⟨inBs, hInLen, hBr, ?_⟩
  match inBs with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp at hInLen; omega
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
    unfold srvOpenRecordPure at hRes; dsimp only at hRes ⊢
    let wireLen := b3.toNat * 256 + b4.toNat
    by_cases hwl : 5 + wireLen ≠ inLen.toNat
    · rw [ite_eq_left hwl]
      rw [ite_eq_left
        (by omega : 5 + wireLen ≠ (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length)] at hRes
      exact hRes (by decide) (by decide)
    rw [ite_eq_right hwl]
    rw [ite_eq_right
      (by omega : ¬ 5 + wireLen ≠ (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length)] at hRes
    by_cases hv : b1 ≠ 0x03 ∨ b2 ≠ 0x03
    · rw [ite_eq_left hv]; rw [ite_eq_left hv] at hRes; exact hRes (by decide) (by decide)
    rw [ite_eq_right hv]; rw [ite_eq_right hv] at hRes
    by_cases hov : wireLen > bsslMaxEncryptedLen
    · rw [ite_eq_left hov]; rw [ite_eq_left hov] at hRes; exact hRes (by decide) (by decide)
    rw [ite_eq_right hov]; rw [ite_eq_right hov] at hRes
    have hNoNull : ¬ (hsPtr + 296#64 = 0#64 ∨
        (if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr) = 0#64 ∨
        pDec = 0#64 ∨ pCtype = 0#64) := by
      rintro (h | h | h | h)
      · exact ptr_add_ne_zero hHsV.1 hHsV.2 (by decide) h
      · split at h; · rename_i hw; exact hw h
        · exact hOutNN h
      · exact hPDecNN h
      · exact hPCtypeNN h
    rw [ite_eq_right hNoNull]
    have hFoc := hs_focus_field_ff (by decide : 296 + 608 ≤ 2752)
      (SSL_HANDSHAKE.slice_read_aead hs)
      (by fperm hm : (Eq (hs.At hsPtr) ⋆ (SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
        region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
        cell (t := i8) pCtype 0#8 ⋆ cell64 pDec 0#64 ⋆ R)) m)
    refine ⟨hs.read_aead, _, hFoc, ?_⟩
    cases hrd : st.rdAead? with
    | none =>
      rw [hrd] at hRdSt hRes
      have ha0 : hs.read_aead.ctx.aead = 0#64 := hRdSt
      rw [ite_eq_left (Or.inl ha0)]; exact hRes (by decide) (by decide)
    | some p =>
      rcases p with ⟨c, rdKeys, seq⟩
      rw [hrd] at hRdSt hRdSeq hRes; dsimp only at hRes
      have hSeqEq : hs.read_aead.seq = seq := hRdSeq c rdKeys seq rfl
      obtain ⟨hInv, hVt⟩ := hRdSt
      by_cases hsat : seq + 1#64 = 0#64
      · rw [ite_eq_left hsat] at hRes
        rw [ite_eq_left (Or.inr (hSeqEq.symm ▸ hsat))]; exact hRes (by decide) (by decide)
      rw [ite_eq_right hsat] at hRes
      rw [ite_eq_right (by rintro (h | h); exact hInv.2.2.2.1 h; exact hsat (hSeqEq ▸ h))]
      by_cases hlt16 : wireLen < 16
      · rw [ite_eq_left hlt16]; rw [ite_eq_left hlt16] at hRes; exact hRes (by decide) (by decide)
      rw [ite_eq_right hlt16]; rw [ite_eq_right hlt16] at hRes
      obtain ⟨mL, mR, hu, hd, hL, hR⟩ := sep_iff.mp
        (by unfold hsFieldFrame at hFoc; fperm hFoc :
          ((Eq (hs.read_aead.At (hsPtr + 296#64)) ⋆
            Eq ((hs.toBytes.drop 904).At (hsPtr + 296#64 + 608#64)) ⋆
            Eq ((hs.toBytes.take 296).At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆
            TrBufMem hs.transcript trBuf ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
            cell (t := i8) pCtype 0#8 ⋆ cell64 pDec 0#64) ⋆ R) m)
      obtain ⟨R', hR'⟩ := hInInR mR hR
      refine ⟨c, rdKeys, _, hInv, hDisj, hVt,
        by fperm (sep_iff.mpr ⟨mL, mR, hu, hd, hL, hR'⟩), ?_⟩
      rw [show bsslOpenOutcome c rdKeys (UInt64.ofBitVec hs.read_aead.seq)
          (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = bsslOpenOutcome c rdKeys (UInt64.ofBitVec seq)
          (b0 :: b1 :: b2 :: b3 :: b4 :: rest) by rw [hSeqEq]]
      cases hout : bsslOpenOutcome c rdKeys (UInt64.ofBitVec seq)
          (b0 :: b1 :: b2 :: b3 :: b4 :: rest) with
      | err al8 =>
        rw [hout] at hRes
        have hpos := open_err_pos hout; have hlt : al8.toNat < 256 := al8.toBitVec.isLt
        have h64neg : (-BitVec.setWidth 64 (BitVec.ofNat 32 al8.toNat)).toInt < 0 := by
          have hsw : (BitVec.setWidth 64 (BitVec.ofNat 32 al8.toNat)).toNat = al8.toNat := by
            simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : al8.toNat < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : al8.toNat < 2 ^ 64)]
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, hsw,
            Nat.mod_eq_of_lt (by omega : 2 ^ 64 - al8.toNat < 2 ^ 64)]; split <;> omega
        exact hRes h64neg (by simpa using congrArg Neg.neg (neg_trunc_neg_u8 al8))
      | ok ptBs ctype =>
        rw [hout] at hRes
        obtain ⟨hle16k, hltIn, hNonEmp⟩ := bsslOpenOutcome_ok_bounds hout
        have hMin : ptBs.length ≤ min inLen.toNat 16384 := by omega
        have hmSp := ptBuf_split_region (n := ptBs.length) hOutCap.2
          (fun hw => Nat.le_trans hMin (hW0 hw)) (fun hw => Nat.le_trans hMin (hW1 hw))
          (F := Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr 0#64 ⋆
            cell (t := i8) pCtype 0#8 ⋆ cell64 pDec 0#64 ⋆ R) (by fperm hm)
        let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
        let ptCap := if hs.work_buf ≠ 0#64 then srvWlim hs else outCap
        let restFrame : Mem 64 → Prop :=
          region (ptBuf + BitVec.ofNat 64 ptBs.length) (ptCap - ptBs.length) ⋆
          (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
           else SrvWorkMem hs hsBufBs) ⋆ TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr 0#64 ⋆ R
        have hFoc2 := hs_focus_field_ff (by decide : 296 + 608 ≤ 2752)
          (SSL_HANDSHAKE.slice_read_aead hs)
          (by dsimp only [restFrame, ptBuf, ptCap] at hmSp ⊢
              fperm hmSp : (Eq (hs.At hsPtr) ⋆
                (region ptBuf ptBs.length ⋆ cell64 pDec 0#64 ⋆ cell (t := i8) pCtype 0#8 ⋆
                  restFrame)) m)
        obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
          (by unfold hsFieldFrame at hFoc2
              framecalc using hFoc2 :
                ((Eq (hs.read_aead.At (hsPtr + 296#64)) ⋆ region ptBuf ptBs.length ⋆
                  region pDec 8 ⋆ region pCtype 1) ⋆
                  (Eq ((hs.toBytes.drop 904).At (hsPtr + 296#64 + 608#64)) ⋆
                    Eq ((hs.toBytes.take 296).At hsPtr) ⋆ restFrame)) m)
        refine ⟨Eq m_rem, by fperm hmR, fun m' hm' => ?_⟩
        have hm'0 : ((Eq ((hs.read_aead.set_seq (hs.read_aead.seq + 1#64)).At (hsPtr + 296#64)) ⋆
            Eq (ptBs.At ptBuf) ⋆ cell64 pDec (BitVec.ofNat 64 ptBs.length) ⋆
            cell (t := i8) pCtype ctype.toBitVec) ⋆ Eq m_rem) m' := by fperm hm'
        have hDomEq := sep_dom_eq_ro hDisj hmR hm'0
          (dom_eq_sep (dom_eq_sep (dom_eq_sep
            (dom_eq_bytes_bytes (by simp [SSL_AEAD_CTX.toBytes_length])) (dom_eq_reg_bytes rfl))
            (dom_eq_reg_bytes (bs := Int.toBytes 8 (BitVec.ofNat 64 ptBs.length).toInt)
              (Int.toBytes_length 8 _)))
            (by rw [FC.cell_i8_eq_bytes]; exact dom_eq_reg_bytes (Int.toBytes_length 1 _)))
        have hm'Hs := hs_repack_field_ff (hs := hs)
          (hs' := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64)))
          (SSL_AEAD_CTX.toBytes_length _) (by decide : 296 + 608 ≤ 2752)
          (SSL_HANDSHAKE.set_read_aead_toBytes hs _)
          (R := Eq (ptBs.At ptBuf) ⋆ cell64 pDec (BitVec.ofNat 64 ptBs.length) ⋆
            cell (t := i8) pCtype ctype.toBitVec ⋆ restFrame)
          (by unfold hsFieldFrame; fperm (sep_eq_rem_elim_ff hFrem hm'0))
        exact hRes c rdKeys seq m' rfl hle16k (by omega) hNonEmp hDomEq.1
          (fun hr => tlsBothNullReserved_of_dom_eq hr hDomEq.2)
          (by dsimp only [restFrame, ptBuf, ptCap] at hm'Hs; fperm hm'Hs)

private theorem fin_fail_emit2_spec {ro hsPtr outPtr outLenPtr pCtype pDec al hs hsX stX hsBufBs'
    trBuf outCap R m} {Q done0 done1 : Post [i32]} {X} (hHsV : HsPtrValid hsPtr)
    (hInst : SrvHsInstallPreserved hsX hs) (hVtab : HsAeadVtablesRo ro m hsX)
    (hDeadX : stX.dead = false) (hMatchX : SrvHsMatchesPure ro hsPtr hsX hsBufBs' trBuf stX)
    (hOutNN : outPtr ≠ 0#64) (hLenNN : outLenPtr ≠ 0#64) (hOutCap : 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hNullRes : tlsBothNullReserved ro m)
    (hOut6 : hsX.write_aead.ctx.aead ≠ 0#64 ∧ hsX.is_server = 0#8 ∧ hsX.ccs_sent = 0#8 ∧
      hsX.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64) (hD : m.inter ro.mem = ∅)
    (hm : (Eq (hsX.At hsPtr) ⋆ SrvWorkMem hs hsBufBs' ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ R) m)
    (hd1 : ∀ r mA, (∃ mB, (Eq mB ⋆ region pDec 8) mA ∧ done0 r mB) → done1 r mA)
    (hd0 : ∀ r mB, (∃ mC, (Eq mC ⋆ region pCtype 1) mB ∧ Q r mC) → done0 r mB)
    (hSpec : FinPost ro hsPtr outPtr outLenPtr hs outCap R Q
      ⟨-al, srvFailEmitPure stX al true, srvFailEmitBytesPure stX al false⟩) :
    bsslTls13FailEmitSpec ro (hsPtr, al, outPtr, outLenPtr, 0#8, ()) m (fun r => done1 r) X := by
  have hTrWf : TrBufWf hsX.transcript trBuf :=
    (hMatchX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hDeadX).2.1
  have hWrAead := hMatchX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTrEq : ∀ tb, TrBufMem hsX.transcript tb = TrBufMem hs.transcript tb := fun _ => by
    unfold TrBufMem; rw [hInst.2.2.2.2.2.2.2.1]
  refine fin_fail_emit_tr hHsV hVtab hTrWf hWrAead hLenNN (fun _ => hOutCap) hNullRes
    (fun h => hOut6 h.2) hD (F := SrvWorkMem hs hsBufBs' ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ R)
    (by rw [ite_eq_right hOutNN, hTrEq]; fperm hm) fun m' hD' hm' => ?_
  rw [hTrEq] at hm'
  have hm'O := srvOutSliceMem_of_failEmitOutMem hLenNN hMatchX (by fperm hm')
  rw [ite_eq_left hOutNN] at hm'O
  refine hd1 (-al, ()) m' (stackalloc2_exit_disj hD' (by fperm hm'O :
    ((Eq ((hsAfterSrvFailEmit hsX al outPtr outLenPtr).At hsPtr) ⋆ SrvWorkMem hs hsBufBs' ⋆
      TrBufMem hs.transcript (finTrBufWiped hsX.transcript trBuf) ⋆
      SrvOutSliceMem outPtr outLenPtr outCap (srvFailEmitBytesPure stX al false) ⋆ R) ⋆
      region pCtype 1 ⋆ region pDec 8) m') (hd0 (-al, ())) fun mC hDC hmC => ?_)
  have hM' := fin_matches_failEmit al hLenNN hMatchX
    (fin_trBufWf_failEmit (outPtr := outPtr) (outLenPtr := outLenPtr) hTrWf)
  rw [show decide (outPtr ≠ 0#64) = true from decide_eq_true hOutNN] at hM'
  exact hSpec (hsAfterSrvFailEmit hsX al outPtr outLenPtr) hsBufBs'
    (finTrBufWiped hsX.transcript trBuf) mC hDC (srvHsInstallPreserved_failEmit hsX hs al _ _ hInst)
    (hsAeadVtablesRo_failEmit_fs hsX al _ _) hM' hmC

private theorem fin_verify_exit2_spec {ro hsPtr msgPtr msgLen outPtr outLenPtr pCtype pDec hs hsM
    stR msgBs hsBufBs' trBuf outCap W R m} {Q done0 done1 : Post [i32]} {X}
    (hHsV : HsPtrValid hsPtr) (hDead : hsM.dead = 0#8) (hDeadR : stR.dead = false)
    (hVtab : HsAeadVtablesRo ro m hsM) (hMethRo : SrvProtocolMethodRo ro hsM.method)
    (hEvpAead : EvpAeadRo ro) (hMsgL : msgBs.length = msgLen.toNat)
    (hInst : SrvHsInstallPreserved hsM hs)
    (hMatchR : SrvHsMatchesPure ro hsPtr hsM hsBufBs' trBuf stR) (hReadFin : SrvReadFinPre stR)
    (hOutNN : outPtr ≠ 0#64) (hLenNN : outLenPtr ≠ 0#64) (hOutCap : 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hNullRes : tlsBothNullReserved ro m)
    (hOut6 : hsM.write_aead.ctx.aead ≠ 0#64 ∧ hsM.is_server = 0#8 ∧ hsM.ccs_sent = 0#8 ∧
      hsM.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64) (hDisj : m.inter ro.mem = ∅)
    (hLenEq : msgLen.toNat = 4 + hsM.hash_len.toNat)
    (hW_to_srv : ∀ mw, W mw → (SrvWorkMem hs hsBufBs' ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ R) mw)
    (hMem : (msgPtr = outPtr ∧ msgLen.toNat ≤ outCap ∧ (Eq (hsM.At hsPtr) ⋆ W ⋆
        TrBufMem hs.transcript trBuf ⋆ Eq (msgBs.At outPtr) ⋆
        region (outPtr + msgLen) (outCap - msgLen.toNat) ⋆ cell64 outLenPtr 0#64) m) ∨
      (msgPtr ≠ outPtr ∧ (Eq (hsM.At hsPtr) ⋆ W ⋆ TrBufMem hs.transcript trBuf ⋆
        region outPtr outCap ⋆ cell64 outLenPtr 0#64) m ∧
        TrFrameBytesReadable ro m W msgPtr msgBs))
    (hd1 : ∀ r mA, (∃ mB, (Eq mB ⋆ region pDec 8) mA ∧ done0 r mB) → done1 r mA)
    (hd0 : ∀ r mB, (∃ mC, (Eq mC ⋆ region pCtype 1) mB ∧ Q r mC) → done0 r mB)
    (hSpec : FinPost ro hsPtr outPtr outLenPtr hs outCap R Q (srvFinVerifyPure stR msgBs true)) :
    srvFinVerifyAndSwitchSpec ro (hsPtr, msgPtr, msgLen, outPtr, outLenPtr, ()) m
      (fun r => done1 r) X := by
  dsimp only [srvFinVerifyAndSwitchSpec]
  have hTrWf : SrvTrWf ro hsPtr hsM stR.bt stR.btCid? trBuf :=
    hMatchR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hDeadR
  have hWrAead := hMatchR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTrEq : ∀ tb, TrBufMem hsM.transcript tb = TrBufMem hs.transcript tb := fun _ => by
    unfold TrBufMem; rw [hInst.2.2.2.2.2.2.2.1]
  have hFail51 : ∀ (trBuf' : List UInt8) m',
      let hs0 := hsM.set_expected_verify_data (c0ArrZero 48)
      let hsF := hsAfterSrvFailEmit hs0 51#32 outPtr outLenPtr
      m'.inter ro.mem = ∅ → TrBufWf hsF.transcript trBuf' →
      (Eq (hsF.At hsPtr) ⋆ TrBufMem hsM.transcript trBuf' ⋆
        SrvFailEmitOutMem hs0 51#32 false (stR.wrAead?.map fun (c, k, _) => (c, k))
          outPtr outLenPtr outCap 0#64 ⋆ W) m' →
      FinPost ro hsPtr outPtr outLenPtr hs outCap R Q
        ⟨-51#32, srvFailEmitPure stR 51#32 true, srvFailEmitBytesPure stR 51#32 false⟩ →
      done1 (-51#32, ()) m' := fun trBuf' m' hD' hWf' hm' hSp => by
    rw [hTrEq, hsAfterSrvFailEmit_evd0] at hm'; rw [hsAfterSrvFailEmit_evd0] at hWf'
    change (Eq ((hsAfterSrvFailEmit hsM 51#32 outPtr outLenPtr).At hsPtr) ⋆
      TrBufMem hs.transcript trBuf' ⋆ SrvFailEmitOutMem hsM 51#32 false
        (stR.wrAead?.map fun (c, k, _) => (c, k)) outPtr outLenPtr outCap 0#64 ⋆ W) m' at hm'
    have hm'O := srvOutSliceMem_of_failEmitOutMem hLenNN hMatchR (by fperm hm')
    rw [ite_eq_left hOutNN] at hm'O
    obtain ⟨mw, mr, hu, hd, hmw, hmr⟩ := sep_iff.mp
      (by fperm hm'O : (W ⋆ (Eq ((hsAfterSrvFailEmit hsM 51#32 outPtr outLenPtr).At hsPtr) ⋆
        TrBufMem hs.transcript trBuf' ⋆
        SrvOutSliceMem outPtr outLenPtr outCap (srvFailEmitBytesPure stR 51#32 false))) m')
    refine hd1 (-51#32, ()) m' (stackalloc2_exit_disj hD'
      (by fperm (sep_iff.mpr ⟨mw, mr, hu, hd, hW_to_srv mw hmw, hmr⟩)) (hd0 (-51#32, ()))
      fun mC hDC hmC => ?_)
    have hM' := fin_matches_failEmit 51#32 hLenNN hMatchR hWf'
    rw [show decide (outPtr ≠ 0#64) = true from decide_eq_true hOutNN] at hM'
    exact hSp _ hsBufBs' trBuf' mC hDC (srvHsInstallPreserved_failEmit hsM hs 51#32 _ _ hInst)
      (hsAeadVtablesRo_failEmit_fs hsM 51#32 _ _) hM' (by fperm hmC)
  refine ⟨hsM, stR.bt, stR.btCid?, msgBs, trBuf, outCap, 0#64,
    stR.wrAead?.map fun (c, k, _) => (c, k), W,
    hHsV, hVtab, hDead, hMethRo, hMsgL, hTrWf, hWrAead, hLenNN, fun _ => hOutCap,
    fun ⟨_, ha⟩ => ⟨hNullRes, fun h => hOut6 ⟨ha, h.1, h.2.1, h.2.2⟩⟩, ?_, ?_, ?_, hDisj, ?_⟩
  · rcases hMem with ⟨rfl, _, hm⟩ | ⟨hne, hm, _⟩
    · rw [ite_eq_right hOutNN, ite_eq_left rfl, hTrEq]; fperm hm
    · rw [ite_eq_right hOutNN, ite_eq_right hne, hTrEq]; fperm hm
  · intro ⟨_, heq⟩
    rcases hMem with ⟨_, hle, _⟩ | ⟨hne, _, _⟩; exact hle; exact absurd heq hne
  · intro hor
    rcases hMem with ⟨rfl, _, _⟩ | ⟨_, _, hBr⟩
    · rcases hor with h | h; exact absurd h hOutNN; exact absurd rfl h
    · exact hBr
  · have hCidEq : hsM.cipher_id = stR.cipherId := hMatchR.2.2.2.2.2.2.2.2.1
    cases hcid : cipherIdToCipher? hsM.cipher_id with
    | none =>
      unfold srvFinVerifyPure at hSpec; rw [← hCidEq, hcid] at hSpec; dsimp only at hSpec
      intro trBuf' m' hD' hWf' hm'; exact hFail51 trBuf' m' hD' hWf' hm' hSpec
    | some c =>
      have hcidP : cipherIdToCipher? stR.cipherId = some c := by rw [← hCidEq]; exact hcid
      obtain ⟨hHlP, hKlP, hBtErr, hBtMd, hSecsSome, hBtBnd⟩ := hReadFin c hcidP
      obtain ⟨secs, hSecs⟩ := Option.isSome_iff_exists.mp hSecsSome
      have hGetH : stR.bt.getHash = some (c.hash.hash stR.bt.hashedMsgs) := by
        simp [BufferedTranscript.getHash, hBtErr, hBtMd]
      have hHlN : hsM.hash_len.toNat = c.hash.digestLen := by
        rw [hMatchR.2.2.2.2.2.2.2.2.2.2.1, hHlP]
      have hKlN : hsM.key_len.toNat = c.keyLen := by
        rw [hMatchR.2.2.2.2.2.2.2.2.2.2.2.1, hKlP]
      obtain ⟨hSec0, hChs0, hShs0, hCap0, hSap0⟩ :=
        hMatchR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 secs hSecs
      rw [hHlP] at hSec0 hChs0 hShs0 hCap0 hSap0
      refine ⟨c.hash.hash stR.bt.hashedMsgs, evpAeadRo_cipher hEvpAead c,
        BitVec.eq_of_toNat_eq
          (by rw [hHlN]; rcases cipher_digestLen_32_or_48 c with h | h <;> simp [h]),
        BitVec.eq_of_toNat_eq
          (by rw [hKlN]; rcases cipher_keyLen_16_or_32 c with h | h <;> simp [h]),
        by omega, hBtErr, hBtMd, hGetH,
        by rcases cipher_digestLen_32_or_48 c with h | h <;> omega, ?_⟩
      unfold srvFinVerifyPure at hSpec
      rw [hcidP, hGetH, hSecs] at hSpec; dsimp only at hSpec ⊢; rw [hChs0]
      split
      · rename_i hNe; rw [ite_eq_left hNe] at hSpec
        intro trBuf' m' hD' hWf' hm'; exact hFail51 trBuf' m' hD' hWf' hm' hSpec
      · rename_i hEq; rw [ite_eq_right hEq] at hSpec
        intro hs' trBuf' m' hD' hInst' hHbLen' hCid' hGrp' hHl' hKl' hIsSrv' hHrr' hCcs'
          hSid' hSidL' hRand' hPubX' hPubP' hPeerX' hPeerP' hEmp' hWarn' hConsec' hPeerAl'
          hLastAl' hUnp' hWrAead' hWip' hFinV' hInHs' hSt14' hW1' hDead' hTrWf' hVt' _ hRes'
          hRdAead' hRdSeq' hm'
        rw [hTrEq] at hm'
        obtain ⟨mw, mr, hu, hd, hmw, hmr⟩ := sep_iff.mp
          (by fperm hm' : (W ⋆ (Eq (hs'.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
            region outPtr outCap ⋆ cell64 outLenPtr 0#64)) m')
        have hm'O := fin_outSliceMem_nil (outPtr := outPtr) (outCap := outCap)
          (by rw [ite_eq_right hOutNN]; fperm (sep_iff.mpr ⟨mw, mr, hu, hd, hW_to_srv mw hmw, hmr⟩))
        refine hd1 (1#32, ()) m' (stackalloc2_exit_disj hD' (by fperm hm'O :
          ((Eq (hs'.At hsPtr) ⋆ SrvWorkMem hs hsBufBs' ⋆ TrBufMem hs.transcript trBuf' ⋆
            SrvOutSliceMem outPtr outLenPtr outCap [] ⋆ R) ⋆
            region pCtype 1 ⋆ region pDec 8) m') (hd0 (1#32, ())) fun mC hDC hmC => ?_)
        rcases hMatchR with ⟨_, _, _, _, hIsSrv, hHrr, _, hCcs, hCid, hGrp, hHl, hKl, hSidL, hSid,
          hRand, _, hPubX, hPubP, hPeerX, hPeerP, _, _, _, hEmp, hWarn, hConsec, hPeerAl, hLastAl,
          hUnp, hHbEn, hHb, hWcap, hWlim, _, _, hWrSt, hWrSeq, _, _, _⟩
        have hWlimEq : srvWlim hs' = srvWlim hsM := by
          unfold srvWlim; rw [hInst'.2.2.2.1, hInst'.2.2.2.2.1, hInst'.2.2.2.2.2.1]
        refine hSpec hs' hsBufBs' trBuf' mC hDC (srvHsInstallPreserved_trans hInst' hInst)
          (hsAeadVtablesRo_of_same_aead hVt' rfl rfl hDC) ?_ hmC
        refine ⟨hSt14', hW1', by rw [hDead']; rfl, by rw [hInHs']; rfl,
          by rw [hIsSrv']; exact hIsSrv, by rw [hHrr']; exact hHrr, by rw [hFinV']; rfl,
          by rw [hCcs']; exact hCcs, hCid'.trans hCid, hGrp'.trans hGrp, by rw [hHl']; exact hHl,
          by rw [hKl']; exact hKl, hSidL'.trans hSidL, by rw [hSid']; exact hSid,
          by rw [hRand']; exact hRand, by rw [hWip'.2.2.2.2.1]; exact c0ArrToByteList_zero 32,
          by rw [hPubX']; exact hPubX, by rw [hPubP']; exact hPubP, by rw [hPeerX']; exact hPeerX,
          by rw [hPeerP']; exact hPeerP, by rw [hWip'.2.2.2.2.2]; exact c0ArrToByteList_zero 32,
          (fun _ h => by cases h),
          (fun rs hrs => by
            injection hrs with hrs; subst hrs
            rw [hHlP, hRes']; simp [Spec.ksDeriveResumption, hsToKsState, hSec0]),
          hEmp'.trans hEmp, hWarn'.trans hWarn, hConsec'.trans hConsec,
          hPeerAl'.trans hPeerAl, hLastAl'.trans hLastAl, by rw [hUnp']; exact hUnp,
          by rw [hInst'.2.2.2.2.2.1, hInst'.2.2.2.2.2.2.1]; exact hHbEn,
          (fun he => by rw [hInst'.2.2.2.2.2.2.1, hHbLen']; exact hHb he),
          by rw [hInst'.2.2.2.2.1]; exact hWcap, hWlimEq.trans hWlim,
          by rw [← hCap0]; exact hRdAead',
          (fun _ _ _ hs' => by
            simp only [Option.some.injEq, Prod.mk.injEq] at hs'; rw [← hs'.2.2]; exact hRdSeq'),
          by rw [hWrAead']; exact hWrSt,
          (fun c' k' s' hs' => by rw [hWrAead']; exact hWrSeq c' k' s' hs'),
          (fun _ => hTrWf'), (fun h => by cases h), (fun _ => hWip')⟩

/-! ## 3. Early-Exit Branches (`dead/done`, `null/short`, `CCS`) & Open Prefix Helpers -/

private theorem fin_step_dead_done_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {hsPtr inPtr inLen outPtr outLenPtr ol0} {hs : SSL_HANDSHAKE} {R0 m Q X}
    (hm0 : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr ol0 ⋆ R0) m)
    (hBranch : (hs.dead ≠ 0#8 ∨ hs.state = 255#32) ∨ hs.state = 14#32)
    (hQ : if hs.dead ≠ 0#8 ∨ hs.state = 255#32 then
        ∀ m', (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' → Q (-80#32, ()) m'
      else ∀ m', (Eq ((hs.set_wait 1#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' →
          Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body]
  by_cases hdead : hs.dead ≠ 0#8 ∨ hs.state = 255#32
  · rw [ite_eq_left hdead] at hQ
    by_cases hd : hs.dead ≠ 0#8
    · sym => fsteps_nogrp; tactic => framecalc
    · have := Classical.not_not.mp hd; have := hdead.resolve_left hd
      sym => fsteps_nogrp; tactic => framecalc
  · rw [ite_eq_right hdead] at hQ
    have := Classical.not_not.mp fun h => hdead (Or.inl h); have := hBranch.resolve_left hdead
    sym => fsteps_nogrp; tactic => framecalc

private theorem fin_step_null_short_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    {hsPtr inPtr inLen outPtr outLenPtr ol0 hs st hsBufBs trBuf outCap R m Q X}
    (hd0 : hs.dead = 0#8) (hst255 : hs.state ≠ 255#32) (hdone : hs.state ≠ 14#32)
    (hHsV : HsPtrValid hsPtr) (hVtab : HsAeadVtablesRo ro m hs)
    (hNullRes : tlsBothNullReserved ro m) (hDead : st.dead = false)
    (hMatch : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st)
    (hLenNN : outLenPtr ≠ 0#64) (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hOut6 : outPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.is_server = 0#8 ∧
      hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64)
    (hm : (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr ol0 ⋆ R) m)
    (hDisj : m.inter ro.mem = ∅) (hNS : inPtr = 0#64 ∨ outPtr = 0#64 ∨ inLen.toNat < 5)
    (hSpec : FinPost ro hsPtr outPtr outLenPtr hs outCap R Q
      ⟨-50#32, srvFailEmitPure st 50#32 (decide (outPtr ≠ 0#64)),
       if outPtr ≠ 0#64 then srvFailEmitBytesPure st 50#32 false else []⟩) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body]
  have hTrWf : TrBufWf hs.transcript trBuf :=
    (hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hDead).2.1
  have hWrAead := hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨m_ol, hm_ol, hol_rem⟩ := sep_eq_rem_intro_ff
    (by fperm hm : (cell64 outLenPtr ol0 ⋆ (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆
      TrBufMem hs.transcript trBuf ⋆ (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ R)) m)
  have h1 : (cell64 outLenPtr 0#64 ⋆ Eq m_ol) (storeMem m i64 outLenPtr 0#64) :=
    (store_cell64 0#64 hm_ol).2
  have hCallFE : wpRoInd ro Γ Ψ Q X (.call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
        "bssl_tls13_fail_emit" (Arg.var hsPtr, Arg.imm 50#32, Arg.var outPtr, Arg.var outLenPtr,
          Arg.imm 0#8, ()) fun r => .ret (Arg.var r.fst, ())) (storeMem m i64 outLenPtr 0#64) := by
    obtain ⟨hD1, hdom1⟩ := sep_replace_cell64_ro_disj hDisj hm_ol h1
    refine ⟨_, _, hFailEmit _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
    dsimp only [vals, Arg.val]
    exact fin_fail_emit_tr hHsV (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hD1) hTrWf hWrAead
      hLenNN hOutCap (tlsBothNullReserved_of_dom_eq hNullRes hdom1) hOut6 hD1
      (F := SrvWorkMem hs hsBufBs ⋆ R) (by fperm (sep_eq_rem_elim_ff hol_rem h1))
      fun m' hD' hm' => hSpec _ hsBufBs (finTrBufWiped hs.transcript trBuf) m' hD'
        (srvHsInstallPreserved_failEmit hs hs 50#32 _ _ (srvHsInstallPreserved_refl hs))
        (hsAeadVtablesRo_failEmit_fs hs 50#32 _ _)
        (fin_matches_failEmit 50#32 hLenNN hMatch (fin_trBufWf_failEmit hTrWf))
        (by have := srvOutSliceMem_of_failEmitOutMem hLenNN hMatch (by fperm hm'); fperm this)
  rcases hNS with rfl | rfl | hlt5
  · sym => fsteps_nogrp; ftactic => exact hCallFE
  · by_cases h : inPtr = 0#64 <;> (try subst h) <;> (sym => fsteps_nogrp; ftactic => exact hCallFE)
  · by_cases hi : inPtr = 0#64
    · subst hi; sym => fsteps_nogrp; ftactic => exact hCallFE
    · by_cases ho : outPtr = 0#64 <;> (try subst ho) <;>
        (sym => fsteps_nogrp; ftactic => exact hCallFE)

private theorem fin_step_store_ol0 {ro hsPtr inPtr} {inLen : BitVec 64} {outPtr outLenPtr ol0 hs}
    {inBs : List UInt8} {hsBufBs trBuf outCap R m} (hInLen : inBs.length = inLen.toNat)
    (hInBr : TrFrameBytesReadable ro m R inPtr inBs) (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outCap ⋆ cell64 outLenPtr ol0 ⋆ R) m) :
    let m1 := storeMem m i64 outLenPtr 0#64
    m1.inter ro.mem = ∅ ∧ (∀ k, k ∈ m → k ∈ m1) ∧ (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆
      TrBufMem hs.transcript trBuf ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m1 ∧
    (∀ k, k < inBs.length → k < 16 → loadVal (roLoadMem ro.mem m1) i8
      (inPtr + BitVec.signExtend 64 (BitVec.ofNat 32 k)) = some (inBs.getD k 0).toBitVec) := by
  intro m1
  obtain ⟨m_ol, hm_ol, hol_rem⟩ := sep_eq_rem_intro_ff (by fperm hm : (cell64 outLenPtr ol0 ⋆
    (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outCap ⋆ R)) m)
  have hm1_ol : (cell64 outLenPtr 0#64 ⋆ Eq m_ol) m1 := (store_cell64 0#64 hm_ol).2
  obtain ⟨hD1, hdom1⟩ := sep_replace_cell64_ro_disj hDisj hm_ol hm1_ol
  have hm1' : (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m1 := by
    have := sep_eq_rem_elim_ff hol_rem hm1_ol; fperm this
  have hBr1 : BytesReadable ro m1 inPtr inBs :=
    bytesReadable_of_disj (by fperm hm1') (trFrame_to_bytesReadableDisj_fch hInBr)
  refine ⟨hD1, hdom1, hm1', fun k hk h16 => ?_⟩
  rw [show BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)])
    · rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
      simp; omega]
  simpa [List.getD, List.getElem?_eq_getElem hk] using
    load_byte_readable hk (by rw [hInLen]; exact inLen.isLt) hBr1

private theorem fin_step_ccs_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    {hsPtr inPtr inLen outPtr outLenPtr ol0 hs st inBs hsBufBs trBuf outCap R m Q X}
    (hd0 : hs.dead = 0#8) (hst255 : hs.state ≠ 255#32) (hdone : hs.state ≠ 14#32)
    (hInNN : inPtr ≠ 0#64) (hOutNN : outPtr ≠ 0#64) (hGe5 : 5 ≤ inLen.toNat)
    (hHsV : HsPtrValid hsPtr) (hVtab : HsAeadVtablesRo ro m hs)
    (hNullRes : tlsBothNullReserved ro m) (hDead : st.dead = false)
    (hMatch : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st)
    (hInLen : inBs.length = inLen.toNat) (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap : 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hOut6 : hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧
      hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64)
    (hm : (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outCap ⋆ cell64 outLenPtr ol0 ⋆ R) m)
    (hInBr : TrFrameBytesReadable ro m R inPtr inBs) (hDisj : m.inter ro.mem = ∅)
    (hb0 : inBs.getD 0 0 = 20)
    (hSpec :
      let res :=
        if inBs.getD 1 0 ≠ 0x03 then
          ⟨-70#32, srvFailEmitPure st 70#32 true, srvFailEmitBytesPure st 70#32 false⟩
        else if inBs.length = 6 ∧ inBs.getD 3 0 = 0 ∧ inBs.getD 4 0 = 1 ∧
                inBs.getD 5 0 = 1 ∧ st.emptyRecCount.toNat < 32 then
          let c1 := st.emptyRecCount + 1#8
          ⟨2#32, { st with emptyRecCount := c1, consecCcsCount := c1 }, []⟩
        else ⟨-10#32, srvFailEmitPure st 10#32 true, srvFailEmitBytesPure st 10#32 false⟩
      FinPost ro hsPtr outPtr outLenPtr hs outCap R Q res) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body]
  have hTrWf : TrBufWf hs.transcript trBuf :=
    (hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hDead).2.1
  have hWrAead := hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEmpEq : hs.empty_record_count = st.emptyRecCount :=
    hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let m1 := storeMem m i64 outLenPtr 0#64
  obtain ⟨hD1, hdom1, hm1', hL⟩ := fin_step_store_ol0 hInLen hInBr hDisj hm
  have hCallFE : ∀ (al : BitVec 32),
      FinPost ro hsPtr outPtr outLenPtr hs outCap R Q
        ⟨-al, srvFailEmitPure st al true, srvFailEmitBytesPure st al false⟩ →
      wpRoInd ro Γ Ψ Q X (.call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
        "bssl_tls13_fail_emit"
        (Arg.var hsPtr, Arg.imm al, Arg.var outPtr, Arg.var outLenPtr, Arg.imm 0#8, ())
        fun r => .ret (Arg.var r.fst, ())) m1 := fun al hQal => by
    refine ⟨_, _, hFailEmit _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
    dsimp only [vals, Arg.val]
    refine fin_fail_emit_tr hHsV (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hD1) hTrWf hWrAead
      hLenNN (fun _ => hOutCap) (tlsBothNullReserved_of_dom_eq hNullRes hdom1) (fun h => hOut6 h.2)
      hD1 (F := SrvWorkMem hs hsBufBs ⋆ R) (by rw [ite_eq_right hOutNN]; fperm hm1')
      fun m' hD' hm' => ?_
    have hM' := fin_matches_failEmit al hLenNN hMatch
      (fin_trBufWf_failEmit (outPtr := outPtr) (outLenPtr := outLenPtr) hTrWf)
    rw [show decide (outPtr ≠ 0#64) = true from decide_eq_true hOutNN] at hM'
    have hO := srvOutSliceMem_of_failEmitOutMem hLenNN hMatch (by fperm hm')
    rw [ite_eq_left hOutNN] at hO
    exact hQal _ hsBufBs (finTrBufWiped hs.transcript trBuf) m' hD'
      (srvHsInstallPreserved_failEmit hs hs al _ _ (srvHsInstallPreserved_refl hs))
      (hsAeadVtablesRo_failEmit_fs hs al _ _) hM' (by fperm hO)
  sym => fsteps_nogrp; ftactic =>
    rw [wpRoInd]
    refine ⟨20#8, by have h := hL 0 (by omega) (by decide); rw [hb0] at h; exact h, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      rw [wpRoInd]; refine ⟨(inBs.getD 1 0).toBitVec, hL 1 (by omega) (by decide), ?_⟩
      by_cases hb1 : inBs.getD 1 0 ≠ 0x03
      · dsimp only at hSpec; rw [ite_eq_left hb1] at hSpec
        have : (inBs.getD 1 0).toBitVec ≠ 3#8 := fun h => hb1 (UInt8.toBitVec_inj.mp h)
        sym => fsteps_nogrp; ftactic => exact hCallFE 70#32 hSpec
      · dsimp only at hSpec; rw [ite_eq_right hb1] at hSpec
        rw [show (inBs.getD 1 0).toBitVec = 3#8 by rw [Classical.not_not.mp hb1]; rfl]
        by_cases h6 : inLen = 6#64
        · subst h6; have h6L : inBs.length = 6 := hInLen
          sym => fsteps_nogrp; ftactic =>
            rw [wpRoInd]; refine ⟨(inBs.getD 3 0).toBitVec, hL 3 (by omega) (by decide), ?_⟩
            by_cases h3 : inBs.getD 3 0 = 0
            · rw [show (inBs.getD 3 0).toBitVec = 0#8 by rw [h3]; rfl]
              sym => fsteps_nogrp; ftactic =>
                rw [wpRoInd]; refine ⟨(inBs.getD 4 0).toBitVec, hL 4 (by omega) (by decide), ?_⟩
                by_cases h4 : inBs.getD 4 0 = 1
                · rw [show (inBs.getD 4 0).toBitVec = 1#8 by rw [h4]; rfl]
                  sym => fsteps_nogrp; ftactic =>
                    rw [wpRoInd]; refine ⟨(inBs.getD 5 0).toBitVec, hL 5 (by omega) (by decide), ?_⟩
                    by_cases h5 : inBs.getD 5 0 = 1
                    · rw [show (inBs.getD 5 0).toBitVec = 1#8 by rw [h5]; rfl]
                      by_cases hcap : hs.empty_record_count.toNat < 32
                      · rw [ite_eq_left ⟨h6L, h3, h4, h5, hEmpEq ▸ hcap⟩] at hSpec
                        sym => fsteps_nogrp; tactic =>
                          rename_i m2 hm2 hD2; rw [bv8_zext32_add1_trunc8_fs] at hm2
                          let c1 := hs.empty_record_count + 1#8
                          exact hSpec ((hs.set_empty_record_count c1).set_consec_ccs_count c1)
                            hsBufBs trBuf m2 hD2 (srvHsInstallPreserved_refl hs)
                            (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hD2)
                            (by rw [show st.emptyRecCount + 1#8 = c1 by rw [← hEmpEq]]
                                exact fin_matches_set_ccs_counts c1 hMatch)
                            (by have := fin_outSliceMem_nil (outPtr := outPtr) (outCap := outCap)
                                  (by rw [ite_eq_right hOutNN]; fperm hm2); fperm this)
                      · rw [ite_eq_right (fun h => hcap (hEmpEq.symm ▸ h.2.2.2.2))] at hSpec
                        sym => fsteps_nogrp; ftactic => exact hCallFE 10#32 hSpec
                    · rw [ite_eq_right (fun h => h5 h.2.2.2.1)] at hSpec
                      have : (inBs.getD 5 0).toBitVec ≠ 1#8 := fun h => h5 (UInt8.toBitVec_inj.mp h)
                      sym => fsteps_nogrp; ftactic => exact hCallFE 10#32 hSpec
                · rw [ite_eq_right (fun h => h4 h.2.2.1)] at hSpec
                  have : (inBs.getD 4 0).toBitVec ≠ 1#8 := fun h => h4 (UInt8.toBitVec_inj.mp h)
                  sym => fsteps_nogrp; ftactic => exact hCallFE 10#32 hSpec
            · rw [ite_eq_right (fun h => h3 h.2.1)] at hSpec
              have : (inBs.getD 3 0).toBitVec ≠ 0#8 := fun h => h3 (UInt8.toBitVec_inj.mp h)
              sym => fsteps_nogrp; ftactic => exact hCallFE 10#32 hSpec
        · rw [ite_eq_right (fun h => h6 (BitVec.eq_of_toNat_eq (by rw [← hInLen, h.1]; rfl)))]
            at hSpec
          sym => fsteps_nogrp; ftactic => exact hCallFE 10#32 hSpec

private theorem fin_step_alloc2_open {ro hsPtr outPtr outLenPtr pCtype pDec hs hsBufBs trBuf outCap
    R m m_cur mC2 mOpen} (hdom1 : ∀ k, k ∈ m → k ∈ m_cur)
    (hNullRes : tlsBothNullReserved ro m) (hDOpen : mOpen.inter ro.mem = ∅)
    (hm1' : (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m_cur)
    (hmC2 : (Eq m_cur ⋆ bytes pCtype (Int.toBytes 1 (0#8).toInt)) mC2)
    (hmOpen : (Eq mC2 ⋆ bytes pDec (Int.toBytes 8 (0#64).toInt)) mOpen) :
    (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ cell (t := i8) pCtype 0#8 ⋆
      cell64 pDec 0#64 ⋆ R) mOpen ∧
    tlsBothNullReserved ro mOpen ∧ pCtype ≠ 0#64 ∧ pDec ≠ 0#64 := by
  have hmC2' : (Eq m_cur ⋆ cell (t := i8) pCtype 0#8) mC2 := by rw [FC.cell_i8_eq_bytes]; exact hmC2
  have hmOpen' : (Eq mC2 ⋆ cell64 pDec 0#64) mOpen := hmOpen
  have h1 := sep_eq_rem_elim_ff hmC2' (by fperm hmOpen' : (cell64 pDec 0#64 ⋆ Eq mC2) mOpen)
  have h2 := sep_eq_rem_elim_ff hm1'
    (by fperm h1 : ((cell (t := i8) pCtype 0#8 ⋆ cell64 pDec 0#64) ⋆ Eq m_cur) mOpen)
  have hResCur := tlsBothNullReserved_of_dom_eq hNullRes hdom1
  have hResC2 := tlsBothNullReserved_of_dom_eq hResCur (dom_mono_of_sep_left hmC2')
  obtain ⟨_, _, huO, _, rfl, rfl⟩ := sep_iff.mp hmOpen
  obtain ⟨_, _, huC, _, rfl, rfl⟩ := sep_iff.mp hmC2
  exact ⟨by fperm h2, tlsBothNullReserved_of_dom_eq hResC2 (dom_mono_of_sep_left hmOpen),
    stackalloc_ne_zero_of_reserved hResCur (by decide) hmC2
      (inter_of_union_right (huC ▸ inter_of_union_left (huO ▸ hDOpen))),
    stackalloc_ne_zero_of_reserved hResC2 (by decide) hmOpen
      (inter_of_union_right (huO ▸ hDOpen))⟩

/-! ## 4. Encrypted-Record Branch Lemmas (`alert/err`, `hs_buf`, `direct`) -/

private structure FinEncB (ro : RoState) (hsPtr inPtr inLen outPtr outLenPtr ol0 : BitVec 64)
    (hs : SSL_HANDSHAKE) (st : SrvPureState) (inBs hsBufBs trBuf : List UInt8) (outCap : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop where
  hd0 : hs.dead = 0#8
  hst255 : hs.state ≠ 255#32
  hdone : hs.state ≠ 14#32
  hInNN : inPtr ≠ 0#64
  hOutNN : outPtr ≠ 0#64
  hGe5 : 5 ≤ inLen.toNat
  hHsV : HsPtrValid hsPtr
  hVtab : HsAeadVtablesRo ro m hs
  hNullRes : tlsBothNullReserved ro m
  hDead : st.dead = false
  hMatch : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st
  hMethRo : SrvProtocolMethodRo ro hs.method
  hEvpAead : EvpAeadRo ro
  hInLen : inBs.length = inLen.toNat
  hHbCap : st.hsBufEnabled = true → st.hsBufCap + 32 < 2 ^ 64
  hLenNN : outLenPtr ≠ 0#64
  hOutCap : 30 ≤ outCap ∧ outCap ≤ 2 ^ 64
  hOut6 : hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧
    hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64
  hm : (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
    region outPtr outCap ⋆ cell64 outLenPtr ol0 ⋆ R) m
  hInBr : TrFrameBytesReadable ro m R inPtr inBs
  hDisj : m.inter ro.mem = ∅
  hb0Ne : inBs.getD 0 0 ≠ 20
  hW0 : hs.work_buf = 0#64 → min inLen.toNat 16384 ≤ outCap
  hW1 : hs.work_buf ≠ 0#64 → min inLen.toNat 16384 ≤ srvWlim hs
  hReadFin : SrvReadFinPre st

private theorem fin_step_alert_exit3 {ro hsPtr outPtr outLenPtr pCtype pDec pAbuf hs hs' hsBufBs
    trBuf' outCap abufPred R m} {Q done0 done1 : Post [i32]} {res : SrvStepRes}
    (hD : m.inter ro.mem = ∅) (hAbufToReg : ∀ m0, abufPred m0 → region pAbuf 4 m0)
    (hInst : SrvHsInstallPreserved hs' hs) (hVt : HsAeadVtablesRo ro m hs')
    (hMatch : SrvHsMatchesPure ro hsPtr hs' hsBufBs trBuf' res.st)
    (hm : (Eq (hs'.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
      SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆
      region pCtype 1 ⋆ region pDec 8 ⋆ abufPred ⋆ R) m)
    (hd1 : ∀ mA, (∃ mB, (Eq mB ⋆ region pDec 8) mA ∧ done0 (res.rc, ()) mB) → done1 (res.rc, ()) mA)
    (hd0 : ∀ mB, (∃ mC, (Eq mC ⋆ region pCtype 1) mB ∧ Q (res.rc, ()) mC) → done0 (res.rc, ()) mB)
    (hSpec : FinPost ro hsPtr outPtr outLenPtr hs outCap R Q res) :
    ∃ mA, (Eq mA ⋆ region pAbuf 4) m ∧ done1 (res.rc, ()) mA := by
  obtain ⟨ma, mr, hu, hd, hma, hmr⟩ := sep_iff.mp (by fperm hm :
    (abufPred ⋆ (Eq (hs'.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
      SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ R)) m)
  refine stackalloc3_exit_disj hD (by fperm (sep_iff.mpr ⟨ma, mr, hu, hd, hAbufToReg ma hma, hmr⟩) :
    ((Eq (hs'.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
      SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) ⋆
      region pCtype 1 ⋆ region pDec 8 ⋆ region pAbuf 4) m)
    hd1 hd0 fun mC hDC hmC => hSpec hs' hsBufBs trBuf' mC hDC hInst
      (hsAeadVtablesRo_of_same_aead hVt rfl rfl hDC) hMatch hmC

private theorem fin_step_alert_proc_spec {ro hsPtr outPtr outLenPtr pCtype pDec pAbuf hs stOpen
    ptBs hsBufBs trBuf outCap abufPred R mB} {Q done0 done1 : Post [i32]} {X}
    (hHsV : HsPtrValid hsPtr) (hAbNN : pAbuf ≠ 0#64) (hOutNN : outPtr ≠ 0#64)
    (hLenNN : outLenPtr ≠ 0#64) (hOutCap : 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hPtLe : ptBs.length ≤ 16384) (hDeadO : stOpen.dead = false)
    (hMatchO : SrvHsMatchesPure ro hsPtr
      (hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))) hsBufBs trBuf stOpen)
    (hVtB : HsAeadVtablesRo ro mB
      (hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))))
    (hNRB : tlsBothNullReserved ro mB)
    (hOut6 : hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧
      hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64)
    (hDB : mB.inter ro.mem = ∅) (hAbufToReg : ∀ m0, abufPred m0 → region pAbuf 4 m0)
    (hAbBr : BitVec.ofNat 64 ptBs.length = 2#64 → BytesReadable ro mB pAbuf ptBs)
    (hmB : (Eq ((hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))).At hsPtr) ⋆
      SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆ region outPtr outCap ⋆
      cell64 outLenPtr 0#64 ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ abufPred ⋆ R) mB)
    (hDone1 : ∀ r mA, (∃ m1', (Eq m1' ⋆ region pDec 8) mA ∧ done0 r m1') → done1 r mA)
    (hDone0 : ∀ r m1', (∃ mC, (Eq mC ⋆ region pCtype 1) m1' ∧ Q r mC) → done0 r m1')
    (hSpec :
      let res := match srvAlertOutcomePure stOpen.warnAlertCount ptBs with
        | .warningUserCanceled nw => ⟨2#32, { stOpen with warnAlertCount := nw }, []⟩
        | .warningOverflow nw =>
          ⟨-10#32, srvFailEmitPure { stOpen with warnAlertCount := nw } 10#32 true,
           srvFailEmitBytesPure { stOpen with warnAlertCount := nw } 10#32 false⟩
        | .peerFatal pr pad =>
          ⟨-pad, srvFailPure { stOpen with peerAlertReceived := pr } pad, []⟩
        | .closeNotifyReject => ⟨-10#32, srvFailPure stOpen 10#32, []⟩
        | .failEmit al =>
          ⟨-al, srvFailEmitPure stOpen al true, srvFailEmitBytesPure stOpen al false⟩
      FinPost ro hsPtr outPtr outLenPtr hs outCap R Q res) :
    bsslTls13ProcessAlertSpec ro
      (hsPtr, pAbuf, BitVec.ofNat 64 ptBs.length, outPtr, outLenPtr, 0#8, ()) mB
      (fun r m' =>
        if r.1 = 0#32 then
          srvAlertOutcomePure stOpen.warnAlertCount ptBs = .closeNotifyReject ∧ m' = mB
        else ∃ mA, (Eq mA ⋆ region pAbuf 4) m' ∧ done1 r mA) X := by
  let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
  have hTrWf : TrBufWf hs1.transcript trBuf :=
    (hMatchO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hDeadO).2.1
  have hWrAead := hMatchO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAlEq : srvAlertOutcome hs1 ptBs = srvAlertOutcomePure stOpen.warnAlertCount ptBs := by
    unfold srvAlertOutcome; rw [hMatchO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  refine fin_process_alert_tr (hs := hs1) hHsV hAbNN hOutNN hLenNN
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptBs.length < 2 ^ 64)])
    hVtB hTrWf hWrAead hOutCap hNRB hOut6 hDB
    (F := SrvWorkMem hs hsBufBs ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ abufPred ⋆ R)
    (by fperm hmB) hAbBr ?_
  have hFailExit : ∀ (hsX : SSL_HANDSHAKE) (stX : SrvPureState) (al : BitVec 32) m3,
      hsX.transcript = hs1.transcript → SrvHsInstallPreserved hsX hs → -al ≠ 0#32 →
      SrvHsMatchesPure ro hsPtr hsX hsBufBs trBuf stX → m3.inter ro.mem = ∅ →
      (Eq ((hsAfterSrvFailEmit hsX al outPtr outLenPtr).At hsPtr) ⋆
        TrBufMem hs1.transcript (finTrBufWiped hs1.transcript trBuf) ⋆
        SrvFailEmitOutMem hsX al false (stOpen.wrAead?.map fun (c, k, _) => (c, k))
          outPtr outLenPtr outCap 0#64 ⋆
        SrvWorkMem hs hsBufBs ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ abufPred ⋆ R) m3 →
      stX.wrAead? = stOpen.wrAead? → FinPost ro hsPtr outPtr outLenPtr hs outCap R Q
        ⟨-al, srvFailEmitPure stX al true, srvFailEmitBytesPure stX al false⟩ →
      (if (-al) = 0#32 then
        srvAlertOutcomePure stOpen.warnAlertCount ptBs = .closeNotifyReject ∧ m3 = mB
       else ∃ mA, (Eq mA ⋆ region pAbuf 4) m3 ∧ done1 (-al, ()) mA) :=
    fun hsX stX al m3 hTrX hInstX halNe0 hMX hD3 hm3 hWrEq hSp => by
      rw [ite_eq_right halNe0]; rw [← hWrEq] at hm3
      have hm3O := srvOutSliceMem_of_failEmitOutMem hLenNN hMX (by fperm hm3)
      rw [ite_eq_left hOutNN] at hm3O
      have hM' := fin_matches_failEmit al hLenNN hMX
        (fin_trBufWf_failEmit (outPtr := outPtr) (outLenPtr := outLenPtr) (hTrX ▸ hTrWf))
      rw [show decide (outPtr ≠ 0#64) = true from decide_eq_true hOutNN, hTrX] at hM'
      exact fin_step_alert_exit3 hD3 hAbufToReg
        (srvHsInstallPreserved_failEmit hsX hs al _ _ hInstX)
        (hsAeadVtablesRo_failEmit_fs hsX al _ _) hM' (by fperm hm3O)
        (hDone1 (-al, ())) (hDone0 (-al, ())) hSp
  rw [← hAlEq] at hSpec
  cases hAl : srvAlertOutcome hs1 ptBs with
  | warningUserCanceled nw =>
    rw [hAl] at hSpec; dsimp only at hSpec; intro m3 hD3 hm3
    rw [ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 0#32)]
    have hm3O := fin_outSliceMem_nil (outPtr := outPtr) (outCap := outCap)
      (by rw [ite_eq_right hOutNN]; fperm hm3)
    exact fin_step_alert_exit3 (hs := hs) (hs' := hs1.set_warning_alert_count nw) hD3 hAbufToReg
      (srvHsInstallPreserved_refl hs) (hsAeadVtablesRo_of_same_aead hVtB rfl rfl hD3)
      (fin_matches_set_warn nw hMatchO) (by fperm hm3O)
      (hDone1 (2#32, ())) (hDone0 (2#32, ())) hSpec
  | warningOverflow nw =>
    rw [hAl] at hSpec; dsimp only at hSpec; intro m3 hD3 hm3
    exact hFailExit (hs1.set_warning_alert_count nw) { stOpen with warnAlertCount := nw } 10#32 m3
      rfl (srvHsInstallPreserved_refl hs) (by decide) (fin_matches_set_warn nw hMatchO) hD3
      (by fperm hm3) rfl hSpec
  | peerFatal pr pad =>
    rw [hAl] at hSpec; dsimp only at hSpec
    obtain ⟨_, hPadNe0⟩ := srvAlertOutcome_peerFatal_neg_fs hAl
    intro m3 hD3 hm3; rw [ite_eq_right hPadNe0]
    have hm3O := fin_outSliceMem_nil (outPtr := outPtr) (outCap := outCap)
      (by rw [ite_eq_right hOutNN]; fperm hm3)
    exact fin_step_alert_exit3 (hs := hs) (hs' := hsFailClosed (hs1.set_peer_alert_received pr) pad)
      hD3 hAbufToReg (srvHsInstallPreserved_refl hs) (hsAeadVtablesRo_failClosed_fs _ pad)
      (fin_matches_failClosed pad (fin_matches_set_peer_alert pr hMatchO)
        (fin_trBufWf_failClosed hTrWf (finTrBufWiped_len hTrWf)))
      (by fperm hm3O) (hDone1 (-pad, ())) (hDone0 (-pad, ())) hSpec
  | closeNotifyReject => rw [ite_eq_left rfl]; exact ⟨by rw [← hAlEq, hAl], rfl⟩
  | failEmit al =>
    rw [hAl] at hSpec; dsimp only at hSpec; intro m3 hD3 hm3
    exact hFailExit hs1 stOpen al m3 rfl (srvHsInstallPreserved_refl hs)
      (by rcases srvAlertOutcome_failEmit_cases_fs hAl with rfl | rfl <;> decide)
      hMatchO hD3 (by fperm hm3) rfl hSpec

private def finAlertErrPure (st : SrvPureState) (inBs : List UInt8) : SrvStepRes :=
  let failAl (al : BitVec 32) (st0 : SrvPureState) : SrvStepRes :=
    ⟨-al, srvFailEmitPure st0 al true, srvFailEmitBytesPure st0 al false⟩
  match srvOpenRecordPure st.rdAead? inBs with
  | .err al => failAl (al.toBitVec.setWidth 32) st
  | .ok ptBs ctype =>
    let stOpen := { st with rdAead? := st.rdAead?.map fun (c, k, s) => (c, k, s + 1#64) }
    if ctype = 21 then
      match srvAlertOutcomePure stOpen.warnAlertCount ptBs with
      | .warningUserCanceled nw => ⟨2#32, { stOpen with warnAlertCount := nw }, []⟩
      | .warningOverflow nw => failAl 10#32 { stOpen with warnAlertCount := nw }
      | .peerFatal pr pad => ⟨-pad, srvFailPure { stOpen with peerAlertReceived := pr } pad, []⟩
      | .closeNotifyReject => ⟨-10#32, srvFailPure stOpen 10#32, []⟩
      | .failEmit al => failAl al stOpen
    else failAl 10#32 stOpen

private def finCheckMsgPure (stR : SrvPureState) (msgBs : List UInt8) : SrvStepRes :=
  let failAl (al : BitVec 32) (st0 : SrvPureState) : SrvStepRes :=
    ⟨-al, srvFailEmitPure st0 al true, srvFailEmitBytesPure st0 al false⟩
  if msgBs.length < 4 then failAl 50#32 stR
  else if msgBs.getD 0 0 ≠ 20 then failAl 10#32 stR
  else
    let flen := (beU24 msgBs 1).toNat
    if 4 + flen < msgBs.length then failAl 10#32 { stR with hsHasUnprocessed := true }
    else if 4 + flen ≠ msgBs.length ∨ flen ≠ stR.hashLen then failAl 50#32 stR
    else srvFinVerifyPure stR msgBs true

private def finHsBufPure (stClr : SrvPureState) (ptBs : List UInt8) : SrvStepRes :=
  let failAl (al : BitVec 32) (st0 : SrvPureState) : SrvStepRes :=
    ⟨-al, srvFailEmitPure st0 al true, srvFailEmitBytesPure st0 al false⟩
  if ptBs.length > stClr.hsBufCap - stClr.hsBuf.length then failAl 47#32 stClr
  else
    let buf1 := stClr.hsBuf ++ ptBs
    if buf1.length < 4 then ⟨2#32, { stClr with hsBuf := buf1, hsHasUnprocessed := true }, []⟩
    else if buf1.getD 0 0 ≠ 20 then failAl 10#32 { stClr with hsBuf := [] }
    else
      let fml := (beU24 buf1 1).toNat
      if 4 + fml > stClr.hsBufCap then failAl 47#32 { stClr with hsBuf := [] }
      else if 4 + fml > buf1.length then
        ⟨2#32, { stClr with hsBuf := buf1, hsHasUnprocessed := true }, []⟩
      else finCheckMsgPure { stClr with hsBuf := [], hsHasUnprocessed := false } buf1

set_option maxHeartbeats 600000 in
private theorem fin_step_enc_alert_err_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hProcAlert : Γ.Has "bssl_tls13_process_alert" (bsslTls13ProcessAlertSpec ro))
    (hFailClosed : Γ.Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro))
    {hsPtr inPtr inLen outPtr outLenPtr ol0 hs st inBs hsBufBs trBuf outCap R m Q X}
    (hB : FinEncB ro hsPtr inPtr inLen outPtr outLenPtr ol0 hs st inBs hsBufBs trBuf outCap R m)
    (hNotHs : ∀ ptBs ctype, srvOpenRecordPure st.rdAead? inBs = .ok ptBs ctype → ctype ≠ 22)
    (hSpec : FinPost ro hsPtr outPtr outLenPtr hs outCap R Q (finAlertErrPure st inBs)) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  rcases hB with ⟨hd0, hst255, hdone, hInNN, hOutNN, hGe5, hHsV, hVtab, hNullRes, hDead, hMatch,
    _, _, hInLen, _, hLenNN, hOutCap, hOut6, hm, hInBr, hDisj, hb0Ne, hW0, hW1, _⟩
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body]
  let m1 := storeMem m i64 outLenPtr 0#64
  obtain ⟨hD1, hdom1, hm1', hLoadIn⟩ := fin_step_store_ol0 hInLen hInBr hDisj hm
  have hb0Bv : (inBs.getD 0 0).toBitVec ≠ 20#8 := fun h => hb0Ne (UInt8.toBitVec_inj.mp h)
  let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
  sym => fsteps_nogrp; ftactic =>
    rw [wpRoInd]; refine ⟨(inBs.getD 0 0).toBitVec, hLoadIn 0 (by omega) (by decide), ?_⟩
    sym => fstep; fstep; fstep; ftactic =>
      refine wp_group1_fs (fun xs m' => xs = (ptBuf, ()) ∧ m' = m1) (fun J hJ => by
        by_cases hw : hs.work_buf = 0#64 <;>
          (sym => fsteps_nogrp; tactic => exact ⟨by simp [ptBuf, hw], rfl⟩)) ?_
      · rintro ⟨x, ⟨⟩⟩ m_cur ⟨hx, hmcur⟩
        injection hx with hx; subst hx; dsimp only [m1] at hmcur; rw [← hmcur] at hm1' hD1 hdom1
        clear hmcur m1 hm hLoadIn
        sym => fsteps_nogrp; ftactic =>
          rename_i pCtype _ _ _ _ _ _ done0 hd0_s _ _ _ _ mC2 hmC2 _
            pDec _ _ _ _ _ _ done1 hd1_s _ _ _ mOpen hmOpen hDOpen
          obtain ⟨hmOpenAll, hNROpen, hPCtNN, hPDecNN⟩ :=
            fin_step_alloc2_open hdom1 hNullRes hDOpen hm1' hmC2 hmOpen
          have hDone0 : ∀ r m, (∃ mC, (Eq mC ⋆ region pCtype 1) m ∧ Q r mC) → done0 r m := hd0_s
          have hDone1 : ∀ r m, (∃ mB, (Eq mB ⋆ region pDec 8) m ∧ done0 r mB) → done1 r m := hd1_s
          rw [wpRoInd]; dsimp only [vals, Arg.val]
          have hDecZ : pDec + BitVec.signExtend 64 (0 : Val (Ty.bits 32)) *
              (8 : Val (Ty.bits 64)) = pDec := by simp
          have hCtZ : pCtype + BitVec.signExtend 64 (0 : Val (Ty.bits 32)) = pCtype := by simp
          rw [hDecZ, hCtZ]
          refine ⟨_, _, hOpen _ _ _ _ (fin_open_pure_spec_wrap hHsV hInNN hOutNN hPDecNN hPCtNN
            hGe5 hInLen hOutCap hMatch hW0 hW1 hInBr hDOpen hmOpenAll ?_),
            fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
          unfold finAlertErrPure at hSpec
          cases hOp : srvOpenRecordPure st.rdAead? inBs with
          | err al8 =>
            rw [hOp] at hSpec; dsimp only at hSpec; intro horc hEq32
            sym => fsteps_nogrp; ftactic =>
              rw [wpRoInd]; dsimp only [vals, Arg.val]; rw [hEq32]
              exact ⟨_, _, hFailEmit _ _ _ _ (fin_fail_emit2_spec (hs := hs) (hsX := hs) (stX := st)
                hHsV (srvHsInstallPreserved_refl hs)
                (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDOpen) hDead hMatch hOutNN
                hLenNN hOutCap hNROpen hOut6 hDOpen (by framecalc using hmOpenAll)
                hDone1 hDone0 hSpec), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
          | ok ptBs ctype =>
            rw [hOp] at hSpec; dsimp only at hSpec
            intro c rdKeys seq m2 hrd hle16k hltIn hNonEmp hD2 hNR2; dsimp only; intro hm2
            let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
            let stOpen := { st with rdAead? := st.rdAead?.map fun (c, k, s) => (c, k, s + 1#64) }
            have hMatch1 : SrvHsMatchesPure ro hsPtr hs1 hsBufBs trBuf stOpen :=
              fin_matches_set_read_seq hrd hMatch
            have hNR2' : tlsBothNullReserved ro m2 := hNR2 hNROpen
            have hLoadDec : loadVal (roLoadMem ro.mem m2) i64
                (pDec + BitVec.signExtend 64 (0 : Val (Ty.bits 32)) * (8 : Val (Ty.bits 64))) =
                some (BitVec.ofNat 64 ptBs.length) := by
              rw [hDecZ]; exact loadVal_roLoadMem_of_mem (loadVal_cell64 (by fperm hm2))
            have hLoadCt : loadVal (roLoadMem ro.mem m2) i8
                (pCtype + BitVec.signExtend 64 (0 : Val (Ty.bits 32))) = some ctype.toBitVec := by
              rw [hCtZ]
              exact loadVal_roLoadMem_of_mem (loadVal_cell (t := i8) (by decide) (by fperm hm2))
            obtain ⟨hW0Pt, hW1Pt⟩ := fin_pt_bounds hle16k hltIn hW0 hW1
            by_cases hct21 : ctype = 21
            · subst hct21; rw [ite_eq_left rfl] at hSpec
              have hPos : 0 < ptBs.length := hNonEmp (Or.inl rfl)
              have hPtGt0 : 0 < (BitVec.ofNat 64 ptBs.length).toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptBs.length < 2 ^ 64)]
                exact hPos
              have hTrWf1 : TrBufWf hs1.transcript trBuf :=
                (hMatch1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  hDead).2.1
              have hPrepAbuf : ∀ (pAbuf : BitVec 64) mA0, mA0.inter ro.mem = ∅ →
                  (Eq m2 ⋆ bytes pAbuf (Int.toBytes 4 (0#32).toInt)) mA0 →
                  pAbuf ≠ 0#64 ∧ tlsBothNullReserved ro mA0 ∧
                  (Eq (hs1.At hsPtr) ⋆ Eq (ptBs.At ptBuf) ⋆
                    region (ptBuf + BitVec.ofNat 64 ptBs.length)
                      ((if hs.work_buf ≠ 0#64 then srvWlim hs else outCap) - ptBs.length) ⋆
                    (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
                     else SrvWorkMem hs hsBufBs) ⋆ TrBufMem hs.transcript trBuf ⋆
                    cell64 outLenPtr 0#64 ⋆ cell (t := i8) pCtype 21#8 ⋆
                    cell64 pDec (BitVec.ofNat 64 ptBs.length) ⋆ region pAbuf 4 ⋆ R) mA0 :=
                fun pAbuf mA0 hDA0 hmA0 => by
                  obtain ⟨_, _, huA, _, rfl, rfl⟩ := sep_iff.mp hmA0
                  have hReg : (region pAbuf 4 ⋆ Eq m2) mA0 := by
                    have h1 : (Eq m2 ⋆ region pAbuf 4) mA0 := by framecalc using hmA0
                    fperm h1
                  exact ⟨stackalloc_ne_zero_of_reserved hNR2' (by decide) hmA0
                      (inter_of_union_right (huA ▸ hDA0)),
                    tlsBothNullReserved_of_dom_eq hNR2' (dom_mono_of_sep_left hmA0),
                    by dsimp only [hs1]; fperm (sep_eq_rem_elim_ff hm2 hReg)⟩
              have hRunAlert : ∀ (pAbuf : BitVec 64) (abP : Mem 64 → Prop) (mB : Mem 64)
                  (done2 : Cont [i32]),
                  pAbuf ≠ 0#64 → mB.inter ro.mem = ∅ → tlsBothNullReserved ro mB →
                  (∀ m0, abP m0 → region pAbuf 4 m0) →
                  (BitVec.ofNat 64 ptBs.length = 2#64 → BytesReadable ro mB pAbuf ptBs) →
                  (Eq (hs1.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
                    region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ cell (t := i8) pCtype 21#8 ⋆
                    cell64 pDec (BitVec.ofNat 64 ptBs.length) ⋆ abP ⋆ R) mB →
                  (∀ r mA, (∃ m', (Eq m' ⋆ region pAbuf 4) mA ∧ done1 r m') → done2 r mA) →
                  wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region pAbuf 4) m_out ∧ done1 r m')
                    (fun f cs xs => X f cs xs ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ region pAbuf 4)
                    (.call "bssl_tls13_process_alert" (as := [i64, i64, i64, i64, i64, i8])
                      (bs := [i32])
                      (Arg.var hsPtr, Arg.var (pAbuf + BitVec.signExtend 64 (0 : Val (Ty.bits 32))),
                        Arg.var (BitVec.ofNat 64 ptBs.length), Arg.var outPtr, Arg.var outLenPtr,
                        Arg.var (BitVec.setWidth 8 (0 : BitVec 32)), ())
                      fun p =>
                        .let_ { sig := [i32, i32], code := OpCode.cmp .eq i32 .bool rfl,
                                args := (Arg.var p.fst, Arg.imm 0#32, ()) } fun eq0 =>
                        .jnz (Arg.var eq0.fst)
                          (.call "bssl_tls13_fail_closed" (as := [i64, i32]) (bs := [])
                            (Arg.var hsPtr, Arg.imm 10#32, ()) fun _ =>
                            .jump done2 (Arg.imm (-10#32), ()))
                          (.jump done2 (Arg.var p.fst, ()))) mB :=
                fun pAbuf abP mB done2 hAbNN hDB hNRB hAbToReg hAbBr hmB hd2_s => by
                  rw [wpRoInd]; dsimp only [vals, Arg.val]
                  rw [show pAbuf + BitVec.signExtend 64 (0 : Val (Ty.bits 32)) = pAbuf by simp]
                  have hVtB := fin_vtab_of_same_ctx (hs' := hs1) hVtab rfl rfl hDB
                  refine ⟨_, _, hProcAlert _ _ _ _ (fin_step_alert_proc_spec (stOpen := stOpen)
                    hHsV hAbNN hOutNN hLenNN hOutCap hle16k hDead hMatch1 hVtB hNRB hOut6 hDB
                    hAbToReg hAbBr (by framecalc using hmB) hDone1 hDone0 hSpec),
                    fun ⟨arc, ⟨⟩⟩ m3 hRes => ?_, fun _ _ _ _ hx => hx⟩
                  by_cases h0 : arc = 0#32
                  · subst h0; rw [ite_eq_left rfl] at hRes; rcases hRes with ⟨hcn, rfl⟩
                    rw [hcn] at hSpec; dsimp only at hSpec
                    sym => fsteps_nogrp; ftactic =>
                      rw [wpRoInd]; dsimp only [vals, Arg.val]
                      refine ⟨_, _, hFailClosed _ _ _ _ (fin_fail_closed_tr (hs := hs1) hHsV.1
                        hVtB hTrWf1 hDB (F := SrvWorkMem hs hsBufBs ⋆ region outPtr outCap ⋆
                          cell64 outLenPtr 0#64 ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ abP ⋆ R)
                        (by framecalc using hmB) fun m4 hD4 hm4 => ?_),
                        fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                      sym => fsteps_nogrp; tactic =>
                        have hm4O := fin_outSliceMem_nil (outPtr := outPtr) (outCap := outCap)
                          (by rw [ite_eq_right hOutNN]; fperm hm4)
                        exact fin_step_alert_exit3 (hs := hs) (hs' := hsFailClosed hs1 10#32)
                          (res := ⟨-10#32, srvFailPure stOpen 10#32, []⟩) hD4 hAbToReg
                          (srvHsInstallPreserved_refl hs) (hsAeadVtablesRo_failClosed_fs hs1 10#32)
                          (fin_matches_failClosed 10#32 hMatch1
                            (fin_trBufWf_failClosed hTrWf1 (finTrBufWiped_len hTrWf1)))
                          (by rw [show TrBufMem hs1.transcript
                                (finTrBufWiped hs1.transcript trBuf) =
                                TrBufMem hs.transcript (finTrBufWiped hs1.transcript trBuf)
                                from rfl] at hm4O
                              framecalc using hm4O)
                          (hDone1 (-10#32, ())) (hDone0 (-10#32, ())) hSpec
                  · rw [ite_eq_right h0] at hRes
                    sym => fsteps_nogrp; tactic => exact hRes
              by_cases hle4 : ptBs.length ≤ 4
              · have hBvLe4 : (BitVec.ofNat 64 ptBs.length).toNat ≤ 4 := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptBs.length < 2 ^ 64)]
                  exact hle4
                sym => fsteps_nogrp; ftactic =>
                  rename_i pAbuf _ _ _ _ _ _ done2 hd2_s mA0 hmA0 hDA0 _
                  obtain ⟨hAbNN, hNRA0, hmA0All⟩ := hPrepAbuf pAbuf mA0 hDA0 hmA0
                  rw [wpRoInd]; dsimp only [vals, Arg.val]
                  rw [show pAbuf + BitVec.signExtend 64 (0 : Val (Ty.bits 32)) = pAbuf by simp]
                  refine ⟨_, _, hMemcpy _ _ _ _ (fin_step_memcpy_abuf_spec hPos hle4 hDA0
                    (by framecalc using hmA0All) fun mA1 hDA1 hdomA1 hmA1 => ?_),
                    fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                  sym => fsteps_nogrp; ftactic =>
                    rw [wpRoInd]; dsimp only [vals, Arg.val]
                    refine ⟨_, _, hMemzero _ _ _ _ (fin_step_memzero_ptbuf_spec hOutCap.2 hle16k
                      hW0Pt hW1Pt hDA1 (by dsimp only; fperm hmA1) fun mB hDB hdomB hmB => ?_),
                      fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                    let abP : Mem 64 → Prop := Eq (ptBs.At pAbuf) ⋆
                      region (pAbuf + BitVec.ofNat 64 ptBs.length) (4 - ptBs.length)
                    have hAbToReg : ∀ m0, abP m0 → region pAbuf 4 m0 := fun m0 hm0 => by
                      rw [fin_split_region_n pAbuf (n := ptBs.length) hle4 (by decide)]
                      dsimp only [abP] at hm0; framecalc using hm0
                    have hAbBr : BitVec.ofNat 64 ptBs.length = 2#64 →
                        BytesReadable ro mB pAbuf ptBs := fun _ =>
                      Or.inl ⟨SrvWorkMem hs hsBufBs ⋆ region outPtr outCap ⋆
                        region (pAbuf + BitVec.ofNat 64 ptBs.length) (4 - ptBs.length) ⋆
                        Eq (hs1.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
                        cell64 outLenPtr 0#64 ⋆ cell (t := i8) pCtype 21#8 ⋆
                        cell64 pDec (BitVec.ofNat 64 ptBs.length) ⋆ R,
                        by dsimp only [hs1]; framecalc using hmB⟩
                    sym => fsteps_nogrp; ftactic =>
                      exact hRunAlert pAbuf abP mB done2 hAbNN hDB
                        (tlsBothNullReserved_of_dom_eq hNRA0 fun k hk => hdomB k (hdomA1 k hk))
                        hAbToReg hAbBr (by dsimp only [abP, hs1]; framecalc using hmB)
                        (fun r mA h => hd2_s r mA h)
              · have hBvGt4 : 4 < (BitVec.ofNat 64 ptBs.length).toNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptBs.length < 2 ^ 64)]; omega
                sym => fsteps_nogrp; ftactic =>
                  rename_i pAbuf _ _ _ _ _ _ done2 hd2_s mA0 hmA0 hDA0 _ _ _ _
                  obtain ⟨hAbNN, hNRA0, hmA0All⟩ := hPrepAbuf pAbuf mA0 hDA0 hmA0
                  rw [wpRoInd]; dsimp only [vals, Arg.val]
                  refine ⟨_, _, hMemzero _ _ _ _ (fin_step_memzero_ptbuf_spec hOutCap.2 hle16k
                    hW0Pt hW1Pt hDA0 (by dsimp only [hs1] at hmA0All ⊢; fperm hmA0All)
                    fun mB hDB hdomB hmB => ?_), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                  have hAbBr : BitVec.ofNat 64 ptBs.length = 2#64 →
                      BytesReadable ro mB pAbuf ptBs := fun h2 => by
                    exfalso; have := congrArg BitVec.toNat h2
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptBs.length < 2 ^ 64),
                      show (2#64 : BitVec 64).toNat = 2 from rfl] at this; omega
                  sym => fsteps_nogrp; ftactic =>
                    exact hRunAlert pAbuf (region pAbuf 4) mB done2 hAbNN hDB
                      (tlsBothNullReserved_of_dom_eq hNRA0 hdomB) (fun _ h => h) hAbBr
                      (by dsimp only [hs1]; fperm hmB) (fun r mA h => hd2_s r mA h)
            · rw [ite_eq_right hct21] at hSpec
              have hct21Bv : ctype.toBitVec ≠ 21#8 := fun h => hct21 (UInt8.toBitVec_inj.mp h)
              have hct22Bv : ctype.toBitVec ≠ 22#8 :=
                fun h => hNotHs ptBs ctype hOp (UInt8.toBitVec_inj.mp h)
              sym => fsteps_nogrp; ftactic =>
                rw [wpRoInd]; dsimp only [vals, Arg.val]
                refine ⟨_, _, hMemzero _ _ _ _ (fin_step_memzero_ptbuf_spec hOutCap.2 hle16k
                  hW0Pt hW1Pt hD2 (by dsimp only; fperm hm2) fun m3 hD3 hdom3 hm3 => ?_),
                  fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                sym => fsteps_nogrp; ftactic =>
                  rw [wpRoInd]; dsimp only [vals, Arg.val]
                  have hVt3 := fin_vtab_of_same_ctx (hs' := hs1) hVtab rfl rfl hD3
                  exact ⟨_, _, hFailEmit _ _ _ _ (fin_fail_emit2_spec (hs := hs) (hsX := hs1)
                    (stX := stOpen) hHsV (srvHsInstallPreserved_refl hs) hVt3 hDead hMatch1
                    hOutNN hLenNN hOutCap (tlsBothNullReserved_of_dom_eq hNR2' hdom3) hOut6 hD3
                    (by dsimp only [hs1]; framecalc using hm3) hDone1 hDone0 hSpec),
                    fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

private theorem hsBuf_take_append {hsBufBs buf0 ptBs : List UInt8}
    (hTk : hsBufBs.take buf0.length = buf0) (_hFit : buf0.length + ptBs.length ≤ hsBufBs.length) :
    let nb := hsBufBs.take buf0.length ++ (ptBs ++ hsBufBs.drop (buf0.length + ptBs.length))
    nb.take (buf0.length + ptBs.length) = buf0 ++ ptBs ∧
    (∀ i, i < buf0.length + ptBs.length → nb.getD i 0 = (buf0 ++ ptBs).getD i 0) ∧
    (4 ≤ buf0.length + ptBs.length →
      beU24 [nb.getD 1 0, nb.getD 2 0, nb.getD 3 0] 0 = beU24 (buf0 ++ ptBs) 1) := by
  dsimp only
  have h1 : (hsBufBs.take buf0.length ++ (ptBs ++ hsBufBs.drop (buf0.length + ptBs.length))).take
      (buf0.length + ptBs.length) = buf0 ++ ptBs := by
    rw [hTk, ← List.append_assoc, ← List.length_append, List.take_left]
  have h2 : ∀ i, i < buf0.length + ptBs.length →
      (hsBufBs.take buf0.length ++ (ptBs ++ hsBufBs.drop (buf0.length + ptBs.length))).getD i 0 =
        (buf0 ++ ptBs).getD i 0 := fun i hi => by
    simp only [List.getD]; rw [← h1, List.getElem?_take_of_lt hi]
  refine ⟨h1, h2, fun h4 => ?_⟩
  unfold beU24
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have e1 := h2 1 (by omega); have e2 := h2 2 (by omega); have e3 := h2 3 (by omega)
  simp only [List.getD] at e1 e2 e3; rw [e1, e2, e3]

set_option maxHeartbeats 600000 in
private theorem fin_step_enc_hs_buf_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hU24 : Γ.Has "fsm_u24" (fsmU24Spec ro))
    (hFinVerify : Γ.Has "srv_fin_verify_and_switch" (srvFinVerifyAndSwitchSpec ro))
    {hsPtr inPtr inLen outPtr outLenPtr ol0 hs st inBs hsBufBs trBuf ptBs0 outCap R m Q X}
    (hB : FinEncB ro hsPtr inPtr inLen outPtr outLenPtr ol0 hs st inBs hsBufBs trBuf outCap R m)
    (hHb : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64)
    (hOpenHs : srvOpenRecordPure st.rdAead? inBs = .ok ptBs0 22)
    (hSpec :
      let stOpen := { st with rdAead? := st.rdAead?.map fun (c, k, s) => (c, k, s + 1#64) }
      let stClr :=
        { stOpen with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 }
      FinPost ro hsPtr outPtr outLenPtr hs outCap R Q (finHsBufPure stClr ptBs0)) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  rcases hB with ⟨hd0, hst255, hdone, hInNN, hOutNN, hGe5, hHsV, hVtab, hNullRes, hDead, hMatch,
    hMethRo, hEvpAead, hInLen, hHbCap, hLenNN, hOutCap, hOut6, hm, hInBr, hDisj, hb0Ne, hW0, hW1,
    hReadFin⟩
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body]
  have hHbEn : st.hsBufEnabled = true := by
    rw [← hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact decide_eq_true hHb
  obtain ⟨hHbBsL, hCapEq, hLenEq, hLenLe, hHbTk⟩ :=
    hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hHbEn
  have hHbMax : hs.hs_buf_cap.toNat + 32 < 2 ^ 64 := by rw [hCapEq]; exact hHbCap hHbEn
  let m1 := storeMem m i64 outLenPtr 0#64
  obtain ⟨hD1, hdom1, hm1', hLoadIn⟩ := fin_step_store_ol0 hInLen hInBr hDisj hm
  have hb0Bv : (inBs.getD 0 0).toBitVec ≠ 20#8 := fun h => hb0Ne (UInt8.toBitVec_inj.mp h)
  let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
  sym => fsteps_nogrp; ftactic =>
    rw [wpRoInd]; refine ⟨(inBs.getD 0 0).toBitVec, hLoadIn 0 (by omega) (by decide), ?_⟩
    sym => fstep; fstep; fstep; ftactic =>
      refine wp_group1_fs (fun xs m' => xs = (ptBuf, ()) ∧ m' = m1) (fun J hJ => by
        by_cases hw : hs.work_buf = 0#64 <;>
          (sym => fsteps_nogrp; tactic => exact ⟨by simp [ptBuf, hw], rfl⟩)) ?_
      · rintro ⟨x, ⟨⟩⟩ m_cur ⟨hx, hmcur⟩
        injection hx with hx; subst hx; dsimp only [m1] at hmcur; rw [← hmcur] at hm1' hD1 hdom1
        clear hmcur m1 hm hLoadIn
        sym => fsteps_nogrp; ftactic =>
          rename_i pCtype _ _ _ _ _ _ done0 hd0_s _ _ _ _ mC2 hmC2 _
            pDec _ _ _ _ _ _ done1 hd1_s _ _ _ mOpen hmOpen hDOpen
          obtain ⟨hmOpenAll, hNROpen, hPCtNN, hPDecNN⟩ :=
            fin_step_alloc2_open hdom1 hNullRes hDOpen hm1' hmC2 hmOpen
          have hDone0 : ∀ r m, (∃ mC, (Eq mC ⋆ region pCtype 1) m ∧ Q r mC) → done0 r m := hd0_s
          have hDone1 : ∀ r m, (∃ mB, (Eq mB ⋆ region pDec 8) m ∧ done0 r mB) → done1 r m := hd1_s
          rw [wpRoInd]; dsimp only [vals, Arg.val]
          rw [show pDec + BitVec.signExtend 64 (0 : Val (Ty.bits 32)) *
                (8 : Val (Ty.bits 64)) = pDec by simp,
              show pCtype + BitVec.signExtend 64 (0 : Val (Ty.bits 32)) = pCtype by simp]
          refine ⟨_, _, hOpen _ _ _ _ (fin_open_pure_spec_wrap hHsV hInNN hOutNN hPDecNN hPCtNN
            hGe5 hInLen hOutCap hMatch hW0 hW1 hInBr hDOpen hmOpenAll ?_),
            fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
          rw [hOpenHs]
          intro c rdKeys seq m2 hrd hle16k hltIn hNonEmp hD2 hNR2; dsimp only; intro hm2
          obtain ⟨hW0Pt, hW1Pt⟩ := fin_pt_bounds hle16k hltIn hW0 hW1
          have hNR2' : tlsBothNullReserved ro m2 := hNR2 hNROpen
          let stOpen := { st with rdAead? := st.rdAead?.map fun (c, k, s) => (c, k, s + 1#64) }
          let stClr :=
            { stOpen with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 }
          have hMatch1 : SrvHsMatchesPure ro hsPtr
              (hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64)))
              hsBufBs trBuf stOpen := fin_matches_set_read_seq hrd hMatch
          generalize hhs1 :
            hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64)) = hs1 at hm2 hMatch1
          have hHs1F : hs1.hs_buf = hs.hs_buf ∧ hs1.hs_buf_cap = hs.hs_buf_cap ∧
              hs1.hs_buf_len = hs.hs_buf_len := by rw [← hhs1]; exact ⟨rfl, rfl, rfl⟩
          have hHb1 : hs1.hs_buf ≠ 0#64 ∧ hs1.hs_buf_cap ≠ 0#64 := by
            rw [hHs1F.1, hHs1F.2.1]; exact hHb
          obtain ⟨m_r2, hm2_hs, hfr2⟩ := sep_eq_rem_intro_ff
            (by fperm hm2 : ((Eq (hs1.At hsPtr) ⋆ cell (t := i8) pCtype 22#8 ⋆
                cell64 pDec (BitVec.ofNat 64 ptBs0.length)) ⋆
              (Eq (ptBs0.At ptBuf) ⋆
                region (ptBuf + BitVec.ofNat 64 ptBs0.length)
                  ((if hs.work_buf ≠ 0#64 then srvWlim hs else outCap) - ptBs0.length) ⋆
                (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
                 else SrvWorkMem hs hsBufBs) ⋆
                TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr 0#64 ⋆ R)) m2)
          clear hm2 hmOpenAll hmOpen hmC2 hm1'
          have hHbCapPos : 0 < hs1.hs_buf_cap.toNat := by
            rw [hHs1F.2.1]; by_cases hz : hs.hs_buf_cap.toNat = 0
            · exact absurd (BitVec.eq_of_toNat_eq hz) hHb.2
            · omega
          dsimp only at hSpec; unfold finHsBufPure at hSpec
          by_cases hOv : hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < ptBs0.length
          · rw [ite_eq_left
              (by change ptBs0.length > st.hsBufCap - st.hsBuf.length; omega)] at hSpec
            have hSubLt : (hs1.hs_buf_cap - hs1.hs_buf_len).toNat <
                (BitVec.ofNat 64 ptBs0.length).toNat := by
              rw [hHs1F.2.1, hHs1F.2.2, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptBs0.length < 2 ^ 64)]; exact hOv
            sym => fsteps_nogrp; ftactic =>
              rename_i m3 hm3 hD3 _ _
              have hdom23 := fin_step_hs_dom_eq hD2 hm2_hs (by fperm hm3)
              generalize hhs2 : ((hs1.set_empty_record_count 0#8).set_warning_alert_count
                0#8).set_consec_ccs_count 0#8 = hs2 at hm3
              have hm3Rej := ptBuf_rejoin_region hOutCap.2 rfl hW0Pt hW1Pt
                (by fperm (sep_eq_rem_elim_ff hfr2 (by fperm hm3)))
              have hM2 : SrvHsMatchesPure ro hsPtr hs2 hsBufBs trBuf stClr := by
                rw [← hhs2]; exact fin_matches_clr_counts hMatch1
              rw [wpRoInd]; dsimp only [vals, Arg.val]
              exact ⟨_, _, hFailEmit _ _ _ _ (fin_fail_emit2_spec (hs := hs) (hsX := hs2)
                (stX := stClr) hHsV (by rw [← hhs2, ← hhs1]; exact srvHsInstallPreserved_refl hs)
                (fin_vtab_of_same_ctx hVtab (by rw [← hhs2, ← hhs1]; rfl)
                  (by rw [← hhs2, ← hhs1]; rfl) hD3)
                hDead hM2 hOutNN hLenNN hOutCap (tlsBothNullReserved_of_dom_eq hNR2' hdom23)
                (by rw [← hhs2, ← hhs1]; exact hOut6) hD3 (by framecalc using hm3Rej)
                hDone1 hDone0 hSpec), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
          · have hFit : ptBs0.length ≤ hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat := by omega
            rw [ite_eq_right
              (by change ¬ ptBs0.length > st.hsBufCap - st.hsBuf.length; omega)] at hSpec
            have hSubGe : (BitVec.ofNat 64 ptBs0.length).toNat ≤
                (hs1.hs_buf_cap - hs1.hs_buf_len).toNat := by
              rw [hHs1F.2.1, hHs1F.2.2, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptBs0.length < 2 ^ 64)]; exact hFit
            sym => fsteps_nogrp; ftactic =>
              rename_i m3 hm3 hD3 _ _
              have hdom23 := fin_step_hs_dom_eq hD2 hm2_hs (by fperm hm3)
              generalize hhs2 : ((hs1.set_empty_record_count 0#8).set_warning_alert_count
                0#8).set_consec_ccs_count 0#8 = hs2 at hm3
              have hHs2F : hs2.hs_buf = hs.hs_buf ∧ hs2.hs_buf_cap = hs.hs_buf_cap ∧
                  hs2.hs_buf_len = hs.hs_buf_len := by rw [← hhs2, ← hhs1]; exact ⟨rfl, rfl, rfl⟩
              have hM2 : SrvHsMatchesPure ro hsPtr hs2 hsBufBs trBuf stClr := by
                rw [← hhs2]; exact fin_matches_clr_counts hMatch1
              have hm3All := sep_eq_rem_elim_ff hfr2 (by fperm hm3)
              rw [wpRoInd]; dsimp only [vals, Arg.val]; rw [hHs1F.1, hHs1F.2.2]
              refine ⟨_, _, hMemcpy _ _ _ _ (fin_step_hs_buf_append_spec hOutCap.2 hle16k
                hW0Pt hW1Pt hHb ⟨hHbBsL, by omega, hHbMax⟩ hFit hD3 (by dsimp only; fperm hm3All)
                fun hsBufBs' m4 hLen' hBufEq hD4 hdom34 hm4 => ?_),
                fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
              let newLen := hs.hs_buf_len + BitVec.ofNat 64 ptBs0.length
              have hNewLenEq : hs2.hs_buf_len + BitVec.ofNat 64 ptBs0.length = newLen := by
                rw [hHs2F.2.2]
              have hNewLenNat : newLen.toNat = hs.hs_buf_len.toNat + ptBs0.length := by
                simp only [newLen, BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : ptBs0.length < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : hs.hs_buf_len.toNat + ptBs0.length < 2 ^ 64)]
              have hBuf1L : (st.hsBuf ++ ptBs0).length = newLen.toNat := by
                rw [List.length_append]; omega
              obtain ⟨hNbTk, hNbGet, hNbU24⟩ := hsBuf_take_append (ptBs := ptBs0) hHbTk (by omega)
              rw [← hLenEq] at hNbTk hNbGet hNbU24; rw [← hBufEq] at hNbTk hNbGet hNbU24
              have hNR4 := tlsBothNullReserved_of_dom_eq hNR2' fun k hk => hdom34 k (hdom23 k hk)
              obtain ⟨m_r4, hm4_hs, hfr4⟩ := sep_eq_rem_intro_ff
                (by fperm hm4 : (Eq (hs2.At hsPtr) ⋆
                  (SrvWorkMem hs hsBufBs' ⋆ region outPtr outCap ⋆ TrBufMem hs.transcript trBuf ⋆
                    cell64 outLenPtr 0#64 ⋆ cell (t := i8) pCtype 22#8 ⋆
                    cell64 pDec (BitVec.ofNat 64 ptBs0.length) ⋆ R)) m4)
              clear hm4
              have hNeed2 : ∀ mN, mN.inter ro.mem = ∅ →
                  (Eq (((hs2.set_hs_buf_len newLen).set_hs_has_unprocessed 1#8).At hsPtr) ⋆
                    Eq m_r4) mN → FinPost ro hsPtr outPtr outLenPtr hs outCap R Q
                    ⟨2#32, { stClr with hsBuf := st.hsBuf ++ ptBs0, hsHasUnprocessed := true },
                      []⟩ →
                  ∃ mB, (Eq mB ⋆ region pDec 8) mN ∧ done0 (2#32, ()) mB := fun mN hDN hmN hSp => by
                have hmNAll := sep_eq_rem_elim_ff hfr4 hmN
                have hmNO : (SrvOutSliceMem outPtr outLenPtr outCap [] ⋆
                    (Eq (((hs2.set_hs_buf_len newLen).set_hs_has_unprocessed 1#8).At hsPtr) ⋆
                    SrvWorkMem hs hsBufBs' ⋆ TrBufMem hs.transcript trBuf ⋆
                    region pCtype 1 ⋆ region pDec 8 ⋆ R)) mN :=
                  fin_outSliceMem_nil (by rw [ite_eq_right hOutNN]; framecalc using hmNAll)
                refine stackalloc2_exit_disj hDN (by fperm hmNO :
                  ((Eq (((hs2.set_hs_buf_len newLen).set_hs_has_unprocessed 1#8).At hsPtr) ⋆
                    SrvWorkMem hs hsBufBs' ⋆ TrBufMem hs.transcript trBuf ⋆
                    SrvOutSliceMem outPtr outLenPtr outCap [] ⋆ R) ⋆
                    region pCtype 1 ⋆ region pDec 8) mN) (hDone0 (2#32, ())) fun mC hDC hmC =>
                  hSp _ hsBufBs' trBuf mC hDC
                    (by rw [← hhs2, ← hhs1]; exact srvHsInstallPreserved_refl hs)
                    (fin_vtab_of_same_ctx hVtab (by rw [← hhs2, ← hhs1]; rfl)
                      (by rw [← hhs2, ← hhs1]; rfl) hDC)
                    (fin_matches_hs_buf_upd (hsBufBs' := hsBufBs') (buf' := st.hsBuf ++ ptBs0)
                      (newLen := newLen) (unp := 1#8) (unpB := true) rfl
                      (fun _ => ⟨by rw [hHs2F.2.1]; exact hLen', by rw [hHs2F.2.1]; exact hCapEq,
                        hBuf1L.symm, by change (st.hsBuf ++ ptBs0).length ≤ st.hsBufCap
                                        rw [List.length_append]; omega,
                        by rw [List.length_append, ← hLenEq]; exact hNbTk⟩) hM2) hmC
              have hFailReset : ∀ (al : BitVec 32) mF, mF.inter ro.mem = ∅ →
                  (∀ k, k ∈ m4 → k ∈ mF) →
                  (Eq (((hs2.set_hs_buf_len newLen).set_hs_buf_len 0#64).At hsPtr) ⋆ Eq m_r4) mF →
                  FinPost ro hsPtr outPtr outLenPtr hs outCap R Q
                    ⟨-al, srvFailEmitPure { stClr with hsBuf := [] } al true,
                     srvFailEmitBytesPure { stClr with hsBuf := [] } al false⟩ →
                  bsslTls13FailEmitSpec ro
                    (hsPtr, al, outPtr, outLenPtr, BitVec.setWidth 8 (0 : BitVec 32), ()) mF
                    (fun r m' => done1 r m')
                    (fun f cs xs => X f cs xs ⋆ region pCtype 1 ⋆ region pDec 8) :=
                fun al mF hDF hdom4F hmF hSp => by
                  have hmFAll := sep_eq_rem_elim_ff hfr4 hmF
                  rw [show (hs2.set_hs_buf_len newLen).set_hs_buf_len 0#64 =
                    hs2.set_hs_buf_len 0#64 by cases hs2; rfl] at hmFAll
                  exact fin_fail_emit2_spec (hs := hs) (hsX := hs2.set_hs_buf_len 0#64)
                    (stX := { stClr with hsBuf := [] }) hHsV
                    (by rw [← hhs2, ← hhs1]; exact srvHsInstallPreserved_refl hs)
                    (fin_vtab_of_same_ctx hVtab (by rw [← hhs2, ← hhs1]; rfl)
                      (by rw [← hhs2, ← hhs1]; rfl) hDF) hDead
                    (fin_matches_hs_buf_zero (hsBufBs' := hsBufBs')
                      (fun _ => by rw [hHs2F.2.1]; exact hLen') hM2)
                    hOutNN hLenNN hOutCap (tlsBothNullReserved_of_dom_eq hNR4 hdom4F)
                    (by rw [← hhs2, ← hhs1]; exact hOut6) hDF (by framecalc using hmFAll)
                    hDone1 hDone0 hSp
              dsimp only at hSpec
              by_cases hLt4 : newLen.toNat < 4
              · rw [ite_eq_left (by change (st.hsBuf ++ ptBs0).length < 4; omega)] at hSpec
                have hLt4' : (hs2.hs_buf_len + BitVec.ofNat 64 ptBs0.length).toNat < 4 :=
                  hNewLenEq ▸ hLt4
                sym => fsteps_nogrp; tactic =>
                  rename_i m5 hm5 hD5; rw [hNewLenEq] at hm5; exact hNeed2 m5 hD5 hm5 hSpec
              · have hGe4 : 4 ≤ newLen.toNat := by omega
                rw [ite_eq_right (by change ¬ (st.hsBuf ++ ptBs0).length < 4; omega)] at hSpec
                have hGe4' : 4 ≤ (hs2.hs_buf_len + BitVec.ofNat 64 ptBs0.length).toNat :=
                  hNewLenEq ▸ hGe4
                have hBrHbOf : ∀ (hsX : SSL_HANDSHAKE) mX, (Eq (hsX.At hsPtr) ⋆ Eq m_r4) mX →
                    BytesReadable ro mX hs.hs_buf hsBufBs' := fun _ _ hmX => by
                  have hX := sep_eq_rem_elim_ff hfr4 hmX
                  unfold SrvWorkMem HsBufMem at hX; rw [ite_eq_left hHb] at hX
                  exact Or.inl ⟨_, by fperm hX⟩
                have hLoadHb0Of : ∀ (hsX : SSL_HANDSHAKE) mX, (Eq (hsX.At hsPtr) ⋆ Eq m_r4) mX →
                    loadVal (roLoadMem ro.mem mX) i8
                      (hs.hs_buf + BitVec.signExtend 64 (0 : Val (Ty.bits 32))) =
                      some (hsBufBs'.getD 0 0).toBitVec := fun hsX mX hmX => by
                  rw [show BitVec.signExtend 64 (0 : Val (Ty.bits 32)) = 0#64 by decide]
                  simpa [List.getD, List.getElem?_eq_getElem (by omega : 0 < hsBufBs'.length)] using
                    load_byte_readable (off := 0) (by omega) (by omega) (hBrHbOf hsX mX hmX)
                sym => fsteps_nogrp; ftactic =>
                  rename_i m5 hm5 hD5
                  have hdom45 := (sep_replace_hs_ro_disj hD4 hm4_hs hm5).2
                  rw [hNewLenEq] at hm5; generalize hhs3 : hs2.set_hs_buf_len newLen = hs3 at hm5
                  have hHs3F : hs3.hs_buf = hs.hs_buf ∧ hs3.hs_buf_cap = hs.hs_buf_cap ∧
                      hs3.hs_buf_len = newLen := by
                    rw [← hhs3, ← hhs2, ← hhs1]; exact ⟨rfl, rfl, rfl⟩
                  rw [wpRoInd, hHs2F.1]
                  refine ⟨(hsBufBs'.getD 0 0).toBitVec, hLoadHb0Of hs3 m5 hm5, ?_⟩
                  have hGet0 := hNbGet 0 (by omega)
                  by_cases hb20 : hsBufBs'.getD 0 0 ≠ 20
                  · rw [ite_eq_left
                      (by change (st.hsBuf ++ ptBs0).getD 0 0 ≠ 20; rwa [← hGet0])] at hSpec
                    have hb20Bv : (hsBufBs'.getD 0 0).toBitVec ≠ 20#8 :=
                      fun h => hb20 (UInt8.toBitVec_inj.mp h)
                    sym => fsteps_nogrp; ftactic =>
                      rename_i m6 hm6 hD6
                      have hdom56 := (sep_replace_hs_ro_disj hD5 hm5 hm6).2
                      rw [← hhs3] at hm6; rw [wpRoInd]; dsimp only [vals, Arg.val]
                      exact ⟨_, _, hFailEmit _ _ _ _ (hFailReset 10#32 m6 hD6
                        (fun k hk => hdom56 k (hdom45 k hk)) hm6 hSpec),
                        fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                  · have hb20Eq : hsBufBs'.getD 0 0 = 20 := Classical.not_not.mp hb20
                    rw [ite_eq_right
                      (by change ¬ (st.hsBuf ++ ptBs0).getD 0 0 ≠ 20; rw [← hGet0]; exact hb20)]
                      at hSpec
                    rw [show (hsBufBs'.getD 0 0).toBitVec = 20#8 by rw [hb20Eq]; rfl]
                    sym => fsteps_nogrp; ftactic =>
                      rw [wpRoInd]; dsimp only [vals, Arg.val]
                      rw [hHs3F.1,
                        show BitVec.signExtend 64 (1 : Val (Ty.bits 32)) = 1#64 by decide]
                      refine ⟨_, _, hU24 _ _ _ _ ⟨hsBufBs'.getD 1 0, hsBufBs'.getD 2 0,
                        hsBufBs'.getD 3 0, bytesReadable_of_three (off := 1) (by omega) (by omega)
                          (hBrHbOf hs3 m5 hm5), ?_⟩, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                      let fml32 := beU24 [hsBufBs'.getD 1 0, hsBufBs'.getD 2 0, hsBufBs'.getD 3 0] 0
                      have hFmlEq : fml32 = beU24 (st.hsBuf ++ ptBs0) 1 := hNbU24 (by omega)
                      have hFmlLt : fml32.toNat < 2 ^ 24 := beU24_toNat_lt _ _ _
                      have h4FmlNat : (4#64 + BitVec.setWidth 64 fml32).toNat =
                          4 + fml32.toNat := by
                        rw [BitVec.toNat_add, bv_zext_toNat (by decide),
                          show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
                      by_cases hGtCap : hs.hs_buf_cap.toNat < 4 + fml32.toNat
                      · rw [ite_eq_left (by
                          change 4 + (beU24 (st.hsBuf ++ ptBs0) 1).toNat > st.hsBufCap
                          rw [← hFmlEq]; omega)] at hSpec
                        have hGtCap3 : hs3.hs_buf_cap.toNat < 4 + fml32.toNat := hHs3F.2.1 ▸ hGtCap
                        sym => fsteps_nogrp; ftactic =>
                          rename_i m6 hm6 hD6
                          have hdom56 := (sep_replace_hs_ro_disj hD5 hm5 hm6).2
                          rw [← hhs3] at hm6; rw [wpRoInd]; dsimp only [vals, Arg.val]
                          exact ⟨_, _, hFailEmit _ _ _ _ (hFailReset 47#32 m6 hD6
                            (fun k hk => hdom56 k (hdom45 k hk)) hm6 hSpec),
                            fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                      · rw [ite_eq_right (by change ¬ 4 + (beU24 (st.hsBuf ++ ptBs0) 1).toNat >
                                               st.hsBufCap; rw [← hFmlEq]; omega)] at hSpec
                        have hLeCap3 : 4 + fml32.toNat ≤ hs3.hs_buf_cap.toNat := by
                          rw [hHs3F.2.1]; omega
                        by_cases hGtLen : newLen.toNat < 4 + fml32.toNat
                        · rw [ite_eq_left (by change 4 + (beU24 (st.hsBuf ++ ptBs0) 1).toNat >
                                                (st.hsBuf ++ ptBs0).length; rw [← hFmlEq]; omega)]
                            at hSpec
                          have hGtLen3 : hs3.hs_buf_len.toNat < 4 + fml32.toNat :=
                            hHs3F.2.2 ▸ hGtLen
                          sym => fsteps_nogrp; tactic =>
                            rename_i m6 hm6 hD6; rw [← hhs3] at hm6; exact hNeed2 m6 hD6 hm6 hSpec
                        · rw [ite_eq_right (by change ¬ 4 + (beU24 (st.hsBuf ++ ptBs0) 1).toNat >
                                                 (st.hsBuf ++ ptBs0).length; rw [← hFmlEq]; omega)]
                            at hSpec
                          have hLeLen3 : 4 + fml32.toNat ≤ hs3.hs_buf_len.toNat := by
                            rw [hHs3F.2.2]; omega
                          sym => fsteps_nogrp; ftactic =>
                            rename_i m6 hm6 hD6
                            have hdom56 := (sep_replace_hs_ro_disj hD5 hm5 hm6).2
                            generalize hhs4 :
                              (hs3.set_hs_buf_len 0#64).set_hs_has_unprocessed 0#8 = hs4 at hm6
                            have hHs4F : hs4.hash_len = hs.hash_len := by
                              rw [← hhs4, ← hhs3, ← hhs2, ← hhs1]; rfl
                            let stR := { stClr with hsBuf := [], hsHasUnprocessed := false }
                            have hM4 : SrvHsMatchesPure ro hsPtr hs4 hsBufBs' trBuf stR := by
                              rw [show hs4 = (hs2.set_hs_buf_len 0#64).set_hs_has_unprocessed 0#8 by
                                rw [← hhs4, ← hhs3]; cases hs2; rfl]
                              exact fin_matches_hs_buf_upd rfl
                                (fun _ => ⟨by rw [hHs2F.2.1]; exact hLen',
                                  by rw [hHs2F.2.1]; exact hCapEq, rfl, Nat.zero_le _, rfl⟩) hM2
                            have hVt6 := fin_vtab_of_same_ctx (hs' := hs4) hVtab
                              (by rw [← hhs4, ← hhs3, ← hhs2, ← hhs1]; rfl)
                              (by rw [← hhs4, ← hhs3, ← hhs2, ← hhs1]; rfl) hD6
                            have hNR6 :=
                              tlsBothNullReserved_of_dom_eq hNR4 fun k hk => hdom56 k (hdom45 k hk)
                            have hInst4 : SrvHsInstallPreserved hs4 hs := by
                              rw [← hhs4, ← hhs3, ← hhs2, ← hhs1]
                              exact srvHsInstallPreserved_refl hs
                            unfold finCheckMsgPure at hSpec
                            rw [ite_eq_right (by omega : ¬ (st.hsBuf ++ ptBs0).length < 4),
                              ite_eq_right (by rw [← hGet0]; exact hb20)] at hSpec
                            dsimp only at hSpec; rw [wpRoInd, hHs3F.1]
                            refine ⟨20#8, by rw [← show (hsBufBs'.getD 0 0).toBitVec = 20#8 by
                              rw [hb20Eq]; rfl]; exact hLoadHb0Of hs4 m6 hm6, ?_⟩
                            sym => fsteps_nogrp; ftactic =>
                              rw [wpRoInd]; dsimp only [vals, Arg.val]
                              rw [show BitVec.signExtend 64 (1 : Val (Ty.bits 32)) = 1#64 by decide]
                              refine ⟨_, _, hU24 _ _ _ _ ⟨hsBufBs'.getD 1 0, hsBufBs'.getD 2 0,
                                hsBufBs'.getD 3 0, bytesReadable_of_three (off := 1) (by omega)
                                  (by omega) (hBrHbOf hs4 m6 hm6), ?_⟩, fun _ _ hr => hr,
                                fun _ _ _ _ hx => hx⟩
                              by_cases hExtra : 4 + fml32.toNat < newLen.toNat
                              · rw [ite_eq_left (by rw [← hFmlEq]; omega)] at hSpec
                                have hExtra3 : 4 + fml32.toNat < hs3.hs_buf_len.toNat :=
                                  hHs3F.2.2 ▸ hExtra
                                sym => fsteps_nogrp; ftactic =>
                                  rename_i m7 hm7 hD7
                                  have hdom67 := (sep_replace_hs_ro_disj hD6 hm6 hm7).2
                                  have hm7All := sep_eq_rem_elim_ff hfr4 hm7
                                  rw [wpRoInd]; dsimp only [vals, Arg.val]
                                  exact ⟨_, _, hFailEmit _ _ _ _ (fin_fail_emit2_spec (hs := hs)
                                    (hsX := hs4.set_hs_has_unprocessed 1#8)
                                    (stX := { stR with hsHasUnprocessed := true }) hHsV hInst4
                                    (hsAeadVtablesRo_of_same_aead hVt6 rfl rfl hD7) hDead
                                    (fin_matches_set_unproc hM4) hOutNN hLenNN hOutCap
                                    (tlsBothNullReserved_of_dom_eq hNR6 hdom67)
                                    (by rw [← hhs4, ← hhs3, ← hhs2, ← hhs1]; exact hOut6)
                                    hD7 (by framecalc using hm7All) hDone1 hDone0 hSpec),
                                    fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                              · rw [ite_eq_right (by rw [← hFmlEq]; omega)] at hSpec
                                have hEqLen : 4 + fml32.toNat = newLen.toNat := by
                                  rw [hHs3F.2.2] at hLeLen3; omega
                                have hEqBv : 4#64 + BitVec.setWidth 64 fml32 = hs3.hs_buf_len :=
                                  hHs3F.2.2 ▸ BitVec.eq_of_toNat_eq (by rw [h4FmlNat, hEqLen])
                                have hHlSt : hs.hash_len.toNat = stR.hashLen :=
                                  hMatch.2.2.2.2.2.2.2.2.2.2.1
                                by_cases hBadH : fml32.toNat ≠ hs.hash_len.toNat
                                · rw [ite_eq_left
                                    (Or.inr (by rw [← hFmlEq, ← hHlSt]; exact hBadH))] at hSpec
                                  have hBadHBv : BitVec.setWidth 64 fml32 ≠
                                      BitVec.setWidth 64 hs4.hash_len := fun h => by
                                    rw [hHs4F] at h; apply hBadH; have := congrArg BitVec.toNat h
                                    rw [bv_zext_toNat (by decide),
                                      bv_zext_toNat (by decide)] at this; exact this
                                  sym => fsteps_nogrp; ftactic =>
                                    have hm6All := sep_eq_rem_elim_ff hfr4 hm6
                                    rw [wpRoInd]; dsimp only [vals, Arg.val]
                                    exact ⟨_, _, hFailEmit _ _ _ _ (fin_fail_emit2_spec (hs := hs)
                                      (hsX := hs4) (stX := stR) hHsV hInst4 hVt6 hDead hM4 hOutNN
                                      hLenNN hOutCap hNR6
                                      (by rw [← hhs4, ← hhs3, ← hhs2, ← hhs1]; exact hOut6) hD6
                                      (by framecalc using hm6All) hDone1 hDone0 hSpec),
                                      fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                                · have hHlenEq := Classical.not_not.mp hBadH
                                  rw [ite_eq_right (fun h => h.elim
                                    (fun h1 => by rw [← hFmlEq] at h1; omega)
                                    (fun h2 => by rw [← hFmlEq, ← hHlSt] at h2; exact h2 hHlenEq))]
                                    at hSpec
                                  have hHlenBv : BitVec.setWidth 64 fml32 =
                                      BitVec.setWidth 64 hs4.hash_len := by
                                    rw [hHs4F]; exact BitVec.eq_of_toNat_eq (by
                                      rw [bv_zext_toNat (by decide), bv_zext_toNat (by decide)]
                                      exact hHlenEq)
                                  sym => fsteps_nogrp; ftactic =>
                                    have hm6All := sep_eq_rem_elim_ff hfr4 hm6
                                    have hHbNeOut : hs.hs_buf ≠ outPtr := by
                                      unfold SrvWorkMem HsBufMem at hm6All
                                      rw [ite_eq_left hHb] at hm6All
                                      exact ptr_ne_of_sep_bytes_region (n := outCap)
                                        (by omega) (by omega)
                                        (by fperm hm6All : (Eq (hsBufBs'.At hs.hs_buf) ⋆
                                          region outPtr outCap ⋆ (Eq (hs4.At hsPtr) ⋆
                                            (if hs.work_buf = 0#64 then emp
                                             else region hs.work_buf (srvWlim hs)) ⋆
                                            TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr 0#64 ⋆
                                            cell (t := i8) pCtype 22#8 ⋆
                                            cell64 pDec (BitVec.ofNat 64 ptBs0.length) ⋆ R)) m6)
                                    rw [wpRoInd]; dsimp only [vals, Arg.val]; rw [hHs3F.2.2]
                                    refine ⟨_, _, hFinVerify _ _ _ _ (fin_verify_exit2_spec
                                      (hsM := hs4) (stR := stR) (msgBs := st.hsBuf ++ ptBs0) hHsV
                                      (by rw [← hhs4, ← hhs3, ← hhs2, ← hhs1]; exact hd0) hDead hVt6
                                      (by rw [← hhs4, ← hhs3, ← hhs2, ← hhs1]; exact hMethRo)
                                      hEvpAead hBuf1L hInst4 hM4 hReadFin hOutNN hLenNN hOutCap hNR6
                                      (by rw [← hhs4, ← hhs3, ← hhs2, ← hhs1]; exact hOut6) hD6
                                      (by rw [hHs4F]; omega)
                                      (W := SrvWorkMem hs hsBufBs' ⋆ region pCtype 1 ⋆
                                        region pDec 8 ⋆ R) (fun _ h => h)
                                      (Or.inr ⟨hHbNeOut, by framecalc using hm6All, fun mr hmr => by
                                        unfold SrvWorkMem HsBufMem at hmr
                                        rw [ite_eq_left hHb] at hmr
                                        have hsp : Eq (hsBufBs'.At hs.hs_buf) =
                                            (Eq ((st.hsBuf ++ ptBs0).At hs.hs_buf) ⋆
                                              Eq ((hsBufBs'.drop newLen.toNat).At
                                                (hs.hs_buf + BitVec.ofNat 64 newLen.toNat))) := by
                                          change bytes hs.hs_buf hsBufBs' = _
                                          rw [bytes_split_n hs.hs_buf hsBufBs' newLen.toNat
                                            (by omega) (by omega), hNewLenNat, hNbTk]; rfl
                                        rw [hsp] at hmr; exact ⟨_, by fperm hmr⟩⟩)
                                      hDone1 hDone0 hSpec), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

private theorem beU24_three_eq (bs : List UInt8) :
    beU24 [bs.getD 1 0, bs.getD 2 0, bs.getD 3 0] 0 = beU24 bs 1 := rfl

set_option maxHeartbeats 600000 in
private theorem fin_step_enc_hs_direct_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hU24 : Γ.Has "fsm_u24" (fsmU24Spec ro))
    (hFinVerify : Γ.Has "srv_fin_verify_and_switch" (srvFinVerifyAndSwitchSpec ro))
    {hsPtr inPtr inLen outPtr outLenPtr ol0 hs st inBs hsBufBs trBuf ptBs0 outCap R m Q X}
    (hB : FinEncB ro hsPtr inPtr inLen outPtr outLenPtr ol0 hs st inBs hsBufBs trBuf outCap R m)
    (hNoHb : ¬ (hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64))
    (hOpenHs : srvOpenRecordPure st.rdAead? inBs = .ok ptBs0 22)
    (hSpec :
      let stOpen := { st with rdAead? := st.rdAead?.map fun (c, k, s) => (c, k, s + 1#64) }
      let stClr :=
        { stOpen with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 }
      FinPost ro hsPtr outPtr outLenPtr hs outCap R Q (finCheckMsgPure stClr ptBs0)) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  rcases hB with ⟨hd0, hst255, hdone, hInNN, hOutNN, hGe5, hHsV, hVtab, hNullRes, hDead, hMatch,
    hMethRo, hEvpAead, hInLen, _, hLenNN, hOutCap, hOut6, hm, hInBr, hDisj, hb0Ne, hW0, hW1,
    hReadFin⟩
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body]
  let m1 := storeMem m i64 outLenPtr 0#64
  obtain ⟨hD1, hdom1, hm1', hLoadIn⟩ := fin_step_store_ol0 hInLen hInBr hDisj hm
  have hb0Bv : (inBs.getD 0 0).toBitVec ≠ 20#8 := fun h => hb0Ne (UInt8.toBitVec_inj.mp h)
  let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
  sym => fsteps_nogrp; ftactic =>
    rw [wpRoInd]; refine ⟨(inBs.getD 0 0).toBitVec, hLoadIn 0 (by omega) (by decide), ?_⟩
    sym => fstep; fstep; fstep; ftactic =>
      refine wp_group1_fs (fun xs m' => xs = (ptBuf, ()) ∧ m' = m1) (fun J hJ => by
        by_cases hw : hs.work_buf = 0#64 <;>
          (sym => fsteps_nogrp; tactic => exact ⟨by simp [ptBuf, hw], rfl⟩)) ?_
      · rintro ⟨x, ⟨⟩⟩ m_cur ⟨hx, hmcur⟩
        injection hx with hx; subst hx; dsimp only [m1] at hmcur; rw [← hmcur] at hm1' hD1 hdom1
        clear hmcur m1 hm hLoadIn
        sym => fsteps_nogrp; ftactic =>
          rename_i pCtype _ _ _ _ _ _ done0 hd0_s _ _ _ _ mC2 hmC2 _
            pDec _ _ _ _ _ _ done1 hd1_s _ _ _ mOpen hmOpen hDOpen
          obtain ⟨hmOpenAll, hNROpen, hPCtNN, hPDecNN⟩ :=
            fin_step_alloc2_open hdom1 hNullRes hDOpen hm1' hmC2 hmOpen
          have hDone0 : ∀ r m, (∃ mC, (Eq mC ⋆ region pCtype 1) m ∧ Q r mC) → done0 r m := hd0_s
          have hDone1 : ∀ r m, (∃ mB, (Eq mB ⋆ region pDec 8) m ∧ done0 r mB) → done1 r m := hd1_s
          rw [wpRoInd]; dsimp only [vals, Arg.val]
          rw [show pDec + BitVec.signExtend 64 (0 : Val (Ty.bits 32)) *
                (8 : Val (Ty.bits 64)) = pDec by simp,
              show pCtype + BitVec.signExtend 64 (0 : Val (Ty.bits 32)) = pCtype by simp]
          refine ⟨_, _, hOpen _ _ _ _ (fin_open_pure_spec_wrap hHsV hInNN hOutNN hPDecNN hPCtNN
            hGe5 hInLen hOutCap hMatch hW0 hW1 hInBr hDOpen hmOpenAll ?_),
            fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
          rw [hOpenHs]
          intro c rdKeys seq m2 hrd hle16k hltIn hNonEmp hD2 hNR2; dsimp only; intro hm2
          obtain ⟨hW0Pt, hW1Pt⟩ := fin_pt_bounds hle16k hltIn hW0 hW1
          have hNR2' : tlsBothNullReserved ro m2 := hNR2 hNROpen
          let stOpen := { st with rdAead? := st.rdAead?.map fun (c, k, s) => (c, k, s + 1#64) }
          let stClr :=
            { stOpen with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 }
          have hMatch1 : SrvHsMatchesPure ro hsPtr
              (hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64)))
              hsBufBs trBuf stOpen := fin_matches_set_read_seq hrd hMatch
          generalize hhs1 :
            hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64)) = hs1 at hm2 hMatch1
          have hHs1F : hs1.hs_buf = hs.hs_buf ∧ hs1.hs_buf_cap = hs.hs_buf_cap := by
            rw [← hhs1]; exact ⟨rfl, rfl⟩
          obtain ⟨m_r2, hm2_hs, hfr2⟩ := sep_eq_rem_intro_ff
            (by fperm hm2 : ((Eq (hs1.At hsPtr) ⋆ cell (t := i8) pCtype 22#8 ⋆
                cell64 pDec (BitVec.ofNat 64 ptBs0.length)) ⋆
              (Eq (ptBs0.At ptBuf) ⋆
                region (ptBuf + BitVec.ofNat 64 ptBs0.length)
                  ((if hs.work_buf ≠ 0#64 then srvWlim hs else outCap) - ptBs0.length) ⋆
                (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
                 else SrvWorkMem hs hsBufBs) ⋆
                TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr 0#64 ⋆ R)) m2)
          clear hm2 hmOpenAll hmOpen hmC2 hm1'
          let msgLen := BitVec.ofNat 64 ptBs0.length
          have hMsgLenNat : msgLen.toNat = ptBs0.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptBs0.length < 2 ^ 64)]
          have hHbOr1 : hs1.hs_buf = 0#64 ∨ (hs1.hs_buf ≠ 0#64 ∧ hs1.hs_buf_cap = 0#64) :=
            if h1 : hs.hs_buf = 0#64 then Or.inl (hHs1F.1.trans h1)
            else Or.inr ⟨hHs1F.1 ▸ h1,
              hHs1F.2.trans (Classical.not_not.mp fun h2 => hNoHb ⟨h1, h2⟩)⟩
          have hHlSt : hs.hash_len.toNat = st.hashLen := hMatch.2.2.2.2.2.2.2.2.2.2.1
          dsimp only at hSpec; unfold finCheckMsgPure at hSpec
          by_cases hLt4 : ptBs0.length < 4
          · rw [ite_eq_left hLt4] at hSpec
            rcases hHbOr1 with hHb0 | ⟨hHbNN, hHbC0⟩ <;>
              (sym => fsteps_nogrp; ftactic =>
                first | (rename_i m3 hm3 hD3 _ _; have _ : m3.inter ro.mem = ∅ := hD3)
                      | (rename_i m3 hm3 hD3 _; have _ : m3.inter ro.mem = ∅ := hD3)
                have hdom23 := fin_step_hs_dom_eq hD2 hm2_hs (by fperm hm3)
                generalize hhs2 : ((hs1.set_empty_record_count 0#8).set_warning_alert_count
                  0#8).set_consec_ccs_count 0#8 = hs2 at hm3
                have hM2 : SrvHsMatchesPure ro hsPtr hs2 hsBufBs trBuf stClr := by
                  rw [← hhs2]; exact fin_matches_clr_counts hMatch1
                have hm3Rej := ptBuf_rejoin_region hOutCap.2 rfl hW0Pt hW1Pt
                  (by fperm (sep_eq_rem_elim_ff hfr2 (by fperm hm3)))
                rw [wpRoInd]; dsimp only [vals, Arg.val]
                exact ⟨_, _, hFailEmit _ _ _ _ (fin_fail_emit2_spec (hs := hs) (hsX := hs2)
                  (stX := stClr) hHsV (by rw [← hhs2, ← hhs1]; exact srvHsInstallPreserved_refl hs)
                  (fin_vtab_of_same_ctx hVtab (by rw [← hhs2, ← hhs1]; rfl)
                    (by rw [← hhs2, ← hhs1]; rfl) hD3)
                  hDead hM2 hOutNN hLenNN hOutCap (tlsBothNullReserved_of_dom_eq hNR2' hdom23)
                  (by rw [← hhs2, ← hhs1]; exact hOut6) hD3 (by framecalc using hm3Rej)
                  hDone1 hDone0 hSpec), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩)
          · have hGe4 : 4 ≤ ptBs0.length := by omega
            rw [ite_eq_right hLt4] at hSpec
            rcases hHbOr1 with hHb0 | ⟨hHbNN, hHbC0⟩ <;>
              (sym => fsteps_nogrp; ftactic =>
                first | (rename_i m3 hm3 hD3 _ _; have _ : m3.inter ro.mem = ∅ := hD3)
                      | (rename_i m3 hm3 hD3 _; have _ : m3.inter ro.mem = ∅ := hD3)
                have hdom23 := fin_step_hs_dom_eq hD2 hm2_hs (by fperm hm3)
                generalize hhs2 : ((hs1.set_empty_record_count 0#8).set_warning_alert_count
                  0#8).set_consec_ccs_count 0#8 = hs2 at hm3
                have hHs2F : hs2.hash_len = hs.hash_len := by rw [← hhs2, ← hhs1]; rfl
                have hM2 : SrvHsMatchesPure ro hsPtr hs2 hsBufBs trBuf stClr := by
                  rw [← hhs2]; exact fin_matches_clr_counts hMatch1
                have hInst2 : SrvHsInstallPreserved hs2 hs := by
                  rw [← hhs2, ← hhs1]; exact srvHsInstallPreserved_refl hs
                have hVt3 := fin_vtab_of_same_ctx (hs' := hs2) hVtab
                  (by rw [← hhs2, ← hhs1]; rfl) (by rw [← hhs2, ← hhs1]; rfl) hD3
                have hNR3 := tlsBothNullReserved_of_dom_eq hNR2' hdom23
                have hFail3 : ∀ (al : BitVec 32), FinPost ro hsPtr outPtr outLenPtr hs outCap R Q
                      ⟨-al, srvFailEmitPure stClr al true, srvFailEmitBytesPure stClr al false⟩ →
                    bsslTls13FailEmitSpec ro
                      (hsPtr, al, outPtr, outLenPtr, BitVec.setWidth 8 (0 : BitVec 32), ()) m3
                      (fun r m' => done1 r m')
                      (fun f cs xs => X f cs xs ⋆ region pCtype 1 ⋆ region pDec 8) := fun al hSp =>
                  fin_fail_emit2_spec (hs := hs) (hsX := hs2) (stX := stClr) hHsV hInst2 hVt3 hDead
                    hM2 hOutNN hLenNN hOutCap hNR3 (by rw [← hhs2, ← hhs1]; exact hOut6) hD3
                    (by have h := ptBuf_rejoin_region hOutCap.2 rfl hW0Pt hW1Pt
                          (by fperm (sep_eq_rem_elim_ff hfr2 (by fperm hm3)))
                        framecalc using h) hDone1 hDone0 hSp
                clear hm2_hs hD2 hdom23
                have hPtBr3 : BytesReadable ro m3 ptBuf ptBs0 :=
                  Or.inl ⟨_, by fperm (sep_eq_rem_elim_ff hfr2 (by fperm hm3))⟩
                have hLoadPt0 : loadVal (roLoadMem ro.mem m3) i8
                    (ptBuf + BitVec.signExtend 64 (0 : Val (Ty.bits 32))) =
                    some (ptBs0.getD 0 0).toBitVec := by
                  rw [show BitVec.signExtend 64 (0 : Val (Ty.bits 32)) = 0#64 by decide]
                  have h1 := load_byte_readable (off := 0) (by omega) (by omega) hPtBr3
                  simpa [List.getD, List.getElem?_eq_getElem (by omega : 0 < ptBs0.length)] using h1
                rw [wpRoInd]; refine ⟨(ptBs0.getD 0 0).toBitVec, hLoadPt0, ?_⟩
                by_cases hb20 : ptBs0.getD 0 0 ≠ 20
                · rw [ite_eq_left hb20] at hSpec
                  have : (ptBs0.getD 0 0).toBitVec ≠ 20#8 := fun h => hb20 (UInt8.toBitVec_inj.mp h)
                  sym => fsteps_nogrp; ftactic =>
                    rw [wpRoInd]; dsimp only [vals, Arg.val]
                    exact ⟨_, _, hFailEmit _ _ _ _ (hFail3 10#32 hSpec),
                      fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                · rw [ite_eq_right hb20] at hSpec; dsimp only at hSpec
                  rw [show (ptBs0.getD 0 0).toBitVec = 20#8 by rw [Classical.not_not.mp hb20]; rfl]
                  sym => fsteps_nogrp; ftactic =>
                    rw [wpRoInd]; dsimp only [vals, Arg.val]
                    rw [show BitVec.signExtend 64 (1 : Val (Ty.bits 32)) = 1#64 by decide]
                    refine ⟨_, _, hU24 _ _ _ _ ⟨ptBs0.getD 1 0, ptBs0.getD 2 0, ptBs0.getD 3 0,
                      bytesReadable_of_three (off := 1) (by omega) (by omega) hPtBr3, ?_⟩,
                      fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                    let flen32 := beU24 [ptBs0.getD 1 0, ptBs0.getD 2 0, ptBs0.getD 3 0] 0
                    have hFlEq : flen32 = beU24 ptBs0 1 := beU24_three_eq ptBs0
                    have hFlLt : flen32.toNat < 2 ^ 24 := beU24_toNat_lt _ _ _
                    have h4FlNat : (4#64 + BitVec.setWidth 64 flen32).toNat = 4 + flen32.toNat := by
                      rw [BitVec.toNat_add, bv_zext_toNat (by decide),
                        show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
                    by_cases hExtra : 4 + flen32.toNat < ptBs0.length
                    · rw [ite_eq_left (by rw [← hFlEq]; exact hExtra)] at hSpec
                      sym => fsteps_nogrp; ftactic =>
                        rename_i m4 hm4 hD4
                        have hdom34 := fin_step_hs_dom_eq hD3 (by fperm hm3) (by fperm hm4)
                        have hm4Rej := ptBuf_rejoin_region hOutCap.2 rfl hW0Pt hW1Pt
                          (by fperm (sep_eq_rem_elim_ff hfr2 (by fperm hm4)))
                        rw [wpRoInd]; dsimp only [vals, Arg.val]
                        exact ⟨_, _, hFailEmit _ _ _ _ (fin_fail_emit2_spec (hs := hs)
                          (hsX := hs2.set_hs_has_unprocessed 1#8)
                          (stX := { stClr with hsHasUnprocessed := true }) hHsV hInst2
                          (hsAeadVtablesRo_of_same_aead hVt3 rfl rfl hD4) hDead
                          (fin_matches_set_unproc hM2) hOutNN hLenNN hOutCap
                          (tlsBothNullReserved_of_dom_eq hNR3 hdom34)
                          (by rw [← hhs2, ← hhs1]; exact hOut6) hD4 (by framecalc using hm4Rej)
                          hDone1 hDone0 hSpec), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                    · rw [ite_eq_right (by rw [← hFlEq]; exact hExtra)] at hSpec
                      by_cases hBadLen : 4 + flen32.toNat ≠ ptBs0.length ∨
                          flen32.toNat ≠ hs.hash_len.toNat
                      · rw [ite_eq_left (by rw [← hFlEq]; change _ ∨ flen32.toNat ≠ st.hashLen
                                            rw [← hHlSt]; exact hBadLen)] at hSpec
                        have hBadBv : 4#64 + BitVec.setWidth 64 flen32 ≠ msgLen ∨
                            BitVec.setWidth 64 flen32 ≠ BitVec.setWidth 64 hs2.hash_len := by
                          rw [hHs2F]; rcases hBadLen with h1 | h2
                          · exact Or.inl fun heq => h1 (by have := congrArg BitVec.toNat heq; omega)
                          · refine Or.inr fun heq => h2 ?_; have := congrArg BitVec.toNat heq
                            rw [bv_zext_toNat (by decide), bv_zext_toNat (by decide)] at this
                            exact this
                        have hDoFail50 : wpRoInd ro Γ Ψ (fun (r : Tup Val [i32]) m_out =>
                              ∃ m', (Eq m' ⋆ region pDec 8) m_out ∧
                              ∃ m'_1, (Eq m'_1 ⋆ region pCtype 1) m' ∧ Q r m'_1)
                            (fun f cs xs => X f cs xs ⋆ region pCtype 1 ⋆ region pDec 8)
                            (.call "bssl_tls13_fail_emit" (as := [i64, i32, i64, i64, i8])
                              (bs := [i32]) (Arg.var hsPtr, Arg.imm 50#32, Arg.var outPtr,
                                Arg.var outLenPtr, Arg.var (BitVec.setWidth 8 (0 : BitVec 32)), ())
                              fun p => .jump (ts := [i32]) done1 (Arg.var p.fst, ())) m3 := by
                          rw [wpRoInd]; dsimp only [vals, Arg.val]
                          exact ⟨_, _, hFailEmit _ _ _ _ (hFail3 50#32 hSpec),
                            fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                        by_cases hne1 : 4#64 + BitVec.setWidth 64 flen32 = msgLen
                        · have hne2 := hBadBv.resolve_left (fun h => h hne1)
                          sym => fsteps_nogrp; ftactic => exact hDoFail50
                        · sym => fsteps_nogrp; ftactic => exact hDoFail50
                      · have hOk1 := Classical.not_not.mp fun h => hBadLen (Or.inl h)
                        have hOk2 := Classical.not_not.mp fun h => hBadLen (Or.inr h)
                        rw [ite_eq_right (fun h => h.elim
                          (fun h1 => by rw [← hFlEq] at h1; exact h1 hOk1)
                          (fun h2 => by rw [← hFlEq] at h2; change flen32.toNat ≠ st.hashLen at h2
                                        rw [← hHlSt] at h2; exact h2 hOk2))] at hSpec
                        have hOkBv1 : 4#64 + BitVec.setWidth 64 flen32 = msgLen :=
                          BitVec.eq_of_toNat_eq (by rw [h4FlNat, hMsgLenNat]; exact hOk1)
                        have hOkBv2 :
                            BitVec.setWidth 64 flen32 = BitVec.setWidth 64 hs2.hash_len := by
                          rw [hHs2F]; exact BitVec.eq_of_toNat_eq (by
                            rw [bv_zext_toNat (by decide), bv_zext_toNat (by decide)]; exact hOk2)
                        sym => fsteps_nogrp; ftactic =>
                          have hm3All := sep_eq_rem_elim_ff hfr2 (by fperm hm3)
                          rw [wpRoInd]; dsimp only [vals, Arg.val]
                          by_cases hw : hs.work_buf = 0#64
                          · refine ⟨_, _, hFinVerify _ _ _ _ (fin_verify_exit2_spec
                              (hsM := hs2) (stR := stClr) (msgBs := ptBs0) hHsV
                              (by rw [← hhs2, ← hhs1]; exact hd0) hDead hVt3
                              (by rw [← hhs2, ← hhs1]; exact hMethRo) hEvpAead hMsgLenNat.symm
                              hInst2 hM2 hReadFin hOutNN hLenNN hOutCap hNR3
                              (by rw [← hhs2, ← hhs1]; exact hOut6) hD3
                              (by rw [hMsgLenNat, hHs2F]; omega)
                              (W := SrvWorkMem hs hsBufBs ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ R)
                              (fun _ h => h)
                              (Or.inl ⟨by simp [ptBuf, hw], by rw [hMsgLenNat]; exact hW0Pt hw, by
                                rw [hMsgLenNat]
                                simp only [ptBuf, hw, not_true_eq_false, ↓reduceIte] at hm3All
                                framecalc using hm3All⟩)
                              hDone1 hDone0 hSpec), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                          · have hPtEqW : ptBuf = hs.work_buf := by simp [ptBuf, hw]
                            have hWNeOut : ptBuf ≠ outPtr := by
                              simp only [ptBuf, hw, not_false_eq_true, ↓reduceIte] at hm3All ⊢
                              exact ptr_ne_of_sep_bytes_region (n := outCap) (by omega) (by omega)
                                (by fperm hm3All : (Eq (ptBs0.At hs.work_buf) ⋆
                                  region outPtr outCap ⋆ (Eq (hs2.At hsPtr) ⋆
                                    region (hs.work_buf + BitVec.ofNat 64 ptBs0.length)
                                      (srvWlim hs - ptBs0.length) ⋆
                                    HsBufMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
                                    cell64 outLenPtr 0#64 ⋆ cell (t := i8) pCtype 22#8 ⋆
                                    cell64 pDec (BitVec.ofNat 64 ptBs0.length) ⋆ R)) m3)
                            let Ww : Mem 64 → Prop := Eq (ptBs0.At hs.work_buf) ⋆
                              region (hs.work_buf + msgLen) (srvWlim hs - ptBs0.length) ⋆
                              HsBufMem hs hsBufBs ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ R
                            refine ⟨_, _, hFinVerify _ _ _ _ (fin_verify_exit2_spec
                              (hsM := hs2) (stR := stClr) (msgBs := ptBs0) hHsV
                              (by rw [← hhs2, ← hhs1]; exact hd0) hDead hVt3
                              (by rw [← hhs2, ← hhs1]; exact hMethRo) hEvpAead hMsgLenNat.symm
                              hInst2 hM2 hReadFin hOutNN hLenNN hOutCap hNR3
                              (by rw [← hhs2, ← hhs1]; exact hOut6) hD3
                              (by rw [hMsgLenNat, hHs2F]; omega) (W := Ww)
                              (fun mw hmw => by
                                have hWmax : srvWlim hs ≤ 2 ^ 64 := by
                                  unfold srvWlim; split
                                  · exact Nat.le_of_lt (hs.hs_buf - hs.work_buf).isLt
                                  · exact Nat.le_of_lt hs.work_cap.isLt
                                unfold SrvWorkMem
                                rw [ite_eq_right hw, fin_split_region_n hs.work_buf
                                  (n := ptBs0.length) (hW1Pt hw) hWmax]
                                dsimp only [Ww, msgLen] at hmw; framecalc using hmw)
                              (Or.inr ⟨hWNeOut, by
                                dsimp only [Ww, msgLen]
                                simp only [ptBuf, hw, not_false_eq_true, ↓reduceIte] at hm3All
                                framecalc using hm3All,
                                fun mr hmr =>
                                  ⟨region (hs.work_buf + msgLen) (srvWlim hs - ptBs0.length) ⋆
                                   HsBufMem hs hsBufBs ⋆ region pCtype 1 ⋆ region pDec 8 ⋆ R,
                                   by rw [hPtEqW]; dsimp only [Ww] at hmr; fperm hmr⟩⟩)
                              hDone1 hDone0 hSpec), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩)

/-! ## 5. Main Soundness Theorem (`bssl_tls13_server_fin_step_wp`) -/

private theorem fin_step_enc_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hProcAlert : Γ.Has "bssl_tls13_process_alert" (bsslTls13ProcessAlertSpec ro))
    (hFailClosed : Γ.Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro))
    (hU24 : Γ.Has "fsm_u24" (fsmU24Spec ro))
    (hFinVerify : Γ.Has "srv_fin_verify_and_switch" (srvFinVerifyAndSwitchSpec ro))
    {hsPtr inPtr inLen outPtr outLenPtr ol0 hs st inBs hsBufBs trBuf outCap R m Q X}
    (hB : FinEncB ro hsPtr inPtr inLen outPtr outLenPtr ol0 hs st inBs hsBufBs trBuf outCap R m)
    (hSpec : FinPost ro hsPtr outPtr outLenPtr hs outCap R Q
      (srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64)))) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  have hOutT : decide (outPtr ≠ 0#64) = true := decide_eq_true hB.hOutNN
  have hND : ¬ (st.dead = true ∨ st.hsState = 255#32) := fun h =>
    h.elim (fun h1 => by rw [hB.hDead] at h1; cases h1) (fun h2 => hB.hst255 (hB.hMatch.1.trans h2))
  have hNDone : st.hsState ≠ 14#32 := fun h => hB.hdone (hB.hMatch.1.trans h)
  have hNNS : ¬ (inPtr = 0#64 ∨ (!decide (outPtr ≠ 0#64)) = true ∨ inBs.length < 5) := by
    rw [hOutT]; rintro (h | h | h); exact hB.hInNN h; cases h
    have := hB.hInLen; have := hB.hGe5; omega
  have hHbEnEq := hB.hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  cases hOp : srvOpenRecordPure st.rdAead? inBs with
  | err al8 =>
    rw [show srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64)) = finAlertErrPure st inBs by
      unfold srvFinStepPure finAlertErrPure
      rw [ite_eq_right hND, ite_eq_right hNDone, ite_eq_right hNNS, ite_eq_right hB.hb0Ne,
        hOp, hOutT]; rfl] at hSpec
    exact fin_step_enc_alert_err_wp ro Γ Ψ hFailEmit hOpen hMemcpy hMemzero hProcAlert hFailClosed
      hB (fun _ _ h => by rw [hOp] at h; cases h) hSpec
  | ok ptBs0 ctype0 =>
    by_cases hct22 : ctype0 = 22
    · subst hct22
      have hBase : srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64)) =
          (let stOpen := { st with rdAead? := st.rdAead?.map fun (c, k, s) => (c, k, s + 1#64) }
           let stClr :=
             { stOpen with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 }
           if stClr.hsBufEnabled then finHsBufPure stClr ptBs0
           else finCheckMsgPure stClr ptBs0) := by
        conv => lhs; unfold srvFinStepPure
        rw [ite_eq_right hND, ite_eq_right hNDone, ite_eq_right hNNS, ite_eq_right hB.hb0Ne,
          hOp, hOutT]; rfl
      rw [hBase] at hSpec; dsimp only at hSpec
      by_cases hHb : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64
      · rw [ite_eq_left (by rw [hHbEnEq]; exact decide_eq_true hHb)] at hSpec
        exact fin_step_enc_hs_buf_wp ro Γ Ψ hFailEmit hOpen hMemcpy hU24 hFinVerify hB hHb hOp hSpec
      · rw [ite_eq_right (by rw [hHbEnEq]; simp [hHb])] at hSpec
        exact fin_step_enc_hs_direct_wp ro Γ Ψ hFailEmit hOpen hU24 hFinVerify hB hHb hOp hSpec
    · rw [show srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64)) = finAlertErrPure st inBs by
        unfold srvFinStepPure finAlertErrPure
        rw [ite_eq_right hND, ite_eq_right hNDone, ite_eq_right hNNS, ite_eq_right hB.hb0Ne,
          hOp, hOutT]; dsimp only
        by_cases h21 : ctype0 = 21
        · rw [ite_eq_left h21, ite_eq_left h21]
          cases srvAlertOutcomePure st.warnAlertCount ptBs0 <;> rfl
        · rw [ite_eq_right h21, ite_eq_right h21, ite_eq_left hct22]
          simp only [↓reduceIte]] at hSpec
      exact fin_step_enc_alert_err_wp ro Γ Ψ hFailEmit hOpen hMemcpy hMemzero hProcAlert hFailClosed
        hB (fun _ _ h => by rw [hOp] at h; injection h with _ hct; subst hct; exact hct22) hSpec

public theorem bssl_tls13_server_fin_step_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hProcAlert : Γ.Has "bssl_tls13_process_alert" (bsslTls13ProcessAlertSpec ro))
    (hFailClosed : Γ.Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro))
    (hU24 : Γ.Has "fsm_u24" (fsmU24Spec ro))
    (hFinVerify : Γ.Has "srv_fin_verify_and_switch" (srvFinVerifyAndSwitchSpec ro)) :
    ∀ xs m Q X, bsslTls13ServerFinStepSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, outPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨hs, ol0, R0, hm0, hRest⟩
  by_cases hdead : hs.dead ≠ 0#8 ∨ hs.state = 255#32
  · rw [ite_eq_left hdead] at hRest
    exact fin_step_dead_done_wp ro Γ Ψ hm0 (Or.inl hdead) (by rw [ite_eq_left hdead]; exact hRest)
  rw [ite_eq_right hdead] at hRest
  have hd0 : hs.dead = 0#8 := Classical.not_not.mp fun h => hdead (Or.inl h)
  have hst255 : hs.state ≠ 255#32 := fun h => hdead (Or.inr h)
  by_cases hdone : hs.state = 14#32
  · rw [ite_eq_left hdone] at hRest
    exact fin_step_dead_done_wp ro Γ Ψ hm0 (Or.inr hdone) (by rw [ite_eq_right hdead]; exact hRest)
  rw [ite_eq_right hdone] at hRest
  rcases hRest with ⟨st, inBs, hsBufBs, trBuf, outCap, R, hHsV, hVtab, hNullRes, hDead, hMatch,
    hMethRo, hEvpAead, hInLen, hHbCap, hLenNN, hOutCap, hOut6, hEncPre, hm, hInBr, hDisj, hSpec⟩
  have hND : ¬ (st.dead = true ∨ st.hsState = 255#32) := fun h =>
    h.elim (fun h1 => by rw [hDead] at h1; cases h1) (fun h2 => hst255 (hMatch.1.trans h2))
  have hNDone : st.hsState ≠ 14#32 := fun h => hdone (hMatch.1.trans h)
  by_cases hNS : inPtr = 0#64 ∨ outPtr = 0#64 ∨ inLen.toNat < 5
  · have hNSP : inPtr = 0#64 ∨ (!decide (outPtr ≠ 0#64)) = true ∨ inBs.length < 5 :=
      hNS.elim Or.inl fun h => h.elim (fun ho => Or.inr (Or.inl (by simp [ho]))) fun hl =>
        if hi : inPtr = 0#64 then Or.inl hi else Or.inr (Or.inr (by rw [hInLen hi]; exact hl))
    rw [show srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64)) =
        ⟨-50#32, srvFailEmitPure st 50#32 (decide (outPtr ≠ 0#64)),
         if outPtr ≠ 0#64 then srvFailEmitBytesPure st 50#32 false else []⟩ by
      unfold srvFinStepPure; rw [ite_eq_right hND, ite_eq_right hNDone, ite_eq_left hNSP]; simp]
      at hSpec
    exact fin_step_null_short_wp ro Γ Ψ hFailEmit hd0 hst255 hdone hHsV hVtab hNullRes hDead
      hMatch hLenNN hOutCap hOut6 hm hDisj hNS hSpec
  have hInNN : inPtr ≠ 0#64 := fun h => hNS (Or.inl h)
  have hOutNN : outPtr ≠ 0#64 := fun h => hNS (Or.inr (Or.inl h))
  have hGe5 : 5 ≤ inLen.toNat := Nat.le_of_not_lt fun h => hNS (Or.inr (Or.inr h))
  rw [ite_eq_right hOutNN] at hm; have hInLen' := hInLen hInNN
  have hInBr' := hInBr hInNN (fun h => by subst h; simp at hGe5)
  have hOutT : decide (outPtr ≠ 0#64) = true := decide_eq_true hOutNN
  have hNNS : ¬ (inPtr = 0#64 ∨ (!decide (outPtr ≠ 0#64)) = true ∨ inBs.length < 5) := by
    rw [hOutT]; rintro (h | h | h); exact hInNN h; cases h; omega
  by_cases hb0 : inBs.getD 0 0 = 20
  · rw [show srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64)) =
        (if inBs.getD 1 0 ≠ 0x03 then
           ⟨-70#32, srvFailEmitPure st 70#32 true, srvFailEmitBytesPure st 70#32 false⟩
         else if inBs.length = 6 ∧ inBs.getD 3 0 = 0 ∧ inBs.getD 4 0 = 1 ∧
                 inBs.getD 5 0 = 1 ∧ st.emptyRecCount.toNat < 32 then
           let c1 := st.emptyRecCount + 1#8
           ⟨2#32, { st with emptyRecCount := c1, consecCcsCount := c1 }, []⟩
         else ⟨-10#32, srvFailEmitPure st 10#32 true, srvFailEmitBytesPure st 10#32 false⟩) by
      conv => lhs; unfold srvFinStepPure
      rw [ite_eq_right hND, ite_eq_right hNDone, ite_eq_right hNNS, ite_eq_left hb0, hOutT]; rfl]
      at hSpec
    exact fin_step_ccs_wp ro Γ Ψ hFailEmit hd0 hst255 hdone hInNN hOutNN hGe5 hHsV hVtab hNullRes
      hDead hMatch hInLen' hLenNN (hOutCap hOutNN) (fun h => hOut6 ⟨hOutNN, h⟩) hm hInBr' hDisj
      hb0 hSpec
  · obtain ⟨hW0, hW1, hReadFin⟩ := hEncPre hInNN hOutNN hGe5 hb0
    have hW1' : hs.work_buf ≠ 0#64 → min inLen.toNat 16384 ≤ srvWlim hs := by
      rw [hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hW1
    exact fin_step_enc_wp ro Γ Ψ hFailEmit hOpen hMemcpy hMemzero hProcAlert hFailClosed hU24
      hFinVerify ⟨hd0, hst255, hdone, hInNN, hOutNN, hGe5, hHsV, hVtab, hNullRes, hDead, hMatch,
        hMethRo, hEvpAead, hInLen', hHbCap, hLenNN, hOutCap hOutNN, fun h => hOut6 ⟨hOutNN, h⟩,
        hm, hInBr', hDisj, hb0, hW0, hW1', hReadFin⟩ hSpec

#assert_std3 bssl_tls13_server_fin_step_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
