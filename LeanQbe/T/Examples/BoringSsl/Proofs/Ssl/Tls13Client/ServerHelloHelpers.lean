/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Frame
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# Modular Stage WP Lemmas for `hs_step_server_hello_inner`
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

local macro "step_ops" : tactic =>
  `(tactic| (repeat (rw [wpRoInd_let]; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool, i8, i16, i32, i64])))

/-! ## 1. Stack, Repacking, and FrameBytesReadable Helpers -/

public theorem sh_inner_S_ro {ro : RoState} {pC pG pK : BitVec 64} {bsC bsG bsK : List UInt8}
    (hbsCL : bsC.length = 2) (hCRo : (bsC.At pC).inter ro.mem = ∅)
    (hbsGL : bsG.length = 2) (hGRo : (bsG.At pG).inter ro.mem = ∅)
    (hbsKL : bsK.length = 8) (hKRo : (bsK.At pK).inter ro.mem = ∅) :
    ∀ ms, (region pC 2 ⋆ region pG 2 ⋆ region pK 8) ms → ms.inter ro.mem = ∅ := by
  intro ms hms
  obtain ⟨mCG, mK, hu1, hd1, hCG, ⟨bK, hlK, rfl⟩⟩ := sep_iff.mp hms
  obtain ⟨mC, mG, hu2, hd2, ⟨bC, hlC, rfl⟩, ⟨bG, hlG, rfl⟩⟩ := sep_iff.mp hCG
  exact sep_inter_ro_empty (sep_inter_ro_empty
    (bytes_inter_ro_same_len hCRo (by rw [hbsCL, hlC]))
    (bytes_inter_ro_same_len hGRo (by rw [hbsGL, hlG]))
    (sep_iff.mpr ⟨bC.At pC, bG.At pG, hu2, hd2, rfl, rfl⟩))
    (bytes_inter_ro_same_len hKRo (by rw [hbsKL, hlK]))
    (sep_iff.mpr ⟨mCG, bK.At pK, hu1, hd1, rfl, rfl⟩)

public theorem sh_inner_cells_to_stk {pC pG pK : BitVec 64} (cVal gVal : BitVec 16)
    (klVal : BitVec 64) (P : Mem 64 → Prop) (mx : Mem 64)
    (hmx : (cell (t := i16) pC cVal ⋆ cell (t := i16) pG gVal ⋆ cell64 pK klVal ⋆ P) mx) :
    (P ⋆ (region pC 2 ⋆ region pG 2 ⋆ region pK 8)) mx := by
  have h1 : (region pK 8 ⋆ (cell (t := i16) pC cVal ⋆ cell (t := i16) pG gVal ⋆ P)) mx :=
    cell64_to_region_8 (by fperm hmx : (cell64 pK klVal ⋆
      (cell (t := i16) pC cVal ⋆ cell (t := i16) pG gVal ⋆ P)) mx)
  have h2 : (region pG 2 ⋆ (cell (t := i16) pC cVal ⋆ region pK 8 ⋆ P)) mx :=
    sep_mono (fun _ h => by
      rw [cell_i16_eq_bytes] at h
      exact ⟨Int.toBytes 2 gVal.toInt, Int.toBytes_length 2 _, h.symm⟩)
      (by fperm h1 : (cell (t := i16) pG gVal ⋆ (cell (t := i16) pC cVal ⋆ region pK 8 ⋆ P)) mx)
  have h3 : (region pC 2 ⋆ (region pG 2 ⋆ region pK 8 ⋆ P)) mx :=
    sep_mono (fun _ h => by
      rw [cell_i16_eq_bytes] at h
      exact ⟨Int.toBytes 2 cVal.toInt, Int.toBytes_length 2 _, h.symm⟩)
      (by fperm h2 : (cell (t := i16) pC cVal ⋆ (region pG 2 ⋆ region pK 8 ⋆ P)) mx)
  fperm h3

public theorem sh_inner_repack_pk {hsPtr pC pG pK : BitVec 64} {hs : SSL_HANDSHAKE}
    {m_rem m_p : Mem 64} (pfx : List UInt8) (cV gV : BitVec 16) (klV : BitVec 64)
    (hpfxLe : pfx.length ≤ 32)
    (hm_p : (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆ cell64 pK klV ⋆
      Eq ((pfx ++ (c0ArrToByteList hs.peer_pubkey).drop pfx.length).At (hsPtr + 2200#64)) ⋆
      hsFieldFrame hs hsPtr 2200 32 (Eq m_rem)) m_p) :
    (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆ cell64 pK klV ⋆
      Eq ((hs.set_peer_pubkey (c0ArrSetPrefix hs.peer_pubkey pfx)).At hsPtr) ⋆ Eq m_rem) m_p := by
  have hpkArr : c0ArrToByteList (c0ArrSetPrefix hs.peer_pubkey pfx) =
      pfx ++ (c0ArrToByteList hs.peer_pubkey).drop pfx.length :=
    c0ArrToByteList_setPrefix hs.peer_pubkey pfx hpfxLe
  have hpkL : (pfx ++ (c0ArrToByteList hs.peer_pubkey).drop pfx.length).length = 32 := by
    rw [← hpkArr]; exact c0ArrToByteList_length _
  have hset : hs.toBytes.take 2200 ++ (pfx ++ (c0ArrToByteList hs.peer_pubkey).drop pfx.length) ++
      hs.toBytes.drop (2200 + 32) =
      (hs.set_peer_pubkey (c0ArrSetPrefix hs.peer_pubkey pfx)).toBytes := by
    have hbase := SSL_HANDSHAKE.set_peer_pubkey_toBytes hs (c0ArrSetPrefix hs.peer_pubkey pfx)
    change hs.toBytes.take 2200 ++ c0ArrToByteList (c0ArrSetPrefix hs.peer_pubkey pfx) ++
      hs.toBytes.drop (2200 + 32) = _ at hbase
    rwa [hpkArr] at hbase
  have hf0 : (Eq ((pfx ++ (c0ArrToByteList hs.peer_pubkey).drop pfx.length).At (hsPtr + 2200#64)) ⋆
      hsFieldFrame hs hsPtr 2200 32 (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆
        cell64 pK klV ⋆ Eq m_rem)) m_p := by unfold hsFieldFrame at hm_p ⊢; fperm hm_p
  have hr := hs_repack_field hpkL (by decide) hset hf0; fperm hr

public theorem sh_inner_br_of_hs {ro : RoState} {hsPtr inPtr pC pG pK : BitVec 64}
    {hsX : SSL_HANDSHAKE} {cV gV : BitVec 16} {klV : BitVec 64} {msg : List UInt8}
    {R1 : Mem 64 → Prop} {m m_rem mx : Mem 64}
    (hRm : R1 m_rem) (hfb1 : FrameBytesReadable ro m R1 inPtr msg) (hdj : mx.inter ro.mem = ∅)
    (hmx : (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆ cell64 pK klV ⋆
      Eq (hsX.At hsPtr) ⋆ Eq m_rem) mx) : BytesReadable ro mx inPtr msg := by
  have hfbR := frameBytesReadable_submap hRm hdj hfb1
  have hst : (Eq m_rem ⋆ (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆ cell64 pK klV ⋆
      Eq (hsX.At hsPtr))) mx := by fperm hmx
  rcases hfbR with hram | ⟨_, R_ro, hro⟩
  · obtain ⟨_, mRest, hu, hd, rfl, _⟩ := sep_iff.mp hst
    obtain ⟨R', h'⟩ := hram m_rem rfl
    have h0 : ((Eq (msg.At inPtr) ⋆ R') ⋆ Eq mRest) mx :=
      sep_iff.mpr ⟨m_rem, mRest, hu, hd, h', rfl⟩
    exact Or.inl ⟨_, by fperm h0⟩
  · exact Or.inr ⟨hdj, R_ro, hro⟩

public theorem sh_inner_copy_sr_repack {ro : RoState} {hsPtr inPtr pC pG pK : BitVec 64}
    {hs1 : SSL_HANDSHAKE} {cV gV : BitVec 16} {klV : BitVec 64} {msg : List UInt8}
    {R1 : Mem 64 → Prop} {m m_rem m_p : Mem 64}
    (hge42 : 42 ≤ msg.length) (hmsgMax : msg.length < 2 ^ 64)
    (hRm : R1 m_rem) (hfb1 : FrameBytesReadable ro m R1 inPtr msg) (hdisj_p : m_p.inter ro.mem = ∅)
    (hm_p : (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆ cell64 pK klV ⋆
      Eq (hs1.At hsPtr) ⋆ Eq m_rem) m_p) :
    let srvRand := (msg.drop 6).take 32
    let hs2 := hs1.set_server_random (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 srvRand)
    ∃ m_sr_rem, (region (hsPtr + 2072#64) 32 ⋆ Eq m_sr_rem) m_p ∧
      FrameBytesReadable ro m_p (Eq m_sr_rem) (inPtr + 6#64) srvRand ∧
      ∀ m2, (Eq (srvRand.At (hsPtr + 2072#64)) ⋆ Eq m_sr_rem) m2 →
        m2.inter ro.mem = ∅ ∧
        (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆ cell64 pK klV ⋆
          Eq (hs2.At hsPtr) ⋆ Eq m_rem) m2 := by
  intro srvRand hs2
  have hsrL : srvRand.length = 32 := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hfocusSR := hs_focus_field (off := 2072) (n := 32) (by decide)
    (SSL_HANDSHAKE.slice_server_random hs1)
    (by fperm hm_p : (Eq (hs1.At hsPtr) ⋆
      (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆ cell64 pK klV ⋆ Eq m_rem)) m_p)
  have hregSR := bytes_At_to_region (c0ArrToByteList_length hs1.server_random) hfocusSR
  have hfbSR : FrameBytesReadable ro m_p (hsFieldFrame hs1 hsPtr 2072 32
      (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆ cell64 pK klV ⋆ Eq m_rem))
      (inPtr + 6#64) srvRand := by
    have hfbR := frameBytesReadable_submap hRm hdisj_p hfb1
    have hsl := frameBytesReadable_slice (off := 6) (n := 32) (by omega) hmsgMax hfbR
    unfold hsFieldFrame
    exact frameBytesReadable_extend_sep (frameBytesReadable_extend_sep hsl)
  obtain ⟨m_sr_rem, hregSR_eq, hregSR_R⟩ := sep_eq_rem_intro hregSR
  refine ⟨m_sr_rem, hregSR_eq, frameBytesReadable_submap hregSR_R hdisj_p hfbSR,
    fun m2 hm2_eq => ?_⟩
  have hdisj2 : m2.inter ro.mem = ∅ := by
    obtain ⟨_, _, hu2, hd2, ⟨b2, hb2L, rfl⟩, rfl⟩ := sep_iff.mp hregSR_eq
    obtain ⟨_, _, hu3, hd3, rfl, rfl⟩ := sep_iff.mp hm2_eq
    obtain ⟨hb2_d, hrem_d⟩ := sep_inter_ro_split hdisj_p
      (sep_iff.mpr ⟨b2.At (hsPtr + 2072#64), m_sr_rem, hu2, hd2, rfl, rfl⟩)
    exact sep_inter_ro_empty (bytes_inter_ro_same_len hb2_d (by rw [hb2L, hsrL])) hrem_d
      (sep_iff.mpr ⟨srvRand.At (hsPtr + 2072#64), m_sr_rem, hu3, hd3, rfl, rfl⟩)
  refine ⟨hdisj2, ?_⟩
  have hm2 := sep_eq_rem_elim hm2_eq hregSR_R
  have hsrArr : c0ArrToByteList (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 srvRand) = srvRand :=
    c0ArrToByteList_ofBytes srvRand hsrL
  have hset : hs1.toBytes.take 2072 ++ srvRand ++ hs1.toBytes.drop (2072 + 32) = hs2.toBytes := by
    have hbase := SSL_HANDSHAKE.set_server_random_toBytes hs1
      (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 srvRand)
    change hs1.toBytes.take 2072 ++
      c0ArrToByteList (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 srvRand) ++
      hs1.toBytes.drop (2072 + 32) = _ at hbase
    rwa [hsrArr] at hbase
  have hr := hs_repack_field hsrL (by decide) hset hm2; fperm hr

/-! ## 2. Stage WP Helpers (`parse_err`, `sid_check`, `hrr_cipher`, `want_grp`) -/

/-- Stage A: post-parse error translation (`state == 2 && al == 70 → -47`). -/
public theorem sh_inner_parse_err_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {done : Cont [i32]} {hsPtr : BitVec 64}
    {hs hs1 : SSL_HANDSHAKE} {al : UInt8} {R_ext : Mem 64 → Prop} {m_p : Mem 64}
    (hhs1_st : hs1.state = hs.state) (hm_p_hs : (Eq (hs1.At hsPtr) ⋆ R_ext) m_p)
    (hdoneEff : done (-BitVec.ofNat 32
      (if (hs.state == 2#32 && al == sslAdProtocolVersion) = true
       then sslAdIllegalParameter else al).toNat, ()) m_p) :
    wpRoInd ro Γ Ψ Q X
      (.load i32 (.var hsPtr) fun ld =>
        .let_ (op2 (.cmp .eq i32) (.var ld) (.imm 2)) fun p =>
        .jnz (.var p.fst)
          (.let_ (op1 (.neg i32) (.imm 70)) fun p70 =>
          .let_ (op2 (.cmp .eq i32) (.var (-BitVec.ofNat 32 al.toNat)) (.var p70.fst)) fun pe =>
          .jnz (.var pe.fst)
            (.let_ (op1 (.neg i32) (.imm 47)) fun p47 => .jump done (.var p47.fst, ()))
            (.jump done (.var (-BitVec.ofNat 32 al.toNat), ())))
          (.jump done (.var (-BitVec.ofNat 32 al.toNat), ()))) m_p := by
  have halLt : al.toNat < 256 := al.toBitVec.isLt
  have hldSt : loadVal (roLoadMem ro.mem m_p) i32 hsPtr = some hs1.state := by
    have h := load_hs_field_bits (ro := ro) (hs := hs1) (off := 0) (n := 32) (by decide)
      (by decide) (by simpa using SSL_HANDSHAKE.slice_state hs1) hm_p_hs
    simpa using h
  rw [wpRoInd_load]; refine ⟨_, hldSt, ?_⟩; step_ops; rw [wpRoInd_jnz]
  by_cases hst2 : hs.state = 2#32
  · refine ⟨fun _ => ?_, fun hf => by rw [hhs1_st, hst2] at hf; simp at hf⟩
    step_ops; rw [wpRoInd_jnz]
    by_cases hal70 : al = sslAdProtocolVersion
    · have heff : (if (hs.state == 2#32 && al == sslAdProtocolVersion) = true
          then sslAdIllegalParameter else al) = sslAdIllegalParameter := by simp [hst2, hal70]
      rw [heff] at hdoneEff
      have hal70bv : -BitVec.ofNat 32 al.toNat = -70 := by rw [hal70]; decide
      refine ⟨fun _ => by step_ops; rw [wpRoInd_jump]; exact hdoneEff,
        fun hf => by rw [hal70bv] at hf; simp at hf⟩
    · have heff : (if (hs.state == 2#32 && al == sslAdProtocolVersion) = true
          then sslAdIllegalParameter else al) = al := by simp [hst2, hal70]
      rw [heff] at hdoneEff
      have hne70 : -BitVec.ofNat 32 al.toNat ≠ -70 := fun h => hal70 (by
        have h1 := congrArg (fun x : BitVec 32 => (-x).toNat) h
        simp only [BitVec.neg_neg, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : al.toNat < 2 ^ 32)] at h1
        exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
          rw [UInt8.toNat_toBitVec, h1]; rfl)))
      refine ⟨fun ht => absurd (decide_eq_true_eq.mp ht) hne70,
        fun _ => by rw [wpRoInd_jump]; exact hdoneEff⟩
  · have heff : (if (hs.state == 2#32 && al == sslAdProtocolVersion) = true
        then sslAdIllegalParameter else al) = al := by simp [hst2]
    rw [heff] at hdoneEff
    refine ⟨fun ht => by rw [hhs1_st] at ht; exact absurd (decide_eq_true_eq.mp ht) hst2,
      fun _ => by rw [wpRoInd_jump]; exact hdoneEff⟩

/-- Stage B: session-ID echo check
(`sid_len > 0 && ct_memeq(in+39, hs->legacy_session_id, sid_len) != 1`). -/
public theorem sh_inner_sid_check_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {done : Cont [i32]} {jSid : Cont []}
    {hsPtr inPtr : BitVec 64} {hs hs1 : SSL_HANDSHAKE} {msg : List UInt8}
    {R_ext : Mem 64 → Prop} {m_p : Mem 64}
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hhs1_sid : hs1.legacy_session_id = hs.legacy_session_id)
    (hmsgMax : msg.length < 2 ^ 64)
    (hsid38Le : (msg.getD 38 0).toNat ≤ 32 ∧ 39 + (msg.getD 38 0).toNat ≤ msg.length)
    (hbr_p : BytesReadable ro m_p inPtr msg) (hm_p_hs : (Eq (hs1.At hsPtr) ⋆ R_ext) m_p)
    (hbad47 : (0 < (msg.getD 38 0).toNat ∧
      (msg.drop 39).take (msg.getD 38 0).toNat ≠
        (c0ArrToByteList hs.legacy_session_id).take (msg.getD 38 0).toNat) →
      done (-47#32, ()) m_p)
    (hok : ¬ (0 < (msg.getD 38 0).toNat ∧
      (msg.drop 39).take (msg.getD 38 0).toNat ≠
        (c0ArrToByteList hs.legacy_session_id).take (msg.getD 38 0).toNat) →
      jSid () m_p) :
    let sid64 := BitVec.setWidth 64 (msg.getD 38 0).toBitVec
    wpRoInd ro Γ Ψ Q X
      (.let_ (op2 (.cmp .ugt i64) (.var sid64) (.imm 0)) fun p20 =>
        .jnz (.var p20.fst)
          (.let_ (op2 (.add i64) (.var inPtr) (.imm 39)) fun p21 =>
          .let_ (op2 (.add i64) (.var hsPtr) (.imm 2280)) fun pa =>
          .let_ (op1 (.sext 32 64) (.imm 0)) fun p22 =>
          .let_ (op2 (.add i64) (.var pa.fst) (.var p22.fst)) fun pb =>
          .call (as := [i64, i64, i64]) (bs := [i64]) "bssl_ct_memeq"
            (.var p21.fst, .var pb.fst, .var sid64, ()) fun pr =>
          .let_ (op2 (.cmp .ne i64) (.var pr.fst) (.imm 1)) fun pn =>
          .jnz (.var pn.fst)
            (.let_ (op1 (.neg i32) (.imm 47)) fun p47 => .jump done (.var p47.fst, ()))
            (.jump jSid ()))
          (.jump jSid ())) m_p := by
  let sidLen := (msg.getD 38 0).toNat
  have hsidZ : (BitVec.setWidth 64 (msg.getD 38 0).toBitVec).toNat = sidLen := by
    rw [bv8_zext64_toNat, UInt8.toNat_toBitVec]
  step_ops; rw [wpRoInd_jnz]
  by_cases hsidPos : 0 < sidLen
  · have hugt0 : BitVec.ult 0 (BitVec.setWidth 64 (msg.getD 38 0).toBitVec) = true := by
      rw [BitVec.ult, hsidZ]; exact decide_eq_true hsidPos
    refine ⟨fun _ => ?_, fun hf => (by rw [hugt0] at hf; cases hf)⟩
    step_ops; rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
    have hbrMsgSid : BytesReadable ro m_p (inPtr + 39) ((msg.drop 39).take sidLen) := by
      rw [show (39 : BitVec 64) = BitVec.ofNat 64 39 from rfl]
      exact bytesReadable_slice (off := 39) (n := sidLen) (by omega) hmsgMax hbr_p
    have hbrHsSid : BytesReadable ro m_p (hsPtr + 2280)
        ((c0ArrToByteList hs.legacy_session_id).take sidLen) := by
      rw [show (2280 : BitVec 64) = 2280#64 from rfl, ← hhs1_sid]
      have hfull : BytesReadable ro m_p (hsPtr + 2280#64) (c0ArrToByteList hs1.legacy_session_id) :=
        hs_bytesReadable_field (ro := ro) (off := 2280) (n := 32) (by decide)
          (SSL_HANDSHAKE.slice_legacy_session_id hs1) hm_p_hs
      have hsl := bytesReadable_slice (off := 0) (n := sidLen)
        (by rw [c0ArrToByteList_length]; omega) (by rw [c0ArrToByteList_length]; decide) hfull
      simpa using hsl
    refine wpRoInd_call_m hEq ?_
    dsimp only [bsslCtMemeqSpec, vals, Arg.val]
    refine ⟨(msg.drop 39).take sidLen, (c0ArrToByteList hs.legacy_session_id).take sidLen,
      by rw [List.length_take_of_le (by rw [List.length_drop]; omega), hsidZ],
      by rw [List.length_take_of_le (by rw [c0ArrToByteList_length]; omega), hsidZ],
      hbrMsgSid, hbrHsSid, ?_⟩
    step_ops; rw [wpRoInd_jnz]
    by_cases hmemEq : (msg.drop 39).take sidLen =
        (c0ArrToByteList hs.legacy_session_id).take sidLen
    · rw [ite_eq_left hmemEq]
      refine ⟨fun ht => (by simp at ht),
        fun _ => by rw [wpRoInd_jump]; exact hok (fun h => h.2 hmemEq)⟩
    · rw [ite_eq_right hmemEq]
      refine ⟨fun _ => by step_ops; rw [wpRoInd_jump]; exact hbad47 ⟨hsidPos, hmemEq⟩,
        fun hf => (by simp at hf)⟩
  · have hugt0F : BitVec.ult 0 (BitVec.setWidth 64 (msg.getD 38 0).toBitVec) = false := by
      rw [BitVec.ult, hsidZ]; exact decide_eq_false hsidPos
    refine ⟨fun ht => (by rw [hugt0F] at ht; cases ht),
      fun _ => by rw [wpRoInd_jump]; exact hok (fun h => hsidPos h.1)⟩

/-- Stage C: post-HRR cipher-suite lock (`hs->state == 2 && cipher != hs->cipher_id`). -/
public theorem sh_inner_hrr_cipher_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {done : Cont [i32]} {jPc : Cont []}
    {hsPtr pC : BitVec 64} {hs hs2 : SSL_HANDSHAKE} {cipher : BitVec 16}
    {R_ext : Mem 64 → Prop} {m2 : Mem 64}
    (hhs2_st : hs2.state = hs.state) (hhs2_cip : hs2.cipher_id = hs.cipher_id)
    (hm2 : (cell (t := i16) pC cipher ⋆ Eq (hs2.At hsPtr) ⋆ R_ext) m2)
    (hbad47 : (hs.state = 2#32 ∧ cipher ≠ hs.cipher_id) → done (-47#32, ()) m2)
    (hok : ¬ (hs.state = 2#32 ∧ cipher ≠ hs.cipher_id) → jPc () m2) :
    wpRoInd ro Γ Ψ Q X
      (.load i32 (.var hsPtr) fun ld =>
        .let_ (op2 (.cmp .eq i32) (.var ld) (.imm 2)) fun p31 =>
        .jnz (.var p31.fst)
          (.load i16 (.var pC) fun ldc =>
          .let_ (op2 (.add i64) (.var hsPtr) (.imm 8)) fun pa =>
          .load i16 (.var pa.fst) fun ld1 =>
          .let_ (op1 (.zext 16 32) (.var ldc)) fun pz1 =>
          .let_ (op1 (.zext 16 32) (.var ld1)) fun pz2 =>
          .let_ (op2 (.cmp .ne i32) (.var pz1.fst) (.var pz2.fst)) fun pne =>
          .jnz (.var pne.fst)
            (.let_ (op1 (.neg i32) (.imm 47)) fun p47 => .jump done (.var p47.fst, ()))
            (.jump jPc ()))
          (.jump jPc ())) m2 := by
  have hldSt2 : loadVal (roLoadMem ro.mem m2) i32 hsPtr = some hs2.state := by
    have h := load_hs_field_bits (ro := ro) (hs := hs2) (off := 0) (n := 32) (by decide)
      (by decide) (by simpa using SSL_HANDSHAKE.slice_state hs2) (by fperm hm2)
    simpa using h
  rw [wpRoInd_load]; refine ⟨_, hldSt2, ?_⟩; step_ops; rw [wpRoInd_jnz]
  by_cases hst2 : hs.state = 2#32
  · refine ⟨fun _ => ?_, fun hf => (by rw [hhs2_st, hst2] at hf; simp at hf)⟩
    rw [wpRoInd_load]; refine ⟨cipher, loadVal_cell16_ro (by fperm hm2), ?_⟩; step_ops
    have hldCip : loadVal (roLoadMem ro.mem m2) i16 (hsPtr + 8) = some hs2.cipher_id := by
      have h := load_hs_field_bits (ro := ro) (hs := hs2) (off := 8) (n := 16) (by decide)
        (by decide) (SSL_HANDSHAKE.slice_cipher_id hs2) (by fperm hm2)
      simpa [show (8 : BitVec 64) = 8#64 from rfl] using h
    rw [wpRoInd_load]; refine ⟨_, hldCip, ?_⟩; step_ops; rw [wpRoInd_jnz]
    by_cases hcipNe : cipher ≠ hs.cipher_id
    · have hne32 : BitVec.setWidth 32 cipher ≠ BitVec.setWidth 32 hs2.cipher_id := fun h =>
        hcipNe (by rw [← hhs2_cip]; bv_omega)
      refine ⟨fun _ => by step_ops; rw [wpRoInd_jump]; exact hbad47 ⟨hst2, hcipNe⟩,
        fun hf => absurd hne32 (decide_eq_false_iff_not.mp hf)⟩
    · have hcipEq : cipher = hs.cipher_id := Classical.byContradiction hcipNe
      refine ⟨fun ht => (by rw [hhs2_cip, hcipEq] at ht; simp at ht),
        fun _ => by rw [wpRoInd_jump]; exact hok (fun h => hcipNe h.2)⟩
  · refine ⟨fun ht => (by rw [hhs2_st] at ht; exact absurd (decide_eq_true_eq.mp ht) hst2),
      fun _ => by rw [wpRoInd_jump]; exact hok (fun h => hst2 h.1)⟩

/-- Stage D: expected group selector `(hs->selected_group != 0) ? hs->selected_group : 0x001d`. -/
public theorem sh_inner_want_grp_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {jWg : Cont [i32]}
    {hsPtr : BitVec 64} {hs hs2 : SSL_HANDSHAKE} {R_ext : Mem 64 → Prop} {m2 : Mem 64}
    (hhs2_grp : hs2.selected_group = hs.selected_group)
    (hm2_hs : (Eq (hs2.At hsPtr) ⋆ R_ext) m2)
    (hjWg : ∀ wg32 : BitVec 32,
      BitVec.setWidth 16 wg32 =
        (if hs.selected_group ≠ 0#16 then hs.selected_group else 0x001d#16) →
      jWg (wg32, ()) m2) :
    wpRoInd ro Γ Ψ Q X
      (.let_ (op2 (.add i64) (.var hsPtr) (.imm 2456)) fun p32 =>
        .load i16 (.var p32.fst) fun ld =>
        .let_ (op1 (.zext 16 32) (.var ld)) fun p33 =>
        .let_ (op2 (.cmp .ne i32) (.var p33.fst) (.imm 0)) fun p34 =>
        .jnz (.var p34.fst)
          (.let_ (op2 (.add i64) (.var hsPtr) (.imm 2456)) fun pa =>
          .load i16 (.var pa.fst) fun ld2 =>
          .let_ (op1 (.zext 16 32) (.var ld2)) fun pz => .jump jWg (.var pz.fst, ()))
          (.let_ (op1 (.trunc 32 16) (.imm 29)) fun pt =>
          .let_ (op1 (.zext 16 32) (.var pt.fst)) fun pz => .jump jWg (.var pz.fst, ()))) m2 := by
  step_ops
  have hldSg : loadVal (roLoadMem ro.mem m2) i16 (hsPtr + 2456) = some hs2.selected_group := by
    have h := load_hs_field_bits (ro := ro) (hs := hs2) (off := 2456) (n := 16) (by decide)
      (by decide) (SSL_HANDSHAKE.slice_selected_group hs2) hm2_hs
    simpa [show (2456 : BitVec 64) = 2456#64 from rfl] using h
  rw [wpRoInd_load]; refine ⟨_, hldSg, ?_⟩; step_ops; rw [wpRoInd_jnz]
  by_cases hsg0 : hs.selected_group ≠ 0#16
  · have hne32 : BitVec.setWidth 32 hs2.selected_group ≠ 0 := fun h => hsg0 (by
      rw [← hhs2_grp]; bv_omega)
    refine ⟨fun _ => ?_, fun hf => absurd hne32 (decide_eq_false_iff_not.mp hf)⟩
    step_ops; rw [wpRoInd_load]; refine ⟨_, hldSg, ?_⟩; step_ops; rw [wpRoInd_jump]
    refine hjWg (BitVec.setWidth 32 hs2.selected_group) ?_
    rw [ite_eq_left hsg0, ← hhs2_grp]
    exact BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_setWidth]; have := hs2.selected_group.isLt
      rw [Nat.mod_eq_of_lt (Nat.lt_trans this (by decide : 2 ^ 16 < 2 ^ 32)),
        Nat.mod_eq_of_lt this])
  · have hsgEq0 : hs.selected_group = 0#16 := Classical.byContradiction hsg0
    refine ⟨fun ht => (by rw [hhs2_grp, hsgEq0] at ht; simp at ht), fun _ => ?_⟩
    step_ops; rw [wpRoInd_jump]
    exact hjWg _ (by rw [ite_eq_right hsg0]; decide)

/-! ## 3. Key-Share Group Extraction, Metadata Stores, and Transcript-Init/Install -/

/-- Stage E: P-256 (`0x0017`, `hs_extract_sh_p256_ks`) vs X25519 (`ks_len == 32`). -/
public theorem sh_inner_p256_or_x25519_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {done : Cont [i32]} {jGrp : Cont []}
    {hsPtr inPtr inLen pC pG pK : BitVec 64} {hs2 : SSL_HANDSHAKE} {cV gV : BitVec 16}
    {ksLen : Nat} {msg : List UInt8} {R1 : Mem 64 → Prop} {m m_rem m2 : Mem 64}
    (hP256Ks : Γ.Has "hs_extract_sh_p256_ks" (hsExtractShP256KsSpec ro))
    (hge42 : 42 ≤ msg.length) (hmsgMax : msg.length < 2 ^ 64)
    (hbodyL : (msg.drop 4).length = (inLen - 4#64).toNat)
    (hklLt : ksLen < 65536) (hwf : shExtsWellFramed (msg.drop 4) = true)
    (hRm : R1 m_rem) (hfb1 : FrameBytesReadable ro m R1 inPtr msg) (hdisj2 : m2.inter ro.mem = ∅)
    (hm2_hs2 : (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆ cell64 pK (BitVec.ofNat 64 ksLen) ⋆
      Eq (hs2.At hsPtr) ⋆ Eq m_rem) m2)
    (hp256Bad47 : gV = 0x0017#16 → ksLen ≠ 65 → done (-47#32, ()) m2)
    (hp256Bad50 : gV = 0x0017#16 → ksLen = 65 → extractShP256KsPure (msg.drop 4) = none →
      done (-50#32, ()) m2)
    (hp256Ok : gV = 0x0017#16 → ksLen = 65 → ∀ pk65 m2p,
      extractShP256KsPure (msg.drop 4) = some pk65 → m2p.inter ro.mem = ∅ →
      (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆ cell64 pK (BitVec.ofNat 64 ksLen) ⋆
        Eq ((hs2.set_peer_ecdhe_p256 (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pk65)).At hsPtr) ⋆
        Eq m_rem) m2p → jGrp () m2p)
    (hxBad47 : gV ≠ 0x0017#16 → ksLen ≠ 32 → done (-47#32, ()) m2)
    (hxOk : gV ≠ 0x0017#16 → ksLen = 32 → jGrp () m2) :
    wpRoInd ro Γ Ψ Q X
      (.load i16 (.var pG) fun ld =>
        .let_ (op1 (.trunc 32 16) (.imm 23)) fun p37 =>
        .let_ (op1 (.zext 16 32) (.var ld)) fun p38 =>
        .let_ (op1 (.zext 16 32) (.var p37.fst)) fun p39 =>
        .let_ (op2 (.cmp .eq i32) (.var p38.fst) (.var p39.fst)) fun p40 =>
        .jnz (.var p40.fst)
          (.load i64 (.var pK) fun ld =>
          .let_ (op2 (.cmp .ne i64) (.var ld) (.imm 65)) fun p41 =>
          .jnz (.var p41.fst)
            (.let_ (op1 (.neg i32) (.imm 47)) fun p47 => .jump done (.var p47.fst, ()))
            (.let_ (op1 (.sext 32 64) (.imm 4)) fun p42 =>
            .let_ (op2 (.add i64) (.var inPtr) (.var p42.fst)) fun p43 =>
            .let_ (op2 (.sub i64) (.var inLen) (.imm 4)) fun p44 =>
            .call (as := [i64, i64, i64]) (bs := [i32]) "hs_extract_sh_p256_ks"
              (.var hsPtr, .var p43.fst, .var p44.fst, ()) fun pr =>
            .let_ (op2 (.cmp .ne i32) (.var pr.fst) (.imm 0)) fun pne =>
            .jnz (.var pne.fst) (.jump jGrp ())
              (.let_ (op1 (.neg i32) (.imm 50)) fun p50 => .jump done (.var p50.fst, ()))))
          (.load i64 (.var pK) fun ld =>
          .let_ (op2 (.cmp .ne i64) (.var ld) (.imm 32)) fun pne =>
          .jnz (.var pne.fst)
            (.let_ (op1 (.neg i32) (.imm 47)) fun p47 => .jump done (.var p47.fst, ()))
            (.jump jGrp ()))) m2 := by
  rw [wpRoInd_load]; refine ⟨gV, loadVal_cell16_ro (by fperm hm2_hs2), ?_⟩
  step_ops; rw [wpRoInd_jnz]
  by_cases hp256 : gV = 0x0017#16
  · refine ⟨fun _ => ?_, fun hf => by exfalso; rw [hp256] at hf; revert hf; decide⟩
    rw [wpRoInd_load]; refine ⟨BitVec.ofNat 64 ksLen, loadVal_cell64_ro (by fperm hm2_hs2), ?_⟩
    step_ops; rw [wpRoInd_jnz]
    by_cases hkl65 : ksLen ≠ 65
    · have hbvNe65 : BitVec.ofNat 64 ksLen ≠ 65 := fun h => hkl65 (by
        have := congrArg BitVec.toNat h; rwa [bv64_ofNat_toNat (by omega)] at this)
      refine ⟨fun _ => by step_ops; rw [wpRoInd_jump]; exact hp256Bad47 hp256 hkl65,
        fun hf => absurd hbvNe65 (decide_eq_false_iff_not.mp hf)⟩
    · have hklEq65 : ksLen = 65 := Classical.byContradiction hkl65
      refine ⟨fun ht => (by simp [hklEq65] at ht), fun _ => ?_⟩
      step_ops
      rw [show BitVec.signExtend 64 (4 : BitVec 32) = 4#64 by decide,
        show (4 : BitVec 64) = 4#64 from rfl]
      have hfb_p256 : FrameBytesReadable ro m2 (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆
          cell64 pK (BitVec.ofNat 64 ksLen) ⋆ Eq m_rem) (inPtr + 4#64) (msg.drop 4) := by
        have hfbR := frameBytesReadable_submap hRm hdisj2 hfb1
        have hsl := frameBytesReadable_slice (off := 4) (n := msg.length - 4) (by omega)
          hmsgMax hfbR
        rw [List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)] at hsl
        exact frameBytesReadable_extend_sep hsl
      obtain ⟨m2_rem, hm2_eq, hm2_R⟩ := sep_eq_rem_intro (by fperm hm2_hs2 : (Eq (hs2.At hsPtr) ⋆
        (cell (t := i16) pC cV ⋆ cell (t := i16) pG gV ⋆ cell64 pK (BitVec.ofNat 64 ksLen) ⋆
          Eq m_rem)) m2)
      refine wpRoInd_call_m hP256Ks ?_
      dsimp only [hsExtractShP256KsSpec, vals, Arg.val]
      refine ⟨hs2, msg.drop 4, Eq m2_rem, hbodyL, by rw [List.length_drop]; omega, hwf, hm2_eq,
        frameBytesReadable_submap hm2_R hdisj2 hfb_p256, ?_⟩
      cases hp256Ext : extractShP256KsPure (msg.drop 4) with
      | none =>
        step_ops; rw [wpRoInd_jnz]
        refine ⟨fun ht => (by simp at ht),
          fun _ => by step_ops; rw [wpRoInd_jump]; exact hp256Bad50 hp256 hklEq65 hp256Ext⟩
      | some pk65 =>
        intro m2p hm2p_eq; step_ops; rw [wpRoInd_jnz]
        refine ⟨fun _ => ?_, fun hf => (by simp at hf)⟩
        rw [wpRoInd_jump]
        exact hp256Ok hp256 hklEq65 pk65 m2p hp256Ext (hs_replace_disj_ro hdisj2 hm2_eq hm2p_eq)
          (by have h := sep_eq_rem_elim hm2p_eq hm2_R; fperm h)
  · have hne23 : BitVec.setWidth 32 gV ≠ 23 := fun h => hp256 (by bv_omega)
    refine ⟨fun ht => absurd (decide_eq_true_eq.mp ht) hne23, fun _ => ?_⟩
    rw [wpRoInd_load]; refine ⟨BitVec.ofNat 64 ksLen, loadVal_cell64_ro (by fperm hm2_hs2), ?_⟩
    step_ops; rw [wpRoInd_jnz]
    by_cases hkl32 : ksLen ≠ 32
    · have hbvNe32 : BitVec.ofNat 64 ksLen ≠ 32 := fun h => hkl32 (by
        have := congrArg BitVec.toNat h; rwa [bv64_ofNat_toNat (by omega)] at this)
      refine ⟨fun _ => by step_ops; rw [wpRoInd_jump]; exact hxBad47 hp256 hkl32,
        fun hf => absurd hbvNe32 (decide_eq_false_iff_not.mp hf)⟩
    · have hklEq32 : ksLen = 32 := Classical.byContradiction hkl32
      refine ⟨fun ht => (by simp [hklEq32] at ht),
        fun _ => by rw [wpRoInd_jump]; exact hxOk hp256 hklEq32⟩

/-- Postcondition predicate after group validation (`Js_grp`). -/
@[expose] public def ShGrpPost (ro : RoState) (hsPtr inPtr inLen : BitVec 64)
    (hs hs2b : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
    (c : Tls13Cipher) (cipher group : BitVec 16) (R : Mem 64 → Prop) (Q : Post [i32])
    (X : XPost) : Prop :=
  let hs3 : SSL_HANDSHAKE :=
    { hs2b with
      cipher_id := cipher, hash_len := BitVec.ofNat 8 c.hash.digestLen
      key_len := BitVec.ofNat 8 c.keyLen, selected_group := group }
  if hs.state = 0#32 then
    (bt.err = false → EvpMdRo ro) ∧
    if bt.err = true ∨ (bt.md?.isSome = true ∧ cid? ≠ some c) then
      ∀ m', (HsWithTranscriptMem ro hsPtr hs3 bt cid? ⋆ R) m' → Q (-80#32, ()) m'
    else
      EvpMdRo ro ∧ bt.buffer.length < maxHashMsgBytes c.hash ∧
      let bt1 := if bt.md?.isSome then bt else (bt.initHash (UInt16.ofBitVec cipher)).2
      let trBufZero : Mem 64 → Prop := match bt.md? with
        | none =>
          Eq ((List.replicate bt.buffer.length 0).At hs.transcript.buffer) ⋆
          region (hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length)
            (bt.bufferCap - bt.buffer.length)
        | some _ => emp
      ∀ (hs4 : SSL_HANDSHAKE) (m1 : Mem 64), hs4 = hs3.set_transcript hs4.transcript →
        (HsWithTranscriptMem ro hsPtr hs4 bt1 (some c) ⋆ trBufZero ⋆ R) m1 →
        hsShInstallKeysInnerSpec ro (hsPtr, inPtr, inLen, ()) m1 Q X
  else
    ∀ m1, (HsWithTranscriptMem ro hsPtr hs3 bt cid? ⋆ R) m1 →
      hsShInstallKeysInnerSpec ro (hsPtr, inPtr, inLen, ()) m1 Q X

/-- Stage F: `hs->state == 0` `bssl_transcript_init_hash` + `hs_sh_install_keys_inner`. -/
public theorem sh_inner_tr_init_and_install_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {done3 : Cont [i32]}
    {hsPtr inPtr inLen pC pG pK : BitVec 64} {hs hs2b : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {c : Tls13Cipher}
    {cipher group : BitVec 16} {ksLen : Nat} {R R1 : Mem 64 → Prop} {m_rem m3 : Mem 64}
    (hTrInit : Γ.Has "bssl_transcript_init_hash" (bsslTranscriptInitHashSpec ro))
    (hInst : Γ.Has "hs_sh_install_keys_inner" (hsShInstallKeysInnerSpec ro))
    (hv : HsPtrValid hsPtr) (hcip : cipherIdToCipher? cipher = some c)
    (h2bSt : hs2b.state = hs.state) (h2bTr : hs2b.transcript = hs.transcript)
    (hRm : R1 m_rem) (hdisj3_m : m3.inter ro.mem = ∅)
    (hS_ro : ∀ ms, (region pC 2 ⋆ region pG 2 ⋆ region pK 8) ms → ms.inter ro.mem = ∅)
    (hpop3 : ∀ r m_out,
      (∃ m', (Eq m' ⋆ (region pC 2 ⋆ region pG 2 ⋆ region pK 8)) m_out ∧ Q r m') → done3 r m_out)
    (hrepack : ∀ hs' m', hs'.transcript = hs.transcript → (Eq (hs'.At hsPtr) ⋆ R1) m' →
      (HsWithTranscriptMem ro hsPtr hs' bt cid? ⋆ R) m')
    (hm3_full : (cell (t := i16) pC cipher ⋆ cell (t := i16) pG group ⋆
      cell64 pK (BitVec.ofNat 64 ksLen) ⋆
      Eq (({ hs2b with
        cipher_id := cipher, hash_len := BitVec.ofNat 8 c.hash.digestLen
        key_len := BitVec.ofNat 8 c.keyLen, selected_group := group }).At hsPtr) ⋆ Eq m_rem) m3)
    (hQgrp : ShGrpPost ro hsPtr inPtr inLen hs hs2b bt cid? c cipher group R Q X) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pK 8) m_out ∧
        ∃ m'_1, (Eq m'_1 ⋆ region pG 2) m' ∧ ∃ m'_2, (Eq m'_2 ⋆ region pC 2) m'_1 ∧ Q r m'_2)
      (fun g cs xs m_out =>
        (((fun m_out => (X g cs xs ⋆ region pC 2) m_out) ⋆ region pG 2) ⋆ region pK 8) m_out)
      (.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          .call (as := [i64, i64, i64]) (bs := [i32]) "hs_sh_install_keys_inner"
            (.var hsPtr, .var inPtr, .var inLen, ()) fun pr => .jump done3 (.var pr.fst, ()))
          Blocks.nil)
        fun Js =>
        .load i32 (.var hsPtr) fun ld =>
        .let_ (op2 (.cmp .eq i32) (.var ld) (.imm 0)) fun p46 =>
        .jnz (.var p46.fst)
          (.let_ (op2 (.add i64) (.var hsPtr) (.imm 48)) fun pa =>
          .load i16 (.var pC) fun ldc =>
          .call (as := [i64, i16]) (bs := [i32]) "bssl_transcript_init_hash"
            (.var pa.fst, .var ldc, ()) fun pr =>
          .let_ (op2 (.cmp .eq i32) (.var pr.fst) (.imm 0)) fun pe =>
          .jnz (.var pe.fst)
            (.let_ (op1 (.neg i32) (.imm 80)) fun p80 => .jump done3 (.var p80.fst, ()))
            (.jump Js.fst ()))
          (.jump Js.fst ())) m3 := by
  let S_stk : Mem 64 → Prop := region pC 2 ⋆ region pG 2 ⋆ region pK 8
  let hs3 : SSL_HANDSHAKE :=
    { hs2b with
      cipher_id := cipher, hash_len := BitVec.ofNat 8 c.hash.digestLen
      key_len := BitVec.ofNat 8 c.keyLen, selected_group := group }
  dsimp only [ShGrpPost] at hQgrp
  refine wpRoInd_group1_rev (ts := []) (fun () m_inst =>
    ∃ m_clean, (Eq m_clean ⋆ S_stk) m_inst ∧
      hsShInstallKeysInnerSpec ro (hsPtr, inPtr, inLen, ()) m_clean Q X) ?_ ?_
  · rintro _ ⟨⟩ m_inst ⟨m_clean, hmc_stk, hspecInst⟩
    simp only [Blocks.get]
    refine wpRoInd_call_q hInst done3 ?_ (fun r m_out h => by rw [wpRoInd_jump]; exact h)
    have hXEq : (fun g cs xs m_out =>
        (((fun m_out => (X g cs xs ⋆ region pC 2) m_out) ⋆ region pG 2) ⋆ region pK 8) m_out) =
        (fun g cs xs m_out => (X g cs xs ⋆ S_stk) m_out) := by
      funext g cs xs m_out; apply propext
      have hη : (fun m_out => (X g cs xs ⋆ region pC 2) m_out) = (X g cs xs ⋆ region pC 2) := rfl
      rw [hη]; dsimp only [S_stk]; constructor <;> intro h <;> fperm h
    rw [hXEq]
    exact hsShInstallKeysInnerSpec_frame hS_ro hmc_stk hpop3 hspecInst
  · intro jInst hjInst
    have hldSt3 : loadVal (roLoadMem ro.mem m3) i32 hsPtr = some hs3.state := by
      have h := load_hs_field_bits (ro := ro) (hs := hs3) (off := 0) (n := 32) (by decide)
        (by decide) (by simpa using SSL_HANDSHAKE.slice_state hs3) (by fperm hm3_full)
      simpa using h
    rw [wpRoInd_load]; refine ⟨_, hldSt3, ?_⟩; step_ops; rw [wpRoInd_jnz]
    have hst3 := sh_inner_cells_to_stk cipher group (BitVec.ofNat 64 ksLen)
      (Eq (hs3.At hsPtr) ⋆ Eq m_rem) m3 (by fperm hm3_full)
    by_cases hst0 : hs.state = 0#32
    · rw [ite_eq_left hst0] at hQgrp
      have h3st0 : hs3.state = 0#32 := by change hs2b.state = 0#32; rw [h2bSt, hst0]
      refine ⟨fun _ => ?_, fun hf => (by simp [h3st0] at hf)⟩
      rcases hQgrp with ⟨hmdRo, hQgrp⟩
      step_ops; rw [wpRoInd_load]; refine ⟨cipher, loadVal_cell16_ro (by fperm hm3_full), ?_⟩
      have htrPtrNe : hsPtr + 48#64 ≠ 0#64 := hsPtr_add_ne_zero hv (by decide)
      have hm3_wt : (HsWithTranscriptMem ro hsPtr hs3 bt cid? ⋆ (S_stk ⋆ R)) m3 := by
        obtain ⟨m_hs3, m_stk, hu, hd, hmhs3, hstk⟩ := sep_iff.mp hst3
        have hwt := hrepack hs3 m_hs3 h2bTr (sep_eq_rem_elim hmhs3 hRm)
        have hcomb : ((HsWithTranscriptMem ro hsPtr hs3 bt cid? ⋆ R) ⋆ S_stk) m3 :=
          sep_iff.mpr ⟨m_hs3, m_stk, hu, hd, hwt, hstk⟩
        fperm hcomb
      have getMdPtr : bt.err = false → ∃ mdPtr, ro.addr (evpMdSym c.hash) = some mdPtr :=
        fun hne => by
          have hro := hmdRo hne
          cases hh : c.hash with
          | sha256 => obtain ⟨p, _, _, ha, _⟩ := hro.1; exact ⟨p, ha⟩
          | sha384 => obtain ⟨p, _, _, ha, _⟩ := hro.2; exact ⟨p, ha⟩
      by_cases hbadTr : bt.err = true ∨ (bt.md?.isSome = true ∧ cid? ≠ some c)
      · rw [ite_eq_left hbadTr] at hQgrp
        refine wpRoInd_call_q hTrInit (fun r m' => r.1 = 0#32 ∧ m3 = m') ?_ ?_
        · dsimp only [bsslTranscriptInitHashSpec, vals, Arg.val]
          rw [show (48 : BitVec 64) = 48#64 from rfl, ite_eq_right htrPtrNe]
          refine ⟨bt, cid?, hs3.transcript.buffer, _, hsWithTranscriptMem_focus_tr hm3_wt, ?_⟩
          by_cases herr : bt.err = true
          · rw [ite_eq_left herr]; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right herr, show cipherFromId? (UInt16.ofBitVec cipher) = some c from hcip]
            obtain ⟨mdPtr, hmdAddr⟩ := getMdPtr (Bool.eq_false_iff.mpr herr)
            refine ⟨mdPtr, hmdAddr, ?_⟩
            rw [ite_eq_left (hbadTr.resolve_left herr).1,
              ite_eq_right (hbadTr.resolve_left herr).2]; exact ⟨rfl, rfl⟩
        · rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; step_ops; rw [wpRoInd_jnz]
          refine ⟨fun _ => ?_, fun hf => (by simp at hf)⟩; step_ops; rw [wpRoInd_jump]
          obtain ⟨m_hs3, m_stk, hu, hd, hmhs3, hstk⟩ := sep_iff.mp hst3
          exact hpop3 (-80#32, ()) m3 ⟨m_hs3, sep_iff.mpr ⟨m_hs3, m_stk, hu, hd, rfl, hstk⟩,
            hQgrp m_hs3 (hrepack hs3 m_hs3 h2bTr (sep_eq_rem_elim hmhs3 hRm))⟩
      · rw [ite_eq_right hbadTr] at hQgrp
        rcases hQgrp with ⟨_, hbufMax, hQok⟩
        have herrF : bt.err = false := Bool.eq_false_iff.mpr fun h => hbadTr (Or.inl h)
        have hmdOk : bt.md?.isSome = true → cid? = some c := fun hs' =>
          Classical.byContradiction fun hn => hbadTr (Or.inr ⟨hs', hn⟩)
        obtain ⟨mdPtr, hmdAddr⟩ := getMdPtr herrF
        let bt1 := if bt.md?.isSome then bt else (bt.initHash (UInt16.ofBitVec cipher)).2
        let trBufZero : Mem 64 → Prop := match bt.md? with
          | none =>
            Eq ((List.replicate bt.buffer.length 0).At hs3.transcript.buffer) ⋆
            region (hs3.transcript.buffer + BitVec.ofNat 64 bt.buffer.length)
              (bt.bufferCap - bt.buffer.length)
          | some _ => emp
        refine wpRoInd_call_q hTrInit
          (fun r m4 => r.1 = 1#32 ∧ m4.inter ro.mem = ∅ ∧
            (TranscriptStructMem ro (hsPtr + 48#64) bt1 (some c) hs3.transcript.buffer ⋆
              hsFieldFrame hs3 hsPtr 48 248 (trBufZero ⋆ (S_stk ⋆ R))) m4)
          (by dsimp only [vals, Arg.val]; rw [show (48 : BitVec 64) = 48#64 from rfl]
              exact tr_init_hash_ok_spec hv hdisj3_m hcip herrF hmdOk hmdAddr (fun _ => hbufMax)
                hm3_wt) ?_
        rintro ⟨_, ⟨⟩⟩ m4 ⟨rfl, _, hm4⟩; step_ops; rw [wpRoInd_jnz]
        refine ⟨fun ht => (by simp at ht), fun _ => ?_⟩; rw [wpRoInd_jump]
        have hbt1_md : bt1.md? = some c.hash := by
          dsimp only [bt1]; split
          · rename_i hs'; obtain ⟨htr0, _⟩ := hsWithTranscriptMem_to_hs hm3_wt
            cases hmd : bt.md? with
            | none => simp [hmd] at hs'
            | some h =>
              unfold TranscriptStructMem at htr0; rw [hmd] at htr0
              obtain ⟨c0, _, hc0, hch, _, _, _⟩ := htr0.2.2
              rw [hmdOk hs'] at hc0; cases hc0; rw [hch]
          · unfold BufferedTranscript.initHash
            rw [show (bt.err || bt.md?.isSome) = false by simp [herrF, ‹_›],
              show cipherFromId? (UInt16.ofBitVec cipher) = some c from hcip]; rfl
        obtain ⟨hs4, _, hhs4, hm4_wt⟩ := hsWithTranscriptMem_repack_tr (bt' := bt1)
          (cid'? := some c)
          (by rw [hbt1_md]; simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, emp_sep]
              exact hm4)
        have hbufEq : hs3.transcript.buffer = hs.transcript.buffer := by
          change hs2b.transcript.buffer = _; rw [h2bTr]
        obtain ⟨m_cl, m_stk, hu, hd, hcl, hstk⟩ := sep_iff.mp (by
          fperm hm4_wt : ((HsWithTranscriptMem ro hsPtr hs4 bt1 (some c) ⋆ trBufZero ⋆ R) ⋆
            S_stk) m4)
        exact hjInst () m4 ⟨m_cl, sep_iff.mpr ⟨m_cl, m_stk, hu, hd, rfl, hstk⟩,
          hQok hs4 m_cl hhs4 (by dsimp only [trBufZero] at hcl; rw [hbufEq] at hcl; exact hcl)⟩
    · rw [ite_eq_right hst0] at hQgrp
      have h3stNe : hs3.state ≠ 0#32 := by change hs2b.state ≠ 0#32; rw [h2bSt]; exact hst0
      refine ⟨fun ht => absurd (decide_eq_true_eq.mp ht) h3stNe, fun _ => ?_⟩; rw [wpRoInd_jump]
      obtain ⟨m_hs3, m_stk, hu, hd, hmhs3, hstk⟩ := sep_iff.mp hst3
      exact hjInst () m3 ⟨m_hs3, sep_iff.mpr ⟨m_hs3, m_stk, hu, hd, rfl, hstk⟩,
        hQgrp m_hs3 (hrepack hs3 m_hs3 h2bTr (sep_eq_rem_elim hmhs3 hRm))⟩

/-- Stage G: store `cipher_id`, `hash_len`, `key_len`, `selected_group`, then run Stage F. -/
public theorem sh_inner_meta_and_install_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {done3 : Cont [i32]}
    {hsPtr inPtr inLen pC pG pK : BitVec 64} {hs hs2b : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {c : Tls13Cipher}
    {cipher group : BitVec 16} {ksLen : Nat} {R R1 : Mem 64 → Prop} {m m_rem m_g2 : Mem 64}
    (hTrInit : Γ.Has "bssl_transcript_init_hash" (bsslTranscriptInitHashSpec ro))
    (hInst : Γ.Has "hs_sh_install_keys_inner" (hsShInstallKeysInnerSpec ro))
    (hv : HsPtrValid hsPtr) (hdisj : m.inter ro.mem = ∅) (hm_eq : (Eq (hs.At hsPtr) ⋆ Eq m_rem) m)
    (hcip : cipherIdToCipher? cipher = some c)
    (h2bSt : hs2b.state = hs.state) (h2bTr : hs2b.transcript = hs.transcript) (hRm : R1 m_rem)
    (hS_ro : ∀ ms, (region pC 2 ⋆ region pG 2 ⋆ region pK 8) ms → ms.inter ro.mem = ∅)
    (hpop3 : ∀ r m_out,
      (∃ m', (Eq m' ⋆ (region pC 2 ⋆ region pG 2 ⋆ region pK 8)) m_out ∧ Q r m') → done3 r m_out)
    (hrepack : ∀ hs' m', hs'.transcript = hs.transcript → (Eq (hs'.At hsPtr) ⋆ R1) m' →
      (HsWithTranscriptMem ro hsPtr hs' bt cid? ⋆ R) m')
    (hmg2 : (cell (t := i16) pC cipher ⋆ cell (t := i16) pG group ⋆
      cell64 pK (BitVec.ofNat 64 ksLen) ⋆ Eq (hs2b.At hsPtr) ⋆ Eq m_rem) m_g2)
    (hQgrp : ShGrpPost ro hsPtr inPtr inLen hs hs2b bt cid? c cipher group R Q X) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pK 8) m_out ∧
        ∃ m'_1, (Eq m'_1 ⋆ region pG 2) m' ∧ ∃ m'_2, (Eq m'_2 ⋆ region pC 2) m'_1 ∧ Q r m'_2)
      (fun g cs xs m_out =>
        (((fun m_out => (X g cs xs ⋆ region pC 2) m_out) ⋆ region pG 2) ⋆ region pK 8) m_out)
      (.load i16 (.var pC) fun ld =>
        .let_ (op2 (.add i64) (.var hsPtr) (.imm 8)) fun p38 =>
        .store (t := i16) (.var ld) (.var p38.fst)
          (.group (sig := [[i32]])
            (fun _ => Blocks.cons (fun p39 =>
              .let_ (op2 (.add i64) (.var hsPtr) (.imm 14)) fun p40 =>
              .let_ (op1 (.trunc 32 8) (.var p39.fst)) fun p41 =>
              .store (t := i8) (.var p41.fst) (.var p40.fst)
                (.group (sig := [[i32]])
                  (fun _ => Blocks.cons (fun p42 =>
                    .let_ (op2 (.add i64) (.var hsPtr) (.imm 15)) fun p43 =>
                    .let_ (op1 (.trunc 32 8) (.var p42.fst)) fun p44 =>
                    .store (t := i8) (.var p44.fst) (.var p43.fst)
                      (.load i16 (.var pG) fun ldg =>
                      .let_ (op2 (.add i64) (.var hsPtr) (.imm 2456)) fun p45 =>
                      .store (t := i16) (.var ldg) (.var p45.fst)
                        (.group (sig := [[]])
                          (fun _ => Blocks.cons (fun _ =>
                            .call (as := [i64, i64, i64]) (bs := [i32]) "hs_sh_install_keys_inner"
                              (.var hsPtr, .var inPtr, .var inLen, ()) fun pr =>
                              .jump done3 (.var pr.fst, ())) Blocks.nil)
                          fun Js =>
                          .load i32 (.var hsPtr) fun lds =>
                          .let_ (op2 (.cmp .eq i32) (.var lds) (.imm 0)) fun p46 =>
                          .jnz (.var p46.fst)
                            (.let_ (op2 (.add i64) (.var hsPtr) (.imm 48)) fun pa =>
                            .load i16 (.var pC) fun ldc =>
                            .call (as := [i64, i16]) (bs := [i32]) "bssl_transcript_init_hash"
                              (.var pa.fst, .var ldc, ()) fun pr =>
                            .let_ (op2 (.cmp .eq i32) (.var pr.fst) (.imm 0)) fun pe =>
                            .jnz (.var pe.fst)
                              (.let_ (op1 (.neg i32) (.imm 80)) fun p80 =>
                                .jump done3 (.var p80.fst, ()))
                              (.jump Js.fst ()))
                            (.jump Js.fst ())))) Blocks.nil)
                  fun Js =>
                  .load i16 (.var pC) fun ldc =>
                  .let_ (op1 (.zext 16 32) (.var ldc)) fun pz =>
                  .let_ (op2 (.cmp .eq i32) (.var pz.fst) (.imm 4865)) fun pe =>
                  .jnz (.var pe.fst) (.jump Js.fst (.imm 16, ())) (.jump Js.fst (.imm 32, ()))))
              Blocks.nil)
            fun Js =>
            .load i16 (.var pC) fun ldc =>
            .let_ (op1 (.zext 16 32) (.var ldc)) fun pz =>
            .let_ (op2 (.cmp .eq i32) (.var pz.fst) (.imm 4866)) fun pe =>
            .jnz (.var pe.fst) (.jump Js.fst (.imm 48, ()))
              (.jump Js.fst (.imm 32, ())))) m_g2 := by
  have hc_hl : (if cipher = 0x1302#16 then (48#8 : BitVec 8) else 32#8) =
      BitVec.ofNat 8 c.hash.digestLen := (cipherIdToCipher?_hash_len_bv hcip).symm
  have hc_kl : (if cipher = 0x1301#16 then (16#8 : BitVec 8) else 32#8) =
      BitVec.ofNat 8 c.keyLen := (cipherIdToCipher?_key_len_bv hcip).symm
  rw [wpRoInd_load]; refine ⟨cipher, loadVal_cell16_ro (by fperm hmg2), ?_⟩
  have hm_g2_hs : (Eq (hs2b.At hsPtr) ⋆ (cell (t := i16) pC cipher ⋆ cell (t := i16) pG group ⋆
      cell64 pK (BitVec.ofNat 64 ksLen) ⋆ Eq m_rem)) m_g2 := by fperm hmg2
  obtain ⟨m_rem_g, hmg_eq, hmg_R⟩ := sep_eq_rem_intro hm_g2_hs
  sym =>
    fstep; fstep
    ftactic =>
      let hs2c := hs2b.set_cipher_id cipher
      refine capture_mem (P := Eq (hs2c.At hsPtr) ⋆ Eq m_rem_g) (by dsimp only [hs2c]; fperm)
        fun m_c3 hm_c3 => ?_
      have hmc3_full := sep_eq_rem_elim hm_c3 hmg_R
      refine wpRoInd_group1_rev (ts := [i32])
        (fun (hl32, ()) m_hl => m_c3 = m_hl ∧ BitVec.setWidth 8 hl32 =
          BitVec.ofNat 8 c.hash.digestLen) ?_ ?_
      · rintro _ ⟨hl32, ⟨⟩⟩ _ ⟨rfl, hhlEq⟩; simp only [Blocks.get]; clear hm_g2_hs hmg2 hmg_eq
        sym =>
          fstep; fstep; fstep
          ftactic =>
            let hs2d := hs2c.set_hash_len (BitVec.ofNat 8 c.hash.digestLen)
            refine capture_mem (P := Eq (hs2d.At hsPtr) ⋆ Eq m_rem_g)
              (by dsimp only [hs2d]; rw [← hhlEq]; fperm) fun m_d3 hm_d3 => ?_
            have hmd3_full := sep_eq_rem_elim hm_d3 hmg_R
            refine wpRoInd_group1_rev (ts := [i32])
              (fun (kl32, ()) m_kl => m_d3 = m_kl ∧ BitVec.setWidth 8 kl32 =
                BitVec.ofNat 8 c.keyLen) ?_ ?_
            · rintro _ ⟨kl32, ⟨⟩⟩ _ ⟨rfl, hklEq⟩; simp only [Blocks.get]; clear hm_c3 hmc3_full
              sym =>
                fstep; fstep; fstep
                ftactic =>
                  let hs2e := hs2d.set_key_len (BitVec.ofNat 8 c.keyLen)
                  refine capture_mem (P := Eq (hs2e.At hsPtr) ⋆ Eq m_rem_g)
                    (by dsimp only [hs2e]; rw [← hklEq]; fperm) fun m_e3 hm_e3 => ?_
                  have hme3_full := sep_eq_rem_elim hm_e3 hmg_R
                  rw [wpRoInd_load]; refine ⟨group, loadVal_cell16_ro (by fperm hme3_full), ?_⟩
                  clear hm_d3 hmd3_full
                  sym =>
                    fstep; fstep
                    ftactic =>
                      let hs3 : SSL_HANDSHAKE :=
                        { hs2b with
                          cipher_id := cipher, hash_len := BitVec.ofNat 8 c.hash.digestLen
                          key_len := BitVec.ofNat 8 c.keyLen, selected_group := group }
                      refine capture_mem (P := Eq (hs3.At hsPtr) ⋆ Eq m_rem_g)
                        (by rw [← show hs2e.set_selected_group group = hs3 from rfl]; fperm)
                        fun m3 hm3_hs3 => ?_
                      have hm3_full : (cell (t := i16) pC cipher ⋆ cell (t := i16) pG group ⋆
                          cell64 pK (BitVec.ofNat 64 ksLen) ⋆ Eq (hs3.At hsPtr) ⋆ Eq m_rem) m3 := by
                        have h := sep_eq_rem_elim hm3_hs3 hmg_R; fperm h
                      have hdisj3_m : m3.inter ro.mem = ∅ := by
                        have hst3 := sh_inner_cells_to_stk cipher group (BitVec.ofNat 64 ksLen)
                          (Eq (hs3.At hsPtr) ⋆ Eq m_rem) m3 (by fperm hm3_full)
                        obtain ⟨m_hs3, m_stk, hu, hd, hmhs3, hstk⟩ := sep_iff.mp hst3
                        exact sep_inter_ro_empty (hs_replace_disj_ro hdisj hm_eq hmhs3)
                          (hS_ro m_stk hstk) (sep_iff.mpr ⟨m_hs3, m_stk, hu, hd, rfl, rfl⟩)
                      exact sh_inner_tr_init_and_install_wp hTrInit hInst hv hcip h2bSt h2bTr hRm
                        hdisj3_m hS_ro hpop3 hrepack hm3_full hQgrp
            · intro jKl hjKl
              rw [wpRoInd_load]; refine ⟨cipher, loadVal_cell16_ro (by fperm hmd3_full), ?_⟩
              step_ops; rw [wpRoInd_jnz]
              by_cases hc1 : cipher = 0x1301#16
              · rw [ite_eq_left hc1] at hc_kl
                refine ⟨fun _ => (by
                    rw [wpRoInd_jump]; exact hjKl (16, ()) m_d3 ⟨rfl, by rw [← hc_kl]; decide⟩),
                  fun hf => (by simp [hc1] at hf)⟩
              · rw [ite_eq_right hc1] at hc_kl
                have hne : BitVec.setWidth 32 cipher ≠ 4865 := fun h => hc1 (by bv_omega)
                refine ⟨fun ht => absurd (decide_eq_true_eq.mp ht) hne,
                  fun _ => (by
                    rw [wpRoInd_jump]; exact hjKl (32, ()) m_d3 ⟨rfl, by rw [← hc_kl]; decide⟩)⟩
      · intro jHl hjHl
        rw [wpRoInd_load]; refine ⟨cipher, loadVal_cell16_ro (by fperm hmc3_full), ?_⟩
        step_ops; rw [wpRoInd_jnz]
        by_cases hc2 : cipher = 0x1302#16
        · rw [ite_eq_left hc2] at hc_hl
          refine ⟨fun _ => (by
              rw [wpRoInd_jump]; exact hjHl (48, ()) m_c3 ⟨rfl, by rw [← hc_hl]; decide⟩),
            fun hf => (by simp [hc2] at hf)⟩
        · rw [ite_eq_right hc2] at hc_hl
          have hne : BitVec.setWidth 32 cipher ≠ 4866 := fun h => hc2 (by bv_omega)
          refine ⟨fun ht => absurd (decide_eq_true_eq.mp ht) hne,
            fun _ => (by
              rw [wpRoInd_jump]; exact hjHl (32, ()) m_c3 ⟨rfl, by rw [← hc_hl]; decide⟩)⟩

#assert_std3 sh_inner_S_ro
#assert_std3 sh_inner_cells_to_stk
#assert_std3 sh_inner_repack_pk
#assert_std3 sh_inner_br_of_hs
#assert_std3 sh_inner_copy_sr_repack
#assert_std3 sh_inner_parse_err_wp
#assert_std3 sh_inner_sid_check_wp
#assert_std3 sh_inner_hrr_cipher_wp
#assert_std3 sh_inner_want_grp_wp
#assert_std3 sh_inner_p256_or_x25519_wp
#assert_std3 sh_inner_tr_init_and_install_wp
#assert_std3 sh_inner_meta_and_install_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
