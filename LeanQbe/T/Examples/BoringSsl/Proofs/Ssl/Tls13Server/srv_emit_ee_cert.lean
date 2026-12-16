/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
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

/-!
# WP Soundness Proof for `srv_emit_ee_cert`
(`Proofs.Ssl.Tls13Server.srv_emit_ee_cert`)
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

private theorem sep_eq_to_R_ee {P R : Mem 64 → Prop} {mR m : Mem 64} (hR : R mR)
    (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m :=
  sep_mono_r (fun _ (heq : mR = _) => heq ▸ hR) hm

private theorem sep_tail_readable {P1 P2 Q : Mem 64 → Prop} {m1 m2 mr : Mem 64}
    (h1 : (P1 ⋆ Eq m1) mr) (h2 : (P2 ⋆ Eq m2) m1) (h3 : ∃ R', (Q ⋆ R') m2) :
    ∃ R'', (Q ⋆ R'') mr := by
  obtain ⟨a, _, hua, hda, ha, rfl⟩ := sep_iff.mp h1
  obtain ⟨b, _, hub, hdb, hb, rfl⟩ := sep_iff.mp h2
  obtain ⟨R', hR'⟩ := h3
  have hA : (P2 ⋆ (Q ⋆ R')) m1 := sep_iff.mpr ⟨b, m2, hub, hdb, hb, hR'⟩
  have hB : (P1 ⋆ (P2 ⋆ (Q ⋆ R'))) mr := sep_iff.mpr ⟨a, m1, hua, hda, ha, hA⟩
  exact ⟨_, by fperm hB⟩

private theorem wpRoInd_join_ee {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {b : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hjoin : ∀ xs m', Inv xs m' → wpRoInd ro Γ Ψ Q X (b xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (fun _ => .cons b .nil) entry) m :=
  FC.Head.wpRoInd_unroll_group fun J hJ => hentry J fun xs m' hi => hJ xs m' (hjoin xs m' hi)

private theorem region6_to_cells (p : BitVec 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 6 ⋆ F) m) :
    ∃ b0 b1 b2 b3 b4 b5 : UInt8,
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
       cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆
       cell (t := i8) (p + 4#64) b4.toBitVec ⋆ cell (t := i8) (p + 5#64) b5.toBitVec ⋆ F) m := by
  obtain ⟨bs, hbs, hm1⟩ := region_sep_elim hm
  match bs, hbs with
  | [b0, b1, b2, b3, b4, b5], _ =>
    refine ⟨b0, b1, b2, b3, b4, b5, ?_⟩
    change (bytes p [b0, b1, b2, b3, b4, b5] ⋆ F) m at hm1
    rw [bytes_cons_eq_cell_i8 p b0 [b1, b2, b3, b4, b5] (by simp),
      bytes_cons_eq_cell_i8 (p + 1#64) b1 [b2, b3, b4, b5] (by simp),
      bytes_cons_eq_cell_i8 (p + 1#64 + 1#64) b2 [b3, b4, b5] (by simp),
      bytes_cons_eq_cell_i8 (p + 1#64 + 1#64 + 1#64) b3 [b4, b5] (by simp),
      bytes_cons_eq_cell_i8 (p + 1#64 + 1#64 + 1#64 + 1#64) b4 [b5] (by simp),
      bytes_cons_eq_cell_i8 (p + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) b5 [] (by simp),
      bytes_nil_eq_emp, sep_emp] at hm1
    simp only [BitVec.add_assoc] at hm1; fperm hm1

private theorem ee_cells_eq_bytes (p : BitVec 64) :
    (cell (t := i8) p 8#8 ⋆ cell (t := i8) (p + 1#64) 0#8 ⋆
     cell (t := i8) (p + 2#64) 0#8 ⋆ cell (t := i8) (p + 3#64) 2#8 ⋆
     cell (t := i8) (p + 4#64) 0#8 ⋆ cell (t := i8) (p + 5#64) 0#8) =
    Eq (srvEeMsgBytes.At p) := by
  change _ = bytes p [8, 0, 0, 2, 0, 0]
  rw [bytes_cons_eq_cell_i8 p 8 [0, 0, 2, 0, 0] (by simp),
    bytes_cons_eq_cell_i8 (p + 1#64) 0 [0, 2, 0, 0] (by simp),
    bytes_cons_eq_cell_i8 (p + 1#64 + 1#64) 0 [2, 0, 0] (by simp),
    bytes_cons_eq_cell_i8 (p + 1#64 + 1#64 + 1#64) 2 [0, 0] (by simp),
    bytes_cons_eq_cell_i8 (p + 1#64 + 1#64 + 1#64 + 1#64) 0 [0] (by simp),
    bytes_cons_eq_cell_i8 (p + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) 0 [] (by simp),
    bytes_nil_eq_emp, sep_emp]
  simp only [BitVec.add_assoc, sep_assoc]; rfl

private theorem region_cert_split (p : BitVec 64) (dlen wlim : Nat)
    (hle : 13 + dlen ≤ wlim) (hmax : wlim ≤ 2 ^ 64) :
    region p wlim =
      (region p 1 ⋆ region (p + 1#64) 3 ⋆ region (p + 4#64) 1 ⋆
       region (p + 5#64) 3 ⋆ region (p + 8#64) 3 ⋆ region (p + 11#64) dlen ⋆
       region (p + 11#64 + BitVec.ofNat 64 dlen) 1 ⋆
       region (p + 12#64 + BitVec.ofNat 64 dlen) 1 ⋆
       region (p + BitVec.ofNat 64 (13 + dlen)) (wlim - (13 + dlen))) := by
  have hsum : ([1, 3, 1, 3, 3, dlen, 1, 1, wlim - (13 + dlen)] : List Nat).sum = wlim := by
    simp only [List.sum_cons, List.sum_nil]; omega
  conv => lhs; rw [← hsum, ← regionList_eq p _ (by omega)]
  dsimp only [regionList]
  simp only [sep_emp, BitVec.add_assoc, sep_assoc,
    show (1#64 : BitVec 64) + 3#64 = 4#64 from rfl,
    show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
    show (5#64 : BitVec 64) + 3#64 = 8#64 from rfl,
    show (8#64 : BitVec 64) + 3#64 = 11#64 from rfl]
  rw [show p + (11#64 + BitVec.ofNat 64 dlen) = p + 11#64 + BitVec.ofNat 64 dlen by bv_omega,
    show p + (11#64 + (BitVec.ofNat 64 dlen + 1#64)) =
      p + (12#64 + BitVec.ofNat 64 dlen) by bv_omega,
    show p + (11#64 + (BitVec.ofNat 64 dlen + (1#64 + 1#64))) =
      p + BitVec.ofNat 64 (13 + dlen) by
      have : BitVec.ofNat 64 (13 + dlen) = 13#64 + BitVec.ofNat 64 dlen := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [this]; bv_omega]

private theorem cert_msg_pack (p : BitVec 64) (certDer : List UInt8)
    (hmax : 13 + certDer.length < 2 ^ 64) :
    (cell (t := i8) p 11#8 ⋆
     Eq ((u24BeBytes (BitVec.ofNat 64 (9 + certDer.length))).At (p + 1#64)) ⋆
     cell (t := i8) (p + 4#64) 0#8 ⋆
     Eq ((u24BeBytes (BitVec.ofNat 64 (5 + certDer.length))).At (p + 5#64)) ⋆
     Eq ((u24BeBytes (BitVec.ofNat 64 certDer.length)).At (p + 8#64)) ⋆
     Eq (certDer.At (p + 11#64)) ⋆
     cell (t := i8) (p + 11#64 + BitVec.ofNat 64 certDer.length) 0#8 ⋆
     cell (t := i8) (p + 12#64 + BitVec.ofNat 64 certDer.length) 0#8) =
    Eq ((srvCertMsgBytes certDer).At p) := by
  have hb1 : u24BeBytes (BitVec.ofNat 64 (9 + certDer.length)) =
      encodeU24BE (9 + certDer.length) := by
    simp [u24BeBytes, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 9 + certDer.length < 2 ^ 64)]
  have hb2 : u24BeBytes (BitVec.ofNat 64 (5 + certDer.length)) =
      encodeU24BE (5 + certDer.length) := by
    simp [u24BeBytes, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 5 + certDer.length < 2 ^ 64)]
  have hb3 : u24BeBytes (BitVec.ofNat 64 certDer.length) = encodeU24BE certDer.length := by
    simp [u24BeBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : certDer.length < 2 ^ 64)]
  have hfl : ([[11], encodeU24BE (9 + certDer.length), [0], encodeU24BE (5 + certDer.length),
      encodeU24BE certDer.length, certDer, [0], [0]] : List (List UInt8)).flatten =
      srvCertMsgBytes certDer := by
    simp [srvCertMsgBytes, List.append_assoc]
  have hL : (srvCertMsgBytes certDer).length = 13 + certDer.length := by
    simp [srvCertMsgBytes, encodeU24BE]; omega
  rw [hb1, hb2, hb3]
  change _ = bytes p (srvCertMsgBytes certDer)
  rw [← hfl, ← bytesList_eq p _ (by rw [hfl, hL]; omega)]
  dsimp only [bytesList]
  have hl24 : ∀ n, (encodeU24BE n).length = 3 := fun _ => rfl
  simp only [cell_i8_eq_bytes, List.length_singleton, hl24, sep_emp, BitVec.add_assoc, sep_assoc,
    show (1#64 : BitVec 64) + 3#64 = 4#64 from rfl,
    show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
    show (5#64 : BitVec 64) + 3#64 = 8#64 from rfl,
    show (8#64 : BitVec 64) + 3#64 = 11#64 from rfl,
    show p + (11#64 + (BitVec.ofNat 64 certDer.length + 1#64)) =
      p + (12#64 + BitVec.ofNat 64 certDer.length) by bv_omega]
  rfl

private theorem out_add_ne_zero {outWire pos outCap : BitVec 64}
    (hNN : outWire ≠ 0#64) (hMax : outWire.toNat + outCap.toNat < 2 ^ 64)
    (hLe : pos.toNat ≤ outCap.toNat) : outWire + pos ≠ 0#64 := by
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : outWire.toNat + pos.toNat < 2 ^ 64)] at h1
  have hwn : outWire.toNat ≠ 0 := fun hz => hNN (BitVec.eq_of_toNat_eq hz)
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  omega

private theorem srvWorkMem_of_nonnull {hs : SSL_HANDSHAKE} {hsBufBs : List UInt8}
    (hnn : hs.work_buf ≠ 0#64) :
    SrvWorkMem hs hsBufBs = (region hs.work_buf (srvWlim hs) ⋆ HsBufMem hs hsBufBs) := by
  rw [SrvWorkMem, ite_eq_right hnn]

private theorem srvWlim_lt_pow64 (hs : SSL_HANDSHAKE) : srvWlim hs < 2 ^ 64 := by
  unfold srvWlim; split
  · exact (hs.hs_buf - hs.work_buf).isLt
  · exact hs.work_cap.isLt

private theorem region1_to_cell (p : BitVec 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 1 ⋆ F) m) : ∃ b : UInt8, (cell (t := i8) p b.toBitVec ⋆ F) m := by
  obtain ⟨bs, hbs, hm1⟩ := region_sep_elim hm
  match bs, hbs with
  | [b], _ => exact ⟨b, by rw [byte_At_eq_cell_i8] at hm1; exact hm1⟩

private theorem ee_cert_split_disj {ro : RoState}
    {ctxPtr outWire pos0 pos1 outLenPtr outCap : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hs1 : SSL_HANDSHAKE} {hsBufBs trBuf1 eeRec : List UInt8}
    {mR m2 : Mem 64} (hDisj2 : m2.inter ro.mem = ∅)
    (hm2Ctx : (Eq ((ctx.set_hs hs1).At ctxPtr) ⋆ region ctx.hs.work_buf (srvWlim ctx.hs) ⋆
      HsBufMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf1 ⋆
      Eq (eeRec.At (outWire + pos0)) ⋆ region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆
      cell64 outLenPtr pos1 ⋆ Eq mR) m2) :
    ∃ mRest2 : Mem 64,
      (HsBufMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf1 ⋆
        Eq (eeRec.At (outWire + pos0)) ⋆
        region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆ Eq mR) mRest2 ∧
      (region ctx.hs.work_buf (srvWlim ctx.hs) ⋆ Eq ((ctx.set_hs hs1).At ctxPtr) ⋆
        cell64 outLenPtr pos1 ⋆ Eq mRest2) m2 ∧
      (∀ m' : Mem 64,
        (region ctx.hs.work_buf (srvWlim ctx.hs) ⋆ Eq ((ctx.set_hs hs1).At ctxPtr) ⋆
          cell64 outLenPtr pos1 ⋆ Eq mRest2) m' → m'.inter ro.mem = ∅) := by
  let ctx1 := ctx.set_hs hs1
  have hm2Split : (region ctx.hs.work_buf (srvWlim ctx.hs) ⋆
      ((Eq (ctx1.At ctxPtr) ⋆ cell64 outLenPtr pos1) ⋆
      (HsBufMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf1 ⋆
       Eq (eeRec.At (outWire + pos0)) ⋆
       region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆ Eq mR))) m2 := by fperm hm2Ctx
  obtain ⟨mW, mRest, huW, hdW, hW, hRest⟩ := sep_iff.mp hm2Split
  obtain ⟨mCL, mRest2, huCL, hdCL, hCL, hRest2⟩ := sep_iff.mp hRest
  have hdRestAll : mRest.inter ro.mem = ∅ := inter_of_union_right (huW ▸ hDisj2)
  have hdCL_ro : mCL.inter ro.mem = ∅ := inter_of_union_left (huCL ▸ hdRestAll)
  have hdR2_ro : mRest2.inter ro.mem = ∅ := inter_of_union_right (huCL ▸ hdRestAll)
  have hmReg : (region ctx.hs.work_buf (srvWlim ctx.hs) ⋆
      ((Eq (ctx1.At ctxPtr) ⋆ cell64 outLenPtr pos1) ⋆ Eq mRest2)) m2 :=
    sep_iff.mpr ⟨mW, mRest, huW, hdW, hW, sep_iff.mpr ⟨mCL, mRest2, huCL, hdCL, hCL, rfl⟩⟩
  refine ⟨mRest2, hRest2, by fperm hmReg, fun m' hm' => ?_⟩
  refine sep_inter_empty_same_region hmReg hDisj2 (by fperm hm') ?_
  intro mr hmr
  obtain ⟨m1a, _, hu1a, _, h1a, rfl⟩ := sep_iff.mp hmr
  obtain ⟨_, _, hu0a, _, rfl, hL0⟩ := sep_iff.mp hCL
  obtain ⟨_, _, hu1b, _, rfl, hL1⟩ := sep_iff.mp h1a
  rw [← hu1a, ← hu1b]
  have hL0eq : (Int.toBytes 8 pos1.toInt).At outLenPtr = _ := hL0
  have hL1eq : (Int.toBytes 8 pos1.toInt).At outLenPtr = _ := hL1
  have hd1b : ((ctx1.At ctxPtr).union ((Int.toBytes 8 pos1.toInt).At outLenPtr)).inter ro.mem =
      ∅ := by rwa [hL0eq, hu0a]
  rw [← hL1eq]; exact inter_union_empty hd1b hdR2_ro

private theorem ee_cert_m7_to_wlim {wmsg v1 v2 v3 : BitVec 64} {dlen wlim : Nat}
    {b11 b12 : BitVec 8} {F : Mem 64 → Prop} {m : Mem 64}
    (hle : 13 + dlen ≤ wlim) (hmax : wlim ≤ 2 ^ 64)
    (hm : (cell (t := i8) wmsg 11#8 ⋆
      Eq ((u24BeBytes v1).At (wmsg + 1#64)) ⋆
      cell (t := i8) (wmsg + 4#64) 0#8 ⋆
      Eq ((u24BeBytes v2).At (wmsg + 5#64)) ⋆
      Eq ((u24BeBytes v3).At (wmsg + 8#64)) ⋆
      region (wmsg + 11#64) dlen ⋆
      cell (t := i8) (wmsg + 11#64 + BitVec.ofNat 64 dlen) b11 ⋆
      cell (t := i8) (wmsg + 12#64 + BitVec.ofNat 64 dlen) b12 ⋆
      region (wmsg + BitVec.ofNat 64 (13 + dlen)) (wlim - (13 + dlen)) ⋆ F) m) :
    (region wmsg wlim ⋆ F) m := by
  rw [region_cert_split wmsg dlen wlim hle hmax]
  have hl1 : (u24BeBytes v1).length = 3 := u24BeBytes_length v1
  have hl2 : (u24BeBytes v2).length = 3 := u24BeBytes_length v2
  have hl3 : (u24BeBytes v3).length = 3 := u24BeBytes_length v3
  framecalc using hm

private theorem ee_cert_repack_m2_out_merged {ctxPtr outWire pos0 pos1 outLenPtr outCap : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hs1 : SSL_HANDSHAKE} {hsBufBs trBuf1 eeRec : List UInt8}
    {R : Mem 64 → Prop} {mR m2 : Mem 64}
    (hWbNN : ctx.hs.work_buf ≠ 0#64) (hPos1Eq : pos1 = pos0 + BitVec.ofNat 64 eeRec.length)
    (hPos1Nat : pos1.toNat = pos0.toNat + eeRec.length) (hPos1Le : pos1.toNat ≤ outCap.toNat)
    (hR : R mR)
    (hm2Ctx : (Eq ((ctx.set_hs hs1).At ctxPtr) ⋆ region ctx.hs.work_buf (srvWlim ctx.hs) ⋆
      HsBufMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf1 ⋆
      Eq (eeRec.At (outWire + pos0)) ⋆ region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆
      cell64 outLenPtr pos1 ⋆ Eq mR) m2) :
    (Eq ((ctx.set_hs hs1).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf1 ⋆
      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos1 ⋆ R) m2 := by
  have hOutAddr : outWire + pos0 + BitVec.ofNat 64 eeRec.length = outWire + pos1 := by
    rw [hPos1Eq, BitVec.add_assoc]
  have h1 := srv_region_merge_eq (p := outWire + pos0) (bs := eeRec)
    (rem := outCap.toNat - pos1.toNat) (by have := outCap.isLt; omega)
    (by rw [hOutAddr]; fperm hm2Ctx)
  rw [show eeRec.length + (outCap.toNat - pos1.toNat) = outCap.toNat - pos0.toNat by omega] at h1
  have h2 : ((Eq ((ctx.set_hs hs1).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf1 ⋆
      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
      cell64 outLenPtr pos1) ⋆ Eq mR) m2 := by
    rw [srvWorkMem_of_nonnull hWbNN]; fperm h1
  fperm (sep_eq_to_R_ee hR h2)

private theorem ee_cert_repack_m10_ok {ctxPtr outWire pos0 pos1 pos2 outLenPtr outCap : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hs2 : SSL_HANDSHAKE}
    {certDer hsBufBs trBuf2 eeRec certRec : List UInt8} {R : Mem 64 → Prop} {mR m10 : Mem 64}
    (hWbNN : ctx.hs.work_buf ≠ 0#64) (hWlim2 : 13 + certDer.length ≤ srvWlim ctx.hs)
    (hPos1Eq : pos1 = pos0 + BitVec.ofNat 64 eeRec.length)
    (hOutNoOv : eeRec.length + certRec.length < 2 ^ 64) (hR : R mR)
    (hm10 : (Eq (hs2.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf2 ⋆
      Eq (certRec.At (outWire + pos1)) ⋆ region (outWire + pos2) (outCap.toNat - pos2.toNat) ⋆
      cell64 outLenPtr pos2 ⋆
      Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
      Eq ((srvCertMsgBytes certDer).At ctx.hs.work_buf) ⋆
      region (ctx.hs.work_buf + BitVec.ofNat 64 (13 + certDer.length))
        (srvWlim ctx.hs - (13 + certDer.length)) ⋆
      HsBufMem ctx.hs hsBufBs ⋆ Eq (eeRec.At (outWire + pos0)) ⋆ Eq mR) m10) :
    (Eq ((ctx.set_hs hs2).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf2 ⋆ Eq ((eeRec ++ certRec).At (outWire + pos0)) ⋆
      region (outWire + pos2) (outCap.toNat - pos2.toNat) ⋆ cell64 outLenPtr pos2 ⋆ R) m10 := by
  have hWlimLt := srvWlim_lt_pow64 ctx.hs
  have hCertL : (srvCertMsgBytes certDer).length = 13 + certDer.length := by
    simp [srvCertMsgBytes, encodeU24BE]; omega
  have hWspMerge : region ctx.hs.work_buf (srvWlim ctx.hs) =
      (region ctx.hs.work_buf (13 + certDer.length) ⋆
       region (ctx.hs.work_buf + BitVec.ofNat 64 (13 + certDer.length))
         (srvWlim ctx.hs - (13 + certDer.length))) := by
    conv => lhs; rw [show srvWlim ctx.hs = (13 + certDer.length) +
      (srvWlim ctx.hs - (13 + certDer.length)) by omega]
    exact region_split (by omega)
  have hOutCat : Eq ((eeRec ++ certRec).At (outWire + pos0)) =
      (Eq (eeRec.At (outWire + pos0)) ⋆ Eq (certRec.At (outWire + pos1))) := by
    rw [Mem.At_append_sep eeRec certRec (outWire + pos0) (Nat.le_of_lt hOutNoOv), hPos1Eq,
      BitVec.add_assoc]
  have h1 : ((Eq ((ctx.set_hs hs2).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf2 ⋆ Eq ((eeRec ++ certRec).At (outWire + pos0)) ⋆
      region (outWire + pos2) (outCap.toNat - pos2.toNat) ⋆
      cell64 outLenPtr pos2) ⋆ Eq mR) m10 := by
    rw [← flt_ctx_repack_hs, srvWorkMem_of_nonnull hWbNN, hWspMerge, hOutCat]
    framecalc using hm10
  fperm (sep_eq_to_R_ee hR h1)

private theorem ee_cert_repack_m10_err {ctxPtr outWire pos0 pos1 outLenPtr outCap : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hs2 : SSL_HANDSHAKE} {certDer hsBufBs trBuf2 eeRec : List UInt8}
    {R : Mem 64 → Prop} {mR m10 : Mem 64}
    (hWbNN : ctx.hs.work_buf ≠ 0#64) (hWlim2 : 13 + certDer.length ≤ srvWlim ctx.hs)
    (hPos1Eq : pos1 = pos0 + BitVec.ofNat 64 eeRec.length)
    (hPos1Nat : pos1.toNat = pos0.toNat + eeRec.length) (hPos1Le : pos1.toNat ≤ outCap.toNat)
    (hR : R mR)
    (hm10 : (Eq (hs2.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf2 ⋆
      region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆ cell64 outLenPtr pos1 ⋆
      Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
      Eq ((srvCertMsgBytes certDer).At ctx.hs.work_buf) ⋆
      region (ctx.hs.work_buf + BitVec.ofNat 64 (13 + certDer.length))
        (srvWlim ctx.hs - (13 + certDer.length)) ⋆
      HsBufMem ctx.hs hsBufBs ⋆ Eq (eeRec.At (outWire + pos0)) ⋆ Eq mR) m10) :
    (Eq ((ctx.set_hs hs2).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf2 ⋆
      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos1 ⋆ R) m10 := by
  have hWlimLt := srvWlim_lt_pow64 ctx.hs
  have hCertL : (srvCertMsgBytes certDer).length = 13 + certDer.length := by
    simp [srvCertMsgBytes, encodeU24BE]; omega
  have hWspMerge : region ctx.hs.work_buf (srvWlim ctx.hs) =
      (region ctx.hs.work_buf (13 + certDer.length) ⋆
       region (ctx.hs.work_buf + BitVec.ofNat 64 (13 + certDer.length))
         (srvWlim ctx.hs - (13 + certDer.length))) := by
    conv => lhs; rw [show srvWlim ctx.hs = (13 + certDer.length) +
      (srvWlim ctx.hs - (13 + certDer.length)) by omega]
    exact region_split (by omega)
  have hOutAddr : outWire + pos0 + BitVec.ofNat 64 eeRec.length = outWire + pos1 := by
    rw [hPos1Eq, BitVec.add_assoc]
  have h1 := srv_region_merge_eq (p := outWire + pos0) (bs := eeRec)
    (rem := outCap.toNat - pos1.toNat) (by have := outCap.isLt; omega)
    (by rw [hOutAddr]; fperm hm10)
  rw [show eeRec.length + (outCap.toNat - pos1.toNat) = outCap.toNat - pos0.toNat by omega] at h1
  have h2 : ((Eq ((ctx.set_hs hs2).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf2 ⋆
      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
      cell64 outLenPtr pos1) ⋆ Eq mR) m10 := by
    rw [← flt_ctx_repack_hs, srvWorkMem_of_nonnull hWbNN, hWspMerge]
    framecalc using h1
  fperm (sep_eq_to_R_ee hR h2)

private theorem ee_cert_repack_m2_err {ctxPtr outWire pos0 outLenPtr outCap : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hs1 : SSL_HANDSHAKE} {hsBufBs trBuf1 : List UInt8}
    {R : Mem 64 → Prop} {mR m2 : Mem 64}
    (hWbNN : ctx.hs.work_buf ≠ 0#64) (hWlim6 : 6 ≤ srvWlim ctx.hs) (hR : R mR)
    (hm2 : (Eq (hs1.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf1 ⋆
      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos0 ⋆
      Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
      Eq (srvEeMsgBytes.At ctx.hs.work_buf) ⋆
      region (ctx.hs.work_buf + 6#64) (srvWlim ctx.hs - 6) ⋆
      HsBufMem ctx.hs hsBufBs ⋆ Eq mR) m2) :
    (Eq ((ctx.set_hs hs1).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf1 ⋆
      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos0 ⋆ R) m2 := by
  have hWlimLt := srvWlim_lt_pow64 ctx.hs
  have hWsp6 : region ctx.hs.work_buf (srvWlim ctx.hs) =
      (region ctx.hs.work_buf 6 ⋆ region (ctx.hs.work_buf + 6#64) (srvWlim ctx.hs - 6)) := by
    conv => lhs; rw [show srvWlim ctx.hs = 6 + (srvWlim ctx.hs - 6) by omega]
    exact region_split (by omega)
  have h6 : srvEeMsgBytes.length = 6 := rfl
  have h1 : ((Eq ((ctx.set_hs hs1).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf1 ⋆
      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
      cell64 outLenPtr pos0) ⋆ Eq mR) m2 := by
    rw [← flt_ctx_repack_hs, srvWorkMem_of_nonnull hWbNN, hWsp6]; framecalc using hm2
  fperm (sep_eq_to_R_ee hR h1)

private theorem ee_cert_m9_to_wlim {wmsg : BitVec 64} {certDer : List UInt8} {wlim : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hle : 13 + certDer.length ≤ wlim) (hmax : wlim ≤ 2 ^ 64)
    (hm : (Eq ((srvCertMsgBytes certDer).At wmsg) ⋆
      region (wmsg + BitVec.ofNat 64 (13 + certDer.length)) (wlim - (13 + certDer.length)) ⋆ F) m) :
    (region wmsg wlim ⋆ F) m := by
  have hL : (srvCertMsgBytes certDer).length = 13 + certDer.length := by
    simp [srvCertMsgBytes, encodeU24BE]; omega
  rw [show wlim = (13 + certDer.length) + (wlim - (13 + certDer.length)) by omega,
    region_split (by omega)]
  framecalc using hm

private theorem ee_cert_repack_m2_ctx {ctxPtr outWire pos0 pos1 outLenPtr outCap : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hs1 : SSL_HANDSHAKE} {hsBufBs trBuf1 eeRec : List UInt8}
    {mR m2 : Mem 64} (hWlim6 : 6 ≤ srvWlim ctx.hs)
    (hm2 : (Eq (hs1.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf1 ⋆
      Eq (eeRec.At (outWire + pos0)) ⋆ region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆
      cell64 outLenPtr pos1 ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
      Eq (srvEeMsgBytes.At ctx.hs.work_buf) ⋆
      region (ctx.hs.work_buf + 6#64) (srvWlim ctx.hs - 6) ⋆
      HsBufMem ctx.hs hsBufBs ⋆ Eq mR) m2) :
    (Eq ((ctx.set_hs hs1).At ctxPtr) ⋆ region ctx.hs.work_buf (srvWlim ctx.hs) ⋆
      HsBufMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf1 ⋆
      Eq (eeRec.At (outWire + pos0)) ⋆ region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆
      cell64 outLenPtr pos1 ⋆ Eq mR) m2 := by
  have hWlimLt := srvWlim_lt_pow64 ctx.hs
  have hWsp6 : region ctx.hs.work_buf (srvWlim ctx.hs) =
      (region ctx.hs.work_buf 6 ⋆ region (ctx.hs.work_buf + 6#64) (srvWlim ctx.hs - 6)) := by
    conv => lhs; rw [show srvWlim ctx.hs = 6 + (srvWlim ctx.hs - 6) by omega]
    exact region_split (by omega)
  have h6 : srvEeMsgBytes.length = 6 := rfl
  rw [← flt_ctx_repack_hs, hWsp6]; framecalc using hm2

private theorem ee_cert_bt1_max_hash {bt : BufferedTranscript} {h : Tls13Hash}
    {certDer : List UInt8} (hErrF : bt.err = false) (hMdEq : bt.md? = some h)
    (hMaxHash : bt.hashedMsgs.length + 6 + (13 + certDer.length) < maxHashMsgBytes h) :
    (bt.update srvEeMsgBytes).2.hashedMsgs.length + (srvCertMsgBytes certDer).length <
      maxHashMsgBytes h := by
  have hCertL : (srvCertMsgBytes certDer).length = 13 + certDer.length := by
    simp [srvCertMsgBytes, encodeU24BE]; omega
  simp only [BufferedTranscript.update, hErrF, Bool.false_eq_true, ↓reduceIte, hMdEq,
    List.length_append, srvEeMsgBytes, List.length_cons, List.length_nil, hCertL]
  omega

set_option maxHeartbeats 600000 in
public theorem srv_emit_ee_cert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPut24 : Γ.Has "flt_put_u24" fltPutU24Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hAppend : Γ.Has "srv_append_sealed" (srvAppendSealedSpec ro)) :
    ∀ xs m Q X, srvEmitEeCertSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ srv_emit_ee_cert_body xs m Q X := by
  rintro ⟨ctxPtr, outWire, outLenPtr, outCap, ⟨⟩⟩ m Q X
    ⟨ctx, bt, cid?, certDer, hsBufBs, trBuf, pos0, c, keys, R,
     ⟨hCtxV, hVtab, hPos0Le, hOutLenNN, hOutNN, hOutNoOv, hWbNN, hTr, hErrF, hMdEq, hAead,
      hm, hDisj⟩, hDerL, hCapNoOv, hWlim6, hMaxHash, hCertDisj, hSpec⟩
  have hHsV := ctxPtrValid_hsPtrValid hCtxV
  have hWlimLt := srvWlim_lt_pow64 ctx.hs
  let wmsg := ctx.hs.work_buf
  let wlim := srvWlim ctx.hs
  let tailCtx : Mem 64 → Prop := Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))
  have hmA : ((Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos0) ⋆ R) m := by
    fperm hm
  obtain ⟨mA, mR, huR, hdR, hmA', hR⟩ := sep_iff.mp hmA
  have hm0 : (Eq (ctx.At ctxPtr) ⋆ region wmsg wlim ⋆ HsBufMem ctx.hs hsBufBs ⋆
      TrBufMem ctx.hs.transcript trBuf ⋆
      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos0 ⋆ Eq mR) m := by
    have h1 : ((Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos0) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mA, mR, huR, hdR, hmA', rfl⟩
    rw [srvWorkMem_of_nonnull hWbNN] at h1; fperm h1
  have hCert_mR : (∃ R', (Eq (certDer.At ctx.cred.cert_der) ⋆ R') mR) ∨
      (∃ R_ro, (Eq (certDer.At ctx.cred.cert_der) ⋆ R_ro) ro.mem) := by
    rcases hCertDisj with h1 | ⟨_, h2⟩
    · exact Or.inl (h1 mR hR)
    · exact Or.inr h2
  have hWsp6 : region wmsg wlim = (region wmsg 6 ⋆ region (wmsg + 6#64) (wlim - 6)) := by
    conv => lhs; rw [show wlim = 6 + (wlim - 6) by omega]
    exact region_split (by omega)
  rw [hWsp6] at hm0
  obtain ⟨b0, b1, b2, b3, b4, b5, hmCells⟩ := region6_to_cells wmsg (by fperm hm0)
  clear hm0 hmA hmA' hm
  dsimp only [Func.wpRoInd, srv_emit_ee_cert_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1 hDisj1
      have hEeBytes : (Eq (ctx.hs.At ctxPtr) ⋆ tailCtx ⋆ Eq (srvEeMsgBytes.At wmsg) ⋆
          region (wmsg + 6#64) (wlim - 6) ⋆ HsBufMem ctx.hs hsBufBs ⋆
          TrBufMem ctx.hs.transcript trBuf ⋆
          region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
          cell64 outLenPtr pos0 ⋆ Eq mR) m1 := by
        rw [← ee_cells_eq_bytes, ← flt_ctx_split_hs]; fperm hm1
      have hEeL : srvEeMsgBytes.length = (6#64 : BitVec 64).toNat := rfl
      let F_ee : Mem 64 → Prop :=
        tailCtx ⋆ Eq (srvEeMsgBytes.At wmsg) ⋆ region (wmsg + 6#64) (wlim - 6) ⋆
        HsBufMem ctx.hs hsBufBs ⋆ Eq mR
      have hEeRead : TrFrameBytesReadable ro m1 F_ee wmsg srvEeMsgBytes := by
        intro mr hmr; exact ⟨_, by fperm hmr⟩
      refine ⟨_, X, hAppend _ m1 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
      dsimp only [srvAppendSealedSpec, vals, Arg.val]
      rw [show (6 : BitVec 64) = 6#64 from rfl]
      refine ⟨ctx.hs, bt, cid?, srvEeMsgBytes, trBuf, pos0, c, keys, F_ee,
        hHsV, hsAeadVtablesRo_of_disj hVtab hDisj1, hEeL, hPos0Le,
        by rw [show (6#64 : BitVec 64).toNat = 6 from rfl]; omega, hOutLenNN,
        out_add_ne_zero hOutNN hOutNoOv hPos0Le, fun _ => hWbNN, hTr, hErrF, hMdEq,
        by dsimp only [srvEeMsgBytes]; simp; omega, hAead, by fperm hEeBytes,
        fun _ => hEeRead, hDisj1, ?_⟩
      rw [show pos0.toNat + (6#64 : BitVec 64).toNat + 32 = pos0.toNat + 38 by rfl]
      by_cases hCap1 : outCap.toNat < pos0.toNat + 38
      · rw [ite_eq_left hCap1]
        rw [ite_eq_left hCap1] at hSpec
        have hm1Rec := ee_cert_repack_m2_err (hs1 := ctx.hs) hWbNN hWlim6 hR (by
          dsimp only [tailCtx] at hEeBytes; fperm hEeBytes)
        have hSetSelf : ctx.set_hs ctx.hs = ctx := by cases ctx; rfl
        rw [hSetSelf] at hm1Rec
        sym =>
          fsteps_nogrp
          tactic =>
            exact hSpec ctx trBuf m1 (srvHsCorePreserved_refl ctx.hs) rfl rfl rfl hDisj1
              (hsAeadVtablesRo_of_disj hVtab hDisj1) hTr.2.1 hm1Rec
      · rw [ite_eq_right hCap1]
        rw [ite_eq_right hCap1] at hSpec
        cases hSeal1 : tlsRecordSealBssl c keys (UInt64.ofBitVec ctx.hs.write_aead.seq)
            srvEeMsgBytes ssl3RtHandshake 0 with
        | error al =>
          rw [hSeal1] at hSpec; dsimp only at hSpec ⊢
          intro hs1 trBuf1 m2 hCore1 hDisj2 hTr1 hVtab2 hm2
          dsimp only [F_ee, tailCtx] at hm2
          have hm2Rec := ee_cert_repack_m2_err hWbNN hWlim6 hR (by fperm hm2)
          have hAlNe1 : -(al.toBitVec.setWidth 32) ≠ 1#32 := fun hEq => by
            have hlt := al.toBitVec.isLt
            have hnat := congrArg BitVec.toNat hEq
            rw [BitVec.toNat_neg, BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (by omega : al.toBitVec.toNat < 2 ^ 32)] at hnat
            have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
            omega
          sym =>
            fsteps_nogrp
            tactic =>
              exact hSpec (ctx.set_hs hs1) trBuf1 m2 hCore1 rfl rfl rfl hDisj2 hVtab2 hTr1.2.1
                hm2Rec
        | ok eeRec =>
          rw [hSeal1] at hSpec; dsimp only at hSpec ⊢
          intro hs1 trBuf1 m2 hCore1 hDisj2 hTr1 hSeq1 hAead1 hVtab2 hm2
          let ctx1 := ctx.set_hs hs1
          let pos1 := pos0 + BitVec.ofNat 64 eeRec.length
          let bt1 := (bt.update srvEeMsgBytes).2
          have hm2Ctx := ee_cert_repack_m2_ctx hWlim6
            (by dsimp only [F_ee, tailCtx] at hm2; fperm hm2)
          have hCderEq : ctx1.cred.cert_der_len = ctx.cred.cert_der_len := rfl
          have hWlimEq1 : srvWlim hs1 = wlim := srvWlim_eq_of_core hCore1
          have hEeRecL : eeRec.length = 28 := by
            have := (tlsRecordSealBssl_ok_eq hSeal1).2; dsimp only [srvEeMsgBytes] at this; omega
          have hPos1Nat : pos1.toNat = pos0.toNat + eeRec.length := by
            dsimp only [pos1]
            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hPos1Le : pos1.toNat ≤ outCap.toNat := by omega
          have hCertL : (srvCertMsgBytes certDer).length = 13 + certDer.length := by
            simp [srvCertMsgBytes, encodeU24BE]; omega
          have hCbody : (9#64 + ctx.cred.cert_der_len).toNat = 9 + certDer.length := by
            rw [BitVec.toNat_add, show (9#64 : BitVec 64).toNat = 9 from rfl, ← hDerL,
              Nat.mod_eq_of_lt (by omega)]
          have hCmsg : (4#64 + (9#64 + ctx.cred.cert_der_len)).toNat = 13 + certDer.length := by
            rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, hCbody,
              Nat.mod_eq_of_lt (by omega)]; omega
          have hSum64 : (pos1 + (4#64 + (9#64 + ctx.cred.cert_der_len)) + 64#64).toNat =
              pos1.toNat + (13 + certDer.length) + 64 := by
            rw [BitVec.toNat_add, BitVec.toNat_add, hCmsg,
              show (64#64 : BitVec 64).toNat = 64 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hm2OutMerged := ee_cert_repack_m2_out_merged hWbNN rfl hPos1Nat hPos1Le hR hm2Ctx
          clear hm1 hEeBytes hm2
          sym =>
            fsteps_nogrp
            fstep using hm2Ctx
            fstep
            fstep
            ftactic =>
              refine wpRoInd_join_ee (ts := [i64]) (fun r m' => r.1.toNat = wlim ∧ m2 = m') ?_ ?_
              · intro J hJ
                clear hm2OutMerged
                by_cases hHb0 : hs1.hs_buf = 0#64
                · sym =>
                    fsteps
                    tactic =>
                      refine ⟨?_, rfl⟩
                      rw [← hWlimEq1]; unfold srvWlim
                      rw [ite_eq_right (fun h => h.1 hHb0)]
                · by_cases hGt : hs1.work_buf < hs1.hs_buf
                  · have hUltT : hs1.work_buf.toNat < hs1.hs_buf.toNat := BitVec.lt_def.mp hGt
                    sym =>
                      fsteps
                      tactic =>
                        refine ⟨?_, rfl⟩
                        rw [← hWlimEq1]; unfold srvWlim
                        rw [ite_eq_left ⟨hHb0, hGt⟩]
                  · have hUltF : ¬ hs1.work_buf.toNat < hs1.hs_buf.toNat :=
                      fun h => hGt (BitVec.lt_def.mpr h)
                    sym =>
                      fsteps
                      tactic =>
                        refine ⟨?_, rfl⟩
                        rw [← hWlimEq1]; unfold srvWlim
                        rw [ite_eq_right (fun h => hGt h.2)]
              · rintro ⟨wlimV, ⟨⟩⟩ m2' ⟨hwlimV, rfl⟩
                by_cases hCap2Bad : outCap.toNat < pos1.toNat + (13 + certDer.length) + 64
                · clear hm2Ctx
                  have hOr : outCap.toNat < pos1.toNat + (srvCertMsgBytes certDer).length + 64 ∨
                      srvWlim ctx.hs < (srvCertMsgBytes certDer).length :=
                    Or.inl (by rw [hCertL]; exact hCap2Bad)
                  rw [ite_eq_left hOr] at hSpec
                  have hCap2Ult : BitVec.ult outCap
                      (pos1 + (4#64 + (9#64 + ctx.cred.cert_der_len)) + 64#64) = true := by
                    rw [BitVec.ult, decide_eq_true_eq, hSum64]; exact hCap2Bad
                  sym =>
                    fsteps
                    tactic =>
                      exact hSpec ctx1 trBuf1 m2 hCore1 rfl rfl rfl hDisj2 hVtab2 hTr1.2.1
                        hm2OutMerged
                · have hCap2 : pos1.toNat + (13 + certDer.length) + 64 ≤ outCap.toNat :=
                    Nat.le_of_not_lt hCap2Bad
                  have hCap2Ult : BitVec.ult outCap
                      (pos1 + (4#64 + (9#64 + ctx.cred.cert_der_len)) + 64#64) = false := by
                    rw [BitVec.ult, decide_eq_false_iff_not, hSum64]; exact hCap2Bad
                  by_cases hWlimBad : wlim < 13 + certDer.length
                  · clear hm2Ctx
                    have hOr : outCap.toNat < pos1.toNat + (srvCertMsgBytes certDer).length + 64 ∨
                        srvWlim ctx.hs < (srvCertMsgBytes certDer).length :=
                      Or.inr (by rw [hCertL]; exact hWlimBad)
                    rw [ite_eq_left hOr] at hSpec
                    have hWlimUlt : BitVec.ult wlimV (4#64 + (9#64 + ctx.cred.cert_der_len)) =
                        true := by
                      rw [BitVec.ult, decide_eq_true_eq, hwlimV, hCmsg]; exact hWlimBad
                    sym =>
                      fsteps
                      tactic =>
                        exact hSpec ctx1 trBuf1 m2 hCore1 rfl rfl rfl hDisj2 hVtab2 hTr1.2.1
                          hm2OutMerged
                  · clear hm2OutMerged
                    have hWlim2 : 13 + certDer.length ≤ wlim := Nat.le_of_not_lt hWlimBad
                    have hNotOr : ¬ (outCap.toNat <
                        pos1.toNat + (srvCertMsgBytes certDer).length + 64 ∨
                        srvWlim ctx.hs < (srvCertMsgBytes certDer).length) := by
                      rw [hCertL]; intro h; rcases h with h | h <;> omega
                    rw [ite_eq_right hNotOr] at hSpec
                    have hWlimUlt : BitVec.ult wlimV (4#64 + (9#64 + ctx.cred.cert_der_len)) =
                        false := by
                      rw [BitVec.ult, decide_eq_false_iff_not, hwlimV, hCmsg]; exact hWlimBad
                    obtain ⟨mRest2, hRest2, hm2RegFix, hDisjOf⟩ :=
                      ee_cert_split_disj hDisj2 hm2Ctx
                    have hWspCert := region_cert_split wmsg certDer.length wlim hWlim2 (by omega)
                    have hm2W : (region wmsg 1 ⋆ region (wmsg + 1#64) 3 ⋆ region (wmsg + 4#64) 1 ⋆
                        region (wmsg + 5#64) 3 ⋆ region (wmsg + 8#64) 3 ⋆
                        region (wmsg + 11#64) certDer.length ⋆
                        region (wmsg + 11#64 + BitVec.ofNat 64 certDer.length) 1 ⋆
                        region (wmsg + 12#64 + BitVec.ofNat 64 certDer.length) 1 ⋆
                        region (wmsg + BitVec.ofNat 64 (13 + certDer.length))
                          (wlim - (13 + certDer.length)) ⋆
                        Eq (ctx1.At ctxPtr) ⋆ cell64 outLenPtr pos1 ⋆ Eq mRest2) m2 := by
                      rw [hWspCert] at hm2RegFix; fperm hm2RegFix
                    obtain ⟨c0, hm2c0⟩ := region1_to_cell wmsg (by fperm hm2W)
                    obtain ⟨c4, hm2c4⟩ := region1_to_cell (wmsg + 4#64) (by fperm hm2c0)
                    obtain ⟨c11, hm2c11⟩ := region1_to_cell
                      (wmsg + 11#64 + BitVec.ofNat 64 certDer.length) (by fperm hm2c4)
                    obtain ⟨c12, hm2c12⟩ := region1_to_cell
                      (wmsg + 12#64 + BitVec.ofNat 64 certDer.length) (by fperm hm2c11)
                    have hCbodyBv : 9#64 + ctx.cred.cert_der_len =
                        BitVec.ofNat 64 (9 + certDer.length) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [hCbody, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have h5DerBv : 5#64 + ctx.cred.cert_der_len =
                        BitVec.ofNat 64 (5 + certDer.length) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_add, show (5#64 : BitVec 64).toNat = 5 from rfl, ← hDerL,
                        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have hDerBv : ctx.cred.cert_der_len = BitVec.ofNat 64 certDer.length := by
                      apply BitVec.eq_of_toNat_eq
                      rw [← hDerL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    clear hm2Ctx hm2RegFix hm2W hm2c0 hm2c4 hm2c11
                    sym =>
                      fsteps
                      ftactic =>
                        rename_i m3 hm3 hDisj3
                        refine ⟨_, X, hPut24 _ m3 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
                        dsimp only [fltPutU24Spec, chpPutU24Spec, vals, Arg.val]
                        rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 from by decide]
                        refine ⟨_, by fperm hm3, fun m4 hm4 => ?_⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i m5 hm5
                            refine ⟨_, X, hPut24 _ m5 _ X ?_, fun _ _ h => h,
                              fun _ _ _ _ hx => hx⟩
                            dsimp only [fltPutU24Spec, chpPutU24Spec, vals, Arg.val]
                            rw [show BitVec.signExtend 64 (5 : BitVec 32) = 5#64 from by decide]
                            refine ⟨_, by fperm hm5, fun m6 hm6 => ?_⟩
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine ⟨_, X, hPut24 _ m6 _ X ?_, fun _ _ h => h,
                                  fun _ _ _ _ hx => hx⟩
                                dsimp only [fltPutU24Spec, chpPutU24Spec, vals, Arg.val]
                                rw [show BitVec.signExtend 64 (8 : BitVec 32) = 8#64 from by decide]
                                refine ⟨_, by fperm hm6, fun m7 hm7 => ?_⟩
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    have hDisj7 : m7.inter ro.mem = ∅ := by
                                      refine hDisjOf m7 ?_
                                      have h := ee_cert_m7_to_wlim hWlim2 (by omega) (by fperm hm7)
                                      fperm h
                                    refine ⟨_, X, hMemcpy _ m7 _ X ?_, fun _ _ h => h,
                                      fun _ _ _ _ hx => hx⟩
                                    dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                                    rw [show BitVec.signExtend 64 (11 : BitVec 32) = 11#64 from by
                                      decide]
                                    right; right
                                    have hMem7 : (region (wmsg + 11#64)
                                        ctx1.cred.cert_der_len.toNat ⋆
                                        (cell (t := i8) wmsg 11#8 ⋆
                                         Eq ((u24BeBytes (9#64 + ctx1.cred.cert_der_len)).At
                                           (wmsg + 1#64)) ⋆
                                         cell (t := i8) (wmsg + 4#64) 0#8 ⋆
                                         Eq ((u24BeBytes (5#64 + ctx1.cred.cert_der_len)).At
                                           (wmsg + 5#64)) ⋆
                                         Eq ((u24BeBytes ctx1.cred.cert_der_len).At
                                           (wmsg + 8#64)) ⋆
                                         cell (t := i8)
                                           (wmsg + 11#64 + BitVec.ofNat 64 certDer.length)
                                           c11.toBitVec ⋆
                                         cell (t := i8)
                                           (wmsg + 12#64 + BitVec.ofNat 64 certDer.length)
                                           c12.toBitVec ⋆
                                         region (wmsg + BitVec.ofNat 64 (13 + certDer.length))
                                           (wlim - (13 + certDer.length)) ⋆
                                         Eq (ctx1.At ctxPtr) ⋆ cell64 outLenPtr pos1 ⋆
                                         Eq mRest2)) m7 := by
                                      rw [hCderEq, ← hDerL]; fperm hm7
                                    refine ⟨certDer, _, hDerL, hMem7, ?_, fun m8 hm8 => ?_⟩
                                    · rcases hCert_mR with ⟨R', hR'⟩ | ⟨R_ro, hRo⟩
                                      · left; intro mr hmr
                                        exact sep_tail_readable hmr hRest2 ⟨R', hR'⟩
                                      · right; exact ⟨hDisj7, R_ro, hRo⟩
                                    · have h11a : wmsg + 11#64 + BitVec.ofNat 64 certDer.length =
                                          wmsg + (11 + ctx.cred.cert_der_len) := by
                                        rw [hDerBv]; bv_omega
                                      have h12a : wmsg + 12#64 + BitVec.ofNat 64 certDer.length =
                                          wmsg + (12 + ctx.cred.cert_der_len) := by
                                        rw [hDerBv]; bv_omega
                                      rw [h11a, h12a] at hm8
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i m9 hm9
                                          rw [← h11a, ← h12a] at hm9
                                          have hCertM9 : (Eq ((srvCertMsgBytes certDer).At wmsg) ⋆
                                              region (wmsg + BitVec.ofNat 64 (13 + certDer.length))
                                                (wlim - (13 + certDer.length)) ⋆
                                              Eq (ctx1.At ctxPtr) ⋆ cell64 outLenPtr pos1 ⋆
                                              Eq mRest2) m9 := by
                                            rw [← cert_msg_pack wmsg certDer (by omega)]
                                            rw [hCderEq, hCbodyBv, h5DerBv, hDerBv] at hm9
                                            fperm hm9
                                          have hDisj9 : m9.inter ro.mem = ∅ := by
                                            refine hDisjOf m9 ?_
                                            have h := ee_cert_m9_to_wlim hWlim2 (by omega)
                                              (by fperm hCertM9)
                                            fperm h
                                          have hCertPack : (Eq (hs1.At ctxPtr) ⋆ tailCtx ⋆
                                              Eq ((srvCertMsgBytes certDer).At wmsg) ⋆
                                              region (wmsg + BitVec.ofNat 64 (13 + certDer.length))
                                                (wlim - (13 + certDer.length)) ⋆
                                              HsBufMem ctx.hs hsBufBs ⋆
                                              TrBufMem ctx.hs.transcript trBuf1 ⋆
                                              Eq (eeRec.At (outWire + pos0)) ⋆
                                              region (outWire + pos1) (outCap.toNat - pos1.toNat) ⋆
                                              cell64 outLenPtr pos1 ⋆ Eq mR) m9 := by
                                            have h2 := sep_eq_to_R_ee hRest2 (by fperm hCertM9)
                                            rw [← flt_ctx_repack_hs] at h2; fperm h2
                                          let F_cert : Mem 64 → Prop :=
                                            tailCtx ⋆ Eq ((srvCertMsgBytes certDer).At wmsg) ⋆
                                            region (wmsg + BitVec.ofNat 64 (13 + certDer.length))
                                              (wlim - (13 + certDer.length)) ⋆
                                            HsBufMem ctx.hs hsBufBs ⋆
                                            Eq (eeRec.At (outWire + pos0)) ⋆ Eq mR
                                          have hCertRead : TrFrameBytesReadable ro m9 F_cert wmsg
                                              (srvCertMsgBytes certDer) := by
                                            intro mr hmr; exact ⟨_, by fperm hmr⟩
                                          have hTr1Buf : hs1.transcript.buffer =
                                              ctx.hs.transcript.buffer :=
                                            hCore1.1.2.2.2.2.2.2.2.1
                                          have hErr1 : bt1.err = false := by
                                            simp [bt1, BufferedTranscript.update, hErrF, hMdEq]
                                          have hMd1 : bt1.md? = some c.hash := by
                                            simp [bt1, BufferedTranscript.update, hErrF, hMdEq]
                                          refine ⟨_, X, hAppend _ m9 _ X ?_, fun _ _ h => h,
                                            fun _ _ _ _ hx => hx⟩
                                          dsimp only [srvAppendSealedSpec, vals, Arg.val]
                                          rw [show (4 : BitVec 64) = 4#64 from rfl,
                                            show (9 : BitVec 64) = 9#64 from rfl]
                                          refine ⟨hs1, bt1, cid?, srvCertMsgBytes certDer, trBuf1,
                                            pos1, c, keys, F_cert, hHsV,
                                            hsAeadVtablesRo_of_disj hVtab2 hDisj9,
                                            by rw [hCertL, hCmsg], hPos1Le,
                                            by rw [hCmsg]; omega, hOutLenNN,
                                            out_add_ne_zero hOutNN hOutNoOv hPos1Le,
                                            fun _ => hWbNN, hTr1, hErr1, hMd1,
                                            ee_cert_bt1_max_hash hErrF hMdEq hMaxHash,
                                            hAead1,
                                            by rw [TrBufMem, hTr1Buf, ← TrBufMem]; fperm hCertPack,
                                            fun _ => hCertRead, hDisj9, ?_⟩
                                          have hFit2 : ¬ (outCap.toNat < pos1.toNat +
                                              (4#64 + (9#64 + ctx.cred.cert_der_len)).toNat +
                                              32) := by rw [hCmsg]; omega
                                          rw [ite_eq_right hFit2]
                                          have hSeqU64 : UInt64.ofBitVec hs1.write_aead.seq =
                                              UInt64.ofBitVec ctx.hs.write_aead.seq + 1 := by
                                            rw [hSeq1]; apply UInt64.toBitVec_inj.mp; rfl
                                          rw [hSeqU64]
                                          cases hSeal2 : tlsRecordSealBssl c keys
                                              (UInt64.ofBitVec ctx.hs.write_aead.seq + 1)
                                              (srvCertMsgBytes certDer) ssl3RtHandshake 0 with
                                          | error al =>
                                            rw [hSeal2] at hSpec; dsimp only at hSpec ⊢
                                            intro hs2 trBuf2 m10 hCore2 hDisj10 hTr2 hVtab10 hm10
                                            have hCore12 := srvHsCorePreserved_trans hCore2 hCore1
                                            let ctx2 := ctx.set_hs hs2
                                            rw [TrBufMem, hTr1Buf, ← TrBufMem] at hm10
                                            dsimp only [F_cert, tailCtx] at hm10
                                            have hm10R := ee_cert_repack_m10_err hWbNN hWlim2 rfl
                                              hPos1Nat hPos1Le hR (by fperm hm10)
                                            sym =>
                                              fsteps_nogrp
                                              tactic =>
                                                exact hSpec ctx2 trBuf2 m10 hCore12 rfl rfl rfl
                                                  hDisj10 hVtab10 hTr2.2.1 hm10R
                                          | ok certRec =>
                                            rw [hSeal2] at hSpec; dsimp only at hSpec ⊢
                                            intro hs2 trBuf2 m10 hCore2 hDisj10 hTr2 hSeq2 hAead2
                                              hVtab10 hm10
                                            have hCore12 := srvHsCorePreserved_trans hCore2 hCore1
                                            let ctx2 := ctx.set_hs hs2
                                            have hCertRecL : certRec.length =
                                                13 + certDer.length + 22 := by
                                              have := (tlsRecordSealBssl_ok_eq hSeal2).2
                                              rw [hCertL] at this; exact this
                                            have hPos2From0 :
                                                pos1 + BitVec.ofNat 64 certRec.length =
                                                  pos0 +
                                                    BitVec.ofNat 64 (eeRec ++ certRec).length := by
                                              dsimp only [pos1]
                                              rw [List.length_append, bv64_add_ofNat]
                                            rw [TrBufMem, hTr1Buf, ← TrBufMem] at hm10
                                            dsimp only [F_cert, tailCtx] at hm10
                                            have hLenSum : eeRec.length + certRec.length < 2 ^ 64 :=
                                              by omega
                                            have hm10R := ee_cert_repack_m10_ok hWbNN hWlim2 rfl
                                              hLenSum hR (by fperm hm10)
                                            rw [hPos2From0] at hm10R
                                            have hSeq12 : hs2.write_aead.seq =
                                                ctx.hs.write_aead.seq + 2#64 := by
                                              rw [hSeq2, hSeq1]; bv_omega
                                            sym =>
                                              fsteps_nogrp
                                              tactic =>
                                                exact hSpec ctx2 trBuf2 m10 hCore12 rfl rfl rfl
                                                  hDisj10 hTr2 hSeq12 hAead2 hVtab10 hm10R

#assert_std3 srv_emit_ee_cert_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
