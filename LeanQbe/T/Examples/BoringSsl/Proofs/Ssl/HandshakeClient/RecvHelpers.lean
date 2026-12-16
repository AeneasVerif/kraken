/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.WireHelpers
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
# Record-Receiver Helpers & Early-Exit Branches (`Proofs.Ssl.HandshakeClient.RecvHelpers`)

Shared FrameCalc V2.9 combinators, stackalloc frame-composition lemmas (`SpecFrameBind`),
`cw_read_u16` / `cw_ensure_hs_buf` call wrappers, and early-exit branch proofs
(`dead`, `framing/CCS`) supporting `bssl_tls13_client_recv_record_wp` and
`bssl_tls13_client_feed_bytes_wp`.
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
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

public theorem is_wpRoInd_stackalloc {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {size align : Nat} {Q : Post rs} {X : XPost}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    {m : Mem 64} (h : wpRoInd ro Γ Ψ Q X (.stackalloc size align body k) m) :
    wpRoInd ro Γ Ψ Q X (.stackalloc size align body k) m := h

local macro "ro_nogrp" : grind =>
  `(grind| repeat ((ftactic => fail_if_success (with_reducible apply is_wpRoInd_group)); fstep))

local macro "ro_nostack" : grind =>
  `(grind| repeat (
    (ftactic => fail_if_success (with_reducible apply is_wpRoInd_group));
    (ftactic => fail_if_success (with_reducible apply is_wpRoInd_stackalloc)); fstep))

/-! ## 1. Stackalloc Frame & Domain Helpers -/

public theorem recv_nullReserved_of_storeInt {ro : RoState} {m : Mem 64} {a : BitVec 64}
    {n : Nat} {v : Int} (hnr : tlsBothNullReserved ro m) :
    tlsBothNullReserved ro (Mem.storeInt m a n v) := by
  refine wire_nullReserved_of_same_dom (fun k hk => ?_) hnr
  simp only [mem_storeInt_def, mem_storeBytes_def]
  open scoped MemGrind in grind

public theorem recv_bytes_inter_empty_of_same_len {ro : RoState} {p : BitVec 64}
    {bs1 bs2 : List UInt8} (hL : bs1.length = bs2.length)
    (hRo : (bs1.At p).inter ro.mem = ∅) : (bs2.At p).inter ro.mem = ∅ :=
  wire_mem_At_inter_empty_of_same_len hL hRo

public theorem recv_rec_rd_lift {ro : RoState} {hsPtr recPtr : BitVec 64}
    {hs hs1 : SSL_HANDSHAKE} {recBs : List UInt8} {R0 : Mem 64 → Prop}
    {m1 m2 mRest mF m2All : Mem 64}
    (hm1Pin : (Eq (hs.At hsPtr) ⋆ Eq mRest) m1)
    (hm2Pin : (Eq (hs1.At hsPtr) ⋆ Eq mRest) m2)
    (hm2All : (Eq m2 ⋆ Eq mF) m2All)
    (hRoF : mF.inter ro.mem = ∅)
    (hR0 : ∃ P, (P ⋆ R0) m2All)
    (hRd : BytesReadableDisj ro R0 m1 recPtr recBs) :
    BytesReadable ro m2All recPtr recBs := by
  rcases hRd with hRam | ⟨hD1, hRo⟩
  · rcases hR0 with ⟨P, hmP⟩
    obtain ⟨mP, mR, hu, hd, hP, hR⟩ := sep_iff.mp hmP
    obtain ⟨R', hR'⟩ := hRam mR hR
    exact Or.inl ⟨P ⋆ R', by fperm (sep_iff.mpr ⟨mP, mR, hu, hd, hP, hR'⟩)⟩
  · have hD2 : m2.inter ro.mem = ∅ :=
      wire_sep_inter_empty_1 (by simp [SSL_HANDSHAKE.toBytes_length]) hD1 hm1Pin hm2Pin
    have hD2All : m2All.inter ro.mem = ∅ := by
      obtain ⟨_, _, hu, _, rfl, rfl⟩ := sep_iff.mp hm2All
      rw [← hu, wire_union_inter_empty_iff]; exact ⟨hD2, hRoF⟩
    exact Or.inr ⟨hD2All, hRo⟩

public theorem recv_stackalloc_cell64_disj_nr {ro : RoState} {m mS mS0 : Mem 64}
    {p : BitVec 64} {bs : List UInt8}
    (hL : bs.length = 8) (hRo : (bs.At p).inter ro.mem = ∅)
    (hAll : (Eq m ⋆ bytes p bs) mS)
    (hS0 : (Eq m ⋆ cell64 p 0#64) mS0) :
    (m.inter ro.mem = ∅ → mS0.inter ro.mem = ∅) ∧
    (tlsBothNullReserved ro m → tlsBothNullReserved ro mS0 ∧ p ≠ 0#64) := by
  have hRo0 : ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At p).inter ro.mem = ∅ :=
    wire_mem_At_inter_empty_of_same_len (by rw [hL, Int.toBytes_length]) hRo
  refine ⟨fun hD => ?_, fun hNR => ?_⟩
  · obtain ⟨_, _, hu, _, rfl, rfl⟩ := sep_iff.mp hS0
    rw [← hu, wire_union_inter_empty_iff]; exact ⟨hD, hRo0⟩
  · have hP : p ≠ 0#64 := wire_stackalloc_ptr_ne_zero (by omega) hNR hRo hAll
    have hNR0 : tlsBothNullReserved ro mS0 :=
      wire_nullReserved_of_sep_eq_l hNR (by exact hS0)
    exact ⟨hNR0, hP⟩

public theorem recv_frame2_pack {ro : RoState} {m m2 : Mem 64} {pA pB vA vB : BitVec 64}
    {bsA bsB : List UInt8} (hLA : bsA.length = 8) (hLB : bsB.length = 8)
    (hRoA : (bsA.At pA).inter ro.mem = ∅) (hRoB : (bsB.At pB).inter ro.mem = ∅)
    (hAll : (Eq m ⋆ cell64 pA vA ⋆ cell64 pB vB) m2) :
    ∃ mF : Mem 64, mF.inter ro.mem = ∅ ∧ (Eq m ⋆ Eq mF) m2 ∧
      (cell64 pA vA ⋆ cell64 pB vB) mF := by
  obtain ⟨_, mF, hu, hd, rfl, hF⟩ := sep_iff.mp (by fperm hAll :
    (Eq m ⋆ (cell64 pA vA ⋆ cell64 pB vB)) m2)
  obtain ⟨_, _, huF, _, rfl, rfl⟩ := sep_iff.mp hF
  have hRoA' : ((Int.toBytes 8 vA.toInt).At pA).inter ro.mem = ∅ :=
    wire_mem_At_inter_empty_of_same_len (by rw [hLA, Int.toBytes_length]) hRoA
  have hRoB' : ((Int.toBytes 8 vB.toInt).At pB).inter ro.mem = ∅ :=
    wire_mem_At_inter_empty_of_same_len (by rw [hLB, Int.toBytes_length]) hRoB
  refine ⟨_, ?_, sep_iff.mpr ⟨m, _, hu, hd, rfl, rfl⟩, hF⟩
  rw [← huF, wire_union_inter_empty_iff]; exact ⟨hRoA', hRoB'⟩

public theorem recv_frame2_extend {ro : RoState} {m mF mA : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hRoF : mF.inter ro.mem = ∅) (hRoB : (bs.At p).inter ro.mem = ∅)
    (hAll : (Eq m ⋆ Eq mF ⋆ Eq (bs.At p)) mA) :
    ∃ mF' : Mem 64, mF'.inter ro.mem = ∅ ∧ (Eq m ⋆ Eq mF') mA ∧
      (Eq mF ⋆ Eq (bs.At p)) mF' := by
  obtain ⟨_, mF', hu, hd, rfl, hF'⟩ := sep_iff.mp (by fperm hAll :
    (Eq m ⋆ (Eq mF ⋆ Eq (bs.At p))) mA)
  obtain ⟨_, _, huF, _, rfl, rfl⟩ := sep_iff.mp hF'
  refine ⟨_, ?_, sep_iff.mpr ⟨m, _, hu, hd, rfl, rfl⟩, hF'⟩
  rw [← huF, wire_union_inter_empty_iff]; exact ⟨hRoF, hRoB⟩

public theorem recv_exit_frame2 {pB pC vB vC : BitVec 64} {m' mF mAll' : Mem 64}
    (hF : (cell64 pB vB ⋆ cell64 pC vC) mF) (hAll : (Eq m' ⋆ Eq mF) mAll') :
    ∃ m1 : Mem 64, (Eq m1 ⋆ region pC 8) mAll' ∧ (Eq m' ⋆ region pB 8) m1 := by
  have hm : (Eq m' ⋆ cell64 pB vB ⋆ cell64 pC vC) mAll' := by
    obtain ⟨_, _, hu, hd, rfl, rfl⟩ := sep_iff.mp hAll
    fperm (sep_iff.mpr ⟨m', mF, hu, hd, rfl, hF⟩)
  obtain ⟨m1, hRegC, hRest⟩ := stackalloc_exit_cell64 (p := pC) (v := vC) (by fperm hm)
  have hRegB : (Eq m' ⋆ region pB 8) m1 := by
    have h1 := sep_mono (P := cell64 pB vB) (P' := region pB 8)
      (fun _ hx => ⟨Int.toBytes 8 vB.toInt, Int.toBytes_length _ _, hx.symm⟩)
      (by fperm hRest : (cell64 pB vB ⋆ Eq m') m1)
    fperm h1
  exact ⟨m1, hRegC, hRegB⟩

public theorem recv_exit_frame3_cell64 {pB pC pCh vB vC vCh : BitVec 64} {m' mF mAll' : Mem 64}
    (hF : (cell64 pB vB ⋆ cell64 pC vC) mF)
    (hAll : (Eq m' ⋆ Eq mF ⋆ cell64 pCh vCh) mAll') :
    ∃ m1 : Mem 64, (Eq m1 ⋆ region pCh 8) mAll' ∧
      ∃ m2 : Mem 64, (Eq m2 ⋆ region pC 8) m1 ∧ (Eq m' ⋆ region pB 8) m2 := by
  obtain ⟨m1, hRegCh, hRest⟩ := stackalloc_exit_cell64 (p := pCh) (v := vCh) (by fperm hAll)
  obtain ⟨m2, hRegC, hRegB⟩ := recv_exit_frame2 hF (by fperm hRest)
  exact ⟨m1, hRegCh, m2, hRegC, hRegB⟩

public theorem recv_exit_frame4_u8_cell64 {pB pC pT pD vB vC vD : BitVec 64} {vT : BitVec 8}
    {m' mF mAll' : Mem 64} (hF : (cell64 pB vB ⋆ cell64 pC vC) mF)
    (hAll : (Eq m' ⋆ Eq mF ⋆ cell (t := i8) pT vT ⋆ cell64 pD vD) mAll') :
    ∃ m1 : Mem 64, (Eq m1 ⋆ region pD 8) mAll' ∧
      ∃ m2 : Mem 64, (Eq m2 ⋆ region pT 1) m1 ∧
        ∃ m3 : Mem 64, (Eq m3 ⋆ region pC 8) m2 ∧ (Eq m' ⋆ region pB 8) m3 := by
  obtain ⟨m1, hRegD, hRest1⟩ := stackalloc_exit_cell64 (p := pD) (v := vD) (by fperm hAll)
  obtain ⟨m2, hRegT, hRest2⟩ := stackalloc_exit_u8 (p := pT) (v := vT) (by fperm hRest1)
  obtain ⟨m3, hRegC, hRegB⟩ := recv_exit_frame2 hF (by fperm hRest2)
  exact ⟨m1, hRegD, m2, hRegT, m3, hRegC, hRegB⟩

public theorem bv64_neg_u8_toInt_neg {al : UInt8} (hpos : 0 < al.toNat) :
    (-BitVec.setWidth 64 (BitVec.ofNat 32 al.toNat)).toInt < 0 := by
  have hlt := al.toNat_lt
  have hnat : (BitVec.setWidth 64 (BitVec.ofNat 32 al.toNat)).toNat = al.toNat := by
    rw [bv_zext_toNat (by decide : 32 ≤ 64), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, hnat,
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - al.toNat < 2 ^ 64)]
  split <;> omega

public theorem bv64_neg_trunc32_u8 (al : UInt8) :
    (-(-BitVec.setWidth 64 (BitVec.ofNat 32 al.toNat))).setWidth 32 =
      BitVec.ofNat 32 al.toNat := by
  apply BitVec.eq_of_toNat_eq; have hlt := al.toNat_lt
  rw [BitVec.neg_neg, BitVec.toNat_setWidth, bv_zext_toNat (by decide : 32 ≤ 64),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

public theorem bsslOpenOutcome_err_pos {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {seq : UInt64} {recBs : List UInt8} {al : UInt8}
    (herr : bsslOpenOutcome c keys seq recBs = .err al) : 0 < al.toNat := by
  cases recBs with
  | nil => simp [bsslOpenOutcome] at herr; subst herr; decide
  | cons b0 t0 => cases t0 with
    | nil => simp [bsslOpenOutcome] at herr; subst herr; decide
    | cons b1 t1 => cases t1 with
      | nil => simp [bsslOpenOutcome] at herr; subst herr; decide
      | cons b2 t2 => cases t2 with
        | nil => simp [bsslOpenOutcome] at herr; subst herr; decide
        | cons b3 t3 => cases t3 with
          | nil => simp [bsslOpenOutcome] at herr; subst herr; decide
          | cons b4 rest =>
            unfold bsslOpenOutcome at herr; dsimp only at herr
            split at herr; · cases herr; decide
            split at herr; · cases herr; decide
            split at herr; · cases herr; decide
            split at herr; · cases herr; decide
            split at herr; · cases herr; decide
            cases hopen : tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seq)
                [b0, b1, b2, b3, b4] rest with
            | none => simp [hopen] at herr; subst herr; decide
            | some inner =>
              rw [hopen] at herr; dsimp only at herr
              split at herr; · cases herr; decide
              split at herr; · cases herr; decide
              cases hsc : tls13UnpadScanBssl inner with
              | none => simp [hsc] at herr; subst herr; decide
              | some cc =>
                rw [hsc] at herr; dsimp only at herr
                split at herr; · cases herr; decide
                split at herr; · cases herr; decide
                cases herr

public theorem ccs6_write_eq_recv (bs : List UInt8) (hL : bs.length = 6) :
    let p1 := Int.toBytes 1 (20#8 : BitVec 8).toInt ++ bs.drop 1
    let p2 := p1.take 1 ++ Int.toBytes 1 (3#8 : BitVec 8).toInt ++ p1.drop (1 + 1)
    let p3 := p2.take 2 ++ Int.toBytes 1 (3#8 : BitVec 8).toInt ++ p2.drop (2 + 1)
    let p4 := p3.take 3 ++ Int.toBytes 1 (0#8 : BitVec 8).toInt ++ p3.drop (3 + 1)
    let p5 := p4.take 4 ++ Int.toBytes 1 (1#8 : BitVec 8).toInt ++ p4.drop (4 + 1)
    p5.take 5 ++ Int.toBytes 1 (1#8 : BitVec 8).toInt ++ p5.drop (5 + 1) = ccsRecordBytes := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hL)
  rfl

/-! ## 2. Sub-Call Wrappers (`cw_read_u16`, `cw_ensure_hs_buf`) -/

public theorem wpRoInd_cw_read_u16_rec3 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {basePtr : BitVec 64} {bs : List UInt8} {m : Mem 64}
    {a_p : Arg Val i64} {k : Tup Val [i16] → Expr Val Cont rs}
    (hRead16 : Γ.Has "cw_read_u16" (cwReadU16Spec ro))
    (hRd : BytesReadable ro m basePtr bs) (hFit : 5 ≤ bs.length) (hMax : bs.length < 2 ^ 64)
    (ha : Arg.val a_p = basePtr + 3#64)
    (hk : ∀ v : BitVec 16, v.toNat = (decodeU16BE ((bs.drop 3).take 2)).getD 0 →
      wpRoInd ro Γ Ψ Q X (k (v, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call "cw_read_u16" (as := [i64]) (bs := [i16]) (a_p, ()) k) m := by
  have hSl := bytesReadable_slice ro m basePtr bs 3 2 (by omega) hMax hRd
  let b0 := ((bs.drop 3).take 2).getD 0 0
  let b1 := ((bs.drop 3).take 2).getD 1 0
  have hTk : (bs.drop 3).take 2 = [b0, b1] := by
    have hL : ((bs.drop 3).take 2).length = 2 :=
      List.length_take_of_le (by rw [List.length_drop]; omega)
    rcases h : (bs.drop 3).take 2 with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try (simp [h] at hL)
    simp [b0, b1, h]
  rw [hTk] at hSl
  refine FC.Head.head_wpRoInd_call (vs := (basePtr + 3#64, ())) (by simp [vals, ha])
    (hRead16 _ m _ X ⟨b0, b1, hSl, ?_⟩)
  exact hk (cwReadU16Bv b0 b1) (by rw [hTk, cwReadU16Bv_toNat])

public theorem wpRoInd_cw_ensure_hs_buf_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {hsPtr pBuf pCap ptBuf ptCap : BitVec 64}
    {hs hs1 : SSL_HANDSHAKE} {F : Mem 64 → Prop} {m : Mem 64}
    {a_hs a_pb a_pc : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (hEns : Γ.Has "cw_ensure_hs_buf" cwEnsureHsBufSpec)
    (hEnsEq : ensureHsBufPure hs = (ptBuf, ptCap, hs1))
    (hAhs : Arg.val a_hs = hsPtr) (hApb : Arg.val a_pb = pBuf) (hApc : Arg.val a_pc = pCap)
    (hm : (Eq (hs.At hsPtr) ⋆ cell64 pBuf 0#64 ⋆ cell64 pCap 0#64 ⋆ F) m)
    (hk : ∀ m', (Eq (hs1.At hsPtr) ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆ F) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call "cw_ensure_hs_buf" (as := [i64, i64, i64]) (bs := [])
      (a_hs, a_pb, a_pc, ()) k) m := by
  have hmReg : (Eq (hs.At hsPtr) ⋆ region pBuf 8 ⋆ region pCap 8 ⋆ F) m := by
    have h1 := sep_mono (P := cell64 pBuf 0#64) (P' := region pBuf 8)
      (fun _ hx => ⟨Int.toBytes 8 (0#64 : BitVec 64).toInt, Int.toBytes_length _ _, hx.symm⟩)
      (by fperm hm : (cell64 pBuf 0#64 ⋆ _) m)
    have h2 := sep_mono (P := cell64 pCap 0#64) (P' := region pCap 8)
      (fun _ hx => ⟨Int.toBytes 8 (0#64 : BitVec 64).toInt, Int.toBytes_length _ _, hx.symm⟩)
      (by fperm h1 : (cell64 pCap 0#64 ⋆ _) m)
    fperm h2
  refine FC.Head.head_wpRoInd_call (vs := (hsPtr, pBuf, pCap, ()))
    (by simp [vals, hAhs, hApb, hApc]) (hEns _ m _ X ⟨hs, F, hmReg, ?_⟩)
  rw [hEnsEq]; dsimp only
  exact fun m' hm' => hk m' hm'

/-! ## 3. Early-Exit Branch Proofs (`dead`, `framing`, `CCS`) -/

public theorem recv_record_dead_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {hsPtr recPtr recLen outPtr outLenPtr : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {hs : SSL_HANDSHAKE} {R0 : Mem 64 → Prop}
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hDead : hs.dead ≠ 0#8 ∨ hs.state = 255#32)
    (hQ : ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
      ∀ m2, (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 →
        Q (-80#32, ()) m2) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body
  sym => ro_nogrp; ftactic =>
  rename_i m1 hm1
  have hm1' : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 := by framecalc
  clear hm1
  have hQ1 := hQ m1 hm1'
  rcases hDead with hD | hS
  · have := (bv8_zext32_ne_zero _).mpr hD
    sym => fsteps; tactic => exact hQ1 _ (by framecalc)
  · by_cases hD : hs.dead = 0#8
    · sym => fsteps; tactic => exact hQ1 _ (by framecalc)
    · have := (bv8_zext32_ne_zero _).mpr hD
      sym => fsteps; tactic => exact hQ1 _ (by framecalc)

set_option maxHeartbeats 500000 in
public theorem recv_record_framing_ccs_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hRead16 : Γ.Has "cw_read_u16" (cwReadU16Spec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    {hsPtr recPtr recLen outPtr outLenPtr : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {hs : SSL_HANDSHAKE} {R0 : Mem 64 → Prop}
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hAlive : ¬ (hs.dead ≠ 0#8 ∨ hs.state = 255#32))
    (hBranch : ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
      let allowPlain : BitVec 8 := if hs.state = 0#32 ∨ hs.state = 2#32 then 1#8 else 0#8
      if recPtr = 0#64 ∨ recLen.toNat < 5 then
        SpecBind (bsslTls13FailEmitSpec ro)
          (hsPtr, 50#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X
      else
        ∃ recBs : List UInt8, recBs.length = recLen.toNat ∧
          BytesReadableDisj ro R0 m1 recPtr recBs ∧
          match recBs with
          | b0 :: b1 :: _ :: b3 :: b4 :: rest =>
            let recBody := b3.toNat * 256 + b4.toNat
            (5 + recBody ≠ recLen.toNat ∨ b0 = ssl3RtChangeCipherSpec) ∧
            if 5 + recBody ≠ recLen.toNat then
              SpecBind (bsslTls13FailEmitSpec ro)
                (hsPtr, 50#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X
            else if b1 ≠ 0x03 then
              SpecBind (bsslTls13FailEmitSpec ro)
                (hsPtr, 70#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X
            else if hs.state ≠ 14#32 ∧ ¬(hs.state = 0#32 ∧ hs.hrr_received = 0#8) ∧
                    recBody = 1 ∧ rest.getD 0 0 = 1 ∧ hs.empty_record_count.toNat < 32 then
              let c1 := hs.empty_record_count + 1#8
              let hsC := (hs.set_empty_record_count c1).set_consec_ccs_count c1
              ∀ m2, (Eq (hsC.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 → Q (2#32, ()) m2
            else
              SpecBind (bsslTls13FailEmitSpec ro)
                (hsPtr, 10#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X
          | _ => False) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  simp only [not_or, Classical.not_not] at hAlive; rcases hAlive with ⟨hDead0, hStNe255⟩
  let allowPlain : BitVec 8 := if hs.state = 0#32 ∨ hs.state = 2#32 then 1#8 else 0#8
  have hAp32 : (if hs.state = 0#32 ∨ hs.state = 2#32 then 1#32 else 0#32).setWidth 8 =
      allowPlain := by dsimp only [allowPlain]; split <;> rfl
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body
  sym => ro_nogrp; ftactic =>
  rename_i m1 hm1
  have hm1' : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 := by framecalc
  clear hm1
  refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i32])
    (fun (vAp, ()) m_ => vAp = (if hs.state = 0#32 ∨ hs.state = 2#32 then 1#32 else 0#32) ∧ m1 = m_)
    (fun _ _ => by
      by_cases h0 : hs.state = 0#32
      · sym => fsteps; tactic => exact ⟨by simp [h0], rfl⟩
      · by_cases h2 : hs.state = 2#32
        · sym => fsteps; tactic => exact ⟨by simp [h2], rfl⟩
        · sym => fsteps; tactic => exact ⟨by simp [h0, h2], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  have hBr := hBranch m1 hm1'; dsimp only at hBr
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [])
    (fun () m_ => m1 = m_ ∧ SpecBind (bsslTls13FailEmitSpec ro)
      (hsPtr, 50#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X) ?_ ?_
  · intro J50 hJ50
    by_cases hShort : recPtr = 0#64 ∨ recLen.toNat < 5
    · rw [ite_eq_left hShort] at hBr
      rcases hShort with rfl | hLt5
      · sym => fsteps; tactic => exact ⟨rfl, hBr⟩
      · have hLtBv : recLen < 5#64 := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; exact hLt5
        by_cases hR0 : recPtr = 0#64
        · subst hR0; sym => fsteps; tactic => exact ⟨rfl, hBr⟩
        · sym => fsteps; tactic => exact ⟨rfl, hBr⟩
    · rw [ite_eq_right hShort] at hBr
      simp only [not_or, Nat.not_lt] at hShort; rcases hShort with ⟨hRecNN, hGe5⟩
      have hNotLt5 : ¬ (recLen < 5#64) := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; omega
      rcases hBr with ⟨recBs, hRecL, hRecRdDisj, hMatch⟩
      have hRecRd : BytesReadable ro m1 recPtr recBs :=
        bytesReadableDisj_to_bytesReadable ro (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64) R0 m1
          recPtr recBs (by fperm hm1') hRecRdDisj
      rcases recBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
        try (simp at hRecL; omega)
      dsimp only at hMatch; rcases hMatch with ⟨hCaseDisj, hBody⟩
      sym => fsteps; ftactic =>
      refine wpRoInd_cw_read_u16_rec3 hRead16 hRecRd (by omega) (by rw [hRecL]; exact recLen.isLt)
        (by simp [Arg.val]) fun vBody hBodyNat => ?_
      have hBodyEq : vBody.toNat = b3.toNat * 256 + b4.toNat := by rw [hBodyNat]; rfl
      have h5Add : (5#64 + vBody.setWidth 64).toNat = 5 + (b3.toNat * 256 + b4.toNat) := by
        have := vBody.isLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, bv_zext_toNat (by decide : 16 ≤ 64),
          Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64), Nat.mod_eq_of_lt (by omega), hBodyEq]
      by_cases hMis : 5 + (b3.toNat * 256 + b4.toNat) ≠ recLen.toNat
      · rw [ite_eq_left hMis] at hBody
        have hNeBv : 5#64 + vBody.setWidth 64 ≠ recLen := fun h =>
          hMis (h5Add.symm.trans (congrArg BitVec.toNat h))
        sym => fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
          (vs := (hsPtr, 50#32, outPtr, outLenPtr, allowPlain, ())) ?_ ?_
        · simp [vals, Arg.val, hAp32]
        exact hFailEmit _ m1 _ X (hBody _ (fun _ _ _ => by sym => fsteps))
      · rw [ite_eq_right hMis] at hBody
        have hEqBv : 5#64 + vBody.setWidth 64 = recLen :=
          BitVec.eq_of_toNat_eq (h5Add.trans (Classical.not_not.mp hMis))
        have hb0Eq : b0 = ssl3RtChangeCipherSpec := hCaseDisj.resolve_left hMis
        subst hb0Eq
        have hLd0 := bytesReadable_load_byte0 ro m1 recPtr _ (by simp)
          (by rw [hRecL]; exact recLen.isLt) hRecRd
        have hLd1 := bytesReadable_load_byte ro m1 recPtr _ 1 (by simp)
          (by rw [hRecL]; exact recLen.isLt) hRecRd
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hLd0 hLd1
        sym => ro_nogrp; ftactic =>
        refine FC.Head.head_wpRoInd_load (by simp [Arg.val, BitVec.add_zero]) hLd0 ?_
        sym => ro_nogrp; ftactic =>
        refine FC.Head.head_wpRoInd_load (by simp [Arg.val]) hLd1 ?_
        by_cases hb1 : b1 ≠ 0x03
        · rw [ite_eq_left hb1] at hBody
          have := uint8_ne_zext32 hb1 (by decide)
          sym => fsteps; ftactic =>
          refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
            (vs := (hsPtr, 70#32, outPtr, outLenPtr, allowPlain, ())) ?_ ?_
          · simp [vals, Arg.val, hAp32]
          exact hFailEmit _ m1 _ X (hBody _ (fun _ _ _ => by sym => fsteps))
        · rw [ite_eq_right hb1] at hBody
          have hb1Eq : b1 = 0x03 := Classical.not_not.mp hb1; subst hb1Eq
          sym => ro_nogrp; ftactic =>
          let ccsAllowed : Prop := hs.state ≠ 14#32 ∧ ¬(hs.state = 0#32 ∧ hs.hrr_received = 0#8)
          refine wpRoInd_join (ts := [i32])
            (fun (vCa, ()) m_ => vCa = (if ccsAllowed then 1#32 else 0#32) ∧ m1 = m_)
            (fun _ _ => by
              by_cases h14 : hs.state = 14#32
              · sym => fsteps; tactic => exact ⟨by simp [ccsAllowed, h14], rfl⟩
              · by_cases h0 : hs.state = 0#32
                · by_cases hh0 : hs.hrr_received = 0#8
                  · sym => fsteps; tactic => exact ⟨by simp [ccsAllowed, h0, hh0], rfl⟩
                  · have := (bv8_zext32_ne_zero _).mpr hh0
                    sym => fsteps; tactic => exact ⟨by simp [ccsAllowed, h0, hh0], rfl⟩
                · sym => fsteps; tactic => exact ⟨by simp [ccsAllowed, h14, h0], rfl⟩) ?_
          rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          sym => ro_nogrp; ftactic =>
          refine wpRoInd_join (ts := [])
            (fun () m_ => m1 = m_ ∧ SpecBind (bsslTls13FailEmitSpec ro)
              (hsPtr, 10#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X) ?_
            (fun ⟨⟩ _ ⟨rfl, hFe⟩ => by
              refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
                (vs := (hsPtr, 10#32, outPtr, outLenPtr, allowPlain, ())) ?_ ?_
              · simp [vals, Arg.val, hAp32]
              exact hFailEmit _ m1 _ X (hFe _ (fun _ _ _ => by sym => fsteps)))
          intro J10 hJ10
          by_cases hOk : hs.state ≠ 14#32 ∧ ¬(hs.state = 0#32 ∧ hs.hrr_received = 0#8) ∧
              b3.toNat * 256 + b4.toNat = 1 ∧ rest.getD 0 0 = 1 ∧
              hs.empty_record_count.toNat < 32
          · rw [ite_eq_left hOk] at hBody
            rcases hOk with ⟨hNe14, hNot00, hBody1, hR5, hCntLt⟩
            have hCa : ccsAllowed := ⟨hNe14, hNot00⟩
            have hCaBv : (if ccsAllowed then 1#32 else 0#32).setWidth 8 = 1#8 := by simp [hCa]
            have hVBody1 : vBody.setWidth 64 = 1#64 := by
              apply BitVec.eq_of_toNat_eq
              rw [bv_zext_toNat (by decide : 16 ≤ 64), hBodyEq, hBody1]; rfl
            have hLd5 := bytesReadable_load_byte ro m1 recPtr _ 5
              (by rw [hRecL]; omega) (by rw [hRecL]; exact recLen.isLt) hRecRd
            have hR5Eq : (ssl3RtChangeCipherSpec :: 3 :: b2 :: b3 :: b4 :: rest)[5]'(by
                rw [hRecL]; omega) = 1 := by
              rcases rest with _ | ⟨r0, _⟩
              · simp at hRecL; omega
              · exact hR5
            rw [hR5Eq] at hLd5
            have hCntBv : hs.empty_record_count.setWidth 32 < 32#32 := by
              rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32), BitVec.toNat_ofNat]
              exact hCntLt
            have hAdd1 := bv_u8_add1_eq hs.empty_record_count
            sym => ro_nogrp; ftactic =>
            refine FC.Head.head_wpRoInd_load (by simp [Arg.val]) hLd5 ?_
            sym => fsteps; tactic => rw [hAdd1] at *; framecalc
          · rw [ite_eq_right hOk] at hBody
            by_cases hCa : ccsAllowed
            · have hCaBv : (if ccsAllowed then 1#32 else 0#32).setWidth 8 = 1#8 := by simp [hCa]
              by_cases hBody1 : b3.toNat * 256 + b4.toNat = 1
              · have hVBody1 : vBody.setWidth 64 = 1#64 := by
                  apply BitVec.eq_of_toNat_eq
                  rw [bv_zext_toNat (by decide : 16 ≤ 64), hBodyEq, hBody1]; rfl
                rcases rest with _ | ⟨r0, rest'⟩
                · simp at hRecL; omega
                have hLd5 := bytesReadable_load_byte ro m1 recPtr _ 5
                  (by rw [hRecL]; omega) (by rw [hRecL]; exact recLen.isLt) hRecRd
                dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hLd5
                sym => ro_nogrp; ftactic =>
                refine FC.Head.head_wpRoInd_load (by simp [Arg.val]) hLd5 ?_
                by_cases hR5 : r0 = 1
                · subst hR5
                  have hCntGe : ¬ (hs.empty_record_count.setWidth 32 < 32#32) := by
                    rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32), BitVec.toNat_ofNat]
                    exact fun hlt => hOk ⟨hCa.1, hCa.2, hBody1, rfl, hlt⟩
                  sym => fsteps; tactic => exact ⟨rfl, hBody⟩
                · have hR5Ne := uint8_ne_zext32 hR5 (by decide)
                  sym => fsteps; tactic => exact ⟨rfl, hBody⟩
              · have hVBodyNe : vBody.setWidth 64 ≠ 1#64 := fun h => hBody1 (by
                  have := congrArg BitVec.toNat h
                  rw [bv_zext_toNat (by decide : 16 ≤ 64), hBodyEq] at this; exact this)
                sym => fsteps; tactic => exact ⟨rfl, hBody⟩
            · have hCaBv : (if ccsAllowed then 1#32 else 0#32).setWidth 8 = 0#8 := by simp [hCa]
              sym => fsteps; tactic => exact ⟨rfl, hBody⟩
  · rintro ⟨⟩ _ ⟨rfl, hFe⟩
    refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
      (vs := (hsPtr, 50#32, outPtr, outLenPtr, allowPlain, ())) ?_ ?_
    · simp [vals, Arg.val, hAp32]
    exact hFailEmit _ m1 _ X (hFe _ (fun _ _ _ => by sym => fsteps))

#assert_std3 is_wpRoInd_stackalloc
#assert_std3 recv_nullReserved_of_storeInt
#assert_std3 recv_rec_rd_lift
#assert_std3 recv_stackalloc_cell64_disj_nr
#assert_std3 recv_frame2_pack
#assert_std3 recv_frame2_extend
#assert_std3 recv_exit_frame2
#assert_std3 recv_exit_frame3_cell64
#assert_std3 recv_exit_frame4_u8_cell64
#assert_std3 wpRoInd_cw_read_u16_rec3
#assert_std3 wpRoInd_cw_ensure_hs_buf_call
#assert_std3 recv_record_dead_wp
#assert_std3 recv_record_framing_ccs_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
