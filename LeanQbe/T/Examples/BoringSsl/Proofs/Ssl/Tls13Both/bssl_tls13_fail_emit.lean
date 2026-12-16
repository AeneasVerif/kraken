/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_tls13_fail_emit` (`Proofs.Ssl.Tls13Both`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem hsFailClosed_set_write_aead_seq (hs : SSL_HANDSHAKE) (s : BitVec 64)
    (alert : BitVec 32) :
    hsFailClosed (hs.set_write_aead (hs.write_aead.set_seq s)) alert = hsFailClosed hs alert := rfl

private theorem byte_trunc_and_ff (alert : BitVec 32) :
    (UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32))).toBitVec =
      BitVec.setWidth 8 (alert &&& 0xff#32) := by
  simp

private theorem storeInt_mem_of_mem {m : Mem 64} {p k : BitVec 64} {n : Nat} {v : Int}
    (h : k ∈ m) : k ∈ Mem.storeInt m p n v := by
  simp only [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  exact Or.inl h

private theorem abuf_bytes_eq (alert : BitVec 32) :
    let z := Int.toBytes 2 (0#16).toInt
    let b0 := Int.toBytes 1 (2#8).toInt ++ z.drop 1
    let b1 := b0.take 1 ++ Int.toBytes 1 (BitVec.setWidth 8 (alert &&& 0xff#32)).toInt ++ b0.drop 2
    b1 = [2, UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32))] := by
  dsimp only
  have h1 : Int.toBytes 1 (BitVec.setWidth 8 (alert &&& 0xff#32)).toInt =
      [UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32))] := by
    rw [toBytes_1_bv8]; congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  rw [h1]; simp only [Int.toBytes, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, List.nil_append, List.cons_append]
  have h2 : UInt8.ofNat (Int.take 2 8).toNat = 2 := by decide
  simp [h2]

private theorem call_fail_closed_tr {ro : RoState}
    {hsPtr : BitVec 64} {alert : BitVec 32} {hs : SSL_HANDSHAKE} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hhsNe : hsPtr ≠ 0#64) (hvt : HsAeadVtablesRo ro m hs)
    (hm : (Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ P) m)
    (hQ : ∀ m', (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs ⋆ P) m' →
      Q (-alert, ()) m') :
    bsslTls13FailClosedSpec ro (hsPtr, alert, ()) m (fun () m' => Q (-alert, ()) m') X := by
  dsimp only [bsslTls13FailClosedSpec]
  rw [ite_eq_right hhsNe]
  refine ⟨hs, P, hvt.1, hvt.2, ?_⟩
  by_cases htb : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  · rw [ite_eq_left htb]
    dsimp only [HsTrWipePre] at hm; rw [ite_eq_left htb] at hm
    refine ⟨by fperm hm, fun m' hm' => ?_⟩
    apply hQ m'; dsimp only [HsTrWipePost]; rw [ite_eq_left htb]; fperm hm'
  · rw [ite_eq_right htb]
    dsimp only [HsTrWipePre] at hm; rw [ite_eq_right htb, sep_emp] at hm
    refine ⟨by fperm hm, fun m' hm' => ?_⟩
    apply hQ m'; dsimp only [HsTrWipePost]; rw [ite_eq_right htb, sep_emp]; fperm hm'

private theorem wp_neg_ret {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {alert : BitVec 32} {m' : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : Q (-alert, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ (Op.mk (.neg i32) (Arg.var alert, ())) fun r => .ret (Arg.var r.1, ())) m' := by
  dsimp only [wpRoInd, Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]; exact h

private theorem fail_emit_seal_sat_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hSeal : Γ.Has "bssl_tls_seal_record" (bsslTlsSealRecordSpec ro))
    {hsPtr outPtr abufPtr alenPtr ccsOff : BitVec 64}
    {hs1 : SSL_HANDSHAKE}
    {Rest : Mem 64 → Prop} {mAl : Mem 64} {Q' : Post [i32]} {X' : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hsat : hs1.write_aead.seq = 0xffffffffffffffff#64)
    (hmAl : (Eq (hs1.At hsPtr) ⋆ Rest) mAl)
    (hk : wpRoInd ro Γ Ψ Q' X' (k (-80#64, ())) mAl) :
    wpRoInd ro Γ Ψ Q' X'
      (.call "bssl_tls_seal_record" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        (Arg.var (hsPtr + 904#64), Arg.imm 21,
          Arg.var (abufPtr + BitVec.signExtend 64 (0 : BitVec 32)),
          Arg.imm 2, Arg.var (outPtr + ccsOff),
          Arg.var (alenPtr + BitVec.signExtend 64 (0 : BitVec 32)), ()) k) mAl := by
  by_cases hguard : hsPtr + 904#64 = 0#64 ∨ outPtr + ccsOff = 0#64 ∨ alenPtr = 0#64 ∨
      (abufPtr = 0#64 ∧ (2#64 : BitVec 64) ≠ 0#64)
  · refine wpRoInd_call_m hSeal ?_
    dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
    rw [bv64_add_sext0, bv64_add_sext0, show (2 : BitVec 64) = 2#64 from rfl,
      ite_eq_left hguard]
    exact hk
  · refine wpRoInd_call_m hSeal ?_
    dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
    rw [bv64_add_sext0, bv64_add_sext0, show (2 : BitVec 64) = 2#64 from rfl,
      ite_eq_right hguard]
    have hfWa := sep_slice_focus hsPtr hs1.toBytes 2752 904 608 Rest mAl
      (SSL_HANDSHAKE.toBytes_length hs1) (by decide) (by decide) hmAl
    rw [SSL_HANDSHAKE.slice_write_aead] at hfWa
    refine ⟨hs1.write_aead, _,
      by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using hfWa, ?_⟩
    rw [ite_eq_left (Or.inl hsat)]; exact hk

private theorem fail_emit_seal_ok_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hSeal : Γ.Has "bssl_tls_seal_record" (bsslTlsSealRecordSpec ro))
    {hsPtr outPtr abufPtr alenPtr ccsOff : BitVec 64}
    {hs1 : SSL_HANDSHAKE} {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {alertPt : List UInt8} {R1 : Mem 64 → Prop} {mAl : Mem 64}
    {Q' : Post [i32]} {X' : XPost} {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hv : HsPtrValid hsPtr) (houtOffNe0 : outPtr + ccsOff ≠ 0#64)
    (halNe0 : alenPtr ≠ 0#64) (habNe0 : abufPtr ≠ 0#64)
    (hsat : hs1.write_aead.seq ≠ 0xffffffffffffffff#64)
    (ha0 : hs1.write_aead.ctx.aead ≠ 0#64)
    (hinv : SslAeadCtxInv ro hs1.write_aead c keys (UInt64.ofBitVec hs1.write_aead.seq))
    (hdisjAl : mAl.inter ro.mem = ∅)
    (hvtW : EvpAeadVtableRo ro hs1.write_aead.ctx.aead)
    (halRo8 : ((Int.toBytes 8 (0#64).toInt).At alenPtr).inter ro.mem = ∅)
    (hptL : alertPt.length = 2)
    (hmAl : (Eq (hs1.At hsPtr) ⋆ region (outPtr + ccsOff) 24 ⋆ cell64 alenPtr 0#64 ⋆
      Eq (alertPt.At abufPtr) ⋆ R1) mAl)
    (hseal :
      match tlsRecordSealBssl c keys (UInt64.ofBitVec hs1.write_aead.seq) alertPt 21 0 with
      | .error _ => False
      | .ok sealedAl =>
        let hs2 := hs1.set_write_aead (hs1.write_aead.set_seq (hs1.write_aead.seq + 1#64))
        ∀ m2, m2.inter ro.mem = ∅ →
          (Eq (hs2.At hsPtr) ⋆ Eq (sealedAl.At (outPtr + ccsOff)) ⋆ cell64 alenPtr 24#64 ⋆
            Eq (alertPt.At abufPtr) ⋆ R1) m2 →
          wpRoInd ro Γ Ψ Q' X' (k (1#64, ())) m2) :
    wpRoInd ro Γ Ψ Q' X'
      (.call "bssl_tls_seal_record" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        (Arg.var (hsPtr + 904#64), Arg.imm 21,
          Arg.var (abufPtr + BitVec.signExtend 64 (0 : BitVec 32)),
          Arg.imm 2, Arg.var (outPtr + ccsOff),
          Arg.var (alenPtr + BitVec.signExtend 64 (0 : BitVec 32)), ()) k) mAl := by
  have hwaNe0 : hsPtr + 904#64 ≠ 0#64 := hsPtr_add_ne_zero hv (by decide)
  have haliasF : recBuffersAlias abufPtr 2#64 (outPtr + ccsOff) 24#64 = false :=
    recBuffersAlias_false_of_disjoint (aLen := 2#64) (bLen := 24#64) hptL (by fperm hmAl)
  refine wpRoInd_call_m hSeal ?_
  dsimp only [vals, Arg.val, bsslTlsSealRecordSpec]
  rw [bv64_add_sext0, bv64_add_sext0, show (2 : BitVec 64) = 2#64 from rfl,
    show UInt8.ofBitVec (BitVec.setWidth 8 ((21 : BitVec 64) &&& 255#64)) = 21 from by decide,
    show ((21 : BitVec 64) >>> 8).toNat = 0 from by decide,
    ite_eq_right (by simp [hwaNe0, houtOffNe0, halNe0, habNe0])]
  have hfWa := sep_slice_focus hsPtr hs1.toBytes 2752 904 608
    (region (outPtr + ccsOff) 24 ⋆ cell64 alenPtr 0#64 ⋆ Eq (alertPt.At abufPtr) ⋆ R1) mAl
    (SSL_HANDSHAKE.toBytes_length hs1) (by decide) (by decide) (by fperm hmAl)
  rw [SSL_HANDSHAKE.slice_write_aead] at hfWa
  refine ⟨hs1.write_aead, _,
    by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using hfWa, ?_⟩
  rw [ite_eq_right (by simp [hsat, ha0]), ite_eq_right (by decide),
    ite_eq_right (by simpa using haliasF)]
  let FrameF : Mem 64 → Prop :=
    Eq ((hs1.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
    Eq ((hs1.toBytes.take 904).At hsPtr) ⋆ Eq (alertPt.At abufPtr) ⋆ R1
  have hfReg : (Eq (hs1.write_aead.At (hsPtr + 904#64)) ⋆ region (outPtr + ccsOff) 24 ⋆
      region alenPtr 8 ⋆ FrameF) mAl := by
    have hc := cell64_to_region_sep (by fperm hfWa : (cell64 alenPtr 0#64 ⋆ _) mAl)
    simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using
      (by fperm hc : (Eq (hs1.write_aead.At (hsPtr + BitVec.ofNat 64 904)) ⋆
        region (outPtr + ccsOff) 24 ⋆ region alenPtr 8 ⋆ FrameF) mAl)
  have hRoWa : ∀ actx : SSL_AEAD_CTX, (actx.At (hsPtr + 904#64)).inter ro.mem = ∅ := by
    intro actx
    have h1 : (Eq (hs1.write_aead.At (hsPtr + 904#64)) ⋆
        (region (outPtr + ccsOff) 24 ⋆ region alenPtr 8 ⋆ FrameF)) mAl := by fperm hfReg
    rcases sep_iff.mp h1 with ⟨_, _, hu, _, rfl, _⟩
    exact mem_inter_empty_iff.mpr fun k hk => mem_inter_empty_iff.mp hdisjAl k
      (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl (by
        simpa [mem_At_iff, SSL_AEAD_CTX.toBytes_length] using hk)))
  have hRoOut24 : ∀ bs : List UInt8, bs.length = 24 →
      (bs.At (outPtr + ccsOff)).inter ro.mem = ∅ := by
    intro bs hl
    have h1 : (region (outPtr + ccsOff) 24 ⋆
        (Eq (hs1.write_aead.At (hsPtr + 904#64)) ⋆ region alenPtr 8 ⋆ FrameF)) mAl := by fperm hfReg
    rcases sep_iff.mp h1 with ⟨_, _, hu, _, ⟨bs0, hl0, rfl⟩, _⟩
    exact mem_inter_empty_iff.mpr fun k hk => mem_inter_empty_iff.mp hdisjAl k
      (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl (by simpa [mem_At_iff, hl0, hl] using hk)))
  have hRoAl : ∀ v : BitVec 64, ((Int.toBytes 8 v.toInt).At alenPtr).inter ro.mem = ∅ :=
    fun v => mem_inter_empty_iff.mpr fun k hk =>
      mem_inter_empty_iff.mp halRo8 k (by simpa [mem_At_iff, Int.toBytes_length] using hk)
  let FrameRo : Mem 64 → Prop := fun mr => FrameF mr ∧ mr.inter ro.mem = ∅
  have hfRegRo : (Eq (hs1.write_aead.At (hsPtr + 904#64)) ⋆ region (outPtr + ccsOff) 24 ⋆
      region alenPtr 8 ⋆ FrameRo) mAl := by
    rcases sep_iff.mp hfReg with ⟨mL, mF, hu, hd, hL, hF⟩
    have hdF : mF.inter ro.mem = ∅ := mem_inter_empty_iff.mpr fun k hk =>
      mem_inter_empty_iff.mp hdisjAl k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))
    exact sep_iff.mpr ⟨mL, mF, hu, hd, hL, hF, hdF⟩
  refine ⟨c, keys, alertPt, FrameRo, hinv, hdisjAl, hvtW, hptL, hfRegRo,
    Or.inl fun mr hmr =>
      ⟨Eq ((hs1.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
        Eq ((hs1.toBytes.take 904).At hsPtr) ⋆ R1, by fperm hmr.1⟩, ?_⟩
  cases hsRes : tlsRecordSealBssl c keys (UInt64.ofBitVec hs1.write_aead.seq) alertPt 21 0 with
  | error e => rw [hsRes] at hseal; exact hseal
  | ok sealedAl =>
    rw [hsRes] at hseal
    have hslLen : sealedAl.length = 24 := by
      have hseqNe : ¬ UInt64.ofBitVec hs1.write_aead.seq = UInt64.ofNat (2 ^ 64 - 1) := fun h => by
        apply hsat; apply BitVec.eq_of_toNat_eq
        have := congrArg UInt64.toNat h; simpa using this
      unfold tlsRecordSealBssl at hsRes
      simp only [beq_iff_eq, hseqNe, hptL, tls13MaxInnerPlainLen, ↓reduceIte,
        show ¬ (2 + 1 + 0 > 16385) by decide] at hsRes
      injection hsRes with heq; rw [← heq]
      dsimp only [tls13RecordSeal]
      rw [List.length_append, tls13RecordAad_length, tls13AeadSeal_length,
        tls13PackInnerPlaintext_length, hptL]
    intro m2 hm2
    have hdisj2 : m2.inter ro.mem = ∅ := by
      rcases sep_iff.mp hm2 with ⟨m123, mF, hu1, _, h123, _, hdF⟩
      rcases sep_iff.mp h123 with ⟨m12, m3, hu2, _, h12, rfl⟩
      rcases sep_iff.mp h12 with ⟨m1, m2', hu3, _, rfl, rfl⟩
      refine mem_inter_empty_iff.mpr fun k hk => ?_
      rw [← hu1] at hk
      rcases ExtHashMap.mem_union_iff.mp hk with h123k | hFk
      · rw [← hu2] at h123k
        rcases ExtHashMap.mem_union_iff.mp h123k with h12k | h3k
        · rw [← hu3] at h12k
          rcases ExtHashMap.mem_union_iff.mp h12k with h1k | h2k
          · exact mem_inter_empty_iff.mp (hRoWa _) k h1k
          · exact mem_inter_empty_iff.mp (hRoOut24 sealedAl hslLen) k h2k
        · exact mem_inter_empty_iff.mp (hRoAl 24#64) k h3k
      · exact mem_inter_empty_iff.mp hdF k hFk
    have hm2Plain := sep_mono_r (fun _ (hx : FrameRo _) => hx.1) hm2
    let hs2 := hs1.set_write_aead (hs1.write_aead.set_seq (hs1.write_aead.seq + 1#64))
    have hrHs := sep_slice_repack hsPtr hs1.toBytes
      (hs1.write_aead.set_seq (hs1.write_aead.seq + 1#64)).toBytes hs2.toBytes
      2752 904 608
      (Eq (sealedAl.At (outPtr + ccsOff)) ⋆ cell64 alenPtr 24#64 ⋆
        Eq (alertPt.At abufPtr) ⋆ R1) m2
      (SSL_HANDSHAKE.toBytes_length hs1) (SSL_AEAD_CTX.toBytes_length _) (by decide)
      (by decide) (SSL_HANDSHAKE.set_write_aead_toBytes _ _)
      (by simpa [show (BitVec.ofNat 64 904 : BitVec 64) = 904#64 from rfl] using
        (by
          have hP : (Eq ((hs1.write_aead.set_seq (hs1.write_aead.seq + 1#64)).At (hsPtr + 904#64)) ⋆
              Eq (sealedAl.At (outPtr + ccsOff)) ⋆ cell64 alenPtr 24#64 ⋆
              (Eq ((hs1.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
                Eq ((hs1.toBytes.take 904).At hsPtr) ⋆ Eq (alertPt.At abufPtr) ⋆ R1)) m2 := hm2Plain
          fperm hP : (Eq ((hs1.write_aead.set_seq (hs1.write_aead.seq + 1#64)).At
            (hsPtr + 904#64)) ⋆ _) m2))
    exact hseal m2 hdisj2 (by fperm hrHs)

set_option maxHeartbeats 600000 in
/-- Unified WP soundness proof of `bssl_tls13_fail_emit` against `bsslTls13FailEmitSpec ro`. -/
public theorem bssl_tls13_fail_emit_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSeal : Γ.Has "bssl_tls_seal_record" (bsslTlsSealRecordSpec ro))
    (hFail : Γ.Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro)) :
    ∀ a m Q X, bsslTls13FailEmitSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_fail_emit_body a m Q X := by
  rintro ⟨hsPtr, alert, outPtr, outLenPtr, allowPlain, ⟨⟩⟩ m Q X hpre
  dsimp only [bsslTls13FailEmitSpec] at hpre
  unfold Func.wpRoInd bssl_tls13_fail_emit_body
  by_cases hnull : outPtr = 0#64 ∨ outLenPtr = 0#64
  · rw [ite_eq_left hnull] at hpre
    rcases hnull with rfl | rfl
    · sym => fsteps_nogrp; ftactic =>
        exact wpRoInd_call_post hFail hpre fun () _ hm' => wp_neg_ret hm'
    · sym => fsteps_nogrp; all_goals ftactic =>
        exact wpRoInd_call_post hFail hpre fun () _ hm' => wp_neg_ret hm'
  · rw [ite_eq_right hnull] at hpre
    simp only [not_or] at hnull; obtain ⟨houtNe, holNe⟩ := hnull
    rcases hpre with ⟨hs, R, hv, hvt, hbody⟩
    by_cases ha0 : hs.write_aead.ctx.aead = 0#64
    · rw [ite_eq_left ha0] at hbody
      by_cases hap : allowPlain = 0#8
      · rw [ite_eq_left hap] at hbody
        obtain ⟨hm0, hQ⟩ := hbody
        obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
        clear hm0
        by_cases hmd : m.inter ro.mem = ∅
        · sym => fsteps_nogrp; ftactic =>
            rename_i m1 hm1 hdisj1 _
            have hvt1 : HsAeadVtablesRo ro m1 hs :=
              ⟨fun h => ⟨hdisj1, (hvt.1 h).2⟩, fun h => absurd ha0 h⟩
            exact wpRoInd_call_post hFail
              (call_fail_closed_tr hv.1 hvt1 (by fperm hm1) fun m' hm' => hQ m' (by fperm hm'))
              fun () _ h => wp_neg_ret h
        · sym => fsteps_nogrp; ftactic =>
            rename_i m1 hm1 _
            have hvt1 : HsAeadVtablesRo ro m1 hs :=
              ⟨fun h => absurd (hvt.1 h).1 hmd, fun h => absurd ha0 h⟩
            exact wpRoInd_call_post hFail
              (call_fail_closed_tr hv.1 hvt1 (by fperm hm1) fun m' hm' => hQ m' (by fperm hm'))
              fun () _ h => wp_neg_ret h
      · rw [ite_eq_right hap] at hbody
        obtain ⟨hm0, hQ⟩ := hbody
        have hap32 : BitVec.setWidth 32 allowPlain ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hap
        obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, hcells⟩ :=
          region_to_bytes7 (by fperm hc0 : (region outPtr 7 ⋆ _) m)
        clear hm0 hc0
        by_cases hmd : m.inter ro.mem = ∅
        · sym => fsteps_nogrp; ftactic =>
            rename_i m1 hm1 hdisj1
            have hvt1 : HsAeadVtablesRo ro m1 hs :=
              ⟨fun h => ⟨hdisj1, (hvt.1 h).2⟩, fun h => absurd ha0 h⟩
            have hm1' : (Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆
                (Eq ((plainFatalAlertRecord alert).At outPtr) ⋆ cell64 outLenPtr 7#64 ⋆ R)) m1 := by
              unfold plainFatalAlertRecord; rw [bytes7_at_cells, byte_trunc_and_ff]; fperm hm1
            exact wpRoInd_call_post hFail
              (call_fail_closed_tr hv.1 hvt1 hm1' fun m' hm' => hQ m' (by fperm hm'))
              fun () _ h => wp_neg_ret h
        · sym => fsteps_nogrp; ftactic =>
            rename_i m1 hm1
            have hvt1 : HsAeadVtablesRo ro m1 hs :=
              ⟨fun h => absurd (hvt.1 h).1 hmd, fun h => absurd ha0 h⟩
            have hm1' : (Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆
                (Eq ((plainFatalAlertRecord alert).At outPtr) ⋆ cell64 outLenPtr 7#64 ⋆ R)) m1 := by
              unfold plainFatalAlertRecord; rw [bytes7_at_cells, byte_trunc_and_ff]; fperm hm1
            exact wpRoInd_call_post hFail
              (call_fail_closed_tr hv.1 hvt1 hm1' fun m' hm' => hQ m' (by fperm hm'))
              fun () _ h => wp_neg_ret h
    · rw [ite_eq_right ha0] at hbody
      have hdisjM : m.inter ro.mem = ∅ := (hvt.2 ha0).1
      let sendCcs := hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
      let alertPt : List UInt8 := [2, UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32))]
      by_cases hccs : sendCcs
      · have ⟨hcli, hnccs, hinhs⟩ := hccs
        have hccs' : hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 := hccs
        have hinhs32 : BitVec.setWidth 32 hs.in_handshake ≠ 0#32 :=
          (bv8_zext32_ne_zero _).mpr hinhs
        let hs1 := hs.set_ccs_sent 1#8
        have hwaEq : hs1.write_aead = hs.write_aead := rfl
        have hraEq : hs1.read_aead = hs.read_aead := rfl
        have htrEq : hs1.transcript = hs.transcript := rfl
        have htrPreEq : HsTrWipePre hs1 = HsTrWipePre hs := rfl
        have htrPostEq : HsTrWipePost hs1 = HsTrWipePost hs := rfl
        by_cases hsat : hs.write_aead.seq = 0xffffffffffffffff#64
        · simp only [hsat, hcli, hnccs, hinhs, ne_eq, not_false_eq_true, and_self,
            ↓reduceIte] at hbody
          obtain ⟨hm0, hQ⟩ := hbody
          obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
          obtain ⟨b0, b1, b2, b3, b4, b5, h6⟩ :=
            region_to_bytes6 (by fperm hc0 : (region outPtr 6 ⋆ _) m)
          clear hm0 hc0
          sym => fsteps_nogrp; ftactic =>
            rename_i mBase hmBase hdisjB
              abufPtr abBs _ habL habRo _ hmAbAll _ _ _  _ _ _  _ pk1 hpk1 _ _ _
              mAb pkAb hpkAb _ hmAb hdisjAb
              alenPtr alBs _ halL halRo _ hmAlAll _ _  _ _ _  mAl hmAl hdisjAl
            have hpkAbEq : pkAb = alertPt := by
              have := abuf_bytes_eq alert; subst hpkAb hpk1; exact this
            rw [hpkAbEq] at hmAb
            have hpopAl : (Eq mAb ⋆ region alenPtr 8) mAl :=
              sep_mono_r
                (fun _ h => ⟨Int.toBytes 8 (0#64).toInt, Int.toBytes_length 8 _, h.symm⟩) hmAl
            have hpopAb : (Eq mBase ⋆ region abufPtr 2) mAb :=
              sep_mono_r (fun _ h => ⟨alertPt, rfl, h.symm⟩) hmAb
            have hmBase' : (Eq (hs1.At hsPtr) ⋆ HsTrWipePre hs1 ⋆
                (Eq (compatCcsRecord.At outPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R)) mBase := by
              unfold compatCcsRecord; rw [bytes6_at_cells, htrPreEq]; fperm hmBase
            have hmAl' : (Eq (hs1.At hsPtr) ⋆ (HsTrWipePre hs1 ⋆ Eq (compatCcsRecord.At outPtr) ⋆
                cell64 outLenPtr 0#64 ⋆ R ⋆ Eq (alertPt.At abufPtr) ⋆
                Eq ((Int.toBytes 8 (0#64).toInt).At alenPtr))) mAl := by
              have s1 := sep_eq_m_elim hmBase' hmAb
              have s2 := sep_eq_m_elim s1 hmAl; fperm s2
            refine fail_emit_seal_sat_call hSeal (hwaEq.symm ▸ hsat) hmAl' ?_
            sym => fsteps_nogrp; ftactic =>
              refine ⟨mAb, hpopAl, ?_⟩
              sym => fsteps_nogrp; ftactic =>
                refine ⟨mBase, hpopAb, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  have hvt1 : HsAeadVtablesRo ro mBase hs1 :=
                    ⟨fun h => ⟨hdisjB, (hvt.1 h).2⟩, fun h => ⟨hdisjB, (hvt.2 h).2⟩⟩
                  exact wpRoInd_call_post hFail
                    (call_fail_closed_tr hv.1 hvt1 hmBase' fun m' hm' => by
                      rw [htrPostEq] at hm'; exact hQ m' (by fperm hm'))
                    fun () _ h => wp_neg_ret h
        · simp only [hsat, hcli, hnccs, hinhs, ne_eq, not_false_eq_true, and_self,
            ↓reduceIte] at hbody
          rcases hbody with ⟨c, keys, hnr0, hccsNe, hinv, hm0, hseal⟩
          obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
          have hsp : region outPtr (6 + 24) = (region outPtr 6 ⋆ region (outPtr + 6#64) 24) :=
            region_split (by decide)
          rw [hsp] at hc0
          obtain ⟨b0, b1, b2, b3, b4, b5, h6⟩ :=
            region_to_bytes6 (by fperm hc0 : (region outPtr 6 ⋆ _) m)
          clear hm0 hc0
          sym => fsteps_nogrp; ftactic =>
            rename_i mBase hmBase hdisjB
              abufPtr abBs _ habL habRo _ hmAbAll _ _ _  _ _ _  _ pk1 hpk1 _ _ _
              mAb pkAb hpkAb _ hmAb hdisjAb
              alenPtr alBs _ halL halRo _ hmAlAll _ _  _ _ _  mAl hmAl hdisjAl
            have hpkAbEq : pkAb = alertPt := by
              have := abuf_bytes_eq alert; subst hpkAb hpk1; exact this
            rw [hpkAbEq] at hmAb
            have hnrB : tlsBothNullReserved ro mBase :=
              hnr0.elim (fun h0 => Or.inl (storeInt_mem_of_mem (storeInt_mem_of_mem
                (storeInt_mem_of_mem (storeInt_mem_of_mem (storeInt_mem_of_mem
                  (storeInt_mem_of_mem (storeInt_mem_of_mem (storeInt_mem_of_mem h0))))))))) Or.inr
            have habNe0 : abufPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnrB habRo hmAbAll
            have hnrAb : tlsBothNullReserved ro mAb := nullReserved_of_sep_eq_l hnrB hmAb
            have halNe0 : alenPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnrAb halRo hmAlAll
            have halRo8 : ((Int.toBytes 8 (0#64).toInt).At alenPtr).inter ro.mem = ∅ :=
              mem_inter_empty_iff.mpr fun k hk =>
                mem_inter_empty_iff.mp halRo k
                  (by simpa [mem_At_iff, halL, Int.toBytes_length] using hk)
            have hmBase' : (Eq (hs1.At hsPtr) ⋆ region (outPtr + 6#64) 24 ⋆
                (HsTrWipePre hs ⋆ Eq (compatCcsRecord.At outPtr) ⋆ cell64 outLenPtr 0#64 ⋆
                  R)) mBase := by
              unfold compatCcsRecord; rw [bytes6_at_cells]; fperm hmBase
            have hmAl' : (Eq (hs1.At hsPtr) ⋆ region (outPtr + 6#64) 24 ⋆ cell64 alenPtr 0#64 ⋆
                Eq (alertPt.At abufPtr) ⋆
                (HsTrWipePre hs ⋆ Eq (compatCcsRecord.At outPtr) ⋆ cell64 outLenPtr 0#64 ⋆
                  R)) mAl := by
              have s1 := sep_eq_m_elim hmBase' hmAb
              have s2 := sep_eq_m_elim s1 hmAl
              have hcell : Eq ((Int.toBytes 8 (0#64).toInt).At alenPtr) = cell64 alenPtr 0#64 := rfl
              rw [hcell] at s2; fperm s2
            refine fail_emit_seal_ok_call hSeal hv (hccsNe trivial) halNe0 habNe0
              (hwaEq.symm ▸ hsat) (hwaEq.symm ▸ ha0) (hwaEq.symm ▸ hinv)
              hdisjAl (hwaEq.symm ▸ (hvt.2 ha0).2) halRo8 rfl hmAl' ?_
            rw [hwaEq]
            cases hsRes :
                tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq) alertPt 21 0 with
            | error e => rw [hsRes] at hseal; exact hseal
            | ok sealedAl =>
              rw [hsRes] at hseal
              have hslLen : sealedAl.length = 24 := by
                have hseqNe : ¬ UInt64.ofBitVec hs.write_aead.seq = UInt64.ofNat (2 ^ 64 - 1) :=
                  fun h => by
                    apply hsat; apply BitVec.eq_of_toNat_eq
                    have := congrArg UInt64.toNat h; simpa using this
                unfold tlsRecordSealBssl at hsRes
                simp only [beq_iff_eq, hseqNe, show alertPt.length = 2 from rfl,
                  tls13MaxInnerPlainLen, ↓reduceIte, show ¬ (2 + 1 + 0 > 16385) by decide] at hsRes
                injection hsRes with heq; rw [← heq]
                dsimp only [tls13RecordSeal]
                rw [List.length_append, tls13RecordAad_length, tls13AeadSeal_length,
                  tls13PackInnerPlaintext_length]
                rfl
              intro m2 hdisj2 hm2
              let hs2 := hs1.set_write_aead (hs.write_aead.set_seq (hs.write_aead.seq + 1#64))
              clear hmBase hmBase' hmAbAll hmAb hmAlAll hmAl hmAl'
              sym => fsteps_nogrp; ftactic =>
                rename_i m3 hm3 hdisj3
                have hAlReg := cell64_to_region_sep (by fperm hm3 : (cell64 alenPtr 24#64 ⋆ _) m3)
                obtain ⟨m4, hm4Reg, hm4⟩ := stackalloc_reclaim hAlReg
                have hAbReg := eq_At_to_region_sep (p := abufPtr) (n := 2) rfl
                  (by fperm hm4 : (Eq (alertPt.At abufPtr) ⋆ _) m4)
                obtain ⟨m5, hm5Reg, hm5⟩ := stackalloc_reclaim hAbReg
                refine ⟨m4, hm4Reg, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  refine ⟨m5, hm5Reg, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    have hdisj5 : m5.inter ro.mem = ∅ :=
                      inter_ro_empty_of_sep_region
                        (inter_ro_empty_of_sep_region hdisj3 hm4Reg) hm5Reg
                    have hvt2 : HsAeadVtablesRo ro m5 hs2 :=
                      ⟨fun h => ⟨hdisj5, (hvt.1 h).2⟩, fun h => ⟨hdisj5, (hvt.2 h).2⟩⟩
                    have hcombOut : (Eq (compatCcsRecord.At outPtr) ⋆
                        Eq (sealedAl.At (outPtr + 6#64))) =
                        Eq ((compatCcsRecord ++ sealedAl).At outPtr) := by
                      rw [Mem.At_append_sep _ _ outPtr (by simp [compatCcsRecord, hslLen])]; rfl
                    have hm5' : (Eq (hs2.At hsPtr) ⋆ HsTrWipePre hs2 ⋆
                        (Eq ((compatCcsRecord ++ sealedAl).At outPtr) ⋆
                          cell64 outLenPtr 30#64 ⋆ R)) m5 := by
                      change (Eq (hs2.At hsPtr) ⋆ HsTrWipePre hs ⋆ _) m5
                      rw [← hcombOut]; fperm hm5
                    exact wpRoInd_call_post hFail
                      (call_fail_closed_tr hv.1 hvt2 hm5' fun m' hm' => by
                        dsimp only [Arg.val] at hm'
                        rw [show hsFailClosed hs2 alert = hsFailClosed hs1 alert from
                            hsFailClosed_set_write_aead_seq hs1 _ alert,
                          show HsTrWipePost hs2 = HsTrWipePost hs from rfl] at hm'
                        exact hseal m' (by fperm hm'))
                      fun () _ h => wp_neg_ret h
      · have hccsF : ¬ (hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8) := hccs
        have hnotCcs : hs.is_server ≠ 0#8 ∨ (hs.is_server = 0#8 ∧ hs.ccs_sent ≠ 0#8) ∨
            (hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake = 0#8) := by
          by_cases h1 : hs.is_server = 0#8
          · by_cases h2 : hs.ccs_sent = 0#8
            · right; right; exact ⟨h1, h2, Classical.not_not.mp fun h3 => hccs ⟨h1, h2, h3⟩⟩
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inl h1
        by_cases hsat : hs.write_aead.seq = 0xffffffffffffffff#64
        · simp only [hsat, hccsF, ↓reduceIte, sep_emp] at hbody
          obtain ⟨hm0, hQ⟩ := hbody
          obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
          clear hm0
          rcases hnotCcs with hsrv | ⟨hsrv0, hcs⟩ | ⟨hsrv0, hcs0, hnohs⟩
          all_goals
            (try have := (bv8_zext32_ne_zero _).mpr hsrv)
            (try have := (bv8_zext32_ne_zero _).mpr hcs)
            sym => fsteps_nogrp; ftactic =>
              rename_i abufPtr abBs _ habL habRo _ hmAbAll _ _ _  _ _ _  _ pk1 hpk1 _ _ _
                mAb pkAb hpkAb _ hmAb hdisjAb
                alenPtr alBs _ halL halRo _ hmAlAll _ _  _ _ _  mAl hmAl hdisjAl
              have hmBase := ‹(cell64 outLenPtr 0#64 ⋆ _) _›
              have hdisjB : (Mem.storeInt m outLenPtr 8 (0#64).toInt).inter ro.mem = ∅ := by
                change (storeMem m i64 outLenPtr 0#64).inter ro.mem = ∅
                exact storeMem_inter_eq_empty_of_disjoint hdisjM (store_cell64 0#64 hc0).1
              have hpkAbEq : pkAb = alertPt := by
                have := abuf_bytes_eq alert; subst hpkAb hpk1; exact this
              rw [hpkAbEq] at hmAb
              have hpopAl : (Eq mAb ⋆ region alenPtr 8) mAl :=
                sep_mono_r
                  (fun _ h => ⟨Int.toBytes 8 (0#64).toInt, Int.toBytes_length 8 _, h.symm⟩) hmAl
              have hpopAb : (Eq _ ⋆ region abufPtr 2) mAb :=
                sep_mono_r (fun _ h => ⟨alertPt, rfl, h.symm⟩) hmAb
              have hmAl' : (Eq (hs.At hsPtr) ⋆ (HsTrWipePre hs ⋆ cell64 outLenPtr 0#64 ⋆ R ⋆
                  Eq (alertPt.At abufPtr) ⋆ Eq ((Int.toBytes 8 (0#64).toInt).At alenPtr))) mAl := by
                have s1 := sep_eq_m_elim hmBase hmAb
                have s2 := sep_eq_m_elim s1 hmAl; fperm s2
              refine fail_emit_seal_sat_call hSeal hsat hmAl' ?_
              sym => fsteps_nogrp; ftactic =>
                refine ⟨mAb, hpopAl, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  refine ⟨_, hpopAb, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    have hvt1 : HsAeadVtablesRo ro _ hs :=
                      ⟨fun h => ⟨hdisjB, (hvt.1 h).2⟩, fun h => ⟨hdisjB, (hvt.2 h).2⟩⟩
                    exact wpRoInd_call_post hFail
                      (call_fail_closed_tr hv.1 hvt1 (by fperm hmBase) fun m' hm' =>
                        hQ m' (by fperm hm'))
                      fun () _ h => wp_neg_ret h
        · simp only [hsat, hccsF, ↓reduceIte, Nat.zero_add, List.nil_append] at hbody
          rcases hbody with ⟨c, keys, hnr0, _, hinv, hm0, hseal⟩
          obtain ⟨v0, hc0⟩ := region_to_cell64 (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
          clear hm0
          rcases hnotCcs with hsrv | ⟨hsrv0, hcs⟩ | ⟨hsrv0, hcs0, hnohs⟩
          all_goals
            (try have := (bv8_zext32_ne_zero _).mpr hsrv)
            (try have := (bv8_zext32_ne_zero _).mpr hcs)
            sym => fsteps_nogrp; ftactic =>
              rename_i abufPtr abBs _ habL habRo _ hmAbAll _ _ _  _ _ _  _ pk1 hpk1 _ _ _
                mAb pkAb hpkAb _ hmAb hdisjAb
                alenPtr alBs _ halL halRo _ hmAlAll _ _  _ _ _  mAl hmAl hdisjAl
              have hmBase := ‹(cell64 outLenPtr 0#64 ⋆ _) _›
              have hpkAbEq : pkAb = alertPt := by
                have := abuf_bytes_eq alert; subst hpkAb hpk1; exact this
              rw [hpkAbEq] at hmAb
              have hnrB : tlsBothNullReserved ro (Mem.storeInt m outLenPtr 8 (0#64).toInt) :=
                hnr0.elim (fun h0 => Or.inl (storeInt_mem_of_mem h0)) Or.inr
              have habNe0 : abufPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnrB habRo hmAbAll
              have hnrAb : tlsBothNullReserved ro mAb := nullReserved_of_sep_eq_l hnrB hmAb
              have halNe0 : alenPtr ≠ 0#64 := stackalloc_ptr_ne_zero (by omega) hnrAb halRo hmAlAll
              have halRo8 : ((Int.toBytes 8 (0#64).toInt).At alenPtr).inter ro.mem = ∅ :=
                mem_inter_empty_iff.mpr fun k hk =>
                  mem_inter_empty_iff.mp halRo k
                    (by simpa [mem_At_iff, halL, Int.toBytes_length] using hk)
              have hmAl' : (Eq (hs.At hsPtr) ⋆ region (outPtr + 0#64) 24 ⋆ cell64 alenPtr 0#64 ⋆
                  Eq (alertPt.At abufPtr) ⋆
                  (HsTrWipePre hs ⋆ cell64 outLenPtr 0#64 ⋆ R)) mAl := by
                have s1 := sep_eq_m_elim hmBase hmAb
                have s2 := sep_eq_m_elim s1 hmAl
                have hcell : Eq ((Int.toBytes 8 (0#64).toInt).At alenPtr) =
                    cell64 alenPtr 0#64 := rfl
                rw [hcell] at s2; rw [BitVec.add_zero]; fperm s2
              refine fail_emit_seal_ok_call hSeal hv (by simpa [BitVec.add_zero] using houtNe)
                halNe0 habNe0 hsat ha0 hinv hdisjAl (hvt.2 ha0).2 halRo8 rfl hmAl' ?_
              cases hsRes :
                  tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq) alertPt 21 0 with
              | error e => rw [hsRes] at hseal; exact hseal
              | ok sealedAl =>
                rw [hsRes] at hseal
                intro m2 hdisj2 hm2
                let hs2 := hs.set_write_aead (hs.write_aead.set_seq (hs.write_aead.seq + 1#64))
                clear hmBase hmAbAll hmAb hmAlAll hmAl hmAl'
                sym => fsteps_nogrp; ftactic =>
                  rename_i m3 hm3 hdisj3
                  have hAlReg := cell64_to_region_sep (by fperm hm3 : (cell64 alenPtr 24#64 ⋆ _) m3)
                  obtain ⟨m4, hm4Reg, hm4⟩ := stackalloc_reclaim hAlReg
                  have hAbReg := eq_At_to_region_sep (p := abufPtr) (n := 2) rfl
                    (by fperm hm4 : (Eq (alertPt.At abufPtr) ⋆ _) m4)
                  obtain ⟨m5, hm5Reg, hm5⟩ := stackalloc_reclaim hAbReg
                  refine ⟨m4, hm4Reg, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    refine ⟨m5, hm5Reg, ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                      have hdisj5 : m5.inter ro.mem = ∅ :=
                        inter_ro_empty_of_sep_region
                          (inter_ro_empty_of_sep_region hdisj3 hm4Reg) hm5Reg
                      have hvt2 : HsAeadVtablesRo ro m5 hs2 :=
                        ⟨fun h => ⟨hdisj5, (hvt.1 h).2⟩, fun h => ⟨hdisj5, (hvt.2 h).2⟩⟩
                      have hm5' : (Eq (hs2.At hsPtr) ⋆ HsTrWipePre hs2 ⋆
                          (Eq (sealedAl.At outPtr) ⋆ cell64 outLenPtr 24#64 ⋆ R)) m5 := by
                        change (Eq (hs2.At hsPtr) ⋆ HsTrWipePre hs ⋆ _) m5
                        have hadd0 : outPtr + (0 : BitVec 64) = outPtr := BitVec.add_zero outPtr
                        rw [hadd0] at hm5
                        fperm hm5
                      exact wpRoInd_call_post hFail
                        (call_fail_closed_tr hv.1 hvt2 hm5' fun m' hm' => by
                          dsimp only [Arg.val] at hm'
                          rw [show hsFailClosed hs2 alert = hsFailClosed hs alert from
                              hsFailClosed_set_write_aead_seq hs _ alert,
                            show HsTrWipePost hs2 = HsTrWipePost hs from rfl] at hm'
                          exact hseal m' (by fperm hm'))
                        fun () _ h => wp_neg_ret h

#assert_std3 bssl_tls13_fail_emit_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
