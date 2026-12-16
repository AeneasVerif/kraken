/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.WireHelpers
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.RecvHelpers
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
# FrameCalc V2.9 Proof for `bssl_tls13_client_feed_bytes`

Proves `public theorem bssl_tls13_client_feed_bytes_wp` against the canonical byte-exact
inductive streaming spec `Spec.Ssl.HandshakeClient.bsslTls13ClientFeedBytesSpec ro`:
1. Guard rejection (`-80`): null `hs` / `out_rec_len`, dead state, null `read_buf`, cap `< 5`.
2. Input buffer overflow (`-22`): `data_len > read_buf_cap - read_buf_len` → exact
   `bsslTls13FailEmitSpec ro`.
3. Streaming append (`bssl_memcpy_u8`, supporting RAM or `.rodata` `data`).
4. Inductive record-by-record loop (`clientFeedLoopSpec ro`):
   - `rbody > 16704`: exact `RECORD_OVERFLOW` (`-22`) alert emitted at `out_rec + total_out` (with
     `64`-byte headroom guard), preserving prior records and updating `*out_rec_len`.
   - `5 + rbody > read_buf_len`: clean pause (`*out_rec_len = total_out`, `return 1`).
   - Complete record: `512`-byte headroom guard, `bsslTls13ClientRecvRecordSpec ro`, exact
     in-place compaction of remaining bytes into `hs->read_buf[0..rem)`, `total_out` update,
     `rc < 0` early return, or next iteration.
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

local macro "ro_nogrp" : grind =>
  `(grind| repeat ((ftactic => fail_if_success (with_reducible apply is_wpRoInd_group)); fstep))

local macro "ro_nostack" : grind =>
  `(grind| repeat (
    (ftactic => fail_if_success (with_reducible apply is_wpRoInd_group));
    (ftactic => fail_if_success (with_reducible apply is_wpRoInd_stackalloc)); fstep))

/-! ## 1. Pure Helpers (`list_drop_set_of_lt`, Compaction `pk`, & `sep` Uniqueness) -/

private theorem is_wpRoInd_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {c : Arg Val .bool} {e1 e2 : Expr Val Cont rs} {m : Mem 64}
    (h : wpRoInd ro Γ Ψ Q X (.jnz c e1 e2) m) : wpRoInd ro Γ Ψ Q X (.jnz c e1 e2) m := h

local macro "ro_nojnz" : grind =>
  `(grind| repeat (
    (ftactic => fail_if_success (with_reducible apply is_wpRoInd_group));
    (ftactic => fail_if_success (with_reducible apply is_wpRoInd_jnz)); fstep))

private theorem feed_eq_sep2 {a b m1 m2 : Mem 64}
    (h1 : (Eq a ⋆ Eq b) m1) (h2 : (Eq a ⋆ Eq b) m2) : m1 = m2 := by
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp h1
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2]

private theorem feed_list_drop_set_of_lt {bs : List UInt8} {i rem : Nat} {b : UInt8} (h : i < rem) :
    (bs.set i b).drop rem = bs.drop rem := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2; simp only [List.getElem_drop, List.getElem_set]
  rw [ite_eq_right (by omega)]

private theorem feed_bytes_compact_pk_eq {bCur : List UInt8} {vBody : BitVec 16} {i : Nat}
    {rlen : BitVec 64} (hRlenDef : rlen = 5#64 + vBody.setWidth 64)
    (hPosI : rlen + BitVec.ofNat 64 i = BitVec.ofNat 64 (rlen.toNat + i))
    (hiLt : i < bCur.length) (hPosLt : rlen.toNat + i < bCur.length)
    (hMax : rlen.toNat + i < 2 ^ 64) :
    bCur.take i ++ Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes
        ((bCur.drop (5#64 + BitVec.setWidth 64 vBody + BitVec.ofNat 64 i).toNat).take 1))).toInt ++
      bCur.drop (i + 1) = bCur.set i (bCur.getD (rlen.toNat + i) 0) := by
  have hSl : (bCur.drop (rlen.toNat + i)).take 1 = [bCur.getD (rlen.toNat + i) 0] := by
    rw [List.drop_eq_getElem_cons hPosLt, List.take_succ_cons, List.take_zero]
    simp [List.getD, List.getElem?_eq_getElem hPosLt]
  have hIdxEq : (5#64 + BitVec.setWidth 64 vBody + BitVec.ofNat 64 i).toNat = rlen.toNat + i := by
    rw [← hRlenDef, hPosI, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMax]
  rw [hIdxEq, hSl, FC.toBytes_ofInt_ofBytes 8 1 rfl (by simp),
    List.set_eq_take_append_cons_drop, ite_eq_left hiLt]
  simp [List.append_assoc]

/-! ## 2. Guard Rejections (`-80`), Input Overflow (`-22`), & `bssl_memcpy_u8` Append -/

private theorem feed_bytes_invalid_null_hs {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {dataPtr dataLen outPtr outLenPtr outCap : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hSpec : if outLenPtr = 0#64 then Q (-80#32, ()) m
      else ∃ R : Mem 64 → Prop, (region outLenPtr 8 ⋆ R) m ∧
        ∀ m', (cell64 outLenPtr 0#64 ⋆ R) m' → Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_feed_bytes_body
      (0#64, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q X := by
  unfold Func.wpRoInd bssl_tls13_client_feed_bytes_body
  by_cases hOut0 : outLenPtr = 0#64
  · rw [ite_eq_left hOut0] at hSpec; subst hOut0
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := []) (fun () m_ => m_ = m)
      (fun _ _ => by sym => fsteps; tactic => rfl) ?_
    rintro ⟨⟩ m' rfl; sym => fsteps
  · rw [ite_eq_right hOut0] at hSpec
    rcases hSpec with ⟨R, hm, hPost⟩
    obtain ⟨bsO, hOL, hmO⟩ := region_sep_elim hm
    clear hm
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := []) (fun () m_ => (cell64 outLenPtr 0#64 ⋆ R) m_)
      (fun _ _ => by sym => fsteps; tactic => framecalc) ?_
    rintro ⟨⟩ m' hm'; sym => fsteps; tactic => exact hm'

private theorem feed_bytes_invalid_hs {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {hsPtr dataPtr dataLen outPtr outLenPtr outCap : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {hs : SSL_HANDSHAKE} {R0 : Mem 64 → Prop}
    (hHsNN : hsPtr ≠ 0#64)
    (hSpec : if outLenPtr = 0#64 then (Eq (hs.At hsPtr) ⋆ R0) m ∧ Q (-80#32, ()) m
      else (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m ∧
        (hs.dead ≠ 0#8 ∨ hs.state = 255#32 ∨ hs.read_buf = 0#64 ∨ hs.read_buf_cap.toNat < 5) ∧
        ∀ m', (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' → Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_feed_bytes_body
      (hsPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q X := by
  unfold Func.wpRoInd bssl_tls13_client_feed_bytes_body
  by_cases hOut0 : outLenPtr = 0#64
  · rw [ite_eq_left hOut0] at hSpec; subst hOut0
    rcases hSpec with ⟨hm, hPost⟩
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := []) (fun () m_ => m_ = m)
      (fun _ _ => by sym => fsteps; tactic => rfl) ?_
    rintro ⟨⟩ m' rfl
    by_cases h1 : hs.dead ≠ 0#8
    · have := (bv8_zext32_ne_zero _).mpr h1; sym => fsteps
    · have hDead0 : hs.dead = 0#8 := Classical.not_not.mp h1
      by_cases h2 : hs.state = 255#32
      · sym => fsteps
      · by_cases h3 : hs.read_buf = 0#64
        · sym => fsteps
        · by_cases h4 : hs.read_buf_cap < 5#64
          · sym => fsteps
          · sym => fsteps
  · rw [ite_eq_right hOut0] at hSpec
    rcases hSpec with ⟨hm, hBad, hPost⟩
    obtain ⟨bsO, hOL, hmO⟩ := region_sep_elim (by fperm hm : (region outLenPtr 8 ⋆ _) m)
    clear hm
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [])
      (fun () m_ => (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m_)
      (fun _ _ => by sym => fsteps; tactic => framecalc) ?_
    rintro ⟨⟩ m1 hm1
    by_cases h1 : hs.dead ≠ 0#8
    · have := (bv8_zext32_ne_zero _).mpr h1; sym => fsteps; tactic => exact hm1
    · have hDead0 : hs.dead = 0#8 := Classical.not_not.mp h1
      by_cases h2 : hs.state = 255#32
      · sym => fsteps; tactic => exact hm1
      · by_cases h3 : hs.read_buf = 0#64
        · sym => fsteps; tactic => exact hm1
        · have hCapLt : hs.read_buf_cap < 5#64 := by
            rw [BitVec.lt_def, BitVec.toNat_ofNat]
            rcases hBad with h | h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact absurd h h3
            · exact h
          sym => fsteps; tactic => exact hm1

private theorem feed_bytes_memcpy_append {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    {hsPtr dataPtr dataLen outLenPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {rbBs dataBs : List UInt8} {R : Mem 64 → Prop} {m1 : Mem 64}
    {a_dst a_src a_len : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (hAdst : Arg.val a_dst = hs.read_buf + hs.read_buf_len)
    (hAsrc : Arg.val a_src = dataPtr) (hAlen : Arg.val a_len = dataLen)
    (hRbL : rbBs.length = hs.read_buf_cap.toNat)
    (hRbLenLe : hs.read_buf_len.toNat ≤ hs.read_buf_cap.toNat)
    (hNotOvf : dataLen.toNat ≤ hs.read_buf_cap.toNat - hs.read_buf_len.toNat)
    (hDataL : dataBs.length = dataLen.toNat)
    (hDataRd : BytesReadableDisj ro R m1 dataPtr dataBs)
    (hm1 : (Eq (hs.At hsPtr) ⋆ Eq (rbBs.At hs.read_buf) ⋆ cell64 outLenPtr 0#64 ⋆ R) m1)
    (hk : ∀ mM : Mem 64,
      (Eq (hs.At hsPtr) ⋆
        Eq ((rbBs.take hs.read_buf_len.toNat ++ dataBs ++
          rbBs.drop (hs.read_buf_len.toNat + dataLen.toNat)).At hs.read_buf) ⋆
        cell64 outLenPtr 0#64 ⋆ R) mM →
      wpRoInd ro Γ Ψ Q X (k ()) mM) :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
        (a_dst, a_src, a_len, PUnit.unit) k) m1 := by
  have hCapLt : hs.read_buf_cap.toNat < 2 ^ 64 := hs.read_buf_cap.isLt
  have hmFoc := sep_slice_focus hs.read_buf rbBs hs.read_buf_cap.toNat
    hs.read_buf_len.toNat dataLen.toNat (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m1
    hRbL (by omega) hCapLt (by fperm hm1)
  have hReadP : BytesReadableDisj ro
      (Eq ((rbBs.drop (hs.read_buf_len.toNat + dataLen.toNat)).At
        (hs.read_buf + BitVec.ofNat 64 hs.read_buf_len.toNat +
          BitVec.ofNat 64 dataLen.toNat)) ⋆
        (Eq ((rbBs.take hs.read_buf_len.toNat).At hs.read_buf) ⋆
          (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R))) m1 dataPtr dataBs := by
    rcases hDataRd with hram | ⟨hD1, hro⟩
    · left; intro mr hmr
      obtain ⟨mL, mR', huR, hdR, _, hR'⟩ := sep_iff.mp (by fperm hmr : (_ ⋆ R) mr)
      obtain ⟨R', hR''⟩ := hram mR' hR'
      exact ⟨_, by fperm (sep_iff.mpr ⟨mL, mR', huR, hdR, rfl, hR''⟩)⟩
    · exact Or.inr ⟨hD1, hro⟩
  have hBvLen : BitVec.ofNat 64 hs.read_buf_len.toNat = hs.read_buf_len :=
    BitVec.eq_of_toNat_eq (by simp)
  refine FC.Head.head_wpRoInd_call (vs := (hs.read_buf + hs.read_buf_len, dataPtr, dataLen, ()))
    (by simp [vals, hAdst, hAsrc, hAlen])
    (hMemcpy _ m1 _ X (Or.inr (Or.inr ⟨dataBs, _, hDataL, ?_,
      bytesReadableDisj_to_memcpy ro _ m1 dataPtr dataBs hReadP, fun mM hmM => ?_⟩)))
  · exact sep_mono (P := Eq (((rbBs.drop hs.read_buf_len.toNat).take dataLen.toNat).At _))
      (P' := region (hs.read_buf + hs.read_buf_len) dataLen.toNat)
      (fun _ hx => ⟨(rbBs.drop hs.read_buf_len.toNat).take dataLen.toNat,
        by rw [List.length_take_of_le (by simp [hRbL]; omega)],
        by rw [hBvLen] at hx; exact hx.symm⟩) hmFoc
  · have hmM' : (Eq (dataBs.At (hs.read_buf + BitVec.ofNat 64 hs.read_buf_len.toNat)) ⋆
        (Eq ((rbBs.drop (hs.read_buf_len.toNat + dataLen.toNat)).At
          (hs.read_buf + BitVec.ofNat 64 hs.read_buf_len.toNat +
            BitVec.ofNat 64 dataLen.toNat)) ⋆
          (Eq ((rbBs.take hs.read_buf_len.toNat).At hs.read_buf) ⋆
            (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R)))) mM := by
      dsimp only at hmM; rw [← hBvLen] at hmM
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : hs.read_buf_len.toNat < 2 ^ 64)] at hmM
      fperm hmM
    have hUn := slice_unfocus hs.read_buf rbBs dataBs hs.read_buf_cap.toNat
      hs.read_buf_len.toNat dataLen.toNat (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) mM
      hRbL hDataL (by omega) hCapLt hmM'
    exact hk mM (by fperm hUn)

/-! ## 3. Main Exported Theorem `bssl_tls13_client_feed_bytes_wp` -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Canonical byte-exact streaming WP proof for `bssl_tls13_client_feed_bytes`
against `bsslTls13ClientFeedBytesSpec ro` (Audit `#127`). -/
public theorem bssl_tls13_client_feed_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hRead16 : Γ.Has "cw_read_u16" (cwReadU16Spec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hRecvRec : Γ.Has "bssl_tls13_client_recv_record" (bsslTls13ClientRecvRecordSpec ro)) :
    ∀ a m Q X, bsslTls13ClientFeedBytesSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_client_feed_bytes_body a m Q X := by
  rintro ⟨hsPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hSpec
  unfold bsslTls13ClientFeedBytesSpec at hSpec; dsimp only at hSpec
  by_cases hHs0 : hsPtr = 0#64
  · rw [ite_eq_left hHs0] at hSpec; subst hHs0
    exact feed_bytes_invalid_null_hs hSpec
  · rw [ite_eq_right hHs0] at hSpec
    by_cases hOut0 : outLenPtr = 0#64
    · rw [ite_eq_left hOut0] at hSpec; rcases hSpec with ⟨hs, R0, hm, hq⟩
      exact feed_bytes_invalid_hs hHs0 (by rw [ite_eq_left hOut0]; exact ⟨hm, hq⟩)
    · rw [ite_eq_right hOut0] at hSpec
      rcases hSpec with ⟨hs, R0, hm0, hAfterZero⟩
      by_cases hBad : hs.dead ≠ 0#8 ∨ hs.state = 255#32 ∨ hs.read_buf = 0#64 ∨
          hs.read_buf_cap.toNat < 5
      · exact feed_bytes_invalid_hs hHs0 (by
          rw [ite_eq_right hOut0]
          refine ⟨hm0, hBad, fun m1 hm1 => ?_⟩
          have h := hAfterZero m1 hm1; rwa [ite_eq_left hBad] at h)
      · simp only [not_or, Classical.not_not, Nat.not_lt] at hBad
        rcases hBad with ⟨hDead0, hStNe255, hRbNN, hCapGe5⟩
        have hNotLt5 : ¬ (hs.read_buf_cap < 5#64) := by
          rw [BitVec.lt_def, BitVec.toNat_ofNat]; omega
        unfold Func.wpRoInd bssl_tls13_client_feed_bytes_body
        obtain ⟨bsO, hOL, hmO⟩ := region_sep_elim (by fperm hm0 : (region outLenPtr 8 ⋆ _) m)
        clear hm0
        sym => ro_nogrp; ftactic =>
        refine wpRoInd_join (ts := [])
          (fun () m1 => (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1)
          (fun _ _ => by sym => fsteps; tactic => framecalc) ?_
        rintro ⟨⟩ m1 hm1
        have hS1 := hAfterZero m1 hm1
        rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                             · exact h hDead0
                             · exact hStNe255 h
                             · exact hRbNN h
                             · omega)] at hS1
        rcases hS1 with ⟨hRbLenLe, hS1⟩
        sym => ro_nogrp; ftactic =>
        refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
        intro _ _
        by_cases hOvf : hs.read_buf_cap.toNat - hs.read_buf_len.toNat < dataLen.toNat
        · rw [ite_eq_left hOvf] at hS1
          have hOvfBv : hs.read_buf_cap - hs.read_buf_len < dataLen := by
            rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hRbLenLe)]
            exact hOvf
          sym => ro_nogrp; ftactic =>
          refine wpRoInd_join (ts := [i32])
            (fun (vAp, ()) m_ =>
              vAp = (if hs.write_aead.ctx.aead = 0#64 then 1#32 else 0#32) ∧ m_ = m1)
            (fun _ _ => by
              by_cases hwa : hs.write_aead.ctx.aead = 0#64 <;>
                (sym => fsteps; tactic => exact ⟨by simp [hwa], rfl⟩)) ?_
          rintro ⟨vAp, ⟨⟩⟩ m1' ⟨hvAp, hm1Eq⟩; subst m1'; subst hvAp
          have hApEq : (if hs.write_aead.ctx.aead = 0#64 then 1#32 else 0#32).setWidth 8 =
              if hs.write_aead.ctx.aead = 0#64 then 1#8 else 0#8 := by
            by_cases hwa : hs.write_aead.ctx.aead = 0#64 <;> simp [hwa]
          sym => ro_nogrp; ftactic =>
          refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
            (vs := (hsPtr, 22#32, outPtr, outLenPtr,
              if hs.write_aead.ctx.aead = 0#64 then 1#8 else 0#8, ()))
            (by simp [vals, Arg.val, hApEq]) (hFailEmit _ m1 _ _ ?_)
          exact hS1 _ fun r m' hq => by sym => fsteps
        · rw [ite_eq_right hOvf] at hS1
          have hNotOvfBv : ¬ (hs.read_buf_cap - hs.read_buf_len < dataLen) := by
            rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hRbLenLe)]
            exact hOvf
          rcases hS1 with ⟨rbBs, dataBs, R, hRbL, hDataL, hm1R, hDataRd, fuel, hLoop⟩
          let rbBs0 :=
            if dataLen ≠ 0#64 ∧ dataPtr ≠ 0#64 then
              rbBs.take hs.read_buf_len.toNat ++ dataBs ++
                rbBs.drop (hs.read_buf_len.toNat + dataLen.toNat)
            else rbBs
          let hs0 :=
            if dataLen ≠ 0#64 ∧ dataPtr ≠ 0#64 then hs.set_read_buf_len (hs.read_buf_len + dataLen)
            else hs
          clear hm1
          sym => ro_nogrp; ftactic =>
          refine wpRoInd_join (ts := [])
            (fun () mA => (Eq (hs0.At hsPtr) ⋆ Eq (rbBs0.At hs.read_buf) ⋆
              cell64 outLenPtr 0#64 ⋆ R) mA)
            (fun _ _ => by
              by_cases hDoApp : dataLen ≠ 0#64 ∧ dataPtr ≠ 0#64
              · rcases hDoApp with ⟨hDLNz, hDPNN⟩
                have hDLPos : 0#64 < dataLen := by
                  rw [BitVec.lt_def, BitVec.toNat_ofNat]
                  have : dataLen.toNat ≠ 0 := fun h => hDLNz (BitVec.eq_of_toNat_eq h); omega
                sym => ro_nogrp; ftactic =>
                refine feed_bytes_memcpy_append hMemcpy rfl rfl rfl hRbL hRbLenLe
                  (Nat.le_of_not_lt hOvf) (hDataL hDPNN) (hDataRd hDLNz hDPNN) hm1R fun mM hmM => ?_
                sym => fsteps; tactic =>
                  simp only [hs0, rbBs0, hDLNz, hDPNN, not_false_eq_true, and_self, ↓reduceIte]
                  framecalc
              · by_cases hDL0 : dataLen = 0#64
                · subst hDL0; sym => fsteps; tactic =>
                    simp only [hs0, rbBs0, not_true_eq_false, false_and, ↓reduceIte]; exact hm1R
                · have hDP0 : dataPtr = 0#64 :=
                    Classical.not_not.mp fun h => hDoApp ⟨hDL0, h⟩
                  subst hDP0
                  have hDLPos : 0#64 < dataLen := by
                    rw [BitVec.lt_def, BitVec.toNat_ofNat]
                    have : dataLen.toNat ≠ 0 := fun h => hDL0 (BitVec.eq_of_toNat_eq h); omega
                  sym => fsteps; tactic =>
                    simp only [hs0, rbBs0, not_true_eq_false, and_false, ↓reduceIte]; exact hm1R) ?_
          rintro ⟨⟩ mA hmA
          have hLoop0 := hLoop mA hmA
          clear hm1R hmA hAfterZero hLoop
          sym => ro_nogrp; ftactic =>
          refine wpRoInd_join (ts := [i64])
            (fun (vTot, ()) mEx =>
              ∃ (hsE : SSL_HANDSHAKE) (RE : Mem 64 → Prop),
                (Eq (hsE.At hsPtr) ⋆ region outLenPtr 8 ⋆ RE) mEx ∧
                ∀ m', (Eq (hsE.At hsPtr) ⋆ cell64 outLenPtr vTot ⋆ RE) m' → Q (1#32, ()) m') ?_
            (fun ⟨vTot, ⟨⟩⟩ mEx ⟨hsE, RE, hmEx, hQEx⟩ => by
              obtain ⟨bsOE, hOEL, hmExO⟩ := region_sep_elim
                (by fperm hmEx : (region outLenPtr 8 ⋆ _) mEx)
              clear hmEx; sym => fsteps; tactic => framecalc)
          intro Jex hJex
          refine wpRoInd_loop_inv_idx (ts := [i64])
            (fun k (vTot, ()) ml =>
              clientFeedLoopSpec ro k hsPtr outPtr outLenPtr outCap vTot ml Q X)
            (fun J hJ => by sym => fsteps; tactic => exact hJ fuel (0#64, ()) mA hLoop0) ?_
          rintro J k ⟨totalOut, ⟨⟩⟩ ml hInv ih
          cases k with
          | zero =>
            rcases hInv with ⟨hsC, Rl, hmL, hStop, hQ1⟩
            rcases hStop with hLt5 | hSt14
            · have hLt5Bv : hsC.read_buf_len < 5#64 := by
                rw [BitVec.lt_def, BitVec.toNat_ofNat]; exact hLt5
              sym => fsteps; tactic => exact ⟨hsC, Rl, hmL, hQ1⟩
            · by_cases hLt5 : hsC.read_buf_len.toNat < 5
              · have hLt5Bv : hsC.read_buf_len < 5#64 := by
                  rw [BitVec.lt_def, BitVec.toNat_ofNat]; exact hLt5
                sym => fsteps; tactic => exact ⟨hsC, Rl, hmL, hQ1⟩
              · have hGe5Bv : ¬ (hsC.read_buf_len < 5#64) := by
                  rw [BitVec.lt_def, BitVec.toNat_ofNat]; omega
                sym => fsteps; tactic => exact ⟨hsC, Rl, hmL, hQ1⟩
          | succ fuel' =>
            rcases hInv with ⟨hsC, rbBsC, Rl, hRbCNN, hCapCGe5, hRbCL, hRbCLenLe,
              hOutCapRoom, hTotLe, hmL, hStep⟩
            by_cases hStop : hsC.read_buf_len.toNat < 5 ∨ hsC.state = 14#32
            · rw [ite_eq_left hStop] at hStep
              have hEx : ∃ (hsE : SSL_HANDSHAKE) (RE : Mem 64 → Prop),
                  (Eq (hsE.At hsPtr) ⋆ region outLenPtr 8 ⋆ RE) ml ∧
                  ∀ m', (Eq (hsE.At hsPtr) ⋆ cell64 outLenPtr totalOut ⋆ RE) m' → Q (1#32, ()) m' :=
                ⟨hsC, Eq (rbBsC.At hsC.read_buf) ⋆ Rl, by fperm hmL,
                  fun m' hm' => hStep m' (by fperm hm')⟩
              rcases hStop with hLt5 | hSt14
              · have hLt5Bv : hsC.read_buf_len < 5#64 := by
                  rw [BitVec.lt_def, BitVec.toNat_ofNat]; exact hLt5
                sym => fsteps; tactic => exact hEx
              · by_cases hLt5 : hsC.read_buf_len.toNat < 5
                · have hLt5Bv : hsC.read_buf_len < 5#64 := by
                    rw [BitVec.lt_def, BitVec.toNat_ofNat]; exact hLt5
                  sym => fsteps; tactic => exact hEx
                · have hGe5Bv : ¬ (hsC.read_buf_len < 5#64) := by
                    rw [BitVec.lt_def, BitVec.toNat_ofNat]; omega
                  sym => fsteps; tactic => exact hEx
            · rw [ite_eq_right hStop] at hStep
              simp only [not_or, Nat.not_lt] at hStop
              rcases hStop with ⟨hLenCGe5, hStCNe14⟩
              have hGe5Bv : ¬ (hsC.read_buf_len < 5#64) := by
                rw [BitVec.lt_def, BitVec.toNat_ofNat]; omega
              have hRbRd : BytesReadable ro ml hsC.read_buf rbBsC :=
                Or.inl ⟨Eq (hsC.At hsPtr) ⋆ region outLenPtr 8 ⋆ Rl, by fperm hmL⟩
              sym => ro_nogrp; ftactic =>
              refine wpRoInd_cw_read_u16_rec3 hRead16 hRbRd (by omega)
                (by rw [hRbCL]; exact hsC.read_buf_cap.isLt) (by simp [Arg.val])
                fun vBody hBodyNat => ?_
              let rbody := (decodeU16BE ((rbBsC.drop 3).take 2)).getD 0
              have hBodyV : vBody.toNat = rbody := hBodyNat
              have hBodyLt : rbody < 65536 := hBodyV ▸ vBody.isLt
              obtain ⟨mHsL, mRestL, huL, hdL, hHsL, hRestL⟩ := sep_iff.mp (by fperm hmL :
                (Eq (hsC.At hsPtr) ⋆ (Eq (rbBsC.At hsC.read_buf) ⋆ region outLenPtr 8 ⋆ Rl)) ml)
              have hmLPin : (Eq (hsC.At hsPtr) ⋆ Eq mRestL) ml :=
                sep_iff.mpr ⟨mHsL, mRestL, huL, hdL, hHsL, rfl⟩
              sym => ro_nostack; ftactic =>
              refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, ⟨2, rfl⟩, by decide⟩
                fun pStep bsStep _ hBsStepL hRoStep mS hAllStep doneS hDoneS => ?_
              have hmS : (Eq (hsC.At hsPtr) ⋆ Eq mRestL ⋆ bytes pStep bsStep) mS := by
                obtain ⟨_, mSub, hu, hd, rfl, hSub⟩ := sep_iff.mp hAllStep
                fperm (sep_iff.mpr ⟨ml, mSub, hu, hd, hmLPin, hSub⟩)
              clear hmL; sym => ro_nojnz; ftactic =>
              rename_i mS0 _ hmS0
              have hmS0ml : (Eq ml ⋆ cell64 pStep 0#64) mS0 := by
                obtain ⟨mL1, mP, hu1, hd1, hmL1, hP⟩ := sep_iff.mp
                  (by fperm [cell64, cell, bytes] hmS0 :
                    ((Eq (hsC.At hsPtr) ⋆ Eq mRestL) ⋆ cell64 pStep 0#64) mS0)
                have hEqL := feed_eq_sep2 hmL1 hmLPin; subst hEqL
                exact sep_iff.mpr ⟨mL1, mP, hu1, hd1, rfl, hP⟩
              have ⟨hDisjS, hNRS⟩ := recv_stackalloc_cell64_disj_nr hBsStepL hRoStep hAllStep hmS0ml
              by_cases hBig : bsslMaxEncryptedLen < rbody
              · rw [ite_eq_left hBig] at hStep
                have hBigBv : 16704#64 < vBody.setWidth 64 := by
                  rw [BitVec.lt_def, bv_zext_toNat (by decide : 16 ≤ 64), BitVec.toNat_ofNat,
                    hBodyV]; exact hBig
                sym => ro_nogrp; ftactic =>
                refine wpRoInd_join (ts := [i32])
                  (fun (vAp, ()) m_ =>
                    vAp = (if hsC.write_aead.ctx.aead = 0#64 then 1#32 else 0#32) ∧ m_ = mS0)
                  (fun _ _ => by
                    by_cases hwa : hsC.write_aead.ctx.aead = 0#64 <;>
                      (sym => fsteps; tactic => exact ⟨by simp [hwa], rfl⟩)) ?_
                rintro ⟨vAp, ⟨⟩⟩ mS' ⟨hvAp, hmSEq⟩; subst mS'; subst hvAp
                let adst : BitVec 64 :=
                  if outPtr ≠ 0#64 ∧ totalOut.toNat + 64 ≤ outCap.toNat then outPtr + totalOut
                  else 0#64
                sym => ro_nogrp; ftactic =>
                refine wpRoInd_join (ts := [i64])
                  (fun (vAdst, ()) m_ => vAdst = adst ∧ m_ = mS0)
                  (fun _ _ => by
                    by_cases hOutZ : outPtr = 0#64
                    · sym => fsteps; tactic => exact ⟨by simp [adst, hOutZ], rfl⟩
                    · by_cases hRoom : totalOut.toNat + 64 ≤ outCap.toNat
                      · have hLeBv : ¬ (outCap < totalOut + 64#64) := by
                          rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega)]; omega
                        sym => fsteps; tactic => exact ⟨by simp [adst, hOutZ, hRoom], rfl⟩
                      · have hGtBv : outCap < totalOut + 64#64 := by
                          rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega)]; omega
                        sym => fsteps; tactic => exact ⟨by simp [adst, hOutZ, hRoom], rfl⟩) ?_
                rintro ⟨vAdst, ⟨⟩⟩ mS' ⟨hvAdst, hmSEq⟩; subst mS'; subst hvAdst
                have hApEq : (if hsC.write_aead.ctx.aead = 0#64 then 1#32 else 0#32).setWidth 8 =
                    if hsC.write_aead.ctx.aead = 0#64 then 1#8 else 0#8 := by
                  by_cases hwa : hsC.write_aead.ctx.aead = 0#64 <;> simp [hwa]
                sym => ro_nogrp; ftactic =>
                refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
                  (vs := (hsPtr, 22#32, adst, pStep,
                    if hsC.write_aead.ctx.aead = 0#64 then 1#8 else 0#8, ()))
                  (by simp [vals, Arg.val, hApEq]) (hFailEmit _ mS0 _ _ ?_)
                refine hStep pStep mS0 _ hmS0ml hDisjS hNRS _ ?_
                rintro ⟨arc, ⟨⟩⟩ m1 ⟨stepLen, m1', hm1', R1, hmR1, hQ2⟩
                let totalOut' :=
                  if totalOut + stepLen ≤ outCap then totalOut + stepLen else totalOut
                have hm1Exp : (region outLenPtr 8 ⋆ R1 ⋆ cell64 pStep stepLen) m1 := by
                  obtain ⟨_, mP, hu, hd, rfl, hP⟩ := sep_iff.mp hm1'
                  fperm (sep_iff.mpr ⟨m1', mP, hu, hd, hmR1, hP⟩)
                clear hm1' hmR1 hmS hmS0 hmS0ml hAllStep
                sym => ro_nogrp; ftactic =>
                refine wpRoInd_join (ts := [i64])
                  (fun (vT', ()) m_ => vT' = totalOut' ∧ m_ = m1)
                  (fun _ _ => by
                    by_cases hLe : totalOut + stepLen ≤ outCap
                    · have : ¬ (outCap < totalOut + stepLen) := by
                        rw [BitVec.lt_def]; rw [BitVec.le_def] at hLe; omega
                      sym => fsteps; tactic => exact ⟨by simp [totalOut', hLe], rfl⟩
                    · have : outCap < totalOut + stepLen := by
                        rw [BitVec.lt_def]; rw [BitVec.le_def] at hLe; omega
                      sym => fsteps; tactic => exact ⟨by simp [totalOut', hLe], rfl⟩) ?_
                rintro ⟨vT', ⟨⟩⟩ m1' ⟨hvT', hm1Eq⟩; subst m1'; subst hvT'
                obtain ⟨bsO1, hO1L, hm1O⟩ := region_sep_elim
                  (by fperm hm1Exp : (region outLenPtr 8 ⋆ _) m1)
                clear hm1Exp; sym => fsteps; tactic =>
                  rename_i m2All hm2All
                  obtain ⟨m2, hRStep, hm2⟩ := stackalloc_exit_cell64 (p := pStep) (v := stepLen)
                    (by fperm [cell64, cell, bytes] hm2All)
                  refine ⟨m2, hRStep, ?_⟩
                  sym => fsteps; tactic => fperm [cell64, cell, bytes] hm2
              · rw [ite_eq_right hBig] at hStep
                dsimp only [bsslMaxEncryptedLen] at hBig
                have hNotBigBv : ¬ (16704#64 < vBody.setWidth 64) := by
                  rw [BitVec.lt_def, bv_zext_toNat (by decide : 16 ≤ 64), BitVec.toNat_ofNat,
                    hBodyV]; omega
                let rlen : BitVec 64 := 5#64 + vBody.setWidth 64
                have hRlenNat : rlen.toNat = 5 + rbody := by
                  dsimp only [rlen]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                    bv_zext_toNat (by decide : 16 ≤ 64), hBodyV,
                    Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
                have hRlenEq : 5#64 + vBody.setWidth 64 = BitVec.ofNat 64 (5 + rbody) :=
                  BitVec.eq_of_toNat_eq (by rw [← hRlenNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega)])
                by_cases hShort : hsC.read_buf_len.toNat < 5 + rbody
                · rw [ite_eq_left hShort] at hStep
                  have hShortBv : hsC.read_buf_len < rlen := by
                    rw [BitVec.lt_def, hRlenNat]; exact hShort
                  sym => fsteps; tactic =>
                    obtain ⟨m2, hRStep, hm2⟩ := stackalloc_exit_cell64 (p := pStep) (v := 0#64)
                      (by fperm [cell64, cell, bytes] hmS0ml)
                    subst hm2
                    refine ⟨ml, hRStep, ?_⟩
                    have hm2Full : (Eq (hsC.At hsPtr) ⋆ Eq (rbBsC.At hsC.read_buf) ⋆
                        region outLenPtr 8 ⋆ Rl) ml := by
                      obtain ⟨mH, _, huH, hdH, hH, rfl⟩ := sep_iff.mp hmLPin
                      fperm (sep_iff.mpr ⟨mH, mRestL, huH, hdH, hH, hRestL⟩)
                    sym => fsteps; tactic =>
                      exact ⟨hsC, Eq (rbBsC.At hsC.read_buf) ⋆ Rl, by fperm hm2Full,
                        fun m' hm' => hStep m' (by fperm hm')⟩
                · rw [ite_eq_right hShort] at hStep
                  have hNotShortBv : ¬ (hsC.read_buf_len < rlen) := by
                    rw [BitVec.lt_def, hRlenNat]; omega
                  let dst : BitVec 64 :=
                    if outPtr ≠ 0#64 ∧ totalOut.toNat + 512 ≤ outCap.toNat then outPtr + totalOut
                    else 0#64
                  sym => ro_nogrp; ftactic =>
                  refine wpRoInd_join (ts := [i64])
                    (fun (vDst, ()) m_ => vDst = dst ∧ m_ = mS0)
                    (fun _ _ => by
                      by_cases hOutZ : outPtr = 0#64
                      · sym => fsteps; tactic => exact ⟨by simp [dst, hOutZ], rfl⟩
                      · by_cases hRoom : totalOut.toNat + 512 ≤ outCap.toNat
                        · have hLeBv : ¬ (outCap < totalOut + 512#64) := by
                            rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by decide : 512 < 2 ^ 64),
                              Nat.mod_eq_of_lt (by omega)]; omega
                          sym => fsteps; tactic => exact ⟨by simp [dst, hOutZ, hRoom], rfl⟩
                        · have hGtBv : outCap < totalOut + 512#64 := by
                            rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by decide : 512 < 2 ^ 64),
                              Nat.mod_eq_of_lt (by omega)]; omega
                          sym => fsteps; tactic => exact ⟨by simp [dst, hOutZ, hRoom], rfl⟩) ?_
                  rintro ⟨vDst, ⟨⟩⟩ mS' ⟨hvDst, hmSEq⟩; subst mS'; subst hvDst
                  sym => ro_nogrp; ftactic =>
                  refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64, i64, i64]) (bs := [i32])
                    (vs := (hsPtr, hsC.read_buf, BitVec.ofNat 64 (5 + rbody), dst, pStep, ()))
                    (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero, hRlenEq])
                    (hRecvRec _ mS0 _ _ ?_)
                  refine hStep pStep mS0 _ hmS0ml hDisjS hNRS _ ?_
                  rintro ⟨rc, ⟨⟩⟩ m1 ⟨stepLen, m1', hm1', hs1, rbBs1, R1, hRb1Eq, hCap1Eq,
                    hRb1L, hRlenLe1, hLen1LeCap, hm1R, hAfterCompact⟩
                  have hm1Exp : (Eq (hs1.At hsPtr) ⋆ Eq (rbBs1.At hsC.read_buf) ⋆
                      region outLenPtr 8 ⋆ R1 ⋆ cell64 pStep stepLen) m1 := by
                    obtain ⟨_, mP, hu, hd, rfl, hP⟩ := sep_iff.mp hm1'
                    fperm (sep_iff.mpr ⟨m1', mP, hu, hd, hm1R, hP⟩)
                  let rem := hs1.read_buf_len.toNat - (5 + rbody)
                  let rbBs2 :=
                    if 0 < rem then (rbBs1.drop (5 + rbody)).take rem ++ rbBs1.drop rem
                    else rbBs1
                  have hSubEq : hs1.read_buf_len - rlen = BitVec.ofNat 64 rem := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hRlenNat]; exact hRlenLe1),
                      hRlenNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hCap1Lt : hsC.read_buf_cap.toNat < 2 ^ 64 := hsC.read_buf_cap.isLt
                  clear hm1' hm1R hmS hmS0 hmS0ml hAllStep
                  sym => ro_nogrp; ftactic =>
                  refine wpRoInd_join (ts := [])
                    (fun () mCp => (Eq (hs1.At hsPtr) ⋆ Eq (rbBs2.At hsC.read_buf) ⋆
                      region outLenPtr 8 ⋆ R1 ⋆ cell64 pStep stepLen) mCp)
                    (fun _ _ => by
                      by_cases hRemPos : 0 < rem
                      · have hPosBv : 0#64 < hs1.read_buf_len - rlen := by
                          rw [hSubEq]; exact bv64_ofNat_pos hRemPos (by omega)
                        sym => ro_nogrp; ftactic =>
                        refine wpRoInd_loop_inv_idx (ts := [i64])
                          (fun k2 (vI, ()) mI =>
                            ∃ i : Nat, i ≤ rem ∧ k2 = rem - i ∧ vI = BitVec.ofNat 64 i ∧
                              ∃ bCur : List UInt8, bCur.length = hsC.read_buf_cap.toNat ∧
                                bCur.take i = (rbBs1.drop (5 + rbody)).take i ∧
                                bCur.drop ((5 + rbody) + i) = rbBs1.drop ((5 + rbody) + i) ∧
                                bCur.drop rem = rbBs1.drop rem ∧
                                (Eq (hs1.At hsPtr) ⋆ Eq (bCur.At hsC.read_buf) ⋆
                                  region outLenPtr 8 ⋆ R1 ⋆ cell64 pStep stepLen) mI)
                          (fun J2 hJ2 => by
                            sym => fsteps; tactic =>
                              exact hJ2 rem (0#64, ()) m1 ⟨0, Nat.zero_le _, by simp, rfl,
                                rbBs1, hRb1L, by simp, by simp, rfl, hm1Exp⟩)
                          (fun J2 k2 ⟨vI, ⟨⟩⟩ mI
                            ⟨i, hiLe, hk2Eq, hvI, bCur, hbL, hbPre, hbSuf, hbRem, hmI⟩ ih2 => by
                            subst hvI
                            by_cases hiLt : i < rem
                            · have hILtBv : BitVec.ofNat 64 i < hs1.read_buf_len - rlen := by
                                rw [hSubEq, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                exact hiLt
                              have hPosI : rlen + BitVec.ofNat 64 i =
                                  BitVec.ofNat 64 (rlen.toNat + i) := by
                                apply BitVec.eq_of_toNat_eq
                                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                  hRlenNat, Nat.mod_eq_of_lt (by omega),
                                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                              have hStepL := compact_step_list (bs0 := rbBs1) (bs := bCur)
                                (pos := 5 + rbody) (rem := rem) (i := i)
                                (by rw [hbL, hRb1L]) (by omega) hiLt hbPre hbSuf
                              sym => fsteps; tactic =>
                                rename_i ld mI2 pk hPk hPkL hmI2
                                let bNext := bCur.set i (bCur.getD ((5 + rbody) + i) 0)
                                have hPkEq : pk = bNext := by
                                  rw [hPk]; dsimp only [ld, bNext]
                                  have h1 := feed_bytes_compact_pk_eq (vBody := vBody)
                                    (rlen := rlen) rfl hPosI (by rw [hbL]; omega)
                                    (by rw [hbL, hRlenNat]; omega) (by rw [hRlenNat]; omega)
                                  rwa [hRlenNat] at h1
                                rw [hPkEq] at hmI2
                                rw [show BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) from
                                  bv64_ofNat_add_eq (a := i) (b := 1) (by omega)]
                                exact ih2 (rem - (i + 1)) (BitVec.ofNat 64 (i + 1), ()) mI2
                                  (by omega) ⟨i + 1, by omega, rfl, rfl, bNext,
                                    hStepL.1.trans hRb1L, hStepL.2.2.1, hStepL.2.2.2 (by omega),
                                    (feed_list_drop_set_of_lt hiLt).trans hbRem, by fperm hmI2⟩
                            · have hiEq : i = rem := by omega
                              subst hiEq
                              have hNotLtBv :
                                  ¬ (BitVec.ofNat 64 rem < hs1.read_buf_len - rlen) := by
                                rw [hSubEq, BitVec.lt_def, BitVec.toNat_ofNat]; omega
                              have hEqRb2 : bCur = rbBs2 := by
                                simp only [rbBs2, hRemPos, ↓reduceIte]
                                rw [← List.take_append_drop rem bCur, hbPre, hbRem]
                              sym => fsteps; tactic => rwa [← hEqRb2])
                      · have hRem0 : rem = 0 := by omega
                        have hSub0 : hs1.read_buf_len - rlen = 0#64 := by rw [hSubEq, hRem0]
                        sym => fsteps; tactic =>
                          simp only [rbBs2, hRemPos, ↓reduceIte]; exact hm1Exp) ?_
                  rintro ⟨⟩ mCp hmCp
                  let hs2 := hs1.set_read_buf_len (BitVec.ofNat 64 rem)
                  let totalOut' :=
                    if totalOut + stepLen ≤ outCap then totalOut + stepLen else totalOut
                  sym => ro_nogrp; ftactic =>
                  rename_i mU hmU
                  rw [hSubEq] at hmU
                  refine wpRoInd_join (ts := [i64])
                    (fun (vT', ()) m_ => vT' = totalOut' ∧ m_ = mU)
                    (fun _ _ => by
                      by_cases hLe : totalOut + stepLen ≤ outCap
                      · have : ¬ (outCap < totalOut + stepLen) := by
                          rw [BitVec.lt_def]; rw [BitVec.le_def] at hLe; omega
                        sym => fsteps; tactic => exact ⟨by simp [totalOut', hLe], rfl⟩
                      · have : outCap < totalOut + stepLen := by
                          rw [BitVec.lt_def]; rw [BitVec.le_def] at hLe; omega
                        sym => fsteps; tactic => exact ⟨by simp [totalOut', hLe], rfl⟩) ?_
                  rintro ⟨vT', ⟨⟩⟩ mU' ⟨hvT', hmUEq⟩; subst mU'; subst hvT'
                  by_cases hNeg : rc.toInt < 0
                  · have hSlt : rc.slt 0#32 = true := by
                      rw [BitVec.slt, BitVec.toInt_zero, decide_eq_true_eq]; exact hNeg
                    obtain ⟨m2, _, hm2⟩ := stackalloc_exit_cell64 (p := pStep) (v := stepLen)
                      (by fperm hmU)
                    have hPostNeg := hAfterCompact m2 (by fperm hm2)
                    rw [ite_eq_left hNeg] at hPostNeg
                    obtain ⟨bsO2, hO2L, hmUO⟩ := region_sep_elim
                      (by fperm hmU : (region outLenPtr 8 ⋆ _) mU)
                    clear hmU hmCp hm1Exp
                    sym => fsteps; tactic =>
                      rename_i m3All hm3All
                      obtain ⟨m3, hRStep, hm3⟩ := stackalloc_exit_cell64 (p := pStep)
                        (v := stepLen) (by fperm [cell64, cell, bytes] hm3All)
                      refine ⟨m3, hRStep, ?_⟩
                      sym => fsteps; tactic => fperm [cell64, cell, bytes] hm3
                  · have hSlt : rc.slt 0#32 = false := by
                      rw [BitVec.slt, BitVec.toInt_zero, decide_eq_false_iff_not]; exact hNeg
                    sym => fsteps; tactic =>
                      obtain ⟨m2, hRStep, hm2⟩ := stackalloc_exit_cell64 (p := pStep)
                        (v := stepLen) (by fperm hmU)
                      refine ⟨m2, hRStep, ?_⟩
                      have hNext := hAfterCompact m2 (by fperm hm2)
                      rw [ite_eq_right hNeg] at hNext
                      sym => fsteps; tactic =>
                        exact ih fuel' (totalOut', ()) m2 (Nat.lt_succ_self _) hNext

#assert_std3 bssl_tls13_client_feed_bytes_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
