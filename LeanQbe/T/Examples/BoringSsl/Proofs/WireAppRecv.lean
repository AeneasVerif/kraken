/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Handshake
public import LeanQbe.T.Examples.BoringSsl.WireTransport
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Proofs.WireTransport
public import LeanQbe.T.Examples.BoringSsl.Proofs.WireApp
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
# FrameCalc V2.9 Verification of `BoringSsl.WireTransport` (Part 3: Post-Handshake & Witnesses)

Architecture-free (`0` ISA imports, `<= std3`, `framecalc.check true`) post-handshake
application-data, KeyUpdate, NewSessionTicket, and control-message proofs refining
`Spec.tls13PostHandshakeStep`, plus concrete `*_nonvacuous` witnesses and `#assert_std3` audits.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.WireAppRecv

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Record
open LeanQbe.T.Examples.BoringSsl.KeySchedule
open LeanQbe.T.Examples.BoringSsl.Handshake
open LeanQbe.T.Examples.BoringSsl.WireTransport
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Proofs.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Proofs.WireTransport
open LeanQbe.T.Examples.BoringSsl.Proofs.WireApp
open scoped LeanQbe.T.FC

local macro "ro_step_grp" : grind =>
  `(grind| repeat ((ftactic => fail_if_success (with_reducible apply is_wpRoInd_group)); fstep))

public section

private theorem sep_stack_ku_seal {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hsPtr outPtr outLenPtr kuPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {pkKu : List UInt8} {outCap : Nat} {R : Mem 64 → Prop} {mS : Mem 64}
    {a_ctx a_ct a_pt a_len a_out a_olen : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hSeal : Γ.Has "bssl_tls_seal_record" bsslSealRecordSpec) (hpkL : pkKu.length = 8)
    (hmS : ((Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) ⋆
      bytes kuPtr pkKu) mS)
    (hctx : Arg.val a_ctx = hsPtr + 904#64) (hpt : Arg.val a_pt = kuPtr)
    (hlen : Arg.val a_len = 5#64) (hout : Arg.val a_out = outPtr)
    (holen : Arg.val a_olen = outLenPtr)
    (hk : ∀ rc (aead' : SSL_AEAD_CTX) (sLen : BitVec 64) m1,
      (region kuPtr 8 ⋆ (Eq ((hs.set_write_aead aead').At hsPtr) ⋆
        region outPtr outCap ⋆ cell64 outLenPtr sLen ⋆ R)) m1 →
      wpRoInd ro Γ Ψ Q X (k (rc, ())) m1) :
    wpRoInd ro Γ Ψ Q X (.call "bssl_tls_seal_record" (as := [i64, i64, i64, i64, i64, i64])
      (bs := [i64]) (a_ctx, a_ct, a_pt, a_len, a_out, a_olen, ()) k) mS := by
  have hSpKu : Eq (pkKu.At kuPtr) =
      (Eq ((pkKu.take 5).At kuPtr) ⋆ Eq ((pkKu.drop 5).At (kuPtr + 5#64))) := by
    have htk : (pkKu.take 5).length = 5 := List.length_take_of_le (by omega)
    conv => lhs; rw [← List.take_append_drop 5 pkKu]
    rw [Mem.At_append_sep _ _ kuPtr (by simp [htk, List.length_drop, hpkL]), htk]
  dsimp only [bytes] at hmS; rw [hSpKu] at hmS
  refine wpRoInd_seal_write_aead (hsPtr := hsPtr) (outPtr := outPtr) (outLenPtr := outLenPtr)
    (ptPtr := kuPtr) (oldLen := 0#64) (hs := hs) (ptBs := pkKu.take 5) (outCap := outCap)
    (R := Eq ((pkKu.drop 5).At (kuPtr + 5#64)) ⋆ R) hSeal
    (by simp [hlen, List.length_take_of_le (by omega : 5 ≤ pkKu.length)])
    hctx hpt hout holen (by fperm hmS) fun rc aead' sLen m1 hm1 => hk rc aead' sLen m1 (by
      have hu : (Eq (pkKu.At kuPtr) ⋆ (Eq ((hs.set_write_aead aead').At hsPtr) ⋆
          region outPtr outCap ⋆ cell64 outLenPtr sLen ⋆ R)) m1 := by rw [hSpKu]; fperm hm1
      exact sep_mono (fun _ hx => ⟨pkKu, hpkL, hx.symm⟩) hu)

private theorem sep_stack_ku_memzero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {kuPtr : BitVec 64} {P : Mem 64 → Prop} {m1 : Mem 64}
    {a_p a_n : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hm1 : (region kuPtr 8 ⋆ P) m1) (hp : Arg.val a_p = kuPtr) (hn : Arg.val a_n = 8#64)
    (hk : ∀ m2, (Eq ((List.replicate 8 0).At kuPtr) ⋆ P) m2 → wpRoInd ro Γ Ψ Q X (k ()) m2) :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
      (a_p, a_n, ()) k) m1 :=
  FC.Head.head_wpRoInd_call (vs := (kuPtr, 8#64, ())) (by simp [vals, hp, hn])
    (hMemzero (kuPtr, 8#64, ()) m1 _ _ ⟨P, hm1, fun m2 hm2 => hk m2 (by simpa using hm2)⟩)

private theorem sep_stack_ku_exit {kuPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ bytes kuPtr (List.replicate 8 0)) m) :
    ∃ m', (Eq m' ⋆ region kuPtr 8) m ∧ P m' :=
  stackalloc_exit (bs := List.replicate 8 0) rfl (by dsimp only [bytes] at hm; fperm hm)

/-! ## 1. Post-Handshake Application Data, KeyUpdate & NST (`Spec.tls13PostHandshakeStep`) -/

private theorem wpRoInd_call_read_u24_off {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {p : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {a_p : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hR24 : Γ.Has "cw_read_u24" cwReadU24Spec) (hfit : off + 3 ≤ bs.length)
    (hmax : bs.length < 2 ^ 64) (hp : Arg.val a_p = p + BitVec.ofNat 64 off)
    (hm : (Eq (bs.At p) ⋆ R) m)
    (hk : ∀ (b0 b1 b2 : UInt8), (bs.drop off).take 3 = [b0, b1, b2] →
      wpRoInd ro Γ Ψ Q X (k (BitVec.ofNat 32 ((Spec.decodeU24BE [b0, b1, b2]).getD 0), ())) m) :
    wpRoInd ro Γ Ψ Q X (.call "cw_read_u24" (as := [i64]) (bs := [i32]) (a_p, ()) k) m := by
  have hd : 3 ≤ (bs.drop off).length := by rw [List.length_drop]; omega
  rcases hdl : bs.drop off with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩ <;> try (simp [hdl] at hd)
  have hsp : Eq (bs.At p) =
      (Eq ((bs.take off).At p) ⋆ Eq ((b0 :: b1 :: b2 :: rest).At (p + BitVec.ofNat 64 off))) := by
    have htk : (bs.take off).length = off := List.length_take_of_le (by omega)
    conv => lhs; rw [← List.take_append_drop off bs, hdl]
    rw [Mem.At_append_sep _ _ p (by
      have := congrArg List.length hdl; simp at this ⊢; omega), htk]
  have hm' := hm; rw [hsp] at hm'
  refine FC.Head.head_wpRoInd_call (vs := (p + BitVec.ofNat 64 off, ())) (by simp [vals, hp])
    (hR24 _ m _ _ ⟨b0, b1, b2, rest, Eq ((bs.take off).At p) ⋆ R, by fperm hm',
      by have := congrArg List.length hdl; simp at this; omega,
      hk b0 b1 b2 (by rw [hdl]; rfl)⟩)

/-- `bssl_tls13_app_send_record` rejects dead or pre-DONE state (`-80`, zeroing `*out_len`),
matching `Spec.post_hs_dead_absorbing`. -/
public theorem bssl_tls13_app_send_record_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr ptPtr ptLen outPtr outLenPtr oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (st : HandshakeSpecState) (ptBs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hBad : hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32)
    (hm : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (st.hsState = .hsDead → PostHsRefines hs st →
        PostHsRefines hs (Spec.tls13PostHandshakeStep st (.appSend ptBs))) →
      (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_send_record_body
      (hsPtr, ptPtr, ptLen, outPtr, outLenPtr, ()) m Q X := by
  have hRef : st.hsState = .hsDead → PostHsRefines hs st →
      PostHsRefines hs (Spec.tls13PostHandshakeStep st (.appSend ptBs)) := fun hd hr => by
    rwa [Spec.post_hs_dead_absorbing st (.appSend ptBs) hd]
  unfold Func.wpRoInd bssl_tls13_app_send_record_body
  rcases hBad with hd | hst
  · have := (bv8_zext32_ne_zero _).mpr hd
    sym => fsteps <;> tactic => first | exact hRef | framecalc
  · sym => fsteps <;> tactic => first | exact hRef | framecalc

/-- `bssl_tls13_app_send_record` live (`DONE`) path: seals encrypted `ApplicationData` (ctype `23`),
fails closed via `cw_fail` on seal error, else clears `hs->key_update_pending := 0`, returns `1`,
and preserves `PostHsRefines hs' (Spec.tls13PostHandshakeStep st (.appSend ptBs))`. -/
public theorem bssl_tls13_app_send_record_ok_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSeal : Γ.Has "bssl_tls_seal_record" bsslSealRecordSpec)
    (hCwFail : Γ.Has "cw_fail" cwFailSpec)
    (hsPtr ptPtr ptLen outPtr outLenPtr oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (st : HandshakeSpecState) (ptBs : List UInt8) (outCap : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hDone : st.hsState = .done) (hRef : PostHsRefines hs st) (hPtL : ptBs.length = ptLen.toNat)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ region outPtr outCap ⋆
      cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ (rc : BitVec 64) (aead' : SSL_AEAD_CTX) (sLen : BitVec 64),
      if rc.toInt < 0 then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.wait = 0#32 → hs'.dead = 1#8 →
          hs'.last_alert = (-rc).setWidth 32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr sLen ⋆ R) m' → Q (-((-rc).setWidth 32), ()) m'
      else
        let hs' := (hs.set_write_aead aead').set_key_update_pending 0#8
        PostHsRefines hs' (Spec.tls13PostHandshakeStep st (.appSend ptBs)) →
        ∀ m', (Eq (hs'.At hsPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ region outPtr outCap ⋆
          cell64 outLenPtr sLen ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_send_record_body
      (hsPtr, ptPtr, ptLen, outPtr, outLenPtr, ()) m Q X := by
  obtain ⟨hd0, hst14⟩ := hRef.2.1 hDone
  unfold Func.wpRoInd bssl_tls13_app_send_record_body
  sym => fsteps; ftactic =>
    refine wpRoInd_seal_write_aead (hsPtr := hsPtr) (outPtr := outPtr) (outLenPtr := outLenPtr)
      (ptPtr := ptPtr) (oldLen := 0#64) (hs := hs) (ptBs := ptBs) (outCap := outCap)
      hSeal ?_ ?_ ?_ ?_ ?_ (by framecalc) ?_
    · simpa [Arg.val] using hPtL
    · simp [Arg.val]
    · rfl
    · rfl
    · rfl
    intro rc aead' sLen m1 hm1
    by_cases hneg : rc.toInt < 0
    · have hslt : BitVec.slt rc 0#64 = true := by simp [BitVec.slt, hneg]
      sym => fsteps; fcall! hCwFail; fsteps; tactic =>
        have hq := hQ rc aead' sLen; rw [ite_eq_left hneg] at hq
        exact hq _ _ ‹_› ‹_› ‹_› ‹_› (by framecalc)
    · have hslt : BitVec.slt rc 0#64 = false := by simp [BitVec.slt, hneg]
      sym => fsteps; tactic =>
        have hq := hQ rc aead' sLen; rw [ite_eq_right hneg] at hq
        have hRef' : PostHsRefines ((hs.set_write_aead aead').set_key_update_pending 0#8)
            (Spec.tls13PostHandshakeStep st (.appSend ptBs)) := by
          simpa [Spec.tls13PostHandshakeStep, hDone, PostHsRefines,
            SSL_HANDSHAKE.set_write_aead, SSL_HANDSHAKE.set_key_update_pending] using hRef
        exact hq hRef' _ (by framecalc)

/-- Callee specification for `bssl_tls13_send_key_update`: enforces `DONE` state (`-80`),
RFC 8446 §4.6.3 `req_upd ≤ 1` (`-47`), idempotent coalescing on `key_update_pending ≠ 0`,
encrypted KeyUpdate framing (ctype `22`), stack wipe, write traffic-key rotation, and
`key_update_pending := 1`. -/
@[expose] public def bsslSendKeyUpdateSpec : Spec [i64, i8, i64, i64] [i32] :=
  fun (hsPtr, reqUpd, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (outCap : Nat) (oldOutLen : BitVec 64) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m ∧
      if hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32 then
        ∀ m', (Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
          Q (-80#32, ()) m'
      else if 1 < reqUpd.toNat then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 47#32 →
          (Eq (hs'.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
          Q (-47#32, ()) m'
      else if hs.key_update_pending ≠ 0#8 then
        ∀ m', (Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
          Q (1#32, ()) m'
      else
        ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (outLen' : BitVec 64) m',
          ((rc = 1#32 ∧ hs'.state = 14#32 ∧ hs'.dead = 0#8 ∧
              hs'.key_update_count = hs.key_update_count ∧ hs'.key_update_pending = 1#8) ∨
           (hs'.state = 255#32 ∧ hs'.dead = 1#8)) →
          (Eq (hs'.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr outLen' ⋆ R) m' →
          Q (rc, ()) m'

set_option maxHeartbeats 750000 in
public theorem bssl_tls13_send_key_update_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hSeal : Γ.Has "bssl_tls_seal_record" bsslSealRecordSpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCwFail : Γ.Has "cw_fail" cwFailSpec)
    (hRot : Γ.Has "bssl_tls13_rotate_traffic_key" bsslRotateTrafficKeySpec) :
    ∀ a m Q X, bsslSendKeyUpdateSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_send_key_update_body a m Q X := by
  rintro ⟨hsPtr, reqUpd, outPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨hs, outCap, oldOutLen, R, hm, hQ⟩
  unfold Func.wpRoInd bssl_tls13_send_key_update_body
  by_cases hBad : hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32
  · rw [ite_eq_left hBad] at hQ
    rcases hBad with hd | hst
    · have := (bv8_zext32_ne_zero _).mpr hd; sym => fsteps; framecalc
    · sym => fsteps <;> framecalc
  · rw [ite_eq_right hBad] at hQ; simp only [not_or, Classical.not_not] at hBad
    rcases hBad with ⟨hd0, hst14⟩
    by_cases hReqBad : 1 < reqUpd.toNat
    · rw [ite_eq_left hReqBad] at hQ
      have hgt1 : 1#32 < reqUpd.setWidth 32 := by
        rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]; simp; exact hReqBad
      sym => fsteps; fcall! hEmit; fsteps; tactic => exact hQ _ _ ‹_› ‹_› ‹_› (by framecalc)
    · rw [ite_eq_right hReqBad] at hQ
      have hle1 : ¬ (1#32 < reqUpd.setWidth 32) := by
        rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]; simp; omega
      by_cases hPend : hs.key_update_pending ≠ 0#8
      · rw [ite_eq_left hPend] at hQ
        have := (bv8_zext32_ne_zero _).mpr hPend
        sym => fsteps; framecalc
      · rw [ite_eq_right hPend] at hQ
        have hPend0 : hs.key_update_pending = 0#8 := Classical.not_not.mp hPend
        sym => fsteps; ftactic =>
          rename_i mS pkKu _ hpkKu hmS
          have hpkL : pkKu.length = 8 := by have := Int.toBytes_length 8 (0#64).toInt; omega
          obtain ⟨m0, mK, hu, hd, hEq0, hK⟩ := sep_iff.mp hmS
          have h0 : (Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆
              cell64 outLenPtr 0#64 ⋆ R) m0 := by rw [← hEq0]; framecalc
          have hmS0 := sep_iff.mpr ⟨m0, mK, hu, hd, h0, hK⟩
          refine sep_stack_ku_seal hSeal hpkL hmS0
            (by simp [Arg.val]) (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero])
            rfl rfl rfl fun rc aead' sLen m1 hm1 => ?_
          clear hmS0 hmS
          sym => fsteps; ftactic =>
            refine sep_stack_ku_memzero hMemzero hm1
              (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl fun m2 hm2 => ?_
            by_cases hneg : rc.toInt < 0
            · have hslt : BitVec.slt rc 0#64 = true := by simp [BitVec.slt, hneg]
              sym => fsteps; fcall! hCwFail; fsteps; ftactic =>
                rename_i hsF m3 hstF hwF hdF halF _
                obtain ⟨mF, hRF, hmF⟩ := stackalloc_exit (bs := List.replicate 8 0) rfl hm
                refine ⟨mF, hRF, ?_⟩
                sym => fsteps; tactic =>
                  exact hQ _ hsF sLen mF (Or.inr ⟨hstF, hdF⟩) (by fperm hmF)
            · have hslt : BitVec.slt rc 0#64 = false := by simp [BitVec.slt, hneg]
              sym => fsteps; ftactic =>
                rename_i mR hmR
                let hsZ := (hs.set_write_aead aead').set_key_update_count 0#32
                refine FC.Head.head_wpRoInd_call (vs := (hsPtr, 0#32, ()))
                  (by simp [vals, Arg.val])
                  (hRot (hsPtr, 0#32, ()) mR _ _ ⟨hsZ, _, by framecalc,
                    fun rotOk hsR m3 hstR hdR hisR hpendR hm3 => ?_⟩)
                by_cases hRot0 : rotOk = 0#32
                · subst hRot0
                  sym => fsteps; fcall! hCwFail; fsteps; ftactic =>
                    rename_i hsF m4 hstF _ hdF _ _
                    obtain ⟨mF, hRF, hmF⟩ := sep_stack_ku_exit (by fperm hm)
                    refine ⟨mF, hRF, ?_⟩
                    sym => fsteps; tactic =>
                      exact hQ (-80#32) hsF sLen mF (Or.inr ⟨hstF, hdF⟩) (by fperm hmF)
                · sym => fsteps; ftactic =>
                    rename_i m4 hm4
                    let hs4 := (hsR.set_key_update_count
                      hs.key_update_count).set_key_update_pending 1#8
                    obtain ⟨mF, hRF, hmF⟩ := sep_stack_ku_exit (by fperm hm4)
                    refine ⟨mF, hRF, ?_⟩
                    sym => fsteps; tactic =>
                      exact hQ 1#32 hs4 sLen mF
                        (Or.inl ⟨rfl, hstR.trans hst14, hdR.trans hd0, rfl, rfl⟩) (by fperm hmF)

/-- `bssl_tls13_send_key_update` refines `Spec.tls13PostHandshakeStep st (.sendKeyUpdate req)`
on `req > 1` (`ILLEGAL_PARAMETER = 47`, `hsDead`, `post_hs_ku_bad_req_illegal_param`). -/
public theorem bssl_tls13_send_key_update_bad_req_refines (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hSeal : Γ.Has "bssl_tls_seal_record" bsslSealRecordSpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCwFail : Γ.Has "cw_fail" cwFailSpec)
    (hRot : Γ.Has "bssl_tls13_rotate_traffic_key" bsslRotateTrafficKeySpec)
    (hsPtr outPtr outLenPtr oldOutLen : BitVec 64) (req : UInt8)
    (hs : SSL_HANDSHAKE) (st : HandshakeSpecState) (outCap : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hDone : st.hsState = .done) (hRef : PostHsRefines hs st) (hBad : req > 1)
    (hm : (Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : let st' := Spec.tls13PostHandshakeStep st (.sendKeyUpdate req)
      ∀ (hs' : SSL_HANDSHAKE) m', st'.hsState = .hsDead → hs'.state = 255#32 → hs'.dead = 1#8 →
        hs'.last_alert.toNat = st'.lastAlert.toNat →
        (Eq (hs'.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
        Q (-47#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_send_key_update_body
      (hsPtr, req.toBitVec, outPtr, outLenPtr, ()) m Q X := by
  obtain ⟨hd0, hst14⟩ := hRef.2.1 hDone
  obtain ⟨hStDead, hStAl⟩ := Spec.post_hs_ku_bad_req_illegal_param st req hDone hBad
  refine bssl_tls13_send_key_update_wp ro Γ Ψ hEmit hSeal hMemzero hCwFail hRot _ _ _ _
    ⟨hs, outCap, oldOutLen, R, hm, ?_⟩
  rw [ite_eq_right (by simp [hd0, hst14]), ite_eq_left (by rw [UInt8.toNat_toBitVec]; exact hBad)]
  intro hs' m' hst hd hla hm'
  exact hQ hs' m' hStDead hst hd (by rw [hla, hStAl]; rfl) hm'

/-- Callee specification for `cw_validate_nst`: rejects truncated NST bodies (`ml < 13 → 0`)
and returns `0` or `1` without mutating input memory. -/
@[expose] public def cwValidateNstSpec : Spec [i64, i64] [i32] :=
  fun (bPtr, ml, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop), bs.length = ml.toNat ∧ ml.toNat < 2 ^ 64 ∧
      (Eq (bs.At bPtr) ⋆ R) m ∧
      ∀ (ok : BitVec 32), (ml.toNat < 13 → ok = 0#32) → (ok = 0#32 ∨ ok = 1#32) → Q (ok, ()) m

/-- `cw_validate_nst` rejects truncated NewSessionTicket bodies (`ml < 13 → 0`), matching
`Spec.tls13PostHandshakeStep st (.recvNewSessionTicket bodyLen)`. -/
public theorem cw_validate_nst_short_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (bPtr ml : BitVec 64) (m : Mem 64) (hlt : ml.toNat < 13) (Q : Post [i32]) (X : XPost)
    (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ cw_validate_nst_body (bPtr, ml, ()) m Q X := by
  have : ml < 13#64 := by rw [BitVec.lt_def]; simp; exact hlt
  unfold Func.wpRoInd cw_validate_nst_body; sym => fsteps

/-- Callee specification for `cw_handle_hs_ctrl`: parses post-handshake Handshake control
messages (`KeyUpdate = 24` with cap `32`, `NewSessionTicket = 4` client-only + `cw_validate_nst`,
unknown `→ -10`), matching `Spec.tls13PostHandshakeStep`. -/
@[expose] public def cwHandleHsCtrlSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (hsPtr, bufPtr, plen, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bufBs : List UInt8) (oldOutLen : BitVec 64) (R : Mem 64 → Prop),
      bufBs.length = plen.toNat ∧ plen.toNat + 2 ^ 24 + 4 < 2 ^ 64 ∧
      hs.dead = 0#8 ∧ hs.state = 14#32 ∧ hs.key_update_count.toNat < 2 ^ 32 - 1 ∧
      (Eq (hs.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R) m ∧
      ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (outLen' : BitVec 64) m',
        ((rc = 2#32 ∧ hs'.state = 14#32 ∧ hs'.dead = 0#8) ∨
         (hs'.state = 255#32 ∧ hs'.dead = 1#8)) →
        (∀ req : UInt8, bufBs = [24, 0, 0, 1, req] → 32 ≤ hs.key_update_count.toNat →
          rc = -10#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = 10#32) →
        (∀ req : UInt8, bufBs = [24, 0, 0, 1, req] → hs.key_update_count.toNat < 32 →
          req.toNat ≤ 1 → rc = 2#32 → hs'.dead = 0#8 →
          hs'.key_update_count.toNat = hs.key_update_count.toNat + 1) →
        (∀ b0 b1 b2 rest, bufBs = 4 :: b0 :: b1 :: b2 :: rest →
          4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0 ≤ plen.toNat → hs.is_server ≠ 0#8 →
          rc = -10#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = 10#32) →
        (∀ b0 b1 b2 rest, bufBs = 4 :: b0 :: b1 :: b2 :: rest →
          4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0 ≤ plen.toNat → hs.is_server = 0#8 →
          (Spec.decodeU24BE [b0, b1, b2]).getD 0 < 13 →
          rc = -50#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = 50#32) →
        (∀ mt b0 b1 b2 rest, bufBs = mt :: b0 :: b1 :: b2 :: rest →
          4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0 ≤ plen.toNat → mt ≠ 24 → mt ≠ 4 →
          rc = -10#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = 10#32) →
        (Eq (hs'.At hsPtr) ⋆ region bufPtr plen.toNat ⋆ cell64 outLenPtr outLen' ⋆ R) m' →
        Q (rc, ()) m'

set_option maxHeartbeats 750000 in
public theorem cw_handle_hs_ctrl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hReadU24 : Γ.Has "cw_read_u24" cwReadU24Spec)
    (hRot : Γ.Has "bssl_tls13_rotate_traffic_key" bsslRotateTrafficKeySpec)
    (hValNst : Γ.Has "cw_validate_nst" cwValidateNstSpec)
    (hSendKu : Γ.Has "bssl_tls13_send_key_update" bsslSendKeyUpdateSpec) :
    ∀ a m Q X, cwHandleHsCtrlSpec a m Q X →
      Func.wpRoInd ro Γ Ψ cw_handle_hs_ctrl_body a m Q X := by
  rintro ⟨hsPtr, bufPtr, plen, outLenPtr, ⟨⟩⟩ m Q X
    ⟨hs, bufBs, oldOutLen, R, hL, hMax, hd0, hst14, hkuMax, hm, hQ⟩
  have hfitBuf : bufBs.length ≤ 2 ^ 64 := by omega
  have hBufReg : ∀ {P : Mem 64 → Prop} {mX : Mem 64},
      (Eq (bufBs.At bufPtr) ⋆ P) mX → (region bufPtr plen.toNat ⋆ P) mX :=
    fun hmX => sep_mono (fun _ hx => ⟨bufBs, hL, hx.symm⟩) hmX
  let SingleOk (pos : BitVec 64) (hsL : SSL_HANDSHAKE) : Prop :=
    (pos = 0#64 → hsL = hs) ∧
    (pos ≠ 0#64 →
      (∀ req : UInt8, bufBs = [24, 0, 0, 1, req] → hs.key_update_count.toNat < 32 →
        hsL.key_update_count.toNat = hs.key_update_count.toNat + 1) ∧
      (∀ req : UInt8, bufBs = [24, 0, 0, 1, req] → ¬ (32 ≤ hs.key_update_count.toNat)) ∧
      (∀ b0 b1 b2 rest, bufBs = 4 :: b0 :: b1 :: b2 :: rest →
        4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0 ≤ plen.toNat → hs.is_server = 0#8 ∧
        13 ≤ (Spec.decodeU24BE [b0, b1, b2]).getD 0) ∧
      (∀ mt b0 b1 b2 rest, bufBs = mt :: b0 :: b1 :: b2 :: rest →
        4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0 ≤ plen.toNat → mt = 24 ∨ mt = 4))
  let Inv : Nat → Tup Val [i64, i8] → Mem 64 → Prop := fun k (pos, needAck, ()) mL =>
    pos.toNat ≤ plen.toNat ∧ k = plen.toNat - pos.toNat ∧
    ∃ hsL : SSL_HANDSHAKE, hsL.state = 14#32 ∧ hsL.dead = 0#8 ∧ hsL.is_server = hs.is_server ∧
      SingleOk pos hsL ∧
      (Eq (hsL.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R) mL
  unfold Func.wpRoInd cw_handle_hs_ctrl_body
  sym => ro_step_grp; ftactic =>
  refine wpRoInd_loop_inv_idx Inv ?_ ?_
  · intro J hJ; sym => fsteps; tactic =>
      exact hJ plen.toNat (0#64, 0#8, ()) m ⟨Nat.zero_le _, by simp, hs, hst14, hd0, rfl,
        ⟨fun _ => rfl, fun h => absurd rfl h⟩, hm⟩
  · intro J k ⟨pos, needAck, ⟨⟩⟩ mL ⟨hpLe, hkEq, hsL, hstL, hdL, hisL, hSingle, hmL⟩ ih
    have hFailDone : ∀ (al : BitVec 32) (hsF : SSL_HANDSHAKE) mF,
        hsF.state = 255#32 → hsF.dead = 1#8 → hsF.last_alert = al →
        (pos = 0#64 →
          (∀ req : UInt8, bufBs = [24, 0, 0, 1, req] → 32 ≤ hs.key_update_count.toNat →
            al = 10#32) ∧
          (∀ b0 b1 b2 rest, bufBs = 4 :: b0 :: b1 :: b2 :: rest →
            4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0 ≤ plen.toNat → hs.is_server ≠ 0#8 →
            al = 10#32) ∧
          (∀ b0 b1 b2 rest, bufBs = 4 :: b0 :: b1 :: b2 :: rest →
            4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0 ≤ plen.toNat → hs.is_server = 0#8 →
            (Spec.decodeU24BE [b0, b1, b2]).getD 0 < 13 → al = 50#32) ∧
          (∀ mt b0 b1 b2 rest, bufBs = mt :: b0 :: b1 :: b2 :: rest →
            4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0 ≤ plen.toNat → mt ≠ 24 → mt ≠ 4 →
            al = 10#32)) →
        (Eq (hsF.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R) mF →
        Q (-al, ()) mF := fun al hsF mF hstF hdF halF hAl hmF => by
      refine hQ (-al) hsF oldOutLen mF (Or.inr ⟨hstF, hdF⟩) ?_ ?_ ?_ ?_ ?_
        (by have := hBufReg (by fperm hmF : (Eq (bufBs.At bufPtr) ⋆ _) mF); fperm this)
      · intro req hB h32
        by_cases hp0 : pos = 0#64
        · have := (hAl hp0).1 req hB h32; subst this; exact ⟨rfl, hstF, hdF, halF⟩
        · exact absurd h32 ((hSingle.2 hp0).2.1 req hB)
      · intro _ _ _ _ _ hdlive; rw [hdF] at hdlive; exact absurd hdlive (by decide)
      · intro b0 b1 b2 rest hB hfit hsrv
        by_cases hp0 : pos = 0#64
        · have := (hAl hp0).2.1 b0 b1 b2 rest hB hfit hsrv; subst this
          exact ⟨rfl, hstF, hdF, halF⟩
        · exact absurd ((hSingle.2 hp0).2.2.1 b0 b1 b2 rest hB hfit).1 hsrv
      · intro b0 b1 b2 rest hB hfit hcli hlt13
        by_cases hp0 : pos = 0#64
        · have := (hAl hp0).2.2.1 b0 b1 b2 rest hB hfit hcli hlt13; subst this
          exact ⟨rfl, hstF, hdF, halF⟩
        · have := ((hSingle.2 hp0).2.2.1 b0 b1 b2 rest hB hfit).2; omega
      · intro mt b0 b1 b2 rest hB hfit h24 h4
        by_cases hp0 : pos = 0#64
        · have := (hAl hp0).2.2.2 mt b0 b1 b2 rest hB hfit h24 h4; subst this
          exact ⟨rfl, hstF, hdF, halF⟩
        · rcases (hSingle.2 hp0).2.2.2 mt b0 b1 b2 rest hB hfit with rfl | rfl
          · exact absurd rfl h24
          · exact absurd rfl h4
    by_cases hEnd : plen.toNat ≤ pos.toNat
    · have hNotLt : ¬ (pos < plen) := by rw [BitVec.lt_def]; omega
      have hEqPlen : pos = plen := BitVec.eq_of_toNat_eq (by omega)
      have hSingE : SingleOk plen hsL := hEqPlen ▸ hSingle
      have hPass : ∀ (rc : BitVec 32) (hsF : SSL_HANDSHAKE) (outLenF : BitVec 64) mF,
          ((rc = 2#32 ∧ hsF.state = 14#32 ∧ hsF.dead = 0#8) ∨
           (hsF.state = 255#32 ∧ hsF.dead = 1#8)) →
          (rc = 2#32 → hsF.dead = 0#8 → hsF.key_update_count = hsL.key_update_count) →
          (Eq (hsF.At hsPtr) ⋆ region bufPtr plen.toNat ⋆ cell64 outLenPtr outLenF ⋆ R) mF →
          Q (rc, ()) mF := fun rc hsF outLenF mF hSt hKuEq hmF => by
        refine hQ rc hsF outLenF mF hSt ?_ ?_ ?_ ?_ ?_ hmF
        · intro req hB h32
          have hplNz : plen ≠ 0#64 := fun hz => by simp [hB, hz] at hL
          exact absurd h32 ((hSingE.2 hplNz).2.1 req hB)
        · intro req hB hlt32 _ hrc2 hdl
          have hplNz : plen ≠ 0#64 := fun hz => by simp [hB, hz] at hL
          rw [hKuEq hrc2 hdl]; exact (hSingE.2 hplNz).1 req hB hlt32
        · intro b0 b1 b2 rest hB hfit hsrv
          have hplNz : plen ≠ 0#64 := fun hz => by simp [hB, hz] at hL
          exact absurd ((hSingE.2 hplNz).2.2.1 b0 b1 b2 rest hB hfit).1 hsrv
        · intro b0 b1 b2 rest hB hfit _ hlt13
          have hplNz : plen ≠ 0#64 := fun hz => by simp [hB, hz] at hL
          have := ((hSingE.2 hplNz).2.2.1 b0 b1 b2 rest hB hfit).2; omega
        · intro mt b0 b1 b2 rest hB hfit h24 h4
          have hplNz : plen ≠ 0#64 := fun hz => by simp [hB, hz] at hL
          rcases (hSingE.2 hplNz).2.2.2 mt b0 b1 b2 rest hB hfit with rfl | rfl
          · exact absurd rfl h24
          · exact absurd rfl h4
      by_cases hAck0 : needAck = 0#8
      · subst hAck0; sym => fsteps; tactic =>
          exact hPass 2#32 hsL oldOutLen mL (Or.inl ⟨rfl, hstL, hdL⟩) (fun _ _ => rfl)
            (by have := hBufReg (by fperm hmL : (Eq (bufBs.At bufPtr) ⋆ _) mL); fperm this)
      · have := (bv8_zext32_ne_zero _).mpr hAck0
        sym => fsteps; ftactic =>
          refine FC.Head.head_wpRoInd_call (vs := (hsPtr, 0#8, bufPtr, outLenPtr, ()))
            (by simp [vals, Arg.val])
            (hSendKu _ mL _ _ ⟨hsL, plen.toNat, oldOutLen, R,
              by have := hBufReg (by fperm hmL : (Eq (bufBs.At bufPtr) ⋆ _) mL); fperm this, ?_⟩)
          dsimp only [bsslSendKeyUpdateSpec]
          rw [ite_eq_right (by simp [hdL, hstL]), ite_eq_right (by decide)]
          by_cases hPend : hsL.key_update_pending ≠ 0#8
          · rw [ite_eq_left hPend]; intro m1 hm1
            sym => fsteps; tactic =>
              exact hPass 2#32 hsL 0#64 m1 (Or.inl ⟨rfl, hstL, hdL⟩) (fun _ _ => rfl) hm1
          · rw [ite_eq_right hPend]; intro krc hsF outLenF m1 hKRes hm1
            by_cases hk1 : krc = 1#32
            · subst hk1; sym => fsteps; tactic =>
                rcases hKRes with ⟨_, hstF, hdF, hkuF, _⟩ | ⟨hstF, hdF⟩
                · exact hPass 2#32 hsF outLenF m1 (Or.inl ⟨rfl, hstF, hdF⟩) (fun _ _ => hkuF) hm1
                · exact hPass 2#32 hsF outLenF m1 (Or.inr ⟨hstF, hdF⟩)
                    (fun _ hdl => by rw [hdF] at hdl; exact absurd hdl (by decide)) hm1
            · sym => fsteps; tactic =>
                rcases hKRes with ⟨h1, _⟩ | ⟨hstF, hdF⟩
                · exact absurd h1 hk1
                · exact hPass krc hsF outLenF m1 (Or.inr ⟨hstF, hdF⟩)
                    (fun _ hdl => by rw [hdF] at hdl; exact absurd hdl (by decide)) hm1
    · have hLtP : pos < plen := by rw [BitVec.lt_def]; omega
      by_cases hTr4 : plen.toNat < pos.toNat + 4
      · have : plen < pos + 4#64 := by
          rw [BitVec.lt_def, BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]; exact hTr4
        sym => fsteps; fcall! hEmit; fsteps; tactic =>
          refine hFailDone 50#32 _ _ ‹_› ‹_› ‹_› ?_ (by framecalc)
          intro hp0; subst hp0; simp at hTr4
          refine ⟨fun _ hB => by simp [hB] at hL; omega,
            fun _ _ _ _ _ hfit => by omega, fun _ _ _ _ _ _ _ _ => rfl,
            fun _ _ _ _ _ _ hfit => by omega⟩
      · have hNotTr4 : ¬ (plen < pos + 4#64) := by
          rw [BitVec.lt_def, BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        have hposLt : pos.toNat < bufBs.length := by omega
        have hposEq : BitVec.ofNat 64 pos.toNat = pos := by apply BitVec.eq_of_toNat_eq; simp
        have hMtAt : BitVec.ofInt 8 (Int.ofBytes ((bufBs.drop pos.toNat).take 1)) =
            (bufBs[pos.toNat]'hposLt).toBitVec := by
          rw [List.drop_eq_getElem_cons hposLt, List.take_succ_cons, List.take_zero,
            FC.ofInt_ofBytes_singleton]
        sym => fsteps; ftactic =>
          refine wpRoInd_call_read_u24_off (p := bufPtr) (bs := bufBs) (off := pos.toNat + 1)
            hReadU24 (by omega) (by omega) ?_ (by fperm hmL) ?_
          · simp only [Arg.val, BitVec.add_assoc]; apply congrArg (bufPtr + ·)
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : pos.toNat + 1 < 2 ^ 64)]
          intro mb0 mb1 mb2 hDrop3
          let mlN : Nat := (Spec.decodeU24BE [mb0, mb1, mb2]).getD 0
          have hmlLt : mlN < 2 ^ 24 := by
            dsimp only [mlN, Spec.decodeU24BE, Option.getD]
            have := mb0.toNat_lt; have := mb1.toNat_lt; have := mb2.toNat_lt; omega
          have hmlBv : (BitVec.ofNat 32 mlN).setWidth 64 = BitVec.ofNat 64 mlN := by
            apply BitVec.eq_of_toNat_eq
            rw [bv_zext_toNat (by decide : 32 ≤ 64), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          obtain ⟨mtU, hmtU⟩ : ∃ mtU : UInt8, mtU = bufBs[pos.toNat]'hposLt := ⟨_, rfl⟩
          have hNextPos : pos + 4#64 + (BitVec.ofNat 32 mlN).setWidth 64 =
              BitVec.ofNat 64 (pos.toNat + 4 + mlN) := by
            rw [hmlBv]; apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : pos.toNat + 4 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : mlN < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : pos.toNat + 4 + mlN < 2 ^ 64)]
          by_cases hTrM : plen.toNat < pos.toNat + 4 + mlN
          · have : plen < pos + 4#64 + (BitVec.ofNat 32 mlN).setWidth 64 := by
              rw [hNextPos, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact hTrM
            sym => fsteps; fcall! hEmit; fsteps; tactic =>
              refine hFailDone 50#32 _ _ ‹_› ‹_› ‹_› ?_ (by framecalc)
              intro hp0; subst hp0; simp at hTrM hDrop3
              refine ⟨fun req hB => by
                  rw [hB] at hDrop3 hL; cases hDrop3; dsimp [mlN, Spec.decodeU24BE] at hTrM
                  simp at hL; omega,
                fun b0 b1 b2 rest hB hfit => by
                  rw [hB] at hDrop3; simp at hDrop3; rcases hDrop3 with ⟨rfl, rfl, rfl⟩; omega,
                fun _ _ _ _ _ _ _ _ => rfl,
                fun mt b0 b1 b2 rest hB hfit => by
                  rw [hB] at hDrop3; simp at hDrop3; rcases hDrop3 with ⟨rfl, rfl, rfl⟩; omega⟩
          · have hNotTrM : ¬ (plen < pos + 4#64 + (BitVec.ofNat 32 mlN).setWidth 64) := by
              rw [hNextPos, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            have hStepGt0 : BitVec.ofNat 64 (pos.toNat + 4 + mlN) ≠ 0#64 := by
              intro hz; have := congrArg BitVec.toNat hz
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this
            by_cases hMt24 : mtU = 24
            · have hMt24' : BitVec.ofInt 8 (Int.ofBytes ((bufBs.drop pos.toNat).take 1)) =
                  24#8 := hMtAt.trans (by rw [← hmtU, hMt24]; rfl)
              by_cases hKuOvf : 32 < (hsL.key_update_count + 1#32).toNat
              · have : 32#32 < hsL.key_update_count + 1#32 := by
                  rw [BitVec.lt_def]; simp; exact hKuOvf
                sym => fsteps; fcall! hEmit; fsteps; tactic =>
                  refine hFailDone 10#32 _ _ ‹_› ‹_› ‹_› ?_ (by framecalc)
                  intro hp0; subst hp0
                  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
                    fun _ _ _ _ hB => by simp [hB, hMt24] at hmtU,
                    fun _ _ _ _ _ _ _ _ _ => rfl⟩
              · have hKuLe32 : ¬ (32#32 < hsL.key_update_count + 1#32) := by
                  rw [BitVec.lt_def, show (32#32 : BitVec 32).toNat = 32 from rfl]; exact hKuOvf
                by_cases hMl1 : mlN ≠ 1
                · have : (BitVec.ofNat 32 mlN).setWidth 64 ≠ 1#64 := by
                    rw [hmlBv]; intro heq; apply hMl1
                    have := congrArg BitVec.toNat heq
                    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
                  sym => fsteps; fcall! hEmit; fsteps; tactic =>
                    refine hFailDone 50#32 _ _ ‹_› ‹_› ‹_› ?_ (by framecalc)
                    intro hp0; subst hp0; simp at hDrop3
                    refine ⟨fun req hB => by
                        rw [hB] at hDrop3; simp at hDrop3; rcases hDrop3 with ⟨rfl, rfl, rfl⟩
                        exact absurd rfl hMl1,
                      fun _ _ _ _ hB => by simp [hB, hMt24] at hmtU,
                      fun _ _ _ _ _ _ _ _ => rfl,
                      fun mt _ _ _ _ hB _ h24 => by
                        simp [hB, hMt24] at hmtU; exact absurd hmtU.symm h24⟩
                · have hMlEq1 : mlN = 1 := Classical.not_not.mp hMl1
                  have hMl1Bv : (BitVec.ofNat 32 mlN).setWidth 64 = 1#64 := by rw [hmlBv, hMlEq1]
                  have hp4Lt : pos.toNat + 4 < bufBs.length := by omega
                  have hReqAt : BitVec.ofInt 8 (Int.ofBytes
                      ((bufBs.drop (pos.toNat + 4)).take 1)) =
                      (bufBs[pos.toNat + 4]'hp4Lt).toBitVec := by
                    rw [List.drop_eq_getElem_cons hp4Lt, List.take_succ_cons, List.take_zero,
                      FC.ofInt_ofBytes_singleton]
                  let reqU : UInt8 := bufBs[pos.toNat + 4]'hp4Lt
                  have hpos4Eq : (pos + 4#64).toNat = pos.toNat + 4 := by
                    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  by_cases hReqBad : 1 < reqU.toNat
                  · have : 1#32 < reqU.toBitVec.setWidth 32 := by
                      rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]; simp; exact hReqBad
                    sym => fsteps; fcall! hEmit; fsteps; tactic =>
                      refine hFailDone 50#32 _ _ ‹_› ‹_› ‹_› ?_ (by framecalc)
                      intro hp0; subst hp0
                      have hKuLt32 : hs.key_update_count.toNat < 32 := by
                        have hEq := hSingle.1 rfl; subst hEq
                        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)] at hKuOvf; omega
                      refine ⟨fun _ _ h32 => by omega,
                        fun _ _ _ _ hB => by simp [hB, hMt24] at hmtU,
                        fun _ _ _ _ _ _ _ _ => rfl,
                        fun mt _ _ _ _ hB _ h24 => by
                          simp [hB, hMt24] at hmtU; exact absurd hmtU.symm h24⟩
                  · have hReqOk : ¬ (1#32 < reqU.toBitVec.setWidth 32) := by
                      rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]; simp; omega
                    sym => fsteps; ftactic =>
                      rename_i mZ hmZ
                      let hsZ := hsL.set_key_update_count 0#32
                      refine FC.Head.head_wpRoInd_call (vs := (hsPtr, 1#32, ()))
                        (by simp [vals, Arg.val])
                        (hRot _ mZ _ _ ⟨hsZ, _, by framecalc,
                          fun rotOk hsR mR hstR hdR hisR _ hmR => ?_⟩)
                      by_cases hRot0 : rotOk = 0#32
                      · subst hRot0
                        sym => fsteps; fcall! hEmit; fsteps; tactic =>
                          refine hFailDone 80#32 _ _ ‹_› ‹_› ‹_› ?_ (by framecalc)
                          intro hp0; subst hp0
                          have hKuLt32 : hs.key_update_count.toNat < 32 := by
                            have hEq := hSingle.1 rfl; subst hEq
                            rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)] at hKuOvf; omega
                          refine ⟨fun _ _ h32 => by omega,
                            fun _ _ _ _ hB => by simp [hB, hMt24] at hmtU,
                            fun _ _ _ _ hB => by simp [hB, hMt24] at hmtU,
                            fun mt _ _ _ _ hB _ h24 => by
                              simp [hB, hMt24] at hmtU; exact absurd hmtU.symm h24⟩
                      · let hsN := hsR.set_key_update_count (hsL.key_update_count + 1#32)
                        have hNextSing :
                            SingleOk (BitVec.ofNat 64 (pos.toNat + 4 + mlN)) hsN := by
                          refine ⟨fun h => absurd h hStepGt0, fun _ => ?_⟩
                          by_cases hp0 : pos = 0#64
                          · subst hp0; have hEq : hsL = hs := hSingle.1 rfl
                            have hKuLt32 : hs.key_update_count.toNat < 32 := by
                              rw [hEq, BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)] at hKuOvf; omega
                            refine ⟨fun _ _ _ => by
                                dsimp [hsN]; rw [SSL_HANDSHAKE.set_key_update_count, hEq,
                                  BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)],
                              fun _ _ h32 => by omega,
                              fun _ _ _ _ hB => by simp [hB, hMt24] at hmtU,
                              fun mt _ _ _ _ hB _ => by
                                simp [hB, hMt24] at hmtU; exact Or.inl hmtU.symm⟩
                          · rcases hSingle.2 hp0 with ⟨_, h2, h3, h4⟩
                            refine ⟨fun _ hB => by
                                have : pos.toNat ≠ 0 := fun hz => hp0 (BitVec.eq_of_toNat_eq hz)
                                simp [hB] at hL; omega,
                              h2, h3, h4⟩
                        sym => fsteps <;> tactic =>
                          rename_i mNext hmNext _ _
                          refine ih (plen.toNat - (pos.toNat + 4 + mlN))
                            (pos + 4#64 + (BitVec.ofNat 32 mlN).setWidth 64, _, ()) mNext
                            (by omega)
                            ⟨by rw [hNextPos, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega)]; omega,
                             by rw [hNextPos, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega)],
                             hsN, hstR.trans hstL, hdR.trans hdL, hisR.trans hisL,
                             by rw [hNextPos]; exact hNextSing,
                             by dsimp only [bytes] at hmNext; fperm hmNext⟩
            · have hMt24Ne : BitVec.setWidth 32 (bufBs[pos.toNat]'hposLt).toBitVec ≠ 24#32 :=
                hmtU ▸ uint8_ne_zext32 hMt24 (by decide)
              by_cases hMt4 : mtU = 4
              · have hMt4' : BitVec.ofInt 8 (Int.ofBytes ((bufBs.drop pos.toNat).take 1)) =
                    4#8 := hMtAt.trans (by rw [← hmtU, hMt4]; rfl)
                by_cases hSrv : hs.is_server ≠ 0#8
                · have := (bv8_zext32_ne_zero _).mpr (hisL.symm ▸ hSrv)
                  sym => fsteps; fcall! hEmit; fsteps; tactic =>
                    refine hFailDone 10#32 _ _ ‹_› ‹_› ‹_› ?_ (by framecalc)
                    intro hp0; subst hp0
                    refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
                      fun _ _ _ _ _ _ hcli => absurd hcli hSrv,
                      fun _ _ _ _ _ _ _ _ _ => rfl⟩
                · have hCli : hs.is_server = 0#8 := Classical.not_not.mp hSrv
                  have hCliL : hsL.is_server = 0#8 := hisL.trans hCli
                  sym => fsteps; ftactic =>
                    have hSpNst : Eq (bufBs.At bufPtr) =
                        (Eq ((bufBs.take (pos.toNat + 4)).At bufPtr) ⋆
                          Eq (((bufBs.drop (pos.toNat + 4)).take mlN).At
                            (bufPtr + BitVec.ofNat 64 (pos.toNat + 4))) ⋆
                          Eq ((bufBs.drop (pos.toNat + 4 + mlN)).At
                            (bufPtr + BitVec.ofNat 64 (pos.toNat + 4) +
                              BitVec.ofNat 64 mlN))) := by
                      have htk : (bufBs.take (pos.toNat + 4)).length = pos.toNat + 4 :=
                        List.length_take_of_le (by omega)
                      have hmd : ((bufBs.drop (pos.toNat + 4)).take mlN).length = mlN :=
                        List.length_take_of_le (by rw [List.length_drop, hL]; omega)
                      have hd2 : bufBs.drop (pos.toNat + 4) =
                          (bufBs.drop (pos.toNat + 4)).take mlN ++
                            bufBs.drop (pos.toNat + 4 + mlN) := by
                        have h := (List.take_append_drop mlN (bufBs.drop (pos.toNat + 4))).symm
                        rwa [List.drop_drop] at h
                      have hsp : bufBs = bufBs.take (pos.toNat + 4) ++
                          ((bufBs.drop (pos.toNat + 4)).take mlN ++
                            bufBs.drop (pos.toNat + 4 + mlN)) := by
                        rw [← hd2, List.take_append_drop]
                      conv => lhs; rw [hsp]
                      rw [Mem.At_append_sep _ _ bufPtr
                          (by rw [htk, List.length_append, hmd, List.length_drop, hL]; omega), htk,
                        Mem.At_append_sep _ _ (bufPtr + BitVec.ofNat 64 (pos.toNat + 4))
                          (by rw [hmd, List.length_drop, hL]; omega), hmd, sep_assoc]
                    have hmNst := hmL; rw [hSpNst] at hmNst
                    refine FC.Head.head_wpRoInd_call
                      (vs := (bufPtr + BitVec.ofNat 64 (pos.toNat + 4), BitVec.ofNat 64 mlN, ()))
                      ?_ (hValNst _ mL _ _ ⟨(bufBs.drop (pos.toNat + 4)).take mlN, _,
                        by rw [List.length_take_of_le (by rw [List.length_drop, hL]; omega),
                          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
                        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
                        by fperm hmNst, fun okN hlt13 _ => ?_⟩)
                    · dsimp only [vals, Arg.val]
                      refine Prod.ext ?_ (Prod.ext hmlBv rfl)
                      rw [BitVec.add_assoc]; apply congrArg (bufPtr + ·)
                      apply BitVec.eq_of_toNat_eq
                      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : pos.toNat + 4 < 2 ^ 64)]
                    clear hmNst
                    by_cases hOk0 : okN = 0#32
                    · subst hOk0
                      sym => fsteps; fcall! hEmit; fsteps; tactic =>
                        refine hFailDone 50#32 _ _ ‹_› ‹_› ‹_› ?_ (by framecalc)
                        intro hp0; subst hp0
                        refine ⟨fun _ hB => by simp [hB, hMt4] at hmtU,
                          fun _ _ _ _ _ _ hsrv => absurd hCli hsrv,
                          fun _ _ _ _ _ _ _ _ => rfl,
                          fun mt _ _ _ _ hB _ _ h4 => by
                            simp [hB, hMt4] at hmtU; exact absurd hmtU.symm h4⟩
                    · have hGe13 : 13 ≤ mlN := Classical.byContradiction fun hlt => by
                        have hlt' : (BitVec.ofNat 64 mlN).toNat < 13 := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                        exact hOk0 (hlt13 hlt')
                      have hNextSing : SingleOk (BitVec.ofNat 64 (pos.toNat + 4 + mlN)) hsL := by
                        refine ⟨fun h => absurd h hStepGt0, fun _ => ?_⟩
                        by_cases hp0 : pos = 0#64
                        · subst hp0; simp at hDrop3
                          refine ⟨fun _ hB => by simp [hB, hMt4] at hmtU,
                            fun _ hB => by simp [hB, hMt4] at hmtU,
                            fun b0 b1 b2 rest hB _ => by
                              rw [hB] at hDrop3; simp at hDrop3
                              rcases hDrop3 with ⟨rfl, rfl, rfl⟩; exact ⟨hCli, hGe13⟩,
                            fun mt _ _ _ _ hB _ => by
                              simp [hB, hMt4] at hmtU; exact Or.inr hmtU.symm⟩
                        · rcases hSingle.2 hp0 with ⟨_, h2, h3, h4⟩
                          refine ⟨fun _ hB => by
                              have : pos.toNat ≠ 0 := fun hz => hp0 (BitVec.eq_of_toNat_eq hz)
                              simp [hB] at hL; omega,
                            h2, h3, h4⟩
                      sym => fsteps; tactic =>
                        refine ih (plen.toNat - (pos.toNat + 4 + mlN))
                          (pos + 4#64 + (BitVec.ofNat 32 mlN).setWidth 64, needAck, ()) mL
                          (by omega) ⟨by rw [hNextPos, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega)]; omega,
                           by rw [hNextPos, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
                           hsL, hstL, hdL, hisL, by rw [hNextPos]; exact hNextSing, hmL⟩
              · have hMt4Ne : BitVec.setWidth 32 (bufBs[pos.toNat]'hposLt).toBitVec ≠ 4#32 :=
                  hmtU ▸ uint8_ne_zext32 hMt4 (by decide)
                sym => fsteps; fcall! hEmit; fsteps; tactic =>
                  refine hFailDone 10#32 _ _ ‹_› ‹_› ‹_› ?_ (by framecalc)
                  intro hp0; subst hp0
                  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
                    fun _ _ _ _ hB => by simp [hB] at hmtU; exact absurd hmtU hMt4,
                    fun _ _ _ _ _ _ _ _ _ => rfl⟩
/-- `bssl_tls13_app_recv_record` rejects dead or pre-DONE state (`-80`, zeroing `*out_len`),
matching `Spec.post_hs_dead_absorbing`. -/
public theorem bssl_tls13_app_recv_record_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr recPtr recLen outPtPtr outLenPtr oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (st : HandshakeSpecState) (ev : PostHandshakeEvent)
    (R : Mem 64 → Prop) (m : Mem 64) (hBad : hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32)
    (hm : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (st.hsState = .hsDead → PostHsRefines hs st →
        PostHsRefines hs (Spec.tls13PostHandshakeStep st ev)) →
      (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body
      (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m Q X := by
  have hRef : st.hsState = .hsDead → PostHsRefines hs st →
      PostHsRefines hs (Spec.tls13PostHandshakeStep st ev) := fun hd hr => by
    rwa [Spec.post_hs_dead_absorbing st ev hd]
  unfold Func.wpRoInd bssl_tls13_app_recv_record_body
  rcases hBad with hd | hst
  · have := (bv8_zext32_ne_zero _).mpr hd
    sym => fsteps <;> tactic => first | exact hRef | framecalc
  · sym => fsteps <;> tactic => first | exact hRef | framecalc

set_option maxHeartbeats 750000 in
/-- `bssl_tls13_app_recv_record` live (`DONE`) path refining `Spec.tls13PostHandshakeStep`:
- AEAD open error (`orc < 0`) fails closed with `-((-orc).setWidth 32)`
- Inner `Alert (21)` (`len ≤ 4`): copies to stack `abuf[4]`, zeroes `out_pt`, dispatches to
  `bssl_tls13_process_alert` (`close_notify → 0` refining `.appRecvCloseNotify`, peer fatal
  failing closed matching `.appRecvFatalAlert`)
- Inner `ApplicationData (23)`: rejects fragmented `hs_buf_len > 0` (`-10`), enforces empty-record
  cap `32`, and on non-empty data resets `key_update_count := 0` proving
  `PostHsRefines hs' (Spec.tls13PostHandshakeStep st (.appRecvData ptBs))`
- Inner `Handshake (22)` (direct `hs_buf = 0 ∨ hs_buf_cap = 0`): dispatches to `cw_handle_hs_ctrl`
  refining `.recvKeyUpdate` (cap `32` overflow `-10`), `.recvNewSessionTicket` (`< 13 → -50`), and
  unknown control messages (`-10`)
- Unknown inner `ctype ∉ {21, 22, 23}`: fails closed `-10` matching `.recvUnknownCtrl`. -/
public theorem bssl_tls13_app_recv_record_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hOpen : Γ.Has "bssl_tls_open_record" bsslOpenRecordSpec)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hAlert : Γ.Has "bssl_tls13_process_alert" bsslProcessAlertSpec)
    (hCtrl : Γ.Has "cw_handle_hs_ctrl" cwHandleHsCtrlSpec)
    (hsPtr recPtr recLen outPtPtr outLenPtr oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (st : HandshakeSpecState) (recBs : List UInt8) (outCap : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hDone : st.hsState = .done) (hRef : PostHsRefines hs st)
    (hnnHs : hsPtr ≠ 0#64) (hnnOL : outLenPtr ≠ 0#64)
    (hDirect : hs.hs_buf = 0#64 ∨ hs.hs_buf_cap = 0#64)
    (hKuMax : hs.key_update_count.toNat < 2 ^ 32 - 1)
    (hRecL : recBs.length = recLen.toNat) (hOutCapMax : outCap + 2 ^ 24 + 4 < 2 ^ 64)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
      cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ (orc : BitVec 64) (inCt : BitVec 8) (ptBs : List UInt8) (decLen : BitVec 64),
      (orc.toInt < 0 → ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 →
        hs'.last_alert = (-orc).setWidth 32 →
        (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
          cell64 outLenPtr decLen ⋆ R) m' → Q (-((-orc).setWidth 32), ()) m') ∧
      (¬ (orc.toInt < 0) →
        (inCt = 21#8 → decLen.toNat ≤ 4 ∧ ∀ (arc : BitVec 32) (hs' : SSL_HANDSHAKE) m',
          (arc ≠ -80#32 → ptBs = [1, 0] → arc = 0#32 ∧
            PostHsRefines hs' (Spec.tls13PostHandshakeStep st .appRecvCloseNotify)) →
          (arc ≠ -80#32 → ∀ d, ptBs = [2, d] → hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧
            (Spec.tls13PostHandshakeStep st (.appRecvFatalAlert d)).hsState = .hsDead) →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (arc, ()) m') ∧
        (inCt = 23#8 →
          (0 < hs.hs_buf_len.toNat → ∀ (hs' : SSL_HANDSHAKE) m',
            hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 10#32 →
            (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
              cell64 outLenPtr decLen ⋆ R) m' → Q (-10#32, ()) m') ∧
          (hs.hs_buf_len = 0#64 → decLen = 0#64 →
            let c' := hs.empty_record_count + 1#8
            if 32 < c'.toNat then
              ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 →
                hs'.last_alert = 10#32 →
                (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
                  cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'
            else ∀ (aead' : SSL_AEAD_CTX) m',
              (Eq (((hs.set_read_aead aead').set_empty_record_count c').At hsPtr) ⋆
                Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
                cell64 outLenPtr 0#64 ⋆ R) m' → Q (1#32, ()) m') ∧
          (hs.hs_buf_len = 0#64 → decLen ≠ 0#64 → ∀ (hs' : SSL_HANDSHAKE) m',
            hs'.key_update_count = 0#32 →
            PostHsRefines hs' (Spec.tls13PostHandshakeStep st (.appRecvData ptBs)) →
            (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
              cell64 outLenPtr decLen ⋆ R) m' → Q (1#32, ()) m')) ∧
        (inCt = 22#8 → ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (repLen : BitVec 64) m',
          (∀ req : UInt8, ptBs = [24, 0, 0, 1, req] → 32 ≤ st.keyUpdateCount →
            rc = -10#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = 10#32 ∧
            (∀ ks, st.ks = some ks →
              (Spec.tls13PostHandshakeStep st (.recvKeyUpdate 0)).hsState = .hsDead ∧
              (Spec.tls13PostHandshakeStep st (.recvKeyUpdate 0)).lastAlert =
                sslAdUnexpectedMessage)) →
          (∀ b0 b1 b2 rest, ptBs = 4 :: b0 :: b1 :: b2 :: rest →
            4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0 ≤ decLen.toNat → hs.is_server = 0#8 →
            (Spec.decodeU24BE [b0, b1, b2]).getD 0 < 13 →
            rc = -50#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = 50#32 ∧
            (Spec.tls13PostHandshakeStep st
              (.recvNewSessionTicket ((Spec.decodeU24BE [b0, b1, b2]).getD 0))).hsState =
                .hsDead) →
          (∀ mt b0 b1 b2 rest, ptBs = mt :: b0 :: b1 :: b2 :: rest →
            4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0 ≤ decLen.toNat → mt ≠ 24 → mt ≠ 4 →
            rc = -10#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = 10#32 ∧
            (Spec.tls13PostHandshakeStep st .recvUnknownCtrl).hsState = .hsDead) →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
            cell64 outLenPtr repLen ⋆ R) m' → Q (rc, ()) m') ∧
        (inCt ≠ 21#8 → inCt ≠ 23#8 → inCt ≠ 22#8 → ∀ (hs' : SSL_HANDSHAKE) m',
          hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 10#32 →
          (Spec.tls13PostHandshakeStep st .recvUnknownCtrl).hsState = .hsDead →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'))) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body
      (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m Q X := by
  obtain ⟨hd0, hst14⟩ := hRef.2.1 hDone
  unfold Func.wpRoInd bssl_tls13_app_recv_record_body
  sym => fsteps; ftactic =>
    rename_i ctPtr _ _ _ _ _ _ doneCt hdoneCt _ _ m1 hm1
    have hOpenPre : (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
        cell64 outLenPtr 0#64 ⋆ cell (t := i8) ctPtr 0#8 ⋆ R) m1 := by
      obtain ⟨m0, mC, hu, hd, hEq0, hC⟩ := sep_iff.mp hm1
      have h0 : (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
          cell64 outLenPtr 0#64 ⋆ R) m0 := by rw [← hEq0]; framecalc
      have := sep_iff.mpr ⟨m0, mC, hu, hd, h0, hC⟩; framecalc
    clear hm1
    sym => fsteps; ftactic =>
    refine wpRoInd_open_read_aead (hsPtr := hsPtr) (recPtr := recPtr) (outPtPtr := outPtPtr)
      (outLenPtr := outLenPtr) (outTypePtr := ctPtr) (oldLen := 0#64) (oldType := 0#8)
      (hs := hs) (recBs := recBs) (outCap := outCap) hOpen ?_ ?_ ?_ ?_ ?_ ?_ hOpenPre ?_
    · simpa [Arg.val] using hRecL
    · simp [Arg.val]
    · rfl
    · rfl
    · rfl
    · simp [Arg.val]
    intro orc aead' ptBs tailCap decLen inCt m2 hptL hsum hm2
    have hMergeOut : ∀ {bs : List UInt8} {P : Mem 64 → Prop} {mX : Mem 64},
        bs.length = decLen.toNat →
        (Eq (bs.At outPtPtr) ⋆ region (outPtPtr + decLen) tailCap ⋆ P) mX →
        (region outPtPtr outCap ⋆ P) mX := fun {bs P mX} hbsL hmX => by
      have hsp : region outPtPtr outCap =
          (region outPtPtr decLen.toNat ⋆ region (outPtPtr + decLen) tailCap) := by
        conv => lhs; rw [show outCap = decLen.toNat + tailCap by omega]
        simpa [show BitVec.ofNat 64 decLen.toNat = decLen from
          by apply BitVec.eq_of_toNat_eq; simp] using
          region_split (n1 := decLen.toNat) (n2 := tailCap) (by omega)
      rw [hsp]
      have h1 : (region outPtPtr decLen.toNat ⋆ (region (outPtPtr + decLen) tailCap ⋆ P)) mX :=
        sep_mono (fun _ hx => ⟨bs, hbsL, hx.symm⟩) (by fperm hmX : (Eq (bs.At outPtPtr) ⋆ _) mX)
      fperm h1
    have hExitCt : ∀ {rv : BitVec 32} {hsF : SSL_HANDSHAKE} {outLenF : BitVec 64} {mX : Mem 64},
        (cell (t := i8) ctPtr inCt ⋆ Eq (hsF.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
          region outPtPtr outCap ⋆ cell64 outLenPtr outLenF ⋆ R) mX →
        (∀ mF, (Eq (hsF.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
          cell64 outLenPtr outLenF ⋆ R) mF → Q (rv, ()) mF) →
        ∃ mF, (Eq mF ⋆ region ctPtr 1) mX ∧ Q (rv, ()) mF := fun {rv hsF outLenF mX} hmX hq => by
      obtain ⟨mF, hRF, hmF⟩ :=
        stackalloc_exit_u8 (by fperm hmX : (cell (t := i8) ctPtr inCt ⋆ _) mX)
      exact ⟨mF, hRF, hq mF (by fperm hmF)⟩
    by_cases hneg : orc.toInt < 0
    · have hslt : BitVec.slt orc 0#64 = true := by simp [BitVec.slt, hneg]
      sym => fsteps; fcall! hEmit; fsteps; tactic =>
        have hM := hMergeOut hptL (by fperm hm)
        exact hExitCt (hsF := _) (outLenF := decLen) (by fperm hM)
          fun mF hmF => (hQ orc inCt ptBs decLen).1 hneg _ mF ‹_› ‹_› ‹_› hmF
    · have hslt : BitVec.slt orc 0#64 = false := by simp [BitVec.slt, hneg]
      have hQok := (hQ orc inCt ptBs decLen).2 hneg
      by_cases hct21 : inCt = 21#8
      · subst hct21
        rcases hQok.1 rfl with ⟨hAlLe4, hQAl⟩
        have hDoAlert : ∀ {Q_a : Post [i32]} {X_a : XPost} {k : Tup Val [i32] → Expr Val Cont [i32]}
            (abPtr : BitVec 64) (abC : List UInt8) (mZ : Mem 64),
            abC.length = 4 → abC.take decLen.toNat = ptBs →
            (Eq ((hs.set_read_aead aead').At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
              region outPtPtr outCap ⋆ Eq (abC.At abPtr) ⋆ cell64 outLenPtr 0#64 ⋆
              cell (t := i8) ctPtr 21#8 ⋆ R) mZ →
            (∀ (arc : BitVec 32) (hs2 : SSL_HANDSHAKE) m3,
              (Eq (abC.At abPtr) ⋆ (cell (t := i8) ctPtr 21#8 ⋆ Eq (hs2.At hsPtr) ⋆
                Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
                cell64 outLenPtr 0#64 ⋆ R)) m3 →
              (∀ mF, (Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
                cell64 outLenPtr 0#64 ⋆ R) mF → Q (arc, ()) mF) →
              wpRoInd ro Γ Ψ Q_a X_a (k (arc, ())) m3) →
            wpRoInd ro Γ Ψ Q_a X_a
              (.call "bssl_tls13_process_alert" (as := [i64, i64, i64, i64, i64, i8]) (bs := [i32])
                (Arg.var hsPtr, Arg.var (abPtr + BitVec.signExtend 64 (0 : BitVec 32)),
                  Arg.var decLen, Arg.var outPtPtr, Arg.var outLenPtr,
                  Arg.var (BitVec.setWidth 8 0#32), ()) k) mZ := by
          intro Q_a X_a k abPtr abC mZ habCL hAbTake hmZ hk
          have hSpAb : Eq (abC.At abPtr) =
              (Eq (ptBs.At abPtr) ⋆ Eq ((abC.drop decLen.toNat).At (abPtr + decLen))) := by
            conv => lhs; rw [← List.take_append_drop decLen.toNat abC, hAbTake]
            rw [Mem.At_append_sep _ _ abPtr
              (by simp [hptL, List.length_drop, habCL]; omega), hptL]
            simp [show BitVec.ofNat 64 decLen.toNat = decLen from
              by apply BitVec.eq_of_toNat_eq; simp]
          have hmZs : (Eq ((hs.set_read_aead aead').At hsPtr) ⋆ Eq (ptBs.At abPtr) ⋆
              cell64 outLenPtr 0#64 ⋆ (Eq ((abC.drop decLen.toNat).At (abPtr + decLen)) ⋆
                Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
                cell (t := i8) ctPtr 21#8 ⋆ R)) mZ := by rw [hSpAb] at hmZ; fperm hmZ
          by_cases hAb0 : abPtr = 0#64
          · refine FC.Head.head_wpRoInd_call
              (vs := (hsPtr, abPtr, decLen, outPtPtr, outLenPtr, 0#8, ()))
              (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
              (hAlert _ mZ _ _ ⟨hs.set_read_aead aead', ptBs, 0#64, _, hptL,
                by simp only [hnnOL, ↓reduceIte]; exact hmZs, ?_⟩)
            simp only [hAb0, or_true, hnnOL, ↓reduceIte]; intro m3 hm3
            have hm3' : (Eq (abC.At abPtr) ⋆ (cell (t := i8) ctPtr 21#8 ⋆
                Eq ((hs.set_read_aead aead').At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                region outPtPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R)) m3 := by
              rw [hAb0] at hSpAb ⊢; rw [hSpAb]; fperm hm3
            exact hk (-80#32) (hs.set_read_aead aead') m3 hm3' fun mF hmF =>
              hQAl (-80#32) _ mF (fun h => absurd rfl h) (fun h => absurd rfl h) hmF
          · refine wpRoInd_call_process_alert (alertBs := ptBs) hAlert hnnHs hAb0 hnnOL
              ?_ rfl (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl rfl hmZs ?_
            · simpa [Arg.val] using hptL
            intro arc hs2 m3 _ hcn hfat hm3
            have hm3' : (Eq (abC.At abPtr) ⋆ (cell (t := i8) ctPtr 21#8 ⋆ Eq (hs2.At hsPtr) ⋆
                Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
                cell64 outLenPtr 0#64 ⋆ R)) m3 := by rw [hSpAb]; fperm hm3
            exact hk arc hs2 m3 hm3' fun mF hmF =>
              hQAl arc hs2 mF
                (fun _ h => let ⟨h0, heq⟩ := hcn h; ⟨h0, by
                  rw [heq]; simpa [Spec.tls13PostHandshakeStep, hDone, PostHsRefines,
                    SSL_HANDSHAKE.set_read_aead] using hRef⟩)
                (fun _ d h => let ⟨hs_, hd_, _, _⟩ := hfat d h; ⟨hs_, hd_, by
                  simp [Spec.tls13PostHandshakeStep, hDone, Spec.failClosed]⟩) hmF
        by_cases hPos : 0 < decLen.toNat
        · have : 0#64 < decLen := by rw [BitVec.lt_def]; simp; exact hPos
          have : ¬ (4#64 < decLen) := by rw [BitVec.lt_def]; simp; omega
          sym => fsteps; ftactic =>
            rename_i abPtr _ _ _ _ _ _ _ _ mA hmA _
            let abRaw : List UInt8 := Int.toBytes 4 (0#32).toInt
            have habL : abRaw.length = 4 := Int.toBytes_length 4 (0#32).toInt
            have hmA' : (Eq ((hs.set_read_aead aead').At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                Eq (ptBs.At outPtPtr) ⋆ region (outPtPtr + decLen) tailCap ⋆
                Eq (abRaw.At abPtr) ⋆ cell64 outLenPtr decLen ⋆
                cell (t := i8) ctPtr 21#8 ⋆ R) mA := by
              obtain ⟨m2', mAb, hu, hd, hEq2, hAb⟩ := sep_iff.mp hmA
              have hm2' : (Eq ((hs.set_read_aead aead').At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                  Eq (ptBs.At outPtPtr) ⋆ region (outPtPtr + decLen) tailCap ⋆
                  cell64 outLenPtr decLen ⋆ cell (t := i8) ctPtr 21#8 ⋆ R) m2' :=
                hEq2 ▸ hm2
              have h1 := sep_iff.mpr ⟨m2', mAb, hu, hd, hm2', hAb⟩
              dsimp only [bytes] at h1; fperm h1
            have hF := sep_slice_focus abPtr abRaw 4 0 decLen.toNat
              (Eq ((hs.set_read_aead aead').At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                Eq (ptBs.At outPtPtr) ⋆ region (outPtPtr + decLen) tailCap ⋆
                cell64 outLenPtr decLen ⋆ cell (t := i8) ctPtr 21#8 ⋆ R)
              mA habL (by omega) (by decide) (by fperm hmA')
            have hFreg := sep_mono (P' := region (abPtr + BitVec.ofNat 64 0) decLen.toNat)
              (fun _ h => ⟨_, List.length_take_of_le (by rw [List.length_drop, habL]; omega),
                h.symm⟩) hF
            rw [BitVec.add_zero] at hFreg
            refine FC.Head.head_wpRoInd_call (vs := (abPtr, outPtPtr, decLen, ()))
              (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
              (hMemcpy (abPtr, outPtPtr, decLen, ()) mA _ _
                ⟨ptBs, _, hptL, by fperm hFreg, fun mC hmC => ?_⟩)
            let abC := abRaw.take 0 ++ ptBs ++ abRaw.drop (0 + decLen.toNat)
            have habCL : abC.length = 4 :=
              slice_update_len abRaw ptBs 4 0 decLen.toNat habL hptL (by omega)
            have hAbTake : abC.take decLen.toNat = ptBs := by simp [abC, List.take_left' hptL]
            have hmC' : (Eq ((hs.set_read_aead aead').At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                Eq (ptBs.At outPtPtr) ⋆ region (outPtPtr + decLen) tailCap ⋆
                Eq (abC.At abPtr) ⋆ cell64 outLenPtr decLen ⋆
                cell (t := i8) ctPtr 21#8 ⋆ R) mC := by
              have hu := slice_unfocus abPtr abRaw ptBs 4 0 decLen.toNat
                (Eq (ptBs.At outPtPtr) ⋆ Eq ((hs.set_read_aead aead').At hsPtr) ⋆
                  Eq (recBs.At recPtr) ⋆ region (outPtPtr + decLen) tailCap ⋆
                  cell64 outLenPtr decLen ⋆ cell (t := i8) ctPtr 21#8 ⋆ R)
                mC habL hptL (by omega) (by decide)
                (by rw [BitVec.add_zero]; fperm hmC)
              fperm hu
            clear hmC hmA' hmA hFreg hF
            sym => fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call (vs := (outPtPtr, decLen, ()))
                (by simp [vals, Arg.val])
                (hMemzero _ mC _ _ ⟨_, by fperm (sep_mono (P' := region outPtPtr decLen.toNat)
                  (fun _ hx => ⟨ptBs, hptL, hx.symm⟩)
                  (by fperm hmC' : (Eq (ptBs.At outPtPtr) ⋆ _) mC)), fun mZ hmZ => ?_⟩)
              have hmZ' :=
                hMergeOut (bs := List.replicate decLen.toNat 0) (by simp) (by fperm hmZ)
              clear hmZ hmC'
              sym => fsteps; ftactic =>
                rename_i mZ0 hmZ0
                refine hDoAlert abPtr abC mZ0 habCL hAbTake (by framecalc)
                  fun arc hs2 m3 hm3' hqa => ?_
                sym => fsteps; ftactic =>
                  obtain ⟨mAb', hRAb, hmAb'⟩ := stackalloc_exit habCL hm3'
                  refine ⟨mAb', hRAb, ?_⟩
                  sym => fsteps; tactic =>
                    exact hExitCt (hsF := hs2) (outLenF := 0#64) hmAb' hqa
        · have hdl0 : decLen = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
          subst hdl0; have hpt0 : ptBs = [] := List.eq_nil_of_length_eq_zero hptL
          subst hpt0
          sym => fsteps; ftactic =>
            rename_i abPtr _ _ _ _ _ _ _ _ mA hmA _
            let abRaw : List UInt8 := Int.toBytes 4 (0#32).toInt
            have habL : abRaw.length = 4 := Int.toBytes_length 4 (0#32).toInt
            have hmA' : (Eq ((hs.set_read_aead aead').At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                region outPtPtr outCap ⋆ Eq (abRaw.At abPtr) ⋆ cell64 outLenPtr 0#64 ⋆
                cell (t := i8) ctPtr 21#8 ⋆ R) mA := by
              obtain ⟨m2', mAb, hu, hd, hEq2, hAb⟩ := sep_iff.mp hmA
              have h2m := hMergeOut hptL (by fperm hm2)
              have h1 := sep_iff.mpr ⟨m2', mAb, hu, hd, hEq2 ▸ h2m, hAb⟩
              dsimp only [bytes] at h1; fperm h1
            clear hmA
            sym => fsteps; ftactic =>
              rename_i mZ0 hmZ0
              refine hDoAlert abPtr abRaw mZ0 habL rfl (by framecalc)
                fun arc hs2 m3 hm3' hqa => ?_
              sym => fsteps; ftactic =>
                obtain ⟨mAb', hRAb, hmAb'⟩ := stackalloc_exit habL hm3'
                refine ⟨mAb', hRAb, ?_⟩
                sym => fsteps; tactic =>
                  exact hExitCt (hsF := hs2) (outLenF := 0#64) hmAb' hqa
      · have hct21_32 : inCt.setWidth 32 ≠ 21#32 := fun h => hct21 (by
          apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
          rwa [bv_zext_toNat (by decide : 8 ≤ 32)] at this)
        by_cases hct23 : inCt = 23#8
        · subst hct23
          have hQ23 := hQok.2.1 rfl
          by_cases hFrag : 0 < hs.hs_buf_len.toNat
          · have : 0#64 < hs.hs_buf_len := by rw [BitVec.lt_def]; simp; exact hFrag
            sym => fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call (vs := (outPtPtr, decLen, ()))
                (by simp [vals, Arg.val])
                (hMemzero _ m2 _ _ ⟨_, by fperm (sep_mono (P' := region outPtPtr decLen.toNat)
                  (fun _ hx => ⟨ptBs, hptL, hx.symm⟩)
                  (by fperm hm2 : (Eq (ptBs.At outPtPtr) ⋆ _) m2)), fun m3 hm3 => ?_⟩)
              have hm3' := hMergeOut (bs := List.replicate decLen.toNat 0) (by simp) (by fperm hm3)
              clear hm3
              sym => fsteps; fcall! hEmit; fsteps; tactic =>
                exact hExitCt (hsF := _) (outLenF := decLen) (by framecalc)
                  fun mF hmF => hQ23.1 hFrag _ mF ‹_› ‹_› ‹_› hmF
          · have hFrag0 : hs.hs_buf_len = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
            by_cases hdl0 : decLen = 0#64
            · subst hdl0
              have hQ0 := hQ23.2.1 hFrag0 rfl
              by_cases hcnt : 32 < (hs.empty_record_count + 1#8).toNat
              · rw [ite_eq_left hcnt] at hQ0
                have hgt32 : 32#32 <
                    ((hs.empty_record_count.setWidth 32 + 1#32).setWidth 8).setWidth 32 := by
                  rw [bv_u8_add1_eq, BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
                  simp; exact hcnt
                sym => fsteps; fcall! hEmit; fsteps; tactic =>
                  have hM := hMergeOut hptL (by fperm hm)
                  exact hExitCt (hsF := _) (outLenF := 0#64) (by fperm hM)
                    fun mF hmF => hQ0 _ mF ‹_› ‹_› ‹_› hmF
              · rw [ite_eq_right hcnt] at hQ0
                have hle32 : ¬ (32#32 <
                    ((hs.empty_record_count.setWidth 32 + 1#32).setWidth 8).setWidth 32) := by
                  rw [bv_u8_add1_eq, BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
                  simpa using hcnt
                sym => fsteps; tactic =>
                  rename_i hmLast
                  rw [bv_u8_add1_eq] at hmLast
                  have hM := hMergeOut hptL (by fperm hmLast)
                  exact hExitCt (hsF := (hs.set_read_aead aead').set_empty_record_count
                      (hs.empty_record_count + 1#8)) (outLenF := 0#64) (by fperm hM)
                    fun mF hmF => hQ0 aead' mF hmF
            · sym => fsteps; tactic =>
                let hs' := (((hs.set_read_aead aead').set_empty_record_count
                  0#8).set_warning_alert_count 0#8).set_key_update_count 0#32
                have hRef' :
                    PostHsRefines hs' (Spec.tls13PostHandshakeStep st (.appRecvData ptBs)) := by
                  simp only [Spec.tls13PostHandshakeStep, hDone, PostHsRefines, hs',
                    SSL_HANDSHAKE.set_read_aead, SSL_HANDSHAKE.set_empty_record_count,
                    SSL_HANDSHAKE.set_warning_alert_count,
                    SSL_HANDSHAKE.set_key_update_count] at hRef ⊢
                  refine ⟨?_, fun _ => ⟨hd0, hst14⟩, rfl, fun h => by cases h⟩
                  refine ⟨fun h => (by cases h), fun h => ?_⟩
                  rcases h with h | h
                  · exact absurd hd0 h
                  · change hs.state = 255#32 at h; rw [hst14] at h; exact absurd h (by decide)
                rename_i hmLast
                have hM := hMergeOut hptL (by fperm hmLast)
                exact hExitCt (hsF := hs') (outLenF := decLen) (by fperm hM)
                  fun mF hmF => hQ23.2.2 hFrag0 hdl0 hs' mF rfl hRef' hmF
        · have hct23_32 : inCt.setWidth 32 ≠ 23#32 := fun h => hct23 (by
            apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
            rwa [bv_zext_toNat (by decide : 8 ≤ 32)] at this)
          by_cases hct22 : inCt = 22#8
          · subst hct22
            let hsC := ((hs.set_read_aead aead').set_empty_record_count
              0#8).set_warning_alert_count 0#8
            have hDoCtrl : ∀ {Q_c : Post [i32]} {X_c : XPost}
                {k : Tup Val [i32] → Expr Val Cont [i32]} mC,
                (Eq (hsC.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ Eq (ptBs.At outPtPtr) ⋆
                  region (outPtPtr + decLen) tailCap ⋆ cell64 outLenPtr 0#64 ⋆
                  cell (t := i8) ctPtr 22#8 ⋆ R) mC →
                (∀ (rc : BitVec 32) (hs2 : SSL_HANDSHAKE) (repLen : BitVec 64) m3,
                  (cell (t := i8) ctPtr 22#8 ⋆ Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                    region outPtPtr outCap ⋆ cell64 outLenPtr repLen ⋆ R) m3 →
                  (∀ mF, (Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
                    cell64 outLenPtr repLen ⋆ R) mF → Q (rc, ()) mF) →
                  wpRoInd ro Γ Ψ Q_c X_c (k (rc, ())) m3) →
                wpRoInd ro Γ Ψ Q_c X_c
                  (.call "cw_handle_hs_ctrl" (as := [i64, i64, i64, i64]) (bs := [i32])
                    (Arg.var hsPtr, Arg.var outPtPtr, Arg.var decLen, Arg.var outLenPtr, ())
                    k) mC := fun mC hmC hk => by
              refine FC.Head.head_wpRoInd_call (vs := (hsPtr, outPtPtr, decLen, outLenPtr, ()))
                (by simp [vals, Arg.val])
                (hCtrl (hsPtr, outPtPtr, decLen, outLenPtr, ()) mC _ _
                  ⟨hsC, ptBs, 0#64, _, hptL, by omega, hd0, hst14, hKuMax,
                  by fperm hmC, fun rc hs2 repLen m3 _ hKuOvf _ _ hNstBad hUnk hm3 => ?_⟩)
              have hm3' : (cell (t := i8) ctPtr 22#8 ⋆ Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                  region outPtPtr outCap ⋆ cell64 outLenPtr repLen ⋆ R) m3 := by
                have hsp : region outPtPtr outCap =
                    (region outPtPtr decLen.toNat ⋆ region (outPtPtr + decLen) tailCap) := by
                  conv => lhs; rw [show outCap = decLen.toNat + tailCap by omega]
                  simpa [show BitVec.ofNat 64 decLen.toNat = decLen from
                    by apply BitVec.eq_of_toNat_eq; simp] using
                    region_split (n1 := decLen.toNat) (n2 := tailCap) (by omega)
                rw [hsp]; fperm hm3
              exact hk rc hs2 repLen m3 hm3' fun mF hmF =>
                hQok.2.2.1 rfl rc hs2 repLen mF
                  (fun req hB h32 =>
                    let ⟨a, b, c, d⟩ := hKuOvf req hB (by
                      dsimp only [hsC, SSL_HANDSHAKE.set_read_aead,
                        SSL_HANDSHAKE.set_empty_record_count,
                        SSL_HANDSHAKE.set_warning_alert_count]
                      rw [hRef.2.2.1]; exact h32)
                    ⟨a, b, c, d, fun ks hks =>
                      Spec.post_hs_ku_overflow_fail_closed st ks hDone hks h32⟩)
                  (fun b0 b1 b2 rest hB hfit hcli hlt13 =>
                    let ⟨a, b, c, d⟩ := hNstBad b0 b1 b2 rest hB hfit hcli hlt13
                    ⟨a, b, c, d, by
                      simp [Spec.tls13PostHandshakeStep, hDone, hlt13, Spec.failClosed]⟩)
                  (fun mt b0 b1 b2 rest hB hfit h24 h4 =>
                    let ⟨a, b, c, d⟩ := hUnk mt b0 b1 b2 rest hB hfit h24 h4
                    ⟨a, b, c, d, by simp [Spec.tls13PostHandshakeStep, hDone, Spec.failClosed]⟩)
                  hmF
            by_cases hbuf0 : hs.hs_buf = 0#64
            · sym => fsteps; ftactic =>
                rename_i mC hmC
                refine hDoCtrl mC (by fperm hmC) fun rc hs2 repLen m3 hm3' hqc => ?_
                sym => fsteps; tactic => exact hExitCt (hsF := hs2) (outLenF := repLen) hm3' hqc
            · have hcap0 : hs.hs_buf_cap = 0#64 :=
                hDirect.resolve_left hbuf0
              sym => fsteps; ftactic =>
                rename_i mC hmC _
                refine hDoCtrl mC (by fperm hmC) fun rc hs2 repLen m3 hm3' hqc => ?_
                sym => fsteps; tactic => exact hExitCt (hsF := hs2) (outLenF := repLen) hm3' hqc
          · have hct22_32 : inCt.setWidth 32 ≠ 22#32 := fun h => hct22 (by
              apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
              rwa [bv_zext_toNat (by decide : 8 ≤ 32)] at this)
            sym => fsteps; fcall! hEmit; fsteps; tactic =>
              have hM := hMergeOut hptL (by fperm hm)
              exact hExitCt (hsF := _) (outLenF := 0#64) (by fperm hM)
                fun mF hmF => hQok.2.2.2 hct21 hct23 hct22 _ mF ‹_› ‹_› ‹_›
                  (by simp [Spec.tls13PostHandshakeStep, hDone, Spec.failClosed]) hmF

/-! ## 2. Concrete Non-Vacuous Witnesses & `#assert_std3` Kernel Axiom Audits -/

/-- Non-vacuous witness: `cw_read_u16` decodes big-endian `[0x13, 0x01]` as `0x1301#16`. -/
public theorem cw_read_u16_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    Func.wpRoInd ro Γ Ψ cw_read_u16_body (0x20000#64, ())
      (([0x13, 0x01] : List UInt8).At 0x20000#64)
      (fun r m' => r.1 = 0x1301#16 ∧ m' = ([0x13, 0x01] : List UInt8).At 0x20000#64)
      (fun _ _ _ _ => False) :=
  cw_read_u16_wp ro Γ Ψ _ _ _ _ ⟨0x13, 0x01, [], emp, by rw [sep_emp], by decide, ⟨rfl, rfl⟩⟩

/-- Non-vacuous witness: `cw_is_flight_boundary` flags `READ_SERVER_HELLO → READ_EE` (`0 → 3`)
and `READ_SERVER_FINISHED → DONE` (`7 → 14`) as flight boundaries (`1#8`). -/
public theorem cw_is_flight_boundary_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    Func.wpRoInd ro Γ Ψ cw_is_flight_boundary_body (0#32, 3#32, ()) ∅
      (fun r m' => r.1 = 1#8 ∧ m' = ∅) (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ cw_is_flight_boundary_body (7#32, 14#32, ()) ∅
      (fun r m' => r.1 = 1#8 ∧ m' = ∅) (fun _ _ _ _ => False) :=
  ⟨cw_is_flight_boundary_wp ro Γ Ψ _ _ _ _ ⟨rfl, rfl⟩,
   cw_is_flight_boundary_wp ro Γ Ψ _ _ _ _ ⟨rfl, rfl⟩⟩

/-- Non-vacuous witness: `bssl_tls13_set_sni` copies `"a"` (`[0x61]`, `len = 1`) into `hs->sni`,
sets `sni_len = 1#8`, and sets `BSSL_EXT_BIT_SNI`. -/
public theorem bssl_tls13_set_sni_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec) (hs : SSL_HANDSHAKE) (m : Mem 64)
    (hm : (Eq (hs.At 0x10000#64) ⋆ Eq (([0x61] : List UInt8).At 0x20000#64)) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_set_sni_body (0x10000#64, 0x20000#64, 1#64, ()) m
      (fun r m' => r.1 = 1#32 ∧ ∃ hs' : SSL_HANDSHAKE, hs'.sni_len = 1#8 ∧
        hs'.ch_exts_sent_mask = hs.ch_exts_sent_mask ||| 1#16 ∧
        (Eq (hs'.At 0x10000#64) ⋆ Eq (([0x61] : List UInt8).At 0x20000#64)) m')
      (fun _ _ _ _ => False) := by
  refine bssl_tls13_set_sni_wp ro Γ Ψ hMemcpy 0x10000#64 0x20000#64 1#64 hs [0x61] emp m rfl
    (by rw [sep_emp]; exact hm) _ _ ?_
  rw [ite_eq_right (by decide)]
  intro hs' m' hlen hmask _ hm'
  exact ⟨rfl, hs', hlen, hmask, by simpa [sep_emp] using hm'⟩

/-- Non-vacuous witness: `bssl_tls13_set_alpn` accepts RFC 7301 wire-list `"\x02h2"`
(`[2, 0x68, 0x32]`) and sets `alpn_len = 3#8` and `BSSL_EXT_BIT_ALPN`. -/
public theorem bssl_tls13_set_alpn_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec) (hs : SSL_HANDSHAKE) (m : Mem 64)
    (hm : (Eq (hs.At 0x10000#64) ⋆ Eq (([2, 0x68, 0x32] : List UInt8).At 0x20000#64)) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_set_alpn_body (0x10000#64, 0x20000#64, 3#64, ()) m
      (fun r m' => r.1 = 1#32 ∧ ∃ hs' : SSL_HANDSHAKE, hs'.alpn_len = 3#8 ∧
        hs'.ch_exts_sent_mask = hs.ch_exts_sent_mask ||| 8#16 ∧
        (Eq (hs'.At 0x10000#64) ⋆ Eq (([2, 0x68, 0x32] : List UInt8).At 0x20000#64)) m')
      (fun _ _ _ _ => False) := by
  refine bssl_tls13_set_alpn_wp ro Γ Ψ hMemcpy 0x10000#64 0x20000#64 3#64 hs [2, 0x68, 0x32] emp m
    rfl (by rw [sep_emp]; exact hm) _ _ ?_
  have hval : validAlpnList [2, 0x68, 0x32] = true := by decide
  rw [ite_eq_right (by simp [hval])]
  intro hs' m' hlen hmask _ hm'
  exact ⟨rfl, hs', hlen, hmask, by simpa [sep_emp] using hm'⟩

/-- Non-vacuous witness: `bssl_tls13_process_alert` returns `0#32` on `close_notify` `[1, 0]`
without closing `hs`. -/
public theorem bssl_tls13_process_alert_close_notify_nonvacuous (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv) (hFail : Γ.Has "bssl_tls13_fail_closed" bsslFailClosedSpec)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec) (hs : SSL_HANDSHAKE) (m : Mem 64)
    (hm : (Eq (hs.At 0x10000#64) ⋆ Eq (([1, 0] : List UInt8).At 0x20000#64) ⋆
      cell64 0x30000#64 9#64) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_process_alert_body
      (0x10000#64, 0x20000#64, 2#64, 0x40000#64, 0x30000#64, 0#8, ()) m
      (fun r m' => r.1 = 0#32 ∧ (Eq (hs.At 0x10000#64) ⋆
        Eq (([1, 0] : List UInt8).At 0x20000#64) ⋆ cell64 0x30000#64 0#64) m')
      (fun _ _ _ _ => False) := by
  refine bssl_tls13_process_alert_wp ro Γ Ψ hFail hEmit _ _ _ _
    ⟨hs, [1, 0], 9#64, emp, rfl, by simp only [sep_emp]; exact hm, ?_⟩
  simp only [show ¬ (0x10000#64 = 0#64 ∨ 0x20000#64 = 0#64) by decide,
    show ¬ (2#64 ≠ 2#64) by decide, ↓reduceIte, sep_emp]
  intro m' hm'; exact ⟨trivial, hm'⟩

/-- Non-vacuous witness: `bssl_tls13_app_send_record` and `bssl_tls13_app_recv_record` fail
closed with `-80#32` and zero `*out_len` on dead state (`dead = 1#8`). -/
public theorem bssl_tls13_app_dead_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hs : SSL_HANDSHAKE) (st : HandshakeSpecState) (hdead : hs.dead = 1#8) (m : Mem 64)
    (hm : (Eq (hs.At 0x10000#64) ⋆ cell64 0x30000#64 42#64) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_send_record_body
      (0x10000#64, 0x20000#64, 4#64, 0x40000#64, 0x30000#64, ()) m
      (fun r m' => r.1 = -80#32 ∧ (Eq (hs.At 0x10000#64) ⋆ cell64 0x30000#64 0#64) m')
      (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_recv_record_body
      (0x10000#64, 0x20000#64, 4#64, 0x40000#64, 0x30000#64, ()) m
      (fun r m' => r.1 = -80#32 ∧ (Eq (hs.At 0x10000#64) ⋆ cell64 0x30000#64 0#64) m')
      (fun _ _ _ _ => False) :=
  ⟨bssl_tls13_app_send_record_dead_wp ro Γ Ψ 0x10000#64 0x20000#64 4#64 0x40000#64 0x30000#64
      42#64 hs st [] emp m (Or.inl (by simp [hdead])) (by rw [sep_emp]; exact hm) _ _
      (fun _ _ hm' => ⟨rfl, by simpa [sep_emp] using hm'⟩),
   bssl_tls13_app_recv_record_dead_wp ro Γ Ψ 0x10000#64 0x20000#64 4#64 0x40000#64 0x30000#64
      42#64 hs st .appRecvCloseNotify emp m (Or.inl (by simp [hdead])) (by rw [sep_emp]; exact hm)
      _ _ (fun _ _ hm' => ⟨rfl, by simpa [sep_emp] using hm'⟩)⟩

/-- Non-vacuous witness: `bssl_tls13_send_key_update` rejects invalid `req_upd = 2` with
`-47#32` (`ILLEGAL_PARAMETER`), refining `Spec.post_hs_ku_bad_req_illegal_param`. -/
public theorem bssl_tls13_send_key_update_bad_req_nonvacuous (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hSeal : Γ.Has "bssl_tls_seal_record" bsslSealRecordSpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCwFail : Γ.Has "cw_fail" cwFailSpec)
    (hRot : Γ.Has "bssl_tls13_rotate_traffic_key" bsslRotateTrafficKeySpec)
    (hs : SSL_HANDSHAKE) (st : HandshakeSpecState)
    (hDone : st.hsState = .done) (hRef : PostHsRefines hs st) (m : Mem 64)
    (hm : (Eq (hs.At 0x10000#64) ⋆ region 0x40000#64 64 ⋆ cell64 0x30000#64 7#64) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_send_key_update_body
      (0x10000#64, 2#8, 0x40000#64, 0x30000#64, ()) m
      (fun r m' => r.1 = -47#32 ∧ ∃ hs' : SSL_HANDSHAKE,
        hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert.toNat = 47 ∧
        (Eq (hs'.At 0x10000#64) ⋆ region 0x40000#64 64 ⋆ cell64 0x30000#64 0#64) m')
      (fun _ _ _ _ => False) := by
  refine bssl_tls13_send_key_update_bad_req_refines ro Γ Ψ hEmit hSeal hMemzero hCwFail hRot
    0x10000#64 0x40000#64 0x30000#64 7#64 2 hs st 64 emp m hDone hRef (by decide)
    (by rw [sep_emp]; exact hm) _ _ ?_
  intro st' hs' m' _ hst hd hla hm'
  have hstAl : (Spec.tls13PostHandshakeStep st (.sendKeyUpdate 2)).lastAlert =
      sslAdIllegalParameter := (Spec.post_hs_ku_bad_req_illegal_param st 2 hDone (by decide)).2
  exact ⟨rfl, hs', hst, hd, by rw [hla, hstAl]; rfl, by simpa [sep_emp] using hm'⟩

#assert_std3 bssl_tls13_app_send_record_dead_wp
#assert_std3 bssl_tls13_app_send_record_ok_wp
#assert_std3 bssl_tls13_send_key_update_wp
#assert_std3 bssl_tls13_send_key_update_bad_req_refines
#assert_std3 cw_validate_nst_short_wp
#assert_std3 cw_handle_hs_ctrl_wp
#assert_std3 bssl_tls13_app_recv_record_dead_wp
#assert_std3 bssl_tls13_app_recv_record_wp
#assert_std3 cw_read_u16_nonvacuous
#assert_std3 cw_is_flight_boundary_nonvacuous
#assert_std3 bssl_tls13_set_sni_nonvacuous
#assert_std3 bssl_tls13_set_alpn_nonvacuous
#assert_std3 bssl_tls13_process_alert_close_notify_nonvacuous
#assert_std3 bssl_tls13_app_dead_nonvacuous
#assert_std3 bssl_tls13_send_key_update_bad_req_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.Proofs.WireAppRecv
