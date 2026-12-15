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
# FrameCalc V2.9 Verification of `BoringSsl.WireTransport` (Part 2: Record & Post-Handshake)

Architecture-free (`0` ISA imports, `<= std3`, `framecalc.check true`) functional & security
proofs building on `Proofs.WireTransport`:
1. Client record receiver (`bssl_tls13_client_recv_record_{dead,ccs,plain,enc}_wp`) and streaming
   byte-accumulator (`bssl_tls13_client_feed_bytes_{dead,wp}`).
2. Shared record/alert call helpers exported to `Proofs.WireAppRecv` (which proves
   post-handshake `app_{send,recv}_record`, `send_key_update`, `cw_handle_hs_ctrl`,
   `Spec.tls13PostHandshakeStep` refinement, and concrete `*_nonvacuous` witnesses).
3. `#assert_std3` kernel axiom audits on every exported theorem.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.WireApp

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
open scoped LeanQbe.T.FC

local macro "ro_step_grp" : grind =>
  `(grind| repeat ((ftactic => fail_if_success (with_reducible apply is_wpRoInd_group)); fstep))

public section

/-! ## 1. Client Record Receiver (`dead`, `ccs`, `plain`, `enc`) & Streaming `feed_bytes` -/

@[expose] public def cwEnsureHsBufSpec : Spec [i64, i64, i64] [] :=
  fun (hsPtr, ptBufOutPtr, ptCapOutPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (oldBuf oldCap : BitVec 64) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ cell64 ptBufOutPtr oldBuf ⋆ cell64 ptCapOutPtr oldCap ⋆ R) m ∧
      ∀ (hs' : SSL_HANDSHAKE) (ptBuf ptCap : BitVec 64) m',
        (∃ b c, hs' = (hs.set_hs_buf b).set_hs_buf_cap c) →
        (Eq (hs'.At hsPtr) ⋆ cell64 ptBufOutPtr ptBuf ⋆ cell64 ptCapOutPtr ptCap ⋆ R) m' →
        Q () m'

@[expose] public def cwRunHsMsgsSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, hsBytesPtr, hsLen, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bs : List UInt8) (outCap : Nat) (oldOutLen : BitVec 64)
      (R : Mem 64 → Prop), bs.length = hsLen.toNat ∧
      (Eq (hs.At hsPtr) ⋆ Eq (bs.At hsBytesPtr) ⋆ region outPtr outCap ⋆
        cell64 outLenPtr oldOutLen ⋆ R) m ∧
      ∀ (mrc : BitVec 32) (hs' : SSL_HANDSHAKE) (outLen' : BitVec 64) m',
        (hs.state ≠ 0#32 ∧ hs.state ≠ 2#32 → hs'.state ≠ 2#32) →
        (Eq (hs'.At hsPtr) ⋆ Eq (bs.At hsBytesPtr) ⋆ region outPtr outCap ⋆
          cell64 outLenPtr outLen' ⋆ R) m' → Q (mrc, ()) m'

@[expose] public def cwSealClientFinSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, _ptBufPtr, outPtr, outLenPtr, _finLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (outCap : Nat) (oldOutLen : BitVec 64) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m ∧
      ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (outLen' : BitVec 64) m',
        (Eq (hs'.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr outLen' ⋆ R) m' →
        Q (rc, ()) m'

private theorem stackalloc2_merge {P A B : Mem 64 → Prop} {m0 m1 m2 : Mem 64}
    (h0 : P m0) (h1 : (Eq m0 ⋆ A) m1) (h2 : (Eq m1 ⋆ B) m2) :
    (P ⋆ A ⋆ B) m2 := by
  obtain ⟨_, mB, hu2, hd2, rfl, hB⟩ := sep_iff.mp h2
  obtain ⟨_, mA, hu1, hd1, rfl, hA⟩ := sep_iff.mp h1
  have h := sep_iff.mpr ⟨m1, mB, hu2, hd2, sep_iff.mpr ⟨m0, mA, hu1, hd1, h0, hA⟩, hB⟩
  fperm h

private theorem stackalloc2_exit {pB pC vB vC : BitVec 64} {P : Mem 64 → Prop}
    {mX : Mem 64} {rv : BitVec 32} {doneB : Cont [i32]} {Q : Post [i32]}
    (hdoneB : ∀ res mOut, (∃ m', (Eq m' ⋆ region pB 8) mOut ∧ Q res m') → doneB res mOut)
    (hmX : (cell64 pB vB ⋆ cell64 pC vC ⋆ P) mX) (hq : ∀ mF, P mF → Q (rv, ()) mF) :
    ∃ mC', (Eq mC' ⋆ region pC 8) mX ∧ doneB (rv, ()) mC' := by
  obtain ⟨mC', hRegC, hmC'⟩ := stackalloc_exit_cell64
    (by fperm hmX : (cell64 pC vC ⋆ (cell64 pB vB ⋆ P)) mX)
  obtain ⟨mB', hRegB, hmB'⟩ := stackalloc_exit_cell64 hmC'
  exact ⟨mC', hRegC, hdoneB (rv, ()) mC' ⟨mB', hRegB, hq mB' hmB'⟩⟩

private theorem rec_split_hdr_u16 (p : BitVec 64) (b0 b1 b2 b3 b4 : UInt8) (body : List UInt8)
    (hfit : 5 + body.length ≤ 2 ^ 64) :
    Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: body).At p) =
      (Eq (([b0, b1, b2] : List UInt8).At p) ⋆ Eq ((b3 :: b4 :: body).At (p + 3#64))) := by
  rw [show b0 :: b1 :: b2 :: b3 :: b4 :: body = [b0, b1, b2] ++ (b3 :: b4 :: body) from rfl,
    Mem.At_append_sep _ _ p (by simp; omega)]; rfl

private theorem rec_split_5_body (p : BitVec 64) (b0 b1 b2 b3 b4 : UInt8) (body : List UInt8)
    (hfit : 5 + body.length ≤ 2 ^ 64) :
    Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: body).At p) =
      (Eq (([b0, b1, b2, b3, b4] : List UInt8).At p) ⋆ Eq (body.At (p + 5#64))) := by
  rw [show b0 :: b1 :: b2 :: b3 :: b4 :: body = [b0, b1, b2, b3, b4] ++ body from rfl,
    Mem.At_append_sep _ _ p (by simp; omega)]; rfl

private theorem rec_u16_body_eq (b3 b4 : UInt8) (body : List UInt8) (recLen : BitVec 64)
    (hLen : 5 + body.length = recLen.toNat)
    (hBody : (Spec.decodeU16BE [b3, b4]).getD 0 = body.length) :
    (5 : BitVec 64) + (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)).setWidth 64 = recLen ∧
    (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)).setWidth 64 =
      BitVec.ofNat 64 body.length ∧ body.length < 65536 := by
  have h16 : body.length < 65536 := by
    rw [← hBody]; dsimp only [Spec.decodeU16BE, Option.getD]
    have := b3.toNat_lt; have := b4.toNat_lt; omega
  have hrecLt := recLen.isLt
  have h2 : (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)).setWidth 64 =
      BitVec.ofNat 64 body.length := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_zext_toNat (by decide : 16 ≤ 64), hBody, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h16, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, h2, h16⟩; rw [h2]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (5 : BitVec 64).toNat = 5 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega

public theorem uint8_ne_zext32 {a : UInt8} {n : Nat} (h : a ≠ UInt8.ofNat n) (hn : n < 256) :
    BitVec.setWidth 32 a.toBitVec ≠ BitVec.ofNat 32 n :=
  uint8_zext32_ne_imm (fun heq => h (by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt hn]; exact heq)) hn

public theorem wpRoInd_call_process_alert {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {hsPtr alertPtr outPtr outLenPtr oldLen : BitVec 64}
    {hs : SSL_HANDSHAKE} {alertBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a_hs a_al a_len a_out a_olen : Arg Val i64} {a_ap : Arg Val i8}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hAlert : Γ.Has "bssl_tls13_process_alert" bsslProcessAlertSpec)
    (hnnHs : hsPtr ≠ 0#64) (hnnAl : alertPtr ≠ 0#64) (hnnOL : outLenPtr ≠ 0#64)
    (hL : alertBs.length = (Arg.val a_len).toNat)
    (hhs : Arg.val a_hs = hsPtr) (hal : Arg.val a_al = alertPtr)
    (hout : Arg.val a_out = outPtr) (holen : Arg.val a_olen = outLenPtr)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (alertBs.At alertPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m)
    (hk : ∀ (arc : BitVec 32) (hs' : SSL_HANDSHAKE) m',
      (alertBs.length ≠ 2 →
        arc = -50#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = 50#32) →
      (alertBs = [1, 0] → arc = 0#32 ∧ hs' = hs) →
      (∀ d, alertBs = [2, d] → hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧
        hs'.peer_alert_received = (if d ≠ 0 then d.toBitVec else 1#8) ∧
        arc = -(if d ≠ 0 then d.toBitVec.setWidth 32 else 10#32)) →
      (Eq (hs'.At hsPtr) ⋆ Eq (alertBs.At alertPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
      wpRoInd ro Γ Ψ Q X (k (arc, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_tls13_process_alert" (as := [i64, i64, i64, i64, i64, i8])
      (bs := [i32]) (a_hs, a_al, a_len, a_out, a_olen, a_ap, ()) k) m := by
  refine FC.Head.head_wpRoInd_call
    (vs := (hsPtr, alertPtr, Arg.val a_len, outPtr, outLenPtr, Arg.val a_ap, ()))
    (by simp [vals, hhs, hal, hout, holen])
    (hAlert _ m _ _ ⟨hs, alertBs, oldLen, R, hL, by simp only [hnnOL, ↓reduceIte]; exact hm, ?_⟩)
  simp only [hnnHs, hnnAl, hnnOL, or_self, ↓reduceIte]
  by_cases h2 : Arg.val a_len ≠ 2#64
  · rw [ite_eq_left h2]; intro hs' m' hst hd hla hm'
    have hne2 : alertBs.length ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq (hL.symm.trans h))
    exact hk (-50#32) hs' m' (fun _ => ⟨rfl, hst, hd, hla⟩) (fun h => by simp [h] at hne2)
      (fun d h => by simp [h] at hne2) hm'
  · rw [ite_eq_right h2]
    have hlen2 : alertBs.length = 2 := by rw [hL, Classical.not_not.mp h2]; rfl
    rcases alertBs with _ | ⟨lvl, _ | ⟨desc, _ | _⟩⟩ <;> try (simp at hlen2)
    dsimp only
    by_cases hl1 : lvl = 1
    · rw [ite_eq_left hl1]; subst hl1
      by_cases hd0 : desc = 0
      · rw [ite_eq_left hd0]; subst hd0; intro m' hm'
        exact hk 0#32 hs m' (by simp) (fun _ => ⟨rfl, rfl⟩) (by simp) hm'
      · rw [ite_eq_right hd0]
        by_cases hd90 : desc ≠ 90
        · rw [ite_eq_left hd90]; intro hs' m' _ _ _ hm'
          exact hk (-50#32) hs' m' (by simp)
            (fun h => by cases h; exact absurd rfl hd0) (by simp) hm'
        · rw [ite_eq_right hd90]; have := Classical.not_not.mp hd90; subst this
          by_cases hovf : 4 < (hs.warning_alert_count + 1#8).toNat
          · rw [ite_eq_left hovf]; intro hs' m' _ _ _ hm'
            exact hk (-10#32) hs' m' (by simp) (by simp) (by simp) hm'
          · rw [ite_eq_right hovf]; intro m' hm'
            exact hk 2#32 _ m' (by simp) (by simp) (by simp) hm'
    · rw [ite_eq_right hl1]
      by_cases hl2 : lvl = 2
      · rw [ite_eq_left hl2]; subst hl2; intro hs' m' hst _ hd hla hpr hm'
        exact hk _ hs' m' (by simp) (by simp)
          (fun d h => by cases h; exact ⟨hst, hd, hpr, rfl⟩) hm'
      · rw [ite_eq_right hl2]; intro hs' m' _ _ _ hm'
        exact hk (-47#32) hs' m' (by simp) (fun h => by cases h; exact absurd rfl hl1)
          (fun d h => by cases h; exact absurd rfl hl2) hm'

/-- `bssl_tls13_client_recv_record` absorbing `DEAD` guard (`dead ≠ 0 ∨ state = 255 → -80`). -/
public theorem bssl_tls13_client_recv_record_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr recPtr recLen outPtr outLenPtr oldOutLen : BitVec 64) (hs : SSL_HANDSHAKE)
    (R : Mem 64 → Prop) (m : Mem 64) (hDead : hs.dead ≠ 0#8 ∨ hs.state = 255#32)
    (hm : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
      Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body
  rcases hDead with hd | hst
  · have := (bv8_zext32_ne_zero _).mpr hd; sym => fsteps; framecalc
  · sym => fsteps <;> framecalc

/-- `bssl_tls13_client_recv_record` ChangeCipherSpec (`0x14`) policy: rejects bad legacy version
(`-70`), pre-ServerHello CCS (`state = 0 ∧ hrr_received = 0`), post-DONE CCS (`state = 14`),
malformed payload, and shared `empty_record_count ≥ 32` cap (`-10`); otherwise increments
`empty_record_count` & `consec_ccs_count` and returns `2`. -/
public theorem bssl_tls13_client_recv_record_ccs_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hReadU16 : Γ.Has "cw_read_u16" cwReadU16Spec)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hsPtr recPtr recLen outPtr outLenPtr oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (b1 b2 b3 b4 : UInt8) (body : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hLive : hs.dead = 0#8 ∧ hs.state ≠ 255#32) (hnnRec : recPtr ≠ 0#64)
    (hLen : 5 + body.length = recLen.toNat)
    (hBody : (Spec.decodeU16BE [b3, b4]).getD 0 = body.length)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq ((20 :: b1 :: b2 :: b3 :: b4 :: body).At recPtr) ⋆
      cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : let recBs := (20 : UInt8) :: b1 :: b2 :: b3 :: b4 :: body
      if b1 ≠ 3 then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 70#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
          Q (-70#32, ()) m'
      else if hs.state ≠ 14#32 ∧ ¬ (hs.state = 0#32 ∧ hs.hrr_received = 0#8) ∧
          body = [1] ∧ hs.empty_record_count.toNat < 32 then
        let c' := hs.empty_record_count + 1#8
        ∀ m', (Eq (((hs.set_empty_record_count c').set_consec_ccs_count c').At hsPtr) ⋆
          Eq (recBs.At recPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (2#32, ()) m'
      else
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 10#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
          Q (-10#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  rcases hLive with ⟨hd0, hstLive⟩
  have hge5 : ¬ (recLen < 5#64) := by rw [BitVec.lt_def]; simp; omega
  obtain ⟨hRecEq, hBodyBv, hBodyLt⟩ := rec_u16_body_eq b3 b4 body recLen hLen hBody
  let ap : BitVec 8 := if hs.state = 0#32 ∨ hs.state = 2#32 then 1#8 else 0#8
  let recBs : List UInt8 := 20 :: b1 :: b2 :: b3 :: b4 :: body
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body
  sym => ro_step_grp; ftactic =>
  rename_i m0 hm0
  refine FC.Head.wpRoInd_unroll_group fun _ _ => ?_
  sym => ro_step_grp; ftactic =>
  refine wpRoInd_join (ts := [i32]) (fun (vAp, ()) m_ => vAp = ap.setWidth 32 ∧ m0 = m_) ?_ ?_
  · intro _ _
    by_cases hp : hs.state = 0#32 ∨ hs.state = 2#32
    · rcases hp with h0 | h2 <;> (sym => fsteps; tactic => exact ⟨by simp [ap, *], rfl⟩)
    · simp only [not_or] at hp; rcases hp with ⟨h0, h2⟩
      sym => fsteps; tactic => exact ⟨by simp [ap, h0, h2], rfl⟩
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => fsteps; ftactic =>
  have hsp : (Eq ((b3 :: b4 :: body).At (recPtr + 3#64)) ⋆
      (Eq (([20, b1, b2] : List UInt8).At recPtr) ⋆ Eq (hs.At hsPtr) ⋆
        cell64 outLenPtr 0#64 ⋆ R)) m0 := by
    have h0 : (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m0 := by
      framecalc
    dsimp only [recBs] at h0
    rw [rec_split_hdr_u16 recPtr 20 b1 b2 b3 b4 body (by omega)] at h0; fperm h0
  refine FC.Head.head_wpRoInd_call (vs := (recPtr + 3#64, ()))
    (by simp [vals, Arg.val])
    (hReadU16 _ m0 _ _ ⟨b3, b4, body, _, hsp, by omega, ?_⟩)
  clear hsp
  have hfitRec : ((20 : UInt8) :: b1 :: b2 :: b3 :: b4 :: body).length ≤ 2 ^ 64 := by simp; omega
  have hRec0 : BitVec.ofInt 8 (Int.ofBytes
      (List.take 1 ((20 : UInt8) :: b1 :: b2 :: b3 :: b4 :: body))) = 20#8 :=
    FC.ofInt_ofBytes_singleton 20
  have hRec1 : BitVec.ofInt 8 (Int.ofBytes
      (List.take 1 (List.drop 1 ((20 : UInt8) :: b1 :: b2 :: b3 :: b4 :: body)))) = b1.toBitVec :=
    FC.ofInt_ofBytes_singleton b1
  by_cases hb1 : b1 ≠ 3
  · rw [ite_eq_left hb1] at hQ
    have hb1Ne : BitVec.setWidth 32 b1.toBitVec ≠ 3#32 := uint8_ne_zext32 hb1 (by decide)
    sym => fsteps; fcall! hEmit; fsteps; tactic => exact hQ _ _ ‹_› ‹_› ‹_› (by framecalc)
  · rw [ite_eq_right hb1] at hQ; have hb1Eq := Classical.not_not.mp hb1; subst hb1Eq
    let ccsOk : Prop := hs.state ≠ 14#32 ∧ ¬ (hs.state = 0#32 ∧ hs.hrr_received = 0#8)
    sym =>
      ro_step_grp
      ftactic =>
        rename_i ld0
        have hld0 : BitVec.setWidth 32 ld0 = 20#32 := by dsimp only [ld0]; rw [hRec0]; rfl
        rw [hld0]
      ro_step_grp
      ftactic =>
        rename_i ld1
        have hld1 : BitVec.setWidth 32 ld1 = 3#32 := by dsimp only [ld1]; rw [hRec1]; rfl
        rw [hld1]
      ro_step_grp
      ftactic =>
    refine wpRoInd_join (ts := [i32])
      (fun (vCa, ()) m_ => vCa = (if ccsOk then 1#32 else 0#32) ∧ m0 = m_) ?_ ?_
    · intro _ _
      by_cases hc : ccsOk
      · rcases hc with ⟨h14, hnot0⟩
        by_cases h0 : hs.state = 0#32
        · have hhr : hs.hrr_received ≠ 0#8 := fun hz => hnot0 ⟨h0, hz⟩
          have := (bv8_zext32_ne_zero _).mpr hhr
          sym => fsteps; tactic => exact ⟨by simp [ccsOk, h14, hnot0], rfl⟩
        · sym => fsteps; tactic => exact ⟨by simp [ccsOk, h14, hnot0], rfl⟩
      · by_cases h14 : hs.state = 14#32
        · sym => fsteps; tactic => exact ⟨by simp [ccsOk, h14], rfl⟩
        · have h0h : hs.state = 0#32 ∧ hs.hrr_received = 0#8 :=
            Classical.byContradiction fun hn => hc ⟨h14, hn⟩
          rcases h0h with ⟨h0, hhr0⟩
          sym => fsteps; tactic => exact ⟨by simp [ccsOk, h0, hhr0], rfl⟩
    rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    by_cases hAllow : hs.state ≠ 14#32 ∧ ¬ (hs.state = 0#32 ∧ hs.hrr_received = 0#8) ∧
        body = [1] ∧ hs.empty_record_count.toNat < 32
    · rw [ite_eq_left hAllow] at hQ; rcases hAllow with ⟨h14, hnot0, rfl, hlt32⟩
      have hco : ccsOk := ⟨h14, hnot0⟩
      have hCa1 : (if ccsOk then (1#32 : BitVec 32) else 0#32) = 1#32 := ite_eq_left hco
      have hltBv : hs.empty_record_count.setWidth 32 < 32#32 := by
        rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]; simp; exact hlt32
      have hRec5 : BitVec.ofInt 8 (Int.ofBytes
          (List.take 1 (List.drop 5 ((20 : UInt8) :: 3 :: b2 :: b3 :: b4 :: [1])))) = 1#8 :=
        FC.ofInt_ofBytes_singleton 1
      sym => fsteps; tactic => rw [bv_u8_add1_eq] at *; framecalc
    · rw [ite_eq_right hAllow] at hQ
      by_cases hco : ccsOk
      · have hCa1 : (if ccsOk then (1#32 : BitVec 32) else 0#32) = 1#32 := ite_eq_left hco
        by_cases hbl1 : body.length = 1
        · rcases body with _ | ⟨b5, _ | _⟩ <;> try (simp at hbl1)
          have hRec5 : BitVec.ofInt 8 (Int.ofBytes
              (List.take 1 (List.drop 5 ((20 : UInt8) :: 3 :: b2 :: b3 :: b4 :: [b5])))) =
              b5.toBitVec := FC.ofInt_ofBytes_singleton b5
          by_cases hb5 : b5 = 1
          · subst hb5
            have hge32 : ¬ (hs.empty_record_count.setWidth 32 < 32#32) := by
              rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
              intro hlt; exact hAllow ⟨hco.1, hco.2, rfl, by simpa using hlt⟩
            sym => fsteps; fcall! hEmit; fsteps; tactic => exact hQ _ _ ‹_› ‹_› ‹_› (by framecalc)
          · have hb5Ne : BitVec.setWidth 32 b5.toBitVec ≠ 1#32 := uint8_ne_zext32 hb5 (by decide)
            sym => fsteps; fcall! hEmit; fsteps; tactic => exact hQ _ _ ‹_› ‹_› ‹_› (by framecalc)
        · have hblNe : (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)).setWidth 64 ≠
              1#64 := by
            rw [hBodyBv]; intro heq
            exact hbl1 (by
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simpa using this)
          sym => fsteps; fcall! hEmit; fsteps; tactic => exact hQ _ _ ‹_› ‹_› ‹_› (by framecalc)
      · have hCa0 : (if ccsOk then (1#32 : BitVec 32) else 0#32) = 0#32 := ite_eq_right hco
        sym => fsteps; fcall! hEmit; fsteps; tactic => exact hQ _ _ ‹_› ‹_› ‹_› (by framecalc)

private theorem wa_reg_u8 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {cap off : Nat} {a_v : Arg Val i8}
    {a_ptr : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p cap ⋆ R) m) (hfit : off < cap) (hmax : cap ≤ 2 ^ 64)
    (haddr : Arg.val a_ptr = p + BitVec.ofNat 64 off)
    (hk : ∀ m', (region p cap ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i8) a_v a_ptr k) m := by
  have h1 : region p cap = (region p off ⋆ region (p + BitVec.ofNat 64 off) (cap - off)) := by
    conv => lhs; rw [show cap = off + (cap - off) by omega]
    exact region_split (by omega)
  have h2 : region (p + BitVec.ofNat 64 off) (cap - off) =
      (region (p + BitVec.ofNat 64 off) 1 ⋆
        region (p + BitVec.ofNat 64 off + 1#64) (cap - (off + 1))) := by
    conv => lhs; rw [show cap - off = 1 + (cap - (off + 1)) by omega]
    exact region_split (by omega)
  have hs := hm; rw [h1, h2] at hs
  obtain ⟨bs, hbsL, hm0⟩ :=
    region_sep_elim (by fperm hs : (region (p + BitVec.ofNat 64 off) 1 ⋆ _) m)
  obtain ⟨hst, hm1⟩ := store_byte_off (p + BitVec.ofNat 64 off) bs 1 0 (Arg.val a_v) _ m
    hbsL (by decide) (by decide) hm0
  rw [BitVec.add_zero] at hst hm1; rw [← haddr] at hst; refine ⟨hst, ?_⟩
  have hm1a : (Eq ((bs.set 0 (UInt8.ofNat (Arg.val a_v).toNat)).At (p + BitVec.ofNat 64 off)) ⋆
      (region (p + BitVec.ofNat 64 off + 1#64) (cap - (off + 1)) ⋆ (region p off ⋆ R)))
      (storeMem m i8 (Arg.val a_ptr) (Arg.val a_v)) := by rw [haddr]; fperm hm1
  have hm1' := sep_mono (P' := region (p + BitVec.ofNat 64 off) 1)
    (fun _ hx => ⟨_, by simp [hbsL], hx.symm⟩) hm1a
  exact hk _ (by rw [h1, h2]; fperm hm1')

private theorem wa_is_store {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {t : Ty} {v : Arg Val t} {p : Arg Val i64} {k : Expr Val Cont rs}
    {m : Mem 64} (h : wpRoInd ro Γ Ψ Q X (.store (t := t) v p k) m) :
    wpRoInd ro Γ Ψ Q X (.store (t := t) v p k) m := h

local macro "wa_nostore" : grind =>
  `(grind| repeat ((ftactic => fail_if_success (with_reducible apply is_wpRoInd_group));
                   (ftactic => fail_if_success (with_reducible apply wa_is_store)); fstep))

private theorem hrr_ch2_merge_reg (outPtr : BitVec 64) (outCap ccsOff : Nat)
    (hCcsLe : ccsOff ≤ outCap) (h5 : 5 ≤ outCap - ccsOff) (hMax : outCap ≤ 2 ^ 64)
    (bs5 : List UInt8) (hbs5 : bs5.length = 5) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region outPtr ccsOff ⋆ Eq (bs5.At (outPtr + BitVec.ofNat 64 ccsOff)) ⋆
      region (outPtr + BitVec.ofNat 64 ccsOff + 5#64) (outCap - ccsOff - 5) ⋆ R) m) :
    (region outPtr outCap ⋆ R) m := by
  have h1 : region outPtr outCap =
      (region outPtr ccsOff ⋆ region (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff)) := by
    conv => lhs; rw [show outCap = ccsOff + (outCap - ccsOff) by omega]
    exact region_split (by omega)
  have h5s : region (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff) =
      (region (outPtr + BitVec.ofNat 64 ccsOff) 5 ⋆
        region (outPtr + BitVec.ofNat 64 ccsOff + 5#64) (outCap - ccsOff - 5)) := by
    conv => lhs; rw [show outCap - ccsOff = 5 + (outCap - ccsOff - 5) by omega]
    exact region_split (by omega)
  have h5m := sep_mono (P' := region (outPtr + BitVec.ofNat 64 ccsOff) 5)
    (fun _ hx => ⟨bs5, hbs5, hx.symm⟩)
    (by fperm hm : (Eq (bs5.At (outPtr + BitVec.ofNat 64 ccsOff)) ⋆ _) m)
  rw [h1, h5s]; fperm h5m

set_option maxHeartbeats 750000 in
private theorem client_recv_plain_guard_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hReadU16 : Γ.Has "cw_read_u16" cwReadU16Spec)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hEnsure : Γ.Has "cw_ensure_hs_buf" cwEnsureHsBufSpec)
    (hAlert : Γ.Has "bssl_tls13_process_alert" bsslProcessAlertSpec)
    (hCwFail : Γ.Has "cw_fail" cwFailSpec)
    (hsPtr recPtr recLen outPtr outLenPtr oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (ctype b1 b2 b3 b4 : UInt8) (body : List UInt8) (outCap : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hd0 : hs.dead = 0#8) (hPlainSt : hs.state = 0#32 ∨ hs.state = 2#32)
    (hNotCcs : ctype ≠ 20) (hnnRec : recPtr ≠ 0#64) (hnnRec5 : recPtr + 5#64 ≠ 0#64)
    (hnnOutLen : outLenPtr ≠ 0#64) (hnnHs : hsPtr ≠ 0#64)
    (hLen : 5 + body.length = recLen.toNat)
    (hBody : (Spec.decodeU16BE [b3, b4]).getD 0 = body.length)
    (hGuard : b1 ≠ 3 ∨ 16384 < body.length ∨ ctype = 21 ∨ ctype ≠ 22 ∨ body.length = 0)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq ((ctype :: b1 :: b2 :: b3 :: b4 :: body).At recPtr) ⋆
      region outPtr outCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : let recBs := ctype :: b1 :: b2 :: b3 :: b4 :: body
      if b1 ≠ 3 then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 70#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (-70#32, ()) m'
      else if 16384 < body.length then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 22#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (-22#32, ()) m'
      else if ctype = 21 then
        ∀ (arc : BitVec 32) (hs' : SSL_HANDSHAKE) m',
          (body = [1, 0] →
            arc = -10#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = 10#32) →
          (body.length ≠ 2 → arc = -50#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8) →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (arc, ()) m'
      else if ctype ≠ 22 then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 10#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'
      else if body.length = 0 then
        let c' := hs.empty_record_count + 1#8
        if 32 < c'.toNat then
          ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 10#32 →
            (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
              cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'
        else ∀ (hs1 : SSL_HANDSHAKE) m', (∃ b c, hs1 = (hs.set_hs_buf b).set_hs_buf_cap c) →
            (Eq ((hs1.set_empty_record_count c').At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
              region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (2#32, ()) m'
      else True) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  have hstLive : hs.state ≠ 255#32 := by rcases hPlainSt with h | h <;> (rw [h]; decide)
  have hge5 : ¬ (recLen < 5#64) := by rw [BitVec.lt_def]; simp; omega
  obtain ⟨hRecEq, hBodyBv, hBodyLt⟩ := rec_u16_body_eq b3 b4 body recLen hLen hBody
  have hNotCcs32 : BitVec.setWidth 32 ctype.toBitVec ≠ 20#32 := uint8_ne_zext32 hNotCcs (by decide)
  let recBs : List UInt8 := ctype :: b1 :: b2 :: b3 :: b4 :: body
  have hfitRec : recBs.length ≤ 2 ^ 64 := by simp [recBs]; omega
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body
  sym => ro_step_grp; ftactic =>
  rename_i m0 hm0
  refine FC.Head.wpRoInd_unroll_group fun _ _ => ?_
  sym => ro_step_grp; ftactic =>
  refine wpRoInd_join (ts := [i32]) (fun (vAp, ()) m_ => vAp = 1#32 ∧ m0 = m_) ?_ ?_
  · intro _ _; rcases hPlainSt with h0 | h2 <;> (sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => fsteps; ftactic =>
  have hsp : (Eq ((b3 :: b4 :: body).At (recPtr + 3#64)) ⋆
      (Eq (([ctype, b1, b2] : List UInt8).At recPtr) ⋆ Eq (hs.At hsPtr) ⋆
        region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R)) m0 := by
    have h0 : (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
        cell64 outLenPtr 0#64 ⋆ R) m0 := by framecalc
    dsimp only [recBs] at h0
    rw [rec_split_hdr_u16 recPtr ctype b1 b2 b3 b4 body (by omega)] at h0; fperm h0
  refine FC.Head.head_wpRoInd_call (vs := (recPtr + 3#64, ()))
    (by simp [vals, Arg.val]) (hReadU16 _ m0 _ _ ⟨b3, b4, body, _, hsp, by omega, ?_⟩)
  clear hsp
  have hRec0 : BitVec.ofInt 8 (Int.ofBytes
      (List.take 1 (ctype :: b1 :: b2 :: b3 :: b4 :: body))) = ctype.toBitVec :=
    FC.ofInt_ofBytes_singleton ctype
  have hRec1 : BitVec.ofInt 8 (Int.ofBytes
      (List.take 1 (List.drop 1 (ctype :: b1 :: b2 :: b3 :: b4 :: body)))) = b1.toBitVec :=
    FC.ofInt_ofBytes_singleton b1
  sym => fsteps; ftactic =>
    rename_i ptBPtr _ _ _ _ _ _ doneB hdoneB mB hmB ptCPtr _ _ _ _ _ _ doneC hdoneC mE hmE
    have h0' : (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
        cell64 outLenPtr 0#64 ⋆ R) m0 := by framecalc
    have hEnsPre : (Eq (hs.At hsPtr) ⋆ cell64 ptBPtr 0#64 ⋆ cell64 ptCPtr 0#64 ⋆
        (Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R)) mE := by
      have h := stackalloc2_merge h0' hmB hmE; framecalc
    refine FC.Head.head_wpRoInd_call (vs := (hsPtr, ptBPtr, ptCPtr, ()))
      (by simp [vals, Arg.val])
      (hEnsure _ mE _ _ ⟨hs, 0#64, 0#64, _, hEnsPre, fun hs1 ptBuf ptCap m1 hHs1 hm1 => ?_⟩)
    clear hmE hEnsPre h0'
    have hExit2 : ∀ {rv : BitVec 32} {hsF : SSL_HANDSHAKE} {outLenF : BitVec 64} {mX : Mem 64},
        (cell64 ptBPtr ptBuf ⋆ cell64 ptCPtr ptCap ⋆ Eq (hsF.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
          region outPtr outCap ⋆ cell64 outLenPtr outLenF ⋆ R) mX →
        (∀ mF, (Eq (hsF.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
          cell64 outLenPtr outLenF ⋆ R) mF → Q (rv, ()) mF) →
        ∃ mC', (Eq mC' ⋆ region ptCPtr 8) mX ∧ doneB (rv, ()) mC' :=
      fun hmX hq => stackalloc2_exit hdoneB (by fperm hmX) hq
    by_cases hb1 : b1 ≠ 3
    · rw [ite_eq_left hb1] at hQ
      have hb1Ne : BitVec.setWidth 32 b1.toBitVec ≠ 3#32 := uint8_ne_zext32 hb1 (by decide)
      sym => fsteps; fcall! hEmit; fsteps; tactic =>
        exact hExit2 (hsF := _) (outLenF := 0#64) (by framecalc)
          fun mF hmF => hQ _ mF ‹_› ‹_› ‹_› hmF
    · rw [ite_eq_right hb1] at hQ; have hb1Eq := Classical.not_not.mp hb1; subst hb1Eq
      by_cases hovf : 16384 < body.length
      · rw [ite_eq_left hovf] at hQ
        have hgt16k : 16384#64 <
            (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)).setWidth 64 := by
          rw [hBodyBv, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64)]; exact hovf
        sym => fsteps <;> (fcall! hEmit; fsteps; tactic =>
          exact hExit2 (hsF := _) (outLenF := 0#64) (by framecalc)
            fun mF hmF => hQ _ mF ‹_› ‹_› ‹_› hmF)
      · rw [ite_eq_right hovf] at hQ
        have hle16k : ¬ (16384#64 <
            (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)).setWidth 64) := by
          rw [hBodyBv, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64)]; omega
        by_cases hct21 : ctype = 21
        · rw [ite_eq_left hct21] at hQ; subst hct21
          sym => fsteps; ftactic =>
            have hm1s : (Eq (hs1.At hsPtr) ⋆ Eq (body.At (recPtr + 5#64)) ⋆
                cell64 outLenPtr 0#64 ⋆ (Eq (([21, 3, b2, b3, b4] : List UInt8).At recPtr) ⋆
                  region outPtr outCap ⋆ cell64 ptBPtr ptBuf ⋆ cell64 ptCPtr ptCap ⋆ R)) m1 := by
              have ht := hm1; dsimp only [recBs] at ht
              rw [rec_split_5_body recPtr 21 3 b2 b3 b4 body (by omega)] at ht; fperm ht
            refine wpRoInd_call_process_alert hAlert hnnHs hnnRec5 hnnOutLen
              (by simp [Arg.val, hBodyBv, Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64)])
              rfl (by simp [Arg.val]) rfl rfl hm1s fun arc hs2 m2 hne2 hcn _ hm2 => ?_
            have hm2' : (Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
                cell64 outLenPtr 0#64 ⋆ cell64 ptBPtr ptBuf ⋆ cell64 ptCPtr ptCap ⋆ R) m2 := by
              dsimp only [recBs]
              rw [rec_split_5_body recPtr 21 3 b2 b3 b4 body (by omega)]; fperm hm2
            clear hm2 hm1s
            by_cases harc0 : arc = 0#32
            · subst harc0; sym => fsteps; fcall! hCwFail; fsteps; tactic =>
                exact hExit2 (hsF := _) (outLenF := 0#64) (by framecalc) fun mF hmF =>
                  hQ (-10#32) _ mF (fun _ => ⟨rfl, ‹_›, ‹_›, ‹_›⟩)
                    (fun h => by have := (hne2 h).1; exact absurd this (by decide)) hmF
            · sym => fsteps; tactic =>
                exact hExit2 (hsF := hs2) (outLenF := 0#64) (by fperm hm2') fun mF hmF =>
                  hQ arc hs2 mF (fun h => absurd (hcn h).1 harc0)
                    (fun h => let ⟨a, b, c, _⟩ := hne2 h; ⟨a, b, c⟩) hmF
        · rw [ite_eq_right hct21] at hQ
          have hct21Ne : BitVec.setWidth 32 ctype.toBitVec ≠ 21#32 :=
            uint8_ne_zext32 hct21 (by decide)
          by_cases hct22 : ctype ≠ 22
          · rw [ite_eq_left hct22] at hQ
            have hct22Ne : BitVec.setWidth 32 ctype.toBitVec ≠ 22#32 :=
              uint8_ne_zext32 hct22 (by decide)
            sym => fsteps; fcall! hEmit; fsteps; tactic =>
              exact hExit2 (hsF := _) (outLenF := 0#64) (by framecalc)
                fun mF hmF => hQ _ mF ‹_› ‹_› ‹_› hmF
          · rw [ite_eq_right hct22] at hQ; have hct22Eq := Classical.not_not.mp hct22; subst hct22Eq
            by_cases hbl0 : body.length = 0
            · rw [ite_eq_left hbl0] at hQ
              have hbv0 : (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)).setWidth 64 =
                  0#64 := by rw [hBodyBv, hbl0]
              rcases hHs1 with ⟨b_, c_, rfl⟩
              by_cases hcnt : 32 < (hs.empty_record_count + 1#8).toNat
              · rw [ite_eq_left hcnt] at hQ
                have hgt32 : 32#32 <
                    ((hs.empty_record_count.setWidth 32 + 1#32).setWidth 8).setWidth 32 := by
                  rw [bv_u8_add1_eq, BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
                  simp; exact hcnt
                sym => fsteps; fcall! hEmit; fsteps; tactic =>
                  exact hExit2 (hsF := _) (outLenF := 0#64) (by framecalc)
                    fun mF hmF => hQ _ mF ‹_› ‹_› ‹_› hmF
              · rw [ite_eq_right hcnt] at hQ
                have hle32 : ¬ (32#32 <
                    ((hs.empty_record_count.setWidth 32 + 1#32).setWidth 8).setWidth 32) := by
                  rw [bv_u8_add1_eq, BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
                  simpa using hcnt
                sym => fsteps; tactic =>
                  exact hExit2 (hsF := ((hs.set_hs_buf b_).set_hs_buf_cap c_).set_empty_record_count
                      (hs.empty_record_count + 1#8))
                    (outLenF := 0#64) (by rw [bv_u8_add1_eq] at *; framecalc)
                    fun mF hmF => hQ _ mF ⟨b_, c_, rfl⟩ hmF
            · simp [hovf, hct21, hbl0] at hGuard

set_option maxHeartbeats 780000 in
private theorem client_recv_plain_hs_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hReadU16 : Γ.Has "cw_read_u16" cwReadU16Spec)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hEnsure : Γ.Has "cw_ensure_hs_buf" cwEnsureHsBufSpec)
    (hRunHs : Γ.Has "cw_run_hs_msgs" cwRunHsMsgsSpec)
    (hBuildCh : Γ.Has "bssl_tls13_build_client_hello_rec" bsslBuildChRecSpec)
    (hSealFin : Γ.Has "cw_seal_client_fin" cwSealClientFinSpec)
    (hsPtr recPtr recLen outPtr outLenPtr oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (b2 b3 b4 : UInt8) (body : List UInt8) (outCap : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hd0 : hs.dead = 0#8) (hPlainSt : hs.state = 0#32 ∨ hs.state = 2#32)
    (hnnRec : recPtr ≠ 0#64) (hnnHs : hsPtr ≠ 0#64) (hPtrNN : hsPtr + 2280#64 ≠ 0#64)
    (hLen : 5 + body.length = recLen.toNat) (hLe16k : body.length ≤ 16384) (hbl0 : body.length ≠ 0)
    (hBody : (Spec.decodeU16BE [b3, b4]).getD 0 = body.length) (hOutCapMax : outCap < 2 ^ 64)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq ((22 :: 3 :: b2 :: b3 :: b4 :: body).At recPtr) ⋆
      region outPtr outCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : let recBs := (22 : UInt8) :: 3 :: b2 :: b3 :: b4 :: body
      ∀ (mrc : BitVec 32) (hs2 : SSL_HANDSHAKE) (outLen2 : BitVec 64),
        (mrc ≠ 1#32 → ∀ mF, (Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
          cell64 outLenPtr outLen2 ⋆ R) mF → Q (mrc, ()) mF) ∧
        (mrc = 1#32 →
          (hs.hrr_received = 0#8 ∧ hs2.hrr_received ≠ 0#8 ∧ hs2.state = 2#32 ∧ outLen2 = 0#64 →
            outCap = max hs2.work_cap.toNat 512 ∧ hs2.legacy_session_id_len.toNat ≤ 32 ∧
            hs2.sni_len.toNat ≤ 64 ∧ hs2.alpn_len.toNat ≤ 32 ∧ hs2.hrr_cookie_len.toNat ≤ 126 ∧
            (∀ (hs3 : SSL_HANDSHAKE) m3, hs3.state = 255#32 → hs3.dead = 1#8 →
              hs3.last_alert = 80#32 →
              (Eq (hs3.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
                cell64 outLenPtr 0#64 ⋆ R) m3 → Q (-80#32, ()) m3) ∧
            (∀ (hs3 : SSL_HANDSHAKE) (outLen3 : BitVec 64) m3,
              hs3.ch1_sent = 1#8 → hs3.ch_exts_sent_mask = chRecExtMask hs2 →
              outLen3 = BitVec.ofNat 64 ((if hs2.ccs_sent = 0#8 then 6 else 0) + 5 +
                chRecMsgLen hs2 hs2.legacy_session_id_len.toNat) →
              (Eq (hs3.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
                cell64 outLenPtr outLen3 ⋆ R) m3 → Q (1#32, ()) m3)) ∧
          (¬ (hs.hrr_received = 0#8 ∧ hs2.hrr_received ≠ 0#8 ∧
              hs2.state = 2#32 ∧ outLen2 = 0#64) →
            (hs2.state = 14#32 ∧ 0 < outLen2.toNat ∧ outLen2.toNat ≤ 64 →
              ∀ (rcF : BitVec 32) (hs3 : SSL_HANDSHAKE) (outLen3 : BitVec 64) m3,
                (Eq (hs3.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
                  cell64 outLenPtr outLen3 ⋆ R) m3 → Q (rcF, ()) m3) ∧
            (¬ (hs2.state = 14#32 ∧ 0 < outLen2.toNat ∧ outLen2.toNat ≤ 64) →
              ∀ mF, (Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
                cell64 outLenPtr outLen2 ⋆ R) mF → Q (1#32, ()) mF)))) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  have hstLive : hs.state ≠ 255#32 := by rcases hPlainSt with h | h <;> (rw [h]; decide)
  have hge5 : ¬ (recLen < 5#64) := by rw [BitVec.lt_def]; simp; omega
  obtain ⟨hRecEq, hBodyBv, hBodyLt⟩ := rec_u16_body_eq b3 b4 body recLen hLen hBody
  have hNotCcs32 : BitVec.setWidth 32 (22 : UInt8).toBitVec ≠ 20#32 := by decide
  let recBs : List UInt8 := (22 : UInt8) :: (3 : UInt8) :: b2 :: b3 :: b4 :: body
  have hfitRec : recBs.length ≤ 2 ^ 64 := by simp [recBs]; omega
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body
  sym => ro_step_grp; ftactic =>
  rename_i m0 hm0
  refine FC.Head.wpRoInd_unroll_group fun _ _ => ?_
  sym => ro_step_grp; ftactic =>
  refine wpRoInd_join (ts := [i32]) (fun (vAp, ()) m_ => vAp = 1#32 ∧ m0 = m_) ?_ ?_
  · intro _ _; rcases hPlainSt with h0 | h2 <;> (sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => fsteps; ftactic =>
  have hsp : (Eq ((b3 :: b4 :: body).At (recPtr + 3#64)) ⋆
      (Eq (([(22 : UInt8), (3 : UInt8), b2] : List UInt8).At recPtr) ⋆ Eq (hs.At hsPtr) ⋆
        region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R)) m0 := by
    have h0 : (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
        cell64 outLenPtr 0#64 ⋆ R) m0 := by framecalc
    dsimp only [recBs] at h0
    rw [rec_split_hdr_u16 recPtr (22 : UInt8) (3 : UInt8) b2 b3 b4 body (by omega)] at h0; fperm h0
  refine FC.Head.head_wpRoInd_call (vs := (recPtr + 3#64, ()))
    (by simp [vals, Arg.val]) (hReadU16 _ m0 _ _ ⟨b3, b4, body, _, hsp, by omega, ?_⟩)
  clear hsp
  have hRec0 : BitVec.ofInt 8 (Int.ofBytes
      (List.take 1 (22 :: 3 :: b2 :: b3 :: b4 :: body))) = (22 : UInt8).toBitVec :=
    FC.ofInt_ofBytes_singleton (22 : UInt8)
  have hRec1 : BitVec.ofInt 8 (Int.ofBytes
      (List.take 1 (List.drop 1 (22 :: 3 :: b2 :: b3 :: b4 :: body)))) = (3 : UInt8).toBitVec :=
    FC.ofInt_ofBytes_singleton (3 : UInt8)
  sym => fsteps; ftactic =>
    rename_i ptBPtr _ _ _ _ _ _ doneB hdoneB mB hmB ptCPtr _ _ _ _ _ _ doneC hdoneC mE hmE
    have h0' : (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
        cell64 outLenPtr 0#64 ⋆ R) m0 := by framecalc
    have hEnsPre : (Eq (hs.At hsPtr) ⋆ cell64 ptBPtr 0#64 ⋆ cell64 ptCPtr 0#64 ⋆
        (Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R)) mE := by
      have h := stackalloc2_merge h0' hmB hmE; framecalc
    refine FC.Head.head_wpRoInd_call (vs := (hsPtr, ptBPtr, ptCPtr, ()))
      (by simp [vals, Arg.val])
      (hEnsure _ mE _ _ ⟨hs, 0#64, 0#64, _, hEnsPre, fun hs1 ptBuf ptCap m1 hHs1 hm1 => ?_⟩)
    clear hmE hEnsPre h0'
    have hExit2 : ∀ {rv : BitVec 32} {hsF : SSL_HANDSHAKE} {outLenF : BitVec 64} {mX : Mem 64},
        (cell64 ptBPtr ptBuf ⋆ cell64 ptCPtr ptCap ⋆ Eq (hsF.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
          region outPtr outCap ⋆ cell64 outLenPtr outLenF ⋆ R) mX →
        (∀ mF, (Eq (hsF.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
          cell64 outLenPtr outLenF ⋆ R) mF → Q (rv, ()) mF) →
        ∃ mC', (Eq mC' ⋆ region ptCPtr 8) mX ∧ doneB (rv, ()) mC' :=
      fun hmX hq => stackalloc2_exit hdoneB (by fperm hmX) hq
    have hle16k : ¬ (16384#64 <
        (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)).setWidth 64) := by
      rw [hBodyBv, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64)]; omega
    have hct21Ne : BitVec.setWidth 32 (22 : UInt8).toBitVec ≠ 21#32 := by decide
    have hbvNz : (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)).setWidth 64 ≠
        0#64 := by
      rw [hBodyBv]; intro hz; exact hbl0 (by
        have := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
    sym => fsteps; ftactic =>
      rename_i mR hmR
      let hsR := ((hs1.set_empty_record_count 0#8).set_warning_alert_count
        0#8).set_consec_ccs_count 0#8
      have hRSp : (Eq (hsR.At hsPtr) ⋆ Eq (body.At (recPtr + 5#64)) ⋆
          region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
          (Eq (([22, 3, b2, b3, b4] : List UInt8).At recPtr) ⋆
            cell64 ptBPtr ptBuf ⋆ cell64 ptCPtr ptCap ⋆ R)) mR := by
        have ht : (Eq (hsR.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ cell64 ptBPtr ptBuf ⋆
            cell64 ptCPtr ptCap ⋆ R) mR := by framecalc
        dsimp only [recBs] at ht
        rw [rec_split_5_body recPtr 22 3 b2 b3 b4 body (by omega)] at ht; fperm ht
      refine FC.Head.head_wpRoInd_call
        (vs := (hsPtr, recPtr + 5#64, BitVec.ofNat 64 body.length, outPtr, outLenPtr, ()))
        (by simp [vals, Arg.val, hBodyBv])
        (hRunHs _ mR _ _ ⟨hsR, body, outCap, 0#64, _,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], hRSp,
          fun mrc hs2 outLen2 m2 _ hm2 => ?_⟩)
      have hm2' : (Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
          cell64 outLenPtr outLen2 ⋆ cell64 ptBPtr ptBuf ⋆
          cell64 ptCPtr ptCap ⋆ R) m2 := by
        dsimp only [recBs]
        rw [rec_split_5_body recPtr 22 3 b2 b3 b4 body (by omega)]; fperm hm2
      clear hm2 hRSp hmR hm1 hm0 hm hRec0 hRec1 hNotCcs32 hge5 hstLive hfitRec
      by_cases hmrc1 : mrc = 1#32
      · subst hmrc1
        have hQ1 := (hQ 1#32 hs2 outLen2).2 rfl
        by_cases hHrr : hs.hrr_received = 0#8 ∧ hs2.hrr_received ≠ 0#8 ∧
            hs2.state = 2#32 ∧ outLen2 = 0#64
        · rcases hHrr with ⟨hW0, hH2, hSt2, hOL0⟩; subst hOL0
          rcases hQ1.1 ⟨hW0, hH2, hSt2, rfl⟩ with
            ⟨hCapEq, hSid2, hSni2, hAl2, hCk2, hFailCh, hOkCh⟩
          have := (bv8_zext32_ne_zero _).mpr hH2
          sym => ro_step_grp; ftactic =>
          refine FC.Head.wpRoInd_unroll_group fun _ _ => ?_
          sym => ro_step_grp; ftactic =>
          refine wpRoInd_join (ts := [i64]) (fun (vCap, ()) m_ =>
            vCap = BitVec.ofNat 64 outCap ∧ m2 = m_) ?_ ?_
          · intro _ _
            by_cases hgt : 512#64 < hs2.work_cap
            · have hmx : outCap = hs2.work_cap.toNat := by
                rw [hCapEq, Nat.max_eq_left]; rw [BitVec.lt_def] at hgt
                simp at hgt; omega
              sym => fsteps; tactic =>
                exact ⟨by rw [hmx]; apply BitVec.eq_of_toNat_eq; simp, rfl⟩
            · have hmx : outCap = 512 := by
                rw [hCapEq, Nat.max_eq_right]; rw [BitVec.lt_def] at hgt
                simp at hgt; omega
              sym => fsteps; tactic => exact ⟨by rw [hmx]; rfl, rfl⟩
          rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          let ccsOff : Nat := if hs2.ccs_sent = 0#8 then 6 else 0
          obtain ⟨hs2c, hhs2c⟩ : ∃ hs2c,
              hs2c = (if hs2.ccs_sent = 0#8 then hs2.set_ccs_sent 1#8 else hs2) := ⟨_, rfl⟩
          have hCcsLe : ccsOff ≤ outCap := by dsimp only [ccsOff]; split <;> omega
          have hOutSpEq : region outPtr outCap = (region outPtr ccsOff ⋆
              region (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff)) := by
            conv => lhs; rw [show outCap = ccsOff + (outCap - ccsOff) by omega]
            exact region_split (by omega)
          sym => ro_step_grp; ftactic =>
          refine wpRoInd_join (ts := [i64]) (fun (vOff, ()) mC =>
            vOff = BitVec.ofNat 64 ccsOff ∧
            (Eq (hs2c.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr ccsOff ⋆
              region (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff) ⋆
              cell64 outLenPtr 0#64 ⋆ cell64 ptBPtr ptBuf ⋆
              cell64 ptCPtr ptCap ⋆ R) mC) ?_ ?_
          · intro _ _
            by_cases hccs : hs2.ccs_sent = 0#8
            · have hOff6 : ccsOff = 6 := ite_eq_left hccs
              have hHs2c : hs2c = hs2.set_ccs_sent 1#8 := hhs2c.trans (ite_eq_left hccs)
              have hm2_6 : (region outPtr 6 ⋆ (Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                  region (outPtr + 6#64) (outCap - 6) ⋆ cell64 outLenPtr 0#64 ⋆
                  cell64 ptBPtr ptBuf ⋆ cell64 ptCPtr ptCap ⋆ R)) m2 := by
                rw [hOutSpEq, hOff6] at hm2'; fperm hm2'
              clear hm2'
              sym =>
                wa_nostore; ftactic =>
                  refine wa_reg_u8 (off := 0) hm2_6 (by decide) (by decide)
                    (by simp [Arg.val]) fun _ hm_1 => ?_
                wa_nostore; ftactic =>
                  refine wa_reg_u8 (off := 1) hm_1 (by decide) (by decide)
                    (by simp [Arg.val]) fun _ hm_2 => ?_
                wa_nostore; ftactic =>
                  refine wa_reg_u8 (off := 2) hm_2 (by decide) (by decide)
                    (by simp [Arg.val]) fun _ hm_3 => ?_
                wa_nostore; ftactic =>
                  refine wa_reg_u8 (off := 3) hm_3 (by decide) (by decide)
                    (by simp [Arg.val]) fun _ hm_4 => ?_
                wa_nostore; ftactic =>
                  refine wa_reg_u8 (off := 4) hm_4 (by decide) (by decide)
                    (by simp [Arg.val]) fun _ hm_5 => ?_
                wa_nostore; ftactic =>
                  refine wa_reg_u8 (off := 5) hm_5 (by decide) (by decide)
                    (by simp [Arg.val]) fun _ hm_6 => ?_
                  clear hm2_6 hm_1 hm_2 hm_3 hm_4 hm_5
                fsteps; tactic =>
                  refine ⟨by rw [hOff6]; rfl, ?_⟩
                  rw [hOff6, hHs2c]; rename_i hmCCS; fperm hmCCS
            · have := (bv8_zext32_ne_zero _).mpr hccs
              have hOff0 : ccsOff = 0 := ite_eq_right hccs
              have hHs2c : hs2c = hs2 := hhs2c.trans (ite_eq_right hccs)
              sym => fsteps; tactic =>
                refine ⟨by rw [hOff0]; rfl, ?_⟩
                rw [hOff0, hHs2c, Nat.sub_zero, BitVec.add_zero, region_zero, sep_emp]
                fperm hm2'
          rintro ⟨_, ⟨⟩⟩ mC ⟨rfl, hmC⟩
          sym => fsteps; ftactic =>
            rename_i ch2LPtr _ _ _ _ _ _ doneCh hdoneCh _ _ mCh hmCh
            have hChM : (Eq (hs2c.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                region outPtr ccsOff ⋆
                region (outPtr + BitVec.ofNat 64 ccsOff) (outCap - ccsOff) ⋆
                cell64 ch2LPtr 0#64 ⋆ cell64 outLenPtr 0#64 ⋆
                cell64 ptBPtr ptBuf ⋆ cell64 ptCPtr ptCap ⋆ R) mCh := by
              obtain ⟨_, mL, hu, hd, rfl, hL⟩ := sep_iff.mp hmCh
              have := sep_iff.mpr ⟨mC, mL, hu, hd, hmC, hL⟩; framecalc
            clear hmCh hmC hm2'
            have hExitCh : ∀ {rv : BitVec 32} {v : BitVec 64} {hsF : SSL_HANDSHAKE}
                {outLenF : BitVec 64} {mX : Mem 64},
                (cell64 ch2LPtr v ⋆ cell64 ptBPtr ptBuf ⋆ cell64 ptCPtr ptCap ⋆
                  Eq (hsF.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
                  cell64 outLenPtr outLenF ⋆ R) mX →
                (∀ mF, (Eq (hsF.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
                  cell64 outLenPtr outLenF ⋆ R) mF → Q (rv, ()) mF) →
                ∃ m1', (Eq m1' ⋆ region ch2LPtr 8) mX ∧ doneC (rv, ()) m1' :=
              fun {rv v hsF outLenF mX} hmX hq => by
                obtain ⟨m1', hR1, hm1'⟩ := stackalloc_exit_cell64
                  (by fperm hmX : (cell64 ch2LPtr v ⋆ _) mX)
                exact ⟨m1', hR1, hdoneC (rv, ()) m1' (hExit2 (by fperm hm1') hq)⟩
            have hSub : (BitVec.ofNat 64 outCap - BitVec.ofNat 64 ccsOff).toNat =
                outCap - ccsOff := by
              rw [BitVec.toNat_sub_of_le (by
                rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                exact hCcsLe),
                BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hSid2c : hs2c.legacy_session_id_len.toNat ≤ 32 := by
              rw [hhs2c]; split <;> exact hSid2
            have hHr2c : hs2c.hrr_received ≠ 0#8 := by
              rw [hhs2c]; split <;> exact hH2
            have hSidEmp :
                (if hs2c.hrr_received ≠ 0#8 ∨ hsPtr + 2280#64 = 0#64 then emp else
                  Eq ((List.replicate hs2c.legacy_session_id_len.toNat 0).At
                    (hsPtr + 2280#64))) = emp := ite_eq_left (Or.inl hHr2c)
            sym => fsteps; ftactic =>
            refine FC.Head.head_wpRoInd_call
              (vs := (hsPtr, hsPtr + 2280#64, hs2c.legacy_session_id_len.setWidth 64,
                outPtr + BitVec.ofNat 64 ccsOff, ch2LPtr,
                BitVec.ofNat 64 outCap - BitVec.ofNat 64 ccsOff, ()))
              ?_ (hBuildCh _ mCh _ _ ?_)
            · simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero]
            dsimp only [bsslBuildChRecSpec]
            by_cases hBadPtr : hsPtr = 0#64 ∨ outPtr + BitVec.ofNat 64 ccsOff = 0#64 ∨
                ch2LPtr = 0#64 ∨ 32 < (hs2c.legacy_session_id_len.setWidth 64).toNat
            · rw [ite_eq_left hBadPtr]
              sym => fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call
                  (vs := (hsPtr, 80#32, outPtr, outLenPtr, 1#8, ()))
                  (by simp [vals, Arg.val])
                  (hEmit _ mCh _ _ ⟨hs2c, _, by fperm hChM, fun hs3 m3 hst3 _ hd3 hla3 hm3 => ?_⟩)
                sym => fsteps; tactic =>
                  exact hExitCh (hsF := hs3) (outLenF := 0#64) (by rw [hOutSpEq]; fperm hm3)
                    fun mF hmF => hFailCh hs3 mF hst3 hd3 hla3 hmF
            · rw [ite_eq_right hBadPtr]
              refine ⟨hs2c, List.replicate hs2c.legacy_session_id_len.toNat 0, 0#64,
                Eq (recBs.At recPtr) ⋆ region outPtr ccsOff ⋆ cell64 outLenPtr 0#64 ⋆
                  cell64 ptBPtr ptBuf ⋆ cell64 ptCPtr ptCap ⋆ R,
                hSid2c, by rw [hhs2c]; split <;> exact hSni2,
                by rw [hhs2c]; split <;> exact hAl2,
                by rw [hhs2c]; split <;> exact hCk2,
                by simp [bv_zext_toNat (by decide : 8 ≤ 64)], by omega,
                fun h0 => absurd h0 hHr2c, hPtrNN,
                by rw [hSidEmp, sep_emp, hSub]; fperm hChM,
                fun hs3 ch2L m3 => ⟨fun _ hm3 => ?_,
                  fun hCapC _ hMask3 hCh1 hLen3 hm3 => ?_⟩⟩
              · rw [hSidEmp, sep_emp, hSub] at hm3
                clear hChM
                sym => fsteps; ftactic =>
                  refine FC.Head.head_wpRoInd_call
                    (vs := (hsPtr, 80#32, outPtr, outLenPtr, 1#8, ()))
                    (by simp [vals, Arg.val])
                    (hEmit _ m3 _ _ ⟨hs3, _, by fperm hm3, fun hs4 m4 hst4 _ hd4 hla4 hm4 => ?_⟩)
                  sym => fsteps; tactic =>
                    exact hExitCh (hsF := hs4) (outLenF := 0#64) (by rw [hOutSpEq]; fperm hm4)
                      fun mF hmF => hFailCh hs4 mF hst4 hd4 hla4 hmF
              · rw [hSidEmp, sep_emp, hSub] at hm3
                have hReg3 : (Eq (hs3.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                    region outPtr outCap ⋆ cell64 ch2LPtr ch2L ⋆ cell64 outLenPtr 0#64 ⋆
                    cell64 ptBPtr ptBuf ⋆ cell64 ptCPtr ptCap ⋆ R) m3 := by
                  have := hrr_ch2_merge_reg outPtr outCap ccsOff hCcsLe (by omega)
                    (by omega) _ rfl _ m3 (by fperm hm3); fperm this
                have hMaskEq : chRecExtMask hs2c = chRecExtMask hs2 := by
                  rw [hhs2c]; split <;> rfl
                have hMsgEq2 : chRecMsgLen hs2c (hs2c.legacy_session_id_len.setWidth
                    64).toNat = chRecMsgLen hs2 hs2.legacy_session_id_len.toNat := by
                  rw [bv_zext_toNat (by decide : 8 ≤ 64), hhs2c]; split <;> rfl
                clear hm3 hChM
                sym => fsteps; tactic =>
                  rename_i hmFin
                  refine hExitCh (hsF := hs3) (outLenF := BitVec.ofNat 64 ccsOff + ch2L)
                    (by fperm hmFin) fun mF hmF => ?_
                  apply hOkCh hs3 (BitVec.ofNat 64 ccsOff + ch2L) mF hCh1
                    (hMask3.trans hMaskEq)
                  · rw [hLen3, hMsgEq2, bv64_ofNat_add_eq (by omega)]
                    dsimp only [ccsOff]; congr 1; omega
                  · exact hmF
        · have hNotHrr := hHrr; have hQ2 := hQ1.2 hNotHrr
          sym => ro_step_grp; ftactic =>
          refine wpRoInd_join (ts := []) (fun () mJ => m2 = mJ) ?_ ?_
          · intro _ _
            by_cases h1 : hs.hrr_received ≠ 0#8
            · have := (bv8_zext32_ne_zero _).mpr h1; sym => fsteps; tactic => rfl
            · have h1' : hs.hrr_received = 0#8 := Classical.not_not.mp h1
              have h1z : BitVec.setWidth 32 hs.hrr_received = 0#32 := by rw [h1']; rfl
              by_cases h2 : hs2.hrr_received = 0#8
              · have h2z : BitVec.setWidth 32 hs2.hrr_received = 0#32 := by rw [h2]; rfl
                sym => fsteps; tactic => rfl
              · have := (bv8_zext32_ne_zero _).mpr h2
                by_cases h3 : hs2.state ≠ 2#32
                · sym => fsteps; tactic => rfl
                · have h3' : hs2.state = 2#32 := Classical.not_not.mp h3
                  have h4 : outLen2 ≠ 0#64 := fun hz => hNotHrr ⟨h1', h2, h3', hz⟩
                  sym => fsteps; tactic => rfl
          intro ⟨⟩ _ rfl
          by_cases hFin : hs2.state = 14#32 ∧ 0 < outLen2.toNat ∧ outLen2.toNat ≤ 64
          · rcases hFin with ⟨hst14, holPos, holLe⟩
            have : 0#64 < outLen2 := by rw [BitVec.lt_def]; simp; exact holPos
            have : ¬ (64#64 < outLen2) := by rw [BitVec.lt_def]; simp; omega
            sym => fsteps; ftactic =>
              rename_i mS0 hmS0
              refine FC.Head.head_wpRoInd_call
                (vs := (hsPtr, ptBuf, outPtr, outLenPtr, outLen2, ()))
                (by simp [vals, Arg.val])
                (hSealFin _ mS0 _ _ ⟨hs2, outCap, 0#64, _, by fperm hmS0,
                  fun rcF hs3 outLen3 m3 hm3 => ?_⟩)
              sym => fsteps; tactic =>
                exact hExit2 (hsF := hs3) (outLenF := outLen3) (by fperm hm3)
                  fun mF hmF => hQ2.1 ⟨hst14, holPos, holLe⟩ rcF hs3 outLen3 mF hmF
          · by_cases h1 : hs2.state ≠ 14#32
            · sym => fsteps; tactic =>
                exact hExit2 (hsF := hs2) (outLenF := outLen2) (by fperm hm2')
                  fun mF hmF => hQ2.2 hFin mF hmF
            · have h1' : hs2.state = 14#32 := Classical.not_not.mp h1
              by_cases h2 : outLen2 = 0#64
              · subst h2; sym => fsteps; tactic =>
                  exact hExit2 (hsF := hs2) (outLenF := 0#64) (by fperm hm2')
                    fun mF hmF => hQ2.2 hFin mF hmF
              · have h2p : 0#64 < outLen2 := by
                  rw [BitVec.lt_def]; have : outLen2.toNat ≠ 0 :=
                    fun hz => h2 (BitVec.eq_of_toNat_eq hz); simp; omega
                have h3 : 64#64 < outLen2 := by
                  rw [BitVec.lt_def]; simp; by_cases hle : outLen2.toNat ≤ 64
                  · have hpos : 0 < outLen2.toNat := by
                      have : outLen2.toNat ≠ 0 := fun hz => h2 (BitVec.eq_of_toNat_eq hz); omega
                    exact absurd ⟨h1', hpos, hle⟩ hFin
                  · omega
                sym => fsteps; tactic =>
                  exact hExit2 (hsF := hs2) (outLenF := outLen2) (by fperm hm2')
                    fun mF hmF => hQ2.2 hFin mF hmF
      · sym => fsteps; tactic =>
          exact hExit2 (hsF := hs2) (outLenF := outLen2) (by fperm hm2')
            fun mF hmF => (hQ mrc hs2 outLen2).1 hmrc1 mF hmF

/-- `bssl_tls13_client_recv_record` plaintext path (`READ_SERVER_HELLO{,_AFTER_HRR}`): enforces
version (`-70`), 16 KiB overflow (`-22`), alert (`21` → `process_alert`, `close_notify → -10`),
non-HS interleaving reject (`≠ 22 → -10`), empty-record cap `32`, and valid HS dispatch to
`cw_run_hs_msgs` + HRR compat CCS / CH2 emission (`bssl_tls13_build_client_hello_rec`). -/
public theorem bssl_tls13_client_recv_record_plain_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hReadU16 : Γ.Has "cw_read_u16" cwReadU16Spec)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hEnsure : Γ.Has "cw_ensure_hs_buf" cwEnsureHsBufSpec)
    (hAlert : Γ.Has "bssl_tls13_process_alert" bsslProcessAlertSpec)
    (hCwFail : Γ.Has "cw_fail" cwFailSpec)
    (hRunHs : Γ.Has "cw_run_hs_msgs" cwRunHsMsgsSpec)
    (hBuildCh : Γ.Has "bssl_tls13_build_client_hello_rec" bsslBuildChRecSpec)
    (hSealFin : Γ.Has "cw_seal_client_fin" cwSealClientFinSpec)
    (hsPtr recPtr recLen outPtr outLenPtr oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (ctype b1 b2 b3 b4 : UInt8) (body : List UInt8) (outCap : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hd0 : hs.dead = 0#8) (hPlainSt : hs.state = 0#32 ∨ hs.state = 2#32)
    (hNotCcs : ctype ≠ 20) (hnnRec : recPtr ≠ 0#64) (hnnRec5 : recPtr + 5#64 ≠ 0#64)
    (_hnnOut : outPtr ≠ 0#64) (hnnOutLen : outLenPtr ≠ 0#64) (hnnHs : hsPtr ≠ 0#64)
    (hPtrNN : hsPtr + 2280#64 ≠ 0#64)
    (hLen : 5 + body.length = recLen.toNat) (_hMax : recLen.toNat < 2 ^ 64)
    (hBody : (Spec.decodeU16BE [b3, b4]).getD 0 = body.length) (hOutCapMax : outCap < 2 ^ 64)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq ((ctype :: b1 :: b2 :: b3 :: b4 :: body).At recPtr) ⋆
      region outPtr outCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : let recBs := ctype :: b1 :: b2 :: b3 :: b4 :: body
      if b1 ≠ 3 then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 70#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (-70#32, ()) m'
      else if 16384 < body.length then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 22#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (-22#32, ()) m'
      else if ctype = 21 then
        ∀ (arc : BitVec 32) (hs' : SSL_HANDSHAKE) m',
          (body = [1, 0] →
            arc = -10#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = 10#32) →
          (body.length ≠ 2 → arc = -50#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8) →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (arc, ()) m'
      else if ctype ≠ 22 then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 10#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'
      else if body.length = 0 then
        let c' := hs.empty_record_count + 1#8
        if 32 < c'.toNat then
          ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 10#32 →
            (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
              cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'
        else ∀ (hs1 : SSL_HANDSHAKE) m', (∃ b c, hs1 = (hs.set_hs_buf b).set_hs_buf_cap c) →
            (Eq ((hs1.set_empty_record_count c').At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
              region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (2#32, ()) m'
      else
        ∀ (mrc : BitVec 32) (hs2 : SSL_HANDSHAKE) (outLen2 : BitVec 64),
          (mrc ≠ 1#32 → ∀ mF, (Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr outLen2 ⋆ R) mF → Q (mrc, ()) mF) ∧
          (mrc = 1#32 →
            (hs.hrr_received = 0#8 ∧ hs2.hrr_received ≠ 0#8 ∧ hs2.state = 2#32 ∧ outLen2 = 0#64 →
              outCap = max hs2.work_cap.toNat 512 ∧ hs2.legacy_session_id_len.toNat ≤ 32 ∧
              hs2.sni_len.toNat ≤ 64 ∧ hs2.alpn_len.toNat ≤ 32 ∧ hs2.hrr_cookie_len.toNat ≤ 126 ∧
              (∀ (hs3 : SSL_HANDSHAKE) m3, hs3.state = 255#32 → hs3.dead = 1#8 →
                hs3.last_alert = 80#32 →
                (Eq (hs3.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
                  cell64 outLenPtr 0#64 ⋆ R) m3 → Q (-80#32, ()) m3) ∧
              (∀ (hs3 : SSL_HANDSHAKE) (outLen3 : BitVec 64) m3,
                hs3.ch1_sent = 1#8 → hs3.ch_exts_sent_mask = chRecExtMask hs2 →
                outLen3 = BitVec.ofNat 64 ((if hs2.ccs_sent = 0#8 then 6 else 0) + 5 +
                  chRecMsgLen hs2 hs2.legacy_session_id_len.toNat) →
                (Eq (hs3.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
                  cell64 outLenPtr outLen3 ⋆ R) m3 → Q (1#32, ()) m3)) ∧
            (¬ (hs.hrr_received = 0#8 ∧ hs2.hrr_received ≠ 0#8 ∧
                hs2.state = 2#32 ∧ outLen2 = 0#64) →
              (hs2.state = 14#32 ∧ 0 < outLen2.toNat ∧ outLen2.toNat ≤ 64 →
                ∀ (rcF : BitVec 32) (hs3 : SSL_HANDSHAKE) (outLen3 : BitVec 64) m3,
                  (Eq (hs3.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
                    cell64 outLenPtr outLen3 ⋆ R) m3 → Q (rcF, ()) m3) ∧
              (¬ (hs2.state = 14#32 ∧ 0 < outLen2.toNat ∧ outLen2.toNat ≤ 64) →
                ∀ mF, (Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtr outCap ⋆
                  cell64 outLenPtr outLen2 ⋆ R) mF → Q (1#32, ()) mF)))) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  by_cases hG : b1 ≠ 3 ∨ 16384 < body.length ∨ ctype = 21 ∨ ctype ≠ 22 ∨ body.length = 0
  · refine client_recv_plain_guard_wp ro Γ Ψ hReadU16 hEmit hEnsure hAlert hCwFail
      hsPtr recPtr recLen outPtr outLenPtr oldOutLen hs ctype b1 b2 b3 b4 body outCap R m
      hd0 hPlainSt hNotCcs hnnRec hnnRec5 hnnOutLen hnnHs hLen hBody hG hm Q X ?_
    rcases hG with h | h | h | h | h
    · rw [ite_eq_left h] at hQ ⊢; exact hQ
    · by_cases h1 : b1 ≠ 3
      · rw [ite_eq_left h1] at hQ ⊢; exact hQ
      · rw [ite_eq_right h1, ite_eq_left h] at hQ ⊢; exact hQ
    · by_cases h1 : b1 ≠ 3
      · rw [ite_eq_left h1] at hQ ⊢; exact hQ
      · by_cases h2 : 16384 < body.length
        · rw [ite_eq_right h1, ite_eq_left h2] at hQ ⊢; exact hQ
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h] at hQ ⊢; exact hQ
    · by_cases h1 : b1 ≠ 3
      · rw [ite_eq_left h1] at hQ ⊢; exact hQ
      · by_cases h2 : 16384 < body.length
        · rw [ite_eq_right h1, ite_eq_left h2] at hQ ⊢; exact hQ
        · by_cases h3 : ctype = 21
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hQ ⊢; exact hQ
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h] at hQ ⊢
            exact hQ
    · by_cases h1 : b1 ≠ 3
      · rw [ite_eq_left h1] at hQ ⊢; exact hQ
      · by_cases h2 : 16384 < body.length
        · rw [ite_eq_right h1, ite_eq_left h2] at hQ ⊢; exact hQ
        · by_cases h3 : ctype = 21
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hQ ⊢; exact hQ
          · by_cases h4 : ctype ≠ 22
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at hQ ⊢
              exact hQ
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
                ite_eq_left h] at hQ ⊢; exact hQ
  · simp only [not_or, not_lt, Classical.not_not] at hG
    rcases hG with ⟨rfl, hLe16k, hNe21, rfl, hBlNz⟩
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, show ¬ (16384 < body.length) by omega,
      hNe21, hBlNz] at hQ
    exact client_recv_plain_hs_wp ro Γ Ψ hReadU16 hEmit hEnsure hRunHs hBuildCh hSealFin
      hsPtr recPtr recLen outPtr outLenPtr oldOutLen hs b2 b3 b4 body outCap R m
      hd0 hPlainSt hnnRec hnnHs hPtrNN hLen hLe16k hBlNz hBody hOutCapMax hm Q X hQ
set_option maxHeartbeats 750000 in
/-- `bssl_tls13_client_recv_record` encrypted path (`allow_plain = 0`): validates buffer capacity
(`pt_cap < rec_body + 8 → -22`), opens via `bssl_tls_open_record` (propagating open alerts),
routes inner alerts (`21`, zeroing `pt_buf`), rejects non-HS inner ctypes (`≠ 22`, zeroing `pt_buf`
and returning `-10`), and dispatches inner HS (`22`) to `cw_run_hs_msgs` + `cw_seal_client_fin`. -/
public theorem bssl_tls13_client_recv_record_enc_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hReadU16 : Γ.Has "cw_read_u16" cwReadU16Spec)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hEnsure : Γ.Has "cw_ensure_hs_buf" cwEnsureHsBufSpec)
    (hOpen : Γ.Has "bssl_tls_open_record" bsslOpenRecordSpec)
    (hAlert : Γ.Has "bssl_tls13_process_alert" bsslProcessAlertSpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCwFail : Γ.Has "cw_fail" cwFailSpec)
    (hRunHs : Γ.Has "cw_run_hs_msgs" cwRunHsMsgsSpec)
    (hSealFin : Γ.Has "cw_seal_client_fin" cwSealClientFinSpec)
    (hsPtr recPtr recLen outPtr outLenPtr oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (ctype b1 b2 b3 b4 : UInt8) (body : List UInt8)
    (ptBufPtr : BitVec 64) (ptCap outCap : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hd0 : hs.dead = 0#8) (hEncSt : hs.state ≠ 255#32 ∧ hs.state ≠ 0#32 ∧ hs.state ≠ 2#32)
    (hNotCcs : ctype ≠ 20) (hnnRec : recPtr ≠ 0#64) (hnnHs : hsPtr ≠ 0#64)
    (hnnOutLen : outLenPtr ≠ 0#64)
    (hLen : 5 + body.length = recLen.toNat) (_hMax : recLen.toNat < 2 ^ 64)
    (hBody : (Spec.decodeU16BE [b3, b4]).getD 0 = body.length)
    (hPtCapMax : ptCap < 2 ^ 64)
    (hEnsPt : ∀ (hs1 : SSL_HANDSHAKE) (b c : BitVec 64),
      (∃ b0 c0, hs1 = (hs.set_hs_buf b0).set_hs_buf_cap c0) → b = ptBufPtr ∧ c.toNat = ptCap)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq ((ctype :: b1 :: b2 :: b3 :: b4 :: body).At recPtr) ⋆
      region ptBufPtr ptCap ⋆ region outPtr outCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : let recBs := ctype :: b1 :: b2 :: b3 :: b4 :: body
      if ptBufPtr = 0#64 ∨ ptCap < body.length + 8 then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 22#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region ptBufPtr ptCap ⋆
            region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (-22#32, ()) m'
      else
        ∀ (orc : BitVec 64) (inCt : BitVec 8) (ptBs : List UInt8) (_decLen : BitVec 64),
          (orc.toInt < 0 → ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 →
            hs'.last_alert = (-orc).setWidth 32 →
            (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region ptBufPtr ptCap ⋆
              region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
            Q (-((-orc).setWidth 32), ()) m') ∧
          (¬ (orc.toInt < 0) →
            (inCt = 21#8 → ∀ (arc : BitVec 32) (hs' : SSL_HANDSHAKE) m',
              (ptBs = [1, 0] → arc = -10#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8) →
              (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region ptBufPtr ptCap ⋆
                region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (arc, ()) m') ∧
            (inCt ≠ 21#8 → inCt ≠ 22#8 → ∀ (hs' : SSL_HANDSHAKE) m',
              hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 10#32 →
              (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region ptBufPtr ptCap ⋆
                region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m') ∧
            (inCt = 22#8 → ∀ (mrc : BitVec 32) (hs2 : SSL_HANDSHAKE) (outLen2 : BitVec 64),
              (mrc ≠ 1#32 → ∀ mF, (Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
                region ptBufPtr ptCap ⋆ region outPtr outCap ⋆
                cell64 outLenPtr outLen2 ⋆ R) mF → Q (mrc, ()) mF) ∧
              (mrc = 1#32 → hs2.state ≠ 2#32 →
                (hs2.state = 14#32 ∧ 0 < outLen2.toNat ∧ outLen2.toNat ≤ 64 →
                  ∀ (rcF : BitVec 32) (hs3 : SSL_HANDSHAKE) (outLen3 : BitVec 64) m3,
                    (Eq (hs3.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region ptBufPtr ptCap ⋆
                      region outPtr outCap ⋆ cell64 outLenPtr outLen3 ⋆ R) m3 → Q (rcF, ()) m3) ∧
                (¬ (hs2.state = 14#32 ∧ 0 < outLen2.toNat ∧ outLen2.toNat ≤ 64) →
                  ∀ mF, (Eq (hs2.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region ptBufPtr ptCap ⋆
                    region outPtr outCap ⋆ cell64 outLenPtr outLen2 ⋆ R) mF → Q (1#32, ()) mF))))) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  rcases hEncSt with ⟨hstLive, hst0, hst2⟩
  have hge5 : ¬ (recLen < 5#64) := by rw [BitVec.lt_def]; simp; omega
  obtain ⟨hRecEq, hBodyBv, hBodyLt⟩ := rec_u16_body_eq b3 b4 body recLen hLen hBody
  have hNotCcs32 : BitVec.setWidth 32 ctype.toBitVec ≠ 20#32 := uint8_ne_zext32 hNotCcs (by decide)
  let recBs : List UInt8 := ctype :: b1 :: b2 :: b3 :: b4 :: body
  have hfitRec : recBs.length ≤ 2 ^ 64 := by simp [recBs]; omega
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body
  sym => ro_step_grp; ftactic =>
  rename_i m0 hm0
  refine FC.Head.wpRoInd_unroll_group fun _ _ => ?_
  sym => ro_step_grp; ftactic =>
  refine wpRoInd_join (ts := [i32]) (fun (vAp, ()) m_ => vAp = 0#32 ∧ m0 = m_) ?_ ?_
  · intro _ _; sym => fsteps; tactic => exact ⟨rfl, rfl⟩
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => fsteps; ftactic =>
  have hsp : (Eq ((b3 :: b4 :: body).At (recPtr + 3#64)) ⋆
      (Eq (([ctype, b1, b2] : List UInt8).At recPtr) ⋆ Eq (hs.At hsPtr) ⋆
        region ptBufPtr ptCap ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R)) m0 := by
    have h0 : (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region ptBufPtr ptCap ⋆
        region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m0 := by framecalc
    dsimp only [recBs] at h0
    rw [rec_split_hdr_u16 recPtr ctype b1 b2 b3 b4 body (by omega)] at h0; fperm h0
  refine FC.Head.head_wpRoInd_call (vs := (recPtr + 3#64, ()))
    (by simp [vals, Arg.val]) (hReadU16 _ m0 _ _ ⟨b3, b4, body, _, hsp, by omega, ?_⟩)
  clear hsp
  have hRec0 : BitVec.ofInt 8 (Int.ofBytes
      (List.take 1 (ctype :: b1 :: b2 :: b3 :: b4 :: body))) = ctype.toBitVec :=
    FC.ofInt_ofBytes_singleton ctype
  have hRec1 : BitVec.ofInt 8 (Int.ofBytes
      (List.take 1 (List.drop 1 (ctype :: b1 :: b2 :: b3 :: b4 :: body)))) = b1.toBitVec :=
    FC.ofInt_ofBytes_singleton b1
  sym => fsteps; ftactic =>
    rename_i ptBPtr _ _ _ _ _ _ doneB hdoneB mB hmB ptCPtr _ _ _ _ _ _ doneC hdoneC mE hmE
    have h0' : (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region ptBufPtr ptCap ⋆
        region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m0 := by framecalc
    have hEnsPre : (Eq (hs.At hsPtr) ⋆ cell64 ptBPtr 0#64 ⋆ cell64 ptCPtr 0#64 ⋆
        (Eq (recBs.At recPtr) ⋆ region ptBufPtr ptCap ⋆ region outPtr outCap ⋆
          cell64 outLenPtr 0#64 ⋆ R)) mE := by
      have h := stackalloc2_merge h0' hmB hmE; framecalc
    refine FC.Head.head_wpRoInd_call (vs := (hsPtr, ptBPtr, ptCPtr, ()))
      (by simp [vals, Arg.val])
      (hEnsure _ mE _ _ ⟨hs, 0#64, 0#64, _, hEnsPre, fun hs1 ptBuf ptCapBv m1 hHs1 hm1 => ?_⟩)
    clear hmE hEnsPre h0'
    obtain ⟨rfl, hCapEq⟩ := hEnsPt hs1 ptBuf ptCapBv hHs1
    have hExit2 : ∀ {rv : BitVec 32} {hsF : SSL_HANDSHAKE} {outLenF : BitVec 64} {mX : Mem 64},
        (cell64 ptBPtr ptBuf ⋆ cell64 ptCPtr ptCapBv ⋆ Eq (hsF.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆
          region ptBuf ptCap ⋆ region outPtr outCap ⋆ cell64 outLenPtr outLenF ⋆ R) mX →
        (∀ mF, (Eq (hsF.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region ptBuf ptCap ⋆
          region outPtr outCap ⋆ cell64 outLenPtr outLenF ⋆ R) mF → Q (rv, ()) mF) →
        ∃ mC', (Eq mC' ⋆ region ptCPtr 8) mX ∧ doneB (rv, ()) mC' :=
      fun hmX hq => stackalloc2_exit hdoneB (by fperm hmX) hq
    by_cases hBadPt : ptBuf = 0#64 ∨ ptCap < body.length + 8
    · rw [ite_eq_left hBadPt] at hQ
      rcases hBadPt with rfl | hSmall
      · sym => fsteps; fcall! hEmit; fsteps; tactic =>
          exact hExit2 (hsF := _) (outLenF := 0#64) (by framecalc)
            fun mF hmF => hQ _ mF ‹_› ‹_› ‹_› hmF
      · have hLt : ptCapBv <
            (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)).setWidth 64 + 8#64 := by
          rw [hBodyBv, BitVec.lt_def, hCapEq, BitVec.toNat_add, BitVec.toNat_ofNat,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : body.length + 8 < 2 ^ 64)]; exact hSmall
        sym => fsteps <;> (fcall! hEmit; fsteps; tactic =>
          exact hExit2 (hsF := _) (outLenF := 0#64) (by framecalc)
            fun mF hmF => hQ _ mF ‹_› ‹_› ‹_› hmF)
    · rw [ite_eq_right hBadPt] at hQ; simp only [not_or, not_lt] at hBadPt
      rcases hBadPt with ⟨hnnPt, hGePt⟩
      have hNotLt : ¬ (ptCapBv <
          (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)).setWidth 64 + 8#64) := by
        rw [hBodyBv, BitVec.lt_def, hCapEq, BitVec.toNat_add, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : body.length + 8 < 2 ^ 64)]; omega
      sym => ro_step_grp; ftactic =>
        refine FC.Head.wpRoInd_unroll_group fun _ _ => ?_
        sym => fsteps; ftactic =>
        rename_i itPtr _ _ _ _ _ _ doneIt hdoneIt _ _ mI hmI
          dlPtr _ _ _ _ _ _ doneDl hdoneDl _ _ mO hmO
        have hOpenPre : (Eq (hs1.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region ptBuf ptCap ⋆
            cell64 dlPtr 0#64 ⋆ cell (t := i8) itPtr 0#8 ⋆
            (region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ cell64 ptBPtr ptBuf ⋆
              cell64 ptCPtr ptCapBv ⋆ R)) mO := by
          have h := stackalloc2_merge hm1 hmI hmO; framecalc
        sym => fsteps; ftactic =>
        refine wpRoInd_open_read_aead (hsPtr := hsPtr) (recPtr := recPtr) (outPtPtr := ptBuf)
          (outLenPtr := dlPtr) (outTypePtr := itPtr) (oldLen := 0#64) (oldType := 0#8)
          (hs := hs1) (recBs := recBs) (outCap := ptCap) hOpen
          ?_ ?_ ?_ ?_ ?_ ?_ hOpenPre ?_
        · simp [Arg.val, recBs]; omega
        · simp [Arg.val]
        · rfl
        · rfl
        · simp [Arg.val]
        · simp [Arg.val]
        intro orc aead' ptBs tailCap decLen inCt m2 hptL hsum hm2
        have hMergePt : ∀ {bs : List UInt8} {P : Mem 64 → Prop} {mX : Mem 64},
            bs.length = decLen.toNat → (Eq (bs.At ptBuf) ⋆ region (ptBuf + decLen) tailCap ⋆ P) mX →
            (region ptBuf ptCap ⋆ P) mX := fun {bs P mX} hbsL hmX => by
          have hsp : region ptBuf ptCap =
              (region ptBuf decLen.toNat ⋆ region (ptBuf + decLen) tailCap) := by
            conv => lhs; rw [show ptCap = decLen.toNat + tailCap by omega]
            simpa [show BitVec.ofNat 64 decLen.toNat = decLen from
              by apply BitVec.eq_of_toNat_eq; simp] using
              region_split (n1 := decLen.toNat) (n2 := tailCap) (by omega)
          rw [hsp]
          have h1 : (region ptBuf decLen.toNat ⋆ (region (ptBuf + decLen) tailCap ⋆ P)) mX :=
            sep_mono (fun _ hx => ⟨bs, hbsL, hx.symm⟩) (by fperm hmX : (Eq (bs.At ptBuf) ⋆ _) mX)
          fperm h1
        by_cases hneg : orc.toInt < 0
        · have hslt : BitVec.slt orc 0#64 = true := by simp [BitVec.slt, hneg]
          sym => fsteps; fcall! hEmit; fsteps; tactic =>
            have hM := hMergePt hptL (by fperm hm)
            obtain ⟨mD', hRD, hmD'⟩ := stackalloc_exit_cell64
              (by fperm hM : (cell64 dlPtr decLen ⋆ _) _)
            refine ⟨mD', hRD, ?_⟩
            sym => fsteps; tactic =>
              obtain ⟨mI', hRI, hmI'⟩ :=
                stackalloc_exit_u8 (by fperm hmD' : (cell (t := i8) itPtr inCt ⋆ _) _)
              refine ⟨mI', hRI, ?_⟩
              sym => fsteps; tactic =>
                exact hExit2 (hsF := _) (outLenF := 0#64) (by fperm hmI')
                  fun mF hmF => (hQ orc inCt ptBs decLen).1 hneg _ mF ‹_› ‹_› ‹_› hmF
        · have hslt : BitVec.slt orc 0#64 = false := by simp [BitVec.slt, hneg]
          have hQok := (hQ orc inCt ptBs decLen).2 hneg
          by_cases hct21 : inCt = 21#8
          · subst hct21
            sym => fsteps; ftactic =>
              refine wpRoInd_call_process_alert (alertBs := ptBs) hAlert hnnHs hnnPt hnnOutLen
                ?_ rfl rfl rfl rfl (by fperm hm2) ?_
              · simpa [Arg.val] using hptL
              intro arc hs2 m3 _ hcn _ hm3
              sym => fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call (vs := (ptBuf, decLen, ()))
                  (by simp [vals, Arg.val])
                  (hMemzero _ m3 _ _ ⟨_, by fperm (sep_mono (P' := region ptBuf decLen.toNat)
                    (fun _ hx => ⟨ptBs, hptL, hx.symm⟩)
                    (by fperm hm3 : (Eq (ptBs.At ptBuf) ⋆ _) m3)),
                    fun m4 hm4 => ?_⟩)
                have hm4' := hMergePt (bs := List.replicate decLen.toNat 0) (by simp) (by fperm hm4)
                clear hm4 hm3
                by_cases harc0 : arc = 0#32
                · subst harc0; sym => fsteps; fcall! hCwFail; fsteps; tactic =>
                    obtain ⟨mD', hRD, hmD'⟩ := stackalloc_exit_cell64
                      (by fperm hm : (cell64 dlPtr decLen ⋆ _) _)
                    refine ⟨mD', hRD, ?_⟩
                    sym => fsteps; tactic =>
                      obtain ⟨mI', hRI, hmI'⟩ := stackalloc_exit_u8
                        (by fperm hmD' : (cell (t := i8) itPtr 21#8 ⋆ _) _)
                      refine ⟨mI', hRI, ?_⟩
                      sym => fsteps; tactic =>
                        exact hExit2 (hsF := _) (outLenF := 0#64) (by fperm hmI') fun mF hmF =>
                          hQok.1 rfl (-10#32) _ mF (fun _ => ⟨rfl, ‹_›, ‹_›⟩) hmF
                · sym => fsteps; tactic =>
                    obtain ⟨mD', hRD, hmD'⟩ := stackalloc_exit_cell64
                      (by fperm hm4' : (cell64 dlPtr decLen ⋆ _) _)
                    refine ⟨mD', hRD, ?_⟩
                    sym => fsteps; tactic =>
                      obtain ⟨mI', hRI, hmI'⟩ := stackalloc_exit_u8
                        (by fperm hmD' : (cell (t := i8) itPtr 21#8 ⋆ _) _)
                      refine ⟨mI', hRI, ?_⟩
                      sym => fsteps; tactic =>
                        exact hExit2 (hsF := hs2) (outLenF := 0#64) (by fperm hmI') fun mF hmF =>
                          hQok.1 rfl arc hs2 mF (fun h => absurd (hcn h).1 harc0) hmF
          · have hct21_32 : inCt.setWidth 32 ≠ 21#32 := fun h => hct21 (by
              apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
              rwa [bv_zext_toNat (by decide : 8 ≤ 32)] at this)
            by_cases hct22 : inCt ≠ 22#8
            · have hct22_32 : inCt.setWidth 32 ≠ 22#32 := fun h => hct22 (by
                apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
                rwa [bv_zext_toNat (by decide : 8 ≤ 32)] at this)
              sym => fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call (vs := (ptBuf, decLen, ()))
                  (by simp [vals, Arg.val])
                  (hMemzero _ m2 _ _ ⟨_, by fperm (sep_mono (P' := region ptBuf decLen.toNat)
                    (fun _ hx => ⟨ptBs, hptL, hx.symm⟩)
                    (by fperm hm2 : (Eq (ptBs.At ptBuf) ⋆ _) m2)),
                    fun m3 hm3 => ?_⟩)
                have hm3' := hMergePt (bs := List.replicate decLen.toNat 0) (by simp) (by fperm hm3)
                clear hm3
                sym => fsteps; fcall! hEmit; fsteps; tactic =>
                  obtain ⟨mD', hRD, hmD'⟩ := stackalloc_exit_cell64
                    (by fperm hm : (cell64 dlPtr decLen ⋆ _) _)
                  refine ⟨mD', hRD, ?_⟩
                  sym => fsteps; tactic =>
                    obtain ⟨mI', hRI, hmI'⟩ := stackalloc_exit_u8
                      (by fperm hmD' : (cell (t := i8) itPtr inCt ⋆ _) _)
                    refine ⟨mI', hRI, ?_⟩
                    sym => fsteps; tactic =>
                      exact hExit2 (hsF := _) (outLenF := 0#64) (by fperm hmI') fun mF hmF =>
                        hQok.2.1 hct21 hct22 _ mF ‹_› ‹_› ‹_› hmF
            · have hct22Eq : inCt = 22#8 := Classical.not_not.mp hct22; subst hct22Eq
              sym => fsteps; ftactic =>
                rename_i mR hmR
                let hsR := (((hs1.set_read_aead aead').set_empty_record_count
                  0#8).set_warning_alert_count 0#8).set_consec_ccs_count 0#8
                obtain ⟨mD', hRD, hmD'⟩ := stackalloc_exit_cell64
                  (by framecalc : (cell64 dlPtr decLen ⋆ (cell (t := i8) itPtr 22#8 ⋆
                    (Eq (hsR.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ Eq (ptBs.At ptBuf) ⋆
                      region (ptBuf + decLen) tailCap ⋆ region outPtr outCap ⋆
                      cell64 outLenPtr 0#64 ⋆ cell64 ptBPtr ptBuf ⋆
                      cell64 ptCPtr ptCapBv ⋆ R))) mR)
                refine ⟨mD', hRD, ?_⟩
                sym => fsteps; ftactic =>
                obtain ⟨mI', hRI, hmI'⟩ := stackalloc_exit_u8 hmD'
                refine ⟨mI', hRI, ?_⟩
                sym => fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call
                  (vs := (hsPtr, ptBuf, decLen, outPtr, outLenPtr, ()))
                  (by simp [vals, Arg.val])
                  (hRunHs _ mI' _ _ ⟨hsR, ptBs, outCap, 0#64, _, hptL, by fperm hmI',
                    fun mrc hs2 outLen2 m3 hNoHrr2 hm3 => ?_⟩)
                have hst2' : hs2.state ≠ 2#32 := by
                  rcases hHs1 with ⟨b_, c_, rfl⟩; exact hNoHrr2 ⟨hst0, hst2⟩
                have hm3' := hMergePt hptL (by fperm hm3)
                clear hm3 hmR hmI' hmD'
                by_cases hmrc1 : mrc = 1#32
                · subst hmrc1
                  have hQ3 := (hQok.2.2 rfl 1#32 hs2 outLen2).2 rfl hst2'
                  sym => ro_step_grp; ftactic =>
                  refine wpRoInd_join (ts := []) (fun () mJ => m3 = mJ) ?_ ?_
                  · intro _ _; sym => fsteps <;> tactic => rfl
                  intro ⟨⟩ _ rfl
                  by_cases hFin : hs2.state = 14#32 ∧ 0 < outLen2.toNat ∧ outLen2.toNat ≤ 64
                  · rcases hFin with ⟨hst14, holPos, holLe⟩
                    have : 0#64 < outLen2 := by rw [BitVec.lt_def]; simp; exact holPos
                    have : ¬ (64#64 < outLen2) := by rw [BitVec.lt_def]; simp; omega
                    sym => fsteps; fcall! hSealFin; fsteps; tactic =>
                      exact hExit2 (hsF := _) (outLenF := _) (by framecalc)
                        fun mF hmF => hQ3.1 ⟨hst14, holPos, holLe⟩ _ _ _ mF hmF
                  · have hDisjFin : hs2.state ≠ 14#32 ∨ outLen2 = 0#64 ∨ 64 < outLen2.toNat :=
                      Classical.byContradiction fun h => hFin
                        ⟨Classical.byContradiction fun h1 => h (Or.inl h1),
                         by have hnz : outLen2 ≠ 0#64 := fun h2 => h (Or.inr (Or.inl h2))
                            have : outLen2.toNat ≠ 0 :=
                              fun hz => hnz (BitVec.eq_of_toNat_eq hz); omega,
                         by have : ¬ (64 < outLen2.toNat) := fun h3 => h (Or.inr (Or.inr h3))
                            omega⟩
                    rcases hDisjFin with h1 | h2 | h3
                    · sym => fsteps; tactic =>
                        exact hExit2 (hsF := hs2) (outLenF := outLen2) (by fperm hm3')
                          fun mF hmF => hQ3.2 hFin mF hmF
                    · subst h2; sym => fsteps <;> tactic =>
                        exact hExit2 (hsF := hs2) (outLenF := 0#64) (by fperm hm3')
                          fun mF hmF => hQ3.2 hFin mF hmF
                    · have : 64#64 < outLen2 := by rw [BitVec.lt_def]; simp; exact h3
                      sym => fsteps <;> tactic =>
                        exact hExit2 (hsF := hs2) (outLenF := outLen2) (by fperm hm3')
                          fun mF hmF => hQ3.2 hFin mF hmF
                · sym => fsteps; tactic =>
                    exact hExit2 (hsF := hs2) (outLenF := outLen2) (by fperm hm3')
                      fun mF hmF => (hQok.2.2 rfl mrc hs2 outLen2).1 hmrc1 mF hmF

@[expose] public def bsslClientRecvRecSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, recPtr, recLen, _outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (recBs : List UInt8) (oldOutLen : BitVec 64) (R : Mem 64 → Prop),
      recBs.length = recLen.toNat ∧
      (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R) m ∧
      ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (stepOut : BitVec 64) m',
        hs'.read_buf = hs.read_buf → hs'.read_buf_cap = hs.read_buf_cap →
        hs'.read_buf_len = hs.read_buf_len →
        (Eq (hs'.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ cell64 outLenPtr stepOut ⋆ R) m' →
        Q (rc, ()) m'

/-- `bssl_tls13_client_feed_bytes` null/dead/uninitialized `read_buf` guard (`→ -80`). -/
public theorem bssl_tls13_client_feed_bytes_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr dataPtr dataLen outPtr outLenPtr outCap oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hBad : hsPtr = 0#64 ∨ hs.dead ≠ 0#8 ∨ hs.state = 255#32 ∨
      hs.read_buf = 0#64 ∨ hs.read_buf_cap.toNat < 5 ∨ outLenPtr = 0#64)
    (hm : ((if hsPtr = 0#64 then emp else Eq (hs.At hsPtr)) ⋆
      (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', ((if hsPtr = 0#64 then emp else Eq (hs.At hsPtr)) ⋆
      (if outLenPtr = 0#64 then emp else cell64 outLenPtr 0#64) ⋆ R) m' → Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_feed_bytes_body
      (hsPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q X := by
  unfold Func.wpRoInd bssl_tls13_client_feed_bytes_body
  refine wpRoInd_join (fun () m1 => ((if hsPtr = 0#64 then emp else Eq (hs.At hsPtr)) ⋆
      (if outLenPtr = 0#64 then emp else cell64 outLenPtr 0#64) ⋆ R) m1) ?_ ?_
  · intro J hJ
    by_cases hOL : outLenPtr = 0#64
    · simp only [hOL, ↓reduceIte, sep_emp] at hm hJ ⊢; sym => fsteps; framecalc
    · simp only [hOL, ↓reduceIte] at hm hJ ⊢; sym => fsteps; framecalc
  intro ⟨⟩ m1 hm1
  by_cases hH0 : hsPtr = 0#64
  · subst hH0; sym => fsteps; framecalc
  simp only [hH0, ↓reduceIte] at hm1 hQ
  by_cases hOL : outLenPtr = 0#64
  · subst hOL; simp only [↓reduceIte, sep_emp] at hm1 hQ; sym => fsteps <;> framecalc
  simp only [hOL, ↓reduceIte] at hm1 hQ
  rcases hBad with h | hdead | hst | hrb0 | hrcap | hol0
  · exact absurd h hH0
  · have := (bv8_zext32_ne_zero _).mpr hdead; sym => fsteps <;> framecalc
  · sym => fsteps <;> framecalc
  · sym => fsteps <;> framecalc
  · have : hs.read_buf_cap < 5#64 := by rw [BitVec.lt_def]; simp; exact hrcap
    sym => fsteps <;> framecalc
  · exact absurd hol0 hOL

set_option maxHeartbeats 750000 in
/-- `bssl_tls13_client_feed_bytes` streaming byte-accumulator & record-dispatch loop:
rejects buffer overflow (`-22`), appends incoming bytes into `hs->read_buf`, rejects oversized
records (`rbody > 16704 → -22`), cleanly pauses on partial records returning `1`, and dispatches
complete records to `bssl_tls13_client_recv_record` while shifting remaining bytes down. -/
public theorem bssl_tls13_client_feed_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec)
    (hReadU16 : Γ.Has "cw_read_u16" cwReadU16Spec)
    (hRecvRec : Γ.Has "bssl_tls13_client_recv_record" bsslClientRecvRecSpec)
    (hsPtr dataPtr dataLen outPtr outLenPtr outCap oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (rbBs dataBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hLive : hsPtr ≠ 0#64 ∧ hs.dead = 0#8 ∧ hs.state ≠ 255#32 ∧ hs.read_buf ≠ 0#64 ∧
      5 ≤ hs.read_buf_cap.toNat ∧ outLenPtr ≠ 0#64)
    (hRbL : rbBs.length = hs.read_buf_cap.toNat)
    (hLenLe : hs.read_buf_len.toNat ≤ hs.read_buf_cap.toNat)
    (hCapMax : hs.read_buf_cap.toNat < 2 ^ 64) (hDataL : dataBs.length = dataLen.toNat)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (rbBs.At hs.read_buf) ⋆
      (if dataPtr = 0#64 then emp else Eq (dataBs.At dataPtr)) ⋆
      region outPtr outCap.toNat ⋆ cell64 outLenPtr oldOutLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : let dataMem := if dataPtr = 0#64 then emp else Eq (dataBs.At dataPtr)
      if hs.read_buf_cap.toNat - hs.read_buf_len.toNat < dataLen.toNat then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 →
          hs'.last_alert = 22#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (rbBs.At hs.read_buf) ⋆ dataMem ⋆
            region outPtr outCap.toNat ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (-22#32, ()) m'
      else
        ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (rbBs' : List UInt8) (totOut : BitVec 64) m',
          rbBs'.length = hs.read_buf_cap.toNat →
          ((rc = -22#32 ∧ hs'.state = 255#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = 22#32) ∨
           (rc.toInt < 0) ∨ (rc = 1#32 ∧ totOut.toNat ≤ outCap.toNat)) →
          (Eq (hs'.At hsPtr) ⋆ Eq (rbBs'.At hs.read_buf) ⋆ dataMem ⋆
            region outPtr outCap.toNat ⋆
            cell64 outLenPtr totOut ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_feed_bytes_body
      (hsPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q X := by
  rcases hLive with ⟨hnnHs, hd0, hstLive, hnnRb, hCap5, hnnOL⟩
  have hNotLt5 : ¬ (hs.read_buf_cap < 5#64) := by rw [BitVec.lt_def]; simp; omega
  have hSubNat : (hs.read_buf_cap - hs.read_buf_len).toNat =
      hs.read_buf_cap.toNat - hs.read_buf_len.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hLenLe)]
  let dataMem : Mem 64 → Prop := if dataPtr = 0#64 then emp else Eq (dataBs.At dataPtr)
  unfold Func.wpRoInd bssl_tls13_client_feed_bytes_body
  refine wpRoInd_join (fun () m0 => (Eq (hs.At hsPtr) ⋆ Eq (rbBs.At hs.read_buf) ⋆ dataMem ⋆
      region outPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) m0) ?_ ?_
  · intro J hJ; sym => fsteps; tactic => dsimp only [dataMem]; framecalc
  intro ⟨⟩ m0 hm0
  refine FC.Head.wpRoInd_unroll_group fun _ _ => ?_
  by_cases hovf : hs.read_buf_cap.toNat - hs.read_buf_len.toNat < dataLen.toNat
  · rw [ite_eq_left hovf] at hQ
    have hgt : hs.read_buf_cap - hs.read_buf_len < dataLen := by
      rw [BitVec.lt_def, hSubNat]; exact hovf
    sym => fsteps <;> (fcall! hEmit; fsteps; tactic =>
      exact hQ _ _ ‹_› ‹_› ‹_› (by dsimp only [dataMem] at *; framecalc))
  · rw [ite_eq_right hovf] at hQ
    have hnotgt : ¬ (hs.read_buf_cap - hs.read_buf_len < dataLen) := by
      rw [BitVec.lt_def, hSubNat]; exact hovf
    have hFits : hs.read_buf_len.toNat + dataLen.toNat ≤ hs.read_buf_cap.toNat := by omega
    sym => ro_step_grp; ftactic =>
    refine wpRoInd_join (ts := []) (fun () m1 => ∃ (hs1 : SSL_HANDSHAKE) (rb1 : List UInt8),
        hs1.read_buf = hs.read_buf ∧ hs1.read_buf_cap = hs.read_buf_cap ∧
        hs1.read_buf_len.toNat ≤ hs.read_buf_cap.toNat ∧ rb1.length = hs.read_buf_cap.toNat ∧
        (Eq (hs1.At hsPtr) ⋆ Eq (rb1.At hs.read_buf) ⋆ dataMem ⋆
          region outPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) m1) ?_ ?_
    · intro J hJ
      by_cases hApp : 0 < dataLen.toNat ∧ dataPtr ≠ 0#64
      · rcases hApp with ⟨hdPos, hnnD⟩
        have : 0#64 < dataLen := by rw [BitVec.lt_def]; simp; exact hdPos
        simp only [dataMem, hnnD, ↓reduceIte] at hm0 hJ ⊢
        sym => fsteps; ftactic =>
          have hF := sep_slice_focus hs.read_buf rbBs hs.read_buf_cap.toNat
            hs.read_buf_len.toNat dataLen.toNat
            (Eq (hs.At hsPtr) ⋆ Eq (dataBs.At dataPtr) ⋆ region outPtr outCap.toNat ⋆
              cell64 outLenPtr 0#64 ⋆ R)
            m0 hRbL hFits (by omega) (by fperm hm0)
          have hRblEq : BitVec.ofNat 64 hs.read_buf_len.toNat = hs.read_buf_len := by
            apply BitVec.eq_of_toNat_eq; simp
          have hFreg : (region (hs.read_buf + hs.read_buf_len) dataLen.toNat ⋆
              Eq (dataBs.At dataPtr) ⋆
              (Eq ((rbBs.drop (hs.read_buf_len.toNat + dataLen.toNat)).At
                (hs.read_buf + hs.read_buf_len + BitVec.ofNat 64 dataLen.toNat)) ⋆
              Eq ((rbBs.take hs.read_buf_len.toNat).At hs.read_buf) ⋆ Eq (hs.At hsPtr) ⋆
              region outPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m0 := by
            have h1 := sep_mono
              (P' := region (hs.read_buf + BitVec.ofNat 64 hs.read_buf_len.toNat) dataLen.toNat)
              (fun _ h => ⟨_, List.length_take_of_le
                (by rw [List.length_drop, hRbL]; omega), h.symm⟩) hF
            rw [hRblEq] at h1; fperm h1
          refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64]) (bs := [])
            (vs := (hs.read_buf + hs.read_buf_len, dataPtr, dataLen, ())) ?_ ?_
          · simp [vals, Arg.val]
          refine hMemcpy _ m0 _ _ ⟨dataBs, _, hDataL, by fperm hFreg, fun m1 hm1 => ?_⟩
          let rb1 := rbBs.take hs.read_buf_len.toNat ++ dataBs ++
            rbBs.drop (hs.read_buf_len.toNat + dataLen.toNat)
          have hrb1L : rb1.length = hs.read_buf_cap.toNat :=
            slice_update_len rbBs dataBs hs.read_buf_cap.toNat hs.read_buf_len.toNat
              dataLen.toNat hRbL hDataL hFits
          have hm1' : (Eq (hs.At hsPtr) ⋆ Eq (rb1.At hs.read_buf) ⋆ Eq (dataBs.At dataPtr) ⋆
              region outPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) m1 := by
            have hu := slice_unfocus hs.read_buf rbBs dataBs hs.read_buf_cap.toNat
              hs.read_buf_len.toNat dataLen.toNat
              (Eq (hs.At hsPtr) ⋆ Eq (dataBs.At dataPtr) ⋆ region outPtr outCap.toNat ⋆
                cell64 outLenPtr 0#64 ⋆ R)
              m1 hRbL hDataL hFits (by omega) (by rw [hRblEq]; fperm hm1)
            fperm hu
          clear hm1 hFreg hF
          sym => fsteps; tactic =>
            refine ⟨hs.set_read_buf_len (hs.read_buf_len + dataLen), rb1,
              rfl, rfl, ?_, hrb1L, by framecalc⟩
            rw [SSL_HANDSHAKE.set_read_buf_len, BitVec.toNat_add,
              Nat.mod_eq_of_lt (by omega)]; exact hFits
      · by_cases hd0' : dataLen = 0#64
        · subst hd0'; sym => fsteps; tactic => exact ⟨hs, rbBs, rfl, rfl, hLenLe, hRbL, hm0⟩
        · have hdp0 : dataPtr = 0#64 := Classical.byContradiction fun hnn =>
            hApp ⟨by
              have : dataLen.toNat ≠ 0 := fun h => hd0' (BitVec.eq_of_toNat_eq h); omega, hnn⟩
          subst hdp0
          have : 0#64 < dataLen := by
            rw [BitVec.lt_def]
            have : dataLen.toNat ≠ 0 := fun h => hd0' (BitVec.eq_of_toNat_eq h); simp; omega
          sym => fsteps; tactic => exact ⟨hs, rbBs, rfl, rfl, hLenLe, hRbL, hm0⟩
    intro ⟨⟩ m1 ⟨hs1, rb1, hrbEq1, hcapEq1, hlen1, hrb1L, hm1⟩
    let Inv : Nat → Tup Val [i64] → Mem 64 → Prop := fun n (totOut, ()) mL =>
      ∃ (hsL : SSL_HANDSHAKE) (rbL : List UInt8),
        hsL.read_buf = hs.read_buf ∧ hsL.read_buf_cap = hs.read_buf_cap ∧
        hsL.read_buf_len.toNat = n ∧ n ≤ hs.read_buf_cap.toNat ∧
        rbL.length = hs.read_buf_cap.toNat ∧
        totOut.toNat ≤ outCap.toNat ∧
        (Eq (hsL.At hsPtr) ⋆ Eq (rbL.At hs.read_buf) ⋆ dataMem ⋆
          region outPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) mL
    sym => ro_step_grp; ftactic =>
    refine wpRoInd_join (ts := [i64])
      (fun (totOut, ()) mE => ∃ (hsE : SSL_HANDSHAKE) (rbE : List UInt8),
        rbE.length = hs.read_buf_cap.toNat ∧ totOut.toNat ≤ outCap.toNat ∧
        (Eq (hsE.At hsPtr) ⋆ Eq (rbE.At hs.read_buf) ⋆ dataMem ⋆
          region outPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) mE) ?_ ?_
    · intro Jend hJend
      sym => ro_step_grp; ftactic =>
      refine wpRoInd_loop_inv_idx Inv ?_ ?_
      · intro J hJ; sym => fsteps; tactic =>
          exact hJ hs1.read_buf_len.toNat (0#64, ()) m1
            ⟨hs1, rb1, hrbEq1, hcapEq1, rfl, hlen1, hrb1L, Nat.zero_le _, hm1⟩
      · intro J n ⟨totOut, ⟨⟩⟩ mL ⟨hsL, rbL, hrbL, hcapL, hnEq, hnLe, hrbLL, htotLe, hmL⟩ ih
        by_cases hStop : hsL.read_buf_len.toNat < 5 ∨ hsL.state = 14#32
        · rcases hStop with hlt5 | hst14
          · have : hsL.read_buf_len < 5#64 := by rw [BitVec.lt_def]; simp; exact hlt5
            sym => fsteps; tactic => exact ⟨hsL, rbL, hrbLL, htotLe, hmL⟩
          · sym => fsteps <;> tactic => exact ⟨hsL, rbL, hrbLL, htotLe, hmL⟩
        · simp only [not_or, not_lt] at hStop; rcases hStop with ⟨hge5, hne14⟩
          have hNotLt5L : ¬ (hsL.read_buf_len < 5#64) := by rw [BitVec.lt_def]; simp; omega
          rcases rbL with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
            try (simp at hrbLL; omega)
          let rbody : Nat := (Spec.decodeU16BE [b3, b4]).getD 0
          have hrbodyLt : rbody < 65536 := by
            dsimp only [rbody, Spec.decodeU16BE, Option.getD]
            have := b3.toNat_lt; have := b4.toNat_lt; omega
          have hrbody64 : (BitVec.ofNat 16 rbody).setWidth 64 = BitVec.ofNat 64 rbody := by
            apply BitVec.eq_of_toNat_eq
            rw [bv_zext_toNat (by decide : 16 ≤ 64), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hrbodyLt, Nat.mod_eq_of_lt (by omega)]
          sym => fsteps; ftactic =>
            have hsp3 : (Eq ((b3 :: b4 :: rest).At (hs.read_buf + 3#64)) ⋆
                (Eq (([b0, b1, b2] : List UInt8).At hs.read_buf) ⋆ Eq (hsL.At hsPtr) ⋆ dataMem ⋆
                  region outPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) mL := by
              have ht := hmL
              rw [rec_split_hdr_u16 hs.read_buf b0 b1 b2 b3 b4 rest
                (by simp at hrbLL; omega)] at ht; fperm ht
            refine FC.Head.head_wpRoInd_call (vs := (hs.read_buf + 3#64, ()))
              (by simp [vals, Arg.val, hrbL])
              (hReadU16 _ mL _ _ ⟨b3, b4, rest, _, hsp3, by simp at hrbLL; omega, ?_⟩)
            clear hsp3
            by_cases hBig : 16704 < rbody
            · have hBigBv : 16704#64 < (BitVec.ofNat 16 rbody).setWidth 64 := by
                rw [hrbody64, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : rbody < 2 ^ 64)]; exact hBig
              sym => fsteps <;> (fcall! hEmit; fsteps; tactic =>
                exact hQ (-22#32) _ _ 0#64 _ hrbLL (Or.inl ⟨rfl, ‹_›, ‹_›, ‹_›⟩)
                  (by dsimp only [dataMem] at *; framecalc))
            · have hNotBig : ¬ (16704#64 < (BitVec.ofNat 16 rbody).setWidth 64) := by
                rw [hrbody64, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : rbody < 2 ^ 64)]; exact hBig
              let rlen := 5 + rbody
              have hRlenEq : 5#64 + (BitVec.ofNat 16 rbody).setWidth 64 = BitVec.ofNat 64 rlen := by
                rw [hrbody64]; exact bv64_ofNat_add_eq (by omega)
              by_cases hPart : hsL.read_buf_len.toNat < rlen
              · have hPartBv :
                    hsL.read_buf_len < 5#64 + (BitVec.ofNat 16 rbody).setWidth 64 := by
                  rw [hRlenEq, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  exact hPart
                sym => fsteps; tactic => exact ⟨hsL, _, hrbLL, htotLe, hmL⟩
              · have hNotPart :
                    ¬ (hsL.read_buf_len < 5#64 + (BitVec.ofNat 16 rbody).setWidth 64) := by
                  rw [hRlenEq, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  exact hPart
                let rbCur := b0 :: b1 :: b2 :: b3 :: b4 :: rest
                have hrbCurL : rbCur.length = hs.read_buf_cap.toNat := hrbLL
                sym => ro_step_grp; ftactic =>
                  rename_i sPtr _ _ _ _ _ _ doneS hdoneS _ _ mS hmS
                  have hSM : (Eq (hsL.At hsPtr) ⋆ Eq (rbCur.At hs.read_buf) ⋆
                      cell64 sPtr 0#64 ⋆ dataMem ⋆
                      region outPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) mS := by
                    have : (Eq mL ⋆ cell64 sPtr 0#64) mS := by framecalc
                    obtain ⟨_, mSt, hu, hd, rfl, hSt⟩ := sep_iff.mp this
                    have := sep_iff.mpr ⟨mL, mSt, hu, hd, hmL, hSt⟩; fperm this
                  refine wpRoInd_join (ts := [i64]) (fun (_, ()) m_ => mS = m_) ?_ ?_
                  · intro _ _; sym => fsteps <;> tactic => rfl
                  rintro ⟨dst, ⟨⟩⟩ _ rfl
                  sym => fsteps; ftactic =>
                    have hSpR : Eq (rbCur.At hs.read_buf) =
                        (Eq ((rbCur.take rlen).At hs.read_buf) ⋆
                          Eq ((rbCur.drop rlen).At (hs.read_buf + BitVec.ofNat 64 rlen))) := by
                      have hrlLe : rlen ≤ rbCur.length := by omega
                      have htkL : (rbCur.take rlen).length = rlen := List.length_take_of_le hrlLe
                      conv => lhs; rw [← List.take_append_drop rlen rbCur]
                      rw [Mem.At_append_sep _ _ hs.read_buf
                        (by simp [htkL, List.length_drop]; omega), htkL]
                    have hRecPre := hSM; rw [hSpR] at hRecPre
                    refine FC.Head.head_wpRoInd_call
                      (vs := (hsPtr, hs.read_buf, BitVec.ofNat 64 rlen, dst, sPtr, ()))
                      (by simp only [vals, Arg.val, hrbL,
                        show (5 : BitVec 64) + BitVec.setWidth 64
                            (BitVec.ofNat 16 ((Spec.decodeU16BE [b3, b4]).getD 0)) =
                          BitVec.ofNat 64 rlen from hRlenEq,
                        show BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 from rfl,
                        BitVec.add_zero])
                      (hRecvRec _ mS _ _ ⟨hsL, rbCur.take rlen, 0#64, _,
                        by rw [List.length_take_of_le (by omega), BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega)],
                        by fperm hRecPre, fun rc hsL2 stepOut m2 hrb2 hcap2 hlen2 hm2 => ?_⟩)
                    have hm2' : (Eq (hsL2.At hsPtr) ⋆ Eq (rbCur.At hs.read_buf) ⋆
                        cell64 sPtr stepOut ⋆ dataMem ⋆
                        region outPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) m2 := by
                      rw [hSpR]; fperm hm2
                    clear hm2 hRecPre hSM hmS
                    let rem := hsL.read_buf_len.toNat - rlen
                    have hRemBv : hsL2.read_buf_len - (5#64 + (BitVec.ofNat 16 rbody).setWidth 64) =
                        BitVec.ofNat 64 rem := by
                      rw [hlen2, hRlenEq]; apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_sub_of_le
                        (by rw [BitVec.le_def, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega)]; omega),
                        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                    sym => ro_step_grp; ftactic =>
                    refine wpRoInd_join (ts := []) (fun () mC => ∃ rbC : List UInt8,
                        rbC.length = hs.read_buf_cap.toNat ∧
                        (Eq (hsL2.At hsPtr) ⋆ Eq (rbC.At hs.read_buf) ⋆
                          cell64 sPtr stepOut ⋆ dataMem ⋆
                          region outPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) mC) ?_ ?_
                    · intro _ _
                      by_cases hrem0 : rem = 0
                      · have : hsL2.read_buf_len - (5#64 + (BitVec.ofNat 16 rbody).setWidth 64) =
                            0#64 := by rw [hRemBv, hrem0]
                        sym => fsteps; tactic => exact ⟨rbCur, hrbLL, hm2'⟩
                      · have hremPos :
                            0#64 < hsL2.read_buf_len -
                              (5#64 + (BitVec.ofNat 16 rbody).setWidth 64) := by
                          rw [hRemBv]; exact bv64_ofNat_pos (by omega) (by omega)
                        let InvI : Nat → Tup Val [i64] → Mem 64 → Prop := fun k (idx, ()) mI =>
                          idx.toNat ≤ rem ∧ k = rem - idx.toNat ∧
                          ∃ rbI : List UInt8, rbI.length = hs.read_buf_cap.toNat ∧
                            (Eq (hsL2.At hsPtr) ⋆ Eq (rbI.At hs.read_buf) ⋆
                              cell64 sPtr stepOut ⋆ dataMem ⋆
                              region outPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) mI
                        sym => ro_step_grp; ftactic =>
                        refine wpRoInd_loop_inv_idx InvI ?_ ?_
                        · intro JI hJI; sym => fsteps; tactic =>
                            exact hJI rem (0#64, ()) m2 ⟨Nat.zero_le _, rfl, rbCur, hrbLL, hm2'⟩
                        · intro JI k ⟨idx, ⟨⟩⟩ mI ⟨hidxLe, hkEq, rbI, hrbIL, hmI⟩ ihI
                          by_cases hlt : idx.toNat < rem
                          · have hltBv :
                                idx < hsL2.read_buf_len -
                                  (5#64 + (BitVec.ofNat 16 rbody).setWidth 64) := by
                              rw [hRemBv, BitVec.lt_def, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega)]; exact hlt
                            have hfitRb : rbI.length ≤ 2 ^ 64 := by omega
                            have hRlenIdx :
                                (5#64 + (BitVec.ofNat 16 rbody).setWidth 64 + idx).toNat =
                                rlen + idx.toNat := by
                              rw [hRlenEq, BitVec.toNat_add, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega : rlen < 2 ^ 64),
                                Nat.mod_eq_of_lt (by omega)]
                            have hSrcLt : rlen + idx.toNat < rbI.length := by omega
                            have hDstLt : idx.toNat < rbI.length := by omega
                            have hrbI_eq : hsL2.read_buf = hs.read_buf := hrb2.trans hrbL
                            sym => fsteps; tactic =>
                              refine ihI (rem - (idx + 1#64).toNat) (idx + 1#64, ()) _ ?_
                                ⟨?_, rfl, _, ?_, by framecalc⟩
                              · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]; omega
                              · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]; omega
                              · fold_pk; simp [hrbIL]; omega
                          · have hnotlt :
                                ¬ (idx < hsL2.read_buf_len -
                                  (5#64 + (BitVec.ofNat 16 rbody).setWidth 64)) := by
                              rw [hRemBv, BitVec.lt_def, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega)]; exact hlt
                            sym => fsteps; tactic => exact ⟨rbI, hrbIL, hmI⟩
                    intro ⟨⟩ mC ⟨rbC, hrbCL, hmC⟩
                    sym => ro_step_grp; ftactic =>
                      rename_i mU hmU
                      refine wpRoInd_join (ts := [i64])
                        (fun (vTot, ()) m_ => vTot.toNat ≤ outCap.toNat ∧ mU = m_) ?_ ?_
                      · intro _ _
                        by_cases hTotOk : ¬ (outCap < totOut + stepOut)
                        · sym => fsteps; tactic =>
                            refine ⟨?_, rfl⟩; rw [BitVec.lt_def] at hTotOk; omega
                        · have hTotBad : outCap < totOut + stepOut := Classical.not_not.mp hTotOk
                          sym => fsteps; tactic => exact ⟨htotLe, rfl⟩
                      rintro ⟨totOut2, ⟨⟩⟩ _ ⟨htot2Le, rfl⟩
                      by_cases hRcNeg : rc.toInt < 0
                      · have hslt : BitVec.slt rc 0#32 = true := by simp [BitVec.slt, hRcNeg]
                        sym => fsteps; ftactic =>
                          rename_i mOut hmOut
                          obtain ⟨mF, hRF, hmF⟩ := stackalloc_exit_cell64
                            (by framecalc : (cell64 sPtr stepOut ⋆ _) mOut)
                          refine ⟨mF, hRF, ?_⟩
                          sym => fsteps; tactic =>
                            exact hQ rc _ rbC totOut2 mF hrbCL (Or.inr (Or.inl hRcNeg))
                              (by dsimp only [dataMem] at *; framecalc)
                      · have hslt : BitVec.slt rc 0#32 = false := by simp [BitVec.slt, hRcNeg]
                        sym => fsteps; ftactic =>
                          obtain ⟨mF, hRF, hmF⟩ := stackalloc_exit_cell64
                            (by framecalc : (cell64 sPtr stepOut ⋆ _) mU)
                          refine ⟨mF, hRF, ?_⟩
                          sym => fsteps; tactic =>
                            refine ih rem (totOut2, ()) mF (by omega)
                              ⟨hsL2.set_read_buf_len (BitVec.ofNat 64 rem), rbC,
                                hrb2.trans hrbL, hcap2.trans hcapL,
                                by rw [SSL_HANDSHAKE.set_read_buf_len, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (by omega)],
                                by omega, hrbCL, htot2Le,
                                by dsimp only [bytes, dataMem] at *; rw [hRemBv] at hmF; fperm hmF⟩
    rintro ⟨totOutE, ⟨⟩⟩ mE ⟨hsE, rbE, hrbEL, htotELe, hmE⟩
    sym => fsteps; tactic =>
      exact hQ 1#32 hsE rbE totOutE _ hrbEL (Or.inr (Or.inr ⟨rfl, htotELe⟩))
        (by dsimp only [dataMem] at *; framecalc)

/-! ## 2. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 uint8_ne_zext32
#assert_std3 wpRoInd_call_process_alert
#assert_std3 bssl_tls13_client_recv_record_dead_wp
#assert_std3 bssl_tls13_client_recv_record_ccs_wp
#assert_std3 bssl_tls13_client_recv_record_plain_wp
#assert_std3 bssl_tls13_client_recv_record_enc_wp
#assert_std3 bssl_tls13_client_feed_bytes_dead_wp
#assert_std3 bssl_tls13_client_feed_bytes_wp

end

end LeanQbe.T.Examples.BoringSsl.Proofs.WireApp
