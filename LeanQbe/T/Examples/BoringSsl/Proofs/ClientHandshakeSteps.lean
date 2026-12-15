/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Record
public import LeanQbe.T.Examples.BoringSsl.Proofs.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Proofs.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.Proofs.ClientHandshake
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.Handshake
public import LeanQbe.T.Examples.BoringSsl.FullMod
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL TLS 1.3 Active Client Handshake Step Verification (`Proofs.ClientHandshakeSteps`)

FrameCalc V2.9 (`<= std3`, `0` ISA imports, `0` legacy C191 casts) verification of every active
client TLS 1.3 handshake step in `BoringSsl.Handshake`, explicitly refining `BoringSsl.Spec`:
`bssl_parse_tls13_sh_raw`, `hs_sh_handle_hrr`, `hs_step_server_hello`, `hs_step_encrypted_ext`,
`hs_step_cert`, `hs_step_cert_verify`, and `hs_step_server_finished`, plus concrete `*_nonvacuous`
witnesses and `#assert_std3` audits.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.ClientHandshakeSteps

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.Handshake LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Proofs.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.ClientHandshake
open scoped LeanQbe.T.FC

public section

/-! ## 1. Shared Byte / Array / Struct Helpers & Modular Callee Specifications -/

/-- Big-endian `u16` at byte offset `off` inside `bs` (0-padded out of bounds). -/
@[expose] public def readU16At (bs : List UInt8) (off : Nat) : BitVec 16 :=
  readU16Bv (bs.getD off 0) (bs.getD (off + 1) 0)

/-- Big-endian `u24` at byte offset `off` inside `bs` (0-padded out of bounds). -/
@[expose] public def readU24At (bs : List UInt8) (off : Nat) : BitVec 32 :=
  readU24Bv (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0)

private theorem drop_take2_eq (bs : List UInt8) (off : Nat) (h : off + 2 ≤ bs.length) :
    (bs.drop off).take 2 = [bs.getD off 0, bs.getD (off + 1) 0] := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons, List.drop_eq_getElem_cons h1,
    List.take_succ_cons, List.take_zero]
  simp [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1]

private theorem drop_take3_eq (bs : List UInt8) (off : Nat) (h : off + 3 ≤ bs.length) :
    (bs.drop off).take 3 = [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0] := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons, List.drop_eq_getElem_cons h1,
    List.take_succ_cons, List.drop_eq_getElem_cons h2, List.take_succ_cons, List.take_zero]
  simp [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2]

private theorem mk_hs_read_u16 {Γ : Env}
    (hU16 : ∀ xs m P E, HsReadU16Spec xs m P E → Γ "hs_read_u16" [i64] [i16] xs m P E)
    {base : BitVec 64} {bs : List UInt8} {off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + 2 ≤ bs.length) (hmax : bs.length < 2 ^ 64) (hm : (Eq (bs.At base) ⋆ R) m) :
    ∀ (xs : Tup Val [i64]) P E, (xs.1 = base + BitVec.ofNat 64 off ∧ P (readU16At bs off, ()) m) →
      Γ "hs_read_u16" [i64] [i16] xs m P E := by
  rintro ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
  have hf := sep_slice_focus base bs bs.length off 2 R m rfl hfit hmax hm
  rw [drop_take2_eq bs off hfit] at hf
  exact hU16 _ _ _ _ ⟨bs.getD off 0, bs.getD (off + 1) 0, _, hf, hP⟩

private theorem mk_hs_read_u24 {Γ : Env}
    (hU24 : ∀ xs m P E, HsReadU24Spec xs m P E → Γ "hs_read_u24" [i64] [i32] xs m P E)
    {base : BitVec 64} {bs : List UInt8} {off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + 3 ≤ bs.length) (hmax : bs.length < 2 ^ 64) (hm : (Eq (bs.At base) ⋆ R) m) :
    ∀ (xs : Tup Val [i64]) P E, (xs.1 = base + BitVec.ofNat 64 off ∧ P (readU24At bs off, ()) m) →
      Γ "hs_read_u24" [i64] [i32] xs m P E := by
  rintro ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
  have hf := sep_slice_focus base bs bs.length off 3 R m rfl hfit hmax hm
  rw [drop_take3_eq bs off hfit] at hf
  exact hU24 _ _ _ _ ⟨bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0, _, hf, hP⟩

private theorem bv16_zext32_eq_iff (a b : BitVec 16) :
    BitVec.setWidth 32 a = BitVec.setWidth 32 b ↔ a = b :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by
    have := congrArg BitVec.toNat h
    rwa [bv_zext_toNat (by decide), bv_zext_toNat (by decide)] at this), fun h => h ▸ rfl⟩

private theorem bv16_zext64_toNat (a : BitVec 16) : (BitVec.setWidth 64 a).toNat = a.toNat :=
  bv_zext_toNat (by decide) a
private theorem bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem bv16_zext64_eq_ofNat (v : BitVec 16) :
    BitVec.setWidth 64 v = BitVec.ofNat 64 v.toNat := BitVec.eq_of_toNat_eq (by
  have hlt := v.isLt; rw [bv_zext_toNat (by decide), bv64_ofNat_toNat (by omega)])
private theorem bv64_add_2 (p : Nat) :
    BitVec.ofNat 64 p + 2 = BitVec.ofNat 64 (p + 2) := by bv_omega
private theorem bv64_add_3 (p : Nat) :
    BitVec.ofNat 64 p + 3 = BitVec.ofNat 64 (p + 3) := by bv_omega
private theorem bv64_next_ext (p : Nat) (v : BitVec 16) :
    BitVec.ofNat 64 p + 4 + BitVec.setWidth 64 v = BitVec.ofNat 64 (p + 4 + v.toNat) := by
  rw [bv16_zext64_eq_ofNat]; bv_omega

private theorem ofInt_ofBytes_take1 (bs : List UInt8) (off : Nat) (h : off < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes ((bs.drop off).take 1)) = (bs.getD off 0).toBitVec := by
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero]
  simp [List.getD, List.getElem?_eq_getElem h, Int.ofBytes, BitVec.ofInt_natCast]

private theorem load_byte_getD_ro (ro : RoState) (base : BitVec 64) (bs : List UInt8) (off : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hoff : off < bs.length) (hmax : bs.length < 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i8 (base + BitVec.ofNat 64 off) =
      some (bs.getD off 0).toBitVec := by
  simpa [List.getD, List.getElem?_eq_getElem hoff] using
    load_byte_off_ro ro base bs bs.length off R m rfl hoff hmax hm

private theorem list_At_nil (p : BitVec 64) : ([] : List UInt8).At p = ∅ :=
  (eq_empty_eq_emp ▸
    (congrFun (region_zero (a := p)) (([] : List UInt8).At p)).mp ⟨[], rfl, rfl⟩).symm

private abbrev failClosedExpr (hsPtr : BitVec 64) (rc : BitVec 32) : Expr Val Cont [i32] :=
  .group (fun _ => .cons (fun (_ : Tup Val []) => .ret (Arg.var rc, ())) .nil) (fun Js =>
    .let_ { sig := [i32, i32], code := .cmp .slt i32 .bool rfl,
            args := (Arg.var rc, Arg.imm 0#32, ()) } (fun c =>
      .jnz (Arg.var c.1) (.let_ { sig := [i32], code := .neg i32, args := (Arg.var rc, ()) }
        (fun neg => .call (as := [i64, i32]) (bs := []) "bssl_tls13_fail_closed"
          (Arg.var hsPtr, Arg.var neg.1, ()) (fun _ => .jump Js.1 ()))) (.jump Js.1 ())))

private theorem wpRoInd_fail_closed_wrap {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {hsPtr : BitVec 64} {rc : BitVec 32} {m : Mem 64}
    (hFail : ∀ xs m P E, FailClosedSpec xs m P E →
      Γ "bssl_tls13_fail_closed" [i64, i32] [] xs m P E)
    (hNeg : rc.toInt < 0 → ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop), (Eq (hs.At hsPtr) ⋆ R) m ∧
      ∀ hs' m', HsFailClosedPost hs' (-rc) → (Eq (hs'.At hsPtr) ⋆ R) m' → Q (rc, ()) m')
    (hPos : ¬ rc.toInt < 0 → Q (rc, ()) m) : wpRoInd ro Γ Ψ Q X (failClosedExpr hsPtr rc) m := by
  dsimp only [failClosedExpr, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i32]
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩; refine ⟨fun hlt => ?_, fun hge => hJ () m (hPos ?_)⟩
  · have hneg : rc.toInt < 0 := by
      simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_true_eq] at hlt; exact hlt
    obtain ⟨hs, R, hm, hQ⟩ := hNeg hneg
    exact ⟨fun _ m' => ∃ hs', HsFailClosedPost hs' (-rc) ∧ (Eq (hs'.At hsPtr) ⋆ R) m', X,
      hFail _ _ _ _ ⟨hs, R, hm, fun hs' m' hfc hm' => ⟨hs', hfc, hm'⟩⟩,
      fun _ m' ⟨hs', hfc, hm'⟩ => hJ () m' (hQ hs' m' hfc hm'), fun _ _ _ _ h => h⟩
  · simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_false_iff_not] at hge; exact hge

private theorem bind_eq4 {α β γ δ : Type _} {P : α → β → γ → δ → Prop}
    (a : α) (b : β) (c : γ) (d : δ) (_ : P a b c d) :
    ∃ a' b' c' d', a = a' ∧ b = b' ∧ c = c' ∧ d = d' := ⟨a, b, c, d, rfl, rfl, rfl, rfl⟩

private theorem wpRoInd_fail_closed_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {hsPtr inPtr : BitVec 64} {rc : BitVec 32}
    {hs1 : SSL_HANDSHAKE} {msg : List UInt8} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Ok : SSL_HANDSHAKE → Prop}
    (hFail : ∀ xs m P E, FailClosedSpec xs m P E →
      Γ "bssl_tls13_fail_closed" [i64, i32] [] xs m P E)
    (hrc : rc.toInt < 0 ∨ (rc = 1#32 ∧ Ok hs1))
    (hm1 : (Eq (hs1.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m1)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) m',
      ((rc.toInt < 0 ∧ HsFailClosedPost hs' (-rc)) ∨ (rc = 1#32 ∧ Ok hs')) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m') :
    wpRoInd ro Γ Ψ Q X (failClosedExpr hsPtr rc) m1 :=
  wpRoInd_fail_closed_wrap hFail
    (fun hneg => ⟨hs1, Eq (msg.At inPtr) ⋆ R, by fperm hm1, fun hs2 m2 hfc hm2 =>
      hQ rc hs2 m2 (Or.inl ⟨hneg, hfc⟩) (by fperm hm2)⟩)
    (fun hpos => hrc.elim (fun hneg => absurd hneg hpos) (fun hok => hQ rc hs1 m1 (Or.inr hok) hm1))

private theorem wpRoInd_if_zero_ret80 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {rc : BitVec 32} {cont : Expr Val Cont [i32]} {m : Mem 64}
    (h0 : rc = 0#32 → Q (-80#32, ()) m) (h1 : rc ≠ 0#32 → wpRoInd ro Γ Ψ Q X cont m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl,
               args := (Arg.var rc, Arg.imm 0#32, ()) } (fun c => .jnz (Arg.var c.1)
        (.let_ { sig := [i32], code := .neg i32, args := (Arg.imm 80#32, ()) }
          (fun n => .ret (Arg.var n.1, ()))) cont)) m := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i32]
  exact ⟨fun h => h0 (by simpa using h), fun h => h1 (by simpa using h)⟩

private theorem wpRoInd_if_zero_jump80 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {rc : BitVec 32} {d : Cont [i32]} {cont : Expr Val Cont [i32]}
    {m : Mem 64} (h0 : rc = 0#32 → d (-80#32, ()) m)
    (h1 : rc ≠ 0#32 → wpRoInd ro Γ Ψ Q X cont m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl,
               args := (Arg.var rc, Arg.imm 0#32, ()) } (fun c => .jnz (Arg.var c.1)
        (.let_ { sig := [i32], code := .neg i32, args := (Arg.imm 80#32, ()) }
          (fun n => .jump d (Arg.var n.1, ()))) cont)) m := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i32]
  exact ⟨fun h => h0 (by simpa using h), fun h => h1 (by simpa using h)⟩

private theorem wpRoInd_if_eq1_u64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {v : BitVec 64} {eT eF : Expr Val Cont [i32]} {m : Mem 64}
    (hT : v = 1#64 → wpRoInd ro Γ Ψ Q X eT m) (hF : v ≠ 1#64 → wpRoInd ro Γ Ψ Q X eF m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .cmp .eq i64 .bool rfl,
               args := (Arg.var v, Arg.imm 1#64, ()) } (fun c => .jnz (Arg.var c.1) eT eF)) m := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun h => hT (by simpa using h), fun h => hF (by simpa using h)⟩

private theorem wpRoInd_nonrec_join1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {as : List Ty} {K : Tup Val as → Expr Val Cont [i32]}
    {body : Tup Cont [as] → Expr Val Cont [i32]} {m : Mem 64}
    (h : ∀ (J : Cont as), (∀ x m', wpRoInd ro Γ Ψ Q X (K x) m' → J x m') →
      wpRoInd ro Γ Ψ Q X (body (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (fun _ => .cons K .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J hJ

private theorem wpRoInd_let_add64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i32]}
    {m : Mem 64} (hk : wpRoInd ro Γ Ψ Q X (k (a + b, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64, args := (Arg.var a, Arg.imm b, ()) } k) m := hk

private theorem wpRoInd_set_state_wait_ret1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {hsPtr : BitVec 64} {st w : BitVec 32}
    {hs : SSL_HANDSHAKE} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hQ : ∀ m', (Eq (((hs.set_state st).set_wait w).At hsPtr) ⋆ R) m' → Q (1#32, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.store (t := i32) (Arg.imm st) (Arg.var hsPtr)
        (.let_ { sig := [i64, i64], code := .add i64, args := (Arg.var hsPtr, Arg.imm 4#64, ()) }
          (fun p => .store (t := i32) (Arg.imm w) (Arg.var p.1) (.ret (Arg.imm 1#32, ()))))) m := by
  sym => fsteps_nogrp; tactic => first | assumption | exact hQ _ (by assumption)

/-- Shared 3-arg `(hs, msg, len)` callee spec combinator. -/
@[expose] public def HsMsgSpec (P : BitVec 32 → SSL_HANDSHAKE → SSL_HANDSHAKE → Prop) :
    Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (msg : List UInt8) (R : Mem 64 → Prop),
      msg.length = inLen.toNat ∧ inLen.toNat < 2 ^ 64 ∧
      (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m ∧
      ∀ rc (hs' : SSL_HANDSHAKE) m', P rc hs hs' →
        (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m'

/-- Shared inner-step callee spec for 3-arg fail-closed wrapper theorems. -/
@[expose] public def HsStepInnerSpec (Ok : SSL_HANDSHAKE → SSL_HANDSHAKE → Prop) :
    Spec [i64, i64, i64] [i32] :=
  HsMsgSpec (fun rc hs hs' => rc.toInt < 0 ∨ (rc = 1#32 ∧ Ok hs hs'))

/-- Modular callee spec for `bssl_transcript_init_hash(tr, cipher_id)`. -/
@[expose] public def TrInitHashSpec : Spec [i64, i16] [i32] :=
  fun (trPtr, cid, ()) m Q _ =>
    ∃ (tr : SSL_TRANSCRIPT) (R : Mem 64 → Prop), (Eq (tr.At trPtr) ⋆ R) m ∧
      ∀ rc (tr' : SSL_TRANSCRIPT) m',
        (rc = 0#32 ∨ (rc = 1#32 ∧ (cipherFromId? (UInt16.ofBitVec cid)).isSome = true)) →
        (Eq (tr'.At trPtr) ⋆ R) m' → Q (rc, ()) m'

/-- Modular callee spec for `bssl_transcript_update_for_hrr(tr)`. -/
@[expose] public def TrHrrSpec : Spec [i64] [i32] :=
  fun (trPtr, ()) m Q _ => ∃ (tr : SSL_TRANSCRIPT) (R : Mem 64 → Prop), (Eq (tr.At trPtr) ⋆ R) m ∧
    ∀ rc (tr' : SSL_TRANSCRIPT) m',
      (rc = 0#32 ∨ rc = 1#32) → (Eq (tr'.At trPtr) ⋆ R) m' → Q (rc, ()) m'

/-- Modular callee spec for `bssl_tls13_finished_mac(hs, out, out_len, is_server)`. -/
@[expose] public def HsFinishedMacSpec : Spec [i64, i64, i64, i32] [i32] :=
  fun (hsPtr, outPtr, outLenPtr, _isSrv, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (oldOut : List UInt8) (oldLen : BitVec 64) (R : Mem 64 → Prop),
      oldOut.length = hs.hash_len.toNat ∧ (hs.hash_len = 32#8 ∨ hs.hash_len = 48#8) ∧
      (Eq (hs.At hsPtr) ⋆ Eq (oldOut.At outPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m ∧
      ∀ (rc : BitVec 32) (mac : List UInt8) (mLen : BitVec 64) m',
        mac.length = hs.hash_len.toNat →
        (rc = 0#32 ∨ (rc = 1#32 ∧ mLen = BitVec.setWidth 64 hs.hash_len)) →
        (Eq (hs.At hsPtr) ⋆ Eq (mac.At outPtr) ⋆ cell64 outLenPtr mLen ⋆ R) m' →
        Q (rc, ()) m'

/-- Modular callee spec for `.callInd hs->x509_method->verify_peer_cert(hs, msg, len)`. -/
@[expose] public def X509VerifyIndSpec : Spec [i64, i64, i64] [i32] :=
  HsMsgSpec (fun rc hs hs' =>
    (rc = 0#32 ∧ hs'.dead = hs.dead ∧ hs'.last_alert.toNat < 256) ∨
    (rc = 1#32 ∧ hs'.dead = hs.dead ∧ hs'.cert_verified = 1#8 ∧ hs'.state = hs.state))

/-- Modular callee spec for `hs_parse_cert_request(hs, in, in_len)`. -/
@[expose] public def ParseCertReqSpec : Spec [i64, i64, i64] [i32] :=
  HsMsgSpec (fun rc hs hs' => rc = -50#32 ∨ rc = -47#32 ∨ rc = -80#32 ∨
    (rc = 1#32 ∧ hs'.state = 5#32 ∧ hs'.wait = 3#32 ∧ hs'.dead = hs.dead ∧
      hs'.cert_request_seen = 1#8))

/-- Modular callee spec for `bssl_tls13_cert_verify_sig_input(hs, is_srv, out146, out_len)`. -/
@[expose] public def CertVerifySigInputSpec : Spec [i64, i32, i64, i64] [i32] :=
  fun (hsPtr, isSrv, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (oldOut : List UInt8) (oldLen : BitVec 64) (R : Mem 64 → Prop),
      oldOut.length = 146 ∧
      (Eq (hs.At hsPtr) ⋆ Eq (oldOut.At outPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m ∧
      ∀ rc (buf : List UInt8) (oLen : BitVec 64) m', buf.length = 146 →
        (rc = 0#32 ∨ (rc = 1#32 ∧ (oLen = 130#64 ∨ oLen = 146#64) ∧
          ∃ th, (th.length = 32 ∨ th.length = 48) ∧
            buf.take oLen.toNat = certVerifySigInput (isSrv ≠ 0#32) th)) →
        (Eq (hs.At hsPtr) ⋆ Eq (buf.At outPtr) ⋆ cell64 outLenPtr oLen ⋆ R) m' →
        Q (rc, ()) m'

/-- Modular callee spec for `bssl_ed25519_verify(pub32, msg, msg_len, sig64)`. -/
@[expose] public def Ed25519VerifyCallSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (pubPtr, msgPtr, msgLen, sigPtr, ()) m Q _ =>
    ∃ (pub msg sig : List UInt8) (R : Mem 64 → Prop),
      pub.length = 32 ∧ msg.length = msgLen.toNat ∧ msgLen.toNat < 2 ^ 64 ∧ sig.length = 64 ∧
      (Eq (pub.At pubPtr) ⋆ Eq (msg.At msgPtr) ⋆ Eq (sig.At sigPtr) ⋆ R) m ∧
      ∀ rc, (rc = 0#32 ∨ rc = 1#32) → Q (rc, ()) m

private theorem mk_hs_tr_update {Γ : Env}
    (hTrUpd : ∀ xs m P E, TrUpdateSpec xs m P E →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m P E)
    {hsPtr dataPtr : BitVec 64} {hs : SSL_HANDSHAKE} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hmax : bs.length < 2 ^ 64) (hm : (Eq (hs.At hsPtr) ⋆ Eq (bs.At dataPtr) ⋆ R) m) :
    ∀ (xs : Tup Val [i64, i64, i64]) P E,
      (xs.1 = hsPtr + 48#64 ∧ xs.2.1 = dataPtr ∧ xs.2.2.1 = BitVec.ofNat 64 bs.length ∧
        ∀ rc tr' m', (rc = 0#32 ∨ rc = 1#32) →
          (Eq ((hs.set_transcript tr').At hsPtr) ⋆ Eq (bs.At dataPtr) ⋆ R) m' → P (rc, ()) m') →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m P E := by
  rintro ⟨a, d, l, ⟨⟩⟩ P E ⟨ha, hd, hl, hP⟩; dsimp only at ha hd hl; rw [ha, hd, hl]
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 48 248 (Eq (bs.At dataPtr) ⋆ R) m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hm)
  rw [SSL_HANDSHAKE.slice_transcript] at hf
  refine hTrUpd _ _ _ _ ⟨hs.transcript, bs, _, by rw [bv64_ofNat_toNat hmax],
    by rw [bv64_ofNat_toNat hmax]; exact hmax, hf,
    fun mR hmR => ⟨Eq ((hs.toBytes.drop (48 + 248)).At (hsPtr + 48#64 + 248#64)) ⋆
      Eq ((hs.toBytes.take 48).At hsPtr) ⋆ R, by fperm hmR⟩,
    fun rc tr' m' hrc hm' => hP rc tr' m' hrc (by
      have hr := sep_slice_repack hsPtr hs.toBytes tr'.toBytes (hs.set_transcript tr').toBytes
        2752 48 248 (Eq (bs.At dataPtr) ⋆ R) m' (SSL_HANDSHAKE.toBytes_length hs)
        (SSL_TRANSCRIPT.toBytes_length tr') (by decide) (by decide)
        (SSL_HANDSHAKE.set_transcript_toBytes hs tr') (by fperm hm'); fperm hr)⟩

private theorem mk_hs_tr_init_hash {Γ : Env}
    (hTrInit : ∀ xs m P E, TrInitHashSpec xs m P E →
      Γ "bssl_transcript_init_hash" [i64, i16] [i32] xs m P E)
    {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE} {cid : BitVec 16} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    ∀ (xs : Tup Val [i64, i16]) P E, (xs.1 = hsPtr + 48#64 ∧ xs.2.1 = cid ∧ ∀ rc tr' m',
        (rc = 0#32 ∨ (rc = 1#32 ∧ (cipherFromId? (UInt16.ofBitVec cid)).isSome = true)) →
        (Eq ((hs.set_transcript tr').At hsPtr) ⋆ R) m' → P (rc, ()) m') →
      Γ "bssl_transcript_init_hash" [i64, i16] [i32] xs m P E := by
  rintro ⟨_, _, ⟨⟩⟩ P E ⟨rfl, rfl, hP⟩
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 48 248 R m (SSL_HANDSHAKE.toBytes_length hs)
    (by decide) (by decide) hm
  rw [SSL_HANDSHAKE.slice_transcript] at hf
  refine hTrInit _ _ _ _ ⟨hs.transcript, _, hf, fun rc tr' m' hrc hm' => hP rc tr' m' hrc
    (sep_slice_repack hsPtr hs.toBytes tr'.toBytes (hs.set_transcript tr').toBytes 2752 48 248 R m'
      (SSL_HANDSHAKE.toBytes_length hs) (SSL_TRANSCRIPT.toBytes_length tr') (by decide) (by decide)
      (SSL_HANDSHAKE.set_transcript_toBytes hs tr') (by fperm hm'))⟩

private theorem mk_hs_tr_hrr {Γ : Env}
    (hTrHrr : ∀ xs m P E, TrHrrSpec xs m P E →
      Γ "bssl_transcript_update_for_hrr" [i64] [i32] xs m P E)
    {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    ∀ (xs : Tup Val [i64]) P E, (xs.1 = hsPtr + 48#64 ∧ ∀ rc tr' m', (rc = 0#32 ∨ rc = 1#32) →
        (Eq ((hs.set_transcript tr').At hsPtr) ⋆ R) m' → P (rc, ()) m') →
      Γ "bssl_transcript_update_for_hrr" [i64] [i32] xs m P E := by
  rintro ⟨_, ⟨⟩⟩ P E ⟨rfl, hP⟩
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 48 248 R m (SSL_HANDSHAKE.toBytes_length hs)
    (by decide) (by decide) hm
  rw [SSL_HANDSHAKE.slice_transcript] at hf
  refine hTrHrr _ _ _ _ ⟨hs.transcript, _, hf, fun rc tr' m' hrc hm' => hP rc tr' m' hrc
    (sep_slice_repack hsPtr hs.toBytes tr'.toBytes (hs.set_transcript tr').toBytes 2752 48 248 R m'
      (SSL_HANDSHAKE.toBytes_length hs) (SSL_TRANSCRIPT.toBytes_length tr') (by decide) (by decide)
      (SSL_HANDSHAKE.set_transcript_toBytes hs tr') (by fperm hm'))⟩

/-! ## 2. ServerHello Wire Parsing (`sh_check_sv_ext`, `bssl_parse_tls13_sh_raw`, P-256 KS) -/

@[expose] public def evalShCheckSvExt (body : List UInt8) (p endPos : Nat)
    (svSeen : Bool) (svVal : BitVec 16) : BitVec 32 :=
  if _hlt : p < endPos then
    if p + 4 > endPos then -50#32
    else
      let et := readU16At body p; let el := (readU16At body (p + 2)).toNat; let p1 := p + 4
      if p1 + el > endPos then -50#32
      else if et = 43#16 then
        if svSeen then -47#32 else if el ≠ 2 then -50#32
        else evalShCheckSvExt body (p1 + el) endPos true (readU16At body p1)
      else evalShCheckSvExt body (p1 + el) endPos svSeen svVal
  else if !svSeen || svVal ≠ 0x0304#16 then -70#32 else 1#32
termination_by endPos - p

/-- Modular callee spec for `sh_check_sv_ext(body, pos, endPos)`. -/
@[expose] public def ShCheckSvExtSpec : Spec [i64, i64, i64] [i32] :=
  fun (bodyPtr, posBv, endBv, ()) m Q _ => ∃ (body : List UInt8) (R : Mem 64 → Prop),
    posBv.toNat ≤ endBv.toNat ∧ endBv.toNat ≤ body.length ∧ body.length + 65540 < 2 ^ 64 ∧
    (Eq (body.At bodyPtr) ⋆ R) m ∧
    Q (evalShCheckSvExt body posBv.toNat endBv.toNat false 0#16, ()) m

private theorem sh_copy_ks_call {ro : RoState} {Γ : Env}
    (hMcpy : ∀ xs m P E, MemcpySpec ro xs m P E → Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E)
    {bodyPtr ksPtr : BitVec 64} {body ksBuf : List UInt8} {off kl : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hksL : ksBuf.length = 32) (hkl : kl ≤ 32) (hfit : off + kl ≤ body.length)
    (hmax : body.length < 2 ^ 64) (hm : (Eq (body.At bodyPtr) ⋆ Eq (ksBuf.At ksPtr) ⋆ R) m) :
    ∀ (xs : Tup Val [i64, i64, i64]) P E,
      (xs.1 = ksPtr ∧ xs.2.1 = bodyPtr + BitVec.ofNat 64 off ∧ xs.2.2.1 = BitVec.ofNat 64 kl ∧
        ∀ m', (Eq (body.At bodyPtr) ⋆
          Eq ((((body.drop off).take kl) ++ ksBuf.drop kl).At ksPtr) ⋆ R) m' → P () m') →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E := by
  rintro ⟨dst, src, n, ⟨⟩⟩ P E ⟨rfl, rfl, rfl, hP⟩
  have hklNat : (BitVec.ofNat 64 kl).toNat = kl := bv64_ofNat_toNat (by omega)
  have hfKs := sep_slice_focus dst ksBuf 32 0 kl (Eq (body.At bodyPtr) ⋆ R) m hksL (by omega)
    (by decide) (by fperm hm)
  simp only [List.drop_zero, BitVec.add_zero, List.take_zero, Nat.zero_add] at hfKs
  refine hMcpy _ _ _ _ ⟨ksBuf.take kl, (body.drop off).take kl, _,
    by rw [List.length_take_of_le (by omega), hklNat],
    by rw [List.length_take_of_le (by simp; omega), hklNat], by omega, by fperm hfKs,
    Or.inl (fun mR hmR => by
      have hfB := sep_slice_focus bodyPtr body body.length off kl
        (Eq ((ksBuf.drop kl).At (dst + BitVec.ofNat 64 kl)) ⋆ Eq (([] : List UInt8).At dst) ⋆ R) mR
        rfl hfit hmax (by fperm hmR)
      exact ⟨_, by fperm hfB⟩), fun m' hm' => hP m' (by
      have hrep := sep_slice_repack dst ksBuf ((body.drop off).take kl)
        ((body.drop off).take kl ++ ksBuf.drop kl) 32 0 kl (Eq (body.At bodyPtr) ⋆ R) m' hksL
        (List.length_take_of_le (by simp; omega)) (by omega) (by decide) (by simp)
        (by simp only [List.take_zero, BitVec.add_zero, Nat.zero_add]; fperm hm')
      fperm hrep)⟩

/-- `bssl_parse_tls13_sh_raw` rejects malformed `ServerHello` headers (`< 38` B / `sid_len > 32` /
bad `legacy_version`/`compression` → `-50`, missing extensions → `-70`, bad `sv` → `sv_rc`). -/
public theorem bssl_parse_tls13_sh_raw_reject_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : ∀ xs m P E, HsReadU16Spec xs m P E → Γ "hs_read_u16" [i64] [i16] xs m P E)
    (hSv : ∀ xs m P E, ShCheckSvExtSpec xs m P E →
      Γ "sh_check_sv_ext" [i64, i64, i64] [i32] xs m P E)
    (bodyPtr outC outG outKs outKsLen : BitVec 64)
    (body : List UInt8) (oldC oldG : BitVec 16) (oldKsLen : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) (hmax : body.length + 65540 < 2 ^ 64)
    (hm : (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC oldC ⋆ cell (t := i16) outG oldG ⋆
      cell64 outKsLen oldKsLen ⋆ R)) m)
    (Q : Post [i32]) (X : XPost)
    (hcase :
      (body.length < 38 ∧ ∀ m', (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC 0#16 ⋆
        cell (t := i16) outG 0#16 ⋆ cell64 outKsLen 0#64 ⋆ R)) m' → Q (-50#32, ()) m') ∨
      (38 ≤ body.length ∧ (body.getD 34 0).toNat > 32 ∧
        ∀ m', (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC 0#16 ⋆
          cell (t := i16) outG 0#16 ⋆ cell64 outKsLen 0#64 ⋆ R)) m' → Q (-50#32, ()) m') ∨
      (38 ≤ body.length ∧ (body.getD 34 0).toNat ≤ 32 ∧
        35 + (body.getD 34 0).toNat + 3 = body.length ∧
        ∀ m', (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC 0#16 ⋆
          cell (t := i16) outG 0#16 ⋆ cell64 outKsLen 0#64 ⋆ R)) m' → Q (-70#32, ()) m') ∨
      (let sid := (body.getD 34 0).toNat; let pos1 := 35 + sid + 3; let pos2 := pos1 + 2
       let extsLen := (readU16At body pos1).toNat
       38 ≤ body.length ∧ sid ≤ 32 ∧ pos2 ≤ body.length ∧ pos2 + extsLen = body.length ∧
       0 < extsLen ∧
       ((evalShCheckSvExt body pos2 body.length false 0#16 ≠ 1#32 ∧
         ∀ m', (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC 0#16 ⋆
           cell (t := i16) outG 0#16 ⋆ cell64 outKsLen 0#64 ⋆ R)) m' →
           Q (evalShCheckSvExt body pos2 body.length false 0#16, ()) m') ∨
        (evalShCheckSvExt body pos2 body.length false 0#16 = 1#32 ∧
         (readU16At body 0 ≠ 0x0303#16 ∨ body.getD (35 + sid + 2) 0 ≠ 0) ∧
         ∀ m', (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC 0#16 ⋆
           cell (t := i16) outG 0#16 ⋆ cell64 outKsLen 0#64 ⋆ R)) m' → Q (-50#32, ()) m')))) :
    Func.wpRoInd ro Γ Ψ bssl_parse_tls13_sh_raw_body
      (bodyPtr, BitVec.ofNat 64 body.length, outC, outG, outKs, outKsLen, ()) m Q X := by
  have hbodyMax : body.length < 2 ^ 64 := by omega
  dsimp only [Func.wpRoInd, bssl_parse_tls13_sh_raw_body]
  rcases hcase with ⟨hlt, hQ⟩ | ⟨hge, hsid, hQ⟩ | ⟨hge, hsid, hnoext, hQ⟩ |
      ⟨hge, hsid, hp2, hend, hexts, hsub⟩
  · sym =>
      fsteps_nogrp
      tactic => fperm
  · sym =>
      fsteps_nogrp
      all_goals (try (tactic =>
        exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; omega))
      ftactic =>
        rename_i m1 hm1
        have hm1' : (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG 0#16 ⋆
            cell64 outKsLen 0#64 ⋆ R)) m1 := by fperm hm1
        have hU16_0 := mk_hs_read_u16 hU16 (off := 0) (by omega) hbodyMax hm1'
        have h34 := load_byte_getD_ro ro bodyPtr body 34 _ m1 (by omega) hbodyMax hm1'
        have hsidLt : (body.getD 34 0).toNat < 256 := (body.getD 34 0).toBitVec.isLt
        have hsidZ : (BitVec.setWidth 64 (body.getD 34 0).toBitVec).toNat =
            (body.getD 34 0).toNat := by
          rw [bv_zext_toNat (by decide), UInt8.toNat_toBitVec]
        sym =>
          fcall! hU16_0; ftactic => refine ⟨_, h34, ?_⟩
          fsteps_nogrp
          tactic => exact hm1'
  · sym =>
      fsteps_nogrp
      all_goals (try (tactic =>
        exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; omega))
      ftactic =>
        rename_i m1 hm1
        have hm1' : (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG 0#16 ⋆
            cell64 outKsLen 0#64 ⋆ R)) m1 := by fperm hm1
        let sid := (body.getD 34 0).toNat; let pos0 := 35 + sid
        have hsidLt : sid < 256 := (body.getD 34 0).toBitVec.isLt
        have hsidZ : (BitVec.setWidth 64 (body.getD 34 0).toBitVec).toNat = sid := by
          rw [bv_zext_toNat (by decide), UInt8.toNat_toBitVec]
        have hpos0Bv : (35 : BitVec 64) + BitVec.setWidth 64 (body.getD 34 0).toBitVec =
            BitVec.ofNat 64 pos0 := BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, hsidZ, bv64_ofNat_toNat (by omega)]
          change (35 + sid) % 2 ^ 64 = pos0; exact Nat.mod_eq_of_lt (by omega))
        have hU16_0 := mk_hs_read_u16 hU16 (off := 0) (by omega) hbodyMax hm1'
        have h34 := load_byte_getD_ro ro bodyPtr body 34 _ m1 (by omega) hbodyMax hm1'
        have hU16c := mk_hs_read_u16 hU16 (off := pos0) (by omega) hbodyMax hm1'
        have hComp := load_byte_getD_ro ro bodyPtr body (pos0 + 2) _ m1 (by omega) hbodyMax hm1'
        sym =>
          fcall! hU16_0; ftactic => refine ⟨_, h34, ?_⟩
          fsteps_nogrp
          all_goals (try (tactic =>
            exfalso
            simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, UInt8.toNat_toBitVec] at *
            omega))
          fcall! hU16c; fsteps_nogrp
          ftactic => refine ⟨_, by rw [hpos0Bv, bv64_add_2]; exact hComp, ?_⟩
          fsteps_nogrp; tactic => exact hm1'
  · sym =>
      fsteps_nogrp
      all_goals (try (tactic =>
        exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; omega))
      ftactic =>
        rename_i m1 hm1
        have hm1' : (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG 0#16 ⋆
            cell64 outKsLen 0#64 ⋆ R)) m1 := by fperm hm1
        let sid := (body.getD 34 0).toNat; let pos0 := 35 + sid
        let pos1 := pos0 + 3; let pos2 := pos1 + 2
        have hsidLt : sid < 256 := (body.getD 34 0).toBitVec.isLt
        have hsidZ : (BitVec.setWidth 64 (body.getD 34 0).toBitVec).toNat = sid := by
          rw [bv_zext_toNat (by decide), UInt8.toNat_toBitVec]
        have hpos0Bv : (35 : BitVec 64) + BitVec.setWidth 64 (body.getD 34 0).toBitVec =
            BitVec.ofNat 64 pos0 := BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, hsidZ, bv64_ofNat_toNat (by omega)]
          change (35 + sid) % 2 ^ 64 = pos0; exact Nat.mod_eq_of_lt (by omega))
        have hendBv : BitVec.ofNat 64 pos2 + BitVec.setWidth 64 (readU16At body pos1) =
            BitVec.ofNat 64 body.length := by
          rw [bv16_zext64_eq_ofNat, ← hend]; simp only [pos2, pos1, pos0, sid, BitVec.ofNat_add]
        have hU16_0 := mk_hs_read_u16 hU16 (off := 0) (by omega) hbodyMax hm1'
        have h34 := load_byte_getD_ro ro bodyPtr body 34 _ m1 (by omega) hbodyMax hm1'
        have hU16c := mk_hs_read_u16 hU16 (off := pos0) (by omega) hbodyMax hm1'
        have hComp := load_byte_getD_ro ro bodyPtr body (pos0 + 2) _ m1 (by omega) hbodyMax hm1'
        have hU16el := mk_hs_read_u16 hU16 (off := pos1) (by omega) hbodyMax hm1'
        have hSvC : ∀ (xs : Tup Val [i64, i64, i64]) P E,
            (xs.1 = bodyPtr ∧ xs.2.1 = BitVec.ofNat 64 pos2 ∧
              xs.2.2.1 = BitVec.ofNat 64 body.length ∧
              P (evalShCheckSvExt body pos2 body.length false 0#16, ()) m1) →
            Γ "sh_check_sv_ext" [i64, i64, i64] [i32] xs m1 P E := by
          rintro ⟨_, _, _, ⟨⟩⟩ P E ⟨rfl, rfl, rfl, hP⟩
          have hp2N := bv64_ofNat_toNat (n := pos2) (by omega)
          have heN := bv64_ofNat_toNat (n := body.length) hbodyMax
          exact hSv _ _ _ _ ⟨body, _, by rw [hp2N, heN]; omega, by rw [heN]; exact le_refl _,
            hmax, hm1', by rwa [hp2N, heN]⟩
        sym =>
          fcall! hU16_0; ftactic => refine ⟨_, h34, ?_⟩
          fsteps_nogrp
          all_goals (try (tactic =>
            exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; omega))
          fcall! hU16c; fsteps_nogrp
          ftactic => refine ⟨_, by rw [hpos0Bv, bv64_add_2]; exact hComp, ?_⟩
          fsteps_nogrp
          all_goals (try (tactic =>
            exfalso; rw [hpos0Bv, bv64_add_3, bv64_add_2] at *
            simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; omega))
          fcall! hU16el; fsteps_nogrp
          all_goals (try (tactic =>
            exfalso; rw [hpos0Bv, bv64_add_3, bv64_add_2, hendBv] at *
            have := bv16_zext64_toNat (readU16At body pos1); bv_omega))
          fcall! hSvC; fsteps_nogrp
          · tactic =>
              rcases hsub with ⟨_, hQ⟩ | ⟨hok, _, _⟩
              · exact hQ m1 hm1'
              · exact absurd hok ‹evalShCheckSvExt body pos2 body.length false 0#16 ≠ 1›
          · tactic =>
              rcases hsub with ⟨hne, _⟩ | ⟨_, _, hQ⟩
              · exact absurd hne ‹¬¬evalShCheckSvExt body pos2 body.length false 0#16 = 1›
              · change Q (-50#32, ()) m1; exact hQ m1 hm1'
          · tactic =>
              rcases hsub with ⟨hne, _⟩ | ⟨_, _, hQ⟩
              · exact absurd hne ‹¬¬evalShCheckSvExt body pos2 body.length false 0#16 = 1›
              · change Q (-50#32, ()) m1; exact hQ m1 hm1'
          · tactic =>
              exfalso; rcases hsub with ⟨hne, _⟩ | ⟨_, hbad, _⟩
              · exact ‹¬¬evalShCheckSvExt body pos2 body.length false 0#16 = 1› hne
              · rcases hbad with hlv | hc
                · exact ‹¬¬BitVec.setWidth 32 (readU16At body 0) = 771› (fun h =>
                    hlv ((bv16_zext32_eq_iff _ _).mp h))
                · exact ‹¬¬BitVec.setWidth 32 (body.getD (pos0 + 2) 0).toBitVec = 0› (fun h =>
                    hc (UInt8.eq_of_toBitVec_eq (Classical.byContradiction fun hn =>
                      (bv8_zext32_ne_zero _).mpr hn h)))

set_option maxHeartbeats 400000 in
/-- `bssl_parse_tls13_sh_raw` parses a TLS 1.3 `ServerHello` (`isHrr = false`, copying X25519 key
share `<= 32` B and supporting P-256 65 B) or `HelloRetryRequest` (`isHrr = true`, group-switch)
into `Spec.ParsedServerHello`, writing `*out_cipher`, `*out_group`, `*out_ks_len` and returning `1`
(`Func.wpRoInd`). -/
public theorem bssl_parse_tls13_sh_raw_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : ∀ xs m P E, HsReadU16Spec xs m P E → Γ "hs_read_u16" [i64] [i16] xs m P E)
    (hSv : ∀ xs m P E, ShCheckSvExtSpec xs m P E →
      Γ "sh_check_sv_ext" [i64, i64, i64] [i32] xs m P E)
    (hEq : ∀ xs m P E, CtMemeqSpec ro xs m P E → Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m P E)
    (hMcpy : ∀ xs m P E, MemcpySpec ro xs m P E → Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E)
    (bodyPtr outC outG outKs outKsLen hrrPtr : BitVec 64)
    (body ksBuf0 : List UInt8) (oldC oldG : BitVec 16) (oldKsLen : BitVec 64)
    (grp : BitVec 16) (ksLen : Nat) (isHrr : Bool) (R R_ro : Mem 64 → Prop) (m : Mem 64)
    (hge38 : 38 ≤ body.length) (hmax : body.length + 65540 < 2 ^ 64)
    (hsidLe : (body.getD 34 0).toNat ≤ 32)
    (hpos2Le : 35 + (body.getD 34 0).toNat + 5 ≤ body.length)
    (hExtsEq : let p2 := 35 + (body.getD 34 0).toNat + 5
      p2 + (readU16At body (35 + (body.getD 34 0).toNat + 3)).toNat = body.length ∧
      0 < (readU16At body (35 + (body.getD 34 0).toNat + 3)).toNat ∧
      evalShCheckSvExt body p2 body.length false 0#16 = 1#32 ∧
      readU16At body 0 = 0x0303#16 ∧ body.getD (35 + (body.getD 34 0).toNat + 2) 0 = 0 ∧
      readU16At body p2 = 43#16 ∧ readU16At body (p2 + 2) = 2#16 ∧
      readU16At body (p2 + 6) = 51#16 ∧
      ((body.drop 2).take 32 = kHelloRetryRequest ↔ isHrr = true) ∧
      (if isHrr then
        ksLen = 0 ∧ body.length = p2 + 12 ∧ readU16At body (p2 + 8) = 2#16 ∧
        readU16At body (p2 + 10) = grp
       else
        0 < ksLen ∧ ksLen < 65000 ∧ body.length = p2 + 14 + ksLen ∧
        readU16At body (p2 + 8) = BitVec.ofNat 16 (4 + ksLen) ∧
        readU16At body (p2 + 10) = grp ∧
        readU16At body (p2 + 12) = BitVec.ofNat 16 ksLen))
    (hksBufL : outKs ≠ 0#64 → ksBuf0.length = 32)
    (hhrrAddr : ro.addr "k_bssl_hrr_random" = some hrrPtr)
    (hhrrRo : (Eq (kHelloRetryRequest.At hrrPtr) ⋆ R_ro) ro.mem)
    (hdisj : ∀ m', (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC 0#16 ⋆
      cell (t := i16) outG 0#16 ⋆ cell64 outKsLen 0#64 ⋆
      (if outKs ≠ 0#64 then Eq (ksBuf0.At outKs) else emp) ⋆ R)) m' → m'.inter ro.mem = ∅)
    (hm : (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC oldC ⋆ cell (t := i16) outG oldG ⋆
      cell64 outKsLen oldKsLen ⋆ (if outKs ≠ 0#64 then Eq (ksBuf0.At outKs) else emp) ⋆ R)) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : let sid := (body.getD 34 0).toNat; let p2 := 35 + sid + 5
      let cip := readU16At body (35 + sid)
      let ksBs := if isHrr then [] else (body.drop (p2 + 14)).take ksLen
      let ksBuf' := if !isHrr && outKs ≠ 0#64 && ksLen ≤ 32 then ksBs ++ ksBuf0.drop ksLen
        else ksBuf0
      let specSh : ParsedServerHello :=
        { random := (body.drop 2).take 32, sessionId := (body.drop 35).take sid
          cipherId := UInt16.ofBitVec cip, supportedVersion := tls13Version
          keyShareGroup := UInt16.ofBitVec grp, keyShareBytes := ksBs, isHrr }
      ∀ m', specSh.supportedVersion = tls13Version → specSh.isHrr = isHrr →
        (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC cip ⋆ cell (t := i16) outG grp ⋆
          cell64 outKsLen (BitVec.ofNat 64 ksLen) ⋆
          (if outKs ≠ 0#64 then Eq (ksBuf'.At outKs) else emp) ⋆ R)) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_parse_tls13_sh_raw_body
      (bodyPtr, BitVec.ofNat 64 body.length, outC, outG, outKs, outKsLen, ()) m Q X := by
  let sid := (body.getD 34 0).toNat
  let pos0 := 35 + sid; let pos1 := pos0 + 3; let pos2 := pos1 + 2
  obtain ⟨hend, hextsPos, hSvOk, hlv, hcomp, hSvEt, hSvEl, hKsEt, hHrrIff, hMode⟩ := hExtsEq
  have hbodyMax : body.length < 2 ^ 64 := by omega
  have hsidLt : sid < 256 := (body.getD 34 0).toBitVec.isLt
  have hsidZ : (BitVec.setWidth 64 (body.getD 34 0).toBitVec).toNat = sid := by
    rw [bv_zext_toNat (by decide), UInt8.toNat_toBitVec]
  have hpos0Bv : (35 : BitVec 64) + BitVec.setWidth 64 (body.getD 34 0).toBitVec =
      BitVec.ofNat 64 pos0 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, hsidZ, bv64_ofNat_toNat (by omega)]
    change (35 + sid) % 2 ^ 64 = pos0; exact Nat.mod_eq_of_lt (by omega))
  have hendBv : BitVec.ofNat 64 pos2 + BitVec.setWidth 64 (readU16At body pos1) =
      BitVec.ofNat 64 body.length := by
    rw [bv16_zext64_eq_ofNat, ← hend]; simp only [pos2, pos1, pos0, sid, BitVec.ofNat_add]; bv_omega
  have hlv32 : BitVec.setWidth 32 (readU16At body 0) = 771 := by rw [hlv]; decide
  have hc32 : BitVec.setWidth 32 (body.getD (pos0 + 2) 0).toBitVec = 0 := by rw [hcomp]; decide
  have hGe12 : pos2 + 12 ≤ body.length := by cases isHrr <;> simp only [↓reduceIte,
    Bool.false_eq_true] at hMode <;> omega
  dsimp only [Func.wpRoInd, bssl_parse_tls13_sh_raw_body]
  sym =>
    fsteps_nogrp
    all_goals (try (tactic =>
      exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; omega))
    ftactic =>
      rename_i m1 hm1
      have hm1' : (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG 0#16 ⋆
          cell64 outKsLen 0#64 ⋆
          (if outKs ≠ 0#64 then Eq (ksBuf0.At outKs) else emp) ⋆ R)) m1 := by fperm hm1
      have hU16_0 := mk_hs_read_u16 hU16 (off := 0) (by omega) hbodyMax hm1'
      have h34 := load_byte_getD_ro ro bodyPtr body 34 _ m1 (by omega) hbodyMax hm1'
      have hU16c := mk_hs_read_u16 hU16 (off := pos0) (by omega) hbodyMax hm1'
      have hComp := load_byte_getD_ro ro bodyPtr body (pos0 + 2) _ m1 (by omega) hbodyMax hm1'
      have hU16el := mk_hs_read_u16 hU16 (off := pos1) (by omega) hbodyMax hm1'
      have hSvC : ∀ (xs : Tup Val [i64, i64, i64]) P E,
          (xs.1 = bodyPtr ∧ xs.2.1 = BitVec.ofNat 64 pos2 ∧
            xs.2.2.1 = BitVec.ofNat 64 body.length ∧ P (1#32, ()) m1) →
          Γ "sh_check_sv_ext" [i64, i64, i64] [i32] xs m1 P E := by
        rintro ⟨_, _, _, ⟨⟩⟩ P E ⟨rfl, rfl, rfl, hP⟩
        have hp2N := bv64_ofNat_toNat (n := pos2) (by omega)
        have heN := bv64_ofNat_toNat (n := body.length) hbodyMax
        exact hSv _ _ _ _ ⟨body, _, by rw [hp2N, heN]; omega, by rw [heN]; exact le_refl _,
          hmax, hm1', by rwa [hp2N, heN, hSvOk]⟩
      have hEqHrr : ∀ (xs : Tup Val [i64, i64, i64]) P E,
          (xs.1 = bodyPtr + 2#64 ∧ xs.2.1 = hrrPtr ∧ xs.2.2.1 = 32#64 ∧
            P (if isHrr then 1#64 else 0#64, ()) m1) →
          Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m1 P E := by
        rintro ⟨_, _, _, ⟨⟩⟩ P E ⟨rfl, rfl, rfl, hP⟩
        have hfR := sep_slice_focus bodyPtr body body.length 2 32 _ m1 rfl (by omega) hbodyMax hm1'
        refine hEq _ _ _ _ ⟨(body.drop 2).take 32, kHelloRetryRequest,
          List.length_take_of_le (by simp; omega), by decide, by decide,
          Or.inl ⟨_, hfR⟩, Or.inr ⟨hdisj m1 hm1', R_ro, hhrrRo⟩, ?_⟩
        by_cases he : (body.drop 2).take 32 = kHelloRetryRequest
        · have hi : isHrr = true := hHrrIff.mp he; simpa [he, hi] using hP
        · have hi : isHrr = false := Bool.eq_false_iff.mpr fun ht => he (hHrrIff.mpr ht)
          simpa [he, hi] using hP
      sym =>
        fcall! hU16_0; ftactic => refine ⟨_, h34, ?_⟩
        fsteps_nogrp
        all_goals (try (tactic =>
          exfalso
          simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, UInt8.toNat_toBitVec] at *
          omega))
        fcall! hU16c; fsteps_nogrp
        ftactic => refine ⟨_, by rw [hpos0Bv, bv64_add_2]; exact hComp, ?_⟩
        fsteps_nogrp
        all_goals (try (tactic =>
          exfalso; rw [hpos0Bv, bv64_add_3, bv64_add_2] at *
          simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, UInt8.toNat_toBitVec] at *
          omega))
        fcall! hU16el; fsteps_nogrp
        all_goals (try (tactic =>
          exfalso; rw [hpos0Bv, bv64_add_3, bv64_add_2, hendBv] at *
          have := bv16_zext64_toNat (readU16At body pos1); bv_omega))
        fcall! hSvC; fsteps_nogrp
        all_goals (try (tactic =>
          first | exact absurd hlv32 ‹_› | exact absurd hc32 ‹_› | (exfalso; bv_omega)))
        fcall! hEqHrr
        ftactic =>
          rw [hpos0Bv, bv64_add_3, bv64_add_2, hendBv]
          let ksBs := if isHrr then [] else (body.drop (pos2 + 14)).take ksLen
          let ksBuf' := if !isHrr && outKs ≠ 0#64 && ksLen ≤ 32 then ksBs ++ ksBuf0.drop ksLen
            else ksBuf0
          have hU16_sv0 := mk_hs_read_u16 hU16 (off := pos2) (by omega) hbodyMax hm1'
          have hU16_sv2 := mk_hs_read_u16 hU16 (off := pos2 + 2) (by omega) hbodyMax hm1'
          have hU16_ks0 := mk_hs_read_u16 hU16 (off := pos2 + 6) (by omega) hbodyMax hm1'
          have hU16_ks2 := mk_hs_read_u16 hU16 (off := pos2 + 8) (by omega) hbodyMax hm1'
          have hU16_ks4 := mk_hs_read_u16 hU16 (off := pos2 + 10) (by omega) hbodyMax hm1'
          refine wpRoInd_group1
            (fun n (xs : Tup Val [i64, i32]) mL =>
              (n = 2 ∧ xs = (BitVec.ofNat 64 pos2, 0#32, ()) ∧ mL = m1) ∨
              (n = 1 ∧ xs = (BitVec.ofNat 64 (pos2 + 6), 1#32, ()) ∧ mL = m1) ∨
              (n = 0 ∧ xs = (BitVec.ofNat 64 body.length, 3#32, ()) ∧
                (Eq (body.At bodyPtr) ⋆ (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG grp ⋆
                  cell64 outKsLen (BitVec.ofNat 64 ksLen) ⋆
                  (if outKs ≠ 0#64 then Eq (ksBuf'.At outKs) else emp) ⋆ R)) mL))
            (fun J n xs mL hIH hInv => ?_) (fun J hJ => hJ 2 _ m1 (Or.inl ⟨rfl, rfl, rfl⟩))
          · dsimp only [Blocks.get_here]
            rcases hInv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hmL⟩
            · sym =>
                fsteps_nogrp; all_goals (try (tactic => exfalso; bv_omega))
                fcall! hU16_sv0; ftactic => rw [hSvEt]
                fsteps_nogrp; fcall! hU16_sv2; ftactic => rw [hSvEl]
                fsteps_nogrp
                tactic =>
                  exact hIH 1 _ m1 (by omega) (Or.inr (Or.inl ⟨rfl,
                    Prod.ext (by bv_omega) (Prod.ext (by dsimp only; decide) rfl), rfl⟩))
            · cases isHrr with
              | true =>
                obtain ⟨hkl0, hlen, hl, hg⟩ := hMode
                subst hkl0
                sym =>
                  fsteps_nogrp; all_goals (try (tactic => exfalso; bv_omega))
                  fcall! hU16_ks0; ftactic => rw [hKsEt]
                  fsteps_nogrp; fcall! hU16_ks2; ftactic => rw [hl]
                  fsteps_nogrp; fcall! hU16_ks4; ftactic => rw [hg]
                  fsteps_nogrp
                  tactic =>
                    exact hIH 0 _ _ (by omega) (Or.inr (Or.inr ⟨rfl,
                      Prod.ext (by bv_omega) (Prod.ext (by dsimp only; decide) rfl),
                      by dsimp only [ksBuf']; simp only [Bool.not_true, Bool.false_and,
                        Bool.false_eq_true, ↓reduceIte]; fperm⟩))
              | false =>
                obtain ⟨hksPos, hksLt, hlen, hl, hg, hk⟩ := hMode
                have hU16_ks6 := mk_hs_read_u16 hU16 (off := pos2 + 12) (by omega) hbodyMax hm1'
                have hk64 : BitVec.setWidth 64 (BitVec.ofNat 16 ksLen) = BitVec.ofNat 64 ksLen := by
                  rw [bv16_zext64_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hl64 : BitVec.setWidth 64 (BitVec.ofNat 16 (4 + ksLen)) =
                    BitVec.ofNat 64 (4 + ksLen) := by
                  rw [bv16_zext64_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                sym =>
                  fsteps_nogrp; all_goals (try (tactic => exfalso; bv_omega))
                  fcall! hU16_ks0; ftactic => rw [hKsEt]
                  fsteps_nogrp; fcall! hU16_ks2; ftactic => rw [hl]
                  fsteps_nogrp; all_goals (try (tactic => rw [hl64] at *; exfalso; bv_omega))
                  fcall! hU16_ks4; ftactic => rw [hg]
                  fsteps_nogrp; fcall! hU16_ks6; ftactic => rw [hk]
                  fsteps_nogrp
                  all_goals (try (tactic => rw [hl64, hk64] at *; exfalso; bv_omega))
                  fsteps
                  · ftactic =>
                      have hknz : outKs ≠ 0#64 := by simpa using ‹outKs ≠ 0›
                      have hkle : ksLen ≤ 32 := by
                        rw [hk64] at *
                        simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; omega
                      have hMc : ∀ (xs : Tup Val [i64, i64, i64]) m2 P E,
                          (xs.1 = outKs ∧ xs.2.1 = bodyPtr + BitVec.ofNat 64 (pos2 + 14) ∧
                            xs.2.2.1 = BitVec.ofNat 64 ksLen ∧
                            (Eq (body.At bodyPtr) ⋆ Eq (ksBuf0.At outKs) ⋆
                              (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG grp ⋆
                                cell64 outKsLen (BitVec.ofNat 64 ksLen) ⋆ R)) m2 ∧
                            ∀ m', (Eq (body.At bodyPtr) ⋆
                              Eq ((((body.drop (pos2 + 14)).take ksLen) ++
                                ksBuf0.drop ksLen).At outKs) ⋆
                              (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG grp ⋆
                                cell64 outKsLen (BitVec.ofNat 64 ksLen) ⋆ R)) m' → P () m') →
                          Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m2 P E :=
                        fun xs m2 P E ⟨h1, h2, h3, hm2, hP⟩ =>
                          sh_copy_ks_call hMcpy (off := pos2 + 14) (kl := ksLen) (hksBufL hknz)
                            hkle (by omega) hbodyMax hm2 xs P E ⟨h1, h2, h3, hP⟩
                      sym =>
                        ftactic =>
                          have h1 : decide (outKs ≠ 0#64) = true := decide_eq_true hknz
                          have h2 : decide (ksLen ≤ 32) = true := decide_eq_true hkle
                          rw [hk64] at *; simp only [hknz, not_false_eq_true, ↓reduceIte] at *
                        fcall! hMc; fsteps
                        tactic =>
                          rw [hl64] at *
                          exact hIH 0 _ _ (by omega) (Or.inr (Or.inr ⟨rfl,
                            Prod.ext (by bv_omega) (Prod.ext (by dsimp only; decide) rfl),
                            by dsimp only [ksBuf', ksBs]
                               simp only [Bool.not_false, h1, h2, Bool.and_true,
                                 Bool.false_eq_true, ↓reduceIte]; fperm⟩))
                  all_goals tactic =>
                    rw [hl64, hk64] at *
                    have hncp : (decide (outKs ≠ 0#64) && decide (ksLen ≤ 32)) = false := by
                      first | (have : outKs = 0#64 := Classical.not_not.mp
                                 (by simpa using ‹¬¬ outKs = 0›); simp [this])
                            | (have : ¬ ksLen ≤ 32 := by
                                 simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; omega
                               simp [this])
                    exact hIH 0 _ _ (by omega) (Or.inr (Or.inr ⟨rfl,
                      Prod.ext (by bv_omega) (Prod.ext (by dsimp only; decide) rfl),
                      by dsimp only [ksBuf']; simp only [Bool.not_false, Bool.true_and, hncp,
                        Bool.false_eq_true, ↓reduceIte]; fperm⟩))
            · cases isHrr <;> sym =>
                fsteps_nogrp
                all_goals tactic => first | rfl | fperm | (exfalso; bv_omega)

/-! ## 3. ServerHello Key Schedule, HRR Transition, & `hs_step_server_hello` -/

/-- Modular callee spec for `hs_sh_install_keys_inner(hs, in, in_len)`. -/
@[expose] public def HsShInstallKeysSpec : Spec [i64, i64, i64] [i32] :=
  HsMsgSpec (fun rc hs hs' => rc = -80#32 ∨ rc = -47#32 ∨
    (rc = 1#32 ∧ hs'.state = 3#32 ∧ hs'.wait = 3#32 ∧ hs'.dead = hs.dead))

/-- Modular callee spec for `hs_extract_hrr_cookie(hs, in, in_len)`. -/
@[expose] public def HsExtractHrrCookieSpec : Spec [i64, i64, i64] [i32] :=
  HsMsgSpec (fun rc hs hs' => rc = 0#32 ∨ (rc = 1#32 ∧ hs'.state = hs.state ∧ hs'.dead = hs.dead ∧
    hs'.selected_group = hs.selected_group ∧ hs'.ch1_sent = hs.ch1_sent))

/-- Modular callee spec for `hs_sh_handle_hrr_inner(hs, cipher, group, ks_len, in, in_len)`. -/
@[expose] public def HsShHandleHrrSpec : Spec [i64, i16, i16, i64, i64, i64] [i32] :=
  fun (hsPtr, _cid, _grp, _ksL, inPtr, inLen, ()) m Q E =>
    HsMsgSpec (fun rc hs hs' => rc = -10#32 ∨ rc = -47#32 ∨ rc = -80#32 ∨
      (rc = 1#32 ∧ hs'.state = 2#32 ∧ hs'.wait = 3#32 ∧ hs'.dead = hs.dead ∧
        hs'.hrr_received = 1#8)) (hsPtr, inPtr, inLen, ()) m Q E

/-- Modular callee spec for `bssl_parse_tls13_sh_raw` inside `hs_step_server_hello_inner`. -/
@[expose] public def ParseShRawSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (bodyPtr, bodyLen, outC, outG, outKs, outKsLen, ()) m Q _ =>
    ∃ (body ks0 : List UInt8) (c0 g0 : BitVec 16) (kl0 : BitVec 64) (R : Mem 64 → Prop),
      body.length = bodyLen.toNat ∧ bodyLen.toNat < 2 ^ 64 ∧ ks0.length = 32 ∧
      (Eq (body.At bodyPtr) ⋆ cell (t := i16) outC c0 ⋆ cell (t := i16) outG g0 ⋆
        Eq (ks0.At outKs) ⋆ cell64 outKsLen kl0 ⋆ R) m ∧
      ∀ (rc : BitVec 32) (c g : BitVec 16) (ks1 : List UInt8) (kl : BitVec 64) m',
        ks1.length = 32 →
        (rc.toInt < 0 ∨ (rc = 1#32 ∧ (body.getD 34 0).toNat ≤ 32 ∧
          35 + (body.getD 34 0).toNat ≤ body.length)) →
        (Eq (body.At bodyPtr) ⋆ cell (t := i16) outC c ⋆ cell (t := i16) outG g ⋆
          Eq (ks1.At outKs) ⋆ cell64 outKsLen kl ⋆ R) m' → Q (rc, ()) m'

/-- Modular callee spec for `hs_extract_sh_p256_ks(hs, body, body_len)`. -/
@[expose] public def ExtractP256KsSpec : Spec [i64, i64, i64] [i32] :=
  HsMsgSpec (fun rc hs hs' => rc = 0#32 ∨ (rc = 1#32 ∧ hs'.state = hs.state ∧ hs'.dead = hs.dead ∧
    hs'.cipher_id = hs.cipher_id ∧ hs'.selected_group = hs.selected_group))

/-- Modular callee spec for `is_supported_tls13_cipher(c)` (`1` iff `0x1301|0x1302|0x1303`). -/
@[expose] public def SupportedCipherSpec : Spec [i16] [i32] :=
  fun (c, ()) m Q _ => Q (if (cipherFromId? (UInt16.ofBitVec c)).isSome then 1#32 else 0#32, ()) m

private theorem chain_sep_eq {P Q : Mem 64 → Prop} {m1 m2 : Mem 64}
    (h1 : P m1) (h2 : (Eq m1 ⋆ Q) m2) : (P ⋆ Q) m2 :=
  Std.ExtHashMap.sep_mono (fun _ h => h ▸ h1) (fun _ h => h) h2

private theorem union_inter_empty {a b r : Mem 64} (ha : a.inter r = ∅) (hb : b.inter r = ∅) :
    (a.union b).inter r = ∅ := ExtHashMap.eq_empty_iff_forall_not_mem.mpr fun k hk => by
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff] at hk
  rcases hk with ⟨hka | hkb, hkr⟩
  · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp ha k
      (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hka, hkr⟩)
  · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hb k
      (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hkb, hkr⟩)

private theorem cell_inter_empty {t : Ty} (hb : t.bytes ≤ 2 ^ 64) {p : BitVec 64}
    {v0 v : Val t} {m0 mC r : Mem 64} (hd0 : m0.inter r = ∅)
    (h0 : cell (t := t) p v0 m0) (h1 : cell (t := t) p v mC) : mC.inter r = ∅ := by
  have hun : m0.union ∅ = m0 := ExtHashMap.ext_getElem? fun k => by
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]; simp
  have ⟨hok, hst⟩ := store_cell (t := t) v hb (sep_iff.mpr ⟨m0, ∅, hun,
    ExtHashMap.eq_empty_iff_forall_not_mem.mpr (by simp [ExtHashMap.inter_eq]), h0, rfl⟩)
  obtain ⟨a, _, hu, _, ha, rfl⟩ := sep_iff.mp hst
  have hau : a = storeMem m0 t p v := ExtHashMap.ext_getElem? fun k => by
    have h := congrArg (·[k]?) hu
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at h; simpa using h
  rw [h1.symm.trans (ha.trans hau)]; exact FC.Head.storeMem_roDisj_of hd0 v hok

private theorem bytes_cell_inter_empty {b : Nat} {p : BitVec 64} {bs0 : List UInt8}
    {v : BitVec (8 * b)} {mC r : Mem 64} (hb : b ≤ 2 ^ 64) (hl0 : bs0.length = b)
    (hd0 : (bs0.At p).inter r = ∅) (h1 : cell (t := .bits (8 * b)) p v mC) : mC.inter r = ∅ := by
  obtain ⟨v0, h0⟩ := region_to_cell_bits (b := b) ⟨bs0, hl0, rfl⟩
  exact cell_inter_empty (by simp [Ty.bytes, Ty.size]; omega) hd0 h0 h1

set_option maxHeartbeats 400000 in
/-- `hs_sh_handle_hrr_inner` handles TLS 1.3 `HelloRetryRequest`: rejects second HRR (`-10`) and
invalid cookie/group (`-47`), otherwise updates transcript (`tr_init_hash` → `tr_update_for_hrr` →
`tr_update`) and sets `state := 2` (`sendSecondClientHello`), `wait := 3` (`Func.wpRoInd`). -/
public theorem hs_sh_handle_hrr_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCk : ∀ xs m P E, HsExtractHrrCookieSpec xs m P E →
      Γ "hs_extract_hrr_cookie" [i64, i64, i64] [i32] xs m P E)
    (hTrInit : ∀ xs m P E, TrInitHashSpec xs m P E →
      Γ "bssl_transcript_init_hash" [i64, i16] [i32] xs m P E)
    (hTrHrr : ∀ xs m P E, TrHrrSpec xs m P E →
      Γ "bssl_transcript_update_for_hrr" [i64] [i32] xs m P E)
    (hTrUpd : ∀ xs m P E, TrUpdateSpec xs m P E →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m P E)
    (hsPtr inPtr : BitVec 64) (hs : SSL_HANDSHAKE) (cid grp : BitVec 16) (ksLen : BitVec 64)
    (msg : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hmax : msg.length < 2 ^ 64)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) m',
      ((hs.state = 2#32 ∨ hs.hrr_received ≠ 0#8) → rc = -10#32 ∧ hs' = hs) →
      (rc = -10#32 ∨ rc = -47#32 ∨ rc = -80#32 ∨
        (rc = 1#32 ∧ hs'.state = 2#32 ∧ hs'.wait = 3#32 ∧ hs'.dead = hs.dead ∧
          hs'.hrr_received = 1#8 ∧ hs'.cipher_id = cid ∧
          (hs.dead = 0#8 → hsStateToSpec hs'.state hs'.dead = .sendSecondClientHello))) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_sh_handle_hrr_inner_body
      (hsPtr, cid, grp, ksLen, inPtr, BitVec.ofNat 64 msg.length, ()) m Q X := by
  dsimp only [Func.wpRoInd, hs_sh_handle_hrr_inner_body]
  by_cases h2nd : hs.state = 2#32 ∨ hs.hrr_received ≠ 0#8
  · rcases h2nd with hst2 | hhrr
    · sym =>
        fsteps_nogrp
        all_goals tactic =>
          first | (change Q (-10#32, ()) m
                   exact hQ (-10#32) hs m (fun _ => ⟨rfl, rfl⟩) (Or.inl rfl) hm)
                | exact absurd hst2 ‹_›
    · have hh32 : BitVec.setWidth 32 hs.hrr_received ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hhrr
      sym =>
        fsteps_nogrp
        all_goals tactic =>
          first | (change Q (-10#32, ()) m
                   exact hQ (-10#32) hs m (fun _ => ⟨rfl, rfl⟩) (Or.inl rfl) hm)
                | exact absurd ‹_› hh32
  · have hns2 : hs.state ≠ 2#32 := fun h => h2nd (Or.inl h)
    have hnhrr32 : BitVec.setWidth 32 hs.hrr_received = 0#32 := by
      have h0 : hs.hrr_received = 0#8 := Classical.byContradiction fun h => h2nd (Or.inr h)
      rw [h0]; decide
    have hCkC : ∀ (xs : Tup Val [i64, i64, i64]) P E,
        (xs.1 = hsPtr ∧ xs.2.1 = inPtr ∧ xs.2.2.1 = BitVec.ofNat 64 msg.length ∧
          ∀ rc (hs1 : SSL_HANDSHAKE) m1,
            (rc = 0#32 ∨ (rc = 1#32 ∧ hs1.state = hs.state ∧ hs1.dead = hs.dead ∧
              hs1.selected_group = hs.selected_group ∧ hs1.ch1_sent = hs.ch1_sent)) →
            (Eq (hs1.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m1 → P (rc, ()) m1) →
        Γ "hs_extract_hrr_cookie" [i64, i64, i64] [i32] xs m P E := by
      rintro ⟨a, b, c, ⟨⟩⟩ P E ⟨ha, hb, hc, hP⟩; dsimp only at ha hb hc; rw [ha, hb, hc]
      exact hCk _ _ _ _ ⟨hs, msg, R, by rw [bv64_ofNat_toNat hmax],
        by rw [bv64_ofNat_toNat hmax]; exact hmax, hm, hP⟩
    sym =>
      fsteps_nogrp; fcall! hCkC
      ftactic =>
        rename_i rc1 hs1 m1 hrc1 hm1
        rcases hrc1 with rfl | ⟨rfl, _, hd1, _, _⟩
        · sym =>
            fsteps_nogrp
            tactic =>
              change Q (-47#32, ()) _
              exact hQ (-47#32) _ _ (fun h => absurd h h2nd) (Or.inr (Or.inl rfl)) hm1
        · sym =>
            fsteps_nogrp
            all_goals ftactic =>
              first
              | (exfalso; have h1 : BitVec.setWidth 32 cid = 4866#32 := ‹_›
                 have h2 : BitVec.setWidth 32 cid = 4865#32 := ‹_›
                 rw [h1] at h2; exact absurd h2 (by decide))
              | (change Q (-47#32, ()) _
                 exact hQ (-47#32) _ _ (fun h => absurd h h2nd) (Or.inr (Or.inl rfl)) (by fperm))
              | (refine FC.Head.head_wpRoInd_call rfl
                   (mk_hs_tr_init_hash hTrInit (cid := cid) (R := Eq (msg.At inPtr) ⋆ R)
                     (by assumption) _ _ _ ⟨rfl, rfl, fun rc2 tr2 m2 hrc2 hm2 => ?_⟩)
                 refine wpRoInd_if_zero_ret80 (fun _ => hQ (-80#32) _ _ (fun h => absurd h h2nd)
                   (Or.inr (Or.inr (Or.inl rfl))) (by rw [Std.ExtHashMap.sep_assoc]; exact hm2))
                   (fun _ => ?_)
                 refine wpRoInd_let_add64 (FC.Head.head_wpRoInd_call rfl (mk_hs_tr_hrr hTrHrr
                   (R := Eq (msg.At inPtr) ⋆ R) hm2 _ _ _ ⟨rfl, fun rc3 tr3 m3 hrc3 hm3 => ?_⟩))
                 refine wpRoInd_if_zero_ret80 (fun _ => hQ (-80#32) _ _ (fun h => absurd h h2nd)
                   (Or.inr (Or.inr (Or.inl rfl))) (by rw [Std.ExtHashMap.sep_assoc]; exact hm3))
                   (fun _ => ?_)
                 refine wpRoInd_let_add64 (FC.Head.head_wpRoInd_call rfl (mk_hs_tr_update hTrUpd
                   (dataPtr := inPtr) hmax (by rw [Std.ExtHashMap.sep_assoc]; exact hm3) _ _ _
                   ⟨rfl, rfl, rfl, fun rc4 tr4 m4 hrc4 hm4 => ?_⟩))
                 refine wpRoInd_if_zero_ret80 (fun _ => hQ (-80#32) _ _ (fun h => absurd h h2nd)
                   (Or.inr (Or.inr (Or.inl rfl))) hm4) (fun _ => ?_)
                 refine wpRoInd_set_state_wait_ret1 (R := Eq (msg.At inPtr) ⋆ R)
                   (by rw [← Std.ExtHashMap.sep_assoc]; exact hm4) (fun m5 hm5 => ?_)
                 refine hQ 1#32 _ m5 (fun h => absurd h h2nd) ?_
                   (by rw [Std.ExtHashMap.sep_assoc]; exact hm5)
                 exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hd1, rfl, rfl, fun hal => by
                   dsimp only [SSL_HANDSHAKE.set_wait, SSL_HANDSHAKE.set_state,
                     SSL_HANDSHAKE.set_transcript, SSL_HANDSHAKE.set_hrr_received,
                     SSL_HANDSHAKE.set_key_len, SSL_HANDSHAKE.set_hash_len,
                     SSL_HANDSHAKE.set_cipher_id, SSL_HANDSHAKE.set_hrr_group,
                     SSL_HANDSHAKE.set_selected_group]
                   change hsStateToSpec 2#32 hs1.dead = _
                   rw [hd1, hal]; exact hsStateToSpec_live_2⟩)))

/-- `hs_sh_handle_hrr` wraps `hs_sh_handle_hrr_inner` with `bssl_tls13_fail_closed` on `< 0`. -/
public theorem hs_sh_handle_hrr_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInner : ∀ xs m P E, HsShHandleHrrSpec xs m P E →
      Γ "hs_sh_handle_hrr_inner" [i64, i16, i16, i64, i64, i64] [i32] xs m P E)
    (hFail : ∀ xs m P E, FailClosedSpec xs m P E →
      Γ "bssl_tls13_fail_closed" [i64, i32] [] xs m P E)
    (hsPtr inPtr : BitVec 64) (hs : SSL_HANDSHAKE) (cid grp : BitVec 16) (ksLen : BitVec 64)
    (msg : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hmax : msg.length < 2 ^ 64)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) m',
      ((rc.toInt < 0 ∧ HsFailClosedPost hs' (-rc)) ∨
        (rc = 1#32 ∧ hs'.state = 2#32 ∧ hs'.wait = 3#32 ∧ hs'.dead = hs.dead ∧
          hs'.hrr_received = 1#8)) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_sh_handle_hrr_body
      (hsPtr, cid, grp, ksLen, inPtr, BitVec.ofNat 64 msg.length, ()) m Q X := by
  dsimp only [Func.wpRoInd, hs_sh_handle_hrr_body]
  refine FC.Head.head_wpRoInd_call rfl (hInner _ _ _ _ ⟨hs, msg, R,
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax],
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax]; exact hmax, hm,
    fun rc hs1 m1 hrc hm1 => wpRoInd_fail_closed_step hFail (by
      rcases hrc with rfl | rfl | rfl | hok
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inr hok) hm1 hQ⟩)

private theorem hs_copy_srv_rand {ro : RoState} {Γ : Env}
    (hMcpy : ∀ xs m P E, MemcpySpec ro xs m P E → Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E)
    {hsPtr inPtr : BitVec 64} {hs : SSL_HANDSHAKE} {msg : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hge : 42 ≤ msg.length) (hmax : msg.length < 2 ^ 64)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m) :
    have h32 : ((msg.drop 6).take 32).length = 32 := List.length_take_of_le (by simp; omega)
    ∀ (xs : Tup Val [i64, i64, i64]) P E,
      (xs.1 = hsPtr + 2072#64 ∧ xs.2.1 = inPtr + 6#64 ∧ xs.2.2.1 = 32#64 ∧
        ∀ m', (Eq ((hs.set_server_random (bytesToC0Arr 32 ((msg.drop 6).take 32) h32)).At hsPtr) ⋆
          Eq (msg.At inPtr) ⋆ R) m' → P () m') →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E := by
  intro h32; rintro ⟨a, b, c, ⟨⟩⟩ P E ⟨ha, hb, hc, hP⟩; dsimp only at ha hb hc; rw [ha, hb, hc]
  have hfHs := sep_slice_focus hsPtr hs.toBytes 2752 2072 32 (Eq (msg.At inPtr) ⋆ R) m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hm)
  rw [SSL_HANDSHAKE.slice_server_random] at hfHs
  refine hMcpy _ _ _ _ ⟨c0ArrToByteList hs.server_random, (msg.drop 6).take 32, _,
    c0ArrToByteList_length _, h32, by decide, hfHs,
    Or.inl (fun mR hmR => by
      have hfB := sep_slice_focus inPtr msg msg.length 6 32 _ mR rfl (by omega) hmax (by fperm hmR)
      exact ⟨_, by fperm hfB⟩), fun m' hm' => hP m' ?_⟩
  have hrep := sep_slice_repack hsPtr hs.toBytes ((msg.drop 6).take 32)
    (hs.set_server_random (bytesToC0Arr 32 ((msg.drop 6).take 32) h32)).toBytes
    2752 2072 32 (Eq (msg.At inPtr) ⋆ R) m' (SSL_HANDSHAKE.toBytes_length hs) h32 (by decide)
    (by decide) (by have h := SSL_HANDSHAKE.set_server_random_toBytes hs
                      (bytesToC0Arr 32 ((msg.drop 6).take 32) h32)
                    rwa [c0ArrToBytes_bytesToC0Arr] at h) (by fperm hm')
  fperm hrep

private theorem pop_stack3_u16_u16_u64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {p1 p2 p3 : BitVec 64} {v1 v2 : BitVec 16} {v3 : BitVec 64}
    {rc : BitVec 32} {mOut : Mem 64} {P : Mem 64 → Prop} {d1 d2 : Cont [i32]}
    (hd1 : ∀ (r : Tup Val [i32]) mo,
      (∃ m', (Eq m' ⋆ region p1 2) mo ∧ wpRoInd ro Γ Ψ Q X (.ret (Arg.var r.1, ())) m') → d1 r mo)
    (hd2 : ∀ (r : Tup Val [i32]) mo, (∃ m', (Eq m' ⋆ region p2 2) mo ∧
      wpRoInd ro Γ Ψ (fun r mo' => ∃ m'', (Eq m'' ⋆ region p1 2) mo' ∧ Q r m'')
        (fun f cs xs => X f cs xs ⋆ region p1 2) (.jump d1 (Arg.var r.1, ())) m') → d2 r mo)
    (hm : (((P ⋆ cell (t := i16) p1 v1) ⋆ cell (t := i16) p2 v2) ⋆ cell64 p3 v3) mOut)
    (hQ : ∀ mBase, P mBase → Q (rc, ()) mBase) :
    ∃ m', (Eq m' ⋆ region p3 8) mOut ∧ wpRoInd ro Γ Ψ
      (fun r mo' => ∃ m'', (Eq m'' ⋆ region p2 2) mo' ∧ (∃ m''', (Eq m''' ⋆ region p1 2) m'' ∧
        Q r m''')) (fun f cs xs => (X f cs xs ⋆ region p1 2) ⋆ region p2 2)
      (.jump d2 (Arg.var rc, ())) m' := by
  obtain ⟨m12, m3, hu3, hd3, hm12, h3⟩ := sep_iff.mp hm
  obtain ⟨m1, m2, hu2, hd2', hm1, h2⟩ := sep_iff.mp hm12
  obtain ⟨mB, m0, hu1, hd1', hmB, h1⟩ := sep_iff.mp hm1
  refine ⟨m12, sep_iff.mpr ⟨m12, m3, hu3, hd3, rfl, cell_to_region (b := 8) h3⟩, ?_⟩
  exact hd2 (rc, ()) m12 ⟨m1, sep_iff.mpr ⟨m1, m2, hu2, hd2', rfl, cell_to_region (b := 2) h2⟩,
    hd1 (rc, ()) m1 ⟨mB, sep_iff.mpr ⟨mB, m0, hu1, hd1', rfl, cell_to_region (b := 2) h1⟩,
      hQ mB hmB⟩⟩

set_option maxHeartbeats 500000 in
/-- `hs_step_server_hello_inner` processes a TLS 1.3 `ServerHello` / `HelloRetryRequest`
(`in_len < 42` → `-50`, parser/cipher/SID/group checks, HRR → `state = 2`, X25519/P-256 SH →
`server_random`, `tr_init_hash`, `hs_sh_install_keys_inner` → `state = 3`), refining
`Spec.tls13ClientStep` (`Func.wpRoInd`). -/
public theorem hs_step_server_hello_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hParse : ∀ xs m P E, ParseShRawSpec xs m P E →
      Γ "bssl_parse_tls13_sh_raw" [i64, i64, i64, i64, i64, i64] [i32] xs m P E)
    (hCip : ∀ xs m P E, SupportedCipherSpec xs m P E →
      Γ "is_supported_tls13_cipher" [i16] [i32] xs m P E)
    (hEq : ∀ xs m P E, CtMemeqSpec ro xs m P E → Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m P E)
    (hMcpy : ∀ xs m P E, MemcpySpec ro xs m P E → Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E)
    (hHrr : ∀ xs m P E, HsShHandleHrrSpec xs m P E →
      Γ "hs_sh_handle_hrr_inner" [i64, i16, i16, i64, i64, i64] [i32] xs m P E)
    (hP256 : ∀ xs m P E, ExtractP256KsSpec xs m P E →
      Γ "hs_extract_sh_p256_ks" [i64, i64, i64] [i32] xs m P E)
    (hTrInit : ∀ xs m P E, TrInitHashSpec xs m P E →
      Γ "bssl_transcript_init_hash" [i64, i16] [i32] xs m P E)
    (hInst : ∀ xs m P E, HsShInstallKeysSpec xs m P E →
      Γ "hs_sh_install_keys_inner" [i64, i64, i64] [i32] xs m P E)
    (hsPtr inPtr hrrPtr : BitVec 64) (hs : SSL_HANDSHAKE) (msg : List UInt8)
    (R R_ro : Mem 64 → Prop) (m : Mem 64) (hmax : msg.length < 2 ^ 64)
    (hhrrAddr : ro.addr "k_bssl_hrr_random" = some hrrPtr)
    (hhrrRo : (Eq (kHelloRetryRequest.At hrrPtr) ⋆ R_ro) ro.mem)
    (hdisj : ∀ (hs' : SSL_HANDSHAKE) m',
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → m'.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) m',
      (msg.length < 42 → rc = -50#32 ∧ hs' = hs) →
      (rc.toInt < 0 ∨ (rc = 1#32 ∧ hs'.dead = hs.dead ∧
        ((hs'.state = 2#32 ∧ hs'.hrr_received = 1#8) ∨ hs'.state = 3#32))) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_step_server_hello_inner_body
      (hsPtr, inPtr, BitVec.ofNat 64 msg.length, ()) m Q X := by
  dsimp only [Func.wpRoInd, hs_step_server_hello_inner_body]
  by_cases hlt42 : msg.length < 42
  · sym =>
      fsteps_nogrp
      all_goals tactic =>
        first | (change Q (-50#32, ()) m
                 exact hQ (-50#32) hs m (fun _ => ⟨rfl, rfl⟩) (Or.inl (by decide)) hm)
              | (exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; omega)
  · have hge42 : 42 ≤ msg.length := by omega
    have h4sub : BitVec.ofNat 64 msg.length - 4#64 = BitVec.ofNat 64 (msg.length - 4) := by
      bv_omega
    have hParseC : ∀ (cPtr gPtr kPtr : BitVec 64) (mCur : Mem 64),
        (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ cell (t := i16) cPtr 0#16 ⋆
          cell (t := i16) gPtr 0#16 ⋆ cell64 kPtr 0#64 ⋆ R) mCur →
        ∀ (xs : Tup Val [i64, i64, i64, i64, i64, i64]) P E,
          (xs.1 = inPtr + 4#64 ∧ xs.2.1 = BitVec.ofNat 64 (msg.length - 4) ∧
            xs.2.2.1 = cPtr ∧ xs.2.2.2.1 = gPtr ∧ xs.2.2.2.2.1 = hsPtr + 2200#64 ∧
            xs.2.2.2.2.2.1 = kPtr ∧
            ∀ (rc : BitVec 32) (c g : BitVec 16) (ks1 : List UInt8) (h32 : ks1.length = 32)
              (kl : BitVec 64) m1,
              (rc.toInt < 0 ∨ (rc = 1#32 ∧ (msg.getD 38 0).toNat ≤ 32 ∧
                39 + (msg.getD 38 0).toNat ≤ msg.length)) →
              (Eq ((hs.set_peer_pubkey (bytesToC0Arr 32 ks1 h32)).At hsPtr) ⋆ Eq (msg.At inPtr) ⋆
                cell (t := i16) cPtr c ⋆ cell (t := i16) gPtr g ⋆ cell64 kPtr kl ⋆ R) m1 →
              P (rc, ()) m1) →
          Γ "bssl_parse_tls13_sh_raw" [i64, i64, i64, i64, i64, i64] [i32] xs mCur P E := by
      intro cPtr gPtr kPtr mCur hmCur
      rintro ⟨a, b, c, d, e, f, ⟨⟩⟩ P E ⟨ha, hb, hc, hd, he, hf0, hP⟩
      dsimp only at ha hb hc hd he hf0; rw [ha, hb, hc, hd, he, hf0]
      have hfMsg := sep_slice_focus inPtr msg msg.length 4 (msg.length - 4) _ mCur rfl
        (by omega) hmax (by fperm hmCur)
      have hfHs := sep_slice_focus hsPtr hs.toBytes 2752 2200 32 _ mCur
        (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hfMsg)
      rw [SSL_HANDSHAKE.slice_peer_pubkey] at hfHs
      have hbodyL : ((msg.drop 4).take (msg.length - 4)).length = msg.length - 4 :=
        List.length_take_of_le (by simp)
      have h34 : ((msg.drop 4).take (msg.length - 4)).getD 34 0 = msg.getD 38 0 := by
        simp [List.getD, show 34 < msg.length - 4 by omega,
          List.getElem?_eq_getElem (by omega : 38 < msg.length)]
      refine hParse _ _ _ _ ⟨(msg.drop 4).take (msg.length - 4), c0ArrToByteList hs.peer_pubkey,
        0#16, 0#16, 0#64, _, by rw [hbodyL, bv64_ofNat_toNat (by omega)],
        by rw [bv64_ofNat_toNat (by omega)]; omega, c0ArrToByteList_length _, by fperm hfHs,
        fun rc c' g' ks1 kl m1 h32 hrc hm1 => hP rc c' g' ks1 h32 kl m1
          (by rcases hrc with hneg | ⟨rfl, hsl, hsf⟩
              · exact Or.inl hneg
              · rw [h34] at hsl hsf; rw [hbodyL] at hsf; exact Or.inr ⟨rfl, hsl, by omega⟩) ?_⟩
      have hrHs := sep_slice_repack hsPtr hs.toBytes ks1
        (hs.set_peer_pubkey (bytesToC0Arr 32 ks1 h32)).toBytes 2752 2200 32 _ m1
        (SSL_HANDSHAKE.toBytes_length hs) h32 (by decide) (by decide)
        (by have h := SSL_HANDSHAKE.set_peer_pubkey_toBytes hs (bytesToC0Arr 32 ks1 h32)
            rwa [c0ArrToBytes_bytesToC0Arr] at h) (by fperm hm1)
      have hbodyEq : (msg.drop 4).take (msg.length - 4) = msg.drop 4 :=
        List.take_of_length_le (by simp)
      have hrMsg := sep_slice_repack inPtr msg ((msg.drop 4).take (msg.length - 4)) msg msg.length
        4 (msg.length - 4) _ m1 rfl hbodyL (by omega) hmax
        (by rw [hbodyEq, show 4 + (msg.length - 4) = msg.length by omega, List.drop_length,
              List.append_nil, List.take_append_drop]) (by fperm hrHs)
      fperm hrMsg
    sym =>
      fsteps_nogrp
      all_goals (try (tactic =>
        exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; omega))
      ftactic =>
        have h1 := chain_sep_eq hm ‹(Eq m ⋆ _) _›; have h2 := chain_sep_eq h1 ‹_›
        have h3 := chain_sep_eq h2 ‹_›
        obtain ⟨cPtr, gPtr, kPtr, m3, hcEq, hgEq, hkEq, hmEq⟩ := bind_eq4
          (P := fun cPtr gPtr kPtr m3 =>
            ((((Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) ⋆ cell (t := i16) cPtr 0#16) ⋆
              cell (t := i16) gPtr 0#16) ⋆ cell64 kPtr 0#64) m3) _ _ _ _ h3
        have h30 : ((((Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) ⋆ cell (t := i16) cPtr 0#16) ⋆
            cell (t := i16) gPtr 0#16) ⋆ cell64 kPtr 0#64) m3 := by
          rw [← hcEq, ← hgEq, ← hkEq, ← hmEq]; exact h3
        have h3' : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ cell (t := i16) cPtr 0#16 ⋆
            cell (t := i16) gPtr 0#16 ⋆ cell64 kPtr 0#64 ⋆ R) m3 := by fperm h30
        rw [hcEq, hgEq, hkEq, hmEq]
        let OkSh (rc : BitVec 32) (hs' : SSL_HANDSHAKE) : Prop :=
          rc.toInt < 0 ∨ (rc = 1#32 ∧ hs'.dead = hs.dead ∧
            ((hs'.state = 2#32 ∧ hs'.hrr_received = 1#8) ∨ hs'.state = 3#32))
        have hPopRaw : ∀ {p1' p2' p3' : BitVec 64} (_ : p1' = cPtr) (_ : p2' = gPtr)
            (_ : p3' = kPtr) {d1 d2 d3 : Cont [i32]}
            (_ : ∀ (r : Tup Val [i32]) mo, (∃ m', (Eq m' ⋆ region p1' 2) mo ∧
              wpRoInd ro Γ Ψ Q X (.ret (rs := [i32]) (Arg.var r.1, ())) m') → d1 r mo)
            (_ : ∀ (r : Tup Val [i32]) mo, (∃ m', (Eq m' ⋆ region p2' 2) mo ∧ wpRoInd ro Γ Ψ
              (fun (r : Tup Val [i32]) mo' => ∃ m'', (Eq m'' ⋆ region p1' 2) mo' ∧ Q r m'')
              (fun f cs xs => X f cs xs ⋆ region p1' 2) (.jump d1 (Arg.var r.1, ())) m') → d2 r mo)
            (_ : ∀ (r : Tup Val [i32]) mo, (∃ m', (Eq m' ⋆ region p3' 8) mo ∧ wpRoInd ro Γ Ψ
              (fun (r : Tup Val [i32]) mo' => ∃ m'', (Eq m'' ⋆ region p2' 2) mo' ∧
                (∃ m''', (Eq m''' ⋆ region p1' 2) m'' ∧ Q r m'''))
              (fun f cs xs => (X f cs xs ⋆ region p1' 2) ⋆ region p2' 2)
              (.jump d2 (Arg.var r.1, ())) m') → d3 r mo),
            (∀ {rc : BitVec 32} {v1 v2 : BitVec 16} {v3 : BitVec 64} {hs' : SSL_HANDSHAKE}
              {mOut : Mem 64}, OkSh rc hs' → (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆
                cell (t := i16) cPtr v1 ⋆ cell (t := i16) gPtr v2 ⋆ cell64 kPtr v3 ⋆ R) mOut →
              ∃ m', (Eq m' ⋆ region p3' 8) mOut ∧ wpRoInd ro Γ Ψ
                (fun (r : Tup Val [i32]) mo' => ∃ m'', (Eq m'' ⋆ region p2' 2) mo' ∧
                  (∃ m''', (Eq m''' ⋆ region p1' 2) m'' ∧ Q r m'''))
                (fun f cs xs => (X f cs xs ⋆ region p1' 2) ⋆ region p2' 2)
                (.jump d2 (Arg.var rc, ())) m') ∧
            (∀ {rc : BitVec 32} {v1 v2 : BitVec 16} {v3 : BitVec 64} {hs' : SSL_HANDSHAKE}
              {mOut : Mem 64}, OkSh rc hs' → (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆
                cell (t := i16) cPtr v1 ⋆ cell (t := i16) gPtr v2 ⋆ cell64 kPtr v3 ⋆ R) mOut →
              d3 (rc, ()) mOut) := by
          rintro p1' p2' p3' rfl rfl rfl d1 d2 d3 hd1 hd2 hd3
          refine ⟨fun {rc v1 v2 v3 hs' mOut} hrc hmOut =>
              pop_stack3_u16_u16_u64 (mOut := mOut) hd1 hd2 (by fperm hmOut)
                (fun mB hmB => hQ rc hs' mB (fun h => absurd h hlt42) hrc hmB),
            fun {rc v1 v2 v3 hs' mOut} hrc hmOut => hd3 _ _
              (pop_stack3_u16_u16_u64 (mOut := mOut) hd1 hd2 (by fperm hmOut)
                (fun mB hmB => hQ rc hs' mB (fun h => absurd h hlt42) hrc hmB))⟩
        have hPair := @hPopRaw _ _ _ hcEq hgEq hkEq _ _ _
          (by assumption) (by assumption) (by assumption)
        rcases hPair with ⟨hPop, hDone⟩
        have hDisjRaw : ∀ {p1' p2' p3' : BitVec 64} (_ : p1' = cPtr) (_ : p2' = gPtr)
            (_ : p3' = kPtr) {b1 b2 b3 : List UInt8},
            (b1.At p1').inter ro.mem = ∅ → b1.length = 2 → (b2.At p2').inter ro.mem = ∅ →
            b2.length = 2 → (b3.At p3').inter ro.mem = ∅ → b3.length = 8 →
            ∀ {hs' : SSL_HANDSHAKE} {v1 v2 : BitVec 16} {v3 : BitVec 64} {mCur : Mem 64},
            (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ cell (t := i16) cPtr v1 ⋆
              cell (t := i16) gPtr v2 ⋆ cell64 kPtr v3 ⋆ R) mCur → mCur.inter ro.mem = ∅ := by
          rintro p1' p2' p3' rfl rfl rfl b1 b2 b3 hd1 hl1 hd2 hl2 hd3 hl3 hs' v1 v2 v3 mCur hmCur
          have hp : ((((Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) ⋆ cell (t := i16) p1' v1) ⋆
              cell (t := i16) p2' v2) ⋆ cell64 p3' v3) mCur := by fperm hmCur
          obtain ⟨m12, m3', hu3, _, hm12, h3c⟩ := sep_iff.mp hp
          obtain ⟨m1, m2, hu2, _, hm1, h2c⟩ := sep_iff.mp hm12
          obtain ⟨mB, m0, hu1, _, hmB, h1c⟩ := sep_iff.mp hm1
          rw [← hu3, ← hu2, ← hu1]
          exact union_inter_empty (union_inter_empty (union_inter_empty (hdisj hs' mB hmB)
            (bytes_cell_inter_empty (b := 2) (by decide) hl1 hd1 h1c))
            (bytes_cell_inter_empty (b := 2) (by decide) hl2 hd2 h2c))
            (bytes_cell_inter_empty (b := 8) (by decide) hl3 hd3 h3c)
        have hDisjS := @hDisjRaw _ _ _ hcEq hgEq hkEq _ _ _ (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption)
        refine FC.Head.head_wpRoInd_call rfl (hParseC cPtr gPtr kPtr m3 h3' _ _ _
          ⟨rfl, by dsimp only [vals, Arg.val]; exact h4sub, rfl, rfl,
            by dsimp only [vals, Arg.val]; change hsPtr + 2200#64 + 0#64 = _; rw [BitVec.add_zero],
            rfl, fun rcP cV gV ks1 h32 klV m1 hrcP hm1 => ?_⟩)
        have hdisj1 : m1.inter ro.mem = ∅ := hDisjS hm1
        generalize hhs1 : hs.set_peer_pubkey (bytesToC0Arr 32 ks1 h32) = hs1 at hm1
        have hd1 : hs1.dead = hs.dead := by rw [← hhs1]; rfl
        clear hhs1 ks1 h32
        have hPopC := fun {rc hs' mOut} =>
          hPop (rc := rc) (v1 := cV) (v2 := gV) (v3 := klV) (hs' := hs') (mOut := mOut)
        have hDoneC := fun {rc hs' mOut} =>
          hDone (rc := rc) (v1 := cV) (v2 := gV) (v3 := klV) (hs' := hs') (mOut := mOut)
        rcases hrcP with hneg | ⟨rfl, hsidLe, hsidFit⟩
        · have hslt : rcP.slt 0#32 = true := by
            simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_true_eq]; exact hneg
          sym =>
            fsteps_nogrp
            all_goals tactic =>
              first | exact absurd hslt (by simpa using ‹_›)
                    | exact hPopC (hs' := hs1) (Or.inl (by decide)) hm1
                    | exact hPopC (hs' := hs1) (Or.inl hneg) hm1
        · have hCipC : ∀ (xs : Tup Val [i16]) P E,
              (xs.1 = cV ∧ ∀ cipOk : BitVec 32, P (cipOk, ()) m1) →
              Γ "is_supported_tls13_cipher" [i16] [i32] xs m1 P E := by
            rintro ⟨a, ⟨⟩⟩ P E ⟨ha, hP⟩; dsimp only at ha; rw [ha]; exact hCip _ _ _ _ (hP _)
          have hSidEq : ∀ (xs : Tup Val [i64, i64, i64]) P E,
              (xs.1 = inPtr + 39#64 ∧ xs.2.1 = hsPtr + 2280#64 ∧
                xs.2.2.1 = BitVec.setWidth 64 (msg.getD 38 0).toBitVec ∧
                ∀ sidOk : BitVec 64, P (sidOk, ()) m1) →
              Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m1 P E := by
            rintro ⟨a, b, c, ⟨⟩⟩ P E ⟨ha, hb, hc0, hP⟩
            dsimp only at ha hb hc0; rw [ha, hb, hc0]
            have hsn : (BitVec.setWidth 64 (msg.getD 38 0).toBitVec).toNat =
                (msg.getD 38 0).toNat := by
              rw [bv_zext_toNat (by decide), UInt8.toNat_toBitVec]
            have hfM := sep_slice_focus inPtr msg msg.length 39 (msg.getD 38 0).toNat _ m1
              rfl hsidFit hmax (by fperm hm1)
            have hfH := sep_slice_focus hsPtr hs1.toBytes 2752 2280 (msg.getD 38 0).toNat _
              m1 (SSL_HANDSHAKE.toBytes_length hs1) (by omega) (by decide) (by fperm hm1)
            have hTakeH : (hs1.toBytes.drop 2280).take (msg.getD 38 0).toNat =
                (c0ArrToByteList hs1.legacy_session_id).take (msg.getD 38 0).toNat := by
              dsimp only [c0ArrToByteList]
              rw [← SSL_HANDSHAKE.slice_legacy_session_id hs1, List.take_take,
                Nat.min_eq_left hsidLe]
            rw [hTakeH] at hfH
            have hL2 : ((c0ArrToByteList hs1.legacy_session_id).take
                (msg.getD 38 0).toNat).length =
                (BitVec.setWidth 64 (msg.getD 38 0).toBitVec).toNat := by
              rw [hsn, List.length_take_of_le (by rw [c0ArrToByteList_length]; omega)]
            exact hEq _ _ _ _ ⟨(msg.drop 39).take (msg.getD 38 0).toNat,
              (c0ArrToByteList hs1.legacy_session_id).take (msg.getD 38 0).toNat,
              by rw [hsn]; exact List.length_take_of_le (by rw [List.length_drop]; omega), hL2,
              by omega, Or.inl ⟨_, hfM⟩, Or.inl ⟨_, hfH⟩, hP _⟩
          have hCp := hs_copy_srv_rand hMcpy (hs := hs1) hge42 hmax (by fperm hm1)
          have hsr32 : ((msg.drop 6).take 32).length = 32 :=
            List.length_take_of_le (by simp; omega)
          let Heap2 (hs2 : SSL_HANDSHAKE) (m2 : Mem 64) : Prop :=
            (Eq (hs2.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ (cell (t := i16) cPtr cV ⋆
              (cell (t := i16) gPtr gV ⋆ (cell64 kPtr klV ⋆ R)))) m2
          have hHrrEq : ∀ hs2 m2, Heap2 hs2 m2 → m2.inter ro.mem = ∅ →
              ∀ (xs : Tup Val [i64, i64, i64]) P E,
                (xs.1 = inPtr + 6#64 ∧ xs.2.1 = hrrPtr ∧ xs.2.2.1 = 32#64 ∧
                  ∀ isHrr : BitVec 64, P (isHrr, ()) m2) →
                Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m2 P E := by
            intro hs2 m2 hm2 hdisj2; rintro ⟨a, b, c, ⟨⟩⟩ P E ⟨ha, hb, hc0, hP⟩
            dsimp only [Heap2] at hm2; dsimp only at ha hb hc0; rw [ha, hb, hc0]
            have hfSr := sep_slice_focus inPtr msg msg.length 6 32 _ m2 rfl
              (by omega) hmax (by fperm hm2)
            exact hEq _ _ _ _ ⟨(msg.drop 6).take 32, kHelloRetryRequest, hsr32,
              by decide, by decide, Or.inl ⟨_, hfSr⟩, Or.inr ⟨hdisj2, R_ro, hhrrRo⟩, hP _⟩
          have hHrrC : ∀ hs2 m2, Heap2 hs2 m2 → hs2.dead = hs.dead →
              ∀ (xs : Tup Val [i64, i16, i16, i64, i64, i64]) P E,
                (xs.1 = hsPtr ∧ xs.2.1 = cV ∧ xs.2.2.1 = gV ∧ xs.2.2.2.1 = klV ∧
                  xs.2.2.2.2.1 = inPtr ∧ xs.2.2.2.2.2.1 = BitVec.ofNat 64 msg.length ∧
                  ∀ rc (hs' : SSL_HANDSHAKE) m',
                    (rc = -10#32 ∨ rc = -47#32 ∨ rc = -80#32 ∨ (rc = 1#32 ∧ hs'.state = 2#32 ∧
                      hs'.wait = 3#32 ∧ hs'.dead = hs.dead ∧ hs'.hrr_received = 1#8)) →
                    (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ cell (t := i16) cPtr cV ⋆
                      cell (t := i16) gPtr gV ⋆ cell64 kPtr klV ⋆ R) m' → P (rc, ()) m') →
                Γ "hs_sh_handle_hrr_inner" [i64, i16, i16, i64, i64, i64] [i32] xs m2 P E := by
            intro hs2 m2 hm2 hd2; rintro ⟨a, b, c, d, e, f, ⟨⟩⟩ P E ⟨ha, hb, hc0, hd, he, hf0, hP⟩
            dsimp only [Heap2] at hm2; dsimp only at ha hb hc0 hd he hf0
            rw [ha, hb, hc0, hd, he, hf0]
            exact hHrr _ _ _ _ ⟨hs2, msg, _, by rw [bv64_ofNat_toNat hmax],
              by rw [bv64_ofNat_toNat hmax]; exact hmax, by fperm hm2,
              fun rc hs' m' hrc hm' => hP rc hs' m' (by dsimp only at hrc; rwa [hd2] at hrc)
                (by fperm hm')⟩
          have hInstTail : ∀ (hs5 : SSL_HANDSHAKE) (m5 : Mem 64),
              (Eq (hs5.toBytes.At hsPtr) ⋆ (Eq (msg.At inPtr) ⋆ (cell (t := i16) cPtr cV ⋆
                (cell (t := i16) gPtr gV ⋆ (cell64 kPtr klV ⋆ R))))) m5 → hs5.dead = hs.dead →
              ∀ (xs : Tup Val [i64, i64, i64]) P E,
                (xs.1 = hsPtr ∧ xs.2.1 = inPtr ∧ xs.2.2.1 = BitVec.ofNat 64 msg.length ∧
                  ∀ rc (hs6 : SSL_HANDSHAKE) m6,
                    (rc = -80#32 ∨ rc = -47#32 ∨ (rc = 1#32 ∧ hs6.state = 3#32 ∧
                      hs6.wait = 3#32 ∧ hs6.dead = hs.dead)) →
                    (Eq (hs6.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ cell (t := i16) cPtr cV ⋆
                      cell (t := i16) gPtr gV ⋆ cell64 kPtr klV ⋆ R) m6 → P (rc, ()) m6) →
                Γ "hs_sh_install_keys_inner" [i64, i64, i64] [i32] xs m5 P E := by
            intro hs5 m5 hm5 hd5; rintro ⟨a, b, c, ⟨⟩⟩ P E ⟨ha, hb, hc0, hP⟩
            dsimp only at ha hb hc0; rw [ha, hb, hc0]
            exact hInst _ _ _ _ ⟨hs5, msg, _, by rw [bv64_ofNat_toNat hmax],
              by rw [bv64_ofNat_toNat hmax]; exact hmax, by fperm hm5,
              fun rc hs6 m6 hrc hm6 => hP rc hs6 m6 (by dsimp only at hrc; rwa [hd5] at hrc)
                (by fperm hm6)⟩
          have hDoneInst := fun {rc6 hs6 m6}
              (hrc6 : rc6 = -80#32 ∨ rc6 = -47#32 ∨
                (rc6 = 1#32 ∧ hs6.state = 3#32 ∧ hs6.wait = 3#32 ∧ hs6.dead = hs.dead)) hm6 =>
            hDoneC (rc := rc6) (hs' := hs6) (mOut := m6)
              (by rcases hrc6 with rfl | rfl | ⟨rfl, hst, _, hd6⟩
                  · exact Or.inl (by decide)
                  · exact Or.inl (by decide)
                  · exact Or.inr ⟨rfl, hd6, Or.inr hst⟩) hm6
          have hP256C : ∀ hs2 m2, Heap2 hs2 m2 → hs2.dead = hs.dead →
              ∀ (xs : Tup Val [i64, i64, i64]) P E,
                (xs.1 = hsPtr ∧ xs.2.1 = inPtr + 4#64 ∧
                  xs.2.2.1 = BitVec.ofNat 64 (msg.length - 4) ∧
                  ∀ rc (hs3 : SSL_HANDSHAKE) m3,
                    (rc = 0#32 ∨ (rc = 1#32 ∧ hs3.state = hs2.state ∧ hs3.dead = hs.dead ∧
                      hs3.cipher_id = hs2.cipher_id ∧ hs3.selected_group = hs2.selected_group)) →
                    (Eq (hs3.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ cell (t := i16) cPtr cV ⋆
                      cell (t := i16) gPtr gV ⋆ cell64 kPtr klV ⋆ R) m3 → P (rc, ()) m3) →
                Γ "hs_extract_sh_p256_ks" [i64, i64, i64] [i32] xs m2 P E := by
            intro hs2 m2 hm2 hd2; rintro ⟨a, b, c, ⟨⟩⟩ P E ⟨ha, hb, hc0, hP⟩
            dsimp only [Heap2] at hm2; dsimp only at ha hb hc0; rw [ha, hb, hc0]
            have hfMsg := sep_slice_focus inPtr msg msg.length 4 (msg.length - 4)
              _ m2 rfl (by omega) hmax (by fperm hm2)
            have hbodyL : ((msg.drop 4).take (msg.length - 4)).length = msg.length - 4 :=
              List.length_take_of_le (by simp)
            refine hP256 _ _ _ _ ⟨hs2, (msg.drop 4).take (msg.length - 4), _,
              by rw [hbodyL, bv64_ofNat_toNat (by omega)],
              by rw [bv64_ofNat_toNat (by omega)]; omega, by fperm hfMsg,
              fun rc hs3 m3 hrc hm3 => hP rc hs3 m3 (by dsimp only at hrc; rwa [hd2] at hrc) ?_⟩
            have hbe : (msg.drop 4).take (msg.length - 4) = msg.drop 4 :=
              List.take_of_length_le (by simp)
            have hrMsg := sep_slice_repack inPtr msg ((msg.drop 4).take (msg.length - 4))
              msg msg.length 4 (msg.length - 4) _ m3 rfl hbodyL (by omega) hmax
              (by rw [hbe, show 4 + (msg.length - 4) = msg.length by omega,
                    List.drop_length, List.append_nil, List.take_append_drop]) (by fperm hm3)
            fperm hrMsg
          sym =>
            fsteps_nogrp
            all_goals (try (tactic => exact absurd ‹_› (by decide : (1#32).slt 0#32 ≠ true)))
            fcall! hCipC; fstep; fstep
            · fsteps_nogrp; tactic => exact hPopC (hs' := hs1) (Or.inl (by decide)) hm1
            fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
            · fsteps_nogrp; tactic => exact hPopC (hs' := hs1) (Or.inl (by decide)) hm1
            ftactic =>
              refine wpRoInd_nonrec_join1 (fun J0 hJ0 => ?_)
              have hAfterSid : J0 () m1 := by
                apply hJ0 () m1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (hCp _ _ _
                      ⟨by dsimp only [vals, Arg.val]; change hsPtr + 2072#64 + 0#64 = _
                          rw [BitVec.add_zero], rfl, rfl, fun m2 hm2 => ?_⟩)
                    generalize hhs2 : hs1.set_server_random
                      (bytesToC0Arr 32 ((msg.drop 6).take 32) hsr32) = hs2 at hm2
                    have hd2 : hs2.dead = hs.dead := by rw [← hhs2]; exact hd1
                    clear hhs2
                    have hdisj2 : m2.inter ro.mem = ∅ :=
                      hDisjS (hs' := hs2) (v1 := cV) (v2 := gV) (v3 := klV) (by fperm hm2)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine FC.Head.head_wpRoInd_call rfl (hHrrEq hs2 m2 hm2 hdisj2 _ _ _
                          ⟨rfl, by dsimp only [vals, Arg.val]; change hrrPtr + 0#64 = _
                                   rw [BitVec.add_zero], rfl, fun isHrr => ?_⟩)
                        refine wpRoInd_if_eq1_u64 (fun _ => ?_) (fun _ => ?_)
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine FC.Head.head_wpRoInd_call rfl (hHrrC hs2 m2 hm2 hd2 _ _ _
                                ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun rcH hsH mH hrcH hmH =>
                                  hDoneC (by
                                    rcases hrcH with rfl | rfl | rfl | ⟨rfl, hst, _, hd', hhr⟩
                                    · exact Or.inl (by decide)
                                    · exact Or.inl (by decide)
                                    · exact Or.inl (by decide)
                                    · exact Or.inr ⟨rfl, hd', Or.inl ⟨hst, hhr⟩⟩) hmH⟩)
                        · refine wpRoInd_nonrec_join1 (fun J1 hJ1 => ?_)
                          have hAfterState2 : J1 () m2 := by
                            apply hJ1 () m2
                            refine wpRoInd_nonrec_join1 (fun J2 hJ2 => ?_)
                            have hAfterWant : ∀ (wg : BitVec 32), J2 (wg, ()) m2 := fun wg => by
                              apply hJ2 (wg, ()) m2
                              sym =>
                                fstep; fstep; fstep; fstep; fstep; fstep
                                · fsteps_nogrp
                                  tactic =>
                                    exact hPopC (hs' := hs2) (Or.inl (by decide)) (by fperm hm2)
                                ftactic =>
                                  refine wpRoInd_nonrec_join1 (fun J3 hJ3 => ?_)
                                  have hAfterGrp : ∀ (hs3 : SSL_HANDSHAKE) (m3 : Mem 64),
                                      hs3.dead = hs.dead → Heap2 hs3 m3 →
                                      m3.inter ro.mem = ∅ → J3 () m3 :=
                                    fun hs3 m3 hd3 hm3 hdisj3 => by
                                      apply hJ3 () m3
                                      clear hJ0 hJ1 hJ2 hJ3
                                      dsimp only [Heap2] at hm3
                                      have hDone80 := fun (hs' : SSL_HANDSHAKE) (mOut : Mem 64)
                                          (hm' : (Eq (hs'.At hsPtr) ⋆ (Eq (msg.At inPtr) ⋆
                                            (cell (t := i16) cPtr cV ⋆ (cell (t := i16) gPtr gV ⋆
                                              (cell64 kPtr klV ⋆ R))))) mOut) =>
                                        hDoneC (rc := -80#32) (hs' := hs') (mOut := mOut)
                                          (Or.inl (by decide)) (by fperm hm')
                                      sym =>
                                        fsteps_nogrp
                                        all_goals ftactic =>
                                          first
                                          | (exfalso
                                             have h1 : BitVec.setWidth 32 cV = 4866#32 := ‹_›
                                             have h2 : BitVec.setWidth 32 cV = 4865#32 := ‹_›
                                             rw [h1] at h2; exact absurd h2 (by decide))
                                          | (refine FC.Head.head_wpRoInd_call rfl
                                               (hInstTail _ _ (by assumption) (by exact hd3) _ _ _
                                                 ⟨rfl, rfl, rfl, fun _ _ _ hrc6 hm6 =>
                                                   hDoneInst hrc6 hm6⟩))
                                          | (refine FC.Head.head_wpRoInd_call rfl
                                               (mk_hs_tr_init_hash hTrInit (cid := cV)
                                                 (R := Eq (msg.At inPtr) ⋆ (cell (t := i16) cPtr cV
                                                   ⋆ (cell (t := i16) gPtr gV ⋆
                                                     (cell64 kPtr klV ⋆ R))))
                                                 (by dsimp only [SSL_HANDSHAKE.At]; assumption)
                                                 _ _ _ ⟨rfl, rfl, fun rc4 tr4 m4 hrc4 hm4 =>
                                                   wpRoInd_if_zero_jump80 (fun _ => hDone80 _ _ hm4)
                                                     (fun _ => by
                                                       sym =>
                                                         fsteps_nogrp
                                                         ftactic =>
                                                           exact FC.Head.head_wpRoInd_call rfl
                                                             (hInstTail _ _ hm4 (by exact hd3) _ _ _
                                                               ⟨rfl, rfl, rfl, fun _ _ _ hrc6 hm6 =>
                                                                 hDoneInst hrc6 hm6⟩))⟩))
                                  clear hJ3
                                  sym =>
                                    fsteps_nogrp
                                    all_goals ftactic =>
                                      first
                                      | exact hPopC (hs' := hs2) (Or.inl (by decide)) (by fperm hm2)
                                      | exact hAfterGrp hs2 m2 hd2 hm2 hdisj2
                                      | (refine FC.Head.head_wpRoInd_call rfl
                                           (hP256C hs2 m2 hm2 hd2 _ _ _
                                             ⟨rfl, rfl, by dsimp only [vals, Arg.val]; exact h4sub,
                                               fun rc3 hs3 m3 hrc3 hm3 => ?_⟩)
                                         rcases hrc3 with rfl | ⟨rfl, _, hd3, _, _⟩
                                         · sym =>
                                             fsteps_nogrp
                                             tactic => exact hPopC (Or.inl (by decide)) hm3
                                         · sym =>
                                             fsteps_nogrp
                                             tactic =>
                                               exact hAfterGrp hs3 m3 hd3
                                                 (by dsimp only [Heap2]; fperm hm3) (hDisjS hm3))
                            clear hJ2
                            sym => fsteps_nogrp; all_goals tactic => exact hAfterWant _
                          clear hJ1
                          sym =>
                            fsteps_nogrp
                            all_goals tactic =>
                              first | exact hPopC (hs' := hs2) (Or.inl (by decide)) (by fperm hm2)
                                    | exact hAfterState2
              clear hJ0
              sym =>
                fsteps_nogrp
                ftactic => try (rw [ofInt_ofBytes_take1 msg 38 (by omega)])
                fcall! hSidEq; fsteps_nogrp
                tactic => exact hPopC (hs' := hs1) (Or.inl (by decide)) hm1

/-- `hs_step_server_hello` wraps `hs_step_server_hello_inner` with `bssl_tls13_fail_closed`. -/
public theorem hs_step_server_hello_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInner : ∀ xs m P E, HsStepInnerSpec (fun hs hs' => hs'.dead = hs.dead ∧
      ((hs'.state = 2#32 ∧ hs'.hrr_received = 1#8) ∨ hs'.state = 3#32)) xs m P E →
      Γ "hs_step_server_hello_inner" [i64, i64, i64] [i32] xs m P E)
    (hFail : ∀ xs m P E, FailClosedSpec xs m P E →
      Γ "bssl_tls13_fail_closed" [i64, i32] [] xs m P E)
    (hsPtr inPtr : BitVec 64) (hs : SSL_HANDSHAKE) (msg : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (hmax : msg.length < 2 ^ 64) (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) m',
      ((rc.toInt < 0 ∧ HsFailClosedPost hs' (-rc)) ∨ (rc = 1#32 ∧ hs'.dead = hs.dead ∧
        ((hs'.state = 2#32 ∧ hs'.hrr_received = 1#8) ∨ hs'.state = 3#32))) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_step_server_hello_body
      (hsPtr, inPtr, BitVec.ofNat 64 msg.length, ()) m Q X := by
  dsimp only [Func.wpRoInd, hs_step_server_hello_body]
  refine FC.Head.head_wpRoInd_call rfl (hInner _ _ _ _ ⟨hs, msg, R,
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax],
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax]; exact hmax, hm,
    fun rc hs1 m1 hrc hm1 => wpRoInd_fail_closed_step hFail hrc hm1 hQ⟩)

/-! ## 4. EncryptedExtensions, Certificate, & CertificateVerify Transitions -/

private theorem pop_stack1_bytes {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {n : Nat} {p1 : BitVec 64} {bs1 : List UInt8}
    {rc : BitVec 32} {mOut : Mem 64} {P : Mem 64 → Prop} (h1L : bs1.length = n)
    (hm : (P ⋆ Eq (bs1.At p1)) mOut) (hQ : ∀ mBase, P mBase → Q (rc, ()) mBase) :
    ∃ m', (Eq m' ⋆ region p1 n) mOut ∧ wpRoInd ro Γ Ψ Q X (.ret (Arg.var rc, ())) m' := by
  obtain ⟨mB, m0, hu1, hd1', hmB, h1⟩ := sep_iff.mp hm
  exact ⟨mB, sep_iff.mpr ⟨mB, m0, hu1, hd1', rfl, ⟨bs1, h1L, h1.symm⟩⟩, hQ mB hmB⟩

private theorem pop_stack2_bytes_u64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {n : Nat} {p1 p2 : BitVec 64} {bs1 : List UInt8} {v2 : BitVec 64}
    {rc : BitVec 32} {mOut : Mem 64} {P : Mem 64 → Prop} {d1 : Cont [i32]} (h1L : bs1.length = n)
    (hd1 : ∀ (r : Tup Val [i32]) mo,
      (∃ m', (Eq m' ⋆ region p1 n) mo ∧ wpRoInd ro Γ Ψ Q X (.ret (Arg.var r.1, ())) m') → d1 r mo)
    (hm : ((P ⋆ Eq (bs1.At p1)) ⋆ cell64 p2 v2) mOut) (hQ : ∀ mBase, P mBase → Q (rc, ()) mBase) :
    ∃ m', (Eq m' ⋆ region p2 8) mOut ∧ wpRoInd ro Γ Ψ
      (fun r mo' => ∃ m'', (Eq m'' ⋆ region p1 n) mo' ∧ Q r m'')
      (fun f cs xs => X f cs xs ⋆ region p1 n) (.jump d1 (Arg.var rc, ())) m' := by
  obtain ⟨m1, m2, hu2, hd2, hm1, h2⟩ := sep_iff.mp hm
  obtain ⟨mB, m0, hu1, hd1', hmB, h1⟩ := sep_iff.mp hm1
  refine ⟨m1, sep_iff.mpr ⟨m1, m2, hu2, hd2, rfl, cell_to_region (b := 8) h2⟩, ?_⟩
  exact hd1 (rc, ()) m1 ⟨mB, sep_iff.mpr ⟨mB, m0, hu1, hd1', rfl, ⟨bs1, h1L, h1.symm⟩⟩, hQ mB hmB⟩

/-- `hs_step_encrypted_ext_inner` validates `EncryptedExtensions` framing (`blen < 2` or length
mismatch → `-50`), updates transcript on empty frame (`msg.length = 6 ∧ readU16At msg 4 = 0`), and
sets `state := 4` (`readCertificateRequest`), `wait := 3`, refining `Spec.tls13ClientStep`. -/
public theorem hs_step_encrypted_ext_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : ∀ xs m P E, HsReadU16Spec xs m P E → Γ "hs_read_u16" [i64] [i16] xs m P E)
    (hTrUpd : ∀ xs m P E, TrUpdateSpec xs m P E →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m P E)
    (hsPtr inPtr : BitVec 64) (hs : SSL_HANDSHAKE) (msg : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hge4 : 4 ≤ msg.length) (hmax : msg.length < 2 ^ 64)
    (hcase : msg.length < 6 ∨ 2 + (readU16At msg 4).toNat ≠ msg.length - 4 ∨ msg.length = 6)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) m',
      ((msg.length < 6 ∨ 2 + (readU16At msg 4).toNat ≠ msg.length - 4) →
        rc = -50#32 ∧ hs' = hs) →
      (rc = -50#32 ∨ rc = -80#32 ∨ (rc = 1#32 ∧ hs'.state = 4#32 ∧ hs'.wait = 3#32 ∧
        hs'.dead = hs.dead ∧
        (hs.dead = 0#8 → hsStateToSpec hs'.state hs'.dead = .readCertificateRequest))) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_step_encrypted_ext_inner_body
      (hsPtr, inPtr, BitVec.ofNat 64 msg.length, ()) m Q X := by
  dsimp only [Func.wpRoInd, hs_step_encrypted_ext_inner_body]
  by_cases hlt6 : msg.length < 6
  · sym =>
      fsteps_nogrp
      all_goals tactic =>
        first | (change Q (-50#32, ()) m
                 exact hQ (-50#32) hs m (fun _ => ⟨rfl, rfl⟩) (Or.inl rfl) hm)
              | (exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; bv_omega)
  · have hU4 := mk_hs_read_u16 hU16 (off := 4) (by omega) hmax (by fperm hm)
    by_cases hlenBad : 2 + (readU16At msg 4).toNat ≠ msg.length - 4
    · have hneBv : 2#64 + BitVec.setWidth 64 (readU16At msg 4) ≠
          BitVec.ofNat 64 msg.length - 4#64 := fun heq => hlenBad (by
        have hlt := (readU16At msg 4).isLt
        have := congrArg BitVec.toNat heq
        rw [bv16_zext64_eq_ofNat] at this
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega)
      sym =>
        fsteps_nogrp
        all_goals (try (tactic =>
          exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; bv_omega))
        fcall! hU4; fsteps_nogrp
        all_goals tactic =>
          first | (change Q (-50#32, ()) m
                   exact hQ (-50#32) hs m (fun _ => ⟨rfl, rfl⟩) (Or.inl rfl) hm)
                | exact absurd (Classical.not_not.mp ‹_›) hneBv
    · have hlen6 : msg.length = 6 := by
        rcases hcase with h | h | h
        · exact absurd h hlt6
        · exact absurd h hlenBad
        · exact h
      have h0 : readU16At msg 4 = 0#16 := BitVec.eq_of_toNat_eq (by
        simp only [BitVec.toNat_ofNat]; omega)
      sym =>
        fsteps_nogrp
        all_goals (try (tactic =>
          exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, hlen6] at *; bv_omega))
        fcall! hU4; fsteps_nogrp
        all_goals (try (tactic =>
          exfalso; rw [h0] at *; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, hlen6] at *
          bv_omega))
        ftactic =>
          have h1 := chain_sep_eq hm ‹(Eq m ⋆ _) _›
          obtain ⟨p0, bs0, m0, _, hpEq, hbsEq, hmEq, _⟩ := bind_eq4
            (P := fun p0 bs0 m0 (_ : Unit) =>
              ((Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) ⋆ bytes p0 bs0) m0) _ _ _ () h1
          have h10 : ((Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) ⋆ Eq (bs0.At p0)) m0 := by
            rw [← hpEq, ← hbsEq, ← hmEq]; exact h1
          have h32 : bs0.length = 32 := by rw [← hbsEq]; omega
          rw [hpEq, hmEq]
          have hPopRaw : ∀ {p0' : BitVec 64} (_ : p0' = p0)
              {rc : BitVec 32} {hs' : SSL_HANDSHAKE} {mOut : Mem 64},
              (rc = -80#32 ∨ (rc = 1#32 ∧ hs'.state = 4#32 ∧ hs'.wait = 3#32 ∧
                hs'.dead = hs.dead ∧
                (hs.dead = 0#8 → hsStateToSpec hs'.state hs'.dead = .readCertificateRequest))) →
              (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (bs0.At p0) ⋆ R) mOut →
              ∃ m', (Eq m' ⋆ region p0' 32) mOut ∧
                wpRoInd ro Γ Ψ Q X (.ret (rs := [i32]) (Arg.var rc, ())) m' := by
            rintro p0' rfl rc hs' mOut hrc hmOut
            exact pop_stack1_bytes h32 (by fperm hmOut) (fun mB hmB => hQ rc hs' mB
              (fun h => absurd h (by omega)) (Or.inr hrc) hmB)
          have hPop := @hPopRaw _ hpEq
          have hTU := mk_hs_tr_update hTrUpd hmax (by fperm h10)
          refine wpRoInd_group1
            (fun n (xs : Tup Val [i64, i64]) mL => n = 0 ∧ xs = (6#64, 0#64, ()) ∧ mL = m0)
            (fun _ n xs mL _ hInv => by
              rcases hInv with ⟨rfl, rfl, rfl⟩
              dsimp only [Blocks.get_here]
              sym =>
                fsteps_nogrp
                all_goals (try (tactic =>
                  exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, hlen6] at *
                  omega))
                fcall! hTU; fsteps_nogrp
                · tactic =>
                    refine hPop ?_ (by fperm)
                    exact Or.inr ⟨rfl, rfl, rfl, rfl, fun hal => by
                      change hsStateToSpec 4#32 hs.dead = _
                      rw [hal]; exact hsStateToSpec_live_4⟩
                · tactic => exact hPop (Or.inl rfl) (by fperm))
            (fun J hJ => hJ 0 _ m0 ⟨rfl, rfl, rfl⟩)

/-- `hs_step_encrypted_ext` wraps `hs_step_encrypted_ext_inner` with `bssl_tls13_fail_closed`. -/
public theorem hs_step_encrypted_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInner : ∀ xs m P E, HsStepInnerSpec (fun hs hs' =>
      hs'.state = 4#32 ∧ hs'.wait = 3#32 ∧ hs'.dead = hs.dead) xs m P E →
      Γ "hs_step_encrypted_ext_inner" [i64, i64, i64] [i32] xs m P E)
    (hFail : ∀ xs m P E, FailClosedSpec xs m P E →
      Γ "bssl_tls13_fail_closed" [i64, i32] [] xs m P E)
    (hsPtr inPtr : BitVec 64) (hs : SSL_HANDSHAKE) (msg : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (hmax : msg.length < 2 ^ 64) (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) m',
      ((rc.toInt < 0 ∧ HsFailClosedPost hs' (-rc)) ∨
        (rc = 1#32 ∧ hs'.state = 4#32 ∧ hs'.wait = 3#32 ∧ hs'.dead = hs.dead)) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_step_encrypted_ext_body
      (hsPtr, inPtr, BitVec.ofNat 64 msg.length, ()) m Q X := by
  dsimp only [Func.wpRoInd, hs_step_encrypted_ext_body]
  refine FC.Head.head_wpRoInd_call rfl (hInner _ _ _ _ ⟨hs, msg, R,
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax],
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax]; exact hmax, hm,
    fun rc hs1 m1 hrc hm1 => wpRoInd_fail_closed_step hFail hrc hm1 hQ⟩)

set_option maxHeartbeats 400000 in
/-- `hs_step_cert_inner` handles `CertificateRequest` (state `4`, `mtype = 13` → `5`) and
`Certificate` (`mtype = 11`: empty cert → `-116`, `.callInd` `verify_peer_cert` from `.data.rel.ro`
`+32`, transcript update → `state := 6`, `wait := 3`), refining `Spec.tls13ClientStep`. -/
public theorem hs_step_cert_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCr : ∀ xs m P E, ParseCertReqSpec xs m P E →
      Γ "hs_parse_cert_request" [i64, i64, i64] [i32] xs m P E)
    (hU24 : ∀ xs m P E, HsReadU24Spec xs m P E → Γ "hs_read_u24" [i64] [i32] xs m P E)
    (hTrUpd : ∀ xs m P E, TrUpdateSpec xs m P E →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m P E)
    (hsPtr inPtr verFn : BitVec 64) (hs : SSL_HANDSHAKE) (mtype : BitVec 8)
    (msg x509Bs : List UInt8)
    (R R_ro : Mem 64 → Prop) (m : Mem 64) (hge4 : 4 ≤ msg.length) (hmax : msg.length < 2 ^ 64)
    (hxL : x509Bs.length = 40) (hslot : (x509Bs.drop 32).take 8 = Int.toBytes 8 verFn.toInt)
    (hro : (Eq (x509Bs.At hs.x509_method) ⋆ R_ro) ro.mem)
    (hdisj : ∀ (hs' : SSL_HANDSHAKE) m',
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → m'.inter ro.mem = ∅)
    (hVer : ∀ xs m' P E, X509VerifyIndSpec xs m' P E → Ψ verFn [i64, i64, i64] [i32] xs m' P E)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) m',
      (rc.toInt < 0 ∨ (rc = 1#32 ∧ hs'.dead = hs.dead ∧
        ((hs.state = 4#32 ∧ mtype = 13#8 ∧ hs'.state = 5#32 ∧ hs'.cert_request_seen = 1#8) ∨
         (mtype = 11#8 ∧ hs'.state = 6#32 ∧ hs'.wait = 3#32 ∧
           (hs.dead = 0#8 → hsStateToSpec hs'.state hs'.dead = .readServerCertificateVerify))))) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_step_cert_inner_body
      (hsPtr, inPtr, BitVec.ofNat 64 msg.length, mtype, ()) m Q X := by
  have hld : BitVec.ofInt 64 (Int.ofBytes ((x509Bs.drop 32).take 8)) = verFn := by
    rw [hslot]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl verFn
  have h4sub : BitVec.ofNat 64 msg.length - 4#64 = BitVec.ofNat 64 (msg.length - 4) := by bv_omega
  have hCrC : ∀ (xs : Tup Val [i64, i64, i64]) P E,
      (xs.1 = hsPtr ∧ xs.2.1 = inPtr ∧ xs.2.2.1 = BitVec.ofNat 64 msg.length ∧
        ∀ rc (hs1 : SSL_HANDSHAKE) m1,
          (rc = -50#32 ∨ rc = -47#32 ∨ rc = -80#32 ∨
            (rc = 1#32 ∧ hs1.state = 5#32 ∧ hs1.wait = 3#32 ∧ hs1.dead = hs.dead ∧
              hs1.cert_request_seen = 1#8)) →
          (Eq (hs1.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m1 → P (rc, ()) m1) →
      Γ "hs_parse_cert_request" [i64, i64, i64] [i32] xs m P E := by
    rintro ⟨a, b, c, ⟨⟩⟩ P E ⟨ha, hb, hc0, hP⟩; dsimp only at ha hb hc0; rw [ha, hb, hc0]
    exact hCr _ _ _ _ ⟨hs, msg, R, by rw [bv64_ofNat_toNat hmax],
      by rw [bv64_ofNat_toNat hmax]; exact hmax, hm, hP⟩
  dsimp only [Func.wpRoInd, hs_step_cert_inner_body]
  by_cases hcr : hs.state = 4#32 ∧ mtype = 13#8
  · rcases hcr with ⟨hst4, hm13⟩; subst hm13
    sym =>
      fsteps_nogrp
      all_goals (try (tactic => exact absurd hst4 ‹_›))
      fcall! hCrC
      tactic =>
        rcases ‹_ = -50#32 ∨ _› with rfl | rfl | rfl | ⟨rfl, hst5, _, hd1, hcrs⟩
        · exact hQ (-50#32) _ _ (Or.inl (by decide)) ‹_›
        · exact hQ (-47#32) _ _ (Or.inl (by decide)) ‹_›
        · exact hQ (-80#32) _ _ (Or.inl (by decide)) ‹_›
        · exact hQ 1#32 _ _ (Or.inr ⟨rfl, hd1, Or.inl ⟨hst4, rfl, hst5, hcrs⟩⟩) ‹_›
  · have hncr : ¬(hs.state = 4#32 ∧ BitVec.setWidth 32 mtype = 13#32) := fun ⟨h1, h2⟩ =>
      hcr ⟨h1, BitVec.eq_of_toNat_eq (by
        have := congrArg BitVec.toNat h2; rwa [bv_zext_toNat (by decide)] at this)⟩
    by_cases hm11 : mtype = 11#8
    · subst hm11
      have hdisj0 : m.inter ro.mem = ∅ := hdisj hs m hm
      have runVerify : ∀ (m1 : Mem 64),
          (Eq ((hs.set_last_alert 50#32).At hsPtr) ⋆ (Eq (msg.At inPtr) ⋆ R)) m1 →
          ∀ (xs : Tup Val [i64, i64, i64]) P E,
            (xs.1 = hsPtr ∧ xs.2.1 = inPtr + 4#64 ∧ xs.2.2.1 = BitVec.ofNat 64 (msg.length - 4) ∧
              ∀ rc (hs2 : SSL_HANDSHAKE) m2,
                ((rc = 0#32 ∧ hs2.dead = hs.dead ∧ hs2.last_alert.toNat < 256) ∨
                 (rc = 1#32 ∧ hs2.dead = hs.dead ∧ hs2.cert_verified = 1#8 ∧
                   hs2.state = hs.state)) →
                (Eq (hs2.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m2 → P (rc, ()) m2) →
            Ψ verFn [i64, i64, i64] [i32] xs m1 P E := by
        intro m1 hm1; rintro ⟨a, b, c, ⟨⟩⟩ P E ⟨ha, hb, hc0, hP⟩
        dsimp only at ha hb hc0; rw [ha, hb, hc0]
        have hfMsg := sep_slice_focus inPtr msg msg.length 4 (msg.length - 4) _ m1 rfl
          (by omega) hmax (by fperm hm1)
        have hbodyL : ((msg.drop 4).take (msg.length - 4)).length = msg.length - 4 :=
          List.length_take_of_le (by simp)
        refine hVer _ _ _ _ ⟨hs.set_last_alert 50#32, (msg.drop 4).take (msg.length - 4), _,
          by rw [hbodyL, bv64_ofNat_toNat (by omega)],
          by rw [bv64_ofNat_toNat (by omega)]; omega, by fperm hfMsg,
          fun rc hs2 m2 hrc hm2 => hP rc hs2 m2 hrc ?_⟩
        have hbe : (msg.drop 4).take (msg.length - 4) = msg.drop 4 :=
          List.take_of_length_le (by simp)
        have hrMsg := sep_slice_repack inPtr msg ((msg.drop 4).take (msg.length - 4)) msg msg.length
          4 (msg.length - 4) _ m2 rfl hbodyL (by omega) hmax
          (by rw [hbe, show 4 + (msg.length - 4) = msg.length by omega, List.drop_length,
                List.append_nil, List.take_append_drop]) (by fperm hm2)
        fperm hrMsg
      have hU5_opt : msg.length = 8 → ∀ (xs : Tup Val [i64]) P E,
          (xs.1 = inPtr + 5#64 ∧ P (readU24At msg 5, ()) m) →
          Γ "hs_read_u24" [i64] [i32] xs m P E := fun h8 =>
        mk_hs_read_u24 hU24 (off := 5) (R := Eq (hs.At hsPtr) ⋆ R) (by omega) hmax (by fperm hm)
      sym =>
        fsteps_nogrp
        all_goals (try (tactic => exact hncr ⟨‹_›, by decide⟩))
        all_goals (try (
          fcall! (hU5_opt (by
            have hbv : BitVec.ofNat 64 msg.length = 8#64 := ‹_›
            have := congrArg BitVec.toNat hbv; rw [bv64_ofNat_toNat hmax] at this; exact this))
          fsteps_nogrp
          · tactic =>
              change Q (-116#32, ()) _
              exact hQ (-116#32) _ _ (Or.inl (by decide)) hm))
        all_goals ftactic =>
          have hd1 := hdisj (hs.set_last_alert 50#32) _
            (by rw [Std.ExtHashMap.sep_assoc]; assumption)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine FC.Head.head_wpRoInd_callInd hld rfl
                (runVerify _ (by assumption) _ _ _
                  ⟨rfl, rfl, by dsimp only [vals, Arg.val]; exact h4sub,
                    fun rc1 hs1 m1 hrc1 hm1 => ?_⟩)
              clear hm hdisj0
              rcases hrc1 with ⟨rfl, _, halt⟩ | ⟨rfl, hd1', _, _⟩
              · sym =>
                  fsteps_nogrp
                  all_goals tactic =>
                    refine hQ _ _ _ (Or.inl ?_) (by fperm)
                    first | decide
                          | (have hnz : hs1.last_alert ≠ 0#32 := ‹_›
                             have hpos : 0 < hs1.last_alert.toNat := by
                               rcases Nat.eq_zero_or_pos hs1.last_alert.toNat with h0 | hp
                               · exact absurd (BitVec.eq_of_toNat_eq h0) hnz
                               · exact hp
                             change (-hs1.last_alert).toInt < 0
                             rw [BitVec.toInt_neg_of_ne_intMin (by
                               intro heq; have h1 := congrArg BitVec.toNat heq
                               have hmin : (BitVec.intMin 32).toNat = 2147483648 := by decide
                               rw [hmin] at h1; omega)]
                             rw [BitVec.toInt_eq_toNat_of_lt (by omega)]; omega)
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hTU := mk_hs_tr_update hTrUpd hmax hm1
                    sym =>
                      fcall! hTU; fsteps_nogrp
                      · tactic =>
                          refine hQ 1#32 _ _ ?_
                            (by rw [Std.ExtHashMap.sep_assoc]; assumption)
                          exact Or.inr ⟨rfl, hd1', Or.inr ⟨rfl, rfl, rfl, fun hal => by
                            dsimp only [SSL_HANDSHAKE.set_wait, SSL_HANDSHAKE.set_state,
                              SSL_HANDSHAKE.set_transcript]
                            change hsStateToSpec 6#32 hs1.dead = _
                            rw [hd1', hal]; exact hsStateToSpec_live_6⟩⟩
                      · tactic =>
                          change Q (-80#32, ()) _
                          exact hQ (-80#32) _ _ (Or.inl (by decide)) (by fperm)
    · have hm11' : BitVec.setWidth 32 mtype ≠ 11#32 := fun heq =>
        hm11 (BitVec.eq_of_toNat_eq (by
          have := congrArg BitVec.toNat heq; rwa [bv_zext_toNat (by decide)] at this))
      sym =>
        fsteps_nogrp
        all_goals tactic =>
          first | exact hncr ⟨‹_›, ‹_›⟩
                | exact ‹¬¬ _› hm11'
                | (change Q (-10#32, ()) _; exact hQ (-10#32) hs m (Or.inl (by decide)) hm)

/-- `hs_step_cert` wraps `hs_step_cert_inner` with `bssl_tls13_fail_closed` on `< 0`. -/
public theorem hs_step_cert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInner : ∀ xs m P E, (fun (hsPtr, inPtr, inLen, mtype, ()) m Q E =>
      HsStepInnerSpec (fun hs hs' => hs'.dead = hs.dead ∧
        ((hs.state = 4#32 ∧ mtype = 13#8 ∧ hs'.state = 5#32) ∨
         (mtype = 11#8 ∧ hs'.state = 6#32))) (hsPtr, inPtr, inLen, ()) m Q E) xs m P E →
      Γ "hs_step_cert_inner" [i64, i64, i64, i8] [i32] xs m P E)
    (hFail : ∀ xs m P E, FailClosedSpec xs m P E →
      Γ "bssl_tls13_fail_closed" [i64, i32] [] xs m P E)
    (hsPtr inPtr : BitVec 64) (hs : SSL_HANDSHAKE) (msg : List UInt8) (mtype : BitVec 8)
    (R : Mem 64 → Prop) (m : Mem 64) (hmax : msg.length < 2 ^ 64)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) m',
      ((rc.toInt < 0 ∧ HsFailClosedPost hs' (-rc)) ∨ (rc = 1#32 ∧ hs'.dead = hs.dead ∧
        ((hs.state = 4#32 ∧ mtype = 13#8 ∧ hs'.state = 5#32) ∨
         (mtype = 11#8 ∧ hs'.state = 6#32)))) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_step_cert_body
      (hsPtr, inPtr, BitVec.ofNat 64 msg.length, mtype, ()) m Q X := by
  dsimp only [Func.wpRoInd, hs_step_cert_body]
  refine FC.Head.head_wpRoInd_call rfl (hInner _ _ _ _ ⟨hs, msg, R,
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax],
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax]; exact hmax, hm,
    fun rc hs1 m1 hrc hm1 => wpRoInd_fail_closed_step hFail hrc hm1 hQ⟩)

/-- `hs_step_cert_verify_inner` verifies Ed25519 `CertificateVerify` over `Spec.certVerifySigInput`,
wipes the 146B stack buffer, sets `negotiated_sig_alg := 0x0807`, updates transcript → `state := 7`
(`readServerFinished`), `wait := 3`, refining `Spec.tls13ClientStep` (`Func.wpRoInd`). -/
public theorem hs_step_cert_verify_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : ∀ xs m P E, HsReadU16Spec xs m P E → Γ "hs_read_u16" [i64] [i16] xs m P E)
    (hSigIn : ∀ xs m P E, CertVerifySigInputSpec xs m P E →
      Γ "bssl_tls13_cert_verify_sig_input" [i64, i32, i64, i64] [i32] xs m P E)
    (hEd : ∀ xs m P E, Ed25519VerifyCallSpec xs m P E →
      Γ "bssl_ed25519_verify" [i64, i64, i64, i64] [i32] xs m P E)
    (hZero : ∀ xs m P E, MemzeroSpec xs m P E → Γ "bssl_memzero_u8" [i64, i64] [] xs m P E)
    (hTrUpd : ∀ xs m P E, TrUpdateSpec xs m P E →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m P E)
    (hsPtr inPtr : BitVec 64) (hs : SSL_HANDSHAKE) (msg : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hge4 : 4 ≤ msg.length) (hmax : msg.length < 2 ^ 64)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) m',
      (hs.cert_verified = 0#8 → rc = -10#32 ∧ hs' = hs) →
      (rc = -10#32 ∨ rc = -50#32 ∨ rc = -47#32 ∨ rc = -51#32 ∨ rc = -80#32 ∨
        (rc = 1#32 ∧ hs'.state = 7#32 ∧ hs'.wait = 3#32 ∧ hs'.dead = hs.dead ∧
          hs'.negotiated_sig_alg = 0x0807#16 ∧
          (hs.dead = 0#8 → hsStateToSpec hs'.state hs'.dead = .readServerFinished))) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_step_cert_verify_inner_body
      (hsPtr, inPtr, BitVec.ofNat 64 msg.length, ()) m Q X := by
  dsimp only [Func.wpRoInd, hs_step_cert_verify_inner_body]
  by_cases hcv : hs.cert_verified = 0#8
  · have hcv32 : BitVec.setWidth 32 hs.cert_verified = 0#32 := by rw [hcv]; decide
    sym =>
      fsteps_nogrp
      all_goals tactic =>
        first | (change Q (-10#32, ()) m
                 exact hQ (-10#32) hs m (fun _ => ⟨rfl, rfl⟩) (Or.inl rfl) hm)
              | exact absurd hcv32 ‹_›
  · have hcv32 : BitVec.setWidth 32 hs.cert_verified ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hcv
    by_cases hlt8 : msg.length < 8
    · sym =>
        fsteps_nogrp
        all_goals tactic =>
          first | exact absurd ‹_› hcv32
                | (change Q (-50#32, ()) m
                   exact hQ (-50#32) hs m (fun h => absurd h hcv) (Or.inr (Or.inl rfl)) hm)
                | (exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; bv_omega)
    · have hU4 := mk_hs_read_u16 hU16 (off := 4) (by omega) hmax (by fperm hm)
      have hU6 := mk_hs_read_u16 hU16 (off := 6) (by omega) hmax (by fperm hm)
      sym =>
        fsteps_nogrp
        all_goals (try (tactic =>
          first | exact absurd ‹_› hcv32
                | (exfalso; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; bv_omega)))
        fcall! hU4; fsteps_nogrp; fcall! hU6; fsteps_nogrp
        · tactic =>
            change Q (-50#32, ()) m
            exact hQ (-50#32) hs m (fun h => absurd h hcv) (Or.inr (Or.inl rfl)) hm
        · tactic =>
            change Q (-47#32, ()) m
            exact hQ (-47#32) hs m (fun h => absurd h hcv) (Or.inr (Or.inr (Or.inl rfl))) hm
        · tactic =>
            change Q (-51#32, ()) m
            exact hQ (-51#32) hs m (fun h => absurd h hcv)
              (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hm
        ftactic =>
          have halg : readU16At msg 4 = 0x0807#16 :=
            (bv16_zext32_eq_iff _ _).mp (Classical.not_not.mp ‹¬¬ _ = 0x0807#32›)
          have hlen72 : msg.length = 72 := by
            have h64 : BitVec.setWidth 64 (readU16At msg 6) = 64#64 :=
              Classical.not_not.mp ‹¬¬ _ = 64#64›
            have hbl : 4#64 + BitVec.setWidth 64 (readU16At msg 6) =
                BitVec.ofNat 64 msg.length - 4#64 := Classical.not_not.mp ‹¬¬ _ = _ - 4#64›
            rw [h64] at hbl; bv_omega
          have h1 := chain_sep_eq hm ‹(Eq m ⋆ _) _›
          have h2 := chain_sep_eq h1 ‹_›
          obtain ⟨p1, p2, bs0, m0, hp1Eq, hp2Eq, hbsEq, hmEq⟩ := bind_eq4
            (P := fun p1 p2 bs0 m0 =>
              (((Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) ⋆ bytes p1 bs0) ⋆
                cell64 p2 0#64) m0) _ _ _ _ h2
          have h20 : (((Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) ⋆ Eq (bs0.At p1)) ⋆
              cell64 p2 0#64) m0 := by rw [← hp1Eq, ← hp2Eq, ← hbsEq, ← hmEq]; exact h2
          have h146 : bs0.length = 146 := by rw [← hbsEq]; omega
          rw [hp1Eq, hp2Eq, hmEq]
          have hPopRaw : ∀ {p1' p2' : BitVec 64} (_ : p1' = p1) (_ : p2' = p2) {d1 : Cont [i32]}
              (_ : ∀ (r : Tup Val [i32]) mo, (∃ m', (Eq m' ⋆ region p1' 146) mo ∧
                wpRoInd ro Γ Ψ Q X (.ret (rs := [i32]) (Arg.var r.1, ())) m') → d1 r mo)
              {rc : BitVec 32} {bs1 : List UInt8} (_ : bs1.length = 146) {v2 : BitVec 64}
              {hs' : SSL_HANDSHAKE} {mOut : Mem 64},
              (rc = -10#32 ∨ rc = -50#32 ∨ rc = -47#32 ∨ rc = -51#32 ∨ rc = -80#32 ∨
                (rc = 1#32 ∧ hs'.state = 7#32 ∧ hs'.wait = 3#32 ∧ hs'.dead = hs.dead ∧
                  hs'.negotiated_sig_alg = 0x0807#16 ∧
                  (hs.dead = 0#8 → hsStateToSpec hs'.state hs'.dead = .readServerFinished))) →
              (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (bs1.At p1) ⋆ cell64 p2 v2 ⋆ R) mOut →
              ∃ m', (Eq m' ⋆ region p2' 8) mOut ∧ wpRoInd ro Γ Ψ
                (fun (r : Tup Val [i32]) mo' => ∃ m'', (Eq m'' ⋆ region p1' 146) mo' ∧ Q r m'')
                (fun f cs xs => X f cs xs ⋆ region p1' 146) (.jump d1 (Arg.var rc, ())) m' := by
            rintro p1' p2' rfl rfl d1 hd1 rc bs1 h1L v2 hs' mOut hrc hmOut
            exact pop_stack2_bytes_u64 h1L hd1 (by fperm hmOut)
              (fun mB hmB => hQ rc hs' mB (fun h => absurd h hcv) hrc hmB)
          have hPop := @hPopRaw _ _ hp1Eq hp2Eq _ (by assumption)
          have hSigInC : ∀ (xs : Tup Val [i64, i32, i64, i64]) P E,
              (xs.1 = hsPtr ∧ xs.2.1 = 1#32 ∧ xs.2.2.1 = p1 ∧ xs.2.2.2.1 = p2 ∧
                ∀ rc (buf : List UInt8) (oLen : BitVec 64) m1, buf.length = 146 →
                  (rc = 0#32 ∨ (rc = 1#32 ∧ (oLen = 130#64 ∨ oLen = 146#64))) →
                  (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (buf.At p1) ⋆
                    cell64 p2 oLen ⋆ R) m1 → P (rc, ()) m1) →
              Γ "bssl_tls13_cert_verify_sig_input" [i64, i32, i64, i64] [i32] xs m0 P E := by
            rintro ⟨a, b, c, d, ⟨⟩⟩ P E ⟨ha, hb, hc0, hd0, hP⟩
            dsimp only at ha hb hc0 hd0; rw [ha, hb, hc0, hd0]
            exact hSigIn _ _ _ _ ⟨hs, bs0, 0#64, Eq (msg.At inPtr) ⋆ R, h146, by fperm h20,
              fun rc buf oLen m1 hbL hrc hm1 => hP rc buf oLen m1 hbL
                (by rcases hrc with rfl | ⟨rfl, ho, _⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨rfl, ho⟩) (by fperm hm1)⟩
          have hZeroC : ∀ (buf : List UInt8) (oLen : BitVec 64) (m1 : Mem 64), buf.length = 146 →
              (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (buf.At p1) ⋆ cell64 p2 oLen ⋆ R) m1 →
              ∀ (xs : Tup Val [i64, i64]) P E,
                (xs.1 = p1 ∧ xs.2.1 = 146#64 ∧
                  ∀ m2, (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆
                    Eq ((List.replicate 146 0).At p1) ⋆ cell64 p2 oLen ⋆ R) m2 → P () m2) →
                Γ "bssl_memzero_u8" [i64, i64] [] xs m1 P E := by
            intro buf oLen m1 hbL hm1; rintro ⟨a, b, ⟨⟩⟩ P E ⟨ha, hb, hP⟩
            dsimp only at ha hb; rw [ha, hb]
            exact hZero _ _ _ _ ⟨buf, _, hbL, by decide, by fperm hm1,
              fun m2 hm2 => hP m2 (by fperm hm2)⟩
          sym =>
            fcall! hSigInC
            ftactic =>
              rename_i rc1 buf oLen m1 hbL hrc1 hm1
              have hZ := hZeroC buf oLen m1 hbL hm1
              rcases hrc1 with rfl | ⟨rfl, hoLen⟩
              · sym =>
                  fsteps_nogrp; fcall! hZ; fsteps_nogrp
                  tactic =>
                    exact hPop List.length_replicate
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by fperm)
              · have hEdC : ∀ (xs : Tup Val [i64, i64, i64, i64]) P E,
                    (xs.1 = hsPtr + 2200#64 ∧ xs.2.1 = p1 ∧ xs.2.2.1 = oLen ∧
                      xs.2.2.2.1 = inPtr + 8#64 ∧
                      ∀ rc, (rc = 0#32 ∨ rc = 1#32) → P (rc, ()) m1) →
                    Γ "bssl_ed25519_verify" [i64, i64, i64, i64] [i32] xs m1 P E := by
                  rintro ⟨a, b, c, d, ⟨⟩⟩ P E ⟨ha, hb, hc0, hd, hP⟩
                  dsimp only at ha hb hc0 hd; rw [ha, hb, hc0, hd]
                  have hfPub := sep_slice_focus hsPtr hs.toBytes 2752 2200 32 _ m1
                    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hm1)
                  rw [SSL_HANDSHAKE.slice_peer_pubkey] at hfPub
                  have hfSig := sep_slice_focus inPtr msg msg.length 8 64 _ m1 rfl
                    (by omega) hmax (by fperm hfPub)
                  have hoLe : oLen.toNat ≤ 146 := by rcases hoLen with rfl | rfl <;> decide
                  have hfBuf := sep_slice_focus p1 buf 146 0 oLen.toNat _ m1 hbL
                    (by omega) (by decide) (by fperm hfSig)
                  rw [BitVec.add_zero] at hfBuf
                  exact hEd _ _ _ _ ⟨c0ArrToByteList hs.peer_pubkey, (buf.drop 0).take oLen.toNat,
                    (msg.drop 8).take 64, _, c0ArrToByteList_length _,
                    List.length_take_of_le (by simp [hbL]; omega), by omega,
                    List.length_take_of_le (by simp; omega), by fperm hfBuf, hP⟩
                sym =>
                  fsteps_nogrp; fcall! hEdC; fsteps_nogrp; fcall! hZ; fsteps_nogrp
                  · tactic =>
                      exact hPop List.length_replicate
                        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by fperm)
                  ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (mk_hs_tr_update hTrUpd (dataPtr := inPtr)
                      hmax (by dsimp only [SSL_HANDSHAKE.At]; rw [Std.ExtHashMap.sep_assoc]
                               assumption) _ _ _ ⟨rfl, rfl, rfl, fun rcT trT mT hrcT hmT => ?_⟩)
                    rcases hrcT with rfl | rfl
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          exact hPop List.length_replicate
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by fperm hmT)
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          refine hPop List.length_replicate ?_ (by fperm)
                          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, halg,
                            fun hal => by
                              change hsStateToSpec 7#32 hs.dead = _
                              rw [hal]; exact hsStateToSpec_live_7⟩))))

/-- `hs_step_cert_verify` wraps `hs_step_cert_verify_inner` with `bssl_tls13_fail_closed`. -/
public theorem hs_step_cert_verify_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInner : ∀ xs m P E, HsStepInnerSpec (fun hs hs' => hs'.state = 7#32 ∧ hs'.wait = 3#32 ∧
      hs'.dead = hs.dead ∧ hs'.negotiated_sig_alg = 0x0807#16) xs m P E →
      Γ "hs_step_cert_verify_inner" [i64, i64, i64] [i32] xs m P E)
    (hFail : ∀ xs m P E, FailClosedSpec xs m P E →
      Γ "bssl_tls13_fail_closed" [i64, i32] [] xs m P E)
    (hsPtr inPtr : BitVec 64) (hs : SSL_HANDSHAKE) (msg : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (hmax : msg.length < 2 ^ 64) (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) m',
      ((rc.toInt < 0 ∧ HsFailClosedPost hs' (-rc)) ∨ (rc = 1#32 ∧ hs'.state = 7#32 ∧
        hs'.wait = 3#32 ∧ hs'.dead = hs.dead ∧ hs'.negotiated_sig_alg = 0x0807#16)) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_step_cert_verify_body
      (hsPtr, inPtr, BitVec.ofNat 64 msg.length, ()) m Q X := by
  dsimp only [Func.wpRoInd, hs_step_cert_verify_body]
  refine FC.Head.head_wpRoInd_call rfl (hInner _ _ _ _ ⟨hs, msg, R,
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax],
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax]; exact hmax, hm,
    fun rc hs1 m1 hrc hm1 => wpRoInd_fail_closed_step hFail hrc hm1 hQ⟩)

/-! ## 5. ServerFinished & Application Traffic Key Installation -/

/-- Modular callee spec for `hs_sf_install_app(hs, out, out_len)`. -/
@[expose] public def HsSfInstallAppSpec : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (out0 : List UInt8) (ol0 : BitVec 64) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ Eq (out0.At outPtr) ⋆ cell64 outLenPtr ol0 ⋆ R) m ∧
      ∀ rc (hs' : SSL_HANDSHAKE) (out1 : List UInt8) (ol1 : BitVec 64) m',
        (rc = -80#32 ∨ (rc = 1#32 ∧ hs'.state = 14#32 ∧ hs'.wait = 1#32 ∧ hs'.dead = hs.dead)) →
        (Eq (hs'.At hsPtr) ⋆ Eq (out1.At outPtr) ⋆ cell64 outLenPtr ol1 ⋆ R) m' → Q (rc, ()) m'

/-- `hs_step_server_finished_inner` verifies `ServerFinished` HMAC via `bssl_ct_memeq` (wiping the
48B stack buffer), sets `finished_verified := 1`, updates transcript, and calls `hs_sf_install_app`
→ `state = 14` (`done`), `wait = 1`, refining `Spec.tls13ClientStep` (`Func.wpRoInd`). -/
public theorem hs_step_server_finished_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMac : ∀ xs m P E, HsFinishedMacSpec xs m P E →
      Γ "bssl_tls13_finished_mac" [i64, i64, i64, i32] [i32] xs m P E)
    (hEq : ∀ xs m P E, CtMemeqSpec ro xs m P E → Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m P E)
    (hZero : ∀ xs m P E, MemzeroSpec xs m P E → Γ "bssl_memzero_u8" [i64, i64] [] xs m P E)
    (hTrUpd : ∀ xs m P E, TrUpdateSpec xs m P E →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m P E)
    (hApp : ∀ xs m P E, HsSfInstallAppSpec xs m P E →
      Γ "hs_sf_install_app" [i64, i64, i64] [i32] xs m P E)
    (hsPtr inPtr outPtr outLenPtr : BitVec 64) (hs : SSL_HANDSHAKE) (msg out0 : List UInt8)
    (ol0 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hge4 : 4 ≤ msg.length) (hmax : msg.length < 2 ^ 64)
    (hhl : hs.hash_len = 32#8 ∨ hs.hash_len = 48#8)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out0.At outPtr) ⋆
      cell64 outLenPtr ol0 ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) (out1 : List UInt8) (ol1 : BitVec 64) m',
      (msg.length - 4 ≠ hs.hash_len.toNat → rc = -50#32 ∧ hs' = hs) →
      (rc = -50#32 ∨ rc = -51#32 ∨ rc = -80#32 ∨
        (rc = 1#32 ∧ hs'.state = 14#32 ∧ hs'.wait = 1#32 ∧ hs'.dead = hs.dead ∧
          (hs.dead = 0#8 → hsStateToSpec hs'.state hs'.dead = .done))) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out1.At outPtr) ⋆
        cell64 outLenPtr ol1 ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_step_server_finished_inner_body
      (hsPtr, inPtr, BitVec.ofNat 64 msg.length, outPtr, outLenPtr, ()) m Q X := by
  have hhlLe : hs.hash_len.toNat ≤ 48 := by rcases hhl with h | h <;> rw [h] <;> decide
  have hhlNat : (BitVec.setWidth 64 hs.hash_len).toNat = hs.hash_len.toNat := by
    rw [bv_zext_toNat (by decide)]
  dsimp only [Func.wpRoInd, hs_step_server_finished_inner_body]
  by_cases hbl : msg.length - 4 ≠ hs.hash_len.toNat
  · have hne : BitVec.ofNat 64 msg.length - 4#64 ≠ BitVec.setWidth 64 hs.hash_len := fun heq =>
      hbl (by have := congrArg BitVec.toNat heq; rw [hhlNat] at this
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega)
    sym =>
      fsteps_nogrp
      all_goals tactic =>
        first | (change Q (-50#32, ()) m
                 exact hQ (-50#32) hs out0 ol0 m (fun _ => ⟨rfl, rfl⟩) (Or.inl rfl) hm)
              | exact absurd (Classical.not_not.mp ‹_›) hne
  · have hlenEq : msg.length - 4 = hs.hash_len.toNat := Classical.not_not.mp hbl
    have hEqBv : BitVec.ofNat 64 msg.length - 4#64 = BitVec.setWidth 64 hs.hash_len :=
      BitVec.eq_of_toNat_eq (by
        rw [hhlNat]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    sym =>
      fsteps_nogrp
      all_goals (try (tactic => exact absurd hEqBv ‹_›))
      ftactic =>
        have h1 := chain_sep_eq hm ‹(Eq m ⋆ _) _›
        have h2 := chain_sep_eq h1 ‹_›
        obtain ⟨p1, p2, bs0, m0, hp1Eq, hp2Eq, hbsEq, hmEq⟩ := bind_eq4
          (P := fun p1 p2 bs0 m0 =>
            (((Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out0.At outPtr) ⋆
              cell64 outLenPtr ol0 ⋆ R) ⋆ bytes p1 bs0) ⋆ cell64 p2 0#64) m0) _ _ _ _ h2
        have h20 : (((Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out0.At outPtr) ⋆
            cell64 outLenPtr ol0 ⋆ R) ⋆ Eq (bs0.At p1)) ⋆ cell64 p2 0#64) m0 := by
          rw [← hp1Eq, ← hp2Eq, ← hbsEq, ← hmEq]; exact h2
        have h48 : bs0.length = 48 := by rw [← hbsEq]; omega
        rw [hp1Eq, hp2Eq, hmEq]
        have hPopRaw : ∀ {p1' p2' : BitVec 64} (_ : p1' = p1) (_ : p2' = p2) {d1 : Cont [i32]}
            (_ : ∀ (r : Tup Val [i32]) mo, (∃ m', (Eq m' ⋆ region p1' 48) mo ∧
              wpRoInd ro Γ Ψ Q X (.ret (rs := [i32]) (Arg.var r.1, ())) m') → d1 r mo)
            {rc : BitVec 32} {bs1 : List UInt8} (_ : bs1.length = 48) {v2 : BitVec 64}
            {hs' : SSL_HANDSHAKE} {out1 : List UInt8} {ol1 : BitVec 64} {mOut : Mem 64},
            (rc = -50#32 ∨ rc = -51#32 ∨ rc = -80#32 ∨ (rc = 1#32 ∧ hs'.state = 14#32 ∧
              hs'.wait = 1#32 ∧ hs'.dead = hs.dead ∧
              (hs.dead = 0#8 → hsStateToSpec hs'.state hs'.dead = .done))) →
            (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out1.At outPtr) ⋆ cell64 outLenPtr ol1 ⋆
              Eq (bs1.At p1) ⋆ cell64 p2 v2 ⋆ R) mOut →
            ∃ m', (Eq m' ⋆ region p2' 8) mOut ∧ wpRoInd ro Γ Ψ
              (fun (r : Tup Val [i32]) mo' => ∃ m'', (Eq m'' ⋆ region p1' 48) mo' ∧ Q r m'')
              (fun f cs xs => X f cs xs ⋆ region p1' 48) (.jump d1 (Arg.var rc, ())) m' := by
          rintro p1' p2' rfl rfl d1 hd1 rc bs1 h1L v2 hs' out1 ol1 mOut hrc hmOut
          exact pop_stack2_bytes_u64 h1L hd1 (by fperm hmOut)
            (fun mB hmB => hQ rc hs' out1 ol1 mB (fun h => absurd h hbl) hrc hmB)
        have hPop := @hPopRaw _ _ hp1Eq hp2Eq _ (by assumption)
        have hMacC : ∀ (xs : Tup Val [i64, i64, i64, i32]) P E,
            (xs.1 = hsPtr ∧ xs.2.1 = p1 ∧ xs.2.2.1 = p2 ∧ xs.2.2.2.1 = 1#32 ∧
              ∀ rc (buf : List UInt8) (mLen : BitVec 64) m1, buf.length = 48 →
                (rc = 0#32 ∨ (rc = 1#32 ∧ mLen = BitVec.setWidth 64 hs.hash_len)) →
                (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out0.At outPtr) ⋆ cell64 outLenPtr ol0 ⋆
                  Eq (buf.At p1) ⋆ cell64 p2 mLen ⋆ R) m1 → P (rc, ()) m1) →
            Γ "bssl_tls13_finished_mac" [i64, i64, i64, i32] [i32] xs m0 P E := by
          rintro ⟨a, b, c, d, ⟨⟩⟩ P E ⟨ha, hb, hc0, hd, hP⟩
          dsimp only at ha hb hc0 hd; rw [ha, hb, hc0, hd]
          have hfB := sep_slice_focus p1 bs0 48 0 hs.hash_len.toNat _ m0 h48
            (by omega) (by decide) (by fperm h20)
          rw [BitVec.add_zero] at hfB
          refine hMac _ _ _ _ ⟨hs, (bs0.drop 0).take hs.hash_len.toNat, 0#64, _,
            List.length_take_of_le (by simp [h48]; omega), hhl, by fperm hfB,
            fun rc mac mLen m1 hmL hrc hm1 => hP rc (mac ++ bs0.drop hs.hash_len.toNat) mLen m1
              (by simp [hmL, h48]; omega) hrc ?_⟩
          have hrB := sep_slice_repack p1 bs0 mac (mac ++ bs0.drop hs.hash_len.toNat) 48 0
            hs.hash_len.toNat _ m1 h48 hmL (by omega) (by decide) (by simp)
            (by rw [BitVec.add_zero]; fperm hm1)
          fperm hrB
        have hZeroC : ∀ (buf : List UInt8) (mLen : BitVec 64) (m1 : Mem 64), buf.length = 48 →
            (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out0.At outPtr) ⋆ cell64 outLenPtr ol0 ⋆
              Eq (buf.At p1) ⋆ cell64 p2 mLen ⋆ R) m1 →
            ∀ (xs : Tup Val [i64, i64]) P E,
              (xs.1 = p1 ∧ xs.2.1 = 48#64 ∧
                ∀ m2, (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out0.At outPtr) ⋆
                  cell64 outLenPtr ol0 ⋆ Eq ((List.replicate 48 0).At p1) ⋆
                  cell64 p2 mLen ⋆ R) m2 → P () m2) →
              Γ "bssl_memzero_u8" [i64, i64] [] xs m1 P E := by
          intro buf mLen m1 h48 hm1; rintro ⟨a, b, ⟨⟩⟩ P E ⟨ha, hb, hP⟩
          dsimp only at ha hb; rw [ha, hb]
          exact hZero _ _ _ _ ⟨buf, _, h48, by decide, by fperm hm1,
            fun m2 hm2 => hP m2 (by fperm hm2)⟩
        sym =>
          fcall! hMacC
          ftactic =>
            rename_i rc1 buf mLen m1 h48 hrc1 hm1
            have hZ := hZeroC buf mLen m1 h48 hm1
            rcases hrc1 with rfl | ⟨rfl, rfl⟩
            · sym =>
                fsteps_nogrp; fcall! hZ; fsteps_nogrp
                tactic => exact hPop List.length_replicate (Or.inr (Or.inr (Or.inl rfl))) (by fperm)
            · have hEqC : ∀ (xs : Tup Val [i64, i64, i64]) P E,
                  (xs.1 = inPtr + 4#64 ∧ xs.2.1 = p1 ∧
                    xs.2.2.1 = BitVec.setWidth 64 hs.hash_len ∧
                    P (if (msg.drop 4).take hs.hash_len.toNat = buf.take hs.hash_len.toNat
                      then 1#64 else 0#64, ()) m1) →
                  Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m1 P E := by
                rintro ⟨a, b, c, ⟨⟩⟩ P E ⟨ha, hb, hc0, hP⟩
                dsimp only at ha hb hc0; rw [ha, hb, hc0]
                have hfM := sep_slice_focus inPtr msg msg.length 4 hs.hash_len.toNat _ m1 rfl
                  (by omega) hmax (by fperm hm1)
                have hfB := sep_slice_focus p1 buf 48 0 hs.hash_len.toNat _ m1 h48
                  (by omega) (by decide) (by fperm hm1)
                rw [BitVec.add_zero, List.drop_zero] at hfB
                exact hEq _ _ _ _ ⟨(msg.drop 4).take hs.hash_len.toNat, buf.take hs.hash_len.toNat,
                  by rw [hhlNat]; exact List.length_take_of_le (by simp; omega),
                  by rw [hhlNat]; exact List.length_take_of_le (by omega),
                  by omega, Or.inl ⟨_, hfM⟩, Or.inl ⟨_, hfB⟩, hP⟩
              sym =>
                fsteps_nogrp; fcall! hEqC; fsteps_nogrp; fcall! hZ; fsteps_nogrp
                · tactic => exact hPop List.length_replicate (Or.inr (Or.inl rfl)) (by fperm)
                ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (mk_hs_tr_update hTrUpd (dataPtr := inPtr)
                    hmax (by dsimp only [SSL_HANDSHAKE.At]; rw [Std.ExtHashMap.sep_assoc]
                             assumption) _ _ _ ⟨rfl, rfl, rfl, fun rcT tr' mT hrcT hmT => ?_⟩)
                  rcases hrcT with rfl | rfl
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        exact hPop List.length_replicate
                          (Or.inr (Or.inr (Or.inl rfl))) (by fperm hmT)
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        let hsT := (hs.set_finished_verified 1#8).set_transcript tr'
                        have hAppC : ∀ (xs : Tup Val [i64, i64, i64]) P E,
                            (xs.1 = hsPtr ∧ xs.2.1 = outPtr ∧ xs.2.2.1 = outLenPtr ∧
                              ∀ rc (hs2 : SSL_HANDSHAKE) (out1 : List UInt8) (ol1 : BitVec 64) m2,
                                (rc = -80#32 ∨ (rc = 1#32 ∧ hs2.state = 14#32 ∧ hs2.wait = 1#32 ∧
                                  hs2.dead = hs.dead)) →
                                (Eq (hs2.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out1.At outPtr) ⋆
                                  cell64 outLenPtr ol1 ⋆ Eq ((List.replicate 48 0).At p1) ⋆
                                  cell64 p2 (BitVec.setWidth 64 hs.hash_len) ⋆ R) m2 →
                                P (rc, ()) m2) →
                            Γ "hs_sf_install_app" [i64, i64, i64] [i32] xs mT P E := by
                          rintro ⟨a, b, c, ⟨⟩⟩ P E ⟨ha, hb, hc0, hP⟩; dsimp only at ha hb hc0
                          rw [ha, hb, hc0]
                          exact hApp _ _ _ _ ⟨hsT, out0, ol0, _, by fperm hmT,
                            fun rc hs2 out1 ol1 m2 hrc hm2 => hP rc hs2 out1 ol1 m2 hrc
                              (by fperm hm2)⟩
                        sym =>
                          fcall! hAppC; fsteps_nogrp
                          tactic =>
                            rcases ‹_ = -80#32 ∨ _› with rfl | ⟨rfl, hst, hw, hd'⟩
                            · exact hPop List.length_replicate
                                (Or.inr (Or.inr (Or.inl rfl))) (by fperm)
                            · exact hPop List.length_replicate (Or.inr (Or.inr (Or.inr
                                ⟨rfl, hst, hw, hd', fun hal => by
                                  rw [hst, hd', hal]; exact hsStateToSpec_live_14⟩))) (by fperm)

/-- `hs_step_server_finished` wraps `hs_step_server_finished_inner`, zeroing `*out_len` and calling
`bssl_tls13_fail_closed` on any `< 0` return (`Func.wpRoInd`). -/
public theorem hs_step_server_finished_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInner : ∀ xs m P E,
      (fun (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q _ =>
        ∃ (hs : SSL_HANDSHAKE) (msg out0 : List UInt8) (ol0 : BitVec 64) (R : Mem 64 → Prop),
          msg.length = inLen.toNat ∧ inLen.toNat < 2 ^ 64 ∧
          (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out0.At outPtr) ⋆
            cell64 outLenPtr ol0 ⋆ R) m ∧
          ∀ rc (hs' : SSL_HANDSHAKE) (out1 : List UInt8) (ol1 : BitVec 64) m',
            (rc.toInt < 0 ∨ (rc = 1#32 ∧ hs'.state = 14#32 ∧ hs'.wait = 1#32 ∧
              hs'.dead = hs.dead)) →
            (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out1.At outPtr) ⋆
              cell64 outLenPtr ol1 ⋆ R) m' → Q (rc, ()) m') xs m P E →
      Γ "hs_step_server_finished_inner" [i64, i64, i64, i64, i64] [i32] xs m P E)
    (hFail : ∀ xs m P E, FailClosedSpec xs m P E →
      Γ "bssl_tls13_fail_closed" [i64, i32] [] xs m P E)
    (hsPtr inPtr outPtr outLenPtr : BitVec 64) (hs : SSL_HANDSHAKE) (msg out0 : List UInt8)
    (ol0 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (hmax : msg.length < 2 ^ 64)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out0.At outPtr) ⋆ cell64 outLenPtr ol0 ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ rc (hs' : SSL_HANDSHAKE) (out1 : List UInt8) (ol1 : BitVec 64) m',
      ((rc.toInt < 0 ∧ ol1 = 0#64 ∧ HsFailClosedPost hs' (-rc)) ∨
        (rc = 1#32 ∧ hs'.state = 14#32 ∧ hs'.wait = 1#32 ∧ hs'.dead = hs.dead)) →
      (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ Eq (out1.At outPtr) ⋆ cell64 outLenPtr ol1 ⋆ R) m' →
      Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ hs_step_server_finished_body
      (hsPtr, inPtr, BitVec.ofNat 64 msg.length, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, hs_step_server_finished_body]
  refine FC.Head.head_wpRoInd_call rfl (hInner _ _ _ _ ⟨hs, msg, out0, ol0, R,
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax],
    by dsimp only [Arg.val]; rw [bv64_ofNat_toNat hmax]; exact hmax, hm,
    fun rc hs1 out1 ol1 m1 hrc hm1 => ?_⟩)
  dsimp only [Arg.val] at hm1
  rcases hrc with hneg | ⟨rfl, hst, hw, hd⟩
  · have hslt : rc.slt 0#32 = true := by
      simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_true_eq]; exact hneg
    sym =>
      fsteps_nogrp; all_goals (try (tactic => exact absurd hslt ‹_›))
      ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hFail _ _ _ _ ⟨hs1,
          Eq (msg.At inPtr) ⋆ Eq (out1.At outPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R, by fperm,
          fun hs2 m2 hfc hm2 => ?_⟩)
        sym =>
          fsteps_nogrp
          tactic => exact hQ rc hs2 out1 0#64 m2 (Or.inl ⟨hneg, rfl, hfc⟩) (by fperm hm2)
  · sym => fsteps_nogrp; tactic => exact hQ 1#32 hs1 out1 ol1 m1 (Or.inr ⟨rfl, hst, hw, hd⟩) hm1

/-! ## 6. Concrete Non-Vacuous Witnesses & `#assert_std3` Audits -/

/-- Non-vacuous witness: `bssl_parse_tls13_sh_raw` rejects a 0-byte body with `-50`. -/
public theorem bssl_parse_tls13_sh_raw_reject_nonvacuous :
    let m0 := ((Int.toBytes 2 (0#16).toInt ++ Int.toBytes 2 (0#16).toInt) ++
      Int.toBytes 8 (0#64).toInt).At 0x9000#64
    Func.wpRoInd RoState.empty (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => False)
      bssl_parse_tls13_sh_raw_body (0x8000#64, 0#64, 0x9000#64, 0x9002#64, 0#64, 0x9004#64, ()) m0
      (fun r _ => r = (-50#32, ())) (fun _ _ _ _ => False) := by
  intro m0
  have hm1 : (cell (t := i16) 0x9000#64 0#16 ⋆ cell (t := i16) 0x9002#64 0#16)
      ((Int.toBytes 2 (0#16).toInt ++ Int.toBytes 2 (0#16).toInt).At 0x9000#64) :=
    (congrFun (Mem.At_append_sep (Int.toBytes 2 (0#16).toInt) (Int.toBytes 2 (0#16).toInt)
      0x9000#64 (by decide)) _).mp rfl
  have hm2 : (Eq ((Int.toBytes 2 (0#16).toInt ++ Int.toBytes 2 (0#16).toInt).At 0x9000#64) ⋆
      cell64 0x9004#64 0#64) m0 :=
    (congrFun (Mem.At_append_sep (Int.toBytes 2 (0#16).toInt ++ Int.toBytes 2 (0#16).toInt)
      (Int.toBytes 8 (0#64).toInt) 0x9000#64 (by decide)) m0).mp rfl
  exact bssl_parse_tls13_sh_raw_reject_wp RoState.empty _ _ (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) 0x8000#64 0x9000#64 0x9002#64 0#64 0x9004#64 [] 0#16 0#16 0#64 emp
    m0 (by decide) (by have h3 := chain_sep_eq hm1 hm2; rw [list_At_nil, eq_empty_eq_emp]; fperm h3)
    _ _ (Or.inl ⟨by decide, fun _ _ => rfl⟩)

/-- Non-vacuous witness: `hs_sh_handle_hrr_inner` rejects a second HRR (`state = 2`) with `-10`. -/
public theorem hs_sh_handle_hrr_second_hrr_nonvacuous :
    let hs := (SSL_HANDSHAKE.fromBytes (List.replicate 2752 0)).set_state 2#32
    Func.wpRoInd RoState.empty (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => False)
      hs_sh_handle_hrr_inner_body (0x4000#64, 0x1301#16, 29#16, 0#64, 0x8000#64, 0#64, ())
      (hs.At 0x4000#64) (fun r _ => r = (-10#32, ())) (fun _ _ _ _ => False) := by
  intro hs
  exact hs_sh_handle_hrr_inner_wp RoState.empty _ _ (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    0x4000#64 0x8000#64 hs 0x1301#16 29#16 0#64 [] emp (hs.At 0x4000#64) (by decide)
    (by rw [list_At_nil, eq_empty_eq_emp, sep_emp, sep_emp]) _ _
    (fun rc _ _ h2 _ _ => (h2 (Or.inl rfl)).1 ▸ rfl)

/-- Non-vacuous witness: `hs_step_server_hello_inner` rejects a 0-byte input with `-50`. -/
public theorem hs_step_server_hello_short_nonvacuous :
    let hs := SSL_HANDSHAKE.fromBytes (List.replicate 2752 0)
    let ro : RoState :=
      { addr := fun s => if s == "k_bssl_hrr_random" then some (0x4000#64 + 2752#64) else none
        mem := kHelloRetryRequest.At (0x4000#64 + 2752#64), codeAddr := fun _ => none }
    Func.wpRoInd ro (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => False)
      hs_step_server_hello_inner_body (0x4000#64, 0x8000#64, 0#64, ()) (hs.At 0x4000#64)
      (fun r _ => r = (-50#32, ())) (fun _ _ _ _ => False) := by
  intro hs ro
  have hdisj : ∀ (hs' : SSL_HANDSHAKE) m',
      (Eq (hs'.At 0x4000#64) ⋆ Eq (([] : List UInt8).At 0x8000#64) ⋆ emp) m' →
      m'.inter ro.mem = ∅ := by
    intro hs' m' hm'; rw [list_At_nil, eq_empty_eq_emp, sep_emp, sep_emp] at hm'; subst hm'
    have hA := Mem.At_append_sep hs'.toBytes kHelloRetryRequest 0x4000#64
      (by rw [SSL_HANDSHAKE.toBytes_length]; decide)
    rw [SSL_HANDSHAKE.toBytes_length] at hA
    obtain ⟨_, _, _, hd, rfl, rfl⟩ := sep_iff.mp ((congrFun hA _).mp rfl); exact hd
  exact hs_step_server_hello_inner_wp ro _ _ (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    0x4000#64 0x8000#64 (0x4000#64 + 2752#64) hs [] emp emp (hs.At 0x4000#64) (by decide) rfl
    (by rw [sep_emp]) hdisj (by rw [list_At_nil, eq_empty_eq_emp, sep_emp, sep_emp]) _ _
    (fun rc _ _ hlt _ _ => (hlt (by decide)).1 ▸ rfl)

/-- Non-vacuous witness: `hs_step_encrypted_ext_inner`, `hs_step_cert_verify_inner`, and
`hs_step_server_finished_inner` reject concrete malformed/unverified messages (`-50` / `-10`). -/
public theorem hs_step_post_sh_reject_nonvacuous :
    let hs := (SSL_HANDSHAKE.fromBytes (List.replicate 2752 0)).set_hash_len 32#8
    let msg : List UInt8 := [0, 0, 0, 0]
    let m0 := (hs.toBytes ++ msg).At 0x4000#64
    let m1 := ((hs.toBytes ++ msg) ++ Int.toBytes 8 (0#64).toInt).At 0x4000#64
    Func.wpRoInd RoState.empty (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => False)
      hs_step_encrypted_ext_inner_body (0x4000#64, 0x4000#64 + 2752#64, 4#64, ()) m0
      (fun r _ => r = (-50#32, ())) (fun _ _ _ _ => False) ∧
    Func.wpRoInd RoState.empty (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => False)
      hs_step_cert_verify_inner_body (0x4000#64, 0x4000#64 + 2752#64, 4#64, ()) m0
      (fun r _ => r = (-10#32, ())) (fun _ _ _ _ => False) ∧
    Func.wpRoInd RoState.empty (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => False)
      hs_step_server_finished_inner_body
      (0x4000#64, 0x4000#64 + 2752#64, 4#64, 0x9000#64, 0x4000#64 + 2756#64, ()) m1
      (fun r _ => r = (-50#32, ())) (fun _ _ _ _ => False) := by
  intro hs msg m0 m1
  have hsep0 : (Eq (hs.At 0x4000#64) ⋆ Eq (msg.At (0x4000#64 + 2752#64)) ⋆ emp) m0 := by
    have h := Mem.At_append_sep hs.toBytes msg 0x4000#64
      (by rw [SSL_HANDSHAKE.toBytes_length]; decide)
    rw [SSL_HANDSHAKE.toBytes_length] at h; rw [sep_emp]; exact (congrFun h m0).mp rfl
  have hsep1 : (Eq (hs.At 0x4000#64) ⋆ Eq (msg.At (0x4000#64 + 2752#64)) ⋆
      Eq (([] : List UInt8).At 0x9000#64) ⋆ cell64 (0x4000#64 + 2756#64) 0#64 ⋆ emp) m1 := by
    have hA := Mem.At_append_sep (hs.toBytes ++ msg) (Int.toBytes 8 (0#64).toInt) 0x4000#64
      (by simp [SSL_HANDSHAKE.toBytes_length, msg])
    rw [show (hs.toBytes ++ msg).length = 2756 by simp [SSL_HANDSHAKE.toBytes_length, msg]] at hA
    have hm1' : (Eq m0 ⋆ cell64 (0x4000#64 + 2756#64) 0#64) m1 := (congrFun hA m1).mp rfl
    have hm1'' := chain_sep_eq hsep0 hm1'; rw [list_At_nil, eq_empty_eq_emp]; fperm hm1''
  refine ⟨hs_step_encrypted_ext_inner_wp RoState.empty _ _ (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) 0x4000#64 (0x4000#64 + 2752#64) hs msg emp m0 (by decide)
      (by decide) (Or.inl (by decide)) hsep0 _ _
      (fun rc _ _ hlt _ _ => (hlt (Or.inl (by decide))).1 ▸ rfl),
    hs_step_cert_verify_inner_wp RoState.empty _ _ (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) 0x4000#64 (0x4000#64 + 2752#64) hs msg emp m0 (by decide)
      (by decide) hsep0 _ _ (fun rc _ _ hcv _ _ => (hcv (by decide)).1 ▸ rfl),
    hs_step_server_finished_inner_wp RoState.empty _ _ (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) 0x4000#64 (0x4000#64 + 2752#64) 0x9000#64 (0x4000#64 + 2756#64)
      hs msg [] 0#64 emp m1 (by decide) (by decide) (Or.inl rfl) hsep1 _ _
      (fun rc _ _ _ _ hbl _ _ => (hbl (by decide)).1 ▸ rfl)⟩

#assert_std3 bssl_parse_tls13_sh_raw_reject_wp
#assert_std3 bssl_parse_tls13_sh_raw_wp
#assert_std3 hs_sh_handle_hrr_inner_wp
#assert_std3 hs_sh_handle_hrr_wp
#assert_std3 hs_step_server_hello_inner_wp
#assert_std3 hs_step_server_hello_wp
#assert_std3 hs_step_encrypted_ext_inner_wp
#assert_std3 hs_step_encrypted_ext_wp
#assert_std3 hs_step_cert_inner_wp
#assert_std3 hs_step_cert_wp
#assert_std3 hs_step_cert_verify_inner_wp
#assert_std3 hs_step_cert_verify_wp
#assert_std3 hs_step_server_finished_inner_wp
#assert_std3 hs_step_server_finished_wp
#assert_std3 bssl_parse_tls13_sh_raw_reject_nonvacuous
#assert_std3 hs_sh_handle_hrr_second_hrr_nonvacuous
#assert_std3 hs_step_server_hello_short_nonvacuous
#assert_std3 hs_step_post_sh_reject_nonvacuous

end
end LeanQbe.T.Examples.BoringSsl.Proofs.ClientHandshakeSteps
