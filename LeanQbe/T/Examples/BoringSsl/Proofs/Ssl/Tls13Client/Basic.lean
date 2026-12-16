/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.X25519.Spec
public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProofs
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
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
# Shared Proof Infrastructure for `Proofs.Ssl.Tls13Client` (`Basic`)

FrameCalc V2.9 helpers (`0` `public section`, `set_option framecalc.check true`, `<= std3`)
shared across all `34` per-function WP proof leaves for `Src.Ssl.Tls13Client`:
1. `.data.rel.ro` vtable indirect-call dispatch bundles (`ProtocolMethodSetReadOk`,
   `ProtocolMethodSetWriteOk`, `X509VerifyPeerCertOk`) and vtable field loaders.
2. Generic `wpRoInd` combinators (`wpRoInd_call_m`, `wpRoInd_callInd_m`,
   `wpRoInd_wrapFailClosed`, `wpRoInd_group1`).
3. Pure `BitVec`, wire-integer (`hsReadU16`/`hsReadU24`), cipher, `C0Arr`, and
   `recBuffersAlias` lemmas.
4. Separation-logic, `.rodata` disjointness, `BytesReadable`/`FrameBytesReadable`, stack
   non-nullness (`stackalloc_ne_null_of_nullRo`), `SSL_HANDSHAKE` field focus/repack, and
   `HsWithTranscriptMem` <-> `SSL_TRANSCRIPT` bridges.
5. Pure X25519 / NIST P-256 ECDH spec bridges, SH/HRR extension-framing lemmas, and stack
   framing lemmas for composed inner specs.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. `.data.rel.ro` Indirect-Call Dispatch Bundles -/

/-- `.data.rel.ro` `SSL_PROTOCOL_METHOD.set_read_state` dispatch contract in `Ψ`. -/
@[expose] public def ProtocolMethodSetReadOk (ro : RoState) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (methPtr : BitVec 64) (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
    methPtr ≠ 0#64 → (Eq (meth.At methPtr) ⋆ R_ro) ro.mem →
    ∀ a m Q X, bsslTls13SetReadStateSpec ro a m Q X →
      Ψ meth.set_read_state [i64, i64, i64] [i32] a m Q X

/-- `.data.rel.ro` `SSL_PROTOCOL_METHOD.set_write_state` dispatch contract in `Ψ`. -/
@[expose] public def ProtocolMethodSetWriteOk (ro : RoState) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (methPtr : BitVec 64) (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
    methPtr ≠ 0#64 → (Eq (meth.At methPtr) ⋆ R_ro) ro.mem →
    ∀ a m Q X, bsslTls13SetWriteStateSpec ro a m Q X →
      Ψ meth.set_write_state [i64, i64, i64] [i32] a m Q X

/-- `.data.rel.ro` `SSL_X509_METHOD.verify_peer_cert` dispatch contract in `Ψ`. -/
@[expose] public def X509VerifyPeerCertOk (ro : RoState) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (x509Ptr : BitVec 64) (xm : SSL_X509_METHOD) (R_ro : Mem 64 → Prop),
    x509Ptr ≠ 0#64 → (Eq (xm.At x509Ptr) ⋆ R_ro) ro.mem →
    ∀ a m Q X, bsslX509VerifyPeerCertSpec ro a m Q X →
      Ψ xm.verify_peer_cert [i64, i64, i64] [i32] a m Q X

public theorem load_protocolMethod_set_read {ro : RoState} {methPtr : BitVec 64}
    {meth : SSL_PROTOCOL_METHOD} {R_ro : Mem 64 → Prop} {m : Mem 64}
    (hdisj : m.inter ro.mem = ∅) (hro : (Eq (meth.At methPtr) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) i64 (methPtr + 16#64) = some meth.set_read_state :=
  roMethodField_load ro methPtr meth.set_read_state meth.toBytes 40 16 R_ro m hdisj
    (SSL_PROTOCOL_METHOD.toBytes_length meth) (by decide) (by decide)
    (SSL_PROTOCOL_METHOD.slice_set_read_state meth) hro

public theorem load_protocolMethod_set_write {ro : RoState} {methPtr : BitVec 64}
    {meth : SSL_PROTOCOL_METHOD} {R_ro : Mem 64 → Prop} {m : Mem 64}
    (hdisj : m.inter ro.mem = ∅) (hro : (Eq (meth.At methPtr) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) i64 (methPtr + 24#64) = some meth.set_write_state :=
  roMethodField_load ro methPtr meth.set_write_state meth.toBytes 40 24 R_ro m hdisj
    (SSL_PROTOCOL_METHOD.toBytes_length meth) (by decide) (by decide)
    (SSL_PROTOCOL_METHOD.slice_set_write_state meth) hro

public theorem load_x509Method_verify_peer_cert {ro : RoState} {x509Ptr : BitVec 64}
    {xm : SSL_X509_METHOD} {R_ro : Mem 64 → Prop} {m : Mem 64}
    (hdisj : m.inter ro.mem = ∅) (hro : (Eq (xm.At x509Ptr) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) i64 (x509Ptr + 32#64) = some xm.verify_peer_cert :=
  roMethodField_load ro x509Ptr xm.verify_peer_cert xm.toBytes 40 32 R_ro m hdisj
    (SSL_X509_METHOD.toBytes_length xm) (by decide) (by decide)
    (SSL_X509_METHOD.slice_verify_peer_cert xm) hro

/-! ## 2. Generic `wpRoInd` Combinators -/

public theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_callInd_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : Ψ fn.val as bs (vals args) m Q' X)
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.callInd fn args k) m :=
  ⟨Q', X, hpre, hcont, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_group1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (he : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') → wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hb : ∀ (J : Cont ts) xs m', Inv xs m' →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  refine he J fun xs m' hi => ?_
  cases hbd : bodies (J, ()) with
  | cons b bs =>
    have hc1 : ∀ xs m', wpRoInd ro Γ Ψ Q X (b xs) m' → J xs m' := by rw [hbd] at hc; exact hc.1
    have h1 := hb J xs m' hi; rw [hbd] at h1; exact hc1 xs m' h1

public theorem wpRoInd_loop_inv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop) (meas : Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      (∀ ys m'', meas ys m'' < meas xs m' → Inv ys m'' → J ys m'') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; intro ⟨J, ⟨⟩⟩ hc
  refine hentry J (fun xs m' hI => ?_)
  generalize hn : meas xs m' = n
  induction n using Nat.strongRecOn generalizing xs m' with
  | ind n ih =>
    cases hb : bodies (J, ()) with
    | cons b bs =>
      have hc1 : ∀ xs m', wpRoInd ro Γ Ψ Q X (b xs) m' → J xs m' := by
        rw [hb] at hc; exact hc.1
      have hbd := hbody J xs m' hI (fun ys m'' hlt hIy =>
        ih (meas ys m'') (hn ▸ hlt) ys m'' hIy rfl)
      rw [hb] at hbd; exact hc1 xs m' hbd

public theorem wpRoInd_fail_closed_branch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {hsPtr : BitVec 64} {rc : BitVec 32} {m : Mem 64}
    (hFail : Γ.Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro))
    (h : if rc.toInt < 0 then
          bsslTls13FailClosedSpec ro (hsPtr, -rc, ()) m (fun () m2 => Q (rc, ()) m2) X
        else Q (rc, ()) m) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[]]) (fun _ => .cons (fun (_ : Tup Val []) => .ret (Arg.var rc, ())) .nil)
        (fun Js =>
          .let_ { sig := [i32, i32], code := .cmp .slt i32 .bool rfl,
                  args := (Arg.var rc, Arg.imm 0#32, ()) } (fun c =>
            .jnz (Arg.var c.1)
              (.let_ { sig := [i32], code := .neg i32, args := (Arg.var rc, ()) } (fun neg =>
                .call (as := [i64, i32]) (bs := []) "bssl_tls13_fail_closed"
                  (Arg.var hsPtr, Arg.var neg.1, ()) (fun _ => .jump Js.1 ())))
              (.jump Js.1 ())))) m := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i32]
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hneg : rc.toInt < 0 := by
      simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_true_eq] at hlt; exact hlt
    rw [ite_eq_left hneg] at h
    exact ⟨fun () m2 => Q (rc, ()) m2, X, hFail _ _ _ _ h, fun () m2 hq => hJ () m2 hq,
      fun _ _ _ _ hx => hx⟩
  · have hpos : ¬ rc.toInt < 0 := by
      simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_false_iff_not] at hge; exact hge
    rw [ite_eq_right hpos] at h
    exact hJ () m h

public theorem wpRoInd_if_zero_ret80 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {rc : BitVec 32} {cont : Expr Val Cont [i32]} {m : Mem 64}
    (h0 : rc = 0#32 → Q (-80#32, ()) m) (h1 : rc ≠ 0#32 → wpRoInd ro Γ Ψ Q X cont m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl,
               args := (Arg.var rc, Arg.imm 0#32, ()) } (fun c => .jnz (Arg.var c.1)
        (.let_ { sig := [i32], code := .neg i32, args := (Arg.imm 80#32, ()) }
          (fun n => .ret (Arg.var n.1, ()))) cont)) m := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i32]
  refine ⟨fun h => h0 (by simpa using h), fun h => h1 (by simpa using h)⟩

/-! ## 3. Pure `BitVec`, Wire-Reader, Cipher, & `C0Arr` Lemmas -/

public theorem bv16_zext32_eq_iff (a b : BitVec 16) :
    BitVec.setWidth 32 a = BitVec.setWidth 32 b ↔ a = b :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by
    have := congrArg BitVec.toNat h
    rwa [bv_zext_toNat (by decide), bv_zext_toNat (by decide)] at this), fun h => h ▸ rfl⟩

public theorem bv16_zext64_toNat (a : BitVec 16) : (BitVec.setWidth 64 a).toNat = a.toNat :=
  bv_zext_toNat (by decide) a

public theorem bv8_zext64_toNat (a : BitVec 8) : (BitVec.setWidth 64 a).toNat = a.toNat :=
  bv_zext_toNat (by decide) a

public theorem bv32_zext64_toNat (a : BitVec 32) : (BitVec.setWidth 64 a).toNat = a.toNat :=
  bv_zext_toNat (by decide) a

public theorem bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem bv16_zext64_eq_ofNat (v : BitVec 16) :
    BitVec.setWidth 64 v = BitVec.ofNat 64 v.toNat := BitVec.eq_of_toNat_eq (by
  have hlt := v.isLt; rw [bv_zext_toNat (by decide), bv64_ofNat_toNat (by omega)])

public theorem bv8_zext64_eq_ofNat (v : BitVec 8) :
    BitVec.setWidth 64 v = BitVec.ofNat 64 v.toNat := BitVec.eq_of_toNat_eq (by
  have hlt := v.isLt; rw [bv_zext_toNat (by decide), bv64_ofNat_toNat (by omega)])

public theorem bv64_add_ofNat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

public theorem bv64_ofNat_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem nat_mul2_or_bit (a : Nat) (b : Nat) (hb : b < 2) :
    (a * 2) ||| b = a * 2 + b := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero =>
    rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have hm : a * 2 % 2 = 0 := by omega
    have hm2 : (a * 2 + b) % 2 = b % 2 := by omega
    rw [hm, hm2]; simp
  | succ j =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have hd1 : a * 2 / 2 = a := by omega
    have hd2 : b / 2 = 0 := by omega
    have hd3 : (a * 2 + b) / 2 = a := by omega
    rw [hd1, hd2, hd3, Nat.zero_testBit, Bool.or_false]

private theorem nat_mul_pow2_or_eq_add : ∀ k a b : Nat, b < 2 ^ k →
    (a * 2 ^ k) ||| b = a * 2 ^ k + b
  | 0, a, b, hb => by
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | k + 1, a, b, hb => by
    have hdiv : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
    have ih := nat_mul_pow2_or_eq_add k a (b / 2) hdiv
    have hstep := nat_mul2_or_bit (a * 2 ^ k + b / 2) (b % 2) (Nat.mod_lt b (by decide))
    have hlhs : (a * 2 ^ (k + 1)) ||| b = ((a * 2 ^ k) ||| (b / 2)) * 2 ||| (b % 2) := by
      apply Nat.eq_of_testBit_eq; intro idx
      cases idx with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero,
          Nat.testBit_zero, Nat.testBit_zero]
        have h1 : a * 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
        have h2 : ((a * 2 ^ k ||| b / 2) * 2) % 2 = 0 := by omega
        rw [h1, h2]; simp
      | succ j =>
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ,
          Nat.testBit_succ, Nat.testBit_succ]
        have h1 : a * 2 ^ (k + 1) / 2 = a * 2 ^ k := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
        have h2 : ((a * 2 ^ k ||| b / 2) * 2) / 2 = a * 2 ^ k ||| b / 2 := by omega
        have h3 : b % 2 / 2 = 0 := by omega
        rw [h1, h2, h3, Nat.zero_testBit, Bool.or_false, Nat.testBit_or]
    rw [hlhs, ih, hstep, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul]
    have hbm : b / 2 * 2 + b % 2 = b := by omega
    omega

private theorem bv_u16_or_toNat (a b : BitVec 8) :
    ((BitVec.setWidth 16 a <<< 8) ||| BitVec.setWidth 16 b).toNat = a.toNat * 256 + b.toNat := by
  have ha : (BitVec.setWidth 16 a <<< 8).toNat = a.toNat * 256 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv_zext_toNat (by decide)]
    have hlt := a.isLt; rw [Nat.mod_eq_of_lt (by omega)]
  have hb : (BitVec.setWidth 16 b).toNat = b.toNat := bv_zext_toNat (by decide) b
  rw [BitVec.toNat_or, ha, hb]
  exact nat_mul_pow2_or_eq_add 8 a.toNat b.toNat b.isLt

public theorem hsReadU16Bv_toNat (b0 b1 : UInt8) :
    (hsReadU16Bv b0 b1).toNat = b0.toNat * 256 + b1.toNat := by
  unfold hsReadU16Bv
  simpa [UInt8.toNat_toBitVec] using bv_u16_or_toNat b0.toBitVec b1.toBitVec

public theorem hsReadU16At_toNat (bs : List UInt8) (off : Nat) :
    (hsReadU16At bs off).toNat = hsReadU16Nat bs off :=
  hsReadU16Bv_toNat (bs.getD off 0) (bs.getD (off + 1) 0)

private theorem bv_u24_or_toNat (a b c : BitVec 8) :
    (((BitVec.setWidth 32 a <<< 16) ||| (BitVec.setWidth 32 b <<< 8)) |||
      BitVec.setWidth 32 c).toNat = a.toNat * 65536 + b.toNat * 256 + c.toNat := by
  have ha : (BitVec.setWidth 32 a <<< 16).toNat = a.toNat * 65536 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv_zext_toNat (by decide)]
    have hlt := a.isLt; rw [Nat.mod_eq_of_lt (by omega)]
  have hb : (BitVec.setWidth 32 b <<< 8).toNat = b.toNat * 256 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv_zext_toNat (by decide)]
    have hlt := b.isLt; rw [Nat.mod_eq_of_lt (by omega)]
  have hc : (BitVec.setWidth 32 c).toNat = c.toNat := bv_zext_toNat (by decide) c
  rw [BitVec.toNat_or, BitVec.toNat_or, ha, hb, hc]
  have hab : a.toNat * 65536 ||| b.toNat * 256 = (a.toNat * 256 + b.toNat) * 256 := by
    have h1 := nat_mul_pow2_or_eq_add 16 a.toNat (b.toNat * 256) (by have := b.isLt; omega)
    rw [show (2 ^ 16 : Nat) = 65536 from rfl] at h1; rw [h1]; omega
  rw [hab]
  have h2 := nat_mul_pow2_or_eq_add 8 (a.toNat * 256 + b.toNat) c.toNat c.isLt
  rw [show (2 ^ 8 : Nat) = 256 from rfl] at h2; rw [h2]; omega

public theorem hsReadU24Bv_toNat (b0 b1 b2 : UInt8) :
    (hsReadU24Bv b0 b1 b2).toNat = b0.toNat * 65536 + b1.toNat * 256 + b2.toNat := by
  unfold hsReadU24Bv
  simpa [UInt8.toNat_toBitVec] using bv_u24_or_toNat b0.toBitVec b1.toBitVec b2.toBitVec

public theorem hsReadU24At_toNat (bs : List UInt8) (off : Nat) :
    (hsReadU24At bs off).toNat = hsReadU24Nat bs off :=
  hsReadU24Bv_toNat (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0)

public theorem cipherIdToCipher?_eq_some_iff (cid : BitVec 16) :
    (∃ c, cipherIdToCipher? cid = some c) ↔
      cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
  unfold cipherIdToCipher? cipherFromId?
  constructor
  · rintro ⟨c, hc⟩
    by_cases h1 : UInt16.ofBitVec cid == tlsCipherAes128GcmSha256
    · left; have := congrArg UInt16.toBitVec (beq_iff_eq.mp h1)
      simpa [tlsCipherAes128GcmSha256] using this
    · by_cases h2 : UInt16.ofBitVec cid == tlsCipherAes256GcmSha384
      · right; left; have := congrArg UInt16.toBitVec (beq_iff_eq.mp h2)
        simpa [tlsCipherAes256GcmSha384] using this
      · by_cases h3 : UInt16.ofBitVec cid == tlsCipherChaCha20Poly1305Sha256
        · right; right; have := congrArg UInt16.toBitVec (beq_iff_eq.mp h3)
          simpa [tlsCipherChaCha20Poly1305Sha256] using this
        · simp [h1, h2, h3] at hc
  · rintro (rfl | rfl | rfl)
    · exact ⟨.aes128GcmSha256, by decide⟩
    · exact ⟨.aes256GcmSha384, by decide⟩
    · exact ⟨.chacha20Poly1305Sha256, by decide⟩

public theorem cipherIdToCipher?_eq_none_iff (cid : BitVec 16) :
    cipherIdToCipher? cid = none ↔
      cid ≠ 0x1301#16 ∧ cid ≠ 0x1302#16 ∧ cid ≠ 0x1303#16 := by
  constructor
  · intro h; refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · subst h1; exact absurd h (by decide)
    · subst h2; exact absurd h (by decide)
    · subst h3; exact absurd h (by decide)
  · rintro ⟨h1, h2, h3⟩
    cases hc : cipherIdToCipher? cid with
    | none => rfl
    | some c =>
      rcases (cipherIdToCipher?_eq_some_iff cid).mp ⟨c, hc⟩ with rfl | rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact absurd rfl h3

public theorem cipherIdToCipher?_hlen_eq {cid : BitVec 16} {c : Tls13Cipher}
    (hc : cipherIdToCipher? cid = some c) :
    c.hash.digestLen = if cid = 0x1302#16 then 48 else 32 := by
  rcases (cipherIdToCipher?_eq_some_iff cid).mp ⟨c, hc⟩ with rfl | rfl | rfl <;>
    (have : c = _ := Option.some.inj hc.symm; subst this; decide)

public theorem cipherIdToCipher?_keyLen_eq {cid : BitVec 16} {c : Tls13Cipher}
    (hc : cipherIdToCipher? cid = some c) :
    c.keyLen = if cid = 0x1301#16 then 16 else 32 := by
  rcases (cipherIdToCipher?_eq_some_iff cid).mp ⟨c, hc⟩ with rfl | rfl | rfl <;>
    (have : c = _ := Option.some.inj hc.symm; subst this; decide)

public theorem cipherIdToCipher?_hash_len_bv {cid : BitVec 16} {c : Tls13Cipher}
    (hc : cipherIdToCipher? cid = some c) :
    BitVec.ofNat 8 c.hash.digestLen = if cid = 0x1302#16 then 48#8 else 32#8 := by
  rw [cipherIdToCipher?_hlen_eq hc]; split <;> rfl

public theorem cipherIdToCipher?_key_len_bv {cid : BitVec 16} {c : Tls13Cipher}
    (hc : cipherIdToCipher? cid = some c) :
    BitVec.ofNat 8 c.keyLen = if cid = 0x1301#16 then 16#8 else 32#8 := by
  rw [cipherIdToCipher?_keyLen_eq hc]; split <;> rfl

public theorem c0Scalar_to_from_8 (bs : List UInt8) (h : bs.length = 1) :
    c0ScalarToBytes 1 8 (c0ScalarFromBytes 8 bs) = bs := by
  simpa [c0ScalarToBytes, c0ScalarFromBytes] using toBytes_ofInt_ofBytes_eq 1 bs h

public theorem c0ArrToByteList_ofBytes {n : Nat} (bs : List UInt8) (h : bs.length = n) :
    c0ArrToByteList (c0ArrFromBytes (c0ScalarFromBytes 8) 1 n bs) = bs := by
  simpa [c0ArrToByteList] using
    c0ArrToBytes_fromBytes 1 n (c0ScalarToBytes 1 8) (c0ScalarFromBytes 8)
      (fun v => Int.toBytes_length 1 v.toInt) c0Scalar_to_from_8 bs (by omega)

public theorem c0ArrToByteList_setPrefix {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8)
    (h : bs.length ≤ n) :
    c0ArrToByteList (c0ArrSetPrefix xs bs) = bs ++ (c0ArrToByteList xs).drop bs.length := by
  apply c0ArrToByteList_ofBytes
  rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega

public theorem c0ArrToByteList_setPrefix_take {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8)
    (h : bs.length ≤ n) :
    (c0ArrToByteList (c0ArrSetPrefix xs bs)).take bs.length = bs := by
  rw [c0ArrToByteList_setPrefix xs bs h, List.take_left' rfl]

public theorem recBuffersAlias_hs_disj {hsPtr : BitVec 64} (hv : HsPtrValid hsPtr)
    {offA nA offB nB : Nat} (hdisj : offA + nA ≤ offB ∨ offB + nB ≤ offA)
    (hA : offA + nA ≤ 2752) (hB : offB + nB ≤ 2752) :
    recBuffersAlias (hsPtr + BitVec.ofNat 64 offA) (BitVec.ofNat 64 nA)
      (hsPtr + BitVec.ofNat 64 offB) (BitVec.ofNat 64 nB) = false := by
  rcases hv with ⟨_, hlt⟩
  unfold recBuffersAlias
  by_cases hz : (BitVec.ofNat 64 nA == 0#64 || BitVec.ofNat 64 nB == 0#64) = true
  · simp [hz]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have haTo : (hsPtr + BitVec.ofNat 64 offA).toNat = hsPtr.toNat + offA := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offA < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    have hbTo : (hsPtr + BitVec.ofNat 64 offB).toNat = hsPtr.toNat + offB := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offB < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    have hnATo : (BitVec.ofNat 64 nA).toNat = nA := bv64_ofNat_toNat (by omega)
    have hnBTo : (BitVec.ofNat 64 nB).toNat = nB := bv64_ofNat_toNat (by omega)
    have hposA : 0 < nA := Classical.byContradiction fun h0 => by
      have : nA = 0 := by omega
      subst this; simp at hz
    have hposB : 0 < nB := Classical.byContradiction fun h0 => by
      have : nB = 0 := by omega
      subst this; simp at hz
    have hne : (hsPtr + BitVec.ofNat 64 offA == hsPtr + BitVec.ofNat 64 offB) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; rw [haTo, hbTo] at this; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rcases hdisj with hle | hle
    · have hult : (hsPtr + BitVec.ofNat 64 offA).ult (hsPtr + BitVec.ofNat 64 offB) = true := by
        simp [BitVec.ult, haTo, hbTo]; omega
      rw [ite_eq_left hult]
      simp only [BitVec.ult, decide_eq_false_iff_not]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [haTo, hbTo]; omega)),
        hbTo, haTo, hnATo]; omega
    · have hult : (hsPtr + BitVec.ofNat 64 offA).ult (hsPtr + BitVec.ofNat 64 offB) = false := by
        simp [BitVec.ult, haTo, hbTo]; omega
      rw [ite_eq_right (by simp [hult])]
      simp only [BitVec.ult, decide_eq_false_iff_not]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [haTo, hbTo]; omega)),
        haTo, hbTo, hnBTo]; omega

public theorem hsPtr_add_ne_zero {hsPtr : BitVec 64} (hv : HsPtrValid hsPtr)
    {off : Nat} (hoff : off < 2752) : hsPtr + BitVec.ofNat 64 off ≠ 0#64 := by
  rcases hv with ⟨hne, hlt⟩
  intro h0
  have hpos : 0 < hsPtr.toNat := by
    have : hsPtr.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz); omega
  have ht := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  simp at ht; omega

/-! ## 4. Separation Logic, `.rodata` Disjointness, & `BytesReadable` Helpers -/

public theorem mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  constructor
  · intro h k hka hkb
    exact ExtHashMap.eq_empty_iff_forall_not_mem.mp h k
      (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hka, hkb⟩)
  · intro h
    exact ExtHashMap.eq_empty_iff_forall_not_mem.mpr fun k hk => by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
      exact h k hk.1 hk.2

public theorem bytes_inter_ro_same_len {p : BitVec 64} {bs1 bs2 : List UInt8} {roMem : Mem 64}
    (h1 : (bs1.At p).inter roMem = ∅) (hl : bs1.length = bs2.length) :
    (bs2.At p).inter roMem = ∅ :=
  mem_inter_empty_iff.mpr fun k hk => by
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 p k).mp hk
    exact mem_inter_empty_iff.mp h1 _ ((mem_At_iff bs1 p _).mpr ⟨i, by omega, rfl⟩)

public theorem sep_eq_rem_intro {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ m_rem, (A ⋆ Eq m_rem) m ∧ B m_rem := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact ⟨m2, sep_iff.mpr ⟨m1, m2, hu, hd, h1, rfl⟩, h2⟩

public theorem sep_eq_rem_elim {A B : Mem 64 → Prop} {m_rem m' : Mem 64}
    (h : (A ⋆ Eq m_rem) m') (hB : B m_rem) : (A ⋆ B) m' :=
  sep_mono_r (fun _ heq => heq ▸ hB) h

public theorem region_to_eq_At {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, hR⟩
  exact ⟨bs, hl, sep_iff.mpr ⟨bs.At p, m2, hu, hd, rfl, hR⟩⟩

public theorem bytes_At_to_region {a : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At a) ⋆ R) m) :
    (region a n ⋆ R) m :=
  sep_mono (fun _ heq => ⟨bs, hl, heq.symm⟩) hm

public theorem cell64_to_region_8 {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ h => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, h.symm⟩) hm

public theorem pop_stack_1 {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop} {m_out : Mem 64}
    (hm : (region p sz ⋆ P) m_out) : ∃ mf, (Eq mf ⋆ region p sz) m_out ∧ P mf := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact ⟨m2, sep_iff.mpr ⟨m2, m1, union_comm_of_disjoint m1 m2 hd ▸ hu,
    disjoint_symm hd, rfl, h1⟩, h2⟩

public theorem stackalloc_ne_null_of_nullRo {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem) (hpos : 0 < bs.length)
    (hro : (bs.At p).inter ro.mem = ∅) : p ≠ 0#64 := by
  intro hp; subst hp
  exact mem_inter_empty_iff.mp hro 0#64 ((mem_At_iff bs 0#64 0#64).mpr ⟨0, hpos, by simp⟩) hNullRo

public theorem sep_inter_ro_empty {m1 m2 m roMem : Mem 64}
    (h1 : m1.inter roMem = ∅) (h2 : m2.inter roMem = ∅) (hm : (Eq m1 ⋆ Eq m2) m) :
    m.inter roMem = ∅ := by
  obtain ⟨_, _, hu, _, rfl, rfl⟩ := sep_iff.mp hm
  exact mem_inter_empty_iff.mpr fun k hk => by
    rw [← hu] at hk
    rcases ExtHashMap.mem_union_iff.mp hk with hk1 | hk2
    · exact mem_inter_empty_iff.mp h1 k hk1
    · exact mem_inter_empty_iff.mp h2 k hk2

public theorem sep_inter_ro_split {m1 m2 m roMem : Mem 64}
    (hdisj : m.inter roMem = ∅) (hm : (Eq m1 ⋆ Eq m2) m) :
    m1.inter roMem = ∅ ∧ m2.inter roMem = ∅ := by
  obtain ⟨_, _, hu, _, rfl, rfl⟩ := sep_iff.mp hm
  exact ⟨mem_inter_empty_iff.mpr fun k hk =>
      mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hk)),
    mem_inter_empty_iff.mpr fun k hk =>
      mem_inter_empty_iff.mp hdisj k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))⟩

public theorem hs_replace_disj_ro {hs hs' : SSL_HANDSHAKE} {hsPtr : BitVec 64}
    {m m' m_rem roMem : Mem 64} (hdisj : m.inter roMem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq m_rem) m) (hm' : (Eq (hs'.At hsPtr) ⋆ Eq m_rem) m') :
    m'.inter roMem = ∅ := by
  obtain ⟨hhs1, hrem⟩ := sep_inter_ro_split hdisj hm
  have hhs2 : (hs'.At hsPtr).inter roMem = ∅ :=
    bytes_inter_ro_same_len hhs1
      (by rw [SSL_HANDSHAKE.toBytes_length, SSL_HANDSHAKE.toBytes_length])
  exact sep_inter_ro_empty hhs2 hrem hm'

public theorem hs_replace_sslX509NullReserved {ro : RoState} {hs hs' : SSL_HANDSHAKE}
    {hsPtr : BitVec 64} {m m' m_rem : Mem 64} (hnull : sslX509NullReserved ro m)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq m_rem) m) (hm' : (Eq (hs'.At hsPtr) ⋆ Eq m_rem) m') :
    sslX509NullReserved ro m' := by
  rcases hnull with hm0 | hro0
  · obtain ⟨_, _, hu, _, rfl, rfl⟩ := sep_iff.mp hm
    obtain ⟨_, _, hu', _, rfl, rfl⟩ := sep_iff.mp hm'
    rw [← hu] at hm0
    refine Or.inl (hu' ▸ ExtHashMap.mem_union_iff.mpr ?_)
    rcases ExtHashMap.mem_union_iff.mp hm0 with h1 | h2
    · obtain ⟨i, hi, heq⟩ := (mem_At_iff hs.toBytes hsPtr 0#64).mp h1
      rw [SSL_HANDSHAKE.toBytes_length] at hi
      exact Or.inl ((mem_At_iff hs'.toBytes hsPtr 0#64).mpr
        ⟨i, by rw [SSL_HANDSHAKE.toBytes_length]; exact hi, heq⟩)
    · exact Or.inr h2
  · exact Or.inr hro0

public theorem bytesReadable_of_mem {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {R : Mem 64 → Prop} (hm : (Eq (bs.At p) ⋆ R) m) :
    BytesReadable ro m p bs := Or.inl ⟨R, hm⟩

public theorem bytesReadable_of_ro {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {R_ro : Mem 64 → Prop} (hd : m.inter ro.mem = ∅)
    (hro : (Eq (bs.At p) ⋆ R_ro) ro.mem) : BytesReadable ro m p bs := Or.inr ⟨hd, R_ro, hro⟩

public theorem bytesReadable_slice {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off n : Nat} (hfit : off + n ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hbr : BytesReadable ro m p bs) :
    BytesReadable ro m (p + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  rcases hbr with ⟨R, hm⟩ | ⟨hd, R_ro, hro⟩
  · exact Or.inl ⟨_, sep_slice_focus p bs bs.length off n R m rfl hfit hmax hm⟩
  · exact Or.inr ⟨hd, _, sep_slice_focus p bs bs.length off n R_ro ro.mem rfl hfit hmax hro⟩

public theorem frameBytesReadable_slice {ro : RoState} {m : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} {off n : Nat}
    (hfit : off + n ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hfb : FrameBytesReadable ro m R p bs) :
    FrameBytesReadable ro m R (p + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  rcases hfb with hram | ⟨hd, R_ro, hro⟩
  · refine Or.inl fun mr hmr => ?_
    obtain ⟨R', h'⟩ := hram mr hmr
    exact ⟨_, sep_slice_focus p bs bs.length off n R' mr rfl hfit hmax h'⟩
  · exact Or.inr ⟨hd, _, sep_slice_focus p bs bs.length off n R_ro ro.mem rfl hfit hmax hro⟩

public theorem frameBytesReadable_to_bytesReadable {ro : RoState} {m : Mem 64}
    {P R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    (hm : (P ⋆ R) m) (hfb : FrameBytesReadable ro m R p bs) :
    BytesReadable ro m p bs := by
  rcases hfb with hram | ⟨hd, R_ro, hro⟩
  · obtain ⟨m1, m2, hu, hd, _, hR⟩ := sep_iff.mp hm
    obtain ⟨R', h'⟩ := hram m2 hR
    have hsep : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h'⟩
    exact Or.inl ⟨Eq m1 ⋆ R', by fperm hsep⟩
  · exact Or.inr ⟨hd, R_ro, hro⟩

public theorem frameBytesReadable_extend_sep {ro : RoState} {m : Mem 64} {A R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (hfb : FrameBytesReadable ro m R p bs) :
    FrameBytesReadable ro m (A ⋆ R) p bs := by
  rcases hfb with hram | hro
  · refine Or.inl fun mr hmr => ?_
    obtain ⟨m1, m2, hu, hd, _, hR⟩ := sep_iff.mp hmr
    obtain ⟨R', h'⟩ := hram m2 hR
    have hsep : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h'⟩
    exact ⟨Eq m1 ⋆ R', by fperm hsep⟩
  · exact Or.inr hro

public theorem frameBytesReadable_submap {ro : RoState} {m m' m_rem : Mem 64}
    {R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    (hmR : R m_rem) (hd' : m'.inter ro.mem = ∅)
    (hfb : FrameBytesReadable ro m R p bs) :
    FrameBytesReadable ro m' (Eq m_rem) p bs := by
  rcases hfb with hram | ⟨_, R_ro, hro⟩
  · exact Or.inl fun _ heq => heq ▸ hram m_rem hmR
  · exact Or.inr ⟨hd', R_ro, hro⟩

public theorem trFrameBytesReadable_to_frame {ro : RoState} {m : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (h : TrFrameBytesReadable ro m R p bs) :
    FrameBytesReadable ro m R p bs := Or.inl h

public theorem trFrameBytesReadable_extend_sep {ro : RoState} {m m' : Mem 64}
    {A R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    (hfb : TrFrameBytesReadable ro m R p bs) :
    TrFrameBytesReadable ro m' (A ⋆ R) p bs := by
  intro mr hmr
  obtain ⟨m1, m2, hu, hd, _, hR⟩ := sep_iff.mp hmr
  obtain ⟨R', h'⟩ := hfb m2 hR
  have hsep : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h'⟩
  exact ⟨Eq m1 ⋆ R', by fperm hsep⟩

public theorem trFrameBytesReadable_slice {ro : RoState} {m m' : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} {off n : Nat} (hfit : off + n ≤ bs.length)
    (hmax : bs.length < 2 ^ 64) (hfb : TrFrameBytesReadable ro m R p bs) :
    TrFrameBytesReadable ro m' R (p + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  intro mr hmr
  obtain ⟨R', h'⟩ := hfb mr hmr
  exact ⟨_, sep_slice_focus p bs bs.length off n R' mr rfl hfit hmax h'⟩

public theorem trFrameBytesReadable_submap {ro : RoState} {m m' m_rem : Mem 64}
    {R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    (hmR : R m_rem) (hfb : TrFrameBytesReadable ro m R p bs) :
    TrFrameBytesReadable ro m' (Eq m_rem) p bs :=
  fun _ heq => heq ▸ hfb m_rem hmR

public theorem trFrameBytesReadable_to_mem {ro : RoState} {m : Mem 64} {A R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (hm : (A ⋆ R) m)
    (hfb : TrFrameBytesReadable ro m R p bs) :
    MemBytesReadable m p bs := by
  obtain ⟨m1, m2, hu, hd, _, hR⟩ := sep_iff.mp hm
  obtain ⟨R', h'⟩ := hfb m2 hR
  have hsep : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h'⟩
  exact ⟨Eq m1 ⋆ R', by fperm hsep⟩

public theorem memBytesReadable_slice {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    {off n : Nat} (hfit : off + n ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hbr : MemBytesReadable m p bs) :
    MemBytesReadable m (p + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  obtain ⟨R, hm⟩ := hbr
  exact ⟨_, sep_slice_focus p bs bs.length off n R m rfl hfit hmax hm⟩

public theorem frameBytesReadable_to_x509 {ro : RoState} {m : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (h : FrameBytesReadable ro m R p bs) :
    X509FrameBytesReadable ro m R p bs := h

public theorem load_byte_bytesReadable {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off : Nat} (hoff : off < bs.length) (hmax : bs.length < 2 ^ 64)
    (hbr : BytesReadable ro m p bs) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) =
      some (bs.getD off 0).toBitVec := by
  rcases hbr with ⟨R, hm⟩ | ⟨hd, R_ro, hro⟩
  · simpa [List.getD, List.getElem?_eq_getElem hoff] using
      load_byte_off_ro ro p bs bs.length off R m rfl hoff hmax hm
  · simpa [List.getD, List.getElem?_eq_getElem hoff] using
      load_byte_off_ro_mem ro p bs bs.length off R_ro m hd rfl hoff hmax hro

public theorem drop_take2_eq (bs : List UInt8) (off : Nat) (h : off + 2 ≤ bs.length) :
    (bs.drop off).take 2 = [bs.getD off 0, bs.getD (off + 1) 0] := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons, List.drop_eq_getElem_cons h1,
    List.take_succ_cons, List.take_zero]
  simp [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1]

public theorem drop_take3_eq (bs : List UInt8) (off : Nat) (h : off + 3 ≤ bs.length) :
    (bs.drop off).take 3 = [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0] := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons, List.drop_eq_getElem_cons h1,
    List.take_succ_cons, List.drop_eq_getElem_cons h2, List.take_succ_cons, List.take_zero]
  simp [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2]

public theorem bytesReadable_hsReadU16 {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off : Nat} {Q : Post [i16]} {X : XPost}
    (hfit : off + 2 ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hbr : BytesReadable ro m p bs) (hQ : Q (hsReadU16At bs off, ()) m) :
    hsReadU16Spec ro (p + BitVec.ofNat 64 off, ()) m Q X := by
  have hs := bytesReadable_slice hfit hmax hbr
  rw [drop_take2_eq bs off hfit] at hs
  exact ⟨bs.getD off 0, bs.getD (off + 1) 0, hs, hQ⟩

public theorem bytesReadable_hsReadU24 {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off : Nat} {Q : Post [i32]} {X : XPost}
    (hfit : off + 3 ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hbr : BytesReadable ro m p bs) (hQ : Q (hsReadU24At bs off, ()) m) :
    hsReadU24Spec ro (p + BitVec.ofNat 64 off, ()) m Q X := by
  have hs := bytesReadable_slice hfit hmax hbr
  rw [drop_take3_eq bs off hfit] at hs
  exact ⟨bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0, hs, hQ⟩

/-! ## 5. `SSL_HANDSHAKE` Field Focus/Repack & `HsWithTranscriptMem` Bridges -/

/-- Frame predicate around an `n`-byte field at offset `off` inside `SSL_HANDSHAKE` at `hsPtr`. -/
@[expose] public def hsFieldFrame (hs : SSL_HANDSHAKE) (hsPtr : BitVec 64) (off n : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((hs.toBytes.take off).At hsPtr) ⋆
  Eq ((hs.toBytes.drop (off + n)).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆ R

public theorem hs_focus_field {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off n : Nat}
    {valBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + n ≤ 2752) (hslice : (hs.toBytes.drop off).take n = valBs)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq (valBs.At (hsPtr + BitVec.ofNat 64 off)) ⋆ hsFieldFrame hs hsPtr off n R) m := by
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 off n R m
    (SSL_HANDSHAKE.toBytes_length hs) hfit (by decide) hm
  rw [hslice] at hf; fperm [hsFieldFrame] hf

public theorem hs_repack_field {hs hs' : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off n : Nat}
    {valBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hv : valBs.length = n) (hfit : off + n ≤ 2752)
    (hset : hs.toBytes.take off ++ valBs ++ hs.toBytes.drop (off + n) = hs'.toBytes)
    (hm : (Eq (valBs.At (hsPtr + BitVec.ofNat 64 off)) ⋆ hsFieldFrame hs hsPtr off n R) m) :
    (Eq (hs'.At hsPtr) ⋆ R) m :=
  sep_slice_repack hsPtr hs.toBytes valBs hs'.toBytes 2752 off n R m
    (SSL_HANDSHAKE.toBytes_length hs) hv hfit (by decide) hset (by fperm [hsFieldFrame] hm)

public theorem hs_focus_prefix {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off n k : Nat}
    {arr : C0Arr (BitVec 8) n} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k ≤ n) (hfit : off + n ≤ 2752)
    (hslice : (hs.toBytes.drop off).take n = c0ArrToByteList arr)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (region (hsPtr + BitVec.ofNat 64 off) k ⋆
      (Eq (((c0ArrToByteList arr).drop k).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 k)) ⋆
        hsFieldFrame hs hsPtr off n R)) m := by
  have hf := hs_focus_field hfit hslice hm
  have hlen : (c0ArrToByteList arr).length = n := c0ArrToByteList_length arr
  have hsp : c0ArrToByteList arr =
      (c0ArrToByteList arr).take k ++ (c0ArrToByteList arr).drop k :=
    (List.take_append_drop k _).symm
  have htkL : ((c0ArrToByteList arr).take k).length = k := List.length_take_of_le (by omega)
  have htot : ((c0ArrToByteList arr).take k).length + ((c0ArrToByteList arr).drop k).length ≤
      2 ^ 64 := by rw [htkL, List.length_drop, hlen]; omega
  rw [hsp, Mem.At_append_sep _ _ _ htot, htkL] at hf
  exact bytes_At_to_region htkL (by fperm hf)

public theorem hs_repack_prefix {hs hs' : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off n k : Nat}
    {arr : C0Arr (BitVec 8) n} {v : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hv : v.length = k) (hk : k ≤ n) (hfit : off + n ≤ 2752)
    (hset : hs.toBytes.take off ++ c0ArrToByteList (c0ArrSetPrefix arr v) ++
      hs.toBytes.drop (off + n) = hs'.toBytes)
    (hm : (Eq (v.At (hsPtr + BitVec.ofNat 64 off)) ⋆
      (Eq (((c0ArrToByteList arr).drop k).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 k)) ⋆
        hsFieldFrame hs hsPtr off n R)) m) :
    (Eq (hs'.At hsPtr) ⋆ R) m := by
  have hlen : (c0ArrToByteList arr).length = n := c0ArrToByteList_length arr
  have hfull : (Eq ((c0ArrToByteList (c0ArrSetPrefix arr v)).At (hsPtr + BitVec.ofNat 64 off)) ⋆
      hsFieldFrame hs hsPtr off n R) m := by
    rw [c0ArrToByteList_setPrefix arr v (by omega), hv,
      Mem.At_append_sep _ _ _ (by rw [hv, List.length_drop, hlen]; omega), hv]
    fperm hm
  exact hs_repack_field (c0ArrToByteList_length _) hfit hset hfull

public theorem hs_bytesReadable_field {ro : RoState} {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64}
    {off n : Nat} {valBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + n ≤ 2752) (hslice : (hs.toBytes.drop off).take n = valBs)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    BytesReadable ro m (hsPtr + BitVec.ofNat 64 off) valBs :=
  bytesReadable_of_mem (hs_focus_field hfit hslice hm)

/-- Any `248`-byte memory slice at `trPtr` satisfying `TranscriptStructMem` equals `tr.At trPtr`
for a unique `SSL_TRANSCRIPT` whose `buffer` field equals `bufPtr`. -/
private theorem transcriptHdrMem_to_bytes {trPtr mdPtr : BitVec 64} {act err : BitVec 32}
    {blen bcap bufPtr : BitVec 64} {m : Mem 64}
    (hm : TranscriptHdrMem trPtr mdPtr act err blen bcap bufPtr m) :
    ∃ bs : List UInt8, bs.length = 40 ∧ m = bs.At trPtr ∧
      (bs.drop 32).take 8 = Int.toBytes 8 bufPtr.toInt := by
  unfold TranscriptHdrMem at hm
  rw [cell_i32_eq_bytes, cell_i32_eq_bytes] at hm
  dsimp only [bytes, cell64] at hm
  let b0 := Int.toBytes 8 mdPtr.toInt
  let b1 := Int.toBytes 4 act.toInt
  let b2 := Int.toBytes 4 err.toInt
  let b3 := Int.toBytes 8 blen.toInt
  let b4 := Int.toBytes 8 bcap.toInt
  let b5 := Int.toBytes 8 bufPtr.toInt
  have hl0 : b0.length = 8 := Int.toBytes_length 8 _
  have hl1 : b1.length = 4 := Int.toBytes_length 4 _
  have hl2 : b2.length = 4 := Int.toBytes_length 4 _
  have hl3 : b3.length = 8 := Int.toBytes_length 8 _
  have hl4 : b4.length = 8 := Int.toBytes_length 8 _
  have hl5 : b5.length = 8 := Int.toBytes_length 8 _
  let bs := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5
  have hbsL : bs.length = 40 := by
    simp only [bs, List.length_append, hl0, hl1, hl2, hl3, hl4, hl5]
  have hAt : Eq (bs.At trPtr) m := by
    have h45 : Eq ((b4 ++ b5).At (trPtr + 24#64)) =
        (Eq (b4.At (trPtr + 24#64)) ⋆ Eq (b5.At (trPtr + 32#64))) := by
      rw [Mem.At_append_sep b4 b5 (trPtr + 24#64) (by omega), hl4, bv64_add_ofNat]
    have h345 : Eq ((b3 ++ (b4 ++ b5)).At (trPtr + 16#64)) =
        (Eq (b3.At (trPtr + 16#64)) ⋆ Eq ((b4 ++ b5).At (trPtr + 24#64))) := by
      rw [Mem.At_append_sep b3 (b4 ++ b5) (trPtr + 16#64) (by simp [hl3, hl4, hl5]), hl3,
        bv64_add_ofNat]
    have h2345 : Eq ((b2 ++ (b3 ++ (b4 ++ b5))).At (trPtr + 12#64)) =
        (Eq (b2.At (trPtr + 12#64)) ⋆ Eq ((b3 ++ (b4 ++ b5)).At (trPtr + 16#64))) := by
      rw [Mem.At_append_sep b2 _ (trPtr + 12#64) (by simp [hl2, hl3, hl4, hl5]), hl2,
        bv64_add_ofNat]
    have h12345 : Eq ((b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))).At (trPtr + 8#64)) =
        (Eq (b1.At (trPtr + 8#64)) ⋆ Eq ((b2 ++ (b3 ++ (b4 ++ b5))).At (trPtr + 12#64))) := by
      rw [Mem.At_append_sep b1 _ (trPtr + 8#64) (by simp [hl1, hl2, hl3, hl4, hl5]), hl1,
        bv64_add_ofNat]
    have h012345 : Eq ((b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5))))).At trPtr) =
        (Eq (b0.At trPtr) ⋆ Eq ((b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))).At (trPtr + 8#64))) := by
      rw [Mem.At_append_sep b0 _ trPtr (by simp [hl0, hl1, hl2, hl3, hl4, hl5]), hl0]
    have hassoc : bs = b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))) := by simp [bs]
    rw [hassoc, h012345, h12345, h2345, h345, h45]
    fperm hm
  have hdrop : (bs.drop 32).take 8 = b5 := by
    have hpre : (b0 ++ b1 ++ b2 ++ b3 ++ b4).length = 32 := by
      simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]
    change ((b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5).drop 32).take 8 = b5
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.take_of_length_le (by omega)]
  exact ⟨bs, hbsL, hAt.symm, hdrop⟩

private theorem array_i32_to_bytes {p : BitVec 64} {xs : List (BitVec 32)} {m : Mem 64}
    (hlen : 4 * xs.length ≤ 2 ^ 64) (hm : array (t := i32) p xs m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ m = bs.At p := by
  induction xs generalizing p m with
  | nil =>
    have h0 : ([] : List UInt8).At p = ∅ :=
      (eq_empty_eq_emp ▸
        (congrFun (region_zero (a := p)) (([] : List UInt8).At p)).mp ⟨[], rfl, rfl⟩).symm
    exact ⟨[], rfl, by rw [h0]; exact emp_iff.mp hm⟩
  | cons x tl ih =>
    simp only [array] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨bs2, hl2, rfl⟩ := ih (by simp at hlen; omega) h2
    rw [cell_i32_eq_bytes] at h1; dsimp only [bytes] at h1
    have h1' : m1 = (Int.toBytes 4 x.toInt).At p := h1.symm
    have htot : (Int.toBytes 4 x.toInt).length + bs2.length ≤ 2 ^ 64 := by
      rw [Int.toBytes_length, hl2]; simp at hlen; omega
    have hsep : (Eq ((Int.toBytes 4 x.toInt).At p) ⋆ Eq (bs2.At (p + 4#64))) m :=
      sep_iff.mpr ⟨m1, bs2.At (p + 4#64), hu, hd, h1'.symm, rfl⟩
    rw [← show Eq (((Int.toBytes 4 x.toInt) ++ bs2).At p) =
      (Eq ((Int.toBytes 4 x.toInt).At p) ⋆ Eq (bs2.At (p + 4#64))) by
        rw [Mem.At_append_sep _ _ p htot, Int.toBytes_length]] at hsep
    exact ⟨Int.toBytes 4 x.toInt ++ bs2,
      by rw [List.length_append, Int.toBytes_length, hl2]; simp; omega, hsep.symm⟩

private theorem array64_to_bytes {p : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64}
    (hlen : 8 * xs.length ≤ 2 ^ 64) (hm : array64 p xs m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ m = bs.At p := by
  induction xs generalizing p m with
  | nil =>
    have h0 : ([] : List UInt8).At p = ∅ :=
      (eq_empty_eq_emp ▸
        (congrFun (region_zero (a := p)) (([] : List UInt8).At p)).mp ⟨[], rfl, rfl⟩).symm
    exact ⟨[], rfl, by rw [h0]; exact emp_iff.mp hm⟩
  | cons x tl ih =>
    simp only [array64] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨bs2, hl2, rfl⟩ := ih (by simp at hlen; omega) h2
    have h1' : m1 = (Int.toBytes 8 x.toInt).At p := h1.symm
    have htot : (Int.toBytes 8 x.toInt).length + bs2.length ≤ 2 ^ 64 := by
      rw [Int.toBytes_length, hl2]; simp at hlen; omega
    have hsep : (Eq ((Int.toBytes 8 x.toInt).At p) ⋆ Eq (bs2.At (p + 8#64))) m :=
      sep_iff.mpr ⟨m1, bs2.At (p + 8#64), hu, hd, h1'.symm, rfl⟩
    rw [← show Eq (((Int.toBytes 8 x.toInt) ++ bs2).At p) =
      (Eq ((Int.toBytes 8 x.toInt).At p) ⋆ Eq (bs2.At (p + 8#64))) by
        rw [Mem.At_append_sep _ _ p htot, Int.toBytes_length]] at hsep
    exact ⟨Int.toBytes 8 x.toInt ++ bs2,
      by rw [List.length_append, Int.toBytes_length, hl2]; simp; omega, hsep.symm⟩

private theorem sha256Words_length (st : HmacHkdf.State) : st.toWords.length = 8 := rfl

private theorem sha384List_length (st : Sha384.Spec.State512) : st.toList.length = 8 := rfl

private theorem hashCtxMem_to_bytes {h : Tls13Hash} {acc : List UInt8} {p : BitVec 64} {m : Mem 64}
    (hm : HashCtxMem h acc p m) : ∃ bs : List UInt8, bs.length = 208 ∧ m = bs.At p := by
  cases h with
  | sha256 =>
    unfold HashCtxMem Sha256CtxMem at hm
    have hr : acc.length % 64 < 64 := Nat.mod_lt _ (by decide)
    have htailL : (HmacHkdf.sha256Tail acc).length = acc.length % 64 := by
      unfold HmacHkdf.sha256Tail; rw [List.length_drop]; omega
    have hm_r : (array (t := i32) p (HmacHkdf.sha256Chain acc).toWords ⋆
        (cell (t := i32) (p + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
        (cell (t := i32) (p + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
        (Eq ((HmacHkdf.sha256Tail acc).At (p + 40#64)) ⋆
        (region (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64) ⋆
        (cell (t := i32) (p + 104#64) (BitVec.ofNat 32 (acc.length % 64)) ⋆
        (cell (t := i32) (p + 108#64) 32#32 ⋆ region (p + 112#64) 96))))))) m := by
      fperm hm
    obtain ⟨ma, m1, hua, hda, hma, hm1⟩ := sep_iff.mp hm_r
    obtain ⟨ba, hbaL, rfl⟩ := array_i32_to_bytes (by rw [sha256Words_length]; decide) hma
    have hba32 : ba.length = 32 := by rw [sha256Words_length] at hbaL; exact hbaL
    obtain ⟨mb, m2, hub, hdb, hmb, hm2⟩ := sep_iff.mp hm1
    obtain ⟨mc, m3, huc, hdc, hmc, hm3⟩ := sep_iff.mp hm2
    obtain ⟨md, m4, hud, hdd, hmd, hm4⟩ := sep_iff.mp hm3
    obtain ⟨me, m5, hue, hde, ⟨be, hbeL, rfl⟩, hm5⟩ := sep_iff.mp hm4
    obtain ⟨mf, m6, huf, hdf, hmf, hm6⟩ := sep_iff.mp hm5
    obtain ⟨mg, m7, hug, hdg, hmg, ⟨breg, hbregL, rfl⟩⟩ := sep_iff.mp hm6
    rw [cell_i32_eq_bytes] at hmb hmc hmf hmg; dsimp only [bytes] at hmb hmc hmf hmg
    let bb := Int.toBytes 4 (BitVec.ofNat 32 (acc.length * 8)).toInt
    let bc := Int.toBytes 4 (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)).toInt
    let bd := HmacHkdf.sha256Tail acc
    let bf := Int.toBytes 4 (BitVec.ofNat 32 (acc.length % 64)).toInt
    let bg := Int.toBytes 4 (32#32 : BitVec 32).toInt
    have hbdL : bd.length = acc.length % 64 := htailL
    let bs := ba ++ bb ++ bc ++ bd ++ be ++ bf ++ bg ++ breg
    have hbsL : bs.length = 208 := by
      simp only [bs, bb, bc, bf, bg, List.length_append, Int.toBytes_length,
        hba32, hbdL, hbeL, hbregL]; omega
    have hcat : Eq (bs.At p) m := by
      have hm_all : (Eq (ba.At p) ⋆ Eq (bb.At (p + 32#64)) ⋆ Eq (bc.At (p + 36#64)) ⋆
          Eq (bd.At (p + 40#64)) ⋆ Eq (be.At (p + 40#64 + BitVec.ofNat 64 (acc.length % 64))) ⋆
          Eq (bf.At (p + 104#64)) ⋆ Eq (bg.At (p + 108#64)) ⋆ Eq (breg.At (p + 112#64))) m := by
        have h6 : (Eq (bg.At (p + 108#64)) ⋆ Eq (breg.At (p + 112#64))) m6 :=
          sep_iff.mpr ⟨mg, breg.At _, hug, hdg, hmg, rfl⟩
        have h5 : (Eq (bf.At (p + 104#64)) ⋆ _) m5 := sep_iff.mpr ⟨mf, m6, huf, hdf, hmf, h6⟩
        have h4 : (Eq (be.At _) ⋆ _) m4 := sep_iff.mpr ⟨be.At _, m5, hue, hde, rfl, h5⟩
        have h3 : (Eq (bd.At _) ⋆ _) m3 := sep_iff.mpr ⟨md, m4, hud, hdd, hmd, h4⟩
        have h2 : (Eq (bc.At _) ⋆ _) m2 := sep_iff.mpr ⟨mc, m3, huc, hdc, hmc, h3⟩
        have h1 : (Eq (bb.At _) ⋆ _) m1 := sep_iff.mpr ⟨mb, m2, hub, hdb, hmb, h2⟩
        have h0 : (Eq (ba.At p) ⋆ _) m := sep_iff.mpr ⟨ba.At p, m1, hua, hda, rfl, h1⟩
        fperm h0
      have hde_m : Eq ((bd ++ be).At (p + 40#64)) =
          (Eq (bd.At (p + 40#64)) ⋆
            Eq (be.At (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)))) := by
        rw [Mem.At_append_sep bd be (p + 40#64) (by rw [hbdL, hbeL]; omega), hbdL]
      have hfg_m : Eq ((bf ++ bg).At (p + 104#64)) =
          (Eq (bf.At (p + 104#64)) ⋆ Eq (bg.At (p + 108#64))) := by
        rw [Mem.At_append_sep bf bg (p + 104#64) (by simp [bf, bg, Int.toBytes_length]),
          show bf.length = 4 from Int.toBytes_length 4 _, bv64_add_ofNat]
      have hfgr_m : Eq (((bf ++ bg) ++ breg).At (p + 104#64)) =
          (Eq ((bf ++ bg).At (p + 104#64)) ⋆ Eq (breg.At (p + 112#64))) := by
        rw [Mem.At_append_sep (bf ++ bg) breg (p + 104#64)
            (by simp [bf, bg, Int.toBytes_length, hbregL]),
          show (bf ++ bg).length = 8 by simp [bf, bg, Int.toBytes_length], bv64_add_ofNat]
      have hdefgr_m : Eq (((bd ++ be) ++ ((bf ++ bg) ++ breg)).At (p + 40#64)) =
          (Eq ((bd ++ be).At (p + 40#64)) ⋆ Eq (((bf ++ bg) ++ breg).At (p + 104#64))) := by
        have hlen : (bd ++ be).length = 64 := by rw [List.length_append, hbdL, hbeL]; omega
        rw [Mem.At_append_sep (bd ++ be) _ (p + 40#64)
            (by simp [hlen, bf, bg, Int.toBytes_length, hbregL]), hlen, bv64_add_ofNat]
      have hc_m : Eq ((bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg))).At (p + 36#64)) =
          (Eq (bc.At (p + 36#64)) ⋆ Eq (((bd ++ be) ++ ((bf ++ bg) ++ breg)).At (p + 40#64))) := by
        rw [Mem.At_append_sep bc _ (p + 36#64)
            (by simp [bc, bf, bg, Int.toBytes_length, hbdL, hbeL, hbregL]; omega),
          show bc.length = 4 from Int.toBytes_length 4 _, bv64_add_ofNat]
      have hb_m : Eq ((bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg)))).At (p + 32#64)) =
          (Eq (bb.At (p + 32#64)) ⋆
            Eq ((bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg))).At (p + 36#64))) := by
        rw [Mem.At_append_sep bb _ (p + 32#64)
            (by simp [bb, bc, bf, bg, Int.toBytes_length, hbdL, hbeL, hbregL]; omega),
          show bb.length = 4 from Int.toBytes_length 4 _, bv64_add_ofNat]
      have ha_m : Eq ((ba ++ (bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg))))).At p) =
          (Eq (ba.At p) ⋆
            Eq ((bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg)))).At (p + 32#64))) := by
        rw [Mem.At_append_sep ba _ p
            (by simp [hba32, bb, bc, bf, bg, Int.toBytes_length, hbdL, hbeL, hbregL]; omega),
          hba32]
      have hassoc : bs = ba ++ (bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg)))) := by
        simp [bs]
      rw [hassoc, ha_m, hb_m, hc_m, hdefgr_m, hde_m, hfgr_m, hfg_m]
      fperm hm_all
    exact ⟨bs, hbsL, hcat.symm⟩
  | sha384 =>
    unfold HashCtxMem Sha384CtxMem at hm
    have hr : acc.length % 128 < 128 := Nat.mod_lt _ (by decide)
    have htailL : (sha384Tail acc).length = acc.length % 128 := by
      unfold sha384Tail; rw [List.length_drop]; omega
    have hm_r : (array64 p (sha384Chain acc).toList ⋆
        (array64 (p + 64#64)
          [packSha512Meta (acc.length % 128) 48 (acc.length / 2 ^ 64), BitVec.ofNat 64 acc.length] ⋆
        (Eq ((sha384Tail acc).At (p + 80#64)) ⋆
          region (p + 80#64 + BitVec.ofNat 64 (acc.length % 128))
            (128 - acc.length % 128)))) m := by
      fperm hm
    obtain ⟨ma, m1, hua, hda, hma, hm1⟩ := sep_iff.mp hm_r
    obtain ⟨ba, hbaL, rfl⟩ := array64_to_bytes (by rw [sha384List_length]; decide) hma
    have hba64 : ba.length = 64 := by rw [sha384List_length] at hbaL; exact hbaL
    obtain ⟨mb, m2, hub, hdb, hmb, hm2⟩ := sep_iff.mp hm1
    obtain ⟨bb, hbbL, rfl⟩ := array64_to_bytes (by simp) hmb
    have hbb16 : bb.length = 16 := by simpa using hbbL
    obtain ⟨mc, md, huc, hdc, hmc, ⟨bd, hbdL, rfl⟩⟩ := sep_iff.mp hm2
    let bc := sha384Tail acc
    have hbcL : bc.length = acc.length % 128 := htailL
    let bs := ba ++ bb ++ bc ++ bd
    have hbsL : bs.length = 208 := by
      simp only [bs, List.length_append, hba64, hbb16, hbcL, hbdL]; omega
    have hcat : Eq (bs.At p) m := by
      have hm_all : (Eq (ba.At p) ⋆ Eq (bb.At (p + 64#64)) ⋆ Eq (bc.At (p + 80#64)) ⋆
          Eq (bd.At (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)))) m := by
        have hcd : (Eq (bc.At (p + 80#64)) ⋆
            Eq (bd.At (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)))) m2 :=
          sep_iff.mpr ⟨mc, bd.At _, huc, hdc, hmc, rfl⟩
        have hbcd : (Eq (bb.At (p + 64#64)) ⋆ _) m1 :=
          sep_iff.mpr ⟨bb.At _, m2, hub, hdb, rfl, hcd⟩
        have h0 : (Eq (ba.At p) ⋆ _) m := sep_iff.mpr ⟨ba.At p, m1, hua, hda, rfl, hbcd⟩
        fperm h0
      have hcd_m : Eq ((bc ++ bd).At (p + 80#64)) =
          (Eq (bc.At (p + 80#64)) ⋆
            Eq (bd.At (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)))) := by
        rw [Mem.At_append_sep bc bd (p + 80#64) (by rw [hbcL, hbdL]; omega), hbcL]
      have hbcd_m : Eq ((bb ++ (bc ++ bd)).At (p + 64#64)) =
          (Eq (bb.At (p + 64#64)) ⋆ Eq ((bc ++ bd).At (p + 80#64))) := by
        rw [Mem.At_append_sep bb (bc ++ bd) (p + 64#64) (by simp [hbb16, hbcL, hbdL]; omega),
          hbb16, bv64_add_ofNat]
      have habcd_m : Eq ((ba ++ (bb ++ (bc ++ bd))).At p) =
          (Eq (ba.At p) ⋆ Eq ((bb ++ (bc ++ bd)).At (p + 64#64))) := by
        rw [Mem.At_append_sep ba _ p (by simp [hba64, hbb16, hbcL, hbdL]; omega), hba64]
      have hassoc : bs = ba ++ (bb ++ (bc ++ bd)) := by simp [bs]
      rw [hassoc, habcd_m, hbcd_m, hcd_m]; fperm hm_all
    exact ⟨bs, hbsL, hcat.symm⟩

private theorem transcript_hdr_tail_to_struct {trPtr bufPtr : BitVec 64} {m : Mem 64}
    {bs1 bs2 : List UInt8} (hl1 : bs1.length = 40) (hl2 : bs2.length = 208)
    (hbuf : (bs1.drop 32).take 8 = Int.toBytes 8 bufPtr.toInt)
    (hm : (Eq (bs1.At trPtr) ⋆ Eq (bs2.At (trPtr + 40#64))) m) :
    ∃ tr : SSL_TRANSCRIPT, m = tr.At trPtr ∧ tr.buffer = bufPtr := by
  let bs := bs1 ++ bs2
  have hbsL : bs.length = 248 := by rw [List.length_append, hl1, hl2]
  have hAt : m = bs.At trPtr := by
    have ha := Mem.At_append_sep bs1 bs2 trPtr (by omega)
    rw [hl1] at ha
    exact (ha.symm ▸ hm).symm
  let tr := SSL_TRANSCRIPT.fromBytes bs
  have htrB : tr.toBytes = bs := SSL_TRANSCRIPT.toBytes_fromBytes bs (by omega)
  have htrBuf : tr.buffer = bufPtr := by
    have hsl := SSL_TRANSCRIPT.slice_buffer tr
    rw [htrB] at hsl
    have hd : ((bs1 ++ bs2).drop 32).take 8 = (bs1.drop 32).take 8 := by
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop, hl1]; omega)]
    rw [hd, hbuf] at hsl
    have hi := congrArg (BitVec.ofInt 64 ∘ Int.ofBytes) hsl
    simp only [Function.comp_apply] at hi
    have hmod : ∀ v : BitVec 64, BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toInt)) = v :=
      fun v => by
      rw [ofBytes_toBytes_mod 8 v.toInt]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt]
      have hv := v.isLt
      have hti : v.toInt % (2 ^ (8 * 8) : Int) = (v.toNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      rw [hti]; omega
    rw [hmod, hmod] at hi; exact hi.symm
  exact ⟨tr, by rw [hAt, SSL_TRANSCRIPT.At, htrB], htrBuf⟩

public theorem transcriptStructMem_to_struct {ro : RoState} {trPtr : BitVec 64}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {bufPtr : BitVec 64} {m : Mem 64}
    (hm : TranscriptStructMem ro trPtr bt cid? bufPtr m) :
    ∃ tr : SSL_TRANSCRIPT, m = tr.At trPtr ∧ tr.buffer = bufPtr := by
  unfold TranscriptStructMem at hm
  rcases hm with ⟨_, _, hmd⟩
  cases hbt : bt.md? with
  | none =>
    rw [hbt] at hmd
    rcases hmd with ⟨_, hrest⟩
    split at hrest
    · rcases hrest with ⟨_, _, _, hm1⟩
      obtain ⟨m1, m2, hu, hd, hh, ⟨b2, hl2, rfl⟩⟩ := sep_iff.mp hm1
      obtain ⟨b1, hl1, rfl, hbuf⟩ := transcriptHdrMem_to_bytes hh
      exact transcript_hdr_tail_to_struct hl1 hl2 hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)
    · obtain ⟨m1, m2, hu, hd, hh, ⟨b2, hl2, rfl⟩⟩ := sep_iff.mp hrest
      obtain ⟨b1, hl1, rfl, hbuf⟩ := transcriptHdrMem_to_bytes hh
      exact transcript_hdr_tail_to_struct hl1 hl2 hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)
  | some h =>
    rw [hbt] at hmd
    rcases hmd with ⟨_, _, _, _, _, _, hrest⟩
    split at hrest
    · rcases hrest with ⟨_, _, hm1⟩
      obtain ⟨m1, m2, hu, hd, hh, ⟨b2, hl2, rfl⟩⟩ := sep_iff.mp hm1
      obtain ⟨b1, hl1, rfl, hbuf⟩ := transcriptHdrMem_to_bytes hh
      exact transcript_hdr_tail_to_struct hl1 hl2 hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)
    · rcases hrest with ⟨_, hm1⟩
      obtain ⟨m1, m2, hu, hd, hh, hhc⟩ := sep_iff.mp hm1
      obtain ⟨b1, hl1, rfl, hbuf⟩ := transcriptHdrMem_to_bytes hh
      obtain ⟨b2, hl2, rfl⟩ := hashCtxMem_to_bytes hhc
      exact transcript_hdr_tail_to_struct hl1 hl2 hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)

public theorem hsWithTranscriptMem_to_hs {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m) :
    TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
      (hs.transcript.At (hsPtr + 48#64)) ∧
    ∃ R1 : Mem 64 → Prop, (Eq (hs.At hsPtr) ⋆ R1) m ∧
      (∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
        hs'.transcript = hs.transcript →
        (Eq (hs'.At hsPtr) ⋆ R1) m' →
        (HsWithTranscriptMem ro hsPtr hs' bt cid? ⋆ R) m') ∧
      (∀ p bs, FrameBytesReadable ro m R p bs → FrameBytesReadable ro m R1 p bs) := by
  obtain ⟨m1, m2, hu, hd, ⟨htr, hbody⟩, hR⟩ := sep_iff.mp hm
  refine ⟨htr, ?_⟩
  cases hmd : bt.md? with
  | some h =>
    rw [hmd] at hbody
    refine ⟨R, sep_iff.mpr ⟨m1, m2, hu, hd, hbody, hR⟩, ?_, fun _ _ hfb => hfb⟩
    intro hs' m' htrEq hm'
    obtain ⟨a, b, hu', hd', rfl, hb⟩ := sep_iff.mp hm'
    exact sep_iff.mpr ⟨hs'.At hsPtr, b, hu', hd', ⟨htrEq ▸ htr, by rw [hmd]⟩, hb⟩
  | none =>
    rw [hmd] at hbody
    obtain ⟨mhs, mbuf, hu1, hd1, rfl, hbuf⟩ := sep_iff.mp hbody
    have hm_sep : (Eq (hs.At hsPtr) ⋆ (TranscriptBufMem hs.transcript.buffer bt ⋆ R)) m := by
      have h0 : ((Eq (hs.At hsPtr) ⋆ TranscriptBufMem hs.transcript.buffer bt) ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨hs.At hsPtr, mbuf, hu1, hd1, rfl, hbuf⟩, hR⟩
      fperm h0
    refine ⟨TranscriptBufMem hs.transcript.buffer bt ⋆ R, hm_sep, ?_, ?_⟩
    · intro hs' m' htrEq hm'
      have h0 : ((Eq (hs'.At hsPtr) ⋆ TranscriptBufMem hs'.transcript.buffer bt) ⋆ R) m' := by
        rw [htrEq]; fperm hm'
      obtain ⟨a, b, hu', hd', ha, hb⟩ := sep_iff.mp h0
      exact sep_iff.mpr ⟨a, b, hu', hd', ⟨htrEq ▸ htr, by rw [hmd]; exact ha⟩, hb⟩
    · intro p bs hfb
      exact frameBytesReadable_extend_sep hfb

public theorem hsWithTranscriptMem_to_hs_tr {ro : RoState} {hsPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m) :
    TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
      (hs.transcript.At (hsPtr + 48#64)) ∧
    ∃ R1 : Mem 64 → Prop, (Eq (hs.At hsPtr) ⋆ R1) m ∧
      (∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
        hs'.transcript = hs.transcript →
        (Eq (hs'.At hsPtr) ⋆ R1) m' →
        (HsWithTranscriptMem ro hsPtr hs' bt cid? ⋆ R) m') ∧
      (∀ p bs, TrFrameBytesReadable ro m R p bs → TrFrameBytesReadable ro m R1 p bs) := by
  obtain ⟨m1, m2, hu, hd, ⟨htr, hbody⟩, hR⟩ := sep_iff.mp hm
  refine ⟨htr, ?_⟩
  cases hmd : bt.md? with
  | some h =>
    rw [hmd] at hbody
    refine ⟨R, sep_iff.mpr ⟨m1, m2, hu, hd, hbody, hR⟩, ?_, fun _ _ hfb => hfb⟩
    intro hs' m' htrEq hm'
    obtain ⟨a, b, hu', hd', rfl, hb⟩ := sep_iff.mp hm'
    exact sep_iff.mpr ⟨hs'.At hsPtr, b, hu', hd', ⟨htrEq ▸ htr, by rw [hmd]⟩, hb⟩
  | none =>
    rw [hmd] at hbody
    obtain ⟨mhs, mbuf, hu1, hd1, rfl, hbuf⟩ := sep_iff.mp hbody
    have hm_sep : (Eq (hs.At hsPtr) ⋆ (TranscriptBufMem hs.transcript.buffer bt ⋆ R)) m := by
      have h0 : ((Eq (hs.At hsPtr) ⋆ TranscriptBufMem hs.transcript.buffer bt) ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨hs.At hsPtr, mbuf, hu1, hd1, rfl, hbuf⟩, hR⟩
      fperm h0
    refine ⟨TranscriptBufMem hs.transcript.buffer bt ⋆ R, hm_sep, ?_, ?_⟩
    · intro hs' m' htrEq hm'
      have h0 : ((Eq (hs'.At hsPtr) ⋆ TranscriptBufMem hs'.transcript.buffer bt) ⋆ R) m' := by
        rw [htrEq]; fperm hm'
      obtain ⟨a, b, hu', hd', ha, hb⟩ := sep_iff.mp h0
      exact sep_iff.mpr ⟨a, b, hu', hd', ⟨htrEq ▸ htr, by rw [hmd]; exact ha⟩, hb⟩
    · intro p bs hfb
      exact trFrameBytesReadable_extend_sep hfb

public theorem hsWithTranscriptMem_focus_tr {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m) :
    (TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer ⋆
      ((if bt.md?.isNone then TranscriptBufMem hs.transcript.buffer bt else emp) ⋆
        hsFieldFrame hs hsPtr 48 248 R)) m := by
  obtain ⟨m1, m2, hu, hd, ⟨htr, hbody⟩, hR⟩ := sep_iff.mp hm
  cases hmd : bt.md? with
  | some h =>
    rw [hmd] at hbody
    have hhs : (Eq (hs.At hsPtr) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hbody, hR⟩
    have hf := hs_focus_field (off := 48) (n := 248) (by decide)
      (SSL_HANDSHAKE.slice_transcript hs) hhs
    have htr' : (TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer ⋆
        hsFieldFrame hs hsPtr 48 248 R) m :=
      sep_mono (fun _ heq => heq ▸ htr) hf
    simpa [hmd, emp_sep] using htr'
  | none =>
    rw [hmd] at hbody
    have hhs : (Eq (hs.At hsPtr) ⋆ (TranscriptBufMem hs.transcript.buffer bt ⋆ R)) m := by
      have h0 : ((Eq (hs.At hsPtr) ⋆ TranscriptBufMem hs.transcript.buffer bt) ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hbody, hR⟩
      fperm h0
    have hf := hs_focus_field (off := 48) (n := 248) (by decide)
      (SSL_HANDSHAKE.slice_transcript hs) hhs
    have htr' : (TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer ⋆
        hsFieldFrame hs hsPtr 48 248 (TranscriptBufMem hs.transcript.buffer bt ⋆ R)) m :=
      sep_mono (fun _ heq => heq ▸ htr) hf
    simp only [Option.isNone_none, ↓reduceIte]
    unfold hsFieldFrame at htr' ⊢; fperm htr'

public theorem hsWithTranscriptMem_repack_tr {ro : RoState} {hsPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {bt' : BufferedTranscript} {cid'? : Option Tls13Cipher}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (TranscriptStructMem ro (hsPtr + 48#64) bt' cid'? hs.transcript.buffer ⋆
      ((if bt'.md?.isNone then TranscriptBufMem hs.transcript.buffer bt' else emp) ⋆
        hsFieldFrame hs hsPtr 48 248 R)) m') :
    ∃ (hs' : SSL_HANDSHAKE),
      hs'.transcript.buffer = hs.transcript.buffer ∧
      hs' = hs.set_transcript hs'.transcript ∧
      (HsWithTranscriptMem ro hsPtr hs' bt' cid'? ⋆ R) m' := by
  obtain ⟨mtr, mrest, hu, hd, htr, hrest⟩ := sep_iff.mp hm'
  obtain ⟨tr', rfl, hbufEq⟩ := transcriptStructMem_to_struct htr
  let hs' := hs.set_transcript tr'
  have htrEq : hs'.transcript = tr' := rfl
  have hsetEq : hs.toBytes.take 48 ++ tr'.toBytes ++ hs.toBytes.drop 296 = hs'.toBytes :=
    SSL_HANDSHAKE.set_transcript_toBytes hs tr'
  refine ⟨hs', hbufEq, rfl, ?_⟩
  cases hmd : bt'.md? with
  | some h =>
    simp only [hmd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, emp_sep] at hrest
    have hrep := hs_repack_field (hs := hs) (hs' := hs') (off := 48) (n := 248)
      (SSL_TRANSCRIPT.toBytes_length tr') (by decide) hsetEq
      (sep_iff.mpr ⟨tr'.At (hsPtr + 48#64), mrest, hu, hd, rfl, hrest⟩)
    obtain ⟨mhs, mR, hu1, hd1, rfl, hR⟩ := sep_iff.mp hrep
    exact sep_iff.mpr ⟨hs'.At hsPtr, mR, hu1, hd1,
      ⟨by rw [htrEq, hbufEq]; exact htr, by rw [hmd]⟩, hR⟩
  | none =>
    simp only [hmd, Option.isNone_none, ↓reduceIte] at hrest
    have hsep : (Eq (tr'.At (hsPtr + 48#64)) ⋆
        hsFieldFrame hs hsPtr 48 248 (TranscriptBufMem hs.transcript.buffer bt' ⋆ R)) m' := by
      have h0 : (Eq (tr'.At (hsPtr + 48#64)) ⋆
          (TranscriptBufMem hs.transcript.buffer bt' ⋆ hsFieldFrame hs hsPtr 48 248 R)) m' :=
        sep_iff.mpr ⟨tr'.At (hsPtr + 48#64), mrest, hu, hd, rfl, hrest⟩
      unfold hsFieldFrame at h0 ⊢; fperm h0
    have hrep := hs_repack_field (hs := hs) (hs' := hs') (off := 48) (n := 248)
      (SSL_TRANSCRIPT.toBytes_length tr') (by decide) hsetEq hsep
    have h0 : ((Eq (hs'.At hsPtr) ⋆ TranscriptBufMem hs.transcript.buffer bt') ⋆ R) m' := by
      fperm hrep
    obtain ⟨m1, mR, hu1, hd1, h1, hR⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1, mR, hu1, hd1,
      ⟨by rw [htrEq, hbufEq]; exact htr, by rw [hmd, htrEq, hbufEq]; exact h1⟩, hR⟩

public theorem hsWithTranscriptMem_replace_disj_ro {ro : RoState} {hsPtr : BitVec 64}
    {hs hs' : SSL_HANDSHAKE} {bt bt' : BufferedTranscript} {cid? cid'? : Option Tls13Cipher}
    {m m' m_rem : Mem 64} (hdisj : m.inter ro.mem = ∅)
    (hbuf : bt'.md?.isNone = false ∨
      (bt.md? = none ∧ bt'.md? = none ∧ hs'.transcript.buffer = hs.transcript.buffer ∧
        bt'.bufferCap = bt.bufferCap))
    (hm : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ Eq m_rem) m)
    (hm' : (HsWithTranscriptMem ro hsPtr hs' bt' cid'? ⋆ Eq m_rem) m') :
    m'.inter ro.mem = ∅ := by
  obtain ⟨m1, _, hu1, hd1, ⟨htr1, hb1⟩, rfl⟩ := sep_iff.mp hm
  obtain ⟨m1', _, hu2, hd2, ⟨htr2, hb2⟩, rfl⟩ := sep_iff.mp hm'
  obtain ⟨hm1, hrem⟩ := sep_inter_ro_split hdisj (sep_iff.mpr ⟨m1, m_rem, hu1, hd1, rfl, rfl⟩)
  cases hmd1 : bt.md? with
  | some h1 =>
    rw [hmd1] at hb1
    cases hmd2 : bt'.md? with
    | some h2 =>
      rw [hmd2] at hb2
      have hhs2 : (hs'.At hsPtr).inter ro.mem = ∅ :=
        bytes_inter_ro_same_len (hb1 ▸ hm1)
          (by rw [SSL_HANDSHAKE.toBytes_length, SSL_HANDSHAKE.toBytes_length])
      exact sep_inter_ro_empty (hb2 ▸ hhs2) hrem (sep_iff.mpr ⟨m1', m_rem, hu2, hd2, rfl, rfl⟩)
    | none =>
      simp [hmd1, hmd2] at hbuf
  | none =>
    rw [hmd1] at hb1
    obtain ⟨_, mbuf, hu_b, hd_b, rfl, hbuf1⟩ := sep_iff.mp hb1
    obtain ⟨hhs1, hbuf1_disj⟩ := sep_inter_ro_split hm1
      (sep_iff.mpr ⟨hs.At hsPtr, mbuf, hu_b, hd_b, rfl, rfl⟩)
    have hhs2 : (hs'.At hsPtr).inter ro.mem = ∅ :=
      bytes_inter_ro_same_len hhs1
        (by rw [SSL_HANDSHAKE.toBytes_length, SSL_HANDSHAKE.toBytes_length])
    cases hmd2 : bt'.md? with
    | some h2 =>
      rw [hmd2] at hb2
      exact sep_inter_ro_empty (hb2 ▸ hhs2) hrem (sep_iff.mpr ⟨m1', m_rem, hu2, hd2, rfl, rfl⟩)
    | none =>
      rw [hmd2] at hb2
      have ⟨hbe, hce⟩ :
          hs'.transcript.buffer = hs.transcript.buffer ∧ bt'.bufferCap = bt.bufferCap := by
        simp [hmd1, hmd2] at hbuf; exact hbuf
      obtain ⟨_, mbuf', hu_b', hd_b', rfl, hbuf2⟩ := sep_iff.mp hb2
      unfold TranscriptBufMem at hbuf1 hbuf2
      obtain ⟨_, _, hub1, hdb1, rfl, ⟨br1, hbr1L, rfl⟩⟩ := sep_iff.mp hbuf1
      obtain ⟨_, _, hub2, hdb2, rfl, ⟨br2, hbr2L, rfl⟩⟩ := sep_iff.mp hbuf2
      have hbl1 : bt.buffer.length + br1.length = bt.bufferCap := by
        unfold TranscriptStructMem at htr1; omega
      have hbl2 : bt'.buffer.length + br2.length = bt.bufferCap := by
        unfold TranscriptStructMem at htr2; omega
      have hcapLt : bt.bufferCap < 2 ^ 64 := by
        unfold TranscriptStructMem at htr1; exact htr1.1
      have hEq1 : mbuf = (bt.buffer ++ br1).At hs.transcript.buffer := by
        have ha := Mem.At_append_sep bt.buffer br1 hs.transcript.buffer (by omega)
        have hsep : (Eq (bt.buffer.At hs.transcript.buffer) ⋆
            Eq (br1.At (hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length))) mbuf :=
          sep_iff.mpr ⟨_, _, hub1, hdb1, rfl, rfl⟩
        exact (ha.symm ▸ hsep).symm
      have hEq2 : mbuf' = (bt'.buffer ++ br2).At hs.transcript.buffer := by
        rw [hbe] at hub2 hdb2
        have ha := Mem.At_append_sep bt'.buffer br2 hs.transcript.buffer (by omega)
        have hsep : (Eq (bt'.buffer.At hs.transcript.buffer) ⋆
            Eq (br2.At (hs.transcript.buffer + BitVec.ofNat 64 bt'.buffer.length))) mbuf' :=
          sep_iff.mpr ⟨_, _, hub2, hdb2, rfl, rfl⟩
        exact (ha.symm ▸ hsep).symm
      have hbuf2_disj : mbuf'.inter ro.mem = ∅ := by
        rw [hEq2]; rw [hEq1] at hbuf1_disj
        exact bytes_inter_ro_same_len hbuf1_disj (by simp [hbl1, hbl2])
      have hm1'_disj : m1'.inter ro.mem = ∅ :=
        sep_inter_ro_empty hhs2 hbuf2_disj
          (sep_iff.mpr ⟨hs'.At hsPtr, mbuf', hu_b', hd_b', rfl, rfl⟩)
      exact sep_inter_ro_empty hm1'_disj hrem (sep_iff.mpr ⟨m1', m_rem, hu2, hd2, rfl, rfl⟩)

/-! ## 6. Pure X25519 / NIST P-256 ECDH Bridges -/

private theorem bytes_to_array64_4 {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hl : bs.length = 32) (hm : (Eq (bs.At p) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = 4 ∧ limbsVal ws = littleEndian bs ∧
      (array64 p ws ⋆ R) m := by
  let w0 : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes (bs.take 8))
  let w1 : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes ((bs.drop 8).take 8))
  let w2 : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes ((bs.drop 16).take 8))
  let w3 : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes (bs.drop 24))
  have hl0 : (bs.take 8).length = 8 := List.length_take_of_le (by omega)
  have hl1 : ((bs.drop 8).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hl2 : ((bs.drop 16).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hl3 : (bs.drop 24).length = 8 := by rw [List.length_drop, hl]
  have hb0 : Int.toBytes 8 w0.toInt = bs.take 8 := by
    simpa [w0] using toBytes_ofInt_ofBytes 64 8 rfl hl0
  have hb1 : Int.toBytes 8 w1.toInt = (bs.drop 8).take 8 := by
    simpa [w1] using toBytes_ofInt_ofBytes 64 8 rfl hl1
  have hb2 : Int.toBytes 8 w2.toInt = (bs.drop 16).take 8 := by
    simpa [w2] using toBytes_ofInt_ofBytes 64 8 rfl hl2
  have hb3 : Int.toBytes 8 w3.toInt = bs.drop 24 := by
    simpa [w3] using toBytes_ofInt_ofBytes 64 8 rfl hl3
  have hsp : bs = bs.take 8 ++ ((bs.drop 8).take 8 ++ ((bs.drop 16).take 8 ++ bs.drop 24)) := by
    have h23 : bs.drop 16 = (bs.drop 16).take 8 ++ bs.drop 24 := by
      simpa [List.drop_drop] using (List.take_append_drop 8 (bs.drop 16)).symm
    have h123 : bs.drop 8 = (bs.drop 8).take 8 ++ bs.drop 16 := by
      simpa [List.drop_drop] using (List.take_append_drop 8 (bs.drop 8)).symm
    rw [← h23, ← h123, List.take_append_drop]
  have hbytes64 : bytes64 [w0, w1, w2, w3] = bs := by
    simp only [bytes64, List.flatMap_cons, List.flatMap_nil, List.append_nil, hb0, hb1, hb2, hb3]
    exact hsp.symm
  have hval : limbsVal [w0, w1, w2, w3] = littleEndian bs := by
    rw [← hbytes64, FiatCrypto.Kit.littleEndian_bytes64]
  have harr : Eq (bs.At p) = array64 p [w0, w1, w2, w3] := by
    rw [hsp, Mem.At_append_sep _ _ p
        (by rw [hl0, List.length_append, hl1, List.length_append, hl2, hl3]; decide),
      hl0, Mem.At_append_sep _ _ (p + 8#64) (by rw [hl1, List.length_append, hl2, hl3]; decide),
      hl1, Mem.At_append_sep _ _ (p + 8#64 + 8#64) (by rw [hl2, hl3]; decide), hl2]
    simp only [array64, cell64, hb0, hb1, hb2, hb3, sep_emp]
    rfl
  exact ⟨[w0, w1, w2, w3], rfl, hval, harr ▸ hm⟩

public theorem c0Arr32_to_array64 {p : BitVec 64} {arr : C0Arr (BitVec 8) 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq ((c0ArrToByteList arr).At p) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = 4 ∧ limbsVal ws = littleEndian (c0ArrToByteList arr) ∧
      (array64 p ws ⋆ R) m :=
  bytes_to_array64_4 (c0ArrToByteList_length arr) hm

public theorem array64_4_to_bytes {p : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hl : ws.length = 4) (hm : (array64 p ws ⋆ R) m) :
    (Eq ((decodeBytesAux (limbsVal ws) 32).At p) ⋆ R) m := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hl
  have hbytes : bytes64 [w0, w1, w2, w3] = decodeBytesAux (limbsVal [w0, w1, w2, w3]) 32 := by
    have hlen : (bytes64 [w0, w1, w2, w3]).length = 32 := by
      simp [bytes64, Int.toBytes_length]
    have hlt : limbsVal [w0, w1, w2, w3] < 2 ^ (8 * 32) := by
      rw [← FiatCrypto.Kit.littleEndian_bytes64, ← hlen]; exact littleEndian_lt _
    have hiff := (decodeBytesAux_eq_iff (limbsVal [w0, w1, w2, w3]) (bytes64 [w0, w1, w2, w3])).mpr
      (by rw [hlen, FiatCrypto.Kit.littleEndian_bytes64, Nat.mod_eq_of_lt hlt])
    rw [hlen] at hiff; exact hiff.symm
  have harr : array64 p [w0, w1, w2, w3] = Eq ((bytes64 [w0, w1, w2, w3]).At p) := by
    simp only [array64, cell64, sep_emp, bytes64, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [Mem.At_append_sep _ _ p (by simp [Int.toBytes_length]), Int.toBytes_length,
      Mem.At_append_sep _ _ (p + 8#64) (by simp [Int.toBytes_length]), Int.toBytes_length,
      Mem.At_append_sep _ _ (p + 8#64 + 8#64) (by simp [Int.toBytes_length]), Int.toBytes_length]
    rfl
  rw [← hbytes, ← harr]; exact hm

public theorem encodeUCoordinate_of_lt_p25519 {n : Nat} (hlt : n < Bignum.p25519) :
    decodeBytesAux n 32 = X25519.encodeUCoordinate n := by
  unfold X25519.encodeUCoordinate; rw [Nat.mod_eq_of_lt hlt]

public theorem encodeUCoordinate_eq_zero_iff {n : Nat} (hlt : n < Bignum.p25519) :
    (X25519.encodeUCoordinate n == List.replicate 32 0) = decide (n = 0) := by
  have hp : Bignum.p25519 < 2 ^ (8 * 32) := by decide
  have hlt256 : n < 2 ^ (8 * 32) := Nat.lt_trans hlt hp
  rw [← encodeUCoordinate_of_lt_p25519 hlt]
  by_cases hn : n = 0
  · subst hn; decide
  · simp only [hn, decide_false, beq_eq_false_iff_ne]
    intro heq
    have hle := congrArg littleEndian heq
    rw [littleEndian_decodeBytesAux_eq, Nat.mod_eq_of_lt hlt256] at hle
    have h0 : littleEndian (List.replicate 32 0) = 0 := by decide
    rw [h0] at hle; exact hn hle

private theorem clientBeBytesToNat_foldl (bs : List UInt8) (acc : Nat) :
    bs.foldl (fun a b => a * 256 + b.toNat) acc =
      acc * 256 ^ bs.length + bs.foldl (fun a b => a * 256 + b.toNat) 0 := by
  induction bs generalizing acc with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (acc * 256 + b.toNat), ih b.toNat]
    have hpow : 256 ^ (tl.length + 1) = 256 * 256 ^ tl.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.add_mul, Nat.mul_assoc]; omega

private theorem clientBeBytesToNat_eq_littleEndian_reverse (bs : List UInt8) :
    clientBeBytesToNat bs = littleEndian bs.reverse := by
  unfold clientBeBytesToNat
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add, List.reverse_cons]
    rw [clientBeBytesToNat_foldl tl b.toNat, ih]
    have hl : littleEndian (tl.reverse ++ [b]) =
        littleEndian tl.reverse + b.toNat * 256 ^ tl.length := by
      have h := littleEndian_append tl.reverse [b]
      simp only [littleEndian, List.length_reverse, Nat.mul_zero, Nat.add_zero] at h
      have h256 : 2 ^ (8 * tl.length) = 256 ^ tl.length := by rw [Nat.pow_mul]
      rw [h256, Nat.mul_comm] at h; exact h
    rw [hl]; omega

private theorem clientNatToBEBytes_eq_decodeBytesAux_reverse (n : Nat) :
    ∀ k : Nat, clientNatToBEBytes n k = (decodeBytesAux n k).reverse
  | 0 => rfl
  | k + 1 => by
    simp only [clientNatToBEBytes, decodeBytesAux, List.reverse_cons]
    rw [clientNatToBEBytes_eq_decodeBytesAux_reverse (n / 256) k]

public theorem p256EcdhSec1Pure_eq_spec (scalarBE32 peerSEC1 : List UInt8) :
    p256EcdhSec1Pure scalarBE32 peerSEC1 = P256Ecc.p256EcdhSec1Spec scalarBE32 peerSEC1 := by
  unfold p256EcdhSec1Pure P256Ecc.p256EcdhSec1Spec P256Ecc.sec1DecodeUncompressed
  by_cases hs : scalarBE32.length = 32
  · by_cases hp : peerSEC1.length = 65
    · cases peerSEC1 with
      | nil => simp at hp
      | cons b0 rest =>
        by_cases hb0 : b0 = 0x04
        · subst hb0
          have h1 : (scalarBE32.length != 32 || (0x04 :: rest).length != 65) = false := by
            simp [hs, hp]
          have h2 : ((0x04 :: rest).length == 65 && (0x04 :: rest)[0]? == some 0x04) = true := by
            simp [hp]
          have hsc : (scalarBE32.length == 32) = true := by simp [hs]
          simp only [h1, Bool.false_eq_true, ↓reduceIte, hsc, h2, List.drop_succ_cons,
            List.drop_zero]
          have hd_eq : clientBeBytesToNat scalarBE32 = P256Ecc.bigEndian32 scalarBE32 :=
            clientBeBytesToNat_eq_littleEndian_reverse scalarBE32
          have hx_eq : clientBeBytesToNat (rest.take 32) = P256Ecc.bigEndian32 (rest.take 32) :=
            clientBeBytesToNat_eq_littleEndian_reverse _
          have hy_eq : clientBeBytesToNat (rest.drop 32) = P256Ecc.bigEndian32 (rest.drop 32) :=
            clientBeBytesToNat_eq_littleEndian_reverse _
          rw [hd_eq, hx_eq, hy_eq]
          generalize hd_def : P256Ecc.bigEndian32 scalarBE32 = d
          generalize hx_def : P256Ecc.bigEndian32 (rest.take 32) = x
          generalize hy_def : P256Ecc.bigEndian32 (rest.drop 32) = y
          by_cases hon : P256Ecc.p256OnCurveB x y = true
          · have honP : x < P256Ecc.p256 ∧ y < P256Ecc.p256 ∧
                P256Ecc.fpSqr y = P256Ecc.fpAdd (P256Ecc.fpAdd (P256Ecc.fpMul (P256Ecc.fpSqr x) x)
                  (P256Ecc.fpMul P256Ecc.a256 x)) P256Ecc.b256 := by
              simpa [P256Ecc.p256OnCurveB] using hon
            have hnz : ¬ (x % P256Ecc.p256 = 0 ∧ y % P256Ecc.p256 = 0) := by
              rw [Nat.mod_eq_of_lt honP.1, Nat.mod_eq_of_lt honP.2.1]
              rintro ⟨rfl, rfl⟩; exact absurd hon (by rw [P256Ecc.p256OnCurveB_zero_zero]; decide)
            have hofAff : P256Ecc.JacPt.ofAff (.pt x y) = ⟨x, y, 1⟩ := by
              dsimp only [P256Ecc.JacPt.ofAff]
              rw [ite_eq_right hnz, Nat.mod_eq_of_lt honP.1, Nat.mod_eq_of_lt honP.2.1]
            rw [ite_eq_left hon]
            dsimp only
            unfold P256Ecc.p256ScalarMulChecked P256Ecc.jacScalarMul
            rw [hofAff]
            by_cases hdv : 1 ≤ d ∧ d < P256Ecc.n256
            · have hdvB : P256Ecc.p256ScalarValid d = true := by
                simpa [P256Ecc.p256ScalarValid] using hdv
              have hcond : 1 ≤ d ∧ d < P256Ecc.n256 ∧ x < P256Ecc.p256 ∧ y < P256Ecc.p256 ∧
                  P256Ecc.fpSqr y = P256Ecc.fpAdd (P256Ecc.fpAdd (P256Ecc.fpMul (P256Ecc.fpSqr x) x)
                    (P256Ecc.fpMul P256Ecc.a256 x)) P256Ecc.b256 :=
                ⟨hdv.1, hdv.2, honP⟩
              rw [ite_eq_left hcond, hdvB, hon, Bool.and_self, ite_eq_left rfl]
              dsimp only
              generalize P256Ecc.jacScalarMulLoop d ⟨x, y, 1⟩ 256 P256Ecc.JacPt.inf = q
              by_cases hz : q.Z = 0
              · rw [ite_eq_right (fun h => h hz),
                  ite_eq_right (by simp [hz] : ¬ ((q.Z != 0) = true))]
              · have hne : (q.Z != 0) = true := by simp [hz]
                rw [ite_eq_left hz, ite_eq_left hne]
                exact congrArg some (clientNatToBEBytes_eq_decodeBytesAux_reverse _ 32)
            · have hdvB : P256Ecc.p256ScalarValid d = false := by
                simp [P256Ecc.p256ScalarValid, hdv]
              have hnot : ¬ (1 ≤ d ∧ d < P256Ecc.n256 ∧ x < P256Ecc.p256 ∧ y < P256Ecc.p256 ∧
                  P256Ecc.fpSqr y = P256Ecc.fpAdd (P256Ecc.fpAdd (P256Ecc.fpMul (P256Ecc.fpSqr x) x)
                    (P256Ecc.fpMul P256Ecc.a256 x)) P256Ecc.b256) := fun h => hdv ⟨h.1, h.2.1⟩
              rw [ite_eq_right hnot, hdvB, Bool.false_and, ite_eq_right (by decide)]
          · have honF : P256Ecc.p256OnCurveB x y = false := Bool.eq_false_iff.mpr hon
            have hnot : ¬ (1 ≤ d ∧ d < P256Ecc.n256 ∧ x < P256Ecc.p256 ∧ y < P256Ecc.p256 ∧
                P256Ecc.fpSqr y = P256Ecc.fpAdd (P256Ecc.fpAdd (P256Ecc.fpMul (P256Ecc.fpSqr x) x)
                  (P256Ecc.fpMul P256Ecc.a256 x)) P256Ecc.b256) := by
              intro h; exact hon (by simpa [P256Ecc.p256OnCurveB] using h.2.2)
            rw [ite_eq_right hnot, ite_eq_right hon]
        · have h2 : ((b0 :: rest).length == 65 && (b0 :: rest)[0]? == some 0x04) = false := by
            simp [hb0]
          have hsc : (scalarBE32.length == 32) = true := by simp [hs]
          have h1 : (scalarBE32.length != 32 || (b0 :: rest).length != 65) = false := by
            simp [hs, hp]
          simp only [h1, Bool.false_eq_true, ↓reduceIte, hsc, h2]
          split
          · rename_i r heq; cases heq; exact absurd rfl hb0
          · rfl
    · have h1 : (scalarBE32.length != 32 || peerSEC1.length != 65) = true := by simp [hp]
      have h2 : (peerSEC1.length == 65 && peerSEC1[0]? == some 0x04) = false := by simp [hp]
      have hsc : (scalarBE32.length == 32) = true := by simp [hs]
      simp only [h1, h2, hsc, ↓reduceIte, Bool.false_eq_true]
  · have h1 : (scalarBE32.length != 32 || peerSEC1.length != 65) = true := by simp [hs]
    have h2 : (scalarBE32.length == 32) = false := by simp [hs]
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]

/-! ## 7. Pure Extension-Framing & Parser Bridges -/

public theorem shCheckSvExtAux_implies_wellFramed :
    ∀ fuel body pos endPos svSeen svVal,
      shCheckSvExtAux fuel body pos endPos svSeen svVal = .ok () →
      shExtsWellFramedAux fuel body pos endPos = true
  | 0, _, pos, endPos, _, _, h => by
    unfold shCheckSvExtAux at h
    unfold shExtsWellFramedAux
    split at h
    · cases h
    · simp only [decide_eq_true_eq]; omega
  | fuel + 1, body, pos, endPos, svSeen, svVal, h => by
    unfold shCheckSvExtAux at h
    unfold shExtsWellFramedAux
    split at h
    · rename_i hge; simp [hge]
    · rename_i hlt
      split at h
      · cases h
      · rename_i h4
        dsimp only at h
        split at h
        · cases h
        · rename_i hel
          simp only [hlt, h4, hel, ↓reduceIte]
          split at h
          · split at h
            · cases h
            · split at h
              · cases h
              · exact shCheckSvExtAux_implies_wellFramed fuel body _ endPos _ _ h
          · exact shCheckSvExtAux_implies_wellFramed fuel body _ endPos _ _ h

public theorem parseTls13ShRaw_implies_shExtsWellFramed {body : List UInt8} {res : ParsedShRaw}
    (h : parseTls13ShRawPure body = .ok res) : shExtsWellFramed body = true := by
  dsimp only [parseTls13ShRawPure] at h
  dsimp only [shExtsWellFramed]
  by_cases h38 : body.length < 38
  · rw [ite_eq_left h38] at h; cases h
  · rw [ite_eq_right h38] at h ⊢
    by_cases hsid : (body.getD 34 0).toNat > 32
    · rw [ite_eq_left hsid] at h; cases h
    · rw [ite_eq_right hsid] at h
      by_cases hp0 : 35 + (body.getD 34 0).toNat + 3 > body.length
      · rw [ite_eq_left hp0] at h; cases h
      · rw [ite_eq_right hp0] at h
        by_cases hp1 : (35 + (body.getD 34 0).toNat + 3 == body.length) = true
        · rw [ite_eq_left hp1] at h; cases h
        · rw [ite_eq_right hp1] at h
          by_cases hp2 : 35 + (body.getD 34 0).toNat + 3 + 2 > body.length
          · rw [ite_eq_left hp2] at h; cases h
          · rw [ite_eq_right hp2] at h ⊢
            by_cases hlen : (35 + (body.getD 34 0).toNat + 3 + 2 +
                hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3) != body.length) = true
            · rw [ite_eq_left hlen] at h; cases h
            · rw [ite_eq_right hlen] at h ⊢
              by_cases hex0 : (hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3) == 0) = true
              · rw [ite_eq_left hex0] at h; cases h
              · rw [ite_eq_right hex0] at h
                cases hsv : shCheckSvExtPure body (35 + (body.getD 34 0).toNat + 3 + 2)
                    (35 + (body.getD 34 0).toNat + 3 + 2 +
                      hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3)) with
                | error _ => rw [hsv] at h; cases h
                | ok u =>
                  unfold shCheckSvExtPure at hsv
                  have hsub : (35 + (body.getD 34 0).toNat + 3 + 2 +
                      hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3)) -
                      (35 + (body.getD 34 0).toNat + 3 + 2) =
                      hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3) := by omega
                  rw [hsub] at hsv
                  exact shCheckSvExtAux_implies_wellFramed _ _ _ _ _ _ hsv

private theorem drop4_getD (msg : List UInt8) (k : Nat) :
    (msg.drop 4).getD k 0 = msg.getD (k + 4) 0 := by
  simp only [List.getD, List.getElem?_drop]; rw [Nat.add_comm]

private theorem drop4_hsReadU16Nat (msg : List UInt8) (k : Nat) :
    hsReadU16Nat (msg.drop 4) k = hsReadU16Nat msg (k + 4) := by
  unfold hsReadU16Nat
  rw [drop4_getD, drop4_getD, show k + 1 + 4 = k + 4 + 1 by omega]

private theorem nat_testBit4_false {k : Nat} (hk : k ≠ 2) : (4 : Nat).testBit k = false := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => exact absurd rfl hk
  | k' + 3 =>
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem nat_or1_and4 (m : Nat) : (m ||| 1) &&& 4 = m &&& 4 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and]
  by_cases hk : k = 2
  · subst hk
    rw [show (1 : Nat).testBit 2 = false by decide, show (4 : Nat).testBit 2 = true by decide,
      Bool.or_false]
  · rw [nat_testBit4_false hk, Bool.and_false, Bool.and_false]

private theorem nat_or2_and4 (m : Nat) : (m ||| 2) &&& 4 = m &&& 4 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and]
  by_cases hk : k = 2
  · subst hk
    rw [show (2 : Nat).testBit 2 = false by decide, show (4 : Nat).testBit 2 = true by decide,
      Bool.or_false]
  · rw [nat_testBit4_false hk, Bool.and_false, Bool.and_false]

private theorem parseTls13ShExts_implies_hrrCookie :
    ∀ fuel msg pos endPos isHrr st st',
      shExtsWellFramedAux fuel (msg.drop 4) pos endPos = true →
      parseTls13ShExtsAux fuel (msg.drop 4) pos endPos isHrr st = .ok st' →
      hrrCookieExtsWellFramedAux fuel msg (pos + 4) (endPos + 4) ((st.seenMask &&& 4) != 0) = true
  | 0, _, pos, endPos, _, _, _, hwf, _ => by
    unfold shExtsWellFramedAux at hwf
    unfold hrrCookieExtsWellFramedAux
    simp only [decide_eq_true_eq] at hwf ⊢; omega
  | fuel + 1, msg, pos, endPos, isHrr, st, st', hwf, hok => by
    unfold shExtsWellFramedAux at hwf
    unfold parseTls13ShExtsAux at hok
    unfold hrrCookieExtsWellFramedAux
    by_cases hge : pos ≥ endPos
    · have hge4 : pos + 4 ≥ endPos + 4 := by omega
      simp [hge4]
    · have hge4 : ¬ (pos + 4 ≥ endPos + 4) := by omega
      simp only [hge, ↓reduceIte] at hwf hok
      simp only [hge4, ↓reduceIte]
      by_cases h4 : pos + 4 > endPos
      · simp [h4] at hwf
      · have h4' : ¬ (pos + 4 + 4 > endPos + 4) := by omega
        simp only [h4, ↓reduceIte] at hwf
        simp only [h4', ↓reduceIte]
        have hel_eq : hsReadU16Nat msg (pos + 4 + 2) = hsReadU16Nat (msg.drop 4) (pos + 2) := by
          rw [drop4_hsReadU16Nat, show pos + 2 + 4 = pos + 4 + 2 by omega]
        have het_eq : hsReadU16Nat msg (pos + 4) = hsReadU16Nat (msg.drop 4) pos :=
          (drop4_hsReadU16Nat msg pos).symm
        rw [hel_eq, het_eq]
        let el := hsReadU16Nat (msg.drop 4) (pos + 2)
        let et := hsReadU16Nat (msg.drop 4) pos
        change (if pos + 4 + 4 + el > endPos + 4 then false
          else if et == 44 then
            if ((st.seenMask &&& 4) != 0) || decide (el < 2) then false
            else
              let cklen := hsReadU16Nat msg (pos + 4 + 4)
              if (cklen == 0 || decide (cklen > 126) || decide (2 + cklen ≤ el)) then
                hrrCookieExtsWellFramedAux fuel msg (pos + 4 + 4 + el) (endPos + 4) true
              else false
          else hrrCookieExtsWellFramedAux fuel msg (pos + 4 + 4 + el) (endPos + 4)
            ((st.seenMask &&& 4) != 0)) = true
        by_cases hfit : pos + 4 + el > endPos
        · rw [ite_eq_left hfit] at hwf; cases hwf
        · have hfit' : ¬ (pos + 4 + 4 + el > endPos + 4) := by omega
          rw [ite_eq_right hfit] at hwf
          rw [ite_eq_right hfit']
          by_cases het43 : (et == 43) = true
          · have hne44 : ¬ ((et == 44) = true) := by
              simp only [beq_iff_eq] at het43 ⊢; omega
            rw [ite_eq_left het43] at hok
            rw [ite_eq_right hne44]
            have hrec :=
  parseTls13ShExts_implies_hrrCookie fuel msg (pos + 4 + el) endPos isHrr _ st' hwf hok
            rw [nat_or1_and4] at hrec
            rw [show pos + 4 + 4 + el = pos + 4 + el + 4 by omega]; exact hrec
          · rw [ite_eq_right het43] at hok
            by_cases het51 : (et == 51) = true
            · have hne44 : ¬ ((et == 44) = true) := by
                simp only [beq_iff_eq] at het51 ⊢; omega
              rw [ite_eq_left het51] at hok
              rw [ite_eq_right hne44]
              split at hok
              · cases hok
              · split at hok
                · split at hok
                  · cases hok
                  · have hrec :=
  parseTls13ShExts_implies_hrrCookie fuel msg (pos + 4 + el) endPos isHrr _ st' hwf hok
                    rw [nat_or2_and4] at hrec
                    rw [show pos + 4 + 4 + el = pos + 4 + el + 4 by omega]; exact hrec
                · split at hok
                  · cases hok
                  · split at hok
                    · cases hok
                    · split at hok
                      · cases hok
                      · have hrec :=
  parseTls13ShExts_implies_hrrCookie fuel msg (pos + 4 + el) endPos isHrr _ st' hwf hok
                        rw [nat_or2_and4] at hrec
                        rw [show pos + 4 + 4 + el = pos + 4 + el + 4 by omega]; exact hrec
            · rw [ite_eq_right het51] at hok
              by_cases het44 : (et == 44) = true
              · rw [ite_eq_left het44] at hok ⊢
                split at hok
                · cases hok
                · split at hok
                  · cases hok
                  · rename_i hnotSeen
                    split at hok
                    · cases hok
                    · rename_i hel3
                      split at hok
                      · cases hok
                      · rename_i hck
                        have hns : ((st.seenMask &&& 4) != 0) = false :=
                          Bool.eq_false_iff.mpr hnotSeen
                        have hel2 : ¬ (el < 2) := by omega
                        have hck_eq : hsReadU16Nat msg (pos + 4 + 4) =
                            hsReadU16Nat (msg.drop 4) (pos + 4) :=
                          (drop4_hsReadU16Nat msg (pos + 4)).symm
                        have h2ck : 2 + hsReadU16Nat (msg.drop 4) (pos + 4) = el := by
                          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or,
                            Decidable.not_not] at hck
                          exact hck.1
                        have hcond : (hsReadU16Nat msg (pos + 4 + 4) == 0 ||
                            decide (hsReadU16Nat msg (pos + 4 + 4) > 126) ||
                            decide (2 + hsReadU16Nat msg (pos + 4 + 4) ≤ el)) = true := by
                          rw [hck_eq, h2ck]; simp
                        have hseen4 : (((st.seenMask ||| 4) &&& 4) != 0) = true := by
                          have : (st.seenMask ||| 4) &&& 4 = 4 := by
                            apply Nat.eq_of_testBit_eq; intro k
                            rw [Nat.testBit_and, Nat.testBit_or]
                            by_cases hk : (4 : Nat).testBit k = true <;> simp [hk]
                          rw [this]; decide
                        simp only [hns, Bool.false_or, decide_eq_true_eq, hel2, ↓reduceIte, hcond]
                        have hrec :=
  parseTls13ShExts_implies_hrrCookie fuel msg (pos + 4 + el) endPos isHrr _ st' hwf hok
                        rw [hseen4] at hrec
                        rw [show pos + 4 + 4 + el = pos + 4 + el + 4 by omega]; exact hrec
              · rw [ite_eq_right het44] at hok; cases hok

public theorem parseTls13ShRaw_implies_hrrCookieExtsWellFramed {msg : List UInt8}
    {res : ParsedShRaw} (hge : 42 ≤ msg.length)
    (h : parseTls13ShRawPure (msg.drop 4) = .ok res) :
    hrrCookieExtsWellFramed msg = true := by
  dsimp only [parseTls13ShRawPure] at h
  dsimp only [hrrCookieExtsWellFramed]
  have hmlt : ¬ (msg.length < 42) := by omega
  have hblt : ¬ ((msg.drop 4).length < 38) := by rw [List.length_drop]; omega
  rw [ite_eq_right hmlt]
  rw [ite_eq_right hblt] at h
  have hsid : (msg.drop 4).getD 34 0 = msg.getD 38 0 := drop4_getD msg 34
  rw [hsid] at h
  by_cases hsid32 : (msg.getD 38 0).toNat > 32
  · rw [ite_eq_left hsid32] at h; cases h
  · rw [ite_eq_right hsid32] at h
    by_cases hp0 : 35 + (msg.getD 38 0).toNat + 3 > (msg.drop 4).length
    · rw [ite_eq_left hp0] at h; cases h
    · rw [ite_eq_right hp0] at h
      by_cases hp1 : (35 + (msg.getD 38 0).toNat + 3 == (msg.drop 4).length) = true
      · rw [ite_eq_left hp1] at h; cases h
      · rw [ite_eq_right hp1] at h
        by_cases hp2 : 35 + (msg.getD 38 0).toNat + 3 + 2 > (msg.drop 4).length
        · rw [ite_eq_left hp2] at h; cases h
        · rw [ite_eq_right hp2] at h
          have hp2' : ¬ (42 + (msg.getD 38 0).toNat + 2 > msg.length) := by
            rw [List.length_drop] at hp2; omega
          rw [ite_eq_right hp2']
          have hel_eq : hsReadU16Nat (msg.drop 4) (35 + (msg.getD 38 0).toNat + 3) =
              hsReadU16Nat msg (42 + (msg.getD 38 0).toNat) := by
            rw [drop4_hsReadU16Nat]; congr 1; omega
          rw [hel_eq] at h
          by_cases hlenEq : (35 + (msg.getD 38 0).toNat + 3 + 2 +
              hsReadU16Nat msg (42 + (msg.getD 38 0).toNat) != (msg.drop 4).length) = true
          · rw [ite_eq_left hlenEq] at h; cases h
          · rw [ite_eq_right hlenEq] at h
            have hlenEq' : ¬ ((42 + (msg.getD 38 0).toNat + 2 +
                hsReadU16Nat msg (42 + (msg.getD 38 0).toNat) != msg.length) = true) := by
              rw [List.length_drop] at hlenEq
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlenEq ⊢; omega
            rw [ite_eq_right hlenEq']
            by_cases hex0 : (hsReadU16Nat msg (42 + (msg.getD 38 0).toNat) == 0) = true
            · rw [ite_eq_left hex0] at h; cases h
            · rw [ite_eq_right hex0] at h
              cases hsv : shCheckSvExtPure (msg.drop 4) (35 + (msg.getD 38 0).toNat + 3 + 2)
                  (35 + (msg.getD 38 0).toNat + 3 + 2 +
                    hsReadU16Nat msg (42 + (msg.getD 38 0).toNat)) with
              | error _ => rw [hsv] at h; cases h
              | ok u =>
                rw [hsv] at h
                by_cases hlv : (hsReadU16Nat (msg.drop 4) 0 != 0x0303 ||
                    (msg.drop 4).getD (35 + (msg.getD 38 0).toNat + 2) 0 != 0) = true
                · rw [ite_eq_left hlv] at h; cases h
                · rw [ite_eq_right hlv] at h
                  cases hexts : parseTls13ShExtsAux (hsReadU16Nat msg (42 + (msg.getD 38 0).toNat))
                      (msg.drop 4) (35 + (msg.getD 38 0).toNat + 3 + 2)
                      (35 + (msg.getD 38 0).toNat + 3 + 2 +
                        hsReadU16Nat msg (42 + (msg.getD 38 0).toNat))
                      (((msg.drop 4).drop 2).take 32 == kHelloRetryRequest) {} with
                  | error _ => rw [hexts] at h; cases h
                  | ok st' =>
                    unfold shCheckSvExtPure at hsv
                    have hsub : (35 + (msg.getD 38 0).toNat + 3 + 2 +
                        hsReadU16Nat msg (42 + (msg.getD 38 0).toNat)) -
                        (35 + (msg.getD 38 0).toNat + 3 + 2) =
                        hsReadU16Nat msg (42 + (msg.getD 38 0).toNat) := by omega
                    rw [hsub] at hsv
                    have hwf := shCheckSvExtAux_implies_wellFramed _ _ _ _ _ _ hsv
                    have hres := parseTls13ShExts_implies_hrrCookie _ msg _ _ _ _ st' hwf hexts
                    have hpos : 35 + (msg.getD 38 0).toNat + 3 + 2 + 4 =
                        42 + (msg.getD 38 0).toNat + 2 := by omega
                    have hend : 35 + (msg.getD 38 0).toNat + 3 + 2 +
                        hsReadU16Nat msg (42 + (msg.getD 38 0).toNat) + 4 =
                        42 + (msg.getD 38 0).toNat + 2 +
                        hsReadU16Nat msg (42 + (msg.getD 38 0).toNat) := by omega
                    rw [hpos, hend] at hres
                    exact hres

#assert_std3 load_protocolMethod_set_read
#assert_std3 load_protocolMethod_set_write
#assert_std3 load_x509Method_verify_peer_cert
#assert_std3 wpRoInd_call_m
#assert_std3 wpRoInd_callInd_m
#assert_std3 wpRoInd_group1
#assert_std3 wpRoInd_loop_inv
#assert_std3 wpRoInd_fail_closed_branch
#assert_std3 wpRoInd_if_zero_ret80
#assert_std3 bv16_zext32_eq_iff
#assert_std3 bv16_zext64_toNat
#assert_std3 bv8_zext64_toNat
#assert_std3 bv32_zext64_toNat
#assert_std3 bv64_ofNat_toNat
#assert_std3 bv16_zext64_eq_ofNat
#assert_std3 bv8_zext64_eq_ofNat
#assert_std3 bv64_add_ofNat
#assert_std3 bv64_ofNat_add_ofNat
#assert_std3 hsReadU16Bv_toNat
#assert_std3 hsReadU16At_toNat
#assert_std3 hsReadU24Bv_toNat
#assert_std3 hsReadU24At_toNat
#assert_std3 cipherIdToCipher?_eq_some_iff
#assert_std3 cipherIdToCipher?_eq_none_iff
#assert_std3 cipherIdToCipher?_hlen_eq
#assert_std3 cipherIdToCipher?_keyLen_eq
#assert_std3 cipherIdToCipher?_hash_len_bv
#assert_std3 cipherIdToCipher?_key_len_bv
#assert_std3 c0Scalar_to_from_8
#assert_std3 c0ArrToByteList_ofBytes
#assert_std3 c0ArrToByteList_setPrefix
#assert_std3 c0ArrToByteList_setPrefix_take
#assert_std3 recBuffersAlias_hs_disj
#assert_std3 hsPtr_add_ne_zero
#assert_std3 mem_inter_empty_iff
#assert_std3 bytes_inter_ro_same_len
#assert_std3 sep_eq_rem_intro
#assert_std3 sep_eq_rem_elim
#assert_std3 region_to_eq_At
#assert_std3 bytes_At_to_region
#assert_std3 cell64_to_region_8
#assert_std3 pop_stack_1
#assert_std3 stackalloc_ne_null_of_nullRo
#assert_std3 sep_inter_ro_empty
#assert_std3 sep_inter_ro_split
#assert_std3 hs_replace_disj_ro
#assert_std3 hs_replace_sslX509NullReserved
#assert_std3 bytesReadable_of_mem
#assert_std3 bytesReadable_of_ro
#assert_std3 bytesReadable_slice
#assert_std3 frameBytesReadable_slice
#assert_std3 frameBytesReadable_to_bytesReadable
#assert_std3 frameBytesReadable_extend_sep
#assert_std3 frameBytesReadable_submap
#assert_std3 trFrameBytesReadable_to_frame
#assert_std3 trFrameBytesReadable_extend_sep
#assert_std3 trFrameBytesReadable_slice
#assert_std3 trFrameBytesReadable_submap
#assert_std3 trFrameBytesReadable_to_mem
#assert_std3 memBytesReadable_slice
#assert_std3 frameBytesReadable_to_x509
#assert_std3 load_byte_bytesReadable
#assert_std3 drop_take2_eq
#assert_std3 drop_take3_eq
#assert_std3 bytesReadable_hsReadU16
#assert_std3 bytesReadable_hsReadU24
#assert_std3 hs_focus_field
#assert_std3 hs_repack_field
#assert_std3 hs_focus_prefix
#assert_std3 hs_repack_prefix
#assert_std3 hs_bytesReadable_field
#assert_std3 transcriptStructMem_to_struct
#assert_std3 hsWithTranscriptMem_to_hs
#assert_std3 hsWithTranscriptMem_to_hs_tr
#assert_std3 hsWithTranscriptMem_focus_tr
#assert_std3 hsWithTranscriptMem_repack_tr
#assert_std3 hsWithTranscriptMem_replace_disj_ro
#assert_std3 c0Arr32_to_array64
#assert_std3 array64_4_to_bytes
#assert_std3 encodeUCoordinate_of_lt_p25519
#assert_std3 encodeUCoordinate_eq_zero_iff
#assert_std3 p256EcdhSec1Pure_eq_spec
#assert_std3 shCheckSvExtAux_implies_wellFramed
#assert_std3 parseTls13ShRaw_implies_shExtsWellFramed
#assert_std3 parseTls13ShRaw_implies_hrrCookieExtsWellFramed

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
